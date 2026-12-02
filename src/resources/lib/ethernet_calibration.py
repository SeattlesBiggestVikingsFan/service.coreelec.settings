# SPDX-License-Identifier: GPL-2.0-or-later
"""Kodi client for the OS-owned, local Ethernet calibration service."""

import ipaddress
import json
import os
import re
import socket
import sqlite3
import threading
import time
import urllib.parse
import xml.etree.ElementTree as ET
from contextlib import closing
from pathlib import Path

import xbmc
import xbmcgui
import xbmcvfs
import log
import oe
import ui_tools

SOCKET_PATH = '/run/ethernet-calibration/control'
TITLE = 33620
SHARE_KIND = 'share_receive_checked'
SHARE_PROTOCOLS = ('smb://', 'nfs://')
VIDEO_EXTENSIONS = ('.mkv', '.mp4', '.m4v', '.m2ts', '.mts', '.ts', '.avi', '.mov', '.wmv',
                    '.mpg', '.mpeg', '.vob', '.iso', '.webm')
MIN_AUTO_BYTES = 1_000_000_000
MIN_FOUND_BYTES = 256 * 1024 ** 2
READ_CHUNK = 1024 ** 2
READ_LIMIT_BYTES = 64 * 1024 ** 3
READ_LIMIT_SECONDS = 20 * 60
SEARCH_LIMITS = {'depth': 3, 'folders': 200, 'files': 2000, 'seconds': 15}
SHARE_RESULT = {'no_timing': 33772, 'no_traffic': 33773, 'too_slow': 33774, 'not_onboard': 33775}
HEALTH = {'healthy': 33621, 'corruption': 33622, 'unknown': 33623,
          'insufficient_traffic': 33624, 'link_down': 33625,
          'unsupported': 33626, 'calibrating': 33627, 'reconnecting': 33662}
PHASE = {'starting': 33627, 'scanning': 33632, 'verifying_send': 33633,
         'verifying_receive': 33634, 'saving': 33635,
         'clearing': 33656, 'restoring': 33658, 'verification_failed': 33660,
         'diagnosing': 33663, 'resolving': 33674,
         'public_scanning': 33683, 'public_verifying': 33684,
         'public_recovering': 33685, 'manual_saving': 33691,
         'checking_server': 33790, 'share_checking': 33768, 'share_scanning': 33632,
         'share_verifying': 33769}


def request(action, **kwargs):
    payload = dict(kwargs, version=1, action=action)
    with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as client:
        client.settimeout(3)
        client.connect(SOCKET_PATH)
        client.sendall(json.dumps(payload).encode())
        message = client.recv(8193)
    if len(message) > 8192:
        raise ValueError('Calibration service response is too large')
    response = json.loads(message)
    if not isinstance(response, dict):
        raise ValueError(oe._(33647))
    if response.get('version') != 1 or response.get('ok') is not True:
        raise ValueError(response.get('error', oe._(33647)))
    return response


def timing_values(status):
    if status.get('busy'):
        return oe._(33742), oe._(33759)
    if status.get('supported') is False:
        return oe._(33626), oe._(33626)
    timing = status.get('timing')
    if timing is None:
        return oe._(33647), oe._(33647)
    index, state = timing['index'], timing['state']
    if type(index) is not int or not 0 <= index <= 31 or type(timing['factory']) is not bool:
        raise ValueError('Invalid Ethernet timing status')
    current = oe._(33712 if timing['factory'] else 33711) % index
    profile = status['profile']
    saved = profile.get('configured_index')
    if saved is not None and (type(saved) is not int or not 0 <= saved <= 31):
        raise ValueError('Invalid saved Ethernet timing')
    if state == 'pending':
        value, info = oe._(33738), oe._(33744) % current
    elif state == 'failed':
        value, info = oe._(33739), oe._(33745) % current
    elif state == 'temporary':
        value, info = oe._(33737) % index, oe._(33746) % current
    elif state == 'applied':
        info = oe._(33743) % current
        if saved is None:
            value = oe._(33734) % index if timing['factory'] else oe._(33740) % index
            if profile['state'] != 'not_saved':
                value = oe._(33741) % current
        elif profile['state'] == 'applied' and saved == index and not timing['factory']:
            value = oe._(33733) % index
        else:
            value = oe._(33736 if timing['factory'] else 33735) % (index, saved)
    else:
        raise ValueError('Invalid Ethernet application state')
    if saved is None:
        info += '\n' + oe._(33748 if profile['state'] == 'not_saved' else 33749)
    else:
        info += '\n' + oe._(33747) % saved
        applied = state == 'applied' and profile['state'] == 'applied' and saved == index and not timing['factory']
        info += '\n' + oe._(33750 if applied else 33752 if state in ('pending', 'failed') else 33751)
        kind = profile.get('kind', 'lan_gigabit')
        verified = status.get('last_verification')
        if kind == 'manual_unverified':
            info += '\n' + oe._(33753)
        elif kind == SHARE_KIND:
            if verified and verified.get('kind') == kind and verified.get('index') == saved and (
                    'receive_bps' in verified):
                info += '\n' + oe._(33782) % int(verified['receive_bps'] / 1_000_000)
            else:
                info += '\n' + oe._(33783)
        elif kind == 'public_error_checked':
            info += '\n' + oe._(33757 if profile.get('traffic_backend') ==
                                      'cloudflare_https_experimental' else 33756)
        elif kind == 'lan_gigabit':
            if verified and verified.get('kind', 'lan_gigabit') == kind and verified.get('index', saved) == saved and (
                    'send_bps' in verified and 'receive_bps' in verified):
                info += '\n' + oe._(33755) % (verified['send_bps'] / 1_000_000,
                                              verified['receive_bps'] / 1_000_000)
            else:
                info += '\n' + oe._(33754)
        if profile.get('margin') == 'reduced':
            info += '\n' + oe._(33650)
        info += '\n' + oe._(33758)
    if status.get('application_error'):
        info += '\n' + oe._(33655)
    return value, info


def row_values(status):
    state = status['health']['state']
    color = ('red' if state == 'corruption' or status.get('application_error') else
             'green' if state == 'healthy' else 'orange')
    health = oe._(33655) if status.get('application_error') else oe._(HEALTH.get(state, 33623))
    current, _ = timing_values(status)
    return {'CalibrationHealth': '[COLOR %s]%s[/COLOR]' % (color, health),
            'CalibrationTiming': current}


def menu_status(with_help=False):
    try:
        status = request('status')
        values, info = row_values(status), timing_values(status)[1]
    except (OSError, ValueError, KeyError, TypeError) as error:
        log.log('Ethernet calibration status unavailable: %s' % error, log.ERROR)
        values = {name: oe._(33647) for name in ('CalibrationHealth', 'CalibrationTiming')}
        info = oe._(33647)
    return (values, info) if with_help else values


def refresh_rows(window, stop=None):
    rows = window.calibration_rows
    if not rows or stop is not None and stop.is_set():
        return
    values, info = menu_status(with_help=True)
    if window.calibration_rows is not rows or stop is not None and stop.is_set():
        return
    # Retain constructed items, never borrowed native wrappers from a resettable list.
    for entry, item in tuple(rows.items()):
        item.setProperty('value', values[entry])
        if entry == 'CalibrationTiming':
            item.setProperty('InfoText', info)
    position = window.calibration_positions.get('CalibrationTiming')
    if position is not None and window.visible and window.getFocusId() == position[0]:
        control = window.getControl(position[0])
        selected = control.getSelectedPosition()
        if selected == position[1] and window.calibration_rows is rows and (
                stop is None or not stop.is_set()):
            window.setProperty('InfoText', info)


class NumericEntry(xbmcgui.WindowXMLDialog):
    def __init__(self, *args, **kwargs):
        self.heading = kwargs['heading']
        self.kind = kwargs['kind']
        self.value = kwargs['default']
        self.octets = self.value.split('.') if self.kind == 3 else []
        self.block = 0
        self.dirty = False
        self.result = None
        self.minimum = kwargs.get('minimum', 1)
        self.maximum = kwargs.get('maximum', 65535)
        self.error = 33693 if (self.minimum, self.maximum) == (0, 31) else 33673

    def onInit(self):
        self.getControl(1).setLabel(oe._(self.heading))
        self.getControl(20).setVisible(self.kind == 3)
        self.getControl(22).setVisible(self.kind == 3)
        for identifier, label in ((20, 33670), (22, 33671), (23, 33672)):
            self.getControl(identifier).setLabel(oe._(label))
        self.render()

    def render(self):
        text = self.value
        if self.kind == 3:
            text = '.'.join('[COLOR yellow]%s[/COLOR]' % value if index == self.block else value
                            for index, value in enumerate(self.octets))
        self.getControl(4).setLabel(text)

    def number(self, digit):
        self.getControl(5).setLabel('')
        if self.kind == 3:
            value = int(self.octets[self.block]) * 10 + digit if self.dirty else digit
            if value > 255:
                self.getControl(5).setLabel(oe._(33673))
                return
            self.octets[self.block] = str(value)
            self.dirty = True
        else:
            text = self.value + str(digit) if self.dirty else str(digit)
            if len(text) > 5:
                self.getControl(5).setLabel(oe._(33673))
                return
            self.value = text
            self.dirty = True
        self.render()

    def move(self, direction):
        if self.kind == 3:
            self.block = max(0, min(3, self.block + direction))
            self.dirty = False
            self.render()

    def delete(self):
        if self.kind == 3:
            if not self.dirty and self.block:
                self.block -= 1
            self.octets[self.block] = self.octets[self.block][:-1] or '0'
        else:
            self.value = self.value[:-1]
        self.dirty = True
        self.getControl(5).setLabel('')
        self.render()

    def confirm(self):
        value = '.'.join(self.octets) if self.kind == 3 else self.value
        try:
            if self.kind == 3:
                address = ipaddress.IPv4Address(value)
                if address.is_unspecified:
                    raise ValueError('Unspecified address')
            elif not value.isdecimal() or not self.minimum <= int(value) <= self.maximum:
                raise ValueError('Invalid numeric value')
        except ValueError:
            self.getControl(5).setLabel(oe._(self.error))
            return
        self.result = value
        self.close()

    def onClick(self, identifier):
        if 10 <= identifier <= 19:
            self.number(identifier - 10)
        elif identifier == 20:
            self.move(-1)
        elif identifier == 22:
            self.move(1)
        elif identifier == 23:
            self.delete()
        elif identifier == 21:
            self.confirm()
        elif identifier == 24:
            self.result = None
            self.close()

    def onAction(self, action):
        identifier = action.getId()
        if identifier in (9, 10, 92):
            self.result = None
            self.close()
        elif 58 <= identifier <= 67:
            self.number(identifier - 58)
        elif identifier == 110:
            self.delete()
        elif identifier == 135:
            self.confirm()
        elif identifier == 14:
            self.move(1)
        elif identifier == 15:
            self.move(-1)


def prompt(heading, input_type, default, minimum=1, maximum=65535):
    bounds = {} if (minimum, maximum) == (1, 65535) else dict(minimum=minimum, maximum=maximum)
    dialog = NumericEntry('service-CoreELEC-Ethernet-Numeric.xml', oe.__cwd__, 'Default',
                          heading=heading, kind=input_type, default=default, **bounds)
    dialog.doModal()
    return dialog.result


def share_result_message(state):
    phase = state['phase']
    if phase == 'complete':
        if not state.get('changed', True):
            return oe._(33776)
        return oe._(33771) % int(state.get('receive_bps', 0) / 1_000_000)
    if phase == 'cancelled':
        return oe._(33777)
    reason = state.get('reason')
    if reason in SHARE_RESULT:
        return oe._(SHARE_RESULT[reason])
    if reason == 'unreachable':
        return oe._(33778)
    return result_message(state)


def result_message(state):
    phase = state['phase']
    if phase == 'complete':
        text = oe._(33646)
        if state.get('profile', {}).get('margin') == 'reduced':
            text += '\n' + oe._(33650)
        return text
    if phase == 'public_complete':
        return oe._(33705 if state.get('traffic_backend',
                    state.get('profile', {}).get('traffic_backend')) ==
                    'cloudflare_https_experimental' else 33682)
    if phase == 'manually_set':
        return oe._(33692) % state['index']
    if phase in ('cleared', 'restored', 'cancelled'):
        return oe._({'cleared': 33657, 'restored': 33661, 'cancelled': 33648}[phase])
    if phase == 'diagnostic_complete':
        return oe._({'no_errors': 33664, 'corruption': 33665,
                     'inconclusive': 33666}[state['diagnostic']['state']])
    if phase in ('inconclusive', 'corruption', 'failed'):
        text = oe._({'inconclusive': 33729, 'corruption': 33731, 'failed': 33730}[phase])
        if state.get('error'):
            text += '\n' + state['error']
        return text
    return oe._(33647)


def progress_values(state, cancelled=False):
    phase = state['phase']
    lines = [oe._(PHASE.get(phase, 33627))]
    percent = 0
    if type(state.get('candidate')) is int:
        if 'candidate_number' in state:
            lines.append(oe._(33721) % (state['candidate'], state['candidate_number'],
                                       state['candidate_total']))
        else:
            lines.append(oe._(33711) % state['candidate'])
    if 'verification_round' in state:
        lines[0] += ' / ' + oe._(33651) % (state['verification_round'], state['verification_rounds'])
    activity = state.get('activity')
    if activity == 'reconnecting':
        remaining = state.get('recovery_remaining_seconds')
        lines.append(oe._(33724) % max(0, int(remaining + .999)) if remaining is not None
                     else oe._(33662))
    elif activity in ('applying', 'connecting'):
        lines.append(oe._(33723 if activity == 'applying' else 33725))
    if 'target_bytes' in state and state['target_bytes'] > 0:
        lines.append(oe._(33726) % (state['received_bytes'] / 1_000_000,
                                   state['target_bytes'] / 1_000_000))
        percent = min(99, int(100 * state['received_bytes'] / state['target_bytes']))
    if activity in ('traffic', 'receiving'):
        traffic = oe._(33727) % (int(state.get('traffic_seconds', 0)), state['traffic_target_seconds'])
        if 'target_bytes' in state:
            lines[-1] += ' / ' + traffic
        else:
            lines.append(traffic)
    elapsed = max(0, int(state.get('elapsed_seconds', 0)))
    lines.append(oe._(33722) % (elapsed // 60, elapsed % 60))
    if state.get('server'):
        lines[-1] += ' / ' + state['server']
    if cancelled:
        lines = [oe._(33728), lines[-1]]
    return percent, '\n'.join(lines)


def share_progress_values(state, cancelled=False):
    """Short progress text for Fix Ethernet: one status line and a rough time left."""
    if cancelled:
        return 0, oe._(33728)
    phase = state['phase']
    number, total = state.get('candidate_number'), state.get('candidate_total')
    if phase == 'share_scanning' and type(number) is int and type(total) is int and total > 0:
        line = oe._(33767) % (number, total)
        percent = min(80, int(80 * (number - 1) / total))
        remaining = (total - number + 1) * 10 + 60
    elif phase in ('share_verifying', 'verification_failed', 'saving'):
        line = oe._(33769)
        percent, remaining = 85, 40
    else:
        line = oe._(33768)
        percent, remaining = 0, None
    if remaining is None:
        return percent, line
    minutes = (remaining + 59) // 60
    return percent, line + '\n' + (oe._(33770) % minutes if minutes > 1 else oe._(33787))


def progress(reader=None):
    dialog = xbmcgui.DialogProgress()
    dialog.create(oe._(TITLE), oe._(33768 if reader else 33627))
    monitor = xbmc.Monitor()
    cancelled = False
    closed = False
    try:
        while not monitor.abortRequested():
            state = request('status')
            if not state['busy']:
                dialog.close()
                closed = True
                message = share_result_message(state) if reader else result_message(state)
                xbmcgui.Dialog().ok(oe._(TITLE), message)
                return
            if reader is not None:
                try:
                    request('traffic', bytes=reader.total)
                except ValueError as error:
                    log.log('Share traffic report skipped: %s' % error, log.DEBUG)
            can_cancel = state['phase'] not in ('clearing', 'restoring', 'manual_saving')
            if dialog.iscanceled() and not cancelled and can_cancel:
                request('cancel')
                cancelled = True
            if reader is not None:
                percent, message = share_progress_values(state, cancelled)
            else:
                percent, message = progress_values(state, cancelled)
            dialog.update(percent, message)
            if monitor.waitForAbort(0.25):
                if can_cancel:
                    request('cancel')
                return
        request('cancel')
    finally:
        if not closed:
            dialog.close()


def masked(path):
    return re.sub(r'(?<=://)[^/@]*@', '***@', path)


def is_share(path):
    return isinstance(path, str) and path.lower().startswith(SHARE_PROTOCOLS)


def file_size(path):
    try:
        return int(xbmcvfs.Stat(path).st_size())
    except Exception as error:
        log.log('Cannot stat %s: %s' % (masked(path), error), log.DEBUG)
        return 0


def recent_share_files(limit=20):
    """Most recently played SMB/NFS files from Kodi's newest video database, read-only."""
    folder = xbmcvfs.translatePath('special://database/')
    try:
        names = os.listdir(folder)
    except OSError:
        return []
    found = [(int(match.group(1)), name) for name in names
             for match in [re.fullmatch(r'MyVideos(\d+)\.db', name)] if match]
    if not found:
        return []
    database = Path(folder, max(found)[1])
    query = ("SELECT path.strPath, files.strFilename FROM files JOIN path ON files.idPath = path.idPath "
             "WHERE files.lastPlayed IS NOT NULL AND files.lastPlayed != '' AND "
             "(path.strPath LIKE 'smb://%' OR path.strPath LIKE 'nfs://%') "
             "ORDER BY files.lastPlayed DESC LIMIT ?")
    try:
        with closing(sqlite3.connect(database.as_uri() + '?mode=ro', uri=True, timeout=2)) as db:
            rows = db.execute(query, (limit,)).fetchall()
    except sqlite3.Error as error:
        log.log('Video database unavailable: %s' % error, log.WARNING)
        return []
    return [parent + name for parent, name in rows
            if isinstance(parent, str) and isinstance(name, str) and name and
            not name.startswith('stack://') and is_share(parent)]


def network_sources():
    """SMB/NFS video source roots from Kodi's sources.xml."""
    try:
        tree = ET.parse(xbmcvfs.translatePath('special://profile/sources.xml'))
    except (OSError, ET.ParseError):
        return []
    return [node.text for node in tree.findall('./video/source/path') if is_share(node.text)]


def largest_video(root, deadline, stop=None):
    """Bounded breadth-first walk of one source; returns the largest video file or None."""
    best, best_size = None, MIN_FOUND_BYTES - 1
    queue, folders, files = [(root, 0)], 0, 0
    while queue and folders < SEARCH_LIMITS['folders'] and files < SEARCH_LIMITS['files']:
        if time.monotonic() > deadline or stop is not None and stop():
            break
        folder, depth = queue.pop(0)
        folders += 1
        try:
            subfolders, names = xbmcvfs.listdir(folder)
        except Exception as error:
            log.log('Cannot list %s: %s' % (masked(folder), error), log.DEBUG)
            continue
        base = folder if folder.endswith('/') else folder + '/'
        for name in names:
            if files >= SEARCH_LIMITS['files'] or time.monotonic() > deadline:
                break
            if not name.lower().endswith(VIDEO_EXTENSIONS):
                continue
            files += 1
            size = file_size(base + name)
            if size > best_size:
                best, best_size = base + name, size
        if depth < SEARCH_LIMITS['depth']:
            queue.extend((base + name + '/', depth + 1) for name in subfolders)
    return best


def choose_file(stop=None):
    """Pick a test file: recent network file of 1 GB or more, else the largest video in its source."""
    recent = recent_share_files()
    for path in recent:
        if stop is not None and stop():
            return None
        if xbmcvfs.exists(path) and file_size(path) >= MIN_AUTO_BYTES:
            return path
    sources = network_sources()
    owners = [root for path in recent for root in sources if path.startswith(root)]
    deadline = time.monotonic() + SEARCH_LIMITS['seconds']
    for root in dict.fromkeys(owners + sources):
        found = largest_video(root, deadline, stop)
        if found is not None:
            return found
        if time.monotonic() > deadline:
            break
    return None


def share_address(path):
    """IPv4 address of the share host, so the service can check it uses onboard Ethernet."""
    host = urllib.parse.urlsplit(path).hostname
    if not host:
        return None
    try:
        return socket.getaddrinfo(host, None, socket.AF_INET, socket.SOCK_STREAM)[0][4][0]
    except (OSError, IndexError):
        return None


class ShareReader(threading.Thread):
    """Reads the chosen file through Kodi's VFS and counts bytes; never writes."""

    def __init__(self, path):
        super().__init__(daemon=True)
        self.path = path
        self.total = 0
        self.stopping = threading.Event()
        self.accessible = threading.Event()

    def run(self):
        started = time.monotonic()
        while (not self.stopping.is_set() and self.total < READ_LIMIT_BYTES and
               time.monotonic() - started < READ_LIMIT_SECONDS):
            before = self.total
            handle = None
            try:
                handle = xbmcvfs.File(self.path)
                # A badly timed link can stall bulk reads for tens of seconds, so an opened
                # file is enough to start; trying timings is what makes the reads flow.
                if handle.size() > 0:
                    self.accessible.set()
                while not self.stopping.is_set() and self.total < READ_LIMIT_BYTES:
                    data = handle.readBytes(READ_CHUNK)
                    if not data:
                        break
                    self.total += len(data)
                    self.accessible.set()
            except Exception as error:
                log.log('Share read interrupted for %s: %s' % (masked(self.path), error), log.DEBUG)
            finally:
                if handle is not None:
                    handle.close()
            if self.total == before:
                self.stopping.wait(0.5)

    def ready(self, seconds=45):
        return self.accessible.wait(seconds)

    def stop(self):
        self.stopping.set()


def pause_playback():
    player = xbmc.Player()
    if player.isPlaying() and not xbmc.getCondVisibility('Player.Paused'):
        player.pause()


@log.log_function()
def open_dialog():
    """One-tap Fix Ethernet: read a movie from the user's share while timings are tried."""
    reader = None
    try:
        status = request('status')
        if status['busy']:
            progress()
            return
        if not status['supported']:
            xbmcgui.Dialog().ok(oe._(TITLE), oe._(33626))
            return
        dialog = xbmcgui.Dialog()
        while True:
            choice = dialog.yesnocustom(oe._(TITLE), oe._(33761), oe._(33763), oe._(33781), oe._(33762))
            if choice == 2:
                dialog.textviewer(oe._(TITLE), oe._(33764))
                continue
            if choice != 1:
                return
            break
        searching = xbmcgui.DialogProgress()
        searching.create(oe._(TITLE), oe._(33768))
        try:
            path = choose_file(searching.iscanceled)
            if searching.iscanceled():
                return
        finally:
            searching.close()
        if path is None:
            path = dialog.browse(1, oe._(33765), 'video')
            if not path:
                return
            if not is_share(path):
                dialog.ok(oe._(TITLE), oe._(33784))
                return
        log.log('Fix Ethernet test file: %s' % masked(path), log.INFO)
        pause_playback()
        reader = ShareReader(path)
        reader.start()
        if not reader.ready():
            dialog.ok(oe._(TITLE), oe._(33766))
            return
        address = share_address(path)
        options = {'address': address} if address else {}
        request('start', backend='share', **options)
        progress(reader=reader)
    except (OSError, ValueError, KeyError, TypeError) as error:
        log.log('Fix Ethernet failed: %s' % error, log.ERROR)
        xbmcgui.Dialog().ok(oe._(TITLE), str(error))
    finally:
        if reader is not None:
            reader.stop()


class CorruptionWatch:
    """Offers Fix Ethernet once when packet errors appear; never starts a test by itself."""

    def __init__(self):
        self.last = None
        self.pending = False

    def enabled(self):
        return oe.read_setting('ethernet', 'calibration_prompt') != 'never'

    def poll(self):
        try:
            status = request('status')
        except (OSError, ValueError) as error:
            log.log('Ethernet health unavailable: %s' % error, log.DEBUG)
            return
        if not status.get('supported') or status.get('busy'):
            self.last = None
            return
        state = status.get('health', {}).get('state')
        if state == 'corruption' and self.last != 'corruption' and self.enabled():
            self.pending = True
            if xbmc.Player().isPlaying():
                ui_tools.notification(oe._(33779))
        self.last = state
        if self.pending and not xbmc.Player().isPlaying():
            self.pending = False
            if not self.enabled():
                return
            choice = xbmcgui.Dialog().yesnocustom(oe._(TITLE), oe._(33780), oe._(33786),
                                                  oe._(33785), oe._(33788))
            if choice == 2:
                oe.write_setting('ethernet', 'calibration_prompt', 'never')
            elif choice == 1:
                open_dialog()


def watch(monitor, interval=30):
    watcher = CorruptionWatch()
    while not monitor.waitForAbort(interval):
        watcher.poll()


@log.log_function()
def open_manual_dialog():
    try:
        status = request('status')
        if status['busy']:
            progress()
            return
        if not status['supported']:
            xbmcgui.Dialog().ok(oe._(TITLE), oe._(33626))
            return
        current = status.get('timing', {}).get('index', status['profile'].get('index'))
        default = str(current) if type(current) is int and 0 <= current <= 31 else ''
        text = prompt(33688, 0, default, minimum=0, maximum=31)
        if text is None:
            return
        index = int(text)
        if not 0 <= index <= 31:
            raise ValueError(oe._(33693))
        if not xbmcgui.Dialog().yesno(oe._(33686), oe._(33687)):
            return
        request('manual', index=index, consent=True)
        progress()
    except (OSError, ValueError, KeyError, TypeError) as error:
        log.log('Manual Ethernet timing failed: %s' % error, log.ERROR)
        xbmcgui.Dialog().ok(oe._(TITLE), str(error))


@log.log_function()
def open_advanced():
    try:
        status = request('status')
        if status['busy']:
            progress()
            return
        if not status['supported']:
            xbmcgui.Dialog().ok(oe._(TITLE), oe._(33626))
            return
        dialog = xbmcgui.Dialog()
        action = dialog.select(oe._(TITLE),
                               [oe._(33636), oe._(33637), oe._(33638), oe._(33686)])
        if action < 0:
            return
        if action == 3:
            open_manual_dialog()
            return
        if action in (1, 2):
            if not dialog.yesno(oe._(TITLE), oe._(33639)):
                return
            request('restore' if action == 1 else 'clear')
            progress()
            return
        mode = dialog.select(oe._(33640), [oe._(33641), oe._(33642), oe._(33700)])
        if mode < 0:
            return
        if mode == 2:
            if not dialog.yesno(oe._(TITLE), oe._(33703)):
                return
            request('start', public=True, consent=True, backend='cloudflare_https_experimental')
            progress()
            return
        public = mode == 1
        preset = None
        selected_port = None
        server = None
        if public:
            catalogue = status['public_catalogue']
            regions = catalogue['regions']
            region = dialog.select(oe._(33675) % catalogue['source_date'],
                                   regions + [oe._(33669)])
            if region < 0:
                return
            if region < len(regions):
                servers = []
                offset = 0
                while offset is not None:
                    page = request('catalogue', region=regions[region], offset=offset)
                    servers.extend(page['servers'])
                    following = page['next_offset']
                    if following is not None and (type(following) is not int or following <= offset):
                        raise ValueError('Invalid public directory page')
                    offset = following
                labels = [entry['label'] + ' (' + entry['hostname'] + ') - ' +
                          (oe._(33679) if entry['unsupported_reason'] else entry['status'])
                          for entry in servers]
                selected = dialog.select(oe._(33668), labels)
                if selected < 0:
                    return
                server = servers[selected]
                if server['unsupported_reason']:
                    dialog.ok(oe._(TITLE), server['unsupported_reason'])
                    return
                preset = server['id']
                ports = list(range(server['port_first'], server['port_last'] + 1))
                if len(ports) > 1:
                    selected = dialog.select(oe._(33676), [str(port) for port in ports],
                                             preselect=ports.index(server['port']))
                    if selected < 0:
                        return
                    selected_port = ports[selected]
                else:
                    selected_port = ports[0]
        message = oe._(33643 if public else 33667)
        if server is not None:
            message += '\n' + (oe._(33678) % status['public_catalogue']['source_date'])
            if server['status'].startswith('OOS'):
                message += '\n' + (oe._(33677) % server['status'])
        if not dialog.yesno(oe._(TITLE), message):
            return
        if preset is not None:
            request('start', preset=preset, port=selected_port, public=True, consent=True)
            progress()
            return
        address = prompt(33644, 3, '0.0.0.0')
        if not address:
            return
        port = prompt(33645, 0, '5201')
        if not port:
            return
        request('start', address=address, port=int(port), public=public, consent=public)
        progress()
    except (OSError, ValueError, KeyError, TypeError) as error:
        log.log('Ethernet calibration request failed: %s' % error, log.ERROR)
        xbmcgui.Dialog().ok(oe._(TITLE), str(error))
