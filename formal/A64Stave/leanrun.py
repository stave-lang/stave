import collections, os, re, signal, subprocess, sys, threading, time

FORMAL = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBRARY = os.path.join(FORMAL, '.lake', 'build', 'lib', 'lean')
LIMIT = 'A64_BLOCK_LIMIT'
STEP = 1
PROC = os.path.isdir('/proc/self')
FULL = re.compile(r'out of memory|excessive memory|bad_alloc')
Done = collections.namedtuple('Done', 'stdout stderr returncode late')
turn, guard, live = threading.Lock(), None, set()


def sid_of(pid):
    try:
        return os.getsid(pid)
    except OSError:
        return -1


def members(session):
    out = []
    if not PROC:
        r = subprocess.run(['ps', '-A', '-o', 'pid=,pgid=,rss=,stat='], stdin=subprocess.DEVNULL, capture_output=True, text=True)
        for l in r.stdout.splitlines():
            parts = l.split()
            if len(parts) >= 4 and not parts[3].startswith('Z'):
                p, g, k = int(parts[0]), int(parts[1]), int(parts[2])
                if g == session or sid_of(p) == session:
                    out.append((p, g, k))
        return out
    for p in os.listdir('/proc'):
        if not p.isdigit():
            continue
        try:
            with open(f'/proc/{p}/stat', errors='replace') as f:
                state, _, group, root = f.read().rpartition(')')[2].split()[:4]
            if int(root) != session or state == 'Z':
                continue
            with open(f'/proc/{p}/status', errors='replace') as f:
                size = sum(int(l.split()[1]) for l in f if l.startswith(('RssAnon:', 'RssShmem:')))
        except (OSError, ValueError, IndexError):
            continue
        out.append((int(p), int(group), size))
    return out


def resident(session):
    return sum(k for _, _, k in members(session)) // 1024


def end(session):
    for g in {session, *(g for _, g, _ in members(session))}:
        try:
            os.killpg(g, signal.SIGKILL)
        except OSError:
            pass


def told(sign, session):
    global guard
    with turn:
        (live.add if sign == '+' else live.discard)(session)
        text = f'{sign}{session}\n'
        try:
            if guard is None or guard.poll() is not None:
                guard = subprocess.Popen([sys.executable, '-I', '-S', '-B', os.path.abspath(__file__)], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, text=True, start_new_session=True)
                text = ''.join(f'+{s}\n' for s in live)
            guard.stdin.write(text)
            guard.stdin.flush()
        except OSError:
            guard = None


def run(argv, seconds=None, memory=0, input=None, **more):
    p = subprocess.Popen(argv, stdin=subprocess.DEVNULL if input is None else subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors='replace', start_new_session=True, **more)
    last, late = None if seconds is None else time.monotonic() + seconds, ''
    told('+', p.pid)
    try:
        while True:
            try:
                out, err = p.communicate(input, timeout=min(STEP, max(0.01, last - time.monotonic())) if last is not None and not late else STEP)
                return Done(out, err, None if late else p.returncode, late)
            except subprocess.TimeoutExpired:
                input = None
            if not late:
                late = 'time' if last is not None and time.monotonic() >= last else 'memory' if memory and resident(p.pid) > memory else ''
            if late:
                end(p.pid)
    finally:
        end(p.pid)
        if p.returncode is None:
            p.wait()
        told('-', p.pid)


def full(out, code):
    return code is not None and (code < 0 or code != 0 and bool(FULL.search(out)))


def lean(words, seconds, memory=0, threads=0, binary='lean', more=''):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([LIBRARY, *([more] if more else [])]), **({'LEAN_NUM_THREADS': str(threads)} if threads else {}))
    r = run([binary, *(['-M', str(memory)] if memory else []), *words], seconds, memory, env=env, cwd=FORMAL)
    return r._replace(returncode=None, late='memory') if full(r.stdout + r.stderr, r.returncode) else r


def why(r, seconds, memory):
    return 'no answer, probably over the limit of the memory' + f' of {memory} MB' * bool(memory) if r.late == 'memory' else f'no answer in {seconds} s'


def watch():
    for l in sys.stdin:
        (live.add if l[0] == '+' else live.discard)(int(l[1:]))
    for s in live:
        end(s)


if __name__ == '__main__':
    watch()
