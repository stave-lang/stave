"""Runtime fault handling against what only another process can do (stage1-guards.sh `faults`)."""

import ctypes
import os
import platform
import resource
import signal
import struct
import subprocess
import sys
import time

libc = ctypes.CDLL(None, use_errno=True)
libc.syscall.restype = ctypes.c_long
A64_HOST = platform.machine() == "aarch64"
SYS_TGKILL = 131 if A64_HOST else 234
SYS_RT_SIGQUEUEINFO = 138 if A64_HOST else 129
SYS_ARCH_PRCTL = 158
SYS_SCHED_GETAFFINITY = 123 if A64_HOST else 204
SYS_PPOLL = 73 if A64_HOST else 271
SYS_SIGALTSTACK = 132 if A64_HOST else 131
RUNNER = sys.argv[2:]
A64 = A64_HOST or bool(RUNNER)
EPERM = 1
ENOMEM = 12
EINVAL = 22
LIMIT = 60
# the status of a child whose seccomp filter could not be armed (seccomp_run)
UNARMED = 125

failed = False


def check(name, ok, why):
    global failed
    if ok:
        print(f"ok {name}")
    else:
        failed = True
        print(f"FAIL {name}: {why}")


def skip(name, why):
    print(f"skip {name}: {why}")


def started(path):
    """The program at path, once it printed `ready`."""
    p = subprocess.Popen(RUNNER + [path], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    line = p.stdout.readline()
    if line != b"ready\n":
        p.kill()
        raise RuntimeError(f"{path}: printed {line!r}, not ready")
    return p


def ended(p):
    """(status, stderr) of p: the exit code, or -N for death by signal N."""
    try:
        _, err = p.communicate(timeout=LIMIT)
    except subprocess.TimeoutExpired:
        p.kill()
        _, err = p.communicate()
        return "timeout", err
    return p.returncode, err


def program_threads(pid):
    tids = sorted(int(t) for t in os.listdir(f"/proc/{pid}/task"))
    return tids[:1] + tids[2:] if RUNNER else tids


def thread_sigbus(d):
    # a SIGBUS sent to a spawned thread is raised again at that thread: the process dies by
    # SIGBUS, not by the SIGSEGV of the handler's own fault on a thread the signal missed
    got = []
    for _ in range(5):
        p = started(os.path.join(d, "ready_thread"))
        libc.syscall(SYS_TGKILL, p.pid, program_threads(p.pid)[1], signal.SIGBUS)
        st, err = ended(p)
        got.append(st)
        line_ok = b"signal: SIGBUS at " in err and b" (thread 1), sent by pid " + str(os.getpid()).encode() in err
        if not line_ok:
            break
    check("thread-sigbus", all(s == -signal.SIGBUS for s in got) and line_ok,
          f"statuses {got}, stderr {err[-300:]!r}")


def main_guard(pid):
    """The lowest PROT_NONE mapping of 64 KiB: the guard below main's stack."""
    for line in open(f"/proc/{pid}/maps"):
        span, perm = line.split()[:2]
        lo, hi = (int(x, 16) for x in span.split("-"))
        if perm == "---p" and hi - lo == 65536:
            return lo
    return None


def sent_segv_in_guard(d):
    # a sent SIGSEGV (si_code SI_QUEUE) whose si_addr word lies in main's guard is no overflow
    p = started(os.path.join(d, "ready_loop"))
    g = main_guard(p.pid)
    info = bytearray(128)
    struct.pack_into("iii", info, 0, signal.SIGSEGV, 0, -1)
    struct.pack_into("Q", info, 16, (g or 0) + 256)
    buf = (ctypes.c_char * len(info)).from_buffer(info)
    r = libc.syscall(SYS_RT_SIGQUEUEINFO, p.pid, signal.SIGSEGV, buf)
    st, err = ended(p)
    check("sent-segv-in-guard", g is not None and r == 0 and st == -signal.SIGSEGV
          and b"StackOverflow" not in err and b"signal: SIGSEGV at " in err,
          f"guard {g}, sigqueue {r}, status {st}, stderr {err[-300:]!r}")


def in_ppoll(pid):
    """Returns once pid waits in ppoll (its report found the pipe full), once it is gone, or
    after 10 s: True. False when this process may not read /proc/PID/syscall of its live child
    (yama ptrace_scope 3), so the moment cannot be seen: a drain then could come before the
    report's first write and pass on a runtime that drops it."""
    end = time.monotonic() + 10
    first = True
    while time.monotonic() < end:
        try:
            with open(f"/proc/{pid}/syscall") as f:
                if f.read().split(" ", 1)[0] == str(SYS_PPOLL):
                    return True
        except PermissionError:
            # a later refusal is the exited child's
            return not first
        except OSError:
            return True
        first = False
        time.sleep(0.01)
    return True


def full_pipe():
    """(read end, write end, bytes written): an O_NONBLOCK pipe filled until a write fails."""
    r, w = os.pipe2(os.O_NONBLOCK)
    filler = 0
    try:
        while True:
            filler += os.write(w, b"x" * 4096)
    except BlockingIOError:
        pass
    return r, w, filler


def drained(r):
    """All that the pipe at read end r holds until its last writer closes it."""
    os.set_blocking(r, True)
    got = b""
    while True:
        c = os.read(r, 65536)
        if not c:
            break
        got += c
    os.close(r)
    return got


def task_in_ppoll(pid):
    """A thread of pid that waits in ppoll (its line or report found the pipe full); None after
    10 s or once pid is gone; False when /proc/PID/task/TID/syscall may not be read."""
    end = time.monotonic() + 10
    while time.monotonic() < end:
        try:
            tids = os.listdir(f"/proc/{pid}/task")
        except OSError:
            return None
        for t in tids:
            try:
                with open(f"/proc/{pid}/task/{t}/syscall") as f:
                    if f.read().split(" ", 1)[0] == str(SYS_PPOLL):
                        return int(t)
            except PermissionError:
                return False
            except OSError:
                pass
        time.sleep(0.01)
    return None


def sent_while_waiting(d, name, argv, to_threads, tries=3 if RUNNER else 1):
    # SIGSEGV and SIGBUS sent while a fault's line waits for room on a full stderr: from the
    # thread that waits (to_threads False: kill, the process) or from every other thread
    # (tgkill, plus a process-wide SIGBUS). The handler blocks both from its entry on, so they
    # stay pending: the line comes out whole once the pipe drains and the fault's own SIGSEGV
    # ends the process, not the exit of a handler entered again.
    r, w, filler = full_pipe()
    p = subprocess.Popen(RUNNER + argv, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=w, preexec_fn=no_core)
    os.close(w)
    owner = task_in_ppoll(p.pid)
    if owner is False:
        p.kill()
        p.wait()
        os.close(r)
        skip(name, "/proc/PID/task/TID/syscall is not readable")
        return
    if owner is not None:
        if to_threads:
            for t in program_threads(p.pid):
                if t != owner:
                    libc.syscall(SYS_TGKILL, p.pid, t, signal.SIGSEGV)
            os.kill(p.pid, signal.SIGBUS)
        else:
            os.kill(p.pid, signal.SIGSEGV)
            os.kill(p.pid, signal.SIGBUS)
        # the signals reach the threads before the drain wakes the owner
        time.sleep(0.2)
    got = drained(r)
    try:
        st = p.wait(timeout=LIMIT)
    except subprocess.TimeoutExpired:
        p.kill()
        st = "timeout"
    tail = got[filler:]
    if owner is not None and st == -signal.SIGSEGV and not tail and tries > 1:
        print(f"skip {name}: the runner died before the program's line, {tries - 1} tries left")
        sent_while_waiting(d, name, argv, to_threads, tries - 1)
        return
    check(name, owner is not None and st == -signal.SIGSEGV and tail.count(b"signal: ") == 1
          and tail.startswith(b"signal: SIGSEGV at ") and tail.endswith(b"\n") and b"panic: " not in tail,
          f"waiting thread {owner}, status {st}, after the filler {tail[:300]!r}")


def sent_to_waiting_owner(d):
    sent_while_waiting(d, "sent-to-waiting-owner", [os.path.join(d, "fault_main")], False)


def sent_to_waiting_losers(d):
    sent_while_waiting(d, "sent-to-waiting-losers", [os.path.join(d, "fault_all")], True)


def trace_on_stuck_stderr(d):
    # dispatch trace lines on a full stderr that never drains: the first wait that times out
    # ends the waiting for the process, so the run takes about one wait, not one per line
    path = os.path.join(d, "dispatch_trace")
    env = dict(os.environ, STAVE_DISPATCH_TRACE="1")
    plain = subprocess.run(RUNNER + [path], stdin=subprocess.DEVNULL, capture_output=True, env=env, timeout=LIMIT)
    lines = plain.stderr.count(b"dispatch: ")
    if lines < 4:
        skip("trace-on-stuck-stderr", f"{lines} dispatch lines on this CPU")
        return
    r, w, _ = full_pipe()
    t0 = time.monotonic()
    try:
        p = subprocess.run(RUNNER + [path], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=w, env=env, timeout=LIMIT)
        st, out = p.returncode, p.stdout
    except subprocess.TimeoutExpired:
        st, out = "timeout", b""
    took = time.monotonic() - t0
    os.close(w)
    os.close(r)
    check("trace-on-stuck-stderr", plain.returncode == 0 and st == 0 and out == plain.stdout and took < 3.5,
          f"{lines} lines; plain {plain.returncode} {plain.stdout!r}, stuck {st} {out!r} after {took:.1f} s")


def fault_without_address(d):
    p = subprocess.run(RUNNER + [os.path.join(d, "fault_main"), "noncanonical"], stdin=subprocess.DEVNULL,
                       capture_output=True, timeout=LIMIT, preexec_fn=no_core)
    err = p.stderr
    where = b"address 0x0" if A64 else b"address unknown"
    check("fault-without-address", p.returncode == -signal.SIGSEGV and err.count(b"signal: ") == 1
          and b"signal: SIGSEGV at " in err and b" in main.main (thread 0), " + where + b", pc 0x" in err,
          f"status {p.returncode}, stderr {err[-300:]!r}")


def full_stderr(d, drain):
    # stderr on a full O_NONBLOCK pipe: the report waits for room (bounded) instead of dropping
    r, w, filler = full_pipe()
    t0 = time.monotonic()
    p = subprocess.Popen(RUNNER + [os.path.join(d, "unwrap_none")], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=w)
    os.close(w)
    got = b""
    seen = True
    if drain:
        seen = in_ppoll(p.pid)
        os.set_blocking(r, True)
        while True:
            c = os.read(r, 65536)
            if not c:
                break
            got += c
    try:
        st = p.wait(timeout=LIMIT)
    except subprocess.TimeoutExpired:
        p.kill()
        st = "timeout"
    took = time.monotonic() - t0
    if not drain:
        while True:
            try:
                c = os.read(r, 65536)
            except BlockingIOError:
                break
            if not c:
                break
            got += c
    os.close(r)
    tail = got[filler:]
    if drain and not seen:
        skip("full-stderr-drained", "/proc/PID/syscall is not readable")
    elif drain:
        check("full-stderr-drained", st == 101 and tail.startswith(b"panic: Unwrap at "),
              f"status {st}, after the filler {tail[:200]!r}")
    else:
        check("full-stderr-stuck", st == 101 and took < 10, f"status {st} after {took:.1f} s")


def seccomp_run(path, nr, arg1, errno):
    """(status, stderr) of path run under a filter failing syscall nr (with args[1] == arg1, if
    given) with errno."""
    PR_SET_NO_NEW_PRIVS, PR_SET_SECCOMP, MODE_FILTER = 38, 22, 2
    ALLOW, ERRNO = 0x7FFF0000, 0x00050000
    LD, JEQ, RET = 0x20, 0x15, 0x06

    def ins(code, k, jt=0, jf=0):
        return struct.pack("HBBI", code, jt, jf, k)

    if arg1 is None:
        prog = [ins(LD, 0), ins(JEQ, nr, 0, 1), ins(RET, ERRNO | errno), ins(RET, ALLOW)]
    else:
        prog = [ins(LD, 0), ins(JEQ, nr, 0, 3), ins(LD, 24), ins(JEQ, arg1, 0, 1),
                ins(RET, ERRNO | errno), ins(RET, ALLOW)]
    fbuf = ctypes.create_string_buffer(b"".join(prog))

    class Fprog(ctypes.Structure):
        _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]

    fp = Fprog(len(prog), ctypes.addressof(fbuf))

    def arm():
        if libc.prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 or libc.prctl(PR_SET_SECCOMP, MODE_FILTER, ctypes.byref(fp), 0, 0) != 0:
            os._exit(UNARMED)

    p = subprocess.Popen([path], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=arm)
    try:
        out, err = p.communicate(timeout=LIMIT)
    except subprocess.TimeoutExpired:
        p.kill()
        out, err = p.communicate()
        return "timeout", out, err
    return p.returncode, out, err


def refused_start(d, name, nr, errno, want):
    if RUNNER:
        skip(name, "a filter would stop the runner")
        return
    st, _, err = seccomp_run(os.path.join(d, "ready_loop"), nr, None, errno)
    if st == UNARMED and not err:
        skip(name, "seccomp filters are refused here")
        return
    check(name, st == 101 and err == want, f"status {st}, stderr {err[-300:]!r}")


def refused_thread_pointer(d):
    if A64:
        skip("refused-thread-pointer", "the thread pointer is set without a system call")
        return
    refused_start(d, "refused-thread-pointer", SYS_ARCH_PRCTL, EPERM,
                  b"panic: Assert at <unknown>:0:0 in runtime.start.entry (thread 0)\ncannot set the thread pointer (errno 1)\n")


def small_signal_stack(d):
    # sigaltstack's ENOMEM is a stack below the kernel's minimum: an Assert, no OutOfMemory
    refused_start(d, "small-signal-stack", SYS_SIGALTSTACK, ENOMEM,
                  b"panic: Assert at <unknown>:0:0 in runtime.start.entry (thread 0)\ncannot set the signal stack (errno 12)\n")


def narrow_affinity(d):
    # sched_getaffinity refuses a 128-byte buffer (more than 1,024 possible CPUs): the count is
    # the one a wide enough buffer gives
    if RUNNER:
        skip("narrow-affinity", "a filter would stop the runner")
        return
    path = os.path.join(d, "workers")
    plain = subprocess.run([path], stdin=subprocess.DEVNULL, capture_output=True, timeout=LIMIT)
    st, out, err = seccomp_run(path, SYS_SCHED_GETAFFINITY, 128, EINVAL)
    if st == UNARMED and not out and not err:
        skip("narrow-affinity", "seccomp filters are refused here")
        return
    check("narrow-affinity", plain.returncode == 0 and st == 0 and out == plain.stdout,
          f"plain {plain.returncode} {plain.stdout!r}, refused 128 bytes: {st} {out!r} {err[-200:]!r}")


def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def simultaneous_faults(d):
    # threads that fail at once: whichever owns the panicking word first ends the process with
    # its whole line or report, and no other thread's default action cuts it short. A runtime
    # that lets them race loses the line in a few runs to most, with the load.
    path = os.path.join(d, "fault_all")
    bad = []
    runs = [[path]] * 40 + [[path, "panic"]] * 40
    for i, argv in enumerate(runs):
        p = subprocess.run(RUNNER + argv, stdin=subprocess.DEVNULL, capture_output=True, timeout=LIMIT, preexec_fn=no_core)
        st, err = p.returncode, p.stderr
        lines = err.count(b"signal: SIGSEGV at ")
        reports = err.count(b"panic: Unwrap at ")
        whole = err.endswith(b"\n")
        if not ((st == -signal.SIGSEGV and lines == 1 and reports == 0 and whole)
                or (st == 101 and reports == 1 and lines == 0 and whole)):
            bad.append((i, st, err[-200:]))
    check("simultaneous-faults", not bad, f"{len(bad)} of {len(runs)} runs: {bad[:3]!r}")


def tmpfs_dir():
    """/dev/shm when it is a tmpfs mount (which stores any time_t), else None."""
    try:
        for line in open("/proc/mounts"):
            f = line.split()
            if len(f) > 2 and f[1] == "/dev/shm" and f[2] == "tmpfs":
                return "/dev/shm"
    except OSError:
        pass
    return None


def late_mtime(d):
    # a file time past what u64 nanoseconds hold (after 2554) is the largest u64, one before it
    # exact: no wrap to a small, plausible time
    t = tmpfs_dir()
    if t is None:
        skip("late-mtime", "no tmpfs at /dev/shm")
        return
    f = os.path.join(t, f"stave-faults-mtime-{os.getpid()}")
    got = []
    try:
        open(f, "wb").close()
        for sec, want in ((10000000000, 10000000000 * 10**9), (20000000000, 2**64 - 1)):
            os.utime(f, ns=(sec * 10**9, sec * 10**9))
            if os.stat(f).st_mtime_ns != sec * 10**9:
                skip("late-mtime", f"{t} does not keep the time {sec} s")
                return
            p = subprocess.run(RUNNER + [os.path.join(d, "mtime"), f], stdin=subprocess.DEVNULL, capture_output=True, timeout=LIMIT)
            got.append((sec, p.returncode, p.stdout, want))
    finally:
        try:
            os.unlink(f)
        except OSError:
            pass
    check("late-mtime", all(rc == 0 and out == f"mtime_ns {w}\n".encode() for _, rc, out, w in got), f"{got!r}")


if __name__ == "__main__":
    d = sys.argv[1]
    for t in (thread_sigbus, sent_segv_in_guard, lambda d: full_stderr(d, True),
              lambda d: full_stderr(d, False), refused_thread_pointer, small_signal_stack,
              narrow_affinity, simultaneous_faults, late_mtime, sent_to_waiting_owner,
              sent_to_waiting_losers, trace_on_stuck_stderr, fault_without_address):
        try:
            t(d)
        except Exception as e:
            failed = True
            print(f"FAIL {getattr(t, '__name__', 'check')}: {e!r}")
    sys.exit(1 if failed else 0)
