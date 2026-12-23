#!/bin/sh
exec python3 - "$@" <<'PY'
import os
import signal
import subprocess
import sys
import time

if len(sys.argv) != 3:
    sys.stderr.write("usage: sched.sh RUN_SH WEIGHTS_FILE\n")
    sys.exit(2)

run_sh = sys.argv[1]
weights_file = sys.argv[2]
jobs_env = os.environ.get("STAVE_JOBS", "")
total_jobs = max(1, int(jobs_env) if jobs_env.isdigit() and int(jobs_env) > 0 else (os.cpu_count() or 4))
serial = os.environ.get("STAVE_SCHED_SERIAL", "") == "1" or total_jobs <= 4
fail_fast = os.environ.get("STAVE_FAIL_FAST", "") == "1"

steps = []
with open(weights_file, "r", encoding="utf-8") as fh:
    for raw in fh:
        line = raw.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) < 3:
            sys.stderr.write(f"sched: bad line in {weights_file}: {line}\n")
            sys.exit(2)
        weight = int(parts[0])
        nom = int(parts[1])
        cmd = parts[2:]
        slots = max(1, min(total_jobs, int(round(nom * total_jobs / 16.0))))
        steps.append({"idx": len(steps), "weight": weight, "slots": slots, "cmd": cmd})

steps.sort(key=lambda s: (-s["weight"], s["idx"]))
log_dir = os.path.join("target", "check")
os.makedirs(log_dir, exist_ok=True)
for name in os.listdir(log_dir):
    if name.startswith("sched-") and name.endswith(".log"):
        try:
            os.remove(os.path.join(log_dir, name))
        except OSError:
            pass
times_path = os.path.join(log_dir, "times.tsv")
if not os.path.exists(times_path) or os.path.getsize(times_path) == 0:
    with open(times_path, "w", encoding="utf-8") as tf:
        tf.write("start_epoch\tstep\tseconds\trc\n")

running = []
pending = list(steps)
first_rc = 0
stop_requested = False
stop_sig = None


def kill_group(proc, sig):
    try:
        os.killpg(proc.pid, sig)
    except (ProcessLookupError, PermissionError):
        pass


def terminate_and_reap(entries):
    for entry in entries:
        if entry["proc"].poll() is None:
            kill_group(entry["proc"], signal.SIGTERM)
    deadline = time.time() + 2.0
    while time.time() < deadline:
        if all(e["proc"].poll() is not None for e in entries):
            break
        time.sleep(0.05)
    for entry in entries:
        if entry["proc"].poll() is None:
            kill_group(entry["proc"], signal.SIGKILL)
        try:
            entry["proc"].wait(timeout=1.0)
        except Exception:
            pass
        try:
            entry["log_file"].close()
        except Exception:
            pass


def on_signal(signum, _frame):
    global stop_requested, stop_sig
    stop_requested = True
    stop_sig = signum


for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
    signal.signal(sig, on_signal)


def start_step(step):
    log_path = os.path.join(log_dir, f"sched-{step['idx']}.log")
    lf = open(log_path, "w", encoding="utf-8", errors="replace")
    env = os.environ.copy()
    env["STAVE_JOBS"] = str(total_jobs if serial else step["slots"])
    t0 = time.time()
    proc = subprocess.Popen(
        [run_sh] + step["cmd"],
        stdout=lf,
        stderr=subprocess.STDOUT,
        env=env,
        start_new_session=True,
    )
    return {
        "step": step,
        "proc": proc,
        "log_file": lf,
        "log_path": log_path,
        "t0": t0,
    }


def finish_entry(entry):
    global first_rc
    entry["log_file"].close()
    rc = entry["proc"].returncode
    t0 = int(entry["t0"])
    elapsed = int(time.time() - entry["t0"])
    step = entry["step"]
    label = " ".join(step["cmd"])
    with open(times_path, "a", encoding="utf-8") as tf:
        tf.write(f"{t0}\t{step['cmd'][0]}\t{elapsed}\t{rc}\n")
    with open(entry["log_path"], "r", encoding="utf-8", errors="replace") as rf:
        sys.stdout.write(rf.read())
    sys.stdout.write(f"check-gates: {label}: exit {rc}, {elapsed} s\n")
    sys.stdout.flush()
    if rc != 0 and first_rc == 0:
        first_rc = rc


try:
    while pending or running:
        if stop_requested:
            break
        used = sum(e["step"]["slots"] for e in running)
        i = 0
        while i < len(pending) and not stop_requested:
            cand = pending[i]
            if not running or (not serial and used + cand["slots"] <= total_jobs):
                pending.pop(i)
                running.append(start_step(cand))
                used += cand["slots"]
                if serial:
                    break
            else:
                i += 1
        if stop_requested or not running:
            break
        still = []
        finished_any = False
        for entry in running:
            if entry["proc"].poll() is not None:
                finish_entry(entry)
                finished_any = True
                if fail_fast and first_rc != 0 and not stop_requested:
                    stop_requested = True
                    pending.clear()
            else:
                still.append(entry)
        running = still
        if running and not finished_any and not stop_requested:
            time.sleep(0.2)
finally:
    if running:
        terminate_and_reap(running)

if stop_sig is not None:
    sys.exit(128 + stop_sig)
sys.exit(first_rc)
PY
