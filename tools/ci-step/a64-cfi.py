#!/usr/bin/env python3
import os
import platform
import shutil
import signal
import struct
import subprocess
import sys

BTI_C = struct.pack("<I", 0xD503245F)
PACIASP = struct.pack("<I", 0xD503233F)
AUTIASP = struct.pack("<I", 0xD50323BF)
NOP = struct.pack("<I", 0xD503201F)
PT_LOAD = 1
PT_GNU_PROPERTY = 0x6474E553
PF_X = 1
NOTE = struct.pack("<III4sIII", 4, 16, 5, b"GNU\0", 0xC0000000, 4, 3)


def die(text):
    print(f"a64-cfi: {text}", file=sys.stderr)
    sys.exit(1)


def segments(b):
    if b[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", b, 18)[0] != 183:
        die("no 64-bit AArch64 ELF file")
    at = struct.unpack_from("<Q", b, 32)[0]
    size, count = struct.unpack_from("<HH", b, 54)
    for i in range(count):
        kind, flags, offset, _, _, filesz, _, align = struct.unpack_from("<IIQQQQQQ", b, at + i * size)
        yield kind, flags, offset, filesz, align


def note_at(b, name):
    found = [s for s in segments(b) if s[0] == PT_GNU_PROPERTY]
    if len(found) != 1:
        die(f"{name}: {len(found)} PT_GNU_PROPERTY segments, not 1")
    _, _, offset, filesz, align = found[0]
    if align != 8 or filesz != 32 or offset % 8 != 0 or b[offset : offset + 28] != NOTE:
        die(f"{name}: the property note is not BTI and PAC: {b[offset:offset + filesz].hex()}")
    return offset


def words(b, word):
    return [
        at
        for kind, flags, offset, filesz, _ in segments(b)
        if kind == PT_LOAD and flags & PF_X
        for at in range((offset + 3) & ~3, offset + filesz - 3, 4)
        if b[at : at + 4] == word
    ]


def run(runner, path):
    r = subprocess.run([*runner, path], stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
    return r.returncode, r.stdout.decode(errors="replace"), r.stderr.decode(errors="replace")


def expect(what, got, code, out, err):
    if got[0] != code or got[1] != out or err not in got[2]:
        die(f"{what}: exit {got[0]}, stdout {got[1]!r}, stderr {got[2][:400]!r}; expected exit {code}, stdout {out!r}, stderr with {err!r}")


def main():
    stave, out = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    runner, guarded, where = [], True, "qemu-aarch64"
    if platform.machine() == "aarch64":
        with open("/proc/cpuinfo", encoding="ascii", errors="replace") as f:
            guarded = any("bti" in line.split() for line in f if line.startswith("Features"))
        where = "a CPU with BTI" if guarded else "a CPU without BTI"
    elif shutil.which("qemu-aarch64"):
        runner = ["qemu-aarch64", "-cpu", "max"]
    elif "a64" in os.environ.get("STAVE_REQUIRE_LEGS", "").split(","):
        die("the a64 leg is required (STAVE_REQUIRE_LEGS) and there is no qemu-aarch64")
    else:
        print("a64-cfi: SKIP (no qemu-aarch64 and not an AArch64 host)")
        return
    os.makedirs(out, exist_ok=True)
    env = {**os.environ, "STAVE_STD_DIR": root, "XDG_CACHE_HOME": os.path.join(root, "target", "stave-cache")}
    for mode in ("debug", "release"):
        for name in ("calls", "fault"):
            exe = os.path.join(out, f"{name}-{mode}")
            args = [stave, "build", f"tests/cfi/{name}.stv", "--target", "aarch64-linux", "--bti", "--pac-ret", "-o", exe]
            built = subprocess.run(args + ["--release"] * (mode == "release"), cwd=root, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600)
            if built.returncode != 0:
                die(f"{name} {mode}: build exit {built.returncode}\n{built.stdout}{built.stderr}")
            with open(exe, "rb") as f:
                image = f.read()
            note = note_at(image, f"{name} {mode}")
            if name == "fault":
                expect(f"{name} {mode}", run(runner, exe), -signal.SIGSEGV, "", "signal: SIGSEGV at ")
                continue
            expected = (7, "42 4.0 4950\n", "")
            expect(f"{name} {mode}", run(runner, exe), *expected)
            pads = words(image, BTI_C)
            signs, checks = len(words(image, PACIASP)), len(words(image, AUTIASP))
            if not pads or not signs or checks < signs:
                die(f"{name} {mode}: {len(pads)} bti c, {signs} paciasp, {checks} autiasp")
            planted = bytearray(image)
            for at in pads:
                planted[at : at + 4] = NOP
            for marked in (True, False):
                if not marked:
                    planted[note + 24 : note + 28] = bytes(4)
                path = os.path.join(out, f"{name}-{mode}-{'marked' if marked else 'unmarked'}")
                with open(path, "wb") as f:
                    f.write(planted)
                os.chmod(path, 0o755)
                got = run(runner, path)
                if marked and guarded:
                    if got[0] != -signal.SIGILL or got[1]:
                        die(f"{name} {mode}: without landing pads the program is not stopped by SIGILL: exit {got[0]}, stdout {got[1]!r}")
                else:
                    expect(f"{name} {mode} without landing pads, mark {marked}", got, *expected)
    print(f"a64-cfi: ok on {where}{'' if guarded else ': a missing landing pad cannot be seen here'}")


main()
