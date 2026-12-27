import collections
import os
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

CC = "o no b ae e ne be a s ns p np l ge le g".split()
NAMES = set("""mov push pop ret leave int3 sub cmp jmp call ud2 add lea movzx test xor movdqu imul pxor shl shr sar
and movabs or mul not neg movsxd movsx bsf bsr div idiv cqo cdq movd movq movdqa movaps nop endbr64 xchg popcnt lzcnt
tzcnt bswap rol ror adc sbb inc dec shld shrd andn bextr shlx shrx sarx rorx mulx cwd""".split())
NAMES |= {"set" + c for c in CC} | {"cmov" + c for c in CC} | {"j" + c for c in CC}
LINE = re.compile(r"^\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*(?:\t(.*))?$")
WIDE = re.compile(r"\b(?:mm\d|[c-gs]s|[cdt]r\d+|ymm\d+|st)\b")


def sweep(seed):
    rng = random.Random(seed)
    before = ["", "66", "f3", "f2", "2e", "48", "41", "44", "40", "4d", "6648", "6641", "f348", "f341", "f248", "66f3", "f366",
              "6666", "662e", "4866", "67", "64", "f0", "6690"]
    codes = ["%02x" % b for b in range(256)] + ["0f%02x" % b for b in range(256)]
    codes += [m + "%02x" % b for m in ("0f38", "0f3a") for b in range(256)]
    for p in before:
        for c in codes:
            for mod in range(4):
                for _ in range(4):
                    yield p + c + "%02x" % (mod << 6 | rng.randrange(64))
    for a in range(256):
        for b in range(256):
            for op in ("f0", "f2", "f3", "f5", "f6", "f7"):
                if a % 32 in (2, 3) or b % 16 == 0:
                    yield "c4%02x%02x%s%02x" % (a, b, op, rng.randrange(256))


def probes(seed):
    rng = random.Random(seed + 1)
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "probes")
        with open(path, "wb") as f:
            for code in sweep(seed):
                code = bytes.fromhex(code)
                f.write((code + rng.randbytes(14 - len(code))).ljust(32, b"\x90"))
        yield from listing(path, ["-D", "-b", "binary", "-mi386:x86-64"])


def listing(path, mode=("-d",)):
    p = subprocess.Popen(["objdump", *mode, "-w", "-z", "-Mintel", path], stdout=subprocess.PIPE, text=True)
    for text in p.stdout:
        m = LINE.match(text)
        if m:
            yield int(m[1], 16), bytes.fromhex(m[2].replace(" ", "")), (m[3] or "").strip()
    if p.wait():
        sys.exit("objdump failed on " + path)


def normal(text):
    text = re.sub(r"\s*(<.*>)?\s*(#.*)?$", "", text)
    text = re.sub(r"\s+<.*$", "", text)
    text = re.sub(r"^(rex(\.[WRXB]+)? |data16 )+", "", text)
    text = re.sub(r"^((rex(\.[WRXB]+)?|data16|cs) )+(?=nop|xchg +r?ax,r?ax$)", "", text)
    name, _, ops = text.partition(" ")
    ops = ops.strip()
    if name == "nop" or (name == "xchg" and ops in ("ax,ax", "rax,rax")):
        return "nop", ""
    if name not in NAMES:
        return None, text
    if name in ("movabs", "movaps"):
        name = {"movabs": "mov", "movaps": "movdqa"}[name]
    if name == "movdqu" and "[" not in ops and "ds:" not in ops:
        name = "movdqa"
    ops = re.sub(r"\bds:(0x[0-9a-f]+)", r"[\1]", ops)
    ops = re.sub(r"\+[re]iz\*[1248]", "", ops)
    ops = re.sub(r"\[riz\*[1248]\+", "[", ops)
    ops = re.sub(r"\[riz\*[1248]-(0x[0-9a-f]+)\]", lambda m: "[%s]" % hex((1 << 64) - int(m[1], 16)), ops)
    ops = ops.replace("+0x0]", "]")
    if name in ("shl", "shr", "sar", "rol", "ror"):
        ops = re.sub(r",1$", ",0x1", ops)
        if "," not in ops:
            ops += ",0x1"
    if name[0] == "j" or name == "call":
        if re.fullmatch(r"(0x)?[0-9a-f]+", ops):
            ops = "0x" + ops.removeprefix("0x")
    return name, ops


def allowed(name, ops):
    if WIDE.search(ops):
        return "segment, control, mmx or wide register"
    if name in ("jmp", "call") and not re.fullmatch(r"0x[0-9a-f]+", ops):
        return "indirect branch"
    if name == "ret" and ops:
        return "ret with a count"
    if name == "movsxd" and not ops.startswith("r"):
        return "movsxd without REX.W"
    if name == "movsxd" and re.match(r"r\d+[dw]", ops):
        return "movsxd without REX.W"
    if name == "mov" and re.search(r"\[0x[0-9a-f]{9,}\]", ops):
        return "64 bit absolute address"
    if "[" in ops and re.search(r"\[e|\[r\d+d", ops):
        return "32 bit address"
    return None


def ask(model, lines):
    out = subprocess.run(model.split(), input="".join(lines), stdout=subprocess.PIPE, text=True, check=True).stdout
    return out.split("\n")[:-1]


def main():
    model, paths = sys.argv[1], sys.argv[2:]
    seen = {}
    total = 0
    for path in paths:
        probe = path.startswith("sweep=")
        rows = list(probes(int(path[6:])) if probe else listing(path))
        for k, (addr, code, text) in enumerate(rows):
            if text.startswith(".byte") or (probe and addr % 32):
                continue
            total += 1
            key = code
            if "(bad)" in text:
                tail = b"".join(c for _, c, _ in rows[k + 1:k + 16])
                key = (code + tail + b"\xa5" * 15)[:15]
            if key not in seen:
                seen[key] = (addr, (key + b"\xa5" * 15)[:max(15, len(key) + 1)], text)
    keys = list(seen)
    feed = ["%x %s\n" % (seen[k][0], seen[k][1].hex()) for k in keys]
    size = len(feed) // 4 + 1
    with ThreadPoolExecutor(4) as pool:
        parts = pool.map(lambda k: ask(model, feed[k:k + size]), range(0, len(feed), size))
        out = [line for part in parts for line in part]
    if len(out) != len(keys):
        sys.exit("the model gave %d lines for %d instructions" % (len(out), len(keys)))
    same, other = collections.Counter(), collections.Counter()
    refused, example, wrong = collections.Counter(), {}, []
    for key, got in zip(keys, out):
        got = re.sub(r" xchg r?ax,r?ax$", " nop ", got)
        name, ops = normal(seen[key][2])
        if name is None:
            if got == "none":
                other[ops.split(" ")[0]] += 1
            else:
                wrong.append((key, seen[key][2], got))
        elif got == "none":
            why = allowed(name, ops)
            if not why and seen[key][2].split(" ")[0] not in NAMES:
                why = "redundant prefix"
            if not why and paths[0].startswith("sweep="):
                why = name
            if why:
                refused[why] += 1
                example.setdefault(why, key.hex())
            else:
                wrong.append((key, seen[key][2], got))
        elif got == "%d %s %s" % (len(key), name, ops):
            same[name] += 1
        else:
            wrong.append((key, seen[key][2], got))
    print("%d instructions, %d distinct; equal %d, not in the list and refused %d, in the list and refused %d, wrong %d" % (
        total, len(keys), sum(same.values()), sum(other.values()), sum(refused.values()), len(wrong)))
    print("equal: " + " ".join("%s:%d" % x for x in same.most_common()))
    print("refused: " + "; ".join("%s: %d (%s)" % (k, n, example[k]) for k, n in refused.most_common()))
    for key, text, got in wrong[:40]:
        print("wrong: %s | %s | %s" % (key.hex(), text, got))
    if wrong:
        sys.exit(1)


main()
