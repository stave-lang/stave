import collections
import re
import subprocess
import sys

from gen import CODE, DATA, M64, NAMES, STACK, Case, Rng, count_undef

CC = "o no b ae e ne be a s ns p np l ge le g".split()
PLAIN = set("""mov movabs movzx movsx movsxd lea add sub cmp and or xor test not neg inc dec adc sbb xchg
shl shr sar rol ror shld shrd mul imul div idiv cdq cqo bsf bsr tzcnt lzcnt popcnt bswap andn bextr shlx shrx sarx
rorx mulx push pop leave movdqu movdqa movaps pxor movd movq jmp call ret ud2 int3 nop endbr64""".split())
PLAIN |= {"set" + c for c in CC} | {"cmov" + c for c in CC} | {"j" + c for c in CC}
SIZES = {"BYTE": 8, "WORD": 16, "DWORD": 32, "QWORD": 64, "XMMWORD": 128}
PARTS = {}
for n, name in enumerate(NAMES):
    PARTS[name] = (n, 64)
    if n < 8:
        PARTS["e" + name[1:]] = (n, 32)
        PARTS[name[1:]] = (n, 16)
        PARTS[name[1:] + "l" if n > 3 else name[1] + "l"] = (n, 8)
        if n < 4:
            PARTS[name[1] + "h"] = (n, 8)
    else:
        PARTS[name + "d"], PARTS[name + "w"], PARTS[name + "b"] = (n, 32), (n, 16), (n, 8)


def listing(path):
    p = subprocess.Popen(["objdump", "-d", "-w", "-z", "-Mintel", path], stdout=subprocess.PIPE, text=True)
    line = re.compile(r"^\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*\t(.*)$")
    for text in p.stdout:
        m = line.match(text)
        if m:
            yield int(m[1], 16), bytes.fromhex(m[2]), m[3].split("<")[0].strip()


def size_of(ops):
    m = re.search(r"\b(XMMWORD|QWORD|DWORD|WORD|BYTE) PTR", ops)
    if m:
        return SIZES[m[1]]
    first = ops.split(",")[0].strip()
    return PARTS[first][1] if first in PARTS else 128 if first.startswith("xmm") else 64


def place(c, m, size, align):
    expr = m[1]
    t = DATA + 64 + c.rng.below(3800)
    t -= t % align
    if "rip" in expr:
        return t, True
    base = index = None
    scale, disp = 1, 0
    for sign, part in re.findall(r"([+-]?)([^+-]+)", expr):
        if part.startswith("0x"):
            disp = int(part, 16) * (-1 if sign == "-" else 1)
        elif "*" in part:
            index, k = part.split("*")
            scale = int(k)
        else:
            base = part
    if index in ("riz", "eiz"):
        index = None
    if base not in PARTS or (index and index not in PARTS) or PARTS[base][1] != 64:
        return None, False
    b = PARTS[base][0]
    if index:
        i = PARTS[index][0]
        if i == b:
            if scale == 1:
                t -= (t - disp) & 1
                c.gpr[b] = ((t - disp) & M64) // 2
            else:
                c.gpr[b] = (t - disp) * pow(1 + scale, -1, 1 << 64) & M64
            c.locked.add(b)
            return t, False
        c.gpr[i] = c.rng.pick([c.rng.below(64), c.rng.next()])
        c.locked.add(i)
        c.gpr[b] = (t - disp - c.gpr[i] * scale) & M64
    else:
        c.gpr[b] = (t - disp) & M64
    c.locked.add(b)
    return t, False


def build(rng, addr, code, text):
    name, _, ops = text.partition(" ")
    ops = ops.split("#")[0].strip()
    if name not in PLAIN or "s:" in ops or "ymm" in ops or "zmm" in ops:
        return None
    c = Case(rng, "%s.elf" % name, "e")
    c.code = code
    w = size_of(ops)
    for part in re.findall(r"[a-z0-9]+", ops):
        if part in PARTS and PARTS[part][0] not in c.gpr:
            n, k = PARTS[part]
            c.gpr[n] = rng.next() & ~((1 << k) - 1) & M64 | c.value(k)
        elif part.startswith("xmm"):
            c.xmm[int(part[3:])] = rng.next() << 64 | rng.next()
    if name in ("mul", "imul", "div", "idiv", "cdq", "cqo", "mulx"):
        c.gpr[0] = c.gpr.get(0, c.value(64))
        c.gpr[2] = c.gpr.get(2, rng.pick([0, M64, rng.below(1000), rng.next()]))
    if name in ("push", "pop", "call", "ret"):
        c.gpr[4] = STACK + 256 + rng.below(3000)
        c.locked.add(4)
        c.store(c.gpr[4], 64, CODE + rng.below(4096))
        c.window(c.gpr[4] - 8, 24)
    if name == "leave":
        c.gpr[5], c.gpr[4] = STACK + 256 + rng.below(3000), rng.next()
        c.store(c.gpr[5], 64, rng.next())
    m = re.search(r"\[(.*)\]", ops)
    if m and name == "nop":
        m = None
    if m and name == "lea":
        if "rip" in m[1]:
            m = None
    if m:
        t, rip = place(c, m, w, 16 if w == 128 and name != "movdqu" else 1)
        if t is None:
            return None
        if rip:
            old = int(re.search(r"#\s*([0-9a-f]+|0x[0-9a-f]+)", text)[1], 16) - addr - len(code)
            old = (old & 0xFFFFFFFF).to_bytes(4, "little")
            at = code.rfind(old)
            if at < 0:
                return None
            new = (t - c.rip - len(code)) & 0xFFFFFFFF
            c.code = code[:at] + new.to_bytes(4, "little") + code[at + 4:]
        if name in ("jmp", "call"):
            c.store(t, 64, CODE + rng.below(4096))
        elif name != "lea":
            for i in range(0, w, 8):
                c.store(t + i // 8, 8, rng.below(256))
            if w <= 64:
                c.store(t, w, c.value(w))
            c.window(t, w // 8)
    elif name in ("jmp", "call") and ops in PARTS:
        c.gpr[PARTS[ops][0]] = CODE + rng.below(4096)
    if name in ("and", "or", "xor", "test"):
        c.undef = "a"
    elif name == "andn":
        c.undef = "pa"
    elif name == "bextr":
        c.undef = "pas"
    elif name in ("mul", "imul"):
        c.undef = "pazs"
    elif name in ("div", "idiv"):
        c.undef = "cpazso"
    elif name in ("tzcnt", "lzcnt"):
        c.undef = "paso"
    elif name in ("bsf", "bsr"):
        src = ops.split(",")[1].strip()
        v = c.load(t, w) if m else c.gpr[PARTS[src][0]] & ((1 << w) - 1)
        c.undef = "cpaso" + ("" if v else "R")
    elif name in ("shl", "shr", "sar", "rol", "ror", "shld", "shrd"):
        last = ops.split(",")[-1].strip()
        n = c.full(1) & 255 if last == "cl" else int(last, 16) if last[0].isdigit() and "," in ops else 1
        c.undef = count_undef(name, w, n)
    return c


def main():
    path, seed, limit = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = Rng(seed)
    seen, count = {}, collections.Counter()
    left = collections.Counter()
    for addr, code, text in listing(path):
        name = text.split(" ")[0]
        if name not in PLAIN:
            left[name] += 1
            continue
        key = code
        if name[0] == "j" or name == "call" or "[rip" in text:
            key = (name, len(code), code[:-4] if len(code) > 4 else code[:1])
        count[key] += 1
        if key not in seen:
            seen[key] = (addr, code, text)
    keys = list(seen)
    step = max(1, len(keys) // limit)
    skipped = collections.Counter()
    for key in keys[rng.below(step)::step]:
        c = build(rng, *seen[key])
        if c is None:
            skipped[seen[key][2].split(" ")[0]] += 1
        else:
            print(c.line())
    print("elf: %d instructions in the list, %d distinct, every %d. taken, no case for %s; not in the list: %s" % (
        sum(count.values()), len(keys), step, dict(skipped),
        " ".join("%s:%d" % x for x in left.most_common(40))), file=sys.stderr)


main()
