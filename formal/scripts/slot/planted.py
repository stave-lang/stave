#!/usr/bin/env python3
import importlib.util
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
FORMS_X64 = ("slot_address_changed", "frame_offset_changed", "frame_smaller")
FORMS_A64 = ("q_register_changed", "q_offset_changed", "q_pair_swapped", "q_pair_halved", "slot_address_changed",
             "frame_offset_changed", "frame_smaller", "q_step_changed", "q_step_lost", "q_loop_count_changed")


def load(name, *path):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, "..", *path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


arith = load("arithplanted", "arith", "planted.py")
old_x64, old_a64, old_x64_same = arith.x64_faults, arith.a64_faults, arith.x64_same
old_never_taken, old_x64_needless, old_a64_needless = arith.never_taken, arith.x64_needless, arith.a64_needless


def x64_faults(ins, shared):
    out = old_x64(ins, shared)
    k = 1 if 0x40 <= ins[0] <= 0x4F else 0
    op, rest = ins[k], ins[k + 1:]

    def put(name, at, value):
        out.append((name, ins[:at] + bytes([value & 0xFF]) + ins[at + 1:]))

    if op == 0x8D and rest[0] & 0xC7 == 0x45:
        put("slot_address_changed", k + 2, ins[k + 2] ^ 8)
    if op in (0x89, 0x8B) and rest[0] & 0xC7 == 0x45:
        put("frame_offset_changed", k + 2, ins[k + 2] ^ 8)
    if op == 0x83 and rest[0] == 0xEC and rest[1] >= 16:
        put("frame_smaller", k + 2, ins[k + 2] - 16)
    return out


def x64_same(fault, code, k):
    if fault == "frame_smaller":
        return not any(c[2].startswith("call") for c in code)
    return old_x64_same(fault, code, k)


def a64_faults(w):
    out = old_a64(w)

    def put(name, value):
        out.append((name, value & 0xFFFFFFFF))

    pair = w & 0xFF800000 == 0xAD000000
    one = w & 0xFF800000 == 0x3D800000
    near = w & 0xFFA00C00 == 0x3C800000
    post = w & 0xFF800000 == 0xAC800000
    if pair or one or near or post:
        put("q_register_changed", w ^ 4)
        put("q_step_changed" if post else "q_offset_changed", w ^ (0x8000 if pair or post else 0x400 if one else 0x10000))
    if post:
        put("q_step_lost", 0xAD000000 | w & 0x407FFF)
    if w & 0xFFE0001F == 0xD280000F:
        put("q_loop_count_changed", w ^ 0x20)
    if pair or post:
        put("q_pair_swapped", w & ~0x7C1F | (w >> 10 & 31) | (w & 31) << 10)
    if pair:
        put("q_pair_halved", 0x3D800000 | w & 0x400000 | (w >> 15 & 63) << 10 | w & 0x3FF)
    if w & 0xFFC003E0 == 0x910003E0 and w & 31 not in (29, 31):
        put("slot_address_changed", w ^ 0x2000)
    if w & 0xFF8003E0 == 0xF90003E0:
        put("frame_offset_changed", w ^ 0x400)
    if w & 0xFFC003FF == 0xD10003FF and w >> 10 & 0xFFF >= 16:
        put("frame_smaller", w - (16 << 10))
    return out


def entered(code, first, last):
    return bool({c[3] for c in code} & {c[0] for c in code[first:last + 1]})


def loose_frame(fault, code, k):
    size = re.match(r"sub\s+\$0x([0-9a-f]+),%rsp$", code[k][2])
    if size is None or fault not in ("dropped", "constant_changed"):
        return False
    texts = [c[2] for i, c in enumerate(code) if i != k]
    if any(re.match(r"call|push\s+(?!\s*%rbp$)|pop", t) or "%rsp" in t and not re.match(r"mov\s+%rsp,%rbp$", t) for t in texts):
        return False
    lowest = max((int(d, 16) for t in texts for d in re.findall(r"-0x([0-9a-f]+)\(%rbp", t)), default=0)
    return lowest <= 128 + (int(size[1], 16) ^ 1 if fault == "constant_changed" else 0)


def held_already(code, k):
    load = re.match(r"movdqu\s+(-0x[0-9a-f]+\(%rbp\)),%(xmm\d+)$", code[k][2])
    if load is None:
        return False
    place, reg = load[1], load[2]
    for i in range(k - 1, -1, -1):
        words = code[i][2].split()
        if words in (["movdqu", f"%{reg},{place}"], ["movdqu", f"{place},%{reg}"]):
            return not entered(code, i + 1, k)
        if not re.match(r"movdqu\s+%xmm\d+,(0x[0-9a-f]+)?\(%r(di|si|dx|cx|8|9)\)$", code[i][2]):
            return False
    return False


def never_taken(code, k):
    if old_never_taken(code, k):
        return True
    less = re.match(r"sub\s+\$0x1,%(r\w+)$", code[k - 1][2]) if k and code[k][2].startswith("jb") else None
    reg = less and less[1]
    for i in range(k - 2, 0, -1) if less else ():
        if code[i][2].startswith("je"):
            return re.match(rf"test\s+%{reg},%{reg}$", code[i - 1][2]) is not None and not entered(code, i, k)
        m = re.match(r"(mov|add)\s+(%\w+|\(%\w+\)),(%\w+|\(%\w+\))$", code[i][2])
        if m is None:
            return False
        if m[3].lstrip("%") in arith.family(reg):
            if m[1] != "mov" or m[3] != f"%{reg}" or not re.match(r"%r\w+$", m[2]):
                return False
            reg = m[2][1:]
    return False


def x64_needless(name, fault, code, k):
    return old_x64_needless(name, fault, code, k) or loose_frame(fault, code, k) or fault == "dropped" and held_already(code, k)


def written(w):
    if w & 0x3FC00000 == 0x39000000:
        return ()
    if w & 0x3FC00000 == 0x39400000 or w & 0x1F000000 in (0x0B000000, 0x11000000) or w & 0x7FE0FFE0 == 0x2A0003E0 or w & 0x7F800000 == 0x52800000:
        return (w & 31,)
    return None


def reached_from(words, k, reg, wanted):
    for i in range(k - 1, -1, -1):
        if wanted(words[i]):
            return not arith.a64_targets(words) & set(range(i + 1, k + 1))
        out = written(words[i])
        if out is None or reg in out:
            return False
    return False


def a64_needless(fault, words, k):
    w = words[k]
    if old_a64_needless(fault, words, k):
        return True
    if fault != "dropped" or k == 0:
        return False
    if w & 0x7F800000 == 0x52800000:
        return reached_from(words, k, w & 31, lambda x: x == w)
    if w & 0xFFE0FFE0 == 0xAA0003E0:
        return words[k - 1] == 0xAA0003E0 | (w & 31) << 16 | w >> 16 & 31 and k not in arith.a64_targets(words)
    if w & 0xFF00001F == 0x54000003 and words[k - 1] & 0xFFFFFC00 == 0xF1000400:
        reg = words[k - 1] >> 5 & 31
        return k not in arith.a64_targets(words) and reached_from(words, k - 1, reg, lambda x: x & 0xFF00001F == 0xB4000000 | reg)
    return False


if __name__ == "__main__":
    arith.x64_faults, arith.a64_faults, arith.x64_same = x64_faults, a64_faults, x64_same
    arith.never_taken, arith.x64_needless, arith.a64_needless = never_taken, x64_needless, a64_needless
    arith.FORMS_X64, arith.FORMS_A64 = FORMS_X64, FORMS_A64
    arith.main()
