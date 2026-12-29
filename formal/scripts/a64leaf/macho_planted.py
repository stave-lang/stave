#!/usr/bin/env python3
import argparse
import importlib.util
import os
import re
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SUITE = os.path.join(HERE, "macho_suite")
WORDS = (("brk", 0xD4200020), ("svc", 0xD4001001), ("x18", 0xAA0003F2))


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


macho = load("macho")


class Copy:
    def __init__(self, base):
        self.data, self.map, self.ir, self.image = bytearray(base.data), base.map, base.ir, base.image

    def where(self, address):
        for s in self.image.segments:
            if s.addr <= address < s.addr + s.stored:
                return s.off + address - s.addr
        raise KeyError(hex(address))

    def word(self, address):
        return struct.unpack_from("<I", self.data, self.where(address))[0]

    def put(self, address, word):
        struct.pack_into("<I", self.data, self.where(address), word & 0xFFFFFFFF)

    def turn(self, address, bits):
        self.put(address, self.word(address) ^ bits)

    def at(self, offset, form, *values):
        struct.pack_into(form, self.data, offset, *values)

    def read(self, offset, form):
        return struct.unpack_from(form, self.data, offset)

    def commands(self, wanted):
        at = 32
        for _ in range(self.read(16, "<I")[0]):
            command, size = self.read(at, "<II")
            if command == wanted:
                yield at
            at += size

    def command(self, wanted):
        return next(self.commands(wanted))

    def linked(self, wanted):
        return self.read(self.command(wanted) + 8, "<I")[0]

    def segment(self, name):
        return next(at for at in self.commands(macho.LC_SEGMENT_64) if macho.fixed(self.read(at + 8, "<16s")[0]) == name)

    def section(self, segment, name):
        at = self.segment(segment)
        return next(at + 72 + 80 * i for i in range(self.read(at + 64, "<I")[0]) if macho.fixed(self.read(at + 72 + 80 * i, "<16s")[0]) == name)

    def symbol(self, name):
        start = self.read(self.command(macho.LC_SYMTAB) + 8, "<I")[0]
        return start + 16 * self.image.symbols.index(name)

    def imports(self):
        start = self.linked(macho.LC_DYLD_CHAINED_FIXUPS)
        _, _, at, names, count = self.read(start, "<5I")
        out = {}
        for i in range(count):
            bits = self.read(start + at + 4 * i, "<I")[0]
            place = start + names + (bits >> 9)
            out[self.data[place:self.data.index(0, place)].decode()] = (i, start + at + 4 * i, place)
        return out

    def text(self, old, new, count=1):
        assert self.map.count(old) >= 1, old
        self.map = self.map.replace(old, new, count)


class Base:
    def __init__(self, out):
        def text(name):
            with open(os.path.join(out, name), encoding="utf-8") as f:
                return f.read()

        with open(os.path.join(out, "bin"), "rb") as f:
            self.data = f.read()
        self.map, self.ir = text("map.txt"), text("opt.txt")
        self.image = macho.Image(self.data)
        self.fitted = macho.Fitted(self.image, self.map, macho.libraries(self.ir))


def verdict(copy):
    try:
        return macho.Fitted(macho.Image(bytes(copy.data)), copy.map, macho.libraries(copy.ir)), None
    except macho.Wrong as e:
        return None, str(e)


def span(lo, hi):
    return f"text [0x{lo:x}, 0x{hi:x}) vaddr 0x{lo:x} size {hi - lo} "


def adrp_field(address, pc):
    pages = (macho.page(address) - macho.page(pc)) >> 12
    return (pages & 3) << 29 | (pages >> 2 & 0x7FFFF) << 5


def faults(base):
    image, fitted = base.image, base.fitted
    text = image.text
    stubs = sorted(image.stubs)
    slots = {name: a for a, (name, _) in image.slots.items()}
    one, two = stubs[0], stubs[1]
    first, second = (image.stubs[a][0] for a in (one, two))
    whole = [f for f in fitted.functions if f.name in image.local]
    f, g = whole[2], whole[3]
    uses = {}
    for h in fitted.functions:
        for at, (kind, name, addend) in sorted(h.relocs.items()):
            uses.setdefault((kind, "_" + name in image.outside), []).append((h, fitted.base + h.lo + at, name, addend, at))
    near, far = uses["a64_branch26", False], uses["a64_branch26", True]
    row = next(l for l in base.map.split("\n") if l.startswith(f"fn @{f.id} "))
    other = next(l for l in base.map.split("\n") if l.startswith(f"fn @{g.id} "))
    out, without = [], []

    def fault(name, want):
        def add(make):
            c = Copy(base)
            make(c)
            out.append((name, want, c))
        return add

    def swap(c, form, a, b):
        x, y = c.read(a, form), c.read(b, form)
        c.at(a, form, *y)
        c.at(b, form, *x)

    def swap_slots(c):
        a, b = c.where(slots[first]), c.where(slots[second])
        x, y = c.read(a, "<Q")[0], c.read(b, "<Q")[0]
        c.at(a, "<Q", x & ~0xFFFFFF | y & 0xFFFFFF)
        c.at(b, "<Q", y & ~0xFFFFFF | x & 0xFFFFFF)

    def swap_names(c):
        start = c.read(c.command(macho.LC_DYSYMTAB) + 56, "<I")[0]
        for title, places in (("__stubs", stubs), ("__got", sorted(image.slots))):
            names = [(image.stubs if title == "__stubs" else image.slots)[a][0] for a in places]
            index = c.read(c.section("__TEXT" if title == "__stubs" else "__DATA_CONST", title) + 68, "<I")[0]
            swap(c, "<I", start + 4 * (index + names.index(first)), start + 4 * (index + names.index(second)))

    def pointer(c):
        start = c.linked(macho.LC_DYLD_CHAINED_FIXUPS)
        starts = start + c.read(start + 4, "<I")[0]
        for i, s in enumerate(image.segments):
            at = starts + c.read(starts + 4 + 4 * i, "<I")[0]
            for p in range(c.read(at + 20, "<H")[0] if at > starts else 0):
                first = c.read(at + 22 + 2 * p, "<H")[0]
                place = s.off + 0x4000 * p + first
                if first != 0xFFFF and not c.read(place, "<Q")[0] >> 63:
                    return place
        raise KeyError("the program has no pointer that the loader moves")

    @fault("stub_leads_to_another_name", "the file branches to")
    def _(c):
        swap_slots(c)
        swap_names(c)

    fault("slot_of_another_name", "the table of indirect symbols names another")(swap_slots)
    fault("indirect_symbols_swapped", "the table of indirect symbols names another")(swap_names)
    fault("stub_through_another_slot", "the table of indirect symbols names another")(
        lambda c: c.turn(one + 4, (slots[first] ^ slots[second]) // 8 << 10))
    fault("stub_through_no_slot", "which is no slot")(lambda c: c.turn(one, 1 << 29))
    fault("stub_ends_otherwise", "is not adrp, ldr, br of x16")(lambda c: c.turn(one + 8, 1 << 5))
    fault("stub_section_shorter", "the file branches to")(lambda c: c.at(c.section("__TEXT", "__stubs") + 40, "<Q", 12 * (len(stubs) - 1)))
    fault("import_renamed", "the symbol table has")(lambda c: c.at(c.imports()[first][2] + 1, "<B", ord("Q")))

    @fault("import_and_symbol_renamed", "the file has no")
    def _(c):
        c.at(c.imports()[first][2] + 1, "<B", ord("Q"))
        names, n = c.read(c.command(macho.LC_SYMTAB) + 16, "<I")[0], c.read(c.symbol(first), "<I")[0]
        c.at(names + n + 1, "<B", ord("Q"))

    fault("import_of_another_library", "the symbol table has" if len(image.libraries) > 1 else "names the library")(
        lambda c: c.at(c.imports()[first][1], "<B", 1 if image.libraries.index(image.outside[first]) else 2))
    fault("import_of_any_library", "names the library")(lambda c: c.at(c.imports()[first][1], "<B", 0xFE))
    fault("import_weak", "is a weak import")(lambda c: c.at(c.imports()[first][1] + 1, "<B", c.data[c.imports()[first][1] + 1] | 1))
    fault("library_renamed", "the IR from")(lambda c: c.at(c.command(macho.LC_LOAD_DYLIB) + 24 + 5, "<B", ord("Q")))
    fault("library_of_the_ir_renamed", "the IR from")(
        lambda c: setattr(c, "ir", c.ir.replace(f'symbol "{first[1:]}" library "/', f'symbol "{first[1:]}" library "/Q')))
    fault("slot_holds_an_address", "is bound to nothing")(
        lambda c: c.at(c.where(slots[first]), "<Q", c.read(c.where(slots[first]), "<Q")[0] & 0xFFF << 51 | c.read(pointer(c), "<Q")[0] & 0xFFFFFFFFF))
    fault("slot_adds_to_the_import", "adds to an import")(
        lambda c: c.at(c.where(slots[first]) + 3, "<B", 8))
    fault("pointer_out_of_the_program", "leads out of the program")(lambda c: c.at(pointer(c) + 4, "<B", c.data[pointer(c) + 4] | 8))
    fault("pointer_with_other_bits", "leads out of the program")(lambda c: c.at(pointer(c) + 5, "<B", c.data[pointer(c) + 5] | 1))
    fault("slots_stay_writable", "stay as the loader left them")(lambda c: c.at(c.segment("__DATA_CONST") + 68, "<I", 0))

    @fault("loader_changes_code", "the loader changes bytes of __TEXT")
    def _(c):
        start = c.linked(macho.LC_DYLD_CHAINED_FIXUPS)
        starts = start + c.read(start + 4, "<I")[0]
        names = [s.name for s in image.segments]
        c.at(starts + 4 + 4 * names.index("__TEXT"), "<I", c.read(starts + 4 + 4 * names.index("__DATA_CONST"), "<I")[0])

    fault("code_writable", "segment __TEXT has the rights")(lambda c: c.at(c.segment("__TEXT") + 60, "<I", 7))
    fault("data_executable", "segment __DATA_CONST has the rights")(lambda c: c.at(c.segment("__DATA_CONST") + 56, "<II", 7, 7))
    fault("section_from_another_place", "are not those that are loaded")(lambda c: c.at(c.section("__TEXT", "__text") + 48, "<I", text.off + 16))
    fault("section_begins_later", "are not those that are loaded")(lambda c: c.at(c.section("__TEXT", "__text") + 32, "<Q", text.addr + 16))
    fault("text_begins_later", "is outside __TEXT,__text")(
        lambda c: (c.at(c.section("__TEXT", "__text") + 32, "<QQI", text.addr + 16, text.size - 16, text.off + 16)))
    fault("program_starts_elsewhere", "which is not main")(lambda c: c.at(c.command(macho.LC_MAIN) + 8, "<Q", image.entry - image.home.addr + 4))
    fault("machine_arm64e", "is not arm64")(lambda c: c.at(8, "<I", 2))
    fault("other_command", "is not known here")(lambda c: c.at(c.command(macho.LC_UUID), "<I", 0x22))
    fault("other_loader", "the loader is not")(lambda c: c.at(c.command(macho.LC_LOAD_DYLINKER) + 13, "<B", ord("Q")))
    fault("file_cut_off", "is not in the file")(lambda c: setattr(c, "data", c.data[:len(c.data) // 2]))

    fault("call_of_another_function", "the file branches to")(lambda c: c.put(near[0][1], 0x94000000 | (fitted.base + g.lo + 4 - near[0][1]) // 4 & 0x3FFFFFF))
    fault("call_of_another_stub", "the file branches to")(
        lambda c: c.put(far[0][1], 0x94000000 | (next(a for a in stubs if image.stubs[a][0] != "_" + far[0][2]) - far[0][1]) // 4 & 0x3FFFFFF))
    fault("call_past_the_stub", "the file branches to")(lambda c: c.put(far[0][1], c.word(far[0][1]) + 1))
    fault("call_left_out", "is no branch")(lambda c: c.put(near[0][1], 0xD503201F))
    fault("call_without_a_line", "has no reloc line")(lambda c: c.put(fitted.base + f.lo, 0x94000000 | (g.lo - f.lo) // 4))
    fault("jump_without_a_line", "has no reloc line")(lambda c: c.put(fitted.base + f.lo, 0x14000000 | (g.lo - f.lo) // 4))
    fault("test_out_of_the_function", "has no reloc line")(lambda c: c.put(fitted.base + f.lo, 0xB4000000 | (g.lo - f.lo) // 4 << 5))
    fault("adrp_without_a_line", "has no reloc line")(lambda c: c.put(fitted.base + f.lo, 0x90000000))
    for kind in ("a64_adr_page21", "a64_add_lo12", "a64_ldst_lo12_3"):
        named = next((u for u in uses.get((kind, False), []) if u[2] in image.local), None)
        if named:
            fault(f"{kind}_moved", "the symbol is at")(lambda c: c.turn(named[1], 1 << 29 if kind == "a64_adr_page21" else 1 << 10))
            fault(f"{kind}_other_instruction", "is no ")(lambda c: c.turn(named[1], 1 << 31 if kind == "a64_adr_page21" else 1 << 30))
        else:
            without.append(f"no {kind} of a symbol of the file")
    fault("code_between_functions", "belongs to no function")(
        lambda c: c.put(next(fitted.base + h.hi for h in fitted.functions if h.hi % 16), 0xD503201F))

    fault("symbol_moved", "the symbol table of the file at")(lambda c: c.at(c.symbol(f.name) + 8, "<Q", fitted.base + f.lo + 4))
    fault("symbols_swapped", "the symbol table of the file at")(lambda c: swap(c, "<I", c.symbol(f.name), c.symbol(g.name)))

    @fault("symbol_renamed", "not in the symbol table")
    def _(c):
        names, n = c.read(c.command(macho.LC_SYMTAB) + 16, "<I")[0], c.read(c.symbol(f.name), "<I")[0]
        c.at(names + n, "<B", ord("Q"))

    fault("symbol_in_another_section", "is outside")(lambda c: c.at(c.symbol(f.name) + 5, "<B", 2))
    fault("function_start_moved", "the function starts of the linker")(
        lambda c: (lambda at: c.at(at, "<B", c.data[at] ^ 4))(c.linked(macho.LC_FUNCTION_STARTS) + 4))

    fault("map_of_another_target", "not a stave.map 1 of aarch64-macos")(lambda c: c.text("target aarch64-macos", "target aarch64-linux"))
    fault("map_with_addresses", "not offsets into .text")(lambda c: c.text("text_vaddr 0x0\n", f"text_vaddr 0x{text.addr:x}\n"))
    fault("map_function_left_out", "is code of the file and not in the map")(
        lambda c: setattr(c, "map", c.map[:c.map.index(row)] + c.map[c.map.index(other):]))
    fault("map_function_renamed", "not in the symbol table")(lambda c: c.text(f" {f.name} text ", f" Q{f.name} text "))
    fault("map_functions_swapped", "the symbol table of the file at")(
        lambda c: (c.text(row, row.replace(f.name, g.name, 1)), c.text(other, other.replace(g.name, f.name, 1))))
    fault("map_function_longer", "overlap")(lambda c: c.text(span(f.lo, f.hi), span(f.lo, g.lo + 4)))
    fault("map_size_and_range", "do not agree")(lambda c: c.text(row, row.replace(f"size {f.hi - f.lo} ", f"size {f.hi - f.lo + 4} ")))
    h, pc, name, addend, at = near[0]
    line = f"reloc 0x{at:x} a64_branch26 {name} {addend:+}\n"
    start = base.map.index(f"fn @{h.id} ")

    def in_first(c, new):
        c.map = c.map[:start] + c.map[start:].replace(line, new, 1)

    fault("map_reloc_left_out", "has no reloc line")(lambda c: in_first(c, ""))
    fault("map_reloc_of_another_name", "the file branches to")(lambda c: in_first(c, line.replace(name, next(k.name for k in whole if k.name != name))))
    fault("map_reloc_of_no_name", "the file has no")(lambda c: in_first(c, line.replace(name, "no.such")))
    fault("map_reloc_twice", "the map: ")(lambda c: in_first(c, line + line))
    fault("map_reloc_addend", "the file branches to")(lambda c: in_first(c, line.replace(" +0", " +4")))
    fault("map_other_library_function", "the file branches to")(
        lambda c: (c.text(f" a64_branch26 {first[1:]} +0\n", f" a64_branch26 {second[1:]} +0\n")))
    page = uses["a64_adr_page21", False][0]
    fault("map_library_function_is_an_address", "a library function is only called")(
        lambda c: c.text(f" a64_adr_page21 {page[2]} {page[3]:+}\n", f" a64_adr_page21 {first[1:]} +0\n"))
    for lost in fitted.unnamed[:1]:
        k = fitted.by_name[lost]
        fault("map_function_without_a_symbol_moved", "the function starts of the linker")(
            lambda c: c.text(span(k.lo, k.hi), span(k.lo + 4, k.hi)))
    if not fitted.unnamed:
        without.append("no function without a symbol")
    lost = [u for (kind, _), us in uses.items() if kind == "a64_adr_page21" for u in us if u[2] in fitted.agreed]
    if lost:
        fault("constant_without_a_symbol_outside_the_data", "is no data of the file" if len(lost) == 1 else "do not agree")(
            lambda c: c.turn(lost[0][1], 1 << 23))
        mine = [pc for _, pc, name, _, _ in lost if name == lost[0][2]]
        there = next((a for a in range(macho.page(text.addr) + macho.low(fitted.agreed[lost[0][2]]), text.addr + text.size, 0x1000) if a >= text.addr), None)
        if there and all(u[3] == 0 for u in lost):
            fault("constant_without_a_symbol_is_code", "is no data of the file")(
                lambda c: [c.put(pc, c.word(pc) & 0x9F00001F | adrp_field(there, pc)) for pc in mine])
        else:
            without.append("no page of the code for a constant without a symbol")
    else:
        without.append("no constant without a symbol")
    return out, without


def every(base):
    image, fitted = base.image, base.fitted
    lost = set(fitted.agreed)
    for f in fitted.functions:
        for at, (kind, name, _) in f.relocs.items():
            if name not in lost:
                yield f"{f.name}+0x{at:x}", fitted.base + f.lo + at, 1 if kind == "a64_branch26" else 1 << 29 if kind == "a64_adr_page21" else 1 << 10
    for a in image.stubs:
        for k, bits in enumerate((1 << 29, 1 << 10, 1 << 5)):
            yield f"stub 0x{a:x}+{4 * k}", a + 4 * k, bits
    ends = sorted(fitted.base + f.hi for f in fitted.functions)
    for a in ends:
        if a in image.text and image.word(a) == macho.FILLER and a not in image.starts:
            yield f"filler 0x{a:x}", a, 1 << 5


def every_word(base):
    total, passed, copy = 0, [], Copy(base)
    fitted = base.fitted
    for name, address, bits in every(base):
        total += 1
        copy.turn(address, bits)
        fitted.image = image = object.__new__(macho.Image)
        image.__dict__.update(base.image.__dict__, data=copy.data)
        fitted.pages, fitted.used = {}, set()
        try:
            if name.startswith("stub "):
                image.read_stubs()
            elif name.startswith("filler "):
                fitted.fill()
            else:
                fitted.check(next(f for f in fitted.functions if fitted.base + f.lo <= address < fitted.base + f.hi))
            passed.append(name)
        except macho.Wrong:
            pass
        copy.turn(address, bits)
    fitted.image = base.image
    return total, passed


def run(a64leaf, inputs, name):
    r = subprocess.run([a64leaf] + inputs + ["--fn", name], capture_output=True, text=True)
    said = re.findall(r"^(ACCEPT|REFUSE) ", r.stdout, re.M)
    return said[0] if len(said) == 1 and r.returncode == (0 if said[0] == "ACCEPT" else 1) else "fail", r.stdout + r.stderr


def changed_words(a64leaf, base, out, names):
    corpus, bad, count = load("corpus"), [], 0
    there = os.path.join(out, "changed")
    os.makedirs(there, exist_ok=True)

    def check(data):
        for name, body in (("bin", data), ("map.txt", base.map.encode()), ("opt.txt", base.ir.encode())):
            with open(os.path.join(there, name), "wb") as f:
                f.write(body)
        return corpus.prepare(there)

    for name in names:
        f = base.fitted.by_name[name]
        said, text = run(a64leaf, check(base.data), name)
        if said != "ACCEPT":
            bad.append(f"{name}: the unchanged file: {said} {text[-300:]}")
            continue
        free = next(at for at in range(0, f.hi - f.lo, 4) if at not in f.relocs)
        for kind, word in WORDS:
            c = Copy(base)
            c.put(base.fitted.base + f.lo + free, word)
            said, text = run(a64leaf, check(c.data), name)
            count += 1
            if said != "REFUSE":
                bad.append(f"{name}: {kind} at 0x{free:x} of the finished file: {said} {text[-300:]}")
    return count, bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--stave")
    ap.add_argument("--source", default=SUITE)
    ap.add_argument("--a64leaf")
    ap.add_argument("--fn", action="append")
    args = ap.parse_args()
    if args.stave:
        load("corpus").build(args.stave, args.source, args.out, False, "aarch64-macos")
    base, bad = Base(args.out), []
    planted, without = faults(base)
    for line in base.fitted.summary():
        print(line)
    for text in without:
        print(f"LEFT OUT: the program has {text}")
    if args.source == SUITE:
        bad += without
    for name, want, copy in planted:
        said = verdict(copy)[1]
        if said is None:
            bad.append(f"{name}: accepted")
        elif want not in said:
            bad.append(f"{name}: refused for another reason: {said}")
        print(f"{'refused' if said else 'ACCEPTED'} {name}: {said}", flush=True)
    total, passed = every_word(base)
    bad += [f"{name}: a changed word is accepted" for name in passed]
    print(f"faults {len(planted)}, changed words that the script must refuse {total}, accepted {len(passed)}")
    if args.a64leaf:
        count, wrong = changed_words(args.a64leaf, base, args.out, args.fn or ["main.plus", "leaf.twice"])
        bad += wrong
        print(f"changed words that a64leaf must refuse {count}")
    for line in bad:
        print(f"FAILED {line}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
