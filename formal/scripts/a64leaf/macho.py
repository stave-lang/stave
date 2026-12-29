import os
import re
import struct

HANDLER = "runtime.panic.trap"
WITHOUT_IR = {"main", "__stave_main", "__stave_signal", "__stave_thread_start", "__stave_fmod"}
FILLER = 0xD4200000

LC_SEGMENT_64, LC_SYMTAB, LC_DYSYMTAB, LC_LOAD_DYLIB = 0x19, 0x02, 0x0B, 0x0C
LC_LOAD_DYLINKER, LC_BUILD_VERSION, LC_FUNCTION_STARTS = 0x0E, 0x32, 0x26
LC_MAIN, LC_DYLD_CHAINED_FIXUPS = 0x80000028, 0x80000034
LC_UUID, LC_SOURCE_VERSION, LC_DATA_IN_CODE, LC_CODE_SIGNATURE, LC_DYLD_EXPORTS_TRIE = 0x1B, 0x2A, 0x29, 0x1D, 0x80000033
ONCE = {LC_SYMTAB, LC_DYSYMTAB, LC_LOAD_DYLINKER, LC_BUILD_VERSION, LC_FUNCTION_STARTS, LC_MAIN, LC_DYLD_CHAINED_FIXUPS}
OTHER = {LC_UUID, LC_SOURCE_VERSION, LC_DATA_IN_CODE, LC_CODE_SIGNATURE, LC_DYLD_EXPORTS_TRIE}

LOADS = [f"a64_ldst_lo12_{k}" for k in range(5)]

FN = re.compile(r"(fn @(\d+) (\S+) text \[0x([0-9a-f]+), 0x([0-9a-f]+)\) vaddr )0x([0-9a-f]+)( size (\d+) entry 0x[0-9a-f]+ frameless [01].*)")
RELOC = re.compile(r"reloc 0x([0-9a-f]+) (\S+) (\S+) ([+-]\d+)")
SYMBOL = re.compile(r'^fn @.* symbol "([^"\\]+)"(?: library "([^"\\]+)")?')


class Wrong(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Wrong(text)


def is_macho(data):
    return data[:4] in (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xca\xfe\xba\xbe", b"\xca\xfe\xba\xbf")


def fixed(raw):
    return raw.split(b"\0", 1)[0].decode()


def page(address):
    return address & ~0xFFF


def low(address):
    return address & 0xFFF


def signed(value, bits):
    return value - (1 << bits) if value >> (bits - 1) & 1 else value


class Segment:
    def __init__(self, data, at, size):
        need(size >= 72, "a segment command is too short")
        name, self.addr, self.size, self.off, self.stored, self.maxprot, self.prot, count, self.flags = \
            struct.unpack_from("<16sQQQQIIII", data, at + 8)
        self.name = fixed(name)
        need(size == 72 + 80 * count, f"segment {self.name} does not have the size of its {count} sections")
        need(self.off + self.stored <= len(data) and self.stored <= self.size, f"segment {self.name} is not in the file")
        self.sections = [Section(data, at + 72 + 80 * i, self) for i in range(count)]


class Section:
    def __init__(self, data, at, segment):
        name, owner, self.addr, self.size, self.off, _, _, relocs, flags, self.first, self.step, _ = \
            struct.unpack_from("<16s16sQQIIIIIIII", data, at)
        self.name, self.segment, self.kind = fixed(name), segment, flags & 0xFF
        self.title = f"{segment.name},{self.name}"
        need(fixed(owner) == segment.name, f"section {self.name} of {fixed(owner)} stands in {segment.name}")
        need(segment.addr <= self.addr and self.addr + self.size <= segment.addr + segment.size, f"{self.title} leaves its segment")
        need(relocs == 0, f"{self.title} has relocations that the linker left")
        if self.kind not in (1, 0x12):
            need(self.off - segment.off == self.addr - segment.addr and self.off + self.size <= segment.off + segment.stored,
                 f"{self.title}: the bytes at offset 0x{self.off:x} are not those that are loaded at 0x{self.addr:x}")

    def __contains__(self, address):
        return self.addr <= address < self.addr + self.size


class Image:
    def __init__(self, data):
        try:
            self.read(data)
        except (struct.error, IndexError, ValueError) as e:
            raise Wrong(f"the file is cut off or not well formed ({e})")

    def read(self, data):
        self.data = data
        magic, cpu, sub, kind, count, room, flags, _ = struct.unpack_from("<8I", data)
        need(magic == 0xFEEDFACF, "not a 64 bit little-endian Mach-O file of one machine")
        need((cpu, sub) == (0x100000C, 0), f"machine 0x{cpu:x}/0x{sub:x} is not arm64")
        need(kind == 2, f"file type {kind} is not a linked program")
        need(flags & 0x200085 == 0x200085, f"flags 0x{flags:x}: not a complete program that the loader may move and whose names have a library")
        self.segments, self.libraries, found = [], [], {}
        at, end = 32, 32 + room
        need(end <= len(data), "the load commands leave the file")
        for _ in range(count):
            command, size = struct.unpack_from("<II", data, at)
            need(size >= 8 and size % 8 == 0 and at + size <= end, f"load command 0x{command:x} has a wrong size")
            if command == LC_SEGMENT_64:
                self.segments.append(Segment(data, at, size))
            elif command == LC_LOAD_DYLIB:
                self.libraries.append(self.path(at, size))
            elif command in ONCE:
                need(command not in found, f"load command 0x{command:x} stands twice")
                found[command] = (at, size)
            else:
                need(command in OTHER, f"load command 0x{command:x} is not known here")
            at += size
        need(at == end, "the load commands do not fill their room")
        for command in sorted(ONCE):
            need(command in found, f"load command 0x{command:x} is missing")
        need(self.path(*found[LC_LOAD_DYLINKER]) == "/usr/lib/dyld", "the loader is not /usr/lib/dyld")
        need(struct.unpack_from("<I", data, found[LC_BUILD_VERSION][0] + 8)[0] == 1, "the program is not for macOS")
        self.layout()
        self.text = self.section("__TEXT", "__text")
        need(self.text.addr % 4 == 0 and self.text.size % 4 == 0, "__TEXT,__text does not hold whole instructions")
        self.entry = self.home.addr + struct.unpack_from("<Q", data, found[LC_MAIN][0] + 8)[0]
        self.read_symbols(found[LC_SYMTAB][0], found[LC_DYSYMTAB][0])
        self.read_starts(self.linked(found[LC_FUNCTION_STARTS][0]))
        self.read_fixups(self.linked(found[LC_DYLD_CHAINED_FIXUPS][0]))
        self.read_stubs()

    def path(self, at, size):
        start = struct.unpack_from("<I", self.data, at + 8)[0]
        need(12 <= start < size, "a load command has no path")
        return fixed(self.data[at + start:at + size])

    def linked(self, at):
        start, size = struct.unpack_from("<II", self.data, at + 8)
        need(start + size <= len(self.data), "data of the linker leaves the file")
        return self.data[start:start + size]

    def layout(self):
        names = [s.name for s in self.segments]
        need(len(set(names)) == len(names), "two segments have the same name")
        need("__TEXT" in names, "there is no __TEXT segment")
        self.home = self.segments[names.index("__TEXT")]
        need(self.home.off == 0 and self.home.stored == self.home.size, "__TEXT does not begin with the file")
        ranges = sorted((s.addr, s.addr + s.size, s.name) for s in self.segments)
        for (_, hi, low), (lo, _, high) in zip(ranges, ranges[1:]):
            need(hi <= lo, f"segments {low} and {high} overlap")
        for s in self.segments:
            code = s.name == "__TEXT"
            need((s.prot, s.maxprot) == (5, 5) if code else not (s.prot | s.maxprot) & 4,
                 f"segment {s.name} has the rights {s.prot}/{s.maxprot}")
            spans = sorted((x.addr, x.addr + x.size, x.name) for x in s.sections)
            for (_, hi, low), (lo, _, high) in zip(spans, spans[1:]):
                need(hi <= lo, f"sections {low} and {high} of {s.name} overlap")

    def section(self, segment, name, missing=False):
        found = [x for s in self.segments if s.name == segment for x in s.sections if x.name == name]
        need(len(found) == 1 or missing and not found, f"the file has {len(found)} sections {segment},{name}")
        return found[0] if found else None

    def word(self, address):
        for s in self.segments:
            if s.addr <= address and address + 4 <= s.addr + s.stored:
                return struct.unpack_from("<I", self.data, s.off + address - s.addr)[0]
        raise Wrong(f"0x{address:x} is not in the file")

    def read_symbols(self, at, dyn):
        start, count, names, room = struct.unpack_from("<4I", self.data, at + 8)
        need(start + 16 * count <= len(self.data) and names + room <= len(self.data), "the symbol table leaves the file")
        strings = self.data[names:names + room]
        order = [s for seg in self.segments for s in seg.sections]
        self.symbols, self.local, self.outside = [], {}, {}
        for n, kind, sect, desc, value in struct.iter_unpack("<IBBHQ", self.data[start:start + 16 * count]):
            need(n < room, "a symbol has no name")
            name = strings[n:strings.index(b"\0", n)].decode()
            need(not kind & 0xE0, f"{name} is a debug symbol")
            self.symbols.append(name)
            if kind & 0x0E == 0:
                need(kind == 1 and sect == 0 and name.startswith("_"), f"{name} is not a plain name of a library")
                need(not desc & 0xC0 and 1 <= desc >> 8 <= len(self.libraries), f"{name} is weak or names no library")
                need(name not in self.outside, f"{name} is wanted twice")
                self.outside[name] = self.libraries[(desc >> 8) - 1]
                continue
            need(kind & 0x0E == 0x0E and 1 <= sect <= len(order), f"{name} is in no section")
            if name == "__mh_execute_header":
                need(value == self.home.addr, f"{name} is not at the start of __TEXT")
                continue
            home = order[sect - 1]
            need(home.addr <= value <= home.addr + home.size, f"{name} at 0x{value:x} is outside {home.title}")
            need(not kind & 1 or name.startswith("_"), f"the exported symbol {name} has no underscore")
            self.local.setdefault(name[1:] if kind & 1 else name, set()).add((value, home.title))
        first, size = struct.unpack_from("<II", self.data, dyn + 56)
        need(first + 4 * size <= len(self.data), "the table of indirect symbols leaves the file")
        self.indirect = []
        for (i,) in struct.iter_unpack("<I", self.data[first:first + 4 * size]):
            need(i < count, f"indirect symbol {i} of {count}")
            self.indirect.append(self.symbols[i])

    def read_starts(self, raw):
        self.starts, at, address = [], 0, self.home.addr
        while at < len(raw) and raw[at]:
            step = shift = 0
            while True:
                byte = raw[at]
                at += 1
                step |= (byte & 0x7F) << shift
                shift += 7
                if not byte & 0x80:
                    break
            address += step
            self.starts.append(address)

    def read_fixups(self, raw):
        version, starts, imports, names, count, form, packed = struct.unpack_from("<7I", raw)
        need((version, form, packed) == (0, 1, 0), f"fixups of version {version} with imports of form {form}/{packed} are not known here")
        wanted = []
        for i in range(count):
            bits = struct.unpack_from("<I", raw, imports + 4 * i)[0]
            at = names + (bits >> 9)
            name = raw[at:raw.index(b"\0", at)].decode()
            need(not bits >> 8 & 1, f"{name} is a weak import")
            need(1 <= bits & 0xFF <= len(self.libraries), f"{name} names the library {bits & 0xFF} of {len(self.libraries)}")
            wanted.append((name, self.libraries[(bits & 0xFF) - 1]))
        need(struct.unpack_from("<I", raw, starts)[0] == len(self.segments), "the fixups are for another number of segments")
        self.binds = {}
        for i, segment in enumerate(self.segments):
            at = struct.unpack_from("<I", raw, starts + 4 + 4 * i)[0]
            if at == 0:
                continue
            need(segment.prot & 6 == 2, f"the loader changes bytes of {segment.name}")
            _, size, form, offset, _, pages = struct.unpack_from("<IHHQIH", raw, starts + at)
            need(size == 0x4000 and form in (2, 6), f"fixups of {segment.name} have the form {form} and pages of {size} bytes")
            need(offset == segment.addr - self.home.addr, f"the fixups of {segment.name} are for another place")
            for p in range(pages):
                first = struct.unpack_from("<H", raw, starts + at + 22 + 2 * p)[0]
                if first == 0xFFFF:
                    continue
                need(first < size, f"fixups of {segment.name} begin at {first} of page {p}")
                self.chain(segment, p * size + first, (p + 1) * size, form, wanted)

    def chain(self, segment, at, end, form, wanted):
        while True:
            need(at + 8 <= end and at + 8 <= segment.stored, f"a fixup of {segment.name} at 0x{at:x} leaves its page")
            value = struct.unpack_from("<Q", self.data, segment.off + at)[0]
            if value >> 63:
                need(value & 0xFFFFFF < len(wanted), f"a slot at 0x{segment.addr + at:x} names no import")
                need(value >> 24 & 0x7FFFFFF == 0, f"a slot at 0x{segment.addr + at:x} adds to an import")
                self.binds[segment.addr + at] = wanted[value & 0xFFFFFF]
            else:
                to = (value & 0xFFFFFFFFF) + (self.home.addr if form == 6 else 0)
                need(value >> 36 & 0x7FFF == 0 and any(s.addr <= to <= s.addr + s.size for s in self.segments if s.prot),
                     f"the pointer at 0x{segment.addr + at:x} leads out of the program")
            step = value >> 51 & 0xFFF
            if step == 0:
                return
            at += 4 * step

    def read_stubs(self):
        got = self.section("__DATA_CONST", "__got", missing=True)
        stubs = self.section("__TEXT", "__stubs", missing=True)
        self.slots, self.stubs = {}, {}
        for i, address in enumerate(range(got.addr, got.addr + got.size, 8) if got else ()):
            need(got.kind == 6 and got.size % 8 == 0 and got.segment.flags & 0x10, f"{got.title} is not a table of pointers that stay as the loader left them")
            need(address in self.binds, f"the slot at 0x{address:x} is bound to nothing")
            name, library = self.binds[address]
            need(self.outside.get(name) == library,
                 f"the loader binds 0x{address:x} to {name} of {library}, the symbol table has {name} of {self.outside.get(name)}")
            need(got.first + i < len(self.indirect) and self.indirect[got.first + i] == name,
                 f"the loader binds 0x{address:x} to {name}, the table of indirect symbols names another")
            need(name not in {n for n, _ in self.slots.values()}, f"{name} has two slots")
            self.slots[address] = (name, library)
        need(set(self.binds) == set(self.slots), "the loader binds a pointer outside __DATA_CONST,__got")
        if not stubs:
            return
        need(stubs.kind == 8 and stubs.step == 12 and stubs.size % 12 == 0, f"{stubs.title} does not hold stubs of 12 bytes")
        for i, address in enumerate(range(stubs.addr, stubs.addr + stubs.size, 12)):
            high, low, jump = (self.word(address + 4 * k) for k in range(3))
            need(high & 0x9F00001F == 0x90000010 and low & 0xFFC003FF == 0xF9400210 and jump == 0xD61F0200,
                 f"the stub at 0x{address:x} is not adrp, ldr, br of x16")
            slot = adrp_target(high, address) + (low >> 10 & 0xFFF) * 8
            need(slot in self.slots, f"the stub at 0x{address:x} jumps through 0x{slot:x}, which is no slot")
            name, library = self.slots[slot]
            need(stubs.first + i < len(self.indirect) and self.indirect[stubs.first + i] == name,
                 f"the stub at 0x{address:x} leads to {name}, the table of indirect symbols names another")
            need(name not in {n for n, _ in self.stubs.values()}, f"{name} has two stubs")
            self.stubs[address] = (name, library)


def adrp_target(word, pc):
    return page(pc) + (signed((word >> 5 & 0x7FFFF) << 2 | word >> 29 & 3, 21) << 12)


def branch_target(word, pc):
    return pc + 4 * signed(word & 0x3FFFFFF, 26)


def local_target(word, pc):
    if word & 0x7C000000 == 0x14000000:
        return branch_target(word, pc)
    if word & 0xFF000010 == 0x54000000 or word & 0x7E000000 == 0x34000000:
        return pc + 4 * signed(word >> 5 & 0x7FFFF, 19)
    if word & 0x7E000000 == 0x36000000:
        return pc + 4 * signed(word >> 5 & 0x3FFF, 14)
    if word & 0x9F000000 == 0x10000000:
        return pc + signed((word >> 5 & 0x7FFFF) << 2 | word >> 29 & 3, 21)
    return -1 if word & 0x9F000000 == 0x90000000 else None


class Function:
    def __init__(self, line, found):
        self.id, self.name, self.lo, self.hi = int(found[2]), found[3], int(found[4], 16), int(found[5], 16)
        need(self.lo < self.hi and self.lo % 4 == 0 and self.hi % 4 == 0 and int(found[8]) == self.hi - self.lo and int(found[6], 16) == self.lo,
             f"the map: range, size and vaddr do not agree: {line}")
        self.relocs = {}


class Fitted:
    def __init__(self, image, text, libraries=None):
        self.image, self.base = image, image.text.addr
        self.read_map(text)
        self.place()
        self.fill()
        self.pages, self.used = {}, set()
        for f in self.functions:
            self.check(f)
        self.settle()
        self.check_imports(libraries)
        self.check_written()

    def read_map(self, text):
        lines = text.split("\n")
        need(len(lines) > 4 and lines[0] == "stave.map 1" and lines[1] == "target aarch64-macos", "the map is not a stave.map 1 of aarch64-macos")
        need(lines[3] == "text_vaddr 0x0", f"the map has {lines[3]}, not offsets into .text")
        self.functions, out = [], lines[:3] + [f"text_vaddr 0x{self.base:x}"]
        for line in lines[4:]:
            if line.startswith("fn "):
                found = FN.fullmatch(line)
                need(found, f"the map: {line}")
                f = Function(line, found)
                self.functions.append(f)
                line = f"{found[1]}0x{self.base + f.lo:x}{found[7]}"
            elif line.startswith("reloc "):
                found = RELOC.fullmatch(line)
                need(found and self.functions, f"the map: {line}")
                at = int(found[1], 16)
                need(at % 4 == 0 and f.lo + at < f.hi and at not in f.relocs, f"the map: {f.name}: {line}")
                f.relocs[at] = (found[2], found[3], int(found[4]))
            out.append(line)
        self.map = "\n".join(out)
        need(self.functions, "the map has no function")
        need(self.functions[0].lo == 0, "the map: no function starts at offset 0")
        for f, g in zip(self.functions, self.functions[1:]):
            need(f.hi <= g.lo, f"the map: {f.name} and {g.name} overlap or are out of order")
        need(self.functions[-1].hi <= self.image.text.size, f"the map: {self.functions[-1].name} ends behind __TEXT,__text")
        self.by_name = {f.name: f for f in self.functions}
        need(len(self.by_name) == len(self.functions), "the map has two functions of one name")

    def place(self):
        self.address, self.unnamed, self.written = {}, [], {}
        text = self.image.text
        for f in self.functions:
            at = self.image.local.get(f.name)
            if at is None:
                need(f.name[0] in "lL", f"{f.name} is in the map and not in the symbol table of the file")
                self.unnamed.append(f.name)
            else:
                need(at == {(self.base + f.lo, text.title)},
                     f"the map puts {f.name} at 0x{self.base + f.lo:x}, the symbol table of the file at " + ", ".join(f"0x{a:x} in {t}" for a, t in sorted(at)))
            self.address[f.name] = self.base + f.lo
        for name, at in self.image.local.items():
            if name in self.by_name or all(title != text.title for _, title in at):
                continue
            need(name in WITHOUT_IR and len(at) == 1, f"{name} is code of the file and not in the map")
            self.written[name] = next(iter(at))[0]
        need(all(at >= self.base + self.functions[-1].hi for at in self.written.values()), "code without IR stands in front of a function of the map")
        known = sorted([self.address[f.name] for f in self.functions] + list(self.written.values()))
        have = [a for a in self.image.starts if a in text]
        need(have == known, "the function starts of the linker are not those of the map: " +
             ", ".join(f"0x{a:x}" for a in sorted(set(have) ^ set(known))[:8]))
        need("main" in self.written and self.image.entry == self.written["main"], f"the program starts at 0x{self.image.entry:x}, which is not main")

    def fill(self):
        starts = sorted([self.address[f.name] for f in self.functions] + list(self.written.values())) + [self.base + self.image.text.size]
        following = dict(zip(starts, starts[1:]))
        for f in self.functions:
            for at in range(self.base + f.hi, following[self.base + f.lo], 4):
                if self.image.word(at) != FILLER:
                    raise Wrong(f"0x{at:x} behind {f.name} belongs to no function and is not brk #0")

    def words(self, lo, hi):
        start = self.image.text.off + lo - self.base
        return struct.unpack_from(f"<{(hi - lo) // 4}I", self.image.data, start)

    def check(self, f):
        lo = self.base + f.lo
        words = self.words(lo, self.base + f.hi)
        literal = set()
        for k, w in enumerate(words):
            if k not in literal and w & 0x3B000000 == 0x18000000 and w >> 30 != 3:
                first = k + signed(w >> 5 & 0x7FFFF, 19)
                literal.update(range(first, first + (1 << (w >> 30) if w >> 26 & 1 else 1 + (w >> 30 == 1))))
        for k, w in enumerate(words):
            pc = lo + 4 * k
            if 4 * k in f.relocs:
                try:
                    self.relocation(pc, w, *f.relocs[4 * k])
                except Wrong as e:
                    raise Wrong("{}: 0x{:x}: {} {} {:+}: {}".format(f.name, pc, *f.relocs[4 * k], e))
            elif k not in literal:
                to = local_target(w, pc)
                if to is not None and (not 0 <= to - lo < f.hi - f.lo or w >> 26 == 0x25):
                    raise Wrong(f"{f.name}: the word {w:08x} at 0x{pc:x} is a call, an adrp or a branch out of the function and has no reloc line")

    def places(self, kind, name, addend):
        image = self.image
        if name in self.address or name in image.local:
            need("_" + name not in image.outside, f"the file has {name} and takes it from a library")
            return {self.address[name] + addend} if name in self.address else {a + addend for a, _ in image.local[name]}
        if "_" + name in image.outside:
            need(addend == 0 and kind == "a64_branch26", "a library function is only called")
            self.used.add(name)
            return {a for a, (n, _) in image.stubs.items() if n == "_" + name}
        need(name[0] in "lL" and kind != "a64_branch26", f"the file has no {name}")
        return None

    def relocation(self, pc, w, kind, name, addend):
        places = self.places(kind, name, addend)
        if kind == "a64_branch26":
            need(w & 0x7C000000 == 0x14000000, f"the word {w:08x} is no branch")
            to = branch_target(w, pc)
            if to not in places:
                raise Wrong(f"the file branches to 0x{to:x}{self.called(to)}")
            return
        if kind == "a64_adr_page21":
            need(w & 0x9F000000 == 0x90000000, f"the word {w:08x} is no adrp")
            have, part = adrp_target(w, pc), page
        elif kind == "a64_add_lo12":
            need(w & 0xFFC00000 == 0x91000000, f"the word {w:08x} is no add of a constant")
            have, part = w >> 10 & 0xFFF, low
        else:
            need(kind in LOADS, "a relocation that code of a Mach-O file does not have")
            shift = LOADS.index(kind)
            wide = 4 if w >> 26 & 1 and w >> 23 & 1 and w >> 30 == 0 else w >> 30
            need(w & 0x3B000000 == 0x39000000 and wide == shift, f"the word {w:08x} is no load or store of {1 << shift} bytes")
            have, part = (w >> 10 & 0xFFF) << shift, low
        if places is None:
            self.pages.setdefault(name, ([], []))[part is low].append((have, addend))
        elif have not in {part(a) for a in places}:
            raise Wrong(f"the file has 0x{have:x}, the symbol is at " + ", ".join(f"0x{a - addend:x}" for a in sorted(places)))

    def called(self, address):
        names = [n for n, a in list(self.address.items()) + list(self.written.items()) if a == address]
        names += [n for a, (n, _) in self.image.stubs.items() if a == address]
        return f" ({names[0]})" if names else ""

    def settle(self):
        self.agreed = {}
        for name, (pages, lows) in sorted(self.pages.items()):
            need(pages and lows, f"{name} has no symbol in the file, and its uses do not give an address")
            (high, up), (rest, plus) = pages[0], lows[0]
            address = high - up + low(rest - plus - high + up)
            need(all(page(address + a) == p for p, a in pages) and all(low(address + a) == l for l, a in lows),
                 f"{name} has no symbol in the file, and its uses do not agree on 0x{address:x}")
            self.agreed[name] = address
        for name, address in self.agreed.items():
            homes = [s for seg in self.image.segments for s in seg.sections if address in s]
            need(homes and homes[0].title not in ("__TEXT,__text", "__TEXT,__stubs", "__DATA_CONST,__got"), f"{name} at 0x{address:x} is no data of the file")

    def check_imports(self, libraries):
        for name, library in self.image.slots.values():
            need(name[1:] in self.used, f"the file takes {name} from {library}, and no line of the map names it")
            if libraries is not None:
                need(libraries.get(name[1:]) == library, f"the file takes {name} from {library}, the IR from {libraries.get(name[1:])}")

    def check_written(self):
        starts = set(self.address.values()) | set(self.written.values())
        ends = sorted(starts) + [self.base + self.image.text.size]
        for name, lo in self.written.items():
            for k, w in enumerate(self.words(lo, ends[ends.index(lo) + 1])):
                if w & 0xFC000000 == 0x94000000:
                    to = branch_target(w, lo + 4 * k)
                    need(to in starts, f"{name}: the call at 0x{lo + 4 * k:x} goes to 0x{to:x}, where no function starts")

    def stubs(self):
        return "".join(["stave.stubs 1\n"] + [f"stub 0x{a:x} {n[1:]} {library}\n" for a, (n, library) in sorted(self.image.stubs.items())])

    def code(self):
        text = self.image.text
        return self.image.data[text.off:text.off + text.size]

    def summary(self):
        names = {}
        for name, library in self.image.stubs.values():
            names.setdefault(library, []).append(name[1:])
        lines = [f"file: __TEXT,__text at 0x{self.base:x}, {len(self.functions)} functions of the map",
                 f"file: code without IR, not checked: {' '.join(sorted(self.written)) or 'none'}"]
        lines += [f"file: stubs of {library}: {' '.join(sorted(found))}" for library, found in sorted(names.items())]
        for names, what in ((self.unnamed, "functions, found among the function starts"),
                            (self.agreed, "constants, only checked that all uses give one address in the data")):
            if names:
                lines.append(f"file: no symbol, because the linker leaves out names that begin with l or L: {len(names)} {what}: {' '.join(sorted(names))}")
        return lines


def libraries(ir):
    out = {}
    for line in ir.split("\n"):
        found = SYMBOL.match(line)
        if found and found[2]:
            need(out.setdefault(found[1], found[2]) == found[2], f"the IR takes {found[1]} from two libraries")
    return out


def load(path, map_text, ir_text=None):
    with open(path, "rb") as f:
        return Fitted(Image(f.read()), map_text, None if ir_text is None else libraries(ir_text))


def prepare(out, say=print):
    def text(name):
        with open(os.path.join(out, name), encoding="utf-8") as f:
            return f.read()

    fitted = load(os.path.join(out, "bin"), text("map.txt"), text("opt.txt"))
    need(HANDLER in fitted.address, f"the map has no function {HANDLER}")
    paths = {name: os.path.join(out, name) for name in ("text.bin", "linked.txt", "stubs.txt")}
    for name, data in (("text.bin", fitted.code()), ("linked.txt", fitted.map.encode()), ("stubs.txt", fitted.stubs().encode())):
        with open(paths[name], "wb") as f:
            f.write(data)
    for line in fitted.summary():
        say(line)
    return ["--ir", os.path.join(out, "opt.txt"), "--code", paths["text.bin"], "--base", f"0x{fitted.base:x}",
            "--map", paths["linked.txt"], "--linked", f"0x{fitted.address[HANDLER]:x}", "--stubs", paths["stubs.txt"]]
