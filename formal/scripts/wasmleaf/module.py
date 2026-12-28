import struct


class Cursor:
    def __init__(self, data, at=0):
        self.data = data
        self.at = at

    def byte(self):
        x = self.data[self.at]
        self.at += 1
        return x

    def unsigned(self):
        r = shift = 0
        while True:
            c = self.byte()
            r |= (c & 127) << shift
            shift += 7
            if c < 128:
                return r

    def signed(self):
        r = shift = 0
        while True:
            c = self.byte()
            r |= (c & 127) << shift
            shift += 7
            if c < 128:
                return r - (1 << shift) if c & 64 else r

    def take(self, n):
        if self.at + n > len(self.data):
            raise ValueError(f"byte {self.at}: {n} bytes wanted, the file ends")
        r = self.data[self.at:self.at + n]
        self.at += n
        return r

    def name(self):
        return self.take(self.unsigned())


def unsigned(n):
    out = bytearray()
    while True:
        c = n & 127
        n >>= 7
        if n == 0:
            out.append(c)
            return bytes(out)
        out.append(c | 128)


def signed(n):
    out = bytearray()
    while True:
        c = n & 127
        n >>= 7
        if (n == 0 and not c & 64) or (n == -1 and c & 64):
            out.append(c)
            return bytes(out)
        out.append(c | 128)


FIXED = {0x3f: 1, 0x40: 1, 0x43: 4, 0x44: 8}


def instruction(c):
    lo = c.at
    op = c.byte()
    arg = None
    if op in (0x02, 0x03, 0x04, 0x41, 0x42):
        arg = c.signed()
    elif op in (0x0c, 0x0d, 0x10, 0x20, 0x21, 0x22, 0x23, 0x24):
        arg = c.unsigned()
    elif op == 0x0e:
        arg = ([c.unsigned() for _ in range(c.unsigned())], c.unsigned())
    elif op == 0x11 or 0x28 <= op <= 0x3e:
        arg = (c.unsigned(), c.unsigned())
    elif op in FIXED:
        arg = c.take(FIXED[op])
    elif op == 0xfc:
        sub = c.unsigned()
        if sub == 10:
            c.take(2)
        elif sub == 11:
            c.take(1)
        elif sub > 7:
            raise ValueError(f"byte {lo}: 0xfc {sub}")
        op = (op, sub)
    elif op == 0xfd:
        raise ValueError(f"byte {lo}: a vector instruction")
    elif not (op in (0x00, 0x01, 0x05, 0x0b, 0x0f, 0x1a, 0x1b) or 0x45 <= op <= 0xc4):
        raise ValueError(f"byte {lo}: opcode {op:#x}")
    return op, arg, c.data[lo:c.at]


class Module:
    def __init__(self, data):
        if data[:8] != b"\0asm\1\0\0\0":
            raise ValueError("no wasm module")
        c = Cursor(data, 8)
        self.sections = []
        while c.at < len(data):
            i = c.byte()
            self.sections.append((i, c.name()))
        self.types = self.rows(1, self.functype)
        self.funcs = self.rows(3, Cursor.unsigned)
        self.bodies = self.rows(10, Cursor.name)
        self.names = {}
        for i, payload in self.sections:
            if i == 0:
                n = Cursor(payload)
                if n.name() == b"name" and n.byte() == 1:
                    n.unsigned()
                    for _ in range(n.unsigned()):
                        k = n.unsigned()
                        self.names[k] = n.name()

    def section(self, i):
        return next((p for k, p in self.sections if k == i), None)

    def rows(self, i, read):
        p = self.section(i)
        if p is None:
            return []
        c = Cursor(p)
        return [read(c) for _ in range(c.unsigned())]

    @staticmethod
    def functype(c):
        c.byte()
        return bytes(c.take(c.unsigned())), bytes(c.take(c.unsigned()))

    def code(self, w):
        c = Cursor(self.bodies[w])
        for _ in range(c.unsigned()):
            c.unsigned()
            c.byte()
        head = self.bodies[w][:c.at]
        out = []
        while c.at < len(self.bodies[w]):
            out.append(instruction(c))
        return head, out

    def write(self, sections):
        out = bytearray(b"\0asm\1\0\0\0")
        for i, p in sections:
            out.append(i)
            out += unsigned(len(p)) + p
        return bytes(out)

    def with_section(self, i, payload):
        return self.write([(k, payload if k == i else p) for k, p in self.sections])

    def with_body(self, w, body):
        bodies = [body if k == w else b for k, b in enumerate(self.bodies)]
        return self.with_section(10, unsigned(len(bodies)) + b"".join(unsigned(len(b)) + b for b in bodies))

    def with_export(self, name, w):
        rows = self.rows(7, lambda c: (c.name(), c.byte(), c.unsigned())) + [(name, 0, w)]
        return self.with_section(7, unsigned(len(rows)) + b"".join(unsigned(len(n)) + n + bytes([k]) + unsigned(i) for n, k, i in rows))

    def with_names(self, names):
        sub = unsigned(len(names)) + b"".join(unsigned(k) + unsigned(len(n)) + n for k, n in sorted(names.items()))
        return self.with_section(0, b"\4name\1" + unsigned(len(sub)) + sub)

    def stack(self):
        c = Cursor(self.section(6))
        if c.unsigned() < 1 or c.take(2) not in (b"\x7f\1", b"\x7e\1") or c.byte() not in (0x41, 0x42):
            raise ValueError("the first global is no stack pointer")
        return c.signed()

    def data(self):
        c = Cursor(self.section(11))
        if c.unsigned() != 1 or c.byte() != 0 or c.byte() != 0x41:
            raise ValueError("not one data segment")
        base = c.signed()
        c.byte()
        c.unsigned()
        return base, c.at
