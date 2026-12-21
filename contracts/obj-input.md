# Contract: the link input text (`objin`)

The link input is what a code generator hands the ELF writer: the machine, the layout options,
the source files of the line table, every symbol with its contents (code bytes, relocations, line
rows; data bytes and relocations; bss sizes), and the entry. It is the state of stage0's
`stave_obj::ImageBuilder` just before `link`, after the code generator's last definition (for
x86-64 the PC table and the default stack and reserve tables included; for both machines `_start`
included): nothing in it is derived from another part of it, and everything the writer reads is in
it. The ELF the writer makes from it is a function of this text alone.

Writers: stage0 (the ignored stave-driver test `objin_dump`, one text per IR text it builds), and
the code generators of stage1's back end. Readers: stage1's object writer (`betool link OBJIN -o
FILE`). Gates compare texts with `cmp`, and the ELF made from a text with the one `stave ir build`
writes for the same IR text, with `cmp`.

## Text

- ASCII, one `\n` after every line (the last too), no blank lines, no comments, no trailing
  spaces, no tabs. Fields are separated by one space. Every line starts with its record keyword.
- `U32`, `U64`: a decimal number, `0` or digits without a leading zero, within the field's range.
  `I64`: the same with an optional `-` before a nonzero number, within the range of `i64`.
  `BOOL`: `0` or `1`.
- `STR`: a byte string between double quotes with the `strings` dump escape rule
  ([stage-gates.md](stage-gates.md)): bytes 0x20 to 0x7E as themselves except `\` → `\\` and
  `"` → `\"`; 0x0A → `\n`, 0x09 → `\t`; every other byte → `\xHH` (two lowercase hex digits). A
  string is always quoted, also when it is a plain word. One spelling per byte string: an escape
  where the byte has a shorter form (`\x41`, `\x0a`) is refused.
- `HEX`: bytes as lowercase hex, two digits per byte, no separator.

## Records, in this order

```text
objin 1
machine x86_64 | machine aarch64
base_addr U64
page_size U64
func_align U32
slack none | slack U32 U32
jump_table BOOL
text_reserve U32
debug_info BOOL
symtab BOOL
cu_name STR
comp_dir STR
file STR STR            (0 or more)
needed STR              (0 or more)
SYMBOL                  (0 or more)
entry none | entry STR
end
```

The option lines are the fields of `stave_obj::Options` in its declaration order: `base_addr`
(virtual address of the ELF header), `page_size` (segment alignment), `func_align` (alignment of a
function slot: a power of two, at least 16 on x86-64 and 4 on AArch64, at most `page_size`), `slack`
(`none`, or the slot padding `min percent`), `jump_table`, `text_reserve`, `debug_info`, `symtab`,
`cu_name`, `comp_dir`. stage0 writes the preset of the build (`Options::debug` or `Options::release`
of the machine); the text carries every field, so a reader never infers one from the mode.

`file DIR NAME`: the source files of the line table in `FileId` order (`FileId(n)` is the n-th
`file` line, from 0). No two `file` lines are equal (the builder adds a file once).

`needed NAME`: a shared library the file needs (`DT_NEEDED`), in order; no two are equal, and a
name is not empty and holds no 0 byte. stage0 writes none: its images are static. A text with a
`needed` line makes a dynamic file (below); one without makes the static file, byte for byte the
same as before `needed` existed.

`SYMBOL`: one per symbol, in symbol id order (the order of declaration, which is the order of
`.text`, of each data section, and of `.symtab`). Its name is its first `STR`; names are distinct.

```text
undef STR
func STR LEN            then: hex lines, reloc lines, row lines
rodata STR LEN ALIGN    then: hex lines, reloc lines
data STR LEN ALIGN      then: hex lines, reloc lines
bss STR SIZE ALIGN
import STR
```

- `undef NAME`: a symbol declared (a relocation may name it) and never defined. The reader keeps
  it; the link refuses it.
- `import NAME`: a function of a needed library, bound by the dynamic loader. Its address, the
  `S` and `B` of a relocation to it, is its GOT slot (8 bytes the loader fills with the function's
  address), so code calls it with `call [rip + slot]`: `ff 15` then an `x86_pc32` field to the
  import with addend `-4`. It has no bytes, relocations, or rows; the name is not empty and holds
  no 0 byte. In `.symtab` it is an undefined global function (`SHN_UNDEF`, value 0).
- `LEN` (U32): the number of code or data bytes; `SIZE` (U64): the bytes of a bss object; `ALIGN`
  (U32): a power of two, at least 1. A function has no alignment of its own (`func_align`).
- `hex HEX`: the bytes, 64 per line, in order: `ceil(LEN / 64)` lines, each 64 bytes but the last,
  which holds the rest (1 to 64 bytes). `LEN` 0: no `hex` line.
- `reloc OFFSET KIND TARGET ADDEND`: one per relocation, in the order the builder holds them.
  `OFFSET` (U32): the field's byte offset in the symbol's bytes. `TARGET` (STR): the name of the
  symbol the field refers to; it names a symbol of this text (any line, before or after).
  `ADDEND` (I64). `KIND`, by machine (`S` the target address: the jump-table stub of a function
  when the jump table is on; `B` the symbol's own address; `A` the addend; `P` the field's
  address):

  | KIND | `stave_obj::RelocKind` | machine | field |
  |---|---|---|---|
  | `x86_pc32` | `X86Pc32` | x86-64 | 4 bytes, `S + A - P` as i32 |
  | `abs64` | `Abs64` | both | 8 bytes, `S + A` |
  | `abs64_body` | `Abs64Body` | both | 8 bytes, `B + A` |
  | `a64_branch26` | `A64Branch26` | AArch64 | `B`/`BL` imm26, `(S + A - P) >> 2` |
  | `a64_adr_page21` | `A64AdrPage21` | AArch64 | `ADRP` imm21, `Page(S + A) - Page(P)` |
  | `a64_add_lo12` | `A64AddLo12` | AArch64 | `ADD` imm12, `(S + A) & 0xfff` |
  | `a64_ldst_lo12_N`, N in 0..4 | `A64LdstLo12 { shift: N }` | AArch64 | load/store imm12, `((S + A) & 0xfff) >> N` |

  A kind of the other machine is well-formed text: the link refuses it.
- `row OFFSET FILE LINE COLUMN` (all U32): one per line row of a function, in the order the
  builder holds them (not sorted: the link sorts them by offset, stably). `FILE` is a `FileId`;
  `COLUMN` 0 is unknown.

`entry NAME`: the entry point (stage0: `_start`, which the builder's `add_start_stub` defines);
`entry none`: none set (the link refuses it). `end` closes the text; nothing follows it.

## Reading

A reader refuses the text, naming the line (`FILE:LINE: error: MSG`, LINE from 1), when:
- a line is not one of the records above, or a record is out of the order above (an option
  missing, repeated, or out of place; a `hex`, `reloc`, or `row` line outside the symbol kinds
  that take it, or out of order within its symbol);
- a field is malformed: a number with a leading zero, a `+`, `-0`, or out of its range; a string
  with an unknown escape, a byte that must be escaped, an escape with a shorter form, or no closing
  quote; hex with an odd count, uppercase, or another byte; a missing or extra field; a run of
  spaces, a trailing space, a tab, a carriage return;
- a symbol's `hex` lines do not hold exactly `LEN` bytes in the split above;
- an `ALIGN` is not a power of two;
- a name is repeated, or a `TARGET` or the entry names no symbol of the text;
- two `file` lines are equal, or two `needed` lines;
- a `needed` or `import` name is empty or holds a 0 byte;
- the text does not end with `end` and one `\n`, or the last line has no `\n`.

Every other fault is the link's (an undefined symbol, an import with no `needed` line, a `needed`
line on AArch64, no entry, an entry that is not a function, a
relocation kind of the other machine or a field outside its symbol, a value that does not fit its
field, a row outside its function or naming a `FileId` past the `file` lines (0 is allowed when
there are none), an option out of range, an image too large): `stave_obj::ObjError`. `betool link`
exits 0 when it wrote the ELF, 1 when the reader or the link refused the input, 2 on a usage error
or a file it cannot read or write. The ELF file has mode 0755, whatever the umask.

## Dynamic file

With `needed` lines the link writes a non-PIE `ET_EXEC` that the dynamic loader starts with the
same plain `_start` (no PLT, no symbol hash table, no symbol versions; every import binds eagerly
through an `R_X86_64_GLOB_DAT`). x86-64 only. Beside the static layout:

- `PT_INTERP` first, `/lib64/ld-linux-x86-64.so.2`, NUL-terminated, in `.interp`.
- The read-only segment holds, after the program headers and before `.rodata`: `.interp`,
  `.dynsym` (8-aligned: the null symbol, then each import in symbol id order as an undefined
  global function), `.dynstr` (a 0 byte, each needed name, each import name, each NUL-terminated),
  and, with imports, `.rela.dyn` (8-aligned: one `R_X86_64_GLOB_DAT`, addend 0, per import: GOT
  slot k gets `.dynsym` symbol k + 1).
- The writable segment always exists and starts with `.dynamic` (8-aligned), then the GOT (`.got`,
  one 8-byte slot per import, in symbol id order, zero in the file), then `.data` and `.bss`.
- `.dynamic`: `DT_NEEDED` per `needed` line in order, `DT_STRTAB`, `DT_SYMTAB`, `DT_STRSZ`,
  `DT_SYMENT`, with imports `DT_RELA`, `DT_RELASZ`, `DT_RELAENT`, then `DT_NULL`.
- Program headers: `PT_INTERP`, the three `PT_LOAD`s, `PT_DYNAMIC`, `PT_GNU_STACK`.
- Section headers in address order: `.interp .dynsym .dynstr [.rela.dyn] [.rodata] .text .dynamic
  [.got] [.data] [.bss]`, then the unloaded ones as in the static file.

## Writing

A writer prints one text per builder state: the records above, in the order above, the symbols and
files in id order, each symbol's relocations and rows in the order held, numbers and strings in
their one spelling. So the text is a function of the builder state, and a builder state has one
text.
