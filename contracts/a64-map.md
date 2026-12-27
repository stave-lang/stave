# Contract: AArch64 IR-to-machine-code map (`--dump=map`)

`stave build --target aarch64-linux --dump=map --dump-dir DIR` writes `DIR/map.txt` in the canonical
deterministic text format `stave.map 1`. It works in both debug and release builds across `aarch64-*`
targets (including `aarch64-none`), except `aarch64-macos`: its addresses are the linker's, and
`--dump=map` exits with code **2** there.

On non-AArch64 targets (anything whose target name does not start with `aarch64-`), with
`stave check`, or with `--lib`, `--dump=map` exits with code **2** and a usage error:

- `stave: --dump=map is supported for AArch64 targets only`
- `stave: --dump=map is supported for \`stave build\` on AArch64 targets only`
- `stave: --dump=map is not supported with --lib`

When `--dump=map` is not requested, code generation records nothing and allocates nothing; emitted
`.text` and full ELF bytes are byte-identical with and without `--dump=map`.

The map is an untrusted hint for external checkers (such as Lean translation validators). A wrong
map may cause a checker to refuse a function; it must never cause a wrong machine-code sequence to
be accepted.

## Grammar

Lines are UTF-8, LF-terminated, sorted deterministically. All PCs, byte offsets, virtual addresses,
and constant payloads are lowercase hexadecimal with a `0x` prefix. Sizes, frame byte counts,
register indices, block indices, instruction indices, site ids, page counts, strides, and signed
relocation addends are decimal.

### Header

```
stave.map 1
target <target-name>
mode debug|release
text_vaddr 0x<hex>
```

`text_vaddr` is the virtual address of `.text` in the linked ELF (`0x0` when rendered directly
from an unlinked image in unit tests).

### Function records

Functions appear in `.text` emission order (`be.link.text_order`).

```
fn @<f> <sym> text [0x<lo>, 0x<hi>) vaddr 0x<addr> size <bytes> entry 0x<pc> frameless <0|1>[ stub 0x<stub_off>][ alt_entry [0x<a0>, 0x<a1>)]
```

- `@<f>`: IR function id.
- `<sym>`: linked symbol name.
- `text [0x<lo>, 0x<hi>)`: half-open byte range of the function body within `.text` (`hi - lo == size`).
- `vaddr 0x<addr>`: virtual address of the function body (`text_vaddr + lo` when linked).
- `size <bytes>`: function body byte length (including literal pools and trap stubs).
- `entry 0x<pc>`: body-relative byte offset immediately after the prologue (where `b0` begins).
- `frameless 0|1`: `1` when the frame pointer setup (`stp x29, x30` / `mov x29, sp`) was elided.
- `stub 0x<stub_off>`: present when the image uses a jump table (debug builds); `.text`-relative byte
  offset of the jump-table stub `b <sym>`.
- `alt_entry [0x<a0>, 0x<a1>)`: present for functions with `F_ALTSTACK`; body-relative half-open
  range of the alternate-stack entry sequence.

Every subsequent offset inside a function record is body-relative (`0x0 <= pc <= size`).

#### Epilogue

```
epilogue 0x<e0>[ 0x<e1> ...]
epilogue none
```

Sorted ascending body-relative start offsets of each emitted epilogue, or `none` if the function
has no return epilogue.

#### Frame and saved registers

```
frame <total> locals <locals> below <below>
saved <reg> [x29<+-off>]
```

- `total`: total frame bytes (`0` when `frameless`, otherwise `16 + locals + below`).
- `locals`: `Analysis.frame` byte size (outgoing stack args, slots, scratch, `x8` save, homes).
- `below`: bytes placed below the frame (`16` when the function calls `call_on_stack`, else `0`).
- `saved`: one line per saved register in save order: `x29 [x29+0]` and `x30 [x29+8]` when
  `!frameless`, followed by callee-saved `x19`..`x28` and `d8`..`d15` at `[x29-8]`, `[x29-16]`, ...

#### Stack probes

Emitted only when present:

```
probe fixed unroll pages <pages> rest <rest> pc [0x<lo>, 0x<hi>)
probe fixed loop pages <pages> rest <rest> pc [0x<lo>, 0x<hi>)
probe reserve slot <slot> off <+-off> below <below> stride <stride> pc [0x<lo>, 0x<hi>)
```

- Fixed-page probe is emitted when `locals > 4096`: `unroll` for `pages <= 16`, `loop` for
  `pages > 16`, with `rest = locals % 4096`.
- Dynamic reserve probe is emitted when the function has a reserve slot in `__stave_reserve_table`,
  with `off = slot * 8` and `stride = 61440`.

#### Basic blocks and edge-move stubs

Blocks appear in ascending block index order (`b0`, `b1`, ...):

```
block b<k> 0x<pc>
block b<k> bypassed
```

Edge-move stubs (emitted when an edge generates >= 1 byte of parallel-move / copy code) appear
sorted by `(lo, hi, from, to)`:

```
edge b<from> -> b<to> [0x<lo>, 0x<hi>)
```

#### Value locations

Value locations appear sorted by `(val, place, lo, hi)` with empty ranges omitted and adjacent
identical ranges coalesced:

```
loc %<v> <place> [0x<lo>, 0x<hi>)
```

Where `<place>` is one of:

- `reg x<N>` (`N` in `0..30`)
- `reg sp`
- `reg v<N>` (`N` in `0..31`)
- `slot [sp+<off>] <size>`
- `slot [x29<+-off>] <size>`
- `const 0x<hex>`

Covers function and block parameters, release register ownership, block-local cache lifetimes, and
frame homes. Ranges are half-open body-relative PC intervals `[lo, hi)`.

#### Trap stubs

One line per branch instruction targeting an out-of-line trap stub, sorted by
`(branch_pc, stub_pc, kind, site)`:

```
trap 0x<branch_pc> -> 0x<stub_pc> <kind> site <site> b<blk> i<ins>
```

- `<kind>`: one of `bounds`, `overflow`, `div_by_zero`, `assert`, `out_of_memory`,
  `stack_overflow`, `unwrap`, `unsupported_cpu`, `deadlock`, `contract`.
- `<site>`: decimal IR site id.
- `b<blk> i<ins>`: block index and 0-based block-local instruction index containing the branch
  (or `-` if outside an instruction span).

#### Relocations

Sorted by `(off, kind, sym, addend)`:

```
reloc 0x<off> <kind> <sym> <+-addend>
```

- `<kind>`: `obj.reloc` name (`a64_branch26`, `a64_adr_page21`, `a64_add_lo12`,
  `a64_ldst_lo12_0`..`a64_ldst_lo12_4`, `abs64`, `abs64_body`).
- `<sym>`: target symbol or section name.
- `<+-addend>`: signed decimal addend (e.g. `+0`, `+16`, `-8`).
