# Contract: IR-to-machine-code map (`--dump=map`)

`stave build --target TARGET --dump=map --dump-dir DIR` writes `DIR/map.txt` in the canonical
deterministic text format `stave.map 1`. It works in both debug and release builds across `aarch64-*`
targets (including `aarch64-none` and `aarch64-macos`) and `x86_64-*` targets, except `aarch64-windows` and `x86_64-windows`:
there `--dump=map` exits with code **2** and `--dump=map is not supported for the Windows targets`. The lines and tokens
below are the same for all of them; "x86-64" at the end says what they mean on that machine, "aarch64-macos" what
an address is where `ld64.lld` links.

On other targets (anything whose target name starts with neither `aarch64-` nor `x86_64-`), with
`stave check`, or with `--lib`, `--dump=map` exits with code **2** and a usage error:

- `stave: --dump=map is supported for AArch64 and x86-64 targets only`
- `stave: --dump=map is supported for \`stave build\` on AArch64 and x86-64 targets only`
- `stave: --dump=map is not supported with --lib`

When `--dump=map` is not requested, code generation records nothing and allocates nothing; emitted
`.text` and the bytes of the whole program (ELF or Mach-O) are identical with and without `--dump=map`.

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

`text_vaddr` is the virtual address of `.text` in the linked ELF (`0x0` for `aarch64-macos`, and when
rendered directly from an unlinked image in unit tests).

### Function records

Functions appear in `.text` emission order (`be.link.text_order`).

```
fn @<f> <sym> text [0x<lo>, 0x<hi>) vaddr 0x<addr> size <bytes> entry 0x<pc> frameless <0|1>[ stub 0x<stub_off>][ alt_entry [0x<a0>, 0x<a1>)]
```

- `@<f>`: the row of the function: its position, from 0, among the `fn` lines of the IR text of the same
  build (`--dump=opt` for release, `--dump=ir` for debug). It is not the id printed there when a
  function before it has parts (`@5.0` takes a row). A release build leaves out functions that nothing
  reaches: they are in the text and have no record here, and the rows of the others stay as they are.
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
- `reg w<N>` (`N` as for `reg x<N>`): the low 32 bits of the register
- `reg sp`
- `reg v<N>` (`N` in `0..31`)
- `slot [sp+<off>] <size>`
- `slot [x29<+-off>] <size>`
- `const 0x<hex>`

Covers function and block parameters, release register ownership, block-local cache lifetimes, and
frame homes. Ranges are half-open body-relative PC intervals `[lo, hi)`.

On AArch64 `reg x<N>` holds an integer extended to 64 bits, by its sign when the type is signed. In a
release build a signed 32-bit value that every reader reads as 32 bits is `reg w<N>`: its upper 32 bits
are unspecified.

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
  `a64_ldst_lo12_0`..`a64_ldst_lo12_4`, `abs64`, `abs64_body`; on x86-64 `x86_pc32`, `abs64`).
- `<sym>`: target symbol or section name.
- `<+-addend>`: signed decimal addend (e.g. `+0`, `+16`, `-8`).

## x86-64

Offsets are bytes; instructions have 1 to 15 of them.

### Names of places

- `x<N>`: the general register with encoding number `N`: `x0` rax, `x1` rcx, `x2` rdx, `x3` rbx, `x4` rsp,
  `x5` rbp, `x6` rsi, `x7` rdi, `x8`..`x15` r8..r15.
- `v<N>`: `xmm<N>` (`N` in `0..15`), or the wider register it is the low part of.
- `[x29<+-off>]`: memory at `rbp <+-off>`. Positive offsets are arguments the caller put on the stack.
- `reg sp`, `slot [sp+<off>]` and `const` do not occur.

A value has no `loc` line where it is in an AVX-512 mask register, where it is computed into the instruction
that reads it, where no machine code reads it (a bounds check that needs no code), and when it or what it
points to has no bytes.

### Function

- `frameless` is always `0`: every function starts with `push rbp; mov rbp, rsp`, after the `alt_entry` range if any.
- `entry` is the start of block `b0`. In front of it are, in this order, `sub rsp, <locals>` (none for `0`; the
  fixed probe for 4096 and more), the reserve probe, one `mov [rbp-<off>], <reg>` per `saved` line after the first,
  and the moves that take the parameters from where the ABI puts them to where `b0` has them. A function that
  aligns its frame copies the return address and the caller's `rbp` below the boundary before `mov rbp, rsp`.
- `locals` is what `sub rsp` takes, saved registers included. `total` is `16 + locals + below`; a function that
  aligns its frame to 32 or 64 bytes has that number more.
- `saved x5 [x29+0]` is the caller's `rbp`; the others are `rbx`, `r12`..`r15` that the function uses.
- `below` is the room for the stack arguments of the calls the function makes.
- Fixed probe: `unroll` for `pages <= 8`, `loop` above, with `4096 * pages + rest = locals`.
- An epilogue ends in the next `ret`. It loads the saved registers and leaves the frame.

### Blocks

- `bypassed`: no code was emitted for the block.
- Two blocks have the same pc when the first has no code. A `loc` line that covers that pc may speak of a value of
  either block: use the lines of the parameters of the block and of the values live into it.
- A jump to a block whose code is one `jmp` goes to where that `jmp` goes.
- A function that a vector wider than the registers of the target splits is compiled from other IR than the
  IR text shows. It has no `block`, `edge` and `loc` lines, and its traps end in `-`.

### Values

`loc %<v> <place> [lo, hi)`: at each start of a block, of the code of an IR instruction, and of the code of a
terminator in the range, `v` is in the place if the path to that point goes through the definition of `v`. Inside the code of one
instruction or terminator the place may hold something else. Every parameter that is read and every value live into
a block has a line that covers the pc of the block, except for the values without a line above. A value can have a
register and a slot at the same time.

- A register or an 8 byte slot holds an integer extended to 64 bits, by its sign when the type is signed.
- `reg w<N>` and a 4 byte slot hold an `i32` in their 32 bits, and the 4 bytes above it are open: no reader of the
  value uses them.
- `slot` for a value made by the IR operation `slot`, or by a fixed step into one: the value is the
  address `rbp <+-off>`, in no register, and `<size>` is the size of what it points to.

### Traps and relocations

- The branch of a `trap` line is a `jcc` or a `jmp`. When the two offsets are equal, the jump was left out because
  the stub follows. The branch of a terminator ends in `-`.
- A stub is `mov edi, <kind>; mov esi, <site>`, `call runtime.panic.trap`, `ud2`, after a
  `vzeroupper` in a function that uses 32 byte registers. The kinds are numbered from 0 in the order of the list above.
- `x86_pc32` stands at the 4 bytes of a displacement, `abs64` at 8 bytes of an address.

## aarch64-macos

The compiler writes one Mach-O object and `ld64.lld` links it. The map is that of the object: it does not know
where the linker puts anything.

- `text_vaddr` is `0x0`. `text [0x<lo>, 0x<hi>)` and `vaddr` (equal to `lo`) are offsets into `__TEXT,__text` of the object.
- The object does not allow the linker to split its sections, and it is the only one in the program. So its `__text` stands
  in the file in one piece: a function is at the address of `__TEXT,__text` in the file plus `lo`. The bytes of a
  function differ from those of the object only where a `reloc` line stands.
- The functions begin at `0x0`. Behind the last one stands code of the compiler that has no record: `__stave_main`,
  `__stave_signal`, `__stave_thread_start`, `__stave_fmod`, and `main` (the C entry point), each only if the program has it.
  Each piece begins at a multiple of 16, and `brk #0` fills the gap in front of it. The stubs for library functions are not in `__text`;
  the linker makes them (`__TEXT,__stubs`).
- `stub` does not occur: a debug build has no jump table here.
- `<sym>` is the name without the `_` that Mach-O puts in front of a C symbol. In the symbol tables of the object and of the file
  `main`, exported functions, and library functions have the `_`; every other name stands there as it is in the map.
- `ld64.lld` leaves a symbol that is not exported and begins with `l` or `L` out of the symbol table of the file. Its code or
  data is there all the same.
- A library function occurs only as the `<sym>` of `a64_branch26`, with the addend `+0`: the call goes to the stub that the linker
  makes. No code takes the address of a library function.
- `a64_branch26 __stave_fmod +0` calls code without a record. Its address is in the symbol table of the file.
- `x18` and `x28` occur in no `loc` and no `saved` line: `x18` belongs to the system, and `x28` holds the address of the thread block.
