# Gate of the x86-64 fn code: the fn core and every op lowering that plugs into it, sourced by
# stage1-be-gate.sh. For every corpus text T.txt of x86_64-linux in debug mode it compares, fn by
# fn, the code stage0 generates with the code stage1 generates:
#   T.fns      stage0's per-fn text of the image `stave ir build T.txt` links (an ignored
#              stave-driver test writes it; a text stage0 does not build has none and is not
#              compared)
#   T.s1.fns   `betool fns T.txt`
#
# The per-fn text. ASCII, one record per line, one space between fields; numbers, STR, and HEX
# as in contracts/obj-input.md. `fns 1`, then per fn with a body, by ascending FuncId:
#   fn ID LEN                           the fn's code has LEN bytes
#   needs TOKEN...                      stage0's text only: what the fn asks of the generator
#   hex HEX                             the code, 64 bytes per line
#   reloc OFFSET KIND ROLE ADDEND       in the order held; KIND `x86_pc32` or `abs64`
#   row OFFSET FILE LINE COLUMN         line rows in the order held
#   stack FRAME TRAPS                   the fn's stack use: frame bytes, and 0 or 1: it may trap
# then `end`. In stage1's text a fn the generator does not lower yet is the one line
#   fn ID unsupported ENTRY             ENTRY (STR): the entry that is not built, `ops.int_bin`
# A relocation names its target by ROLE, so a fn's record needs no symbol table and compares
# before the module level exists:
#   fn.F  str.S  static.K               fn F (a FuncId), string row S, static K
#   trap                                the trap fallback of a module without `runtime.panic.trap`
#                                       (with it, traps call that fn: `fn.F`)
#   main  signal  thread                `__stave_main`, `__stave_signal`, `__stave_thread_start`
#   site_table  pc_table  stack_table  reserve_table
#   fma32  fma64  ctab.K                the software `fma` routines; `compress` table K
# FILE is the index of the site's file among the site files in first-use order (the FileId the
# module level gives it).
#
# TOKEN: what a fn asks of the generator, each landed by one unit:
#   an op spelling of the IR text      every instruction op and terminator the fn holds (`add`,
#                                       `call`, `cbr`, `vec.load`), an intrinsic as
#                                       `intrinsic.NAME`
#   vec                                 a value of the fn has a vector or mask type, or a type
#                                       that may hold a mask
#   kmode                               `vec`, in a fn compiled for the AVX-512 set
#   release                             the text is a release one
#
# Progress. The landed tokens are the union of tools/ci-step/be-gate/ops-UNIT.txt, one file per
# unit, which only that unit edits (be-gate/lib.sh). A fn is compared when every token of its
# `needs` is landed: its record in T.s1.fns must then equal stage0's (the `needs` line apart),
# and an `unsupported` mark or any difference fails the gate. A fn with a token that is not
# landed is not yet supported: its stage1 record is not judged. The gate prints
#   stage1-be-gate: x64fn: N compared, M equal, K not yet supported
# and the tokens most fns wait for. It fails when N is below the largest `floor` of the ops
# files, or when fewer texts have a T.fns than the floor here: both only rise. A unit that lands
# adds its tokens and its `floor` (the N it reached) to its own ops file. Nothing to compare yet.
. "$ROOT/tools/ci-step/be-gate/lib.sh"
echo "stage1-be-gate: x64fn: 0 compared ($(be_landed | wc -l) tokens landed, floor $(be_floor))"
