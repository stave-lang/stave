# Gate of the x86-64 module level (symbols, strings, statics, stubs, tables), sourced by
# stage1-be-gate.sh. For every corpus text T.txt of x86_64-linux that stage0 builds:
#   T.objin      stage0's link input text (be-gate/lib.sh `be_objin`)
#   T.s1.objin   `betool emit T.txt`
# Every record of T.s1.objin outside the fn bodies must equal stage0's: the options, the `file`
# lines, the symbols in their order with their names, every `undef`, `rodata`, `data`, and `bss`
# record, the `func` records of the compiler-emitted stubs, and the entry. The `func` record of
# a fn of the module is either equal to stage0's or the one line `unsupported NAME ENTRY` with
# stage0's NAME (the fn code itself is the gate `x64fn`'s). Nothing to compare yet.
echo "stage1-be-gate: x64mod: 0 compared"
