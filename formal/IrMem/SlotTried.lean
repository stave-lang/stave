import IrMem.SlotStage
set_option autoImplicit false

namespace Ir.Opt.Slot.Tried

open Cases (ins num)

def ty : Types := ⟨#[.int false .w8, .int false .w32, .int false .size, .bool, .str, .ref false 4, .ref false 9, .ref false 10, .ref true 9, .ptr false 0,
    .adt 0 [], .ref true 10, .adt 1 [.ty 10], .ref true 12, .tuple [], .ref true 14],
  #[none, none, none, none, none, none, none, none, none, none, some (.struct [9]), none, some (.enum [[], [10]]), none, none, none],
  #[⟨1, 1, []⟩, ⟨4, 4, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨16, 8, []⟩, ⟨16, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩,
    ⟨8, 8, [[0]]⟩, ⟨8, 8, []⟩, ⟨16, 8, [[], [8]]⟩, ⟨8, 8, []⟩, ⟨0, 1, [[]]⟩, ⟨8, 8, []⟩]⟩

def tab : Tables := ⟨"x86_64-linux-v2", true, ty, [(0, false, "runtime.cpu.Msg"), (1, false, "std.core.Option")], #[[83, 84, 65, 86, 69]], #[], #[],
  none, none, none⟩

def head (k : Nat) (path : String) (ps : List Ty) (r : Ty) (body : Bool) : Head :=
  ⟨⟨[k], false⟩, path, [], ps, some r, [], none, none, false, false, false, false, none, body⟩

def callee : Array Block := #[⟨[(0, 5)], #[ins 1 (.enumMake 0) 12 [] []], .ret (some (.val 1))⟩]

def trace (b : Array Block) : Module := ⟨tab, .opt, #[some ⟨head 0 "runtime.cpu.env_trace" [] 3 true, [], some b⟩,
  some ⟨head 1 "runtime.cpu.env" [5] 12 true, [], some callee⟩]⟩

def slot (r : Vid) (t : Ty) : Inst := ⟨some r, .slot, some t, [], [], none⟩
def store (a : Opnd) (x : Opnd) (t u : Ty) : Inst := ⟨none, .store, none, [a, x], [some t, some u], none⟩
def same (r a : Vid) (t u : Ty) : Inst := ins r (.cast .exact) t [.val a] [u]
def field (r a : Vid) (t u : Ty) : Inst := ins r (.addrField 0) t [.val a] [u]
def load (r a : Vid) (t u : Ty) : Inst := ins r .load t [.val a] [u]
def off (r a : Vid) (z : Int) : Inst := ins r (.total .ne) 3 [.val a, num z 0] [0, 0]
def env (r : Vid) : Inst := { ins r (.call 1) 12 [.str 0] [5] with site := some 309 }

def input : Array Block := #[
  ⟨[], #[slot 0 11, env 1, ins 2 .enumTag 1 [.val 1] [12]], .switch (.val 2) [(1, ⟨1, []⟩)] ⟨4, []⟩⟩,
  ⟨[], #[ins 3 (.enumGet 1 0) 10 [.val 1] [12], store (.val 0) (.val 3) 11 10, ins 4 .get 9 [.val 3, num 0 2] [10, 2], same 5 0 7 11, field 6 5 6 7,
    load 7 4 0 9, off 8 7 0], .cbr (.val 8) ⟨2, []⟩ ⟨3, [.val 4]⟩⟩,
  ⟨[], #[field 9 0 8 11, same 10 4 2 9, ins 11 (.total .addWrap) 2 [.val 10, num 1 2] [2, 2], same 12 11 9 2, field 13 0 8 11,
    store (.val 13) (.val 12) 8 9], .br ⟨3, [.val 12]⟩⟩,
  ⟨[(14, 9)], #[off 15 7 0], .cbr (.val 15) ⟨5, []⟩ ⟨6, [num 0 3]⟩⟩,
  ⟨[], #[], .ret (some (num 0 3))⟩,
  ⟨[], #[off 16 7 48], .cbr (.val 16) ⟨8, [num 1 3]⟩ ⟨7, []⟩⟩,
  ⟨[(17, 3)], #[], .ret (some (.val 17))⟩,
  ⟨[], #[same 18 0 7 11, field 19 18 6 7, load 20 14 0 9, off 21 20 0], .br ⟨8, [.val 21]⟩⟩,
  ⟨[(22, 3)], #[], .br ⟨6, [.val 22]⟩⟩]

def output : Array Block := #[
  ⟨[], #[env 0, ins 1 .enumTag 1 [.val 0] [12]], .switch (.val 1) [(1, ⟨1, []⟩)] ⟨4, []⟩⟩,
  ⟨[], #[ins 2 (.enumGet 1 0) 10 [.val 0] [12], ins 3 .get 9 [.val 2, num 0 2] [10, 2], load 4 3 0 9, off 5 4 0], .cbr (.val 5) ⟨2, []⟩ ⟨3, [.val 3]⟩⟩,
  ⟨[], #[same 6 3 2 9, ins 7 (.total .addWrap) 2 [.val 6, num 1 2] [2, 2], same 8 7 9 2], .br ⟨3, [.val 8]⟩⟩,
  ⟨[(9, 9)], #[off 10 4 0], .cbr (.val 10) ⟨5, []⟩ ⟨6, [num 0 3]⟩⟩,
  ⟨[], #[], .ret (some (num 0 3))⟩,
  ⟨[], #[off 11 4 48], .cbr (.val 11) ⟨8, [num 1 3]⟩ ⟨7, []⟩⟩,
  ⟨[(12, 3)], #[], .ret (some (.val 12))⟩,
  ⟨[], #[load 13 9 0 9, off 14 13 0], .br ⟨8, [.val 14]⟩⟩,
  ⟨[(15, 3)], #[], .br ⟨6, [.val 15]⟩⟩]

def put (bs : Array Block) (k p : Nat) (i : Inst) : Array Block := bs.modify k fun b => { b with insts := b.insts.set! p i }
def also (bs : Array Block) (k p : Nat) (i : Inst) : Array Block := bs.modify k fun b => { b with insts := b.insts.insertIdx! p i }
def ends (bs : Array Block) (k : Nat) (t : Term) : Array Block := bs.modify k fun b => { b with term := t }

def ok (a b : Array Block) : Bool := (check (trace a) (trace b) 0).toBool
def well (b : Array Block) : Bool := Wf.good (trace b)

#guard well input && well output && ok input output
#guard Pair.look check (trace input) (trace output) 1 matches .same
#guard (given (trace input) (trace output) 0).length == 2 && (given (trace input) (trace output) 1).isEmpty
#guard (Pair.look plain.check (trace input) (trace input) 0).good && !(plain.check (trace input) (trace output) 0).toBool
#guard !ok output input && !ok input input

def loadLeft : Array Block := (also input 7 2 (load 23 19 9 6)).modify 7 fun b => { b with insts := b.insts.set! 3 (load 20 23 0 9) }
def peek : Array Block := also input 7 2 (load 23 19 9 6)
def narrow : Array Block := put input 2 5 (store (.val 13) (.val 12) 8 9)
def escapes : Array Block := also input 7 0 (same 23 0 2 11)
def wide : Array Block := (put input 0 1 (env 1)).modify 2 fun b => { b with insts := (b.insts.set! 4 (field 13 0 13 11)).set! 5 (store (.val 13) (.val 1) 13 12) }

#guard well loadLeft && !ok loadLeft output
#guard well peek && !ok peek output
#guard ok narrow output && !ok (put input 2 5 (store (.val 13) (.val 1) 13 12)) output
#guard well escapes && !ok escapes output && !ok escapes (also output 7 0 (ins 16 (.total .or) 2 [num 0 2, num 0 2] [2, 2]))
#guard !ok wide output

def wrongOut : List (Array Block) := [
  put output 2 1 (ins 7 (.total .addWrap) 2 [.val 6, num 2 2] [2, 2]),
  put output 7 0 (load 13 3 0 9),
  ends output 2 (.br ⟨3, [.val 3]⟩),
  ends output 1 (.cbr (.val 5) ⟨3, [.val 3]⟩ ⟨2, []⟩),
  ends output 5 (.cbr (.val 11) ⟨8, [num 0 3]⟩ ⟨7, []⟩),
  put output 7 1 (off 14 13 48),
  also output 7 1 (load 16 9 0 9),
  output.modify 7 fun b => { b with insts := #[ins 14 (.total .ne) 3 [num 1 0, num 0 0] [0, 0]] }]

#guard wrongOut.all well && wrongOut.all fun b => !ok input b
#guard !ok input output.pop

def keptIn : Array Block := #[⟨[], #[slot 0 11, slot 1 11, env 2, ins 3 .enumTag 1 [.val 2] [12]], .switch (.val 3) [(1, ⟨1, []⟩)] ⟨2, []⟩⟩,
  ⟨[], #[ins 4 (.enumGet 1 0) 10 [.val 2] [12], store (.val 0) (.val 4) 11 10, field 5 1 8 11, ins 6 .get 9 [.val 4, num 0 2] [10, 2],
    store (.val 5) (.val 6) 8 9, load 7 5 9 8, load 8 7 0 9, off 9 8 0], .ret (some (.val 9))⟩, ⟨[], #[], .ret (some (num 0 3))⟩]
def keptOut : Array Block := #[⟨[], #[slot 0 11, env 1, ins 2 .enumTag 1 [.val 1] [12]], .switch (.val 2) [(1, ⟨1, []⟩)] ⟨2, []⟩⟩,
  ⟨[], #[ins 3 (.enumGet 1 0) 10 [.val 1] [12], field 4 0 8 11, ins 5 .get 9 [.val 3, num 0 2] [10, 2],
    store (.val 4) (.val 5) 8 9, load 6 4 9 8, load 7 6 0 9, off 8 7 0], .ret (some (.val 8))⟩, ⟨[], #[], .ret (some (num 0 3))⟩]
def keptShort : Array Block := keptOut.modify 1 fun b => { b with insts := b.insts.eraseIdx! 3 }
def keptWhole : Array Block := put keptOut 1 3 (store (.val 0) (.val 3) 11 10)

#guard well keptIn && well keptOut && ok keptIn keptOut
#guard well keptShort && !ok keptIn keptShort
#guard well keptWhole && !ok keptIn keptWhole

def emptyIn : Array Block := #[⟨[], #[slot 0 15, slot 1 15, ins 2 .make 14 [] [], store (.val 0) (.val 2) 15 14], .ret (some (num 0 3))⟩]
def emptyOut : Array Block := #[⟨[], #[ins 0 .make 14 [] []], .ret (some (num 0 3))⟩]

#guard well emptyIn && well emptyOut && !ok emptyIn emptyOut
#guard (check { trace emptyIn with fns := (trace emptyIn).fns.push (some ⟨head 2 "main.more" [] 3 true, [], some input⟩) }
  { trace emptyOut with fns := (trace emptyOut).fns.push (some ⟨head 2 "main.more" [] 3 true, [], some input⟩) } 0).toBool

def loose (T : Types) : Bool := (check { trace input with tab := { tab with types := T } } { trace output with tab := { tab with types := T } } 0).toBool

#guard loose ty
#guard !loose { ty with lays := ty.lays.set! 12 ⟨16, 8, [[], [12]]⟩ }
#guard !loose { ty with lays := ty.lays.set! 10 ⟨8, 0, [[0]]⟩ }
#guard !loose { ty with lays := ty.lays.set! 10 ⟨4, 8, [[0]]⟩ }

end Ir.Opt.Slot.Tried
