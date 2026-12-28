import Leaf.CloseOutside
import Ir.Typed
import Wasm.Step

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Event)
open Leaf (Contract Goes)

structure Prog where
  mod : Wasm.Module
  fn : FnId → Option Nat
  lo : Nat
  hi : Nat
  floor : Nat → Nat
  need : Nat → Nat
  handler : Option Nat
  siteAt : Nat → Nat → Option (Ir.TrapKind × Option Nat)
  asks : Nat → Nat → Option Ir.Ask
  strs : Nat → Option Nat
  statics : Nat → Option Nat
  slots : FnId → Option Nat
  tables : Ir.Table → Option Nat
  pick : Wasm.State → Wasm.Value
  limit : Nat

structure Prog.Ok (P : Prog) : Prop where
  hi : P.hi < 2 ^ 32
  low : 0 < P.lo
  floor : ∀ w, P.lo ≤ P.floor w
  aligned : P.hi % 16 = 0
  named : ∀ w pc, P.siteAt w pc ≠ some (.stackOverflow, none)
  pick : ∀ a k, Wasm.step P.mod a = .ask .number k → (k (P.pick a)).isSome = true

structure Placed (P : Prog) (W : World) : Prop where
  strs : ∀ i a, P.strs i = some a → W.strAddr i = BitVec.ofNat 64 a
  statics : ∀ i a, P.statics i = some a → W.staticAddr i = BitVec.ofNat 64 a
  tables : ∀ t a, P.tables t = some a → W.table t = BitVec.ofNat 64 a
  slots : ∀ f n, P.slots f = some n → W.fnAddr f = BitVec.ofNat 64 n
  back : ∀ a f, W.fnAt a = some f → ∃ n, P.slots f = some n ∧ a = BitVec.ofNat 64 n
  mute : ∀ as m r seen m', ¬ W.outside (.sys .wasmUnreachable) as m r seen m'

def sp (a : Wasm.State) : Nat := (a.sp?.getD 0).toNat

def Below (P : Prog) (top : Nat) (x : BitVec 64) : Prop := P.lo ≤ x.toNat ∧ x.toNat < top

def Agree (m : Mem) (g : Wasm.Memory) : Prop :=
  ∀ r ∈ m.live, ∀ i : Nat, i < r.size →
    (∃ b : BitVec 8, g.fn (r.base + BitVec.ofNat 64 i) = some b) ∧
    ∀ b : UInt8, m.byte (r.base + BitVec.ofNat 64 i) = some b → g.fn (r.base + BitVec.ofNat 64 i) = some (BitVec.ofNat 8 b.toNat)

structure MemOk (P : Prog) (top : Nat) (m : Mem) (g : Wasm.Memory) : Prop where
  ok : m.Ok
  agree : Agree m g
  size : P.hi ≤ g.size ∧ g.size ≤ 2 ^ 32
  off : ∀ r ∈ m.live, top ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ g.size

theorem MemOk.above {P : Prog} {top : Nat} {m : Mem} {g : Wasm.Memory} (h : MemOk P top m g) {r : Ir.Region} (hr : r ∈ m.live)
    {x : BitVec 64} (hx : r.has x 1 = true) : top ≤ x.toNat := by
  have := (h.off r hr).1
  simp only [Ir.Region.has, Bool.and_eq_true, decide_eq_true_eq] at hx
  omega

theorem MemOk.apart {P : Prog} {top : Nat} {m : Mem} {g : Wasm.Memory} (h : MemOk P top m g) :
    ∀ r ∈ m.live, ∀ x : BitVec 64, r.has x 1 = true → ¬ Below P top x := fun _ hr _ hx hb =>
  absurd hb.2 (Nat.not_lt.mpr (h.above hr hx))

theorem Agree.inside {m : Mem} {g : Wasm.Memory} (h : Agree m g) (ho : m.Ok) {r : Ir.Region} (hr : r ∈ m.live) (h0 : 0 < r.size) :
    r.base.toNat + r.size ≤ g.size := by
  obtain ⟨⟨b, hb⟩, _⟩ := h r hr (r.size - 1) (by omega)
  have h1 := Wasm.Memory.fn_some hb
  have h2 := ho.fits r hr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

def ImageAt (g : Wasm.Memory) (cs : Ir.Cells) (a : BitVec 64) : Prop :=
  ∀ (j : Nat) (b : UInt8), cs[j]? = some (some b) → g.fn (a + BitVec.ofNat 64 j) = some (BitVec.ofNat 8 b.toNat)

inductive Shape
  | zero | int32 | int64 | f32 | f64 | pair | area | none
deriving DecidableEq, Repr

def shape (T : Types) (t : Ty) : Shape :=
  match T.key t with
  | .int _ w => if w.bits = 64 then .int64 else .int32
  | .bool | .char => .int32
  | .ref _ u | .ptr _ u => if T.wide u then .pair else .int64
  | .fn _ _ _ => .pair
  | .float .f32 => .f32
  | .float .f64 => .f64
  | .float _ => .none
  | _ => if (T.lay t).size = 0 then .zero else .area

def Rep (T : Types) (g : Wasm.Memory) (t : Ty) (v : Val) (vs : List Wasm.Value) : Prop :=
  T.ok t v ∧
  match shape T t with
  | .zero => vs = []
  | .int32 => vs = [.i32 (BitVec.ofInt 32 v.toInt)]
  | .int64 => vs = [.i64 v.word]
  | .f32 => ∃ bs, v = .bits bs ∧ vs = [.f32 (BitVec.ofNat 32 (Ir.nat bs))]
  | .f64 => ∃ bs, v = .bits bs ∧ vs = [.f64 (BitVec.ofNat 64 (Ir.nat bs))]
  | .pair => (∃ a n, v = .fat a n ∧ vs = [.i64 a, .i64 n]) ∨ ∃ f e, v = .code f e ∧ vs = [.i64 f, .i64 e]
  | .area => ∃ a, vs = [.i64 a] ∧ a.toNat + (T.lay t).size ≤ g.size ∧ ImageAt g (T.store t v) a
  | .none => False

def Apart (P : Prog) (T : Types) (top : Nat) (t : Ty) (vs : List Wasm.Value) : Prop :=
  ∀ a, shape T t = .area → vs = [.i64 a] → ∀ i, i < (T.lay t).size → ¬ Below P top (a + BitVec.ofNat 64 i)

def Args (P : Prog) (T : Types) (g : Wasm.Memory) (top : Nat) : List Ty → List Val → List Wasm.Value → Prop
  | [], [], vs => vs = []
  | t :: ts, v :: as, vs => ∃ p q, vs = p ++ q ∧ Rep T g t v p ∧ Apart P T top t p ∧ Args P T g top ts as q
  | _, _, _ => False

def byArea (T : Types) (t : Option Ty) : Bool :=
  match t with
  | none => false
  | some t => match shape T t with | .pair | .area => true | _ => false

def outSize (T : Types) (t : Option Ty) : Nat := (t.map fun t => (T.lay t).size).getD 0

def OutArea (M : Ir.Module) (f : FnId) (a0 : Wasm.State) (x : BitVec 64) : Prop :=
  ∃ h fr rest a, M.head? f = some h ∧ byArea M.tab.types h.ret = true ∧ a0.frames = fr :: rest ∧
    fr.locals[0]? = some (.i64 a) ∧ ∃ i, i < outSize M.tab.types h.ret ∧ x = a + BitVec.ofNat 64 i

structure Enter (P : Prog) (M : Ir.Module) (f : FnId) (args : List Val) (m : Mem) (a : Wasm.State) : Prop where
  head : ∃ h b w fr caller rest vs, M.head? f = some h ∧ M.block? f 0 = some b ∧ h.hasBody = true ∧ h.variadic = false ∧
    b.params.map Prod.snd = h.params ∧ P.fn f = some w ∧ a.frames = fr :: caller :: rest ∧
    P.mod.activation w vs = some fr ∧
    if byArea M.tab.types h.ret then ∃ out as, vs = .i64 out :: as ∧ Args P M.tab.types a.mem (sp a) h.params args as
    else Args P M.tab.types a.mem (sp a) h.params args vs
  typed : Ir.ArgsOk M f args
  stack : ∃ v gs, a.globals = .i32 v :: gs
  align : sp a % 16 = 0
  low : P.lo ≤ sp a
  high : sp a ≤ P.hi
  mem : MemOk P (sp a) m a.mem
  left : a.left ≤ P.limit
  out : ∀ x, OutArea M f a x → (∃ b : BitVec 8, a.mem.fn x = some b) ∧ sp a ≤ x.toNat ∧ ∀ r ∈ m.live, r.has x 1 = false

def New (P : Prog) (m0 : Mem) (g0 : Wasm.Memory) (r : Ir.Region) : Prop :=
  (r.size = 0 → P.hi ≤ r.base.toNat) ∧ ∀ x : BitVec 64, r.has x 1 = true → g0.fn x = none ∨ ∃ q ∈ m0.live, q.has x 1 = true

def Fresh (P : Prog) (m0 : Mem) (g0 : Wasm.Memory) (m : Mem) : Prop := ∀ r ∈ m.live, r ∈ m0.live ∨ New P m0 g0 r

def Result (T : Types) (a0 : Wasm.State) (g : Wasm.Memory) (t : Option Ty) (v : Option Val) (vs : List Wasm.Value) : Prop :=
  match t, v with
  | none, none => vs = []
  | some t, some v =>
    if byArea T (some t) then vs = [] ∧ T.ok t v ∧ ∃ fr rest a, a0.frames = fr :: rest ∧ fr.locals[0]? = some (.i64 a) ∧
      ImageAt g (T.store t v) a
    else Rep T g t v vs
  | _, _ => False

structure Leave (P : Prog) (M : Ir.Module) (f : FnId) (m0 : Mem) (a0 : Wasm.State) (v : Option Val) (m : Mem)
    (a : Wasm.State) : Prop where
  back : ∃ h fr caller rest vs, M.head? f = some h ∧ a0.frames = fr :: caller :: rest ∧
    a.frames = { caller with stack := vs ++ caller.stack } :: rest ∧ Result M.tab.types a0 a.mem h.ret v vs
  globals : a.globals = a0.globals
  left : a.left = a0.left + 1
  mem : MemOk P (sp a0) m a.mem
  live : Fresh P m0 a0.mem m
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  size : a0.mem.size ≤ a.mem.size
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem.fn x = some b → ¬ Below P (sp a0) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ OutArea M f a0 x → a.mem.fn x = some b

def kindCode : Ir.TrapKind → Nat
  | .bounds => 0
  | .overflow => 1
  | .divByZero => 2
  | .assert => 3
  | .outOfMemory => 4
  | .stackOverflow => 5
  | .unwrap => 6
  | .unsupportedCpu => 7
  | .deadlock => 8
  | .contract => 9

def Tells (P : Prog) (k : Ir.TrapKind) (st : Option Nat) (a : Wasm.State) : Prop :=
  (Wasm.step P.mod a = .trap .unreachable ∧ ∃ w pc, a.at? = some (w, pc) ∧ P.siteAt w pc = some (k, st)) ∨
  ∃ h b fr rest n tl, P.handler = some h ∧ a.frames = fr :: rest ∧ P.mod.body? fr.fn = some b ∧
    b.code[fr.pc]? = some (.call h) ∧ fr.stack = .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 (kindCode k)) :: tl ∧
    ((st = some n ∧ n < 2 ^ 32 - 1) ∨
      (n = 2 ^ 32 - 1 ∧ (st = none ∨ ∃ w pc, a.at? = some (w, pc) ∧ P.siteAt w pc = some (k, st))))

def Trapped (P : Prog) (k : Ir.TrapKind) (st : Option Nat) (m : Mem) (a : Wasm.State) : Prop :=
  Agree m a.mem ∧ Tells P k st a

inductive Fault (P : Prog) (a : Wasm.State) : Prop
  | engine : Wasm.step P.mod a = .full → Fault P a
  | frame {b : Wasm.State} {w : Nat} : a.at? = some (w, 0) → sp a < P.floor w + P.need w → Wasm.Steps P.mod a b →
      ((∃ st, Tells P .stackOverflow st b) ∨ Wasm.step P.mod b = .trap .unreachable) → Fault P a

def askAt (P : Prog) (a : Wasm.State) : Option Ir.Ask := a.at?.bind fun p => P.asks p.1 p.2

def move (P : Prog) (a : Wasm.State) : Option Wasm.State :=
  match askAt P a, Wasm.step P.mod a with
  | none, .next b => some b
  | none, .ask .number k => k (P.pick a)
  | _, _ => none

def contract (P : Prog) (M : Ir.Module) : Contract where
  State := Wasm.State
  next a b := move P a = some b
  talk _ _ _ := False
  room a := a.left
  size _ := 1
  own _ := P.limit + 1
  enter := Enter P M
  leave f _ m0 a0 v m a := Leave P M f m0 a0 v m a
  trap := Trapped P
  fault := Fault P
  halt o _ m a := o = .sys .wasmUnreachable ∧ Agree m a.mem ∧ Wasm.step P.mod a = .trap .unreachable

abbrev Host (H : Type) := H → Nat → Nat → Bool × H

def topBytes (a : Wasm.State) : List UInt8 :=
  match a.frames with
  | { stack := .i32 v :: _, .. } :: _ => Ir.bytes 4 v.toNat
  | { stack := .i64 v :: _, .. } :: _ => Ir.bytes 8 v.toNat
  | _ => []

def answer (P : Prog) {H : Type} (host : Host H) (h : H) (a : Wasm.State) : Option (Event × Wasm.State × H) :=
  match askAt P a, Wasm.step P.mod a with
  | some (.sys .wasmMemorySize), .next b => some (⟨.sys .wasmMemorySize, [], topBytes b, []⟩, b, h)
  | some (.sys .wasmHeapBase), .next b => some (⟨.sys .wasmHeapBase, [], topBytes b, []⟩, b, h)
  | some (.sys .wasmMemoryGrow), .ask (.grow n) k =>
    let r := host h a.mem.pages n
    let v : BitVec 32 := if r.1 then BitVec.ofNat 32 a.mem.pages else BitVec.allOnes 32
    ((k (.i32 v)).or (k (.i32 (BitVec.allOnes 32)))).map fun b => (⟨.sys .wasmMemoryGrow, [.int n], topBytes b, []⟩, b, r.2)
  | _, _ => none

def whole (P : Prog) (M : Ir.Module) {H : Type} (host : Host H) : Contract :=
  (contract P M).heard H (fun _ _ _ => False) (answer P host)

def Meets (P : Prog) {H : Type} (host : Host H) (W : World) (M : Ir.Module) (f : FnId) : Prop :=
  Leaf.Meets (whole P M host) W M f

def Goal (P : Prog) (W : World) (M : Ir.Module) (calls : FnId → List FnId) (f : FnId) : Prop :=
  ∀ args m0 a0, Enter P M f args m0 a0 → ∃ R, Leaf.FnSim (contract P M) W M calls f args m0 a0 R

theorem quiet (P : Prog) (M : Ir.Module) : ∀ a e b, ¬ (contract P M).talk a e b := fun _ _ _ h => h

theorem contract_sole (P : Prog) (M : Ir.Module) : (contract P M).Sole where
  next h k := Option.some.inj (Eq.trans (Eq.symm h) k)
  talk h := h.elim
  apart _ h := h

theorem answer_still (P : Prog) (M : Ir.Module) {H : Type} (host : Host H) {h : H} {a : Wasm.State}
    {r : Event × Wasm.State × H} (e : answer P host h a = some r) (b : Wasm.State) : ¬ (contract P M).next a b := by
  intro k
  have k : move P a = some b := k
  unfold answer at e
  unfold move at k
  cases ha : askAt P a with
  | none => rw [ha] at e; cases e
  | some o => rw [ha] at k; cases k

theorem whole_sole (P : Prog) (M : Ir.Module) {H : Type} (host : Host H) : (whole P M host).Sole :=
  (contract_sole P M).heard fun h b => answer_still P M host h b

theorem Goal.meets {P : Prog} {H : Type} (host : Host H) {W : World} {M : Ir.Module} {calls : FnId → List FnId}
    {fs given : List FnId} (runtime : ∀ f ∈ given, Meets P host W M f) (each : ∀ f ∈ fs, Goal P W M calls f)
    (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs ∨ g ∈ given) : ∀ f ∈ fs, Meets P host W M f :=
  Leaf.close_heard (quiet P M) runtime (fun f hf => .inr (each f hf)) closed

theorem Goal.alone {P : Prog} {H : Type} (host : Host H) {W : World} {M : Ir.Module} {f : FnId}
    (h : Goal P W M (fun _ => []) f) : Meets P host W M f :=
  Goal.meets (calls := fun _ => []) (fs := [f]) (given := []) host (fun _ hg => nomatch hg)
    (fun g hg => by cases List.mem_singleton.mp hg; exact h) (fun _ _ _ hg => nomatch hg) f (List.mem_singleton.mpr rfl)

end WasmLeaf
