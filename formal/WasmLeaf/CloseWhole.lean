import WasmLeaf.CallFind
import WasmLeaf.CloseSet

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Event)
open Leaf (Contract Goes Reach Moves Done Together Unanswered)

inductive Tail | keep | drop | wrap
deriving DecidableEq, Repr

def Tail.code : Tail → List Wasm.Instr
  | .keep => []
  | .drop => [.drop]
  | .wrap => [.cvt .wrap]

def Tail.fits (e : Tail) (inner outer : List Wasm.ValTy) : Bool :=
  match e with
  | .keep => decide (outer = inner)
  | .drop => decide (inner.length = 1) && decide (outer = [])
  | .wrap => decide (inner = [.i64]) && decide (outer = [.i32])

def Tail.out : Tail → List Wasm.Value → List Wasm.Value
  | .keep, vs => vs
  | .drop, _ => []
  | .wrap, .i64 x :: _ => [.i32 (x.setWidth 32)]
  | .wrap, _ => []

def outer (P : Prog) (M : Ir.Module) (g : FnId) (u : Nat) (e : Tail) : Bool :=
  match P.fn g, M.head? g, P.mod.sig? u, P.mod.body? u with
  | some w, some h, some t', some c => callee P M g w && decide (h.params = []) && !byArea M.tab.types h.ret &&
    decide (t'.params = []) && (match P.mod.sig? w with | some t => e.fits t.results t'.results | none => false) &&
    decide (c.locals = []) && decide (c.code.toList = .call w :: (e.code ++ [.end_])) &&
    (List.range 3).all fun pc => (P.asks u pc).isNone
  | _, _, _, _ => false

def outerFrame (u n : Nat) : Wasm.Frame := ⟨u, 0, n, [], [], []⟩

structure Boot (P : Prog) (M : Ir.Module) (u : Nat) (m0 : Mem) (a : Wasm.State) : Prop where
  frames : ∃ t, P.mod.sig? u = some t ∧ a.frames = [outerFrame u t.results.length]
  globals : ∃ v gs, a.globals = .i32 v :: gs ∧ v.toNat % 16 = 0 ∧ P.lo ≤ v.toNat ∧ v.toNat ≤ P.hi
  mem : MemOk P (sp a) m0 a.mem
  left : a.left ≤ P.limit + 1

inductive Finish (P : Prog) (M : Ir.Module) (W : World) {H : Type} (host : Host H) (g : FnId) (e : Tail) (s0 : Ir.State)
    (a : Wasm.State × H) : Prop
  | wrong {tr : List Event} (w : Ir.Wrong) (b : Wasm.State × H) : Ir.Ends W M s0 tr (.wrong w) → Goes (whole P M host) a tr b →
      Finish P M W host g e s0 a
  | done {tr : List Event} (v : Option Val) (m : Mem) (b : Wasm.State × H) (h : Ir.Head) (ws : List Wasm.Value) (x : Wasm.State) :
      Ir.Ends W M s0 tr (.ret v m) → Goes (whole P M host) a tr b → Wasm.step P.mod b.1 = .done (e.out ws) x →
      M.head? g = some h → Returned M.tab.types [] b.1.mem h.ret v ws → Agree m b.1.mem → b.1.globals = a.1.globals →
      Finish P M W host g e s0 a
  | trap {tr : List Event} (k : Ir.TrapKind) (st : Option Nat) (m : Mem) (b : Wasm.State × H) : Ir.Ends W M s0 tr (.trap k st m) →
      Goes (whole P M host) a tr b → Trapped P k st m b.1 → (k = .stackOverflow → st ≠ none) → Finish P M W host g e s0 a
  | room {tr : List Event} (t : Ir.State) (b : Wasm.State × H) : Ir.Runs W M s0 tr t → Goes (whole P M host) a tr b →
      Fault P b.1 → Finish P M W host g e s0 a
  | halt {tr : List Event} (o : Ir.Ask) (as : List Val) (m : Mem) (b : Wasm.State × H) : Unanswered W M s0 tr o as m →
      Goes (whole P M host) a tr b → (whole P M host).halt o as m b → Finish P M W host g e s0 a
  | forever : Together (whole P M host) W M s0 a → Finish P M W host g e s0 a

theorem goes_one {P : Prog} {M : Ir.Module} {H : Type} {host : Host H} {a b : Wasm.State} (h0 : H) (h : move P a = some b) :
    Goes (whole P M host) (a, h0) [] (b, h0) :=
  .more (C := whole P M host) (a := (a, h0)) (b := (b, h0)) ⟨h, rfl⟩ (.here (C := whole P M host) (b, h0))

theorem outer_run {P : Prog} {M : Ir.Module} {W : World} {H : Type} {host : Host H} {g : FnId} {u : Nat} {e : Tail} {m0 : Mem}
    {a : Wasm.State} (hm : Meets P host W M g) (hc : outer P M g u e = true) (B : Boot P M u m0 a) (h0 : H) :
    Fault P a ∨ ∃ c s0, Ir.start M c g [] m0 = some s0 ∧ Finish P M W host g e s0 (a, h0) := by
  unfold outer at hc
  split at hc
  case h_2 => cases hc
  rename_i w h t' c e1 e2 e3 e4
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, c5⟩, _⟩, c7⟩, c8⟩ := hc
  obtain ⟨h', b0, t, c', C⟩ := callee_sound c1
  have hq : h' = h := Option.some.inj (C.head.symm.trans e2)
  subst hq
  rw [C.sig] at c5
  dsimp only at c5
  have code : ∀ pc : Nat, c.code[pc]? = (Wasm.Instr.call w :: (e.code ++ [.end_]))[pc]? := by
    intro pc
    rw [← Array.getElem?_toList, c7]
  obtain ⟨t1, h1, hf⟩ := B.frames
  rw [e3] at h1
  cases h1
  obtain ⟨v, gs, hg, g1, g2, g3⟩ := B.globals
  have hsp : sp a = v.toNat := sp_of hg
  let fr := outerFrame u t'.results.length
  have hsent : Sent P M.tab.types a.mem (sp a) h' [] [] := by
    unfold Sent
    rw [c3, c2]
    rfl
  obtain ⟨new, T⟩ := C.target hsent
  have hA : At P a fr [] (.call w) := ⟨hf, ⟨c, e4, code 0⟩, c8 0 (by decide)⟩
  have h2 := step_call hA T (st := []) rfl
  by_cases hz : a.left = 0
  · rw [ite_eq_left hz] at h2
    exact .inl (.engine h2)
  rw [ite_eq_right hz] at h2
  refine .inr ?_
  let b := entered a new fr [] []
  have hbg : b.globals = a.globals := rfl
  have hbs : sp b = sp a := sp_congr hbg
  have hnew := activation_locals T.body
  have E : Enter P M g [] m0 b := by
    refine ⟨⟨h', b0, w, new, _, [], [], C.head, C.block, C.hasBody, C.variadic, C.params, C.fn, rfl, T.body, ?_⟩,
      ⟨h', C.head, by rw [c2]; rfl, fun i t v h _ => by rw [c2] at h; cases i <;> cases h⟩, ⟨v, gs, hg⟩, by rw [hbs, hsp]; exact g1,
      by rw [hbs, hsp]; exact g2, by rw [hbs, hsp]; exact g3, by rw [hbs]; exact B.mem, ?_, fun x hx => ?_⟩
    · rw [c3, c2]; rfl
    · show a.left - 1 ≤ P.limit
      have := B.left
      omega
    · obtain ⟨h7, _, _, _, k1, k2, _⟩ := hx
      rw [C.head] at k1
      cases k1
      rw [c3] at k2
      cases k2
  have r1 : Goes (whole P M host) (a, h0) [] (b, h0) := goes_one h0 (hA.move h2)
  obtain ⟨ch, s0, hs, D⟩ := hm _ [] m0 (b, h0) E rfl
  refine ⟨ch, s0, hs, ?_⟩
  cases D with
  | wrong w x k1 k2 => exact .wrong w x k1 (r1.trans k2)
  | trap k st m x k1 k2 k3 k4 => exact .trap k st m x k1 (r1.trans k2) k3 k4
  | deep x k1 k2 k3 =>
    obtain ⟨s, _, _, _, _, j1, _, _⟩ := k1
    exact .room s x j1 (r1.trans k2) k3
  | tight x _ k2 k3 => exact .room s0 x (.here _) (r1.trans k2) k3
  | halt o as m x k1 k2 k3 => exact .halt o as m x k1 (r1.trans k2) k3
  | forever k1 => exact .forever (k1.pre (.here _) r1)
  | ret v' m x k1 k2 k3 =>
    have L : Leave P M g m0 b v' m x.1 := k3
    have S : Sends P M g g [] m0 a a [] := C.sends hsent ⟨h', C.head, by rw [c2]; rfl, fun i t v h _ => by rw [c2] at h; cases i <;> cases h⟩
      (out_none C.head c3)
    have I : Into P w [] [{ fr with pc := fr.pc + 1, stack := [] }] a b := entered_into T.body
    obtain ⟨h7, caller, tl, ws, j1, j2, j3, j4⟩ := L.got S I
    cases j2
    rw [C.head] at j1
    cases j1
    have hty : t.results = ws.map Wasm.Value.type := by
      have h3 := C.want
      unfold sigOf at h3
      rw [returned_types j4] at h3
      split at h3
      · rename_i e2
        cases e2
        cases h3
        rfl
      · cases h3
    have hgl : x.1.globals = a.globals := L.globals
    have j3 : x.1.frames = [⟨u, 1, t'.results.length, [], ws, []⟩] := by
      refine j3.trans ?_
      show [Wasm.Frame.mk u 1 t'.results.length [] (ws ++ []) []] = _
      rw [List.append_nil]
    cases e with
    | keep =>
      have hr : t'.results = t.results := of_decide_eq_true c5
      have hA2 : At P x.1 ⟨u, 1, t'.results.length, [], ws, []⟩ [] .end_ := ⟨j3, ⟨c, e4, code 1⟩, c8 1 (by decide)⟩
      refine .done v' m x h' ws x.1 k1 (r1.trans k2) (hA2.step fun _ _ => ?_) C.head j4 L.mem.agree hgl
      show Wasm.leave x.1 ⟨u, 1, t'.results.length, [], ws, []⟩ [] = _
      unfold Wasm.leave
      have hlen : t'.results.length = ws.length := by rw [hr, hty, List.length_map]
      dsimp only
      rw [ite_eq_right (by omega), hlen, List.take_length]
      rfl
    | drop =>
      have c5 : (decide (t.results.length = 1) && decide (t'.results = [])) = true := c5
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c5
      rw [hty, List.length_map] at c5
      obtain ⟨hlen, hr⟩ := c5
      match ws, hlen with
      | [y], _ =>
        have hA2 : At P x.1 ⟨u, 1, t'.results.length, [], [y], []⟩ [] .drop := ⟨j3, ⟨c, e4, code 1⟩, c8 1 (by decide)⟩
        let x2 : Wasm.State := { x.1 with frames := [⟨u, 2, t'.results.length, [], [], []⟩] }
        have h3 : Wasm.step P.mod x.1 = .next x2 := hA2.step fun _ _ => rfl
        have hA3 : At P x2 ⟨u, 2, t'.results.length, [], [], []⟩ [] .end_ := ⟨rfl, ⟨c, e4, code 2⟩, c8 2 (by decide)⟩
        have r2 : Goes (whole P M host) x [] (x2, x.2) := goes_one x.2 (hA2.move h3)
        have r3 := (r1.trans k2).trans r2
        rw [List.append_nil] at r3
        refine .done v' m (x2, x.2) h' [y] x2 k1 r3 (hA3.step fun _ _ => ?_) C.head j4 L.mem.agree hgl
        show Wasm.leave x2 ⟨u, 2, t'.results.length, [], [], []⟩ [] = _
        unfold Wasm.leave
        dsimp only
        rw [hr]
        rfl
    | wrap =>
      have c5 : (decide (t.results = [.i64]) && decide (t'.results = [.i32])) = true := c5
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c5
      obtain ⟨hlen, hr⟩ := c5
      rw [hty] at hlen
      match ws, hlen with
      | [.i64 y], _ =>
        have hA2 : At P x.1 ⟨u, 1, t'.results.length, [], [.i64 y], []⟩ [] (.cvt .wrap) := ⟨j3, ⟨c, e4, code 1⟩, c8 1 (by decide)⟩
        let x2 : Wasm.State := { x.1 with frames := [⟨u, 2, t'.results.length, [], [.i32 (y.setWidth 32)], []⟩] }
        have h3 : Wasm.step P.mod x.1 = .next x2 := hA2.step fun _ _ => rfl
        have hA3 : At P x2 ⟨u, 2, t'.results.length, [], [.i32 (y.setWidth 32)], []⟩ [] .end_ := ⟨rfl, ⟨c, e4, code 2⟩, c8 2 (by decide)⟩
        have r2 : Goes (whole P M host) x [] (x2, x.2) := goes_one x.2 (hA2.move h3)
        have r3 := (r1.trans k2).trans r2
        rw [List.append_nil] at r3
        refine .done v' m (x2, x.2) h' [.i64 y] x2 k1 r3 (hA3.step fun _ _ => ?_) C.head j4 L.mem.agree hgl
        show Wasm.leave x2 ⟨u, 2, t'.results.length, [], [.i32 (y.setWidth 32)], []⟩ [] = _
        unfold Wasm.leave
        dsimp only
        rw [hr]
        rfl

theorem program_run {n : Nat} {P : Prog} {M : Ir.Module} {W : World} {H : Type} {host : Host H} {calls : Array (Array FnId)}
    {acc base : Array Bool} (hcl : closedIn calls acc base = true) (runtime : ∀ f, base.getD f false = true → Meets P host W M f)
    (each : ∀ f, acc.getD f false = true → GoalAt n P W M (listed calls) f) {g : FnId} (hg : acc.getD g false = true) {u : Nat} {e : Tail}
    (hc : outer P M g u e = true) {m0 : Mem} {a : Wasm.State} (B : Boot P M u m0 a) (h0 : H) :
    Fault P a ∨ ∃ c s0, Ir.start M c g [] m0 = some s0 ∧ Finish P M W host g e s0 (a, h0) :=
  outer_run (closed_meets hcl runtime each g hg) hc B h0

end WasmLeaf
