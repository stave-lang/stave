import WasmLeaf.StepW
import WasmLeaf.Held

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label Body)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World)

def likeL (σ : Nat → Tm) (τ : Nat → Nat) : List SV → List SV → Bool
  | [], [] => true
  | p :: ps, s :: ss => p.ty == s.ty && eqT (subst σ τ p.tm) s.tm && likeL σ τ ps ss
  | _, _ => false

theorem likeL_val {σ : Nat → Tm} {τ : Nat → Nat} (θ : Env) : ∀ {ps ss : List SV}, likeL σ τ ps ss = true →
    ps.map (val (θ.sub σ τ)) = ss.map (val θ) := by
  intro ps
  induction ps with
  | nil =>
    intro ss h
    cases ss with
    | nil => rfl
    | cons s ss => cases h
  | cons p ps ih =>
    intro ss h
    cases ss with
    | nil => cases h
    | cons s ss =>
      simp only [likeL, Bool.and_eq_true, beq_iff_eq] at h
      rw [List.map_cons, List.map_cons, ih h.2]
      congr 1
      have := eqT_eval h.1.2 θ
      rw [subst_eval] at this
      unfold val
      rw [h.1.1, this]

theorem likeL_is {σ : Nat → Tm} {τ : Nat → Nat} {θ : Env} {ps ss : List SV} (h : likeL σ τ ps ss = true) {sh : Sh} {x : Val}
    (hx : Is θ sh x ss) : Is (θ.sub σ τ) sh x ps := by
  have one : ∀ {ty : ValTy} {a : Tm} {ps : List SV}, likeL σ τ ps [⟨ty, a⟩] = true → ∃ b, ps = [⟨ty, b⟩] ∧ eval (θ.sub σ τ) b = eval θ a := by
    intro ty a ps h
    match ps, h with
    | [⟨ty', b⟩], h =>
      simp only [likeL, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h5⟩, _⟩ := h
      exact ⟨b, rfl, by rw [← subst_eval]; exact eqT_eval h5 θ⟩
    | _ :: _ :: _, h => simp [likeL] at h
  have two : ∀ {ty : ValTy} {a a' : Tm} {ps : List SV}, likeL σ τ ps [⟨ty, a⟩, ⟨ty, a'⟩] = true →
      ∃ b b', ps = [⟨ty, b⟩, ⟨ty, b'⟩] ∧ eval (θ.sub σ τ) b = eval θ a ∧ eval (θ.sub σ τ) b' = eval θ a' := by
    intro ty a a' ps h
    match ps, h with
    | ⟨ty', b⟩ :: qs, h =>
      simp only [likeL, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      obtain ⟨b', rfl, h3⟩ := one h2
      exact ⟨b, b', rfl, by rw [← subst_eval]; exact eqT_eval h1 θ, h3⟩
  cases sh with
  | int it => obtain ⟨z, a, rfl, rfl, hi, hn⟩ := hx; obtain ⟨b, rfl, e⟩ := one h; exact ⟨z, b, rfl, rfl, ⟨hi.fits, e.trans hi.ev⟩, hn⟩
  | bool => obtain ⟨z, a, rfl, rfl, e'⟩ := hx; obtain ⟨b, rfl, e⟩ := one h; exact ⟨z, b, rfl, rfl, e.trans e'⟩
  | ptr => obtain ⟨z, a, rfl, rfl, e'⟩ := hx; obtain ⟨b, rfl, e⟩ := one h; exact ⟨z, b, rfl, rfl, e.trans e'⟩
  | fat =>
    obtain ⟨p, n, a, a', rfl, rfl, e1, e2⟩ := hx
    obtain ⟨b, b', rfl, e3, e4⟩ := two h
    exact ⟨p, n, b, b', rfl, rfl, e3.trans e1, e4.trans e2⟩
  | code =>
    obtain ⟨p, n, a, a', rfl, rfl, e1, e2⟩ := hx
    obtain ⟨b, b', rfl, e3, e4⟩ := two h
    exact ⟨p, n, b, b', rfl, rfl, e3.trans e1, e4.trans e2⟩

def likeT (σ : Nat → Tm) (τ : Nat → Nat) : List Tm → List Tm → Bool
  | [], [] => true
  | p :: ps, s :: ss => eqT (subst σ τ p) s && likeT σ τ ps ss
  | _, _ => false

theorem likeT_eval {σ : Nat → Tm} {τ : Nat → Nat} (θ : Env) : ∀ {ps ss : List Tm}, likeT σ τ ps ss = true →
    ps.map (eval (θ.sub σ τ)) = ss.map (eval θ) := by
  intro ps
  induction ps with
  | nil =>
    intro ss h
    cases ss with
    | nil => rfl
    | cons s ss => cases h
  | cons p ps ih =>
    intro ss h
    cases ss with
    | nil => cases h
    | cons s ss =>
      simp only [likeT, Bool.and_eq_true] at h
      rw [List.map_cons, List.map_cons, ih h.2, ← subst_eval, eqT_eval h.1 θ]

def inst (σ : Nat → Tm) (τ : Nat → Nat) (K S : Sym) : Bool :=
  (match K.at_, S.at_ with | .run b p, .run b' p' => b == b' && p == p' | _, _ => false) &&
  K.env.all (fun p => match S.env.lookup p.1 with | some a => p.2.1 == a.1 && likeL σ τ p.2.2 a.2 | none => false) &&
  K.pc == S.pc && likeL σ τ K.locals S.locals && likeL σ τ K.stack S.stack && K.labels == S.labels &&
  eqT (subst σ τ K.sp) S.sp && likeT σ τ K.slots S.slots && K.pend.isEmpty && S.pend.isEmpty && τ K.ver == S.ver &&
  K.facts.all (fun f => decideT S.facts (subst σ τ f.1) == some f.2) &&
  K.mapd.all (fun p => inMap S.mapd (subst σ τ p.1) p.2) && σ 0 == .atom 0 && σ 1 == .atom 1 && K.held.isEmpty

variable {C : Ctx} {cs : Array Ir.Block} {θ : Env} {S : Sym} {s : Ir.State} {a : Wasm.State} {body : Body}

theorem inst_ok {σ : Nat → Tm} {τ : Nat → Nat} {K : Sym} (h : inst σ τ K S = true) (hr : Rel C θ S s a) :
    Rel C (θ.sub σ τ) K s a := by
  unfold inst at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  have h3 : K.pc = S.pc := by simpa using h3
  have h6 : K.labels = S.labels := by simpa using h6
  have h11 : τ K.ver = S.ver := by simpa using h11
  have h14 : σ 0 = .atom 0 := by simpa using h14
  have h15 : σ 1 = .atom 1 := by simpa using h15
  refine ⟨?_, ?_, ?_, hr.left, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h16]; exact HeldOk.nil⟩
  · have hA := hr.at_
    split at h1
    · rename_i b p b' p' e1 e2
      rw [e2] at hA
      rw [e1]
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases hA with
      | run e0 e1 e2 e3 e4 e5 =>
        refine .run e0 e1 e2 e3 e4 fun v x hv => ?_
        have h2 := List.all_eq_true.mp h2 _ (lookup_mem hv)
        dsimp only at h2
        split at h2
        · rename_i x' hx'
          rw [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨y, h3, h4⟩ := e5 v x' hx'
          exact ⟨y, h3, likeL_is h2.2 (h2.1 ▸ h4)⟩
        · cases h2
    · cases h1
  · rw [hr.frames]
    unfold frameOf
    rw [h3, h6, likeL_val θ h4, likeL_val θ h5]
  · rw [hr.globals, ← subst_eval, eqT_eval h7 θ]
  · show θ.mem (τ K.ver) = _
    rw [h11]; exact hr.ver
  · rw [likeT_eval θ h8]; exact hr.slots
  · rw [h9]
    have := hr.mem
    rw [h10] at this
    exact this
  · intro f hf
    have := List.all_eq_true.mp h12 f hf
    rw [beq_iff_eq] at this
    have := decideT_eval hr.facts this
    rwa [subst_eval] at this
  · intro p hp
    have := inMap_ok (List.all_eq_true.mp h13 p hp) hr.mapd
    rwa [subst_eval] at this
  · show eval θ (σ 0) = _ ∧ eval θ (σ 1) = _
    rw [h14, h15]; exact hr.base

inductive Move | ir | wasm | cut
deriving DecidableEq, Repr

structure Unit' where
  P : Prog
  M : Ir.Module
  cs : Array Ir.Block
  hd : Ir.Head
  body : Body
  w : Nat
  ar : Nat
  cap : Nat
  trim : Bool
  rooms : List (Ir.Vid × Nat)

def spill (T : Types) (hd : Ir.Head) (S : Sym) (a : Arg) : Option (List Sym) :=
  match hd.ret with
  | some t => if byArea T (some t) = true ∧ kind T t = some a.1 ∧ (T.lay t).size = a.1.size ∧ a.1.size = 16 then
      some [{ S with at_ := .done, env := [], pend := S.pend ++ storeP (.atom 1) a.1 a.2, mapd := spans (.atom 1) a.1 ++ S.mapd, held := [] }]
    else none
  | none => none

theorem spill_ok (hC : C.Ok) (h : Rel C θ S s a) {r : Arg} (hat : S.at_ = .ret (some r)) {l : List Sym}
    (hg : spill C.M.tab.types C.h S r = some l) : Adv C S s a l := by
  unfold spill at hg
  split at hg
  · rename_i t ht
    split at hg
    · rename_i hq
      obtain ⟨q1, q2, q3, q4⟩ := hq
      cases hg
      have hA := h.at_
      rw [hat] at hA
      cases hA with
      | ret c h1 h2 =>
      rename_i v
      obtain ⟨fr0, hfr, hfo⟩ := hC.frames
      have hfo := hfo (ht ▸ q1)
      have ho : ∀ i < 16, OutArea C.M C.f C.a0 (C.o + BitVec.ofNat 64 i) := fun i hi =>
        ⟨C.h, fr0, _, C.o, hC.head, ht ▸ q1, hfr, hfo, i, by rw [ht]; show i < (C.M.tab.types.lay t).size; omega, rfl⟩
      have in0 := fun i hi => (hC.area _ (ho i hi)).1
      have b0 : C.o.toNat < C.a0.mem.size := by
        obtain ⟨b, hb⟩ := in0 0 (by omega)
        have := Memory.fn_some hb
        rwa [show C.o + BitVec.ofNat 64 0 = C.o from BitVec.add_zero _] at this
      have hsz := hC.size
      have b15 : C.o.toNat + 16 ≤ C.a0.mem.size := by
        obtain ⟨b, hb⟩ := in0 15 (by omega)
        have := Memory.fn_some hb
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega
      have hcap : C.cap ≤ C.o.toNat := by
        have := (hC.area _ (ho 0 (by omega))).2.2.2
        rwa [show C.o + BitVec.ofNat 64 0 = C.o from BitVec.add_zero _] at this
      have hq : eval θ (.atom 1) = C.o := h.base.2
      obtain ⟨bs, k1, k2, k3⟩ := store_ok q2 q3 h2 hq (by omega) (doS θ S.pend a.mem)
      have hsm : (doS θ S.pend a.mem).size = C.a0.mem.size := h.mem.size
      have hm := h.mem.ghost hC.mine (a := C.o) (bs := bs) (by omega) (by omega) (fun i hi => ho i (by omega))
        fun x hx => ⟨(hC.area x hx).2.1, (hC.area x hx).2.2.1⟩
      refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, s, a, ?_, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
      refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, ?_, h.facts,
        (spans_ok hq (by omega) hcap hC.size (by omega)).append h.mapd, h.base, HeldOk.nil⟩
      · refine .done c h1 ht (kind_rep q2 h2 a.mem).1 ?_
        dsimp only
        rw [doS_append, k3, k1]
        intro j b hj
        refine (put_fn (by omega) (by omega)).1 j b ?_
        unfold Ir.cells at hj
        rw [List.getElem?_map] at hj
        cases hb : bs[j]? with
        | none => rw [hb] at hj; cases hj
        | some b' => rw [hb] at hj; cases hj; rfl
      · dsimp only
        rw [doS_append, k3]
        exact hm
    · cases hg
  · cases hg

def Unit'.ir (U : Unit') (S : Sym) : Option (List Sym) :=
  match S.at_ with
  | .ret (some a) => spill U.M.tab.types U.hd S a
  | _ => (give U.M.tab U.cs U.P.places U.hd U.P.lo U.cap U.rooms S).or
      ((hold U.M.tab U.cs U.P.places U.hd U.P.lo U.cap U.rooms S).or (stepI U.M.tab U.cs U.P.places S))
def Unit'.wasm (U : Unit') (S : Sym) : Option (List Sym) := stepW U.P U.M.tab.types U.hd U.body U.w U.ar U.cap S

def gather {α : Type} (k : α → Option (List Sym)) : List α → Option (List Sym)
  | [] => some []
  | x :: xs => match k x with
    | none => none
    | some l => match gather k xs with
      | none => none
      | some r => some (l ++ r)

theorem gather_ok {α : Type} {k : α → Option (List Sym)} : ∀ {xs : List α} {l : List Sym}, gather k xs = some l →
    ∀ x ∈ xs, ∃ l', k x = some l' ∧ ∀ y ∈ l', y ∈ l := by
  intro xs
  induction xs with
  | nil => intro l _ x hx; cases hx
  | cons y ys ih =>
    intro l h x hx
    unfold gather at h
    split at h
    · cases h
    · rename_i l1 h1
      split at h
      · cases h
      · rename_i l2 h2
        cases h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨l1, h1, fun _ h => List.mem_append_left _ h⟩
        · obtain ⟨l', h3, h4⟩ := ih h2 x hx
          exact ⟨l', h3, fun z hz => List.mem_append_right _ (h4 z hz)⟩

def run {A : Type} (U : Unit') (plan : A → Sym → Move × A) : Nat → A → Sym → Option (List Sym)
  | 0, _, _ => none
  | n + 1, x, S => match plan x S with
    | (.cut, _) => some [S]
    | (.ir, y) => match U.ir S with
      | none => none
      | some l => gather (run U plan n y) l
    | (.wasm, y) => match U.wasm S with
      | none => none
      | some l => gather (run U plan n y) l

structure Fits' (C : Ctx) (U : Unit') : Prop where
  P : U.P = C.P
  M : U.M = C.M
  cs : C.M.body? C.f = some U.cs
  hd : U.hd = C.h
  body : C.P.mod.body? C.w = some U.body
  w : U.w = C.w
  ar : U.ar = C.ar
  cap : U.cap = C.cap

structure Hist (C : Ctx) (s0 : Ir.State) (a1 : Wasm.State) (im wm : Bool) (s : Ir.State) (a : Wasm.State) : Prop where
  ir : Ir.Runs C.W C.M s0 [] s
  wasm : Leaf.Goes (contract C.P C.M) a1 [] a
  im : im = true → Leaf.Passes C.W C.M s0 [] s
  wm : wm = true → Leaf.Moves (contract C.P C.M) a1 [] a

theorem Hist.next {s0 : Ir.State} {a1 : Wasm.State} {im wm im' wm' : Bool} {s s' : Ir.State} {a a' : Wasm.State} (h : Hist C s0 a1 im wm s a)
    (hi : (s' = s ∧ im' = im) ∨ ((∃ c, C.step c s = .next s' ∨ ∃ t c', C.step c s = .next t ∧ C.step c' t = .next s') ∧ im' = true))
    (hw : (a' = a ∧ wm' = wm) ∨ (move C.P a = some a' ∧ wm' = true)) : Hist C s0 a1 im' wm' s' a' := by
  have h1 : Ir.Runs C.W C.M s0 [] s' ∧ (im' = true → Leaf.Passes C.W C.M s0 [] s') := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨⟨c, hc | ⟨t, c', hc, hc'⟩⟩, _⟩
    · exact ⟨h.ir, h.im⟩
    · have := Leaf.Passes.of_runs h.ir (Ir.Step.silent hc)
      exact ⟨this.runs, fun _ => this⟩
    · have := Leaf.Passes.of_runs (Leaf.Passes.of_runs h.ir (Ir.Step.silent hc)).runs (Ir.Step.silent hc')
      exact ⟨this.runs, fun _ => this⟩
  have h2 : Leaf.Goes (contract C.P C.M) a1 [] a' ∧ (wm' = true → Leaf.Moves (contract C.P C.M) a1 [] a') := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨hm, _⟩
    · exact ⟨h.wasm, h.wm⟩
    · have := Leaf.Moves.of_goes h.wasm (show (contract C.P C.M).next a a' from hm)
      exact ⟨this.goes, fun _ => this⟩
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

theorem run_ok {A : Type} {U : Unit'} (hU : Fits' C U) (hC : C.Ok) {plan : A → Sym → Move × A} {s0 : Ir.State} {a1 : Wasm.State} :
    ∀ (n : Nat) (x : A) {S : Sym} {θ : Env} {s : Ir.State} {a : Wasm.State} {l : List Sym}, run U plan n x S = some l → Rel C θ S s a →
    Hist C s0 a1 S.im S.wm s a →
    (∃ s a, Hist C s0 a1 false false s a ∧ Stop C s a) ∨
      ∃ S' ∈ l, ∃ θ' s' a', Rel C θ' S' s' a' ∧ Hist C s0 a1 S'.im S'.wm s' a' := by
  intro n
  induction n with
  | zero => intro x S θ s a l h; cases h
  | succ n ih =>
    intro x S θ s a l h hr hh
    have go : ∀ {y : A} {l1 : List Sym}, Adv C S s a l1 → gather (run U plan n y) l1 = some l →
        (∃ s a, Hist C s0 a1 false false s a ∧ Stop C s a) ∨ ∃ S' ∈ l, ∃ θ' s' a', Rel C θ' S' s' a' ∧ Hist C s0 a1 S'.im S'.wm s' a' := by
      intro y l1 hA hg
      rcases hA with hA | ⟨S', h1, θ', s', a', h2, h3, h4⟩
      · exact .inl ⟨s, a, ⟨hh.ir, hh.wasm, fun h => (nomatch h), fun h => (nomatch h)⟩, hA⟩
      · obtain ⟨l2, h5, h6⟩ := gather_ok hg S' h1
        rcases ih y h5 h2 (hh.next h3 h4) with h7 | ⟨S2, h7, h8⟩
        · exact .inl h7
        · exact .inr ⟨S2, h6 _ h7, h8⟩
    unfold run at h
    split at h
    · cases h
      exact .inr ⟨S, List.mem_singleton.mpr rfl, θ, s, a, hr, hh⟩
    · split at h
      · cases h
      · rename_i l1 h1
        unfold Unit'.ir at h1
        split at h1
        · rename_i r hat
          rw [hU.M, hU.hd] at h1
          exact go (spill_ok hC hr hat h1) h
        · rw [hU.M, hU.P, hU.cap, hU.hd] at h1
          rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
          · exact go (give_ok hC hU.cs hr h1) h
          · rcases Option.or_eq_some_iff.mp h1 with h1 | ⟨_, h1⟩
            · exact go (hold_ok hC hU.cs hr h1) h
            · exact go (stepI_ok hC hU.cs hr h1) h
    · split at h
      · cases h
      · rename_i l1 h1
        unfold Unit'.wasm at h1
        rw [hU.M, hU.P, hU.hd, hU.w, hU.ar, hU.cap] at h1
        exact go (stepW_ok hC hU.body hr h1) h

def covered (find : Sym → Sym → (Nat → Tm) × (Nat → Nat)) (cuts : List Sym) (S : Sym) : Bool :=
  S.im && S.wm && cuts.any fun K => K.pc == S.pc && (let m := find K S; inst m.1 m.2 K S)

def sound {A : Type} (U : Unit') (plan : A → Sym → Move × A) (x : A) (find : Sym → Sym → (Nat → Tm) × (Nat → Nat)) (fuel : Nat) (cuts : List Sym) : Bool :=
  cuts.all fun K => match run U plan fuel x { K with im := false, wm := false } with
    | none => false
    | some l => l.all (covered find cuts)

def Inv (C : Ctx) (cuts : List Sym) (s : Ir.State) (a : Wasm.State) : Prop := ∃ K ∈ cuts, ∃ θ, Rel C θ K s a

theorem sound_ok {A : Type} {U : Unit'} (hU : Fits' C U) (hC : C.Ok) {plan : A → Sym → Move × A} {x : A}
    {find : Sym → Sym → (Nat → Tm) × (Nat → Nat)} {fuel : Nat} {cuts : List Sym} (h : sound U plan x find fuel cuts = true)
    (args : List Val) (s : Ir.State) (a : Wasm.State) (hi : Inv C cuts s a) :
    Leaf.Turn (contract C.P C.M) C.W C.M (fun _ => []) C.f args C.m0 C.a0 (Inv C cuts) s a := by
  obtain ⟨K, h1, θ, h2⟩ := hi
  have h3 := List.all_eq_true.mp h K h1
  split at h3
  · cases h3
  · rename_i l h4
    have h5 : Rel C θ { K with im := false, wm := false } s a :=
      ⟨h2.at_, h2.frames, h2.globals, h2.left, h2.ver, h2.slots, h2.mem, h2.facts, h2.mapd, h2.base, h2.held⟩
    rcases run_ok hU hC fuel x h4 h5 (s0 := s) (a1 := a) ⟨.here _, .here _, fun h => (nomatch h), fun h => (nomatch h)⟩ with
      ⟨s', a', h6, h7⟩ | ⟨S', h6, θ', s', a', h7, h8⟩
    · cases h7 with
      | wrong c w h8 => exact .wrong w a' ⟨s', c, h6.ir, h8⟩ h6.wasm
      | wrong2 c c' t w h8 h9 => exact .wrong w a' ⟨t, c', (Leaf.Passes.of_runs h6.ir (Ir.Step.silent h8)).runs, h9⟩ h6.wasm
      | halt c as k h8 h9 h10 => exact .halt _ as s'.mem a' ⟨⟨s', c, k, h6.ir, h8, rfl⟩, hC.mute as s'.mem⟩ h6.wasm ⟨rfl, h9, h10⟩
      | trap c k st m h8 h9 h10 => exact .trap k st m a' ⟨s', c, h6.ir, h8⟩ h6.wasm h9 h10
      | ret c v m b h8 h9 h10 => exact .ret v m b ⟨s', c, h6.ir, h8⟩ (h6.wasm.trans (.more h9 (.here _))) h10
    · have h9 := List.all_eq_true.mp h3 S' h6
      unfold covered at h9
      simp only [Bool.and_eq_true] at h9
      obtain ⟨⟨h10, h11⟩, h12⟩ := h9
      obtain ⟨K', h13, h14⟩ := List.any_eq_true.mp h12
      rw [Bool.and_eq_true] at h14
      exact .go s' a' (h8.im h10) (h8.wm h11) ⟨K', h13, _, inst_ok h14.2 h7⟩

end WasmLeaf
