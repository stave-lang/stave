import WasmLeaf.CallSound

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)

def Head.env (h : Head) (ps : List Tm) (θ : Env) (g : Memory) : Env :=
  ⟨fun i => if i < h.atoms then θ.atom i else eval θ (ps.getD (i - h.atoms) (.const 0)), fun v => if v ≤ h.ver then θ.mem v else g⟩

theorem head_same (h : Head) (ps : List Tm) (θ : Env) (g : Memory) : Same h.atoms h.ver θ (h.env ps θ g) :=
  ⟨fun _ hn => ite_eq_left hn, fun _ hv => ite_eq_left hv⟩

theorem pin_ok {h : Head} {ps : List Tm} {θ : Env} {g : Memory} {t : Tm} {j : Nat} (e : h.pin t = some j) :
    eval (h.env ps θ g) t = eval θ (ps.getD j (.const 0)) := by
  unfold Head.pin at e
  split at e
  · rename_i i
    split at e
    · rename_i hi
      cases e
      exact ite_eq_right (Nat.not_lt.mpr hi)
    · cases e
  · cases e

theorem fitE_ok {h : Head} {ps : List Tm} {θ : Env} {g : Memory} {x y : SV} (e : fitE h ps x y = true) :
    x.ty = y.ty ∧ eval (h.env ps θ g) x.tm = eval θ y.tm := by
  unfold fitE at e
  rw [Bool.and_eq_true, beq_iff_eq] at e
  refine ⟨e.1, ?_⟩
  have e2 := e.2
  split at e2
  · rename_i j hj
    rw [pin_ok hj, beq_iff_eq.mp e2]
  · rw [Bool.and_eq_true, beq_iff_eq] at e2
    rw [(head_same h ps θ g).eval e2.1, e2.2]

theorem fitL_ok {h : Head} {ps : List Tm} {θ : Env} {g : Memory} {n : Nat} (B : Based θ n) {x y : SV} (e : fitL h ps n x y = true) :
    val (h.env ps θ g) x = val θ y := by
  unfold fitL at e
  split at e
  · rename_i j hj
    rw [← sameS_ok B e]
    unfold val
    rw [pin_ok hj]
  · rw [Bool.and_eq_true] at e
    rw [← sameS_ok B e.2]
    unfold val
    rw [(head_same h ps θ g).eval e.1]

inductive Both (Q : SV → SV → Prop) : List SV → List SV → Prop
  | nil : Both Q [] []
  | cons {x y : SV} {xs ys : List SV} : Q x y → Both Q xs ys → Both Q (x :: xs) (y :: ys)

theorem all2_ok {f : SV → SV → Bool} {Q : SV → SV → Prop} (hf : ∀ x y, f x y = true → Q x y) :
    ∀ {xs ys : List SV}, all2 f xs ys = true → Both Q xs ys
  | [], [], _ => .nil
  | x :: xs, y :: ys, e => by
    unfold all2 at e
    rw [Bool.and_eq_true] at e
    exact .cons (hf _ _ e.1) (all2_ok hf e.2)
  | [], _ :: _, e => by cases e
  | _ :: _, [], e => by cases e

theorem maps_eq {θ θ' : Env} : ∀ {xs ys : List SV}, Both (fun x y => val θ' x = val θ y) xs ys → xs.map (val θ') = ys.map (val θ)
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, List.map_cons, h, maps_eq t]

theorem is_moved {θ θ' : Env} {sh : Sh} {x : Val} {ss ts : List SV} (hx : Is θ sh x ts)
    (h : Both (fun a b => a.ty = b.ty ∧ eval θ' a.tm = eval θ b.tm) ss ts) : Is θ' sh x ss := by
  have one : ∀ {t : ValTy} {a : Tm} {ss : List SV}, Both (fun a b => a.ty = b.ty ∧ eval θ' a.tm = eval θ b.tm) ss [⟨t, a⟩] →
      ∃ b, ss = [⟨t, b⟩] ∧ eval θ' b = eval θ a := by
    intro t a ss h
    cases h with
    | cons h1 h2 =>
      cases h2
      rename_i s
      obtain ⟨u, b⟩ := s
      obtain ⟨e, h1⟩ := h1
      dsimp only at e h1
      subst e
      exact ⟨b, rfl, h1⟩
  have two : ∀ {t u : ValTy} {a b : Tm} {ss : List SV}, Both (fun a b => a.ty = b.ty ∧ eval θ' a.tm = eval θ b.tm) ss [⟨t, a⟩, ⟨u, b⟩] →
      ∃ c d, ss = [⟨t, c⟩, ⟨u, d⟩] ∧ eval θ' c = eval θ a ∧ eval θ' d = eval θ b := by
    intro t u a b ss h
    cases h with
    | cons h1 h2 =>
      obtain ⟨d, rfl, e2⟩ := one h2
      rename_i s
      obtain ⟨v, c⟩ := s
      obtain ⟨e, h1⟩ := h1
      dsimp only at e h1
      subst e
      exact ⟨c, d, rfl, h1, e2⟩
  cases sh with
  | int it =>
    obtain ⟨z, a, rfl, rfl, hi, hn⟩ := hx
    obtain ⟨b, rfl, e⟩ := one h
    exact ⟨z, b, rfl, rfl, ⟨hi.fits, e.trans hi.ev⟩, hn⟩
  | bool =>
    obtain ⟨z, a, rfl, rfl, e0⟩ := hx
    obtain ⟨b, rfl, e⟩ := one h
    exact ⟨z, b, rfl, rfl, e.trans e0⟩
  | ptr =>
    obtain ⟨z, a, rfl, rfl, e0⟩ := hx
    obtain ⟨b, rfl, e⟩ := one h
    exact ⟨z, b, rfl, rfl, e.trans e0⟩
  | fat =>
    obtain ⟨z, n, a, b, rfl, rfl, e0, e1⟩ := hx
    obtain ⟨c, d, rfl, e2, e3⟩ := two h
    exact ⟨z, n, c, d, rfl, rfl, e2.trans e0, e3.trans e1⟩
  | code =>
    obtain ⟨z, n, a, b, rfl, rfl, e0, e1⟩ := hx
    obtain ⟨c, d, rfl, e2, e3⟩ := two h
    exact ⟨z, n, c, d, rfl, rfl, e2.trans e0, e3.trans e1⟩

theorem lookup_all {β : Type} {q : Vid × β → Bool} : ∀ {l : List (Vid × β)}, l.all q = true → ∀ {v : Vid} {a : β}, l.lookup v = some a → q (v, a) = true
  | [], _, _, _, h => by cases h
  | (u, b) :: l, hl, v, a, h => by
    rw [List.all_cons, Bool.and_eq_true] at hl
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      rw [beq_iff_eq.mp e]
      exact hl.1
    · exact lookup_all hl.2 h

variable {C : Ctx} {W : World} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {θ : Env} {k : Know} {p : Pt} {w : Spot}
variable {s : Ir.State} {a : Wasm.State}

theorem land_ok {h : Head} {ps : List Tm} {blk : Nat} {env : VEnv} {fi : Ir.Frame} (R : Rel C own m0 a0 rest θ k p w s a)
    (H : Here C.f own θ ⟨blk, 0, env, []⟩ fi) (e : land h ps k blk env w = true) :
    ∃ θ', Rel C own m0 a0 rest θ' h.know { h.pt with big := [] } h.spot ⟨[fi], s.mem⟩ a := by
  unfold land at e
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3, e4, e5⟩, ⟨e6, e7⟩, e8⟩, e9⟩, ⟨⟨e10, e11⟩, e12⟩, e13⟩ := e
  unfold Head.ok at e1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e1
  obtain ⟨⟨⟨c9, c⟩, v1⟩, v2⟩ := e1
  unfold inK at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := c
  let θ' := h.env ps θ a.mem
  have S : Same h.atoms h.ver θ θ' := head_same h ps θ a.mem
  have hb := R.knows.base
  have B := R.knows.based
  have hm : θ'.mem h.know.ver = a.mem := by rw [v1]; exact ite_eq_right (by omega)
  have hin : ∀ {α : Type} [DecidableEq α] {l r : List α}, l.all (fun f => decide (f ∈ r)) = true → ∀ x ∈ l, x ∈ r := by
    intro α _ l r hl x hx
    exact of_decide_eq_true (List.all_eq_true.mp hl x hx)
  refine ⟨θ', ⟨⟨fi, rfl, H.fn, H.blk.trans e2.symm, H.pos.trans v2.symm, H.slots, ?_, bigNone⟩, ?_, R.left, ?_, ?_, ?_, ?_, ?_, ?_, R.keeps, ?_⟩⟩
  · intro v x hv
    have h1 := lookup_all e9 hv
    dsimp only at h1
    split at h1
    · rename_i y hy
      rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨z, h2, h3⟩ := H.env v y hy
      refine ⟨z, h2, ?_⟩
      rw [← h1.1]
      exact is_moved h3 (all2_ok (fun _ _ => fitE_ok (θ := θ) (g := a.mem)) h1.2)
    · cases h1
  · rw [R.frames]
    unfold frameOf
    rw [e10, e11, maps_eq (all2_ok (fun _ _ => fitL_ok (θ := θ) (g := a.mem) B) e12), maps_eq (all2_ok (fun _ _ => fitL_ok (θ := θ) (g := a.mem) B) e13)]
  · rw [S.atom 0 c0]; exact R.top
  · intro hb
    refine ⟨Nat.lt_of_lt_of_le c9.1 c9.2, fun fr hf => ?_⟩
    rw [S.atom 1 c9.1]
    exact (R.area hb).2 fr hf
  · rw [e3]; exact globals_same (θ := θ) (θ' := θ') (S.atom 0 c0) (n := k.need) R.globals
  · rw [e3, e4]
    refine R.mine.trans ?_
    unfold slotsAt
    rw [S.atom 0 c0]
  · rw [e3, e4]; exact R.offs
  · rw [e5]; exact R.cap
  · refine ⟨S.facts c1 fun f hf => R.knows.facts f (hin e6 f hf), ⟨by rw [hm], fun x _ => by rw [hm]⟩, ?_, R.knows.size, ?_, ?_⟩
    · intro q hq
      obtain ⟨h1, h2, h3, h4⟩ := R.knows.spans q (hin e7 q hq)
      unfold SpanOk
      rw [S.eval (List.all_eq_true.mp c2 q hq), e3, e4, e5]
      exact ⟨h1, h2, h3, fun j hj => fun e => h4 j hj ((S.scr c0).mp e)⟩
    · rw [S.atom 0 c0, e3]; exact hb
    · intro c hc
      obtain ⟨h1, h2, h3⟩ := R.knows.cells c (hin e8 c hc)
      rw [S.atom 0 c0, e3, e4]
      refine ⟨h1, h2, h3.trans ?_⟩
      unfold val
      rw [S.eval (List.all_eq_true.mp c3 c hc)]

end WasmLeaf.Path
