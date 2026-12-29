import A64Safe.Run

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def mvE (p c : Nat) : E → E
  | .lit n => .lit n
  | .var k i => .var k (if i < p then i else i + c)
  | .bin o a b => .bin o (mvE p c a) (mvE p c b)
  | .shi o a k => .shi o (mvE p c a) k
  | .not a => .not (mvE p c a)
  | .low a => .low (mvE p c a)
  | .sx a => .sx (mvE p c a)
  | .mulh s a b => .mulh s (mvE p c a) (mvE p c b)
  | .bit op a => .bit op (mvE p c a)

def mvC (p c : Nat) : Cnd → Cnd
  | .tt => .tt
  | .ff => .ff
  | .cmp o w a b => .cmp o w (mvE p c a) (mvE p c b)
  | .bit w a k => .bit w (mvE p c a) k
  | .carry w a b => .carry w (mvE p c a) (mvE p c b)
  | .addOv w a b => .addOv w (mvE p c a) (mvE p c b)
  | .subOv w a b => .subOv w (mvE p c a) (mvE p c b)
  | .not a => .not (mvC p c a)
  | .and a b => .and (mvC p c a) (mvC p c b)
  | .or a b => .or (mvC p c a) (mvC p c b)

def mvR (p c : Nat) : Rhs → Rhs
  | .val e => .val (mvE p c e)
  | .sel g a b => .sel (mvC p c g) (mvE p c a) (mvE p c b)

def mvA (p c : Nat) (as : List (Width × E)) : List (Width × E) := as.map fun q => (q.1, mvE p c q.2)

def mvN (p c : Nat) : Note → Note
  | .div w b => .div w (mvE p c b)
  | .sdiv w a b => .sdiv w (mvE p c a) (mvE p c b)
  | .shift w b => .shift w (mvE p c b)
  | .cross o lo hi => .cross (mvE p c o) lo hi
  | .near o lo hi => .near (mvE p c o) lo hi
  | .wrap o w a b => .wrap o w (mvE p c a) (mvE p c b)
  | .args as rs => .args (mvA p c as) rs

def Moved (p c : Nat) (ρ ρ' : Env) : Prop := ∀ i, ρ' (if i < p then i else i + c) = ρ i

variable {p c : Nat} {ρ ρ' : Env}

theorem mvE_ev (h : Moved p c ρ ρ') (e : E) : ∀ w, (mvE p c e).ev ρ' w = e.ev ρ w := by
  induction e with
  | lit n => exact fun _ => rfl
  | var k i => intro w; cases k <;> simp only [mvE, E.ev, h i]
  | bin o a b iha ihb => intro w; simp only [mvE, E.ev, iha, ihb]
  | shi o a k ih => intro w; simp only [mvE, E.ev, ih]
  | not a ih => intro w; simp only [mvE, E.ev, ih]
  | low a ih => intro w; simp only [mvE, E.ev, ih]
  | sx a ih => intro w; simp only [mvE, E.ev, ih]
  | mulh s a b iha ihb => intro w; cases s <;> simp only [mvE, E.ev, iha, ihb]
  | bit op a ih => intro w; simp only [mvE, E.ev, ih]

theorem mvC_ev (h : Moved p c ρ ρ') (g : Cnd) : (mvC p c g).ev ρ' = g.ev ρ := by
  induction g with
  | tt => rfl
  | ff => rfl
  | bit w a k => simp only [mvC, Cnd.ev, mvE_ev h]
  | not a ih => simp only [mvC, Cnd.ev, ih]
  | and a b iha ihb => simp only [mvC, Cnd.ev, iha, ihb]
  | or a b iha ihb => simp only [mvC, Cnd.ev, iha, ihb]
  | _ => simp only [mvC, Cnd.ev, mvE_ev h]

theorem mvR_ev (h : Moved p c ρ ρ') (r : Rhs) (w : Width) : (mvR p c r).ev ρ' w = r.ev ρ w := by
  cases r <;> simp only [mvR, Rhs.ev, mvE_ev h, mvC_ev h]

theorem mvA_ev (h : Moved p c ρ ρ') (as : List (Width × E)) : argVals ρ' (mvA p c as) = argVals ρ as := by
  unfold argVals mvA
  rw [List.map_map]
  exact List.map_congr_left fun q _ => by simp only [Function.comp_apply, mvE_ev h]

theorem mvN_ok (h : Moved p c ρ ρ') (t : Note) : (mvN p c t).ok ρ' = t.ok ρ := by
  cases t <;> simp only [mvN, Note.ok, mvE_ev h, mvA_ev h]

theorem mvN_why (t : Note) : (mvN p c t).why = t.why := by cases t <;> rfl

theorem Moved.set {n : Nat} (h : Moved p c ρ ρ') (hn : p ≤ n) (v : Val) : Moved p c (ρ.set n v) (ρ'.set (n + c) v) := by
  intro i
  have h1 := h i
  unfold Env.set
  by_cases hi : i = n
  · subst hi
    rw [ite_eq_right (by omega)]
    simp
  · have h2 : Nat.beq i n = false := Bool.eq_false_iff.2 fun c => hi (Nat.eq_of_beq_eq_true c)
    have h3 : Nat.beq (if i < p then i else i + c) (n + c) = false := Bool.eq_false_iff.2 fun d => by
      have := Nat.eq_of_beq_eq_true d
      split at this <;> omega
    rw [h2, h3]
    exact h1

abbrev Known := List (Nat × Width × E)

def Known.on (σ : Known) (ρ : Env) (n : Nat) (m : Mem) : Prop :=
  ∀ q ∈ σ, q.1 + 8 ≤ 2 ^ 64 ∧ ∀ ρ', Agree n ρ' ρ → ldW m (BitVec.ofNat 64 q.1) q.2.1 = some (q.2.2.ev ρ' q.2.1)

def seek (x : Nat) (w : Width) : Known → Option E
  | [] => none
  | q :: t => if q.1 = x ∧ q.2.1 = w then some q.2.2 else seek x w t

theorem seek_mem {x : Nat} {w : Width} {e : E} : ∀ {σ : Known}, seek x w σ = some e → (x, w, e) ∈ σ
  | q :: t, h => by
    unfold seek at h
    split at h
    · rename_i hq
      obtain ⟨y, k, d⟩ := q
      obtain ⟨rfl, rfl⟩ := hq
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (seek_mem h)

def takes (σ : Known) : List (Nat × Width) → Option (List (Width × E))
  | [] => some []
  | (x, w) :: t => match seek x w σ, takes σ t with
    | some e, some es => some ((w, e) :: es)
    | _, _ => none

def aside (lo hi : Nat) (q : Nat × Width × E) : Bool := decide (q.1 + widthBytes q.2.1 ≤ lo ∨ hi ≤ q.1)

def litOf : E → Option Nat
  | .lit x => some x
  | _ => none

theorem litOf_eq {o : E} {x : Nat} (h : litOf o = some x) : o = .lit x := by
  cases o <;> simp only [litOf, Option.some.injEq, reduceCtorEq] at h
  rw [h]

def Cfg.cellsAt (L : Cfg) (h : Nat) : List (Nat × Width) := L.cells.getD h []

def Cfg.base (L : Cfg) (h : Nat) : Nat := (L.ps.getD h []).length - (L.cellsAt h).length

def raise (L : Cfg) (p c : Nat) : Known → Nat → Q → Option Q
  | _, _, .ret e => some (.ret (mvE p c e))
  | σ, n, .bind w r k => (raise L p c σ (n + 1) k).map (.bind w (mvR p c r))
  | σ, n, .ite g t f => match raise L p c σ n t, raise L p c σ n f with
    | some t, some f => some (.ite (mvC p c g) t f)
    | _, _ => none
  | σ, _, .jump h as => match takes σ (L.cellsAt h) with
    | some es => if as.length = L.base h then some (.jump h (mvA p c as ++ es)) else none
    | none => none
  | σ, n, .callT w g as k => (raise L p c σ (n + 1) k).map (.callT w g (mvA p c as))
  | σ, n, .callP pc w g as k => (raise L p c σ (n + 1) k).map (.callP pc w g (mvA p c as))
  | σ, n, .load pc w size o k => match (litOf o).bind (fun x => seek x w σ) with
    | some e => (raise L p c σ (n + 1) k).map (.bind w (.val e))
    | none => (raise L p c σ (n + 1) k).map (.load pc w size (mvE p c o))
  | σ, n, .store pc w size o v k => match litOf o with
    | some x =>
      if x + 8 ≤ 2 ^ 64 ∧ ebelow (n + c) (mvE p c v) = true then
        (raise L p c ((x, w, mvE p c v) :: σ.filter (aside x (x + widthBytes w))) n k).map (.store pc w size (mvE p c o) (mvE p c v))
      else none
    | none => match L.room.lookup pc with
      | none => (raise L p c [] n k).map (.store pc w size (mvE p c o) (mvE p c v))
      | some r =>
        if L.sk.contains (code .args pc) = false ∧ size ≤ 2 ^ 64 then
          (raise L p c (σ.filter (aside r.1 (r.2 + widthBytes w))) n k).map fun k =>
            .note pc (.args [(.x, mvE p c o)] ⟨[r], []⟩) (.store pc w size (mvE p c o) (mvE p c v) k)
        else none
  | σ, n, .loadN pc h size o k => (raise L p c σ (n + 1) k).map (.loadN pc h size (mvE p c o))
  | σ, n, .storeN pc h size o v k => match litOf o with
    | some x =>
      if x + 8 ≤ 2 ^ 64 then (raise L p c (σ.filter (aside x (x + nBytes h))) n k).map (.storeN pc h size (mvE p c o) (mvE p c v)) else none
    | none => match L.room.lookup pc with
      | none => (raise L p c [] n k).map (.storeN pc h size (mvE p c o) (mvE p c v))
      | some r =>
        if L.sk.contains (code .args pc) = false ∧ size ≤ 2 ^ 64 then
          (raise L p c (σ.filter (aside r.1 (r.2 + nBytes h))) n k).map fun k =>
            .note pc (.args [(.x, mvE p c o)] ⟨[r], []⟩) (.storeN pc h size (mvE p c o) (mvE p c v) k)
        else none
  | σ, n, .note pc t k => (raise L p c σ n k).map (.note pc (mvN p c t))

theorem width_bytes (w : Width) : bytesOf w = widthBytes w := by cases w <;> rfl

theorem width_le (w : Width) : widthBytes w ≤ 8 := by cases w <;> decide

theorem ldW_congr {m m' : Mem} {o : BitVec 64} {w : Width} (h : ∀ i, i < widthBytes w → m (o + BitVec.ofNat 64 i) = m' (o + BitVec.ofNat 64 i)) :
    ldW m o w = ldW m' o w := by
  have r32 (a : BitVec 64) (h : ∀ i, i < 4 → m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) : ld32 m a = ld32 m' a := by
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    unfold ld32 State.readU32
    simp only [h0, h1, h2, h3]
  cases w with
  | w => exact r32 o h
  | x =>
    have h1 := r32 o fun i hi => h i (Nat.lt_trans hi (by decide))
    have h2 := r32 (o + 4#64) fun i hi => by
      rw [show o + 4#64 + BitVec.ofNat 64 i = o + BitVec.ofNat 64 (4 + i) from add_off o 4 i]
      exact h (4 + i) (by show 4 + i < 8; omega)
    have key (m : Mem) : ld64 m o = (ld32 m o).bind fun lo => (ld32 m (o + 4#64)).bind fun hi => some ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64) := rfl
    exact (key m).trans (by rw [h1, h2]; exact (key m').symm)

theorem ld_other {m : Mem} {a v : BitVec 64} {n y : Nat} {w : Width} (h1 : y + 8 ≤ 2 ^ 64) (h2 : a.toNat + n ≤ 2 ^ 64)
    (h3 : y + widthBytes w ≤ a.toNat ∨ a.toNat + n ≤ y) : ldW (wr m a n v) (BitVec.ofNat 64 y) w = ldW m (BitVec.ofNat 64 y) w := by
  apply ldW_congr
  intro i hi
  have h4 := a.isLt
  have h5 := width_le w
  unfold wr
  rw [ite_eq_right]
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem ld_same (m : Mem) (a : BitVec 64) (w : Width) (v : BitVec w.bits) : ldW (wr m a (widthBytes w) (zx w v)) a w = some v := by
  have h (n : Nat) (hn : n ≤ 8) (x : BitVec 64) : ∀ i, i < n → (wr m a n x) (a + BitVec.ofNat 64 i) = some (byteOf x i) := by
    intro i hi
    unfold wr
    rw [sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hi]
  cases w with
  | w =>
    have h1 := read32 { State.empty with mem := wr m a 4 (zx .w v) } a (zx .w v) (h 4 (by decide) _)
    exact h1.trans (congrArg some (of64_zx .w v))
  | x => exact read64 { State.empty with mem := wr m a 8 v } a v (h 8 (by decide) _)

theorem Known.step {σ : Known} {n : Nat} {m : Mem} {v : Val} (h : σ.on ρ n m) : σ.on (ρ.set n v) (n + 1) m :=
  fun q hq => ⟨(h q hq).1, fun ρ' hρ => (h q hq).2 ρ' (Agree.set hρ).1⟩

theorem Known.wrote {σ : Known} {n lo hi b : Nat} {m : Mem} {a v : BitVec 64} (h : σ.on ρ n m)
    (h1 : lo ≤ a.toNat) (h2 : a.toNat + b ≤ hi) (h3 : a.toNat + b ≤ 2 ^ 64) :
    Known.on (σ.filter (aside lo hi)) ρ n (wr m a b v) := by
  intro q hq
  rw [List.mem_filter] at hq
  obtain ⟨h4, h5⟩ := h q hq.1
  refine ⟨h4, fun ρ' hρ => ?_⟩
  have h6 := hq.2
  unfold aside at h6
  rw [decide_eq_true_eq] at h6
  rw [ld_other h4 h3 (by omega)]
  exact h5 ρ' hρ

theorem Known.stored {σ : Known} {n lo hi : Nat} {m : Mem} {a : BitVec 64} {w : Width} {v : BitVec w.bits} (h : σ.on ρ n m)
    (h1 : lo ≤ a.toNat) (h2 : a.toNat + widthBytes w ≤ hi) (h3 : a.toNat + widthBytes w ≤ 2 ^ 64) :
    Known.on (σ.filter (aside lo hi)) ρ n (wr m a (widthBytes w) (zx w v)) := Known.wrote h h1 h2 h3

def Stowed (m : Mem) : List (Nat × Width) → List Val → Prop
  | [], [] => True
  | (x, w) :: cs, v :: vs => ldW m (BitVec.ofNat 64 x) w = some (of64 w v.at64) ∧ Val.mk w (of64 w v.at64) = v ∧ Stowed m cs vs
  | _, _ => False

theorem mk_back (w : Width) (b : BitVec w.bits) : of64 w (Val.mk w b).at64 = b := by
  rw [mk_at64, of64_zx]

theorem takes_ok {σ : Known} {n : Nat} {m : Mem} (h : σ.on ρ n m) : ∀ {cs : List (Nat × Width)} {es : List (Width × E)},
    takes σ cs = some es → Stowed m cs (argVals ρ es)
  | [], es, e => by cases e; trivial
  | (x, w) :: t, es, e => by
    unfold takes at e
    split at e
    · rename_i e1 es1 h1 h2
      cases e
      have h3 := (h _ (seek_mem h1)).2 ρ (Agree.refl _ _)
      refine ⟨?_, ?_, takes_ok h h2⟩
      · show _ = some (of64 w (Val.mk w (e1.ev ρ w)).at64)
        rw [mk_back]; exact h3
      · show Val.mk w (of64 w (Val.mk w (e1.ev ρ w)).at64) = Val.mk w (e1.ev ρ w)
        rw [mk_back]
    · cases e

theorem Stowed.length {m : Mem} : ∀ {cs : List (Nat × Width)} {vs : List Val}, Stowed m cs vs → vs.length = cs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (Stowed.length h.2.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

def Settled {rw : Width} (sk : Nat → Bool) (x : Out rw) : Prop := x = .error .fuel ∨ Fin sk x

theorem not_args {rw : Width} {sk : Nat → Bool} {pc : Nat} (h : Settled (rw := rw) sk (.error (.at .args pc))) : False := by
  rcases h with h | ⟨r, h⟩ | ⟨y, q, h, _, h1⟩
  · cases h
  · cases h
  · cases h
    exact absurd h1 (by decide)

theorem raise_run {rw : Width} {L : Cfg} {C : Calls} {F F' : Nat → List Val → Mem → Out rw}
    (hF : ∀ h as vs m x, as.length = L.base h → Stowed m (L.cellsAt h) vs → F' h (as ++ vs) m = x → Settled L.sk.contains x → F h as m = x) (q : Q) :
    ∀ (σ : Known) (n : Nat) (q' : Q) (ρ ρ' : Env) (m : Mem) (x : Out rw), raise L p c σ n q = some q' → p ≤ n → Moved p c ρ ρ' → σ.on ρ' (n + c) m →
      q'.run L.sk.contains C F' (n + c) ρ' m = x → Settled L.sk.contains x → q.run L.sk.contains C F n ρ m = x := by
  induction q with
  | ret e =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    cases hq
    simp only [Q.run, mvE_ev hρ] at hr ⊢
    exact hr
  | bind w r k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise, Option.map_eq_some_iff] at hq
    obtain ⟨k', hk, rfl⟩ := hq
    simp only [Q.run, mvR_ev hρ] at hr ⊢
    rw [Nat.add_right_comm] at hr
    refine ih σ (n + 1) k' _ _ m x hk (Nat.le_succ_of_le hn) (hρ.set hn _) ?_ hr hx
    rw [Nat.add_right_comm]
    exact Known.step hσ
  | ite g t f iht ihf =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise] at hq
    split at hq
    · rename_i t' f' ht hf
      cases hq
      simp only [Q.run, mvC_ev hρ] at hr ⊢
      split at hr
      · rename_i hc; rw [ite_eq_left hc]; exact iht _ _ _ _ _ _ _ ht hn hρ hσ hr hx
      · rename_i hc; rw [ite_eq_right hc]; exact ihf _ _ _ _ _ _ _ hf hn hρ hσ hr hx
    · cases hq
  | jump h as =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise] at hq
    split at hq
    · rename_i es he
      split at hq
      · rename_i hl
        cases hq
        simp only [Q.run] at hr ⊢
        have h1 : argVals ρ' (mvA p c as ++ es) = argVals ρ as ++ argVals ρ' es := by
          rw [← mvA_ev hρ]; exact List.map_append
        rw [h1] at hr
        exact hF h _ _ m x (by unfold argVals; rw [List.length_map]; exact hl) (takes_ok hσ he) hr hx
      · cases hq
    · cases hq
  | callT w g as k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise, Option.map_eq_some_iff] at hq
    obtain ⟨k', hk, rfl⟩ := hq
    simp only [Q.run, mvA_ev hρ] at hr ⊢
    rw [Nat.add_right_comm] at hr
    refine ih σ (n + 1) k' _ _ m x hk (Nat.le_succ_of_le hn) (hρ.set hn _) ?_ hr hx
    rw [Nat.add_right_comm]
    exact Known.step hσ
  | callP pc w g as k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise, Option.map_eq_some_iff] at hq
    obtain ⟨k', hk, rfl⟩ := hq
    simp only [Q.run, mvA_ev hρ] at hr ⊢
    cases hv : C.p w g (argVals ρ as) with
    | none => rw [hv] at hr; exact hr
    | some v =>
      rw [hv] at hr
      dsimp only at hr ⊢
      rw [Nat.add_right_comm] at hr
      refine ih σ (n + 1) k' _ _ m x hk (Nat.le_succ_of_le hn) (hρ.set hn _) ?_ hr hx
      rw [Nat.add_right_comm]
      exact Known.step hσ
  | load pc w size o k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise] at hq
    split at hq
    · rename_i e he
      simp only [Option.map_eq_some_iff] at hq
      obtain ⟨k', hk, rfl⟩ := hq
      rw [Option.bind_eq_some_iff] at he
      obtain ⟨y, h1, h2⟩ := he
      have h3 := (hσ _ (seek_mem h2)).2 ρ' (Agree.refl _ _)
      rw [litOf_eq h1]
      simp only [Q.run, Rhs.ev] at hr ⊢
      have h4 : ldW m ((E.lit y).ev ρ .x) w = some (e.ev ρ' w) := h3
      rw [h4]
      dsimp only
      rw [Nat.add_right_comm] at hr
      refine ih σ (n + 1) k' _ _ m x hk (Nat.le_succ_of_le hn) (hρ.set hn _) ?_ hr hx
      rw [Nat.add_right_comm]
      exact Known.step hσ
    · simp only [Option.map_eq_some_iff] at hq
      obtain ⟨k', hk, rfl⟩ := hq
      simp only [Q.run, mvE_ev hρ] at hr ⊢
      cases hv : ldW m (o.ev ρ .x) w with
      | none => rw [hv] at hr; exact hr
      | some v =>
        rw [hv] at hr
        dsimp only at hr ⊢
        rw [Nat.add_right_comm] at hr
        refine ih σ (n + 1) k' _ _ m x hk (Nat.le_succ_of_le hn) (hρ.set hn _) ?_ hr hx
        rw [Nat.add_right_comm]
        exact Known.step hσ
  | store pc w size o v k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise] at hq
    split at hq
    · rename_i y hy
      split at hq
      · rename_i hc
        simp only [Option.map_eq_some_iff] at hq
        obtain ⟨k', hk, rfl⟩ := hq
        simp only [Q.run, mvE_ev hρ] at hr ⊢
        cases hv : stW size m (o.ev ρ .x) w (v.ev ρ w) with
        | none => rw [hv] at hr; exact hr
        | some m' =>
          rw [hv] at hr
          obtain ⟨_, rfl⟩ := st_wr w size m m' _ _ hv
          have h1 : o.ev ρ .x = BitVec.ofNat 64 y := by rw [litOf_eq hy]; rfl
          have h2 : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have h3 := width_le w
          dsimp only at hr ⊢
          refine ih _ n k' _ _ _ x hk hn hρ ?_ hr hx
          rw [width_bytes, h1]
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · refine ⟨hc.1, fun ρ2 h4 => ?_⟩
            dsimp only
            rw [ev_agree h4 _ hc.2, mvE_ev hρ]
            exact ld_same m _ w _
          · exact Known.stored hσ (by rw [h2]; exact Nat.le_refl _) (by rw [h2]; exact Nat.le_refl _) (by rw [h2]; omega) q hq
      · cases hq
    · split at hq
      · simp only [Option.map_eq_some_iff] at hq
        obtain ⟨k', hk, rfl⟩ := hq
        simp only [Q.run, mvE_ev hρ] at hr ⊢
        cases hv : stW size m (o.ev ρ .x) w (v.ev ρ w) with
        | none => rw [hv] at hr; exact hr
        | some m' =>
          rw [hv] at hr
          exact ih _ n k' _ _ _ x hk hn hρ (fun q hq => by cases hq) hr hx
      · rename_i r hroom
        split at hq
        · rename_i hc
          simp only [Option.map_eq_some_iff] at hq
          obtain ⟨k', hk, rfl⟩ := hq
          simp only [Q.run, mvE_ev hρ] at hr ⊢
          split at hr
          · rename_i hs
            rw [show (Note.args [(Width.x, mvE p c o)] ⟨[r], []⟩).why = Why.args from rfl, hc.1, Bool.or_false] at hs
            simp only [Note.ok, argVals, List.map_cons, List.map_nil, mvE_ev hρ, meets, inside, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h1 : r.1 ≤ (o.ev ρ .x).toNat ∧ (o.ev ρ .x).toNat ≤ r.2 := hs.1.1
            cases hv : stW size m (o.ev ρ .x) w (v.ev ρ w) with
            | none => rw [hv] at hr; exact hr
            | some m' =>
              rw [hv] at hr
              obtain ⟨h2, rfl⟩ := st_wr w size m m' _ _ hv
              dsimp only at hr ⊢
              refine ih _ n k' _ _ _ x hk hn hρ ?_ hr hx
              rw [width_bytes] at h2 ⊢
              exact Known.stored hσ h1.1 (Nat.add_le_add_right h1.2 _) (Nat.le_trans h2 hc.2)
          · subst hr; exact (not_args hx).elim
        · cases hq
  | loadN pc hf size o k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise, Option.map_eq_some_iff] at hq
    obtain ⟨k', hk, rfl⟩ := hq
    simp only [Q.run, mvE_ev hρ] at hr ⊢
    cases hv : ldN m (o.ev ρ .x) hf with
    | none => rw [hv] at hr; exact hr
    | some v =>
      rw [hv] at hr
      dsimp only at hr ⊢
      rw [Nat.add_right_comm] at hr
      refine ih σ (n + 1) k' _ _ m x hk (Nat.le_succ_of_le hn) (hρ.set hn _) ?_ hr hx
      rw [Nat.add_right_comm]
      exact Known.step hσ
  | storeN pc hf size o v k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise] at hq
    split at hq
    · rename_i y hy
      split at hq
      · rename_i hc
        simp only [Option.map_eq_some_iff] at hq
        obtain ⟨k', hk, rfl⟩ := hq
        simp only [Q.run, mvE_ev hρ] at hr ⊢
        cases hv : stN size m (o.ev ρ .x) hf (v.ev ρ .w) with
        | none => rw [hv] at hr; exact hr
        | some m' =>
          rw [hv] at hr
          obtain ⟨_, rfl⟩ := stN_wr size m m' _ hf _ hv
          have h1 : o.ev ρ .x = BitVec.ofNat 64 y := by rw [litOf_eq hy]; rfl
          have h2 : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have h3 := (n_pos hf).2
          dsimp only at hr ⊢
          refine ih _ n k' _ _ _ x hk hn hρ ?_ hr hx
          rw [h1]
          exact Known.wrote hσ (by rw [h2]; exact Nat.le_refl _) (by rw [h2]; exact Nat.le_refl _) (by rw [h2]; omega)
      · cases hq
    · split at hq
      · simp only [Option.map_eq_some_iff] at hq
        obtain ⟨k', hk, rfl⟩ := hq
        simp only [Q.run, mvE_ev hρ] at hr ⊢
        cases hv : stN size m (o.ev ρ .x) hf (v.ev ρ .w) with
        | none => rw [hv] at hr; exact hr
        | some m' =>
          rw [hv] at hr
          exact ih _ n k' _ _ _ x hk hn hρ (fun q hq => by cases hq) hr hx
      · rename_i r hroom
        split at hq
        · rename_i hc
          simp only [Option.map_eq_some_iff] at hq
          obtain ⟨k', hk, rfl⟩ := hq
          simp only [Q.run, mvE_ev hρ] at hr ⊢
          split at hr
          · rename_i hs
            rw [show (Note.args [(Width.x, mvE p c o)] ⟨[r], []⟩).why = Why.args from rfl, hc.1, Bool.or_false] at hs
            simp only [Note.ok, argVals, List.map_cons, List.map_nil, mvE_ev hρ, meets, inside, Bool.and_eq_true, decide_eq_true_eq] at hs
            have h1 : r.1 ≤ (o.ev ρ .x).toNat ∧ (o.ev ρ .x).toNat ≤ r.2 := hs.1.1
            cases hv : stN size m (o.ev ρ .x) hf (v.ev ρ .w) with
            | none => rw [hv] at hr; exact hr
            | some m' =>
              rw [hv] at hr
              obtain ⟨h2, rfl⟩ := stN_wr size m m' _ hf _ hv
              dsimp only at hr ⊢
              refine ih _ n k' _ _ _ x hk hn hρ ?_ hr hx
              exact Known.wrote hσ h1.1 (Nat.add_le_add_right h1.2 _) (Nat.le_trans h2 hc.2)
          · subst hr; exact (not_args hx).elim
        · cases hq
  | note pc t k ih =>
    intro σ n q' ρ ρ' m x hq hn hρ hσ hr hx
    simp only [raise, Option.map_eq_some_iff] at hq
    obtain ⟨k', hk, rfl⟩ := hq
    simp only [Q.run, mvN_ok hρ, mvN_why] at hr ⊢
    split at hr
    · rename_i hc; rw [ite_eq_left hc]; exact ih _ _ _ _ _ _ _ hk hn hρ hσ hr hx
    · rename_i hc; rw [ite_eq_right hc]; exact hr

def seats : List (Nat × Width) → Nat → Known
  | [], _ => []
  | (x, w) :: t, i => (x, w, .var w i) :: seats t (i + 1)

theorem seats_on {m : Mem} : ∀ {cs : List (Nat × Width)} {vs : List Val} {i n : Nat}, cs.all (fun q => decide (q.1 + 8 ≤ 2 ^ 64)) = true → Stowed m cs vs →
    i + vs.length ≤ n → (∀ j v, vs[j]? = some v → ρ (i + j) = v) → (seats cs i).on ρ n m
  | [], _, _, _, _, _, _, _ => fun q hq => by cases hq
  | (x, w) :: t, v :: vs, i, n, hc, h, hn, hs => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.length_cons] at hn
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine ⟨hc.1, fun ρ' hρ => ?_⟩
      have h1 : ρ' i = v := by rw [hρ i (by omega)]; exact hs 0 v rfl
      have h2 : (E.var w i).ev ρ' w = of64 w v.at64 := by
        have h3 : ρ' i = Val.mk w (of64 w v.at64) := h1.trans h.2.1.symm
        generalize of64 w v.at64 = b at h3 ⊢
        cases w <;> simp only [E.ev, h3, Val.mk, Val.at32, Val.at64, of32, of64]
      rw [h.1, h2]
    · refine seats_on (cs := t) (vs := vs) (i := i + 1) hc.2 h.2.2 (by omega) (fun j u hj => ?_) q hq
      have := hs (j + 1) u hj
      rwa [show i + (j + 1) = i + 1 + j by omega] at this

def raiseFrom (L : Cfg) : Nat → List Q → Option (List Q)
  | _, [] => some []
  | h, q :: qs =>
    if (L.cellsAt h).all fun q => decide (q.1 + 8 ≤ 2 ^ 64) then
      match raise L (L.base h) (L.cellsAt h).length (seats (L.cellsAt h) (L.base h)) (L.base h) q, raiseFrom L (h + 1) qs with
      | some q, some qs => some (q :: qs)
      | _, _ => none
    else none

theorem raiseFrom_at {L : Cfg} : ∀ {qs qs' : List Q} {b : Nat}, raiseFrom L b qs = some qs' → ∀ h,
    (body qs h = .ret (.lit 0) ∧ body qs' h = .ret (.lit 0)) ∨
      ((L.cellsAt (b + h)).all fun q => decide (q.1 + 8 ≤ 2 ^ 64)) = true ∧
        raise L (L.base (b + h)) (L.cellsAt (b + h)).length (seats (L.cellsAt (b + h)) (L.base (b + h))) (L.base (b + h)) (body qs h) = some (body qs' h)
  | [], _, _, e, h => by cases e; exact .inl ⟨rfl, rfl⟩
  | q :: qs, _, b, e, h => by
    unfold raiseFrom at e
    split at e
    · rename_i hc
      split at e
      · rename_i q1 qs1 h1 h2
        cases e
        cases h with
        | zero => exact .inr ⟨hc, h1⟩
        | succ h =>
          have := raiseFrom_at h2 h
          rw [show b + 1 + h = b + (h + 1) by omega] at this
          exact this
      · cases e
    · cases e

def raised (L : Cfg) (qs : List Q) : Option (List Q) :=
  if L.cells = [] then some qs else if L.cellsAt 0 = [] then raiseFrom L 0 qs else none

theorem envOf_moved (as vs : List Val) : Moved as.length vs.length (envOf as) (envOf (as ++ vs)) := by
  intro i
  unfold envOf
  simp only [List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_eq_none (by rw [List.length_append]; omega), List.getElem?_eq_none (by omega)]

theorem raise_iter {rw : Width} {L : Cfg} {C : Calls} {qs qs' : List Q} (e : raiseFrom L 0 qs = some qs') (k : Nat) :
    ∀ (h : Nat) (as vs : List Val) (m : Mem) (x : Out rw), as.length = L.base h → Stowed m (L.cellsAt h) vs →
      iterQ L.sk.contains qs' C k h (as ++ vs) m = x → Settled L.sk.contains x → iterQ L.sk.contains qs C k h as m = x := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ h _ => h
  | succ k ih =>
    intro h as vs m x hl hv hr hx
    have hr : (body qs' h).run L.sk.contains C (iterQ L.sk.contains qs' C k) (as ++ vs).length (envOf (as ++ vs)) m = x := hr
    show (body qs h).run L.sk.contains C (iterQ L.sk.contains qs C k) as.length (envOf as) m = x
    rcases raiseFrom_at e h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; rw [h2] at hr; exact hr
    · rw [Nat.zero_add] at h1 h2
      have h3 := hv.length
      rw [← hl, ← h3] at h2
      rw [List.length_append] at hr
      refine raise_run ih _ _ _ _ _ _ m x h2 (Nat.le_refl _) (envOf_moved as vs) ?_ hr hx
      refine seats_on h1 hv (Nat.le_refl _) fun j v hj => ?_
      unfold envOf
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hj]
      rfl

theorem raised_iter {rw : Width} {L : Cfg} {C : Calls} {qs qs' : List Q} (e : raised L qs = some qs') (k : Nat) {as : List Val}
    (hw : some (as.map Val.wd) = L.ps[0]?) (hx : Settled L.sk.contains (iterQ (rw := rw) L.sk.contains qs' C k 0 as noMem)) :
    iterQ (rw := rw) L.sk.contains qs C k 0 as noMem = iterQ (rw := rw) L.sk.contains qs' C k 0 as noMem := by
  unfold raised at e
  split at e
  · cases e; rfl
  · split at e
    · rename_i h0
      refine raise_iter e k 0 as [] noMem _ ?_ (by rw [h0]; trivial) (by rw [List.append_nil]) hx
      unfold Cfg.base
      rw [h0, List.getD_eq_getElem?_getD, ← hw]
      show as.length = (as.map Val.wd).length - 0
      rw [List.length_map, Nat.sub_zero]
    · cases e

end A64Safe

#print axioms A64Safe.raised_iter
