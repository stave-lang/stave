import A64Safe.SumMark
import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

abbrev Spans := List (Nat × Nat)

def InSpans (x : Nat) : Spans → Prop
  | [] => False
  | r :: t => (r.1 ≤ x ∧ x < r.2) ∨ InSpans x t

def Cov (lo hi : Nat) (W : Spans) : Prop := ∀ x : Nat, lo ≤ x → x < hi → InSpans x W

def CovAll : Spans → Spans → Prop
  | [], _ => True
  | r :: t, W => Cov r.1 r.2 W ∧ CovAll t W

def Written (W : Spans) (m : Mem) : Prop := ∀ x : BitVec 64, InSpans x.toNat W → (m x).isSome = true

def LexLt : List Nat → List Nat → Prop
  | a :: s, b :: t => a < b ∨ (a = b ∧ LexLt s t)
  | _, _ => False

def top : Nat := 2 ^ 80

def Below : Nat → List Nat → Prop
  | 0, [] => True
  | d + 1, a :: t => a < top ∧ Below d t
  | _, _ => False

def lexNat : List Nat → Nat
  | [] => 0
  | a :: t => a * top ^ t.length + lexNat t

def NoteP (ρ : Env) : Note → Prop
  | .div w b => ¬ (b.ev ρ w).toNat = 0
  | .sdiv w a b => ¬ ((a.ev ρ w).toNat = 2 ^ (w.bits - 1) ∧ (b.ev ρ w).toNat = 2 ^ w.bits - 1)
  | .shift w b => (b.ev ρ w).toNat < w.bits
  | .cross o lo hi => lo ≤ (o.ev ρ .x).toNat ∧ (o.ev ρ .x).toNat < hi
  | c => c.ok ρ = true

structure Plan where
  d : Nat
  I : Nat → List Val → Prop
  J : Nat → List Val → Spans
  R : Nat → List Val → List Nat

structure Cell where
  w : Width
  l : Pull
  e : E
  a : BitVec 64
  n : Nat

def Cell.fits (c : Cell) (w : Width) (l : Pull) (e : E) : Bool := decide (c.w = w) && decide (c.l = l) && decide (c.e = e)

def SameP : List Cell → Width → Pull → E → BitVec 64 → Nat → Prop → Prop
  | [], _, _, _, _, _, k => k
  | c :: t, w, l, e, a, n, k =>
    match c.fits w l e with
    | true => (c.a = a → c.n = n) → k
    | false => SameP t w l e a n k

def cellNum : Val → Nat
  | .w v => v.toNat
  | .x v => v.toNat

def AfterP (C : List Cell) (m : Move) (n : Nat) (ρ ρ' : Env) (k : List Cell → Prop) : Prop :=
  match m with
  | .load _ l a => SameP C l.wd l a (a.ev ρ .x) (cellNum (ρ' n)) (k (⟨l.wd, l, a, a.ev ρ .x, cellNum (ρ' n)⟩ :: C))
  | .bind _ _ | .live _ _ | .free => k C
  | _ => k []

def Move.whole : Move → Bool
  | .deal _ _ _ _ as => valsOnly as
  | _ => true

def Move.back : Move → Bool
  | .deal _ _ D _ _ => !D.gone
  | _ => true

def Beat.back : Beat → Bool
  | .move m => Move.back m
  | .note _ _ => true

def backs (bs : List SBlk) : Bool := bs.all fun b => b.moves.all Beat.back

def Rest (e : Halt) : Prop := e = .asked ∨ ∃ pc, e = .gone pc

def BeatsP (B : Bufs) (K : List Cell → Nat → Env → Prop) (C : List Cell) (l : List Beat) (n : Nat) (ρ : Env) (F : Fields := []) : Prop :=
  match l with
  | [] => K C n ρ
  | .move m :: t => match Move.whole m with
    | true => MovesP B (fun n' ρ' => AfterP C m n ρ ρ' fun C => BeatsP B K C t n' ρ' F) [m] n ρ F
    | false => False
  | .note _ c :: t => NoteP ρ c ∧ BeatsP B K C t n ρ F

def QP (B : Bufs) (P : Plan) (now : List Nat) (C : List Cell) (q : Q) (n : Nat) (ρ : Env) (F : Fields) (W : Spans) : Prop :=
  match q with
  | .ret _ => True
  | .bind w r k => ∀ v : BitVec w.bits, RhsP ρ w v (QP B P now C k (n + 1) (ρ.set n (Val.mk w v)) F W) r
  | .ite c t f => (CndP ρ c → QP B P now C t n ρ F W) ∧ (¬ CndP ρ c → QP B P now C f n ρ F W)
  | .jump h as => P.I h (argVals ρ as) ∧ CovAll (P.J h (argVals ρ as)) W ∧ LexLt (P.R h (argVals ρ as)) now
  | .callT w _ _ k => ∀ v : BitVec w.bits, QP B P now C k (n + 1) (ρ.set n (Val.mk w v)) F W
  | .callP _ w g as k =>
    match Nat.blt g outBase, as with
    | false, (.x, a) :: _ => InBufs (pullOf w (g - outBase)).mw.bytes (a.ev ρ .x) B ∧
        ∀ v : BitVec w.bits, LoadFieldP F (pullOf w (g - outBase)) (a.ev ρ .x) v
          (FitsP (pullOf w (g - outBase)) v.toNat (SameP C w (pullOf w (g - outBase)) a (a.ev ρ .x) v.toNat
            (QP B P now (⟨w, pullOf w (g - outBase), a, a.ev ρ .x, v.toNat⟩ :: C) k (n + 1) (ρ.set n (Val.mk w v)) F W)))
    | _, _ => False
  | .load _ w _ o k => (o.ev ρ .x).toNat + widthBytes w ≤ 2 ^ 64 ∧ Cov (o.ev ρ .x).toNat ((o.ev ρ .x).toNat + widthBytes w) W ∧
      ∀ v : BitVec w.bits, QP B P now C k (n + 1) (ρ.set n (Val.mk w v)) F W
  | .store _ w z o _ k => (o.ev ρ .x).toNat + widthBytes w ≤ z ∧
      QP B P now C k n ρ F (((o.ev ρ .x).toNat, (o.ev ρ .x).toNat + widthBytes w) :: W)
  | .loadN _ h _ o k => (o.ev ρ .x).toNat + nBytes h ≤ 2 ^ 64 ∧ Cov (o.ev ρ .x).toNat ((o.ev ρ .x).toNat + nBytes h) W ∧
      ∀ v : BitVec 32, v.toNat < 2 ^ (8 * nBytes h) → QP B P now C k (n + 1) (ρ.set n (Val.mk .w v)) F W
  | .storeN _ h z o _ k => (o.ev ρ .x).toNat + nBytes h ≤ z ∧
      QP B P now C k n ρ F (((o.ev ρ .x).toNat, (o.ev ρ .x).toNat + nBytes h) :: W)
  | .note _ c k => NoteP ρ c ∧ QP B P now C k n ρ F W

def SBlkP (B : Bufs) (P : Plan) (b : SBlk) (h : Nat) (as : List Val) (F : Fields := []) : Prop :=
  Below P.d (P.R h as) ∧ BeatsP B (fun C n ρ => QP B P (P.R h as) C b.body n ρ F (P.J h as)) [] b.moves as.length (envOf as) F

theorem note_ok (ρ : Env) (c : Note) (h : NoteP ρ c) : c.ok ρ = true := by
  cases c with
  | div w b =>
    show ((b.ev ρ w).toNat != 0) = true
    exact bne_iff_ne.2 h
  | sdiv w a b =>
    show (!((a.ev ρ w).toNat == 2 ^ (w.bits - 1) && (b.ev ρ w).toNat == 2 ^ w.bits - 1)) = true
    rw [Bool.not_eq_true']
    cases hx : ((a.ev ρ w).toNat == 2 ^ (w.bits - 1) && (b.ev ρ w).toNat == 2 ^ w.bits - 1) with
    | false => rfl
    | true =>
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hx
      exact absurd hx h
  | shift w b => exact decide_eq_true h
  | cross o lo hi =>
    show (decide (lo ≤ (o.ev ρ .x).toNat) && decide ((o.ev ρ .x).toNat < hi)) = true
    rw [decide_eq_true h.1, decide_eq_true h.2]
    rfl
  | near o lo hi => exact h
  | wrap o w a b => exact h
  | args as rs => exact h

theorem below_len : ∀ {d : Nat} {l : List Nat}, Below d l → l.length = d
  | 0, [], _ => rfl
  | d + 1, a :: t, h => by rw [List.length_cons, below_len h.2]
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim

theorem lex_top : ∀ {d : Nat} {l : List Nat}, Below d l → lexNat l < top ^ d
  | 0, [], _ => by unfold lexNat; exact Nat.one_pos
  | d + 1, a :: t, h => by
    unfold lexNat
    rw [below_len h.2, Nat.pow_succ, Nat.mul_comm (top ^ d)]
    have h1 := lex_top h.2
    have h2 := Nat.mul_le_mul_right (top ^ d) (Nat.succ_le_of_lt h.1)
    rw [Nat.succ_mul] at h2
    omega
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim

theorem lex_down : ∀ {d : Nat} {s t : List Nat}, Below d s → Below d t → LexLt s t → lexNat s < lexNat t
  | 0, [], [], _, _, h => h.elim
  | d + 1, a :: s, b :: t, hs, ht, h => by
    unfold lexNat
    rw [below_len hs.2, below_len ht.2]
    rcases h with h | ⟨h, h'⟩
    · have h1 := lex_top hs.2
      have h2 := Nat.mul_le_mul_right (top ^ d) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h2
      omega
    · subst h
      have := lex_down hs.2 ht.2 h'
      omega
  | 0, _ :: _, _, h, _, _ => h.elim
  | 0, [], _ :: _, _, h, _ => h.elim
  | _ + 1, [], _, h, _, _ => h.elim
  | _ + 1, _ :: _, [], _, h, _ => h.elim

theorem beats_strip (l : List Beat) : ∀ {q q' : Now}, beats l q = .ok q' → runs (bare l) q = .ok q' := by
  induction l with
  | nil => exact fun h => by cases h; rfl
  | cons a l ih =>
    intro q q' h
    unfold beats at h
    cases a with
    | move m =>
      cases hm : m.run q with
      | ok q1 =>
        simp only [Beat.run, hm] at h
        simp only [bare, runs, hm]
        exact ih h
      | error e =>
        simp only [Beat.run, hm] at h
        cases h
    | note pc c =>
      simp only [Beat.run] at h
      split at h
      · rename_i q1 h1
        split at h1
        · cases h1; exact ih h
        · cases h1
      · cases h

theorem go_strip {rw : Width} {C : Calls} (q : Q) : ∀ {n : Nat} {ρ : Env} {m : Mem} {x : Exit rw},
    q.go C n ρ m = .ok x → q.strip.go C n ρ m = .ok x := by
  induction q with
  | ret e => exact fun h => by cases h; rfl
  | bind w r k ih => exact fun h => ih h
  | ite c t f iht ihf =>
    intro n ρ m x h
    simp only [Q.go, Q.strip, Prog.go] at h ⊢
    split at h
    · rename_i hc; rw [ite_eq_left hc]; exact iht h
    · rename_i hc; rw [ite_eq_right hc]; exact ihf h
  | jump h as => exact fun h => by cases h; rfl
  | callT w g as k ih => exact fun h => ih h
  | callP pc w g as k ih =>
    intro n ρ m x h
    simp only [Q.go, Q.strip, Prog.go] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih h
    · cases h
  | load pc w size o k ih =>
    intro n ρ m x h
    simp only [Q.go, Q.strip, Prog.go] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih h
    · cases h
  | store pc w size o v k ih =>
    intro n ρ m x h
    simp only [Q.go, Q.strip, Prog.go] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih h
    · cases h
  | loadN pc hf size o k ih =>
    intro n ρ m x h
    simp only [Q.go, Q.strip, Prog.go] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih h
    · cases h
  | storeN pc hf size o v k ih =>
    intro n ρ m x h
    simp only [Q.go, Q.strip, Prog.go] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih h
    · cases h
  | note pc c k ih =>
    intro n ρ m x h
    simp only [Q.go, Q.strip] at h ⊢
    split at h
    · exact ih h
    · cases h

theorem strip_at (bs : List SBlk) (h : Nat) : blockAt (bs.map SBlk.strip) h = (sblkAt bs h).strip := by
  unfold blockAt sblkAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[h]? <;> rfl

theorem outerS_strip {rw : Width} {C : Calls} {bs : List SBlk} (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}
    {x : BitVec rw.bits × Mem}, outerS rw C bs k h as m M ans hp = .ok x → outer rw C (bs.map SBlk.strip) k h as m M ans hp = .ok x := by
  induction k with
  | zero => exact fun h => by cases h
  | succ k ih =>
    intro h as m M ans hp x he
    unfold outerS at he
    unfold outer
    rw [strip_at]
    split at he
    · cases he
    · rename_i q hq
      have hq' : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q := beats_strip _ hq
      rw [hq']
      dsimp only
      split at he
      · cases he
      · rename_i r hr
        have hr' : (sblkAt bs h).strip.body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = .ok (.ret r) := go_strip _ hr
        cases he
        rw [hr']
      · rename_i h' as' m' hr
        have hr' : (sblkAt bs h).strip.body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') := go_strip _ hr
        rw [hr']
        exact ih he

def Asks (rw : Width) (C : Calls) (bs : List SBlk) (k h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB := []) : Prop :=
  ∃ e, Rest e ∧ outerS rw C bs k h as m M ans hp = .error (haltOf e) ∧ outer rw C (bs.map SBlk.strip) k h as m M ans hp = .error e

def CellOk (M : Mem) (c : Cell) : Prop := ∃ v, (c.l.raw { State.empty with mem := M } c.a).map (of64 c.w) = some v ∧ v.toNat = c.n

def CellsOk (C : List Cell) (M : Mem) : Prop := ∀ c, c ∈ C → CellOk M c

theorem cells_none (M : Mem) : CellsOk [] M := fun _ h => nomatch h

theorem cells_more {C : List Cell} {M : Mem} {c : Cell} (h : CellsOk C M) (hc : CellOk M c) : CellsOk (c :: C) M := by
  intro d hd
  cases hd with
  | head => exact hc
  | tail _ hd => exact h d hd

theorem same_use {M : Mem} {w : Width} {l : Pull} {e : E} {a : BitVec 64} {v : BitVec w.bits} {k : Prop}
    (hv : (l.raw { State.empty with mem := M } a).map (of64 w) = some v) : ∀ {C : List Cell}, CellsOk C M → SameP C w l e a v.toNat k → k
  | [], _, h => h
  | c :: t, hc, h => by
    unfold SameP at h
    split at h
    · rename_i hf
      refine h fun ha => ?_
      obtain ⟨u, h1, h2⟩ := hc c (List.mem_cons_self ..)
      obtain ⟨cw, cl, ce, ca, cn⟩ := c
      simp only [Cell.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨hw, hl⟩, _⟩ := hf
      dsimp only at hw hl ha h1 h2 ⊢
      subst hw hl ha
      rw [hv] at h1
      cases h1
      exact h2.symm
    · exact same_use hv (fun d hd => hc d (List.mem_cons_of_mem _ hd)) h

theorem env_set (ρ : Env) (n : Nat) (v : Val) : ρ.set n v n = v := by
  simp [Env.set]

theorem cellNum_mk {w : Width} (v : BitVec w.bits) : cellNum (Val.mk w v) = v.toNat := by
  cases w <;> rfl

theorem after_use {C : List Cell} {m : Move} {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB} {q : Now} {k : List Cell → Prop}
    (hr : m.run ⟨n, ρ, M, ans, z, hp⟩ = .ok q) (hC : CellsOk C M) (h : AfterP C m n ρ q.ρ k) : ∃ C', CellsOk C' q.M ∧ k C' := by
  cases m with
  | load pc l a =>
    simp only [Move.run] at hr
    split at hr
    · rename_i v hv
      cases hr
      have hv : (l.raw { State.empty with mem := M } (a.ev ρ .x)).map (of64 l.wd) = some v := hv
      simp only [AfterP, env_set, cellNum_mk] at h
      exact ⟨_, cells_more (c := ⟨l.wd, l, a, a.ev ρ .x, v.toNat⟩) hC ⟨v, hv, rfl⟩, same_use hv hC h⟩
    · cases hr
  | bind w r =>
    cases hr
    exact ⟨C, hC, h⟩
  | live pc a =>
    simp only [Move.run] at hr
    split at hr
    · cases hr
    · cases hr; exact ⟨C, hC, h⟩
  | free =>
    simp only [Move.run] at hr
    split at hr
    · cases hr
    · cases hr; exact ⟨C, hC, h⟩
  | _ => exact ⟨[], cells_none _, h⟩

theorem whole_run {m : Move} (hw : Move.whole m = true) (s : Now) :
    (∀ e, m.run s = .error e → Halt.rests e = true → Rest e) ∧ ∀ q, m.run s = .ok q → q.z = s.z := by
  cases m with
  | deal pc g D up as =>
    rcases deal_run (pc := pc) (g := g) (D := D) (up := up) hw s with ⟨e', h1, h2⟩ | ⟨_, x, M, t, hp, h1⟩
    · rw [h1]
      refine ⟨fun e he hr => ?_, fun q hq => by cases hq⟩
      cases he
      rcases h2 with rfl | rfl | ⟨rfl, _⟩
      · cases hr
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
    · rw [h1]
      exact ⟨fun e he => by (cases he), fun q hq => by cases hq; rfl⟩
  | bind w r => exact ⟨fun e he => (by cases he), fun q hq => (by cases hq; rfl)⟩
  | fop w g as => exact ⟨fun e he => (by cases he), fun q hq => (by cases hq; rfl)⟩
  | _ =>
    simp only [Move.run]
    split
    · exact ⟨fun e he hr => (by cases he <;> first | exact .inl rfl | cases hr), fun q hq => (by cases hq <;> rfl)⟩
    · exact ⟨fun e he hr => (by cases he <;> first | exact .inl rfl | cases hr), fun q hq => (by cases hq <;> rfl)⟩

theorem beats_ok {B : Bufs} {F : Fields} {K : List Cell → Nat → Env → Prop} (l : List Beat) : ∀ {C : List Cell} {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB},
    Covers B M → FieldsHold F M → CellsOk C M → BeatsP B K C l n ρ F →
    (∃ q C', beats l ⟨n, ρ, M, ans, z, hp⟩ = .ok q ∧ K C' q.n q.ρ ∧ Covers B q.M ∧ FieldsHold F q.M ∧ CellsOk C' q.M ∧ q.z = z) ∨
      (∃ e, Rest e ∧ beats l ⟨n, ρ, M, ans, z, hp⟩ = .error (haltOf e) ∧ runs (bare l) ⟨n, ρ, M, ans, z, hp⟩ = .error e) := by
  induction l with
  | nil => exact fun hc hF hC h => .inl ⟨_, _, rfl, h, hc, hF, hC, rfl⟩
  | cons s t ih =>
    intro C n ρ M ans z hp hc hF hC h
    cases s with
    | move m =>
      unfold BeatsP at h
      split at h
      case h_2 => exact h.elim
      rename_i hw
      rcases moves_ok_fields (B := B) (F := F) (ans := ans) (z := z) (hp := hp) [m] hc hF h with ⟨q, h1, h2, h3, h4⟩ | h1
      · have h5 : m.run ⟨n, ρ, M, ans, z, hp⟩ = .ok q := by
          unfold runs at h1
          split at h1
          · rename_i q1 hq; cases h1; exact hq
          · cases h1
        obtain ⟨C', hC', h2⟩ := after_use h5 hC h2
        simp only [beats, Beat.run, bare, runs, h5]
        have h6 := (whole_run hw _).2 q h5
        obtain ⟨n1, ρ1, M1, a1, z1, p1⟩ := q
        dsimp only at h2 h3 h4 hC' h6
        subst h6
        exact ih h3 h4 hC' h2
      · obtain ⟨e, h1, h9⟩ := h1
        have h5 : m.run ⟨n, ρ, M, ans, z, hp⟩ = .error e := by
          unfold runs at h1
          split at h1
          · cases h1
          · rename_i e hq
            cases h1
            exact hq
        refine .inr ⟨e, (whole_run hw _).1 e h5 h9, ?_, ?_⟩
        · simp only [beats, Beat.run, h5]
        · simp only [bare, runs, h5]
    | note pc c =>
      have h1 := note_ok ρ c h.1
      simp only [beats, Beat.run, bare, h1, ite_true]
      exact ih hc hF hC h.2

theorem ofNat_back {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ld_some {W : Spans} {m : Mem} (hw : Written W m) {o : BitVec 64} : ∀ (w : Width), o.toNat + widthBytes w ≤ 2 ^ 64 →
    Cov o.toNat (o.toNat + widthBytes w) W → ∃ v, ldW m o w = some v := by
  intro w h1 h2
  have get (i : Nat) (hi : i < widthBytes w) : ∃ b, m (o + BitVec.ofNat 64 i) = some b := by
    refine Option.isSome_iff_exists.1 (hw _ ?_)
    rw [ofNat_back (by omega)]
    exact h2 _ (by omega) (by omega)
  have h := raw_some ⟨(match w with | .w => .w | .x => .x), false, w⟩ (s := { State.empty with mem := m }) (a := o)
    (fun i hi => Option.isSome_iff_exists.2 (get i (by cases w <;> exact hi)))
  obtain ⟨v, hv, _⟩ := h
  cases w with
  | w =>
    simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem] at hv
    unfold ldW ld32
    cases hr : State.readU32 { State.empty with mem := m } o with
    | none => rw [hr] at hv; cases hv
    | some r => exact ⟨r, rfl⟩
  | x =>
    simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem] at hv
    exact ⟨v, hv⟩

theorem written_wr {W : Spans} {m : Mem} (hw : Written W m) {o v : BitVec 64} {n : Nat} : Written ((o.toNat, o.toNat + n) :: W) (wr m o n v) := by
  intro x hx
  rcases hx with hx | hx
  · unfold wr
    rw [ite_eq_left]
    · rfl
    · have h1 : o.toNat ≤ x.toNat := hx.1
      have h2 : x.toNat < o.toNat + n := hx.2
      have h3 := x.isLt
      rw [BitVec.toNat_sub]
      omega
  · exact isSome_wr _ _ _ _ _ (hw x hx)

theorem st_some {W : Spans} {m : Mem} (hw : Written W m) {z : Nat} {o : BitVec 64} (w : Width) (v : BitVec w.bits) (h : o.toNat + widthBytes w ≤ z) :
    ∃ m', stW z m o w v = some m' ∧ Written ((o.toNat, o.toNat + widthBytes w) :: W) m' := by
  have hb : bytesOf w = widthBytes w := by cases w <;> rfl
  have hs : ∃ m', stW z m o w v = some m' := by
    cases w with
    | w => exact ⟨_, ite_eq_left h⟩
    | x => exact ⟨_, ite_eq_left h⟩
  obtain ⟨m', hm⟩ := hs
  refine ⟨m', hm, ?_⟩
  rw [(st_wr w z m m' o v hm).2, hb]
  exact written_wr hw

theorem ldN_in {m : Mem} {o : BitVec 64} {h : Bool} (e : ∀ i, i < nBytes h → (m (o + BitVec.ofNat 64 i)).isSome = true) : (ldN m o h).isSome = true := by
  obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (e 0 (by cases h <;> decide))
  rw [show o + BitVec.ofNat 64 0 = o by simp] at h0
  cases h with
  | false => simp only [ldN, State.readU8, h0, Option.map_some, Option.isSome_some]
  | true =>
    obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.1 (e 1 (by decide))
    simp only [ldN, State.readU16, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, Option.isSome_some]

theorem ld_someN {W : Spans} {m : Mem} (hw : Written W m) {o : BitVec 64} (h : Bool) (h1 : o.toNat + nBytes h ≤ 2 ^ 64)
    (h2 : Cov o.toNat (o.toNat + nBytes h) W) : ∃ v, ldN m o h = some v := by
  refine Option.isSome_iff_exists.1 (ldN_in fun i hi => hw _ ?_)
  rw [ofNat_back (by omega)]
  exact h2 _ (by omega) (by omega)

theorem st_someN {W : Spans} {m : Mem} (hw : Written W m) {z : Nat} {o : BitVec 64} (h : Bool) (v : BitVec 32) (h1 : o.toNat + nBytes h ≤ z) :
    ∃ m', stN z m o h v = some m' ∧ Written ((o.toNat, o.toNat + nBytes h) :: W) m' := by
  have h0 : ∃ m', stN z m o h v = some m' := ⟨_, ite_eq_left h1⟩
  obtain ⟨m', hm⟩ := h0
  refine ⟨m', hm, ?_⟩
  obtain ⟨_, h2⟩ := stN_wr z m m' o h v hm
  rw [h2]
  exact written_wr hw

theorem covAll_written {W : Spans} {m : Mem} (hw : Written W m) : ∀ {L : Spans}, CovAll L W → Written L m
  | [], _ => fun _ h => h.elim
  | r :: t, h => fun x hx => by
    rcases hx with hx | hx
    · exact hw x (h.1 _ hx.1 hx.2)
    · exact covAll_written hw h.2 x hx

theorem q_ok {rw : Width} {B : Bufs} {P : Plan} {now : List Nat} {F : Fields} {C : Calls} {M : Mem} (hc : Covers B M) (hF : FieldsHold F M) (q : Q) :
    ∀ {D : List Cell} {n : Nat} {ρ : Env} {m : Mem} {W : Spans}, Written W m → CellsOk D M → QP B P now D q n ρ F W →
    (∃ r, q.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨
      ∃ h as m', q.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ P.I h as ∧ Written (P.J h as) m' ∧ LexLt (P.R h as) now := by
  induction q with
  | ret e => exact fun _ _ _ => .inl ⟨_, rfl⟩
  | bind w r k ih => exact fun {D n ρ m W} hw hD h => ih hw hD (rhs_use (h (r.ev ρ w)))
  | ite c t f iht ihf =>
    intro D n ρ m W hw hD h
    unfold Q.go
    cases hc : c.ev ρ with
    | true => exact iht hw hD (h.1 ((cnd_iff ρ c).2 hc))
    | false => exact ihf hw hD (h.2 (cnd_not ρ c hc))
  | jump h as => exact fun hw _ hi => .inr ⟨_, _, _, rfl, hi.1, covAll_written hw hi.2.1, hi.2.2⟩
  | callT w g as k ih => exact fun hw hD h => ih hw hD (h _)
  | callP pc w g as k ih =>
    intro D n ρ m W hw hD h
    unfold QP at h
    split at h
    · rename_i a t hg
      have hg : ¬ g < outBase := fun hh => by
        have : Nat.blt g outBase = true := Nat.ble_eq_true_of_le hh
        rw [this] at hg
        exact Bool.noConfusion hg
      generalize hl : pullOf w (g - outBase) = l at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l w h1
      have h5 : (C.on M).p w g (argVals ρ ((.x, a) :: t)) = some v := by
        show (if g < outBase then _ else _) = _
        rw [ite_eq_right hg]
        show ((pullOf w (g - outBase)).raw _ _).map _ = _
        rw [hl]
        exact h3
      unfold Q.go
      rw [h5]
      exact ih hw (cells_more hD ⟨v, h3, rfl⟩) (same_use h3 hD (fits_use (loadField_use hF h3 (h2 v)) h4))
    · exact h.elim
  | load pc w size off k ih =>
    intro D n ρ m W hw hD h
    obtain ⟨v, hv⟩ := ld_some hw w h.1 h.2.1
    unfold Q.go
    rw [hv]
    exact ih hw hD (h.2.2 v)
  | store pc w size off v k ih =>
    intro D n ρ m W hw hD h
    obtain ⟨m', h1, h2⟩ := st_some hw w (v.ev ρ w) h.1
    unfold Q.go
    rw [h1]
    exact ih h2 hD h.2
  | loadN pc hf size off k ih =>
    intro D n ρ m W hw hD h
    obtain ⟨v, hv⟩ := ld_someN hw hf h.1 h.2.1
    unfold Q.go
    rw [hv]
    exact ih hw hD (h.2.2 v (ldN_lt hv))
  | storeN pc hf size off v k ih =>
    intro D n ρ m W hw hD h
    obtain ⟨m', h1, h2⟩ := st_someN hw hf (v.ev ρ .w) h.1
    unfold Q.go
    rw [h1]
    exact ih h2 hD h.2
  | note pc c k ih =>
    intro D n ρ m W hw hD h
    unfold Q.go
    rw [ite_eq_left (note_ok ρ c h.1)]
    exact ih hw hD h.2

theorem ends_ok {rw : Width} {B : Bufs} {P : Plan} {F : Fields} {C : Calls} {bs : List SBlk}
    (hb : ∀ h as, P.I h as → SBlkP B P (sblkAt bs h) h as F) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB},
    P.I h as → Written (P.J h as) m → Covers B M → FieldsHold F M → lexNat (P.R h as) < k →
    (∃ x, outerS rw C bs k h as m M ans hp = .ok x) ∨ Asks rw C bs k h as m M ans hp := by
  induction k with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro h as m M ans hp hi hw hc hF hk
    obtain ⟨hd, hv⟩ := hb h as hi
    unfold Asks outerS outer
    rw [strip_at]
    rcases beats_ok (ans := ans) (z := m) (hp := hp) _ hc hF (cells_none M) hv with ⟨q, C', h1, h2, h3, h4, hC, hz⟩ | ⟨e, he, h1, h2⟩
    · have h1' : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q := beats_strip _ h1
      rw [h1, h1']
      dsimp only
      rcases q_ok (rw := rw) (C := C) h3 h4 _ (hz ▸ hw) hC h2 with ⟨r, h5⟩ | ⟨h', as', m', h5, h6, h7, h8⟩
      · have h5' : (sblkAt bs h).strip.body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = .ok (.ret r) := go_strip _ h5
        rw [h5, h5']
        exact .inl ⟨_, rfl⟩
      · have h5' : (sblkAt bs h).strip.body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') := go_strip _ h5
        rw [h5, h5']
        have h9 := lex_down (hb h' as' h6).1 hd h8
        exact ih h6 h7 h3 h4 (by omega)
    · have h2' : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .error e := h2
      rw [h1, h2']
      exact .inr ⟨e, he, rfl, rfl⟩

theorem move_back {m : Move} (h : Move.back m = true) (s : Now) (pc : Nat) : m.run s ≠ .error (.gone pc) := by
  intro he
  cases m with
  | deal pc' g D up as =>
    have hg : D.gone = false := by
      unfold Move.back at h
      rw [Bool.not_eq_true'] at h
      exact h
    simp only [Move.run, hg, Bool.false_eq_true, ite_false] at he
    repeat' (split at he)
    all_goals cases he
  | _ =>
    simp only [Move.run] at he
    repeat' (split at he)
    all_goals cases he

theorem beats_back : ∀ (l : List Beat), l.all Beat.back = true → ∀ (q : Now) (pc : Nat), beats l q ≠ .error (.gone pc)
  | [], _, _, _ => fun h => by cases h
  | a :: t, h, q, pc => by
    rw [List.all_cons, Bool.and_eq_true] at h
    unfold beats
    split
    · exact beats_back t h.2 _ pc
    · rename_i e he
      intro h1
      cases h1
      cases a with
      | move m =>
        simp only [Beat.run] at he
        split at he
        · cases he
        · rename_i e' hm
          have h2 : haltOf e' = .gone pc := Except.error.inj he
          cases e' with
          | gone p => exact move_back h.1 q p hm
          | _ => cases h2
      | note p c =>
        simp only [Beat.run] at he
        split at he <;> cases he

theorem go_back {rw : Width} {C : Calls} (q : Q) : ∀ {n : Nat} {ρ : Env} {m : Mem} {pc : Nat}, q.go (rw := rw) C n ρ m ≠ .error (.gone pc) := by
  induction q with
  | ret e => intro n ρ m pc h; cases h
  | jump h as => intro n ρ m pc h; cases h
  | bind w r k ih => exact ih
  | callT w g as k ih => exact ih
  | ite c t f iht ihf =>
    intro n ρ m pc
    unfold Q.go
    split
    · exact iht
    · exact ihf
  | callP p w g as k ih =>
    intro n ρ m pc
    unfold Q.go
    split
    · exact ih
    · split <;> (intro h; cases h)
  | note p c k ih =>
    intro n ρ m pc
    unfold Q.go
    split
    · exact ih
    · intro h; cases h
  | _ =>
    rename_i ih
    intro n ρ m pc
    unfold Q.go
    split
    · exact ih
    · intro h; cases h

theorem beats_strip_gone (l : List Beat) : ∀ {q : Now} {pc : Nat}, beats l q = .error (.gone pc) → runs (bare l) q = .error (.gone pc) := by
  induction l with
  | nil => exact fun h => by cases h
  | cons a l ih =>
    intro q pc h
    unfold beats at h
    cases a with
    | move m =>
      cases hm : m.run q with
      | ok q1 =>
        simp only [Beat.run, hm] at h
        simp only [bare, runs, hm]
        exact ih h
      | error e =>
        simp only [Beat.run, hm] at h
        have h2 : haltOf e = .gone pc := Except.error.inj h
        simp only [bare, runs, hm]
        cases e with
        | gone p => cases h2; rfl
        | _ => cases h2
    | note p c =>
      simp only [Beat.run] at h
      split at h
      · rename_i q1 h1
        split at h1
        · cases h1; exact ih h
        · cases h1
      · rename_i e h1
        split at h1
        · cases h1
        · cases h1
          cases h

theorem outerS_strip_gone {rw : Width} {C : Calls} {bs : List SBlk} (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}
    {pc : Nat}, outerS rw C bs k h as m M ans hp = .error (.gone pc) → outer rw C (bs.map SBlk.strip) k h as m M ans hp = .error (.gone pc) := by
  induction k with
  | zero => exact fun h => by cases h
  | succ k ih =>
    intro h as m M ans hp pc he
    unfold outerS at he
    unfold outer
    rw [strip_at]
    split at he
    · rename_i e hq
      cases he
      have hq' : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .error (.gone pc) := beats_strip_gone _ hq
      rw [hq']
    · rename_i q hq
      have hq' : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q := beats_strip _ hq
      rw [hq']
      dsimp only
      split at he
      · rename_i e hr
        cases he
        exact absurd hr (go_back _)
      · cases he
      · rename_i h' as' m' hr
        have hr' : (sblkAt bs h).strip.body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') := go_strip _ hr
        rw [hr']
        exact ih he

theorem outerS_back {rw : Width} {C : Calls} {bs : List SBlk} (hg : backs bs = true) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB} {pc : Nat},
    outerS rw C bs k h as m M ans hp ≠ .error (.gone pc) := by
  induction k with
  | zero => intro h as m M ans hp pc he; cases he
  | succ k ih =>
    intro h as m M ans hp pc
    have h0 : (sblkAt bs h).moves.all Beat.back = true := by
      unfold sblkAt
      rw [List.getD_eq_getElem?_getD]
      cases e : bs[h]? with
      | none => rfl
      | some b => exact List.all_eq_true.1 hg b (List.mem_of_getElem? e)
    unfold outerS
    split
    · rename_i e he
      intro h1
      cases h1
      exact beats_back _ h0 _ _ he
    · split
      · rename_i e he
        intro h1
        cases h1
        exact go_back _ he
      · intro h1; cases h1
      · exact ih

theorem runs_back : ∀ (l : List Beat), l.all Beat.back = true → ∀ (q : Now) (pc : Nat), runs (bare l) q ≠ .error (.gone pc)
  | [], _, _, _ => fun h => by cases h
  | .note _ _ :: t, h, q, pc => runs_back t (by rw [List.all_cons, Bool.and_eq_true] at h; exact h.2) q pc
  | .move m :: t, h, q, pc => by
    rw [List.all_cons, Bool.and_eq_true] at h
    simp only [bare, runs]
    split
    · exact runs_back t h.2 _ pc
    · rename_i e he
      intro h1
      cases h1
      exact move_back h.1 q pc he

theorem outer_back {rw : Width} {C : Calls} {bs : List SBlk} (hg : backs bs = true) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB} {pc : Nat},
    outer rw C (bs.map SBlk.strip) k h as m M ans hp ≠ .error (.gone pc) := by
  induction k with
  | zero => intro h as m M ans hp pc he; cases he
  | succ k ih =>
    intro h as m M ans hp pc
    have h0 : (sblkAt bs h).moves.all Beat.back = true := by
      unfold sblkAt
      rw [List.getD_eq_getElem?_getD]
      cases e : bs[h]? with
      | none => rfl
      | some b => exact List.all_eq_true.1 hg b (List.mem_of_getElem? e)
    unfold outer
    rw [strip_at]
    split
    · rename_i e he
      intro h1
      cases h1
      exact runs_back _ h0 _ _ he
    · split
      · rename_i e he
        intro h1
        cases h1
        exact (go_halt _ _ _ _ _ _ he).2 _ rfl
      · intro h1; cases h1
      · exact ih

def Safe (o : OFn) (bs : List SBlk) (s : State) (as : List Val) (M : Mem) (ans : List Answer) : Prop :=
  marksOk o bs = true ∧ ∃ k r M', outerS o.u.sig.ret noCalls bs k 0 as noMem M ans = .ok (r, M') ∧
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t

def SafeOr (o : OFn) (bs : List SBlk) (s : State) (as : List Val) (M : Mem) (ans : List Answer) : Prop :=
  marksOk o bs = true ∧ ∃ k, (∃ r M', outerS o.u.sig.ret noCalls bs k 0 as noMem M ans = .ok (r, M') ∧
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∨
    ∃ pc, outerS o.u.sig.ret noCalls bs k 0 as noMem M ans = .error (.gone pc) ∧ Leaves o.u s.pc s pc

theorem SafeOr.back {o : OFn} {bs : List SBlk} {s : State} {as : List Val} {M : Mem} {ans : List Answer} (hg : backs bs = true) (h : SafeOr o bs s as M ans) : Safe o bs s as M ans := by
  obtain ⟨hm, k, ⟨r, M', h1, h2⟩ | ⟨pc, h1, _⟩⟩ := h
  · exact ⟨hm, k, r, M', h1, h2⟩
  · exact absurd h1 (outerS_back hg k)

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List SBlk} {B : Bufs} {P : Plan} {F : Fields}
  {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem}

theorem gmap_none {data : Nat → BitVec 64} (h1 : o.globs = []) (h2 : o.gmap = []) : GMapOk o [] data :=
  ⟨by rw [h1]; rfl, fun _ _ _ h => by rw [h2] at h; cases h⟩

theorem safe_or (hc : o.checkG (bs.map SBlk.strip) = true) (hm : marksOk o bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, P.I h as → SBlkP B P (sblkAt bs h) h as F) (h0 : P.I 0 (as ++ gs.map Val.x)) (hj : P.J 0 (as ++ gs.map Val.x) = [])
    (hB : Covers B M) (hF : FieldsHold F M) (hs : Strange img base callee o M s) :
    ∃ ans, (dry (bs.map SBlk.strip) = true → ans = []) ∧ Heard o.u base s ans ∧ SafeOr o bs s (as ++ gs.map Val.x) M ans := by
  obtain ⟨ans, hz, hh, h1, _, h2, h5⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs (lexNat (P.R 0 (as ++ gs.map Val.x)) + 1)
  refine ⟨ans, hz, hh, hm, lexNat (P.R 0 (as ++ gs.map Val.x)) + 1, ?_⟩
  have hz0 : Written (P.J 0 (as ++ gs.map Val.x)) noMem := by rw [hj]; exact fun _ h => h.elim
  rcases ends_ok (rw := o.u.sig.ret) (C := noCalls) (m := noMem) (ans := ans) hb (lexNat (P.R 0 (as ++ gs.map Val.x)) + 1) h0 hz0 hB hF (Nat.lt_succ_self _) with ⟨x, hx⟩ | hx
  · obtain ⟨r, M'⟩ := x
    exact .inl ⟨r, M', hx, h2 r M' (outerS_strip _ hx)⟩
  · obtain ⟨e, he, h3, h4⟩ := hx
    rcases he with rfl | ⟨pc, rfl⟩
    · exact absurd h4 h1
    · exact .inr ⟨pc, h3, h5 pc h4⟩

theorem safe_ask (hc : o.checkG (bs.map SBlk.strip) = true) (hm : marksOk o bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, P.I h as → SBlkP B P (sblkAt bs h) h as F) (h0 : P.I 0 (as ++ gs.map Val.x)) (hj : P.J 0 (as ++ gs.map Val.x) = [])
    (hB : Covers B M) (hF : FieldsHold F M) (hs : Strange img base callee o M s) (hg : backs bs = true := by kernel_rfl) :
    ∃ ans, (dry (bs.map SBlk.strip) = true → ans = []) ∧ Heard o.u base s ans ∧ Safe o bs s (as ++ gs.map Val.x) M ans := by
  obtain ⟨ans, h1, h2, h3⟩ := safe_or hc hm hn hpl hp hw ha hM hb h0 hj hB hF hs
  exact ⟨ans, h1, h2, h3.back hg⟩

theorem safe_plain (hc : o.checkG (bs.map SBlk.strip) = true) (hm : marksOk o bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, P.I h as → SBlkP B P (sblkAt bs h) h as F) (h0 : P.I 0 (as ++ gs.map Val.x)) (hj : P.J 0 (as ++ gs.map Val.x) = [])
    (hB : Covers B M) (hF : FieldsHold F M) (hq : dry (bs.map SBlk.strip) = true := by kernel_rfl) (hg : backs bs = true := by kernel_rfl) : Safe o bs s (as ++ gs.map Val.x) M [] := by
  obtain ⟨ans, hz, _, h⟩ := safe_ask hc hm hn hpl hp hw ha hM hb h0 hj hB hF (no_calls hf) hg
  rw [hz hq] at h
  exact h

end

end A64Safe

#print axioms A64Safe.safe_or
#print axioms A64Safe.safe_ask
#print axioms A64Safe.safe_plain
