import A64Safe.SumOk
import A64Safe.PassObeys

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Pass

open A64 A64Run A64Safe A64Safe.Need

def noAsk : Move → Bool
  | .ask _ _ => false
  | .deal _ _ D _ _ => D.tidy && !D.heapy
  | _ => true

def noStore : Move → Bool
  | .ask _ _ | .store _ _ _ _ _ => false
  | .deal _ _ D _ _ => D.tidy && !D.heapy && D.spans.all fun p => !p.wr
  | _ => true

def Off (B : Bufs) (x : BitVec 64) : Prop := ∀ b, b ∈ B → b.2 ≤ (x - b.1).toNat

theorem off_wr {B : Bufs} {M : Mem} {n : Nat} {a v x : BitVec 64} (h : InBufs n a B) (hx : Off B x) : wr M a n v x = M x := by
  unfold wr
  refine ite_eq_right fun h1 => ?_
  induction B with
  | nil => exact h
  | cons b t ih =>
    rcases h with h | h
    · have := hx b List.mem_cons_self
      bv_omega
    · exact ih h fun c hc => hx c (List.mem_cons_of_mem _ hc)

theorem askP_mono {vs : List Got} {js : List (Nat × Nat)} {p : Span} {k k' : BitVec 64 → Nat → Prop} (h : AskP vs js p k) (hk : ∀ a n, k a n → k' a n) :
    AskP vs js p k' := by
  unfold AskP at *
  split at h
  · unfold WhenP NullP at *
    split at h
    · split at h
      · exact fun h1 h2 => hk _ _ (h h1 h2)
      · exact fun h2 => hk _ _ (h h2)
    · intro h0
      have h := h h0
      split at h
      · exact fun h1 h2 => hk _ _ (h h1 h2)
      · exact fun h2 => hk _ _ (h h2)
  · trivial
  · first | exact h.elim | exact h

theorem off_in {B : Bufs} {n : Nat} {a x : BitVec 64} (h : InBufs n a B) (hx : Off B x) : n ≤ (x - a).toNat := by
  induction B with
  | nil => exact h.elim
  | cons b t ih =>
    rcases h with h | h
    · have := hx b List.mem_cons_self
      bv_omega
    · exact ih h fun c hc => hx c (List.mem_cons_of_mem _ hc)

theorem read_keep {B : Bufs} {vs : List Got} {js : List (Nat × Nat)} {x : BitVec 64} (hx : Off B x) : ∀ {l : List Span}, ReadP B vs js l → KeepP vs js [] [(x, 1)] l
  | [], _ => trivial
  | p :: t, h => by
    refine ⟨?_, read_keep hx h.2⟩
    split
    · refine askP_mono h.1 fun a n h1 => ⟨trivial, fun _ => ?_, trivial⟩
      show n ≤ (x + 0#64 - a).toNat
      rw [BitVec.add_zero]
      exact off_in h1 hx
    · trivial

theorem lend_at {D : Deal} (hh : D.heapy = false) (ht : D.tidy = true) {M z : Mem} {hp : HeapB} {vs : List Got} {a : Answer} {x : BitVec 64}
    (hn : (D.writes M z vs a.r).any (lentHit x) = false) : D.lend M z hp vs a x = M x := by
  obtain ⟨h1, h2⟩ := lend_plain hh M z hp vs a.r
  unfold Deal.lend
  rw [h1, h2, ht, hn]
  show (M x).map (fun b => b) = _
  cases M x <;> rfl

theorem cells_some {B : Bufs} {M z : Mem} {vs : List Got} {k : List Got → Prop} : ∀ (l : List (Nat × Nat × Width)) (acc gs : List Got),
    CellsP B [] vs acc l k → cellsAt M z vs l = some gs → k (acc ++ gs)
  | [], acc, gs, h, e => by
    cases e
    rw [List.append_nil]
    exact h
  | c :: t, acc, gs, h, e => by
    unfold cellsAt at e
    obtain ⟨g, h1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨gt, h2, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [List.append_cons]
    unfold CellsP at h
    unfold cellAt at h1
    split at h
    · rename_i a ha hw
      rw [ha, hw] at h1
      obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h3
      exact cells_some t _ gt (h.2 v) h2
    · rename_i a ha hw
      rw [ha, hw] at h1
      obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h3
      exact cells_some t _ gt (h.2 v) h2
    · exact h.elim

theorem all_some {B : Bufs} {M z : Mem} {D : Deal} {vs vs' : List Got} {k : List Got → Prop} (h : CellsP B [] vs vs D.cells k)
    (e : D.all M z vs = some vs') : k vs' := by
  obtain ⟨gs, h1, rfl⟩ := Option.map_eq_some_iff.1 e
  exact cells_some _ _ gs h h1

theorem deal_keep {B : Bufs} {D : Deal} {ρ : Env} {n pc g up : Nat} {as : List Given} {M z : Mem} {ans : List Answer} {hp : HeapB} {q : Now}
    {k : BitVec 64 → BitVec 64 → Prop} (h : DealP B [] [] D (as.map (Given.ev ρ)) k) (hh : D.heapy = false) (ht : D.tidy = true)
    (hr : (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, hp⟩ = .ok q) {x : BitVec 64} (hx : Off B x) : q.M x = M x := by
  generalize hvs : as.map (Given.ev ρ) = vs0 at h
  unfold DealP at h
  cases hall : D.all M z vs0 with
  | none => simp only [Move.run, hvs, hall] at hr; cases hr
  | some vs =>
  replace h := all_some h hall
  split at h
  · cases h
  · rename_i hfit
    simp only [Move.run, hvs, hall] at hr
    split at hr
    · rename_i hown
      have hstr : ∀ i, i ∈ D.strs → ownStr z vs i = true := by
        unfold Deal.ownOk at hown
        simp only [Bool.and_eq_true] at hown
        exact List.all_eq_true.1 hown.1.2
      have hZ : ZerosHold [] M := fun p hp => nomatch hp
      obtain ⟨js, h1, h2, h3⟩ := strs_use (M := M) hZ D.strs [] hstr (fun i hi => by cases hi) h
      have hk : Knows M z vs js D := ⟨h2, fun r hr => h3 r (.inl hr), hfit⟩
      split at hr
      · split at hr
        · cases hr
        · split at hr
          · cases hr
          · split at hr
            · cases hr
              refine lend_at hh ht ?_
              rw [← Bool.not_eq_true]
              intro h9
              obtain ⟨a, m, _, h10, h11⟩ := keep_out hk D.spans (fun _ h => h) (read_keep hx h1.1) h9
              have h12 : m ≤ (x + 0#64 - a).toNat := h10.1 Nat.one_pos
              rw [BitVec.add_zero] at h12
              omega
            · cases hr
      · cases hr
    · cases hr

theorem writes_none {D : Deal} (h : (D.spans.all fun p => !p.wr) = true) (M z : Mem) (vs : List Got) (r : BitVec 64) : D.writes M z vs r = [] := by
  unfold Deal.writes
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have h1 := List.all_eq_true.1 h p hp
  rw [Bool.not_eq_true'] at h1
  unfold Span.write
  rw [h1]
  rfl

theorem deal_quiet {D : Deal} {pc g up : Nat} {as : List Given} {q q' : Now} (hh : D.heapy = false) (ht : D.tidy = true) (hw : (D.spans.all fun p => !p.wr) = true)
    (hr : (Move.deal pc g D up as).run q = .ok q') : q'.M = q.M := by
  simp only [Move.run] at hr
  split at hr
  · cases hr
  · split at hr
    · split at hr
      · split at hr
        · cases hr
        · split at hr
          · cases hr
          · split at hr
            · cases hr
              funext x
              exact lend_at hh ht (by rw [writes_none hw]; rfl)
            · cases hr
      · cases hr
    · cases hr

theorem moves_keep {B : Bufs} {K : Nat → Env → Prop} (l : List Move) : ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB} {q : Now},
    Covers B M → MovesP B K l n ρ → l.all noAsk = true → runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q → ∀ x, Off B x → q.M x = M x := by
  induction l with
  | nil => intro n ρ M ans z hp q _ _ _ h x _; cases h; rfl
  | cons s t ih =>
    intro n ρ M ans z hp q hc h ha hr x hx
    rw [List.all_cons, Bool.and_eq_true] at ha
    have hF : FieldsHold [] M := fun p hp => nomatch hp
    cases s with
    | bind w r => exact ih hc (rhs_use (h (r.ev ρ w))) ha.2 hr x hx
    | load pc l a =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l l.wd h1
      have h3' : l.get M (a.ev ρ .x) = some v := h3
      simp only [runs, Move.run, h3'] at hr
      exact ih hc (fits_use (loadField_use hF h3 (h2 v)) h4) ha.2 hr x hx
    | store pc mw a w v =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h2', _⟩ := storeField_use (v := zx w (v.ev ρ w)) hF h2
      obtain ⟨M', h3, h4⟩ := within_push hc h1 (zx w (v.ev ρ w))
      have hM' : M' = wr M (a.ev ρ .x) mw.bytes (zx w (v.ev ρ w)) := by
        unfold push at h3
        split at h3
        · exact (Option.some.inj h3).symm
        · cases h3
      simp only [runs, Move.run, h3] at hr
      rw [ih h4 h2' ha.2 hr x hx, hM']
      exact off_wr h1 hx
    | ask pc g => cases ha.1
    | fop w g as => exact ih hc (h _) ha.2 hr x hx
    | free =>
      unfold runs at hr
      split at hr
      · rename_i q1 h1
        simp only [Move.run] at h1
        split at h1
        · cases h1
        · cases h1
          exact ih hc (h _) ha.2 hr x hx
      · cases hr
    | live pc a =>
      unfold runs at hr
      split at hr
      · rename_i q1 h1
        simp only [Move.run] at h1
        split at h1
        · cases h1
        · cases h1
          exact ih hc h.2 ha.2 hr x hx
      · cases hr
    | deal pc g D up as =>
      have ha1 := ha.1
      simp only [noAsk, Bool.and_eq_true, Bool.not_eq_true'] at ha1
      have h : DealP B [] [] D (as.map (Given.ev ρ)) _ := h
      have hZ : ZerosHold [] M := fun p hp => nomatch hp
      unfold runs at hr
      split at hr
      · rename_i q1 h9
        rcases deal_use (pc := pc) (g := g) (up := up) (ans := ans) (z := z) (hp := hp) hc hF hZ h with ⟨e, h1, _⟩ | ⟨v, d, M1, u, z1, hp1, h1, h2, h3, _⟩
        · rw [h1] at h9
          cases h9
        · have h8 := deal_keep h ha1.2 ha1.1 h1 hx
          rw [h1] at h9
          cases h9
          rw [ih h3 h2 ha.2 hr x hx]
          exact h8
      · cases hr

theorem moves_quiet (l : List Move) : ∀ {q q' : Now}, l.all noStore = true → runs l q = .ok q' → q'.M = q.M := by
  induction l with
  | nil => intro q q' _ h; cases h; rfl
  | cons s t ih =>
    intro q q' ha h
    rw [List.all_cons, Bool.and_eq_true] at ha
    unfold runs at h
    cases hs : s.run q with
    | error e => rw [hs] at h; cases h
    | ok q1 =>
      rw [hs] at h
      rw [ih ha.2 h]
      cases s with
      | bind w r => cases hs; rfl
      | load pc l a =>
        simp only [Move.run] at hs
        split at hs
        · cases hs; rfl
        · cases hs
      | store pc mw a w v => cases ha.1
      | ask pc g => cases ha.1
      | fop w g as => cases hs; rfl
      | free =>
        simp only [Move.run] at hs
        split at hs
        · cases hs
        · cases hs; rfl
      | live pc a =>
        simp only [Move.run] at hs
        split at hs
        · cases hs
        · cases hs; rfl
      | deal pc g D up as =>
        have ha1 := ha.1
        simp only [noStore, Bool.and_eq_true, Bool.not_eq_true'] at ha1
        exact deal_quiet ha1.1.2 ha1.1.1 ha1.2 hs

theorem at_all {bs : List Blk} {f : Move → Bool} (h : bs.all (fun b => b.moves.all f) = true) (k : Nat) : (blockAt bs k).moves.all f = true := by
  unfold blockAt
  rw [List.getD_eq_getElem?_getD]
  cases hb : bs[k]? with
  | none => rfl
  | some b => exact List.all_eq_true.1 h b (List.mem_of_getElem? hb)

theorem outer_quiet {rw : Width} {C : Calls} {bs : List Blk} (h : bs.all (fun b => b.moves.all noStore) = true) (k : Nat) :
    ∀ {i : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB} {r : BitVec rw.bits} {M' : Mem}, outer rw C bs k i as m M ans hp = .ok (r, M') → M' = M := by
  induction k with
  | zero => intro i as m M ans hp r M' h; cases h
  | succ k ih =>
    intro i as m M ans hp r M' he
    unfold outer at he
    cases hr : runs (blockAt bs i).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | error e => rw [hr] at he; cases he
    | ok q =>
      rw [hr] at he
      have h1 := moves_quiet _ (at_all h i) hr
      dsimp only at he h1
      split at he
      · cases he
      · cases he; exact h1
      · rw [ih he]; exact h1

theorem outer_keep {rw : Width} {B : Bufs} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk} (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as)
    (ha : bs.all (fun b => b.moves.all noAsk) = true) (k : Nat) :
    ∀ {i : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB} {r : BitVec rw.bits} {M' : Mem}, I i as → Covers B M → outer rw C bs k i as m M ans hp = .ok (r, M') →
      ∀ x, Off B x → M' x = M x := by
  induction k with
  | zero => intro i as m M ans hp r M' _ _ h; cases h
  | succ k ih =>
    intro i as m M ans hp r M' hi hc he x hx
    unfold outer at he
    rcases moves_ok (B := B) (ans := ans) (z := m) (hp := hp) _ hc (hb i as hi) with ⟨q, h1, h2, h3⟩ | ⟨e, h1, _⟩
    · have h4 := moves_keep _ hc (hb i as hi) (at_all ha i) h1 x hx
      rw [h1] at he
      dsimp only at he h4
      rcases body_ok (rw := rw) (C := C) (m := q.z) h3 _ h2 with ⟨r', h5⟩ | ⟨h', as', m', h5, h6⟩ | h5
      · rw [h5] at he; cases he; exact h4
      · rw [h5] at he
        rw [ih h6 h3 he x hx]
        exact h4
      · rw [h5] at he; cases he
    · rw [h1] at he
      cases he

structure Lens where
  base : Base
  len : Tm

def Lens.part (rd wr : Bool) (l : Lens) : Part := { base := l.base, rd := if rd then l.len else .lit 0, wr := if wr then l.len else .lit 0 }

def ofLens (name : String) (ws : List Width) (rd wr : Bool) (ls : List Lens) (cond : Cd := .tt) : Contract :=
  { name := name, args := ws, parts := ls.map (Lens.part rd wr), cond := cond }

def Lens.at_ (as : List Val) (gs : List (BitVec 64)) (l : Lens) : BitVec 64 :=
  match l.base with
  | .arg i => wordV (nthV as i)
  | .glob k => nthB gs k
  | .at _ _ => 0#64

def flat : Tm → Bool
  | .lit _ | .arg _ => true
  | .mul a b | .add a b | .sub a b => flat a && flat b
  | .ite _ x y a b => flat x && flat y && flat a && flat b
  | _ => false

def flatC : Cd → Bool
  | .tt => true
  | .rel _ x y => flat x && flat y
  | .mod x _ _ => flat x
  | .not d => flatC d
  | .and a b | .or a b => flatC a && flatC b

def Lens.ok (l : Lens) : Bool := flat l.len && match l.base with
  | .at _ _ => false
  | _ => true

def plainC (as : List Val) (gs : List (BitVec 64)) : Ctx := ⟨as, [], [], gs, noMem⟩

def bufsOf (as : List Val) (gs : List (BitVec 64)) (ls : List Lens) : Bufs := ls.map fun l => (l.at_ as gs, l.len.val (plainC as gs))

theorem flat_val {as : List Val} {gs ps : List (BitVec 64)} {zs : List Nat} {M : Mem} (t : Tm) : flat t = true → t.val ⟨as, ps, zs, gs, M⟩ = t.val (plainC as gs) := by
  induction t with
  | lit n => exact fun _ => rfl
  | arg i => exact fun _ => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro h
    simp only [flat, Bool.and_eq_true] at h
    simp only [Tm.val, iha h.1, ihb h.2]
  | ite o x y a b ihx ihy iha ihb =>
    intro h
    simp only [flat, Bool.and_eq_true] at h
    simp only [Tm.val, ihx h.1.1.1, ihy h.1.1.2, iha h.1.2, ihb h.2]
  | _ => intro h; cases h

theorem flatC_val {as : List Val} {gs ps : List (BitVec 64)} {zs : List Nat} {M : Mem} (c : Cd) : flatC c = true → (c.P ⟨as, ps, zs, gs, M⟩ ↔ c.P (plainC as gs)) := by
  induction c with
  | tt => exact fun _ => Iff.rfl
  | rel o x y =>
    intro h
    rw [flatC, Bool.and_eq_true] at h
    have hx := flat_val (as := as) (gs := gs) (ps := ps) (zs := zs) (M := M) x h.1
    have hy := flat_val (as := as) (gs := gs) (ps := ps) (zs := zs) (M := M) y h.2
    cases o <;> (dsimp only [Cd.P]; rw [hx, hy])
  | mod x k d =>
    intro h
    have hx := flat_val (as := as) (gs := gs) (ps := ps) (zs := zs) (M := M) x h
    dsimp only [Cd.P]; rw [hx]
  | not d ih =>
    intro h
    dsimp only [Cd.P]; rw [ih h]
  | and a b iha ihb =>
    intro h
    rw [flatC, Bool.and_eq_true] at h
    dsimp only [Cd.P]; rw [iha h.1, ihb h.2]
  | or a b iha ihb =>
    intro h
    rw [flatC, Bool.and_eq_true] at h
    dsimp only [Cd.P]; rw [iha h.1, ihb h.2]

theorem lens_is {x : Ctx} {l : Lens} {ps : List Part} {b : BitVec 64} (h : l.ok = true) (hb : l.base.is x ps b) : b = l.at_ x.as x.gs := by
  unfold Lens.ok at h
  rw [Bool.and_eq_true] at h
  unfold Lens.at_
  cases hl : l.base with
  | arg i => rw [hl] at hb; exact hb
  | glob k => rw [hl] at hb; exact hb
  | «at» p o => rw [hl] at h; cases h.2

theorem lens_start (x : Ctx) (rd wr : Bool) (l : Lens) (b : BitVec 64) : (l.part rd wr).start x b = b := rfl

theorem lens_hold {as : List Val} {gs ps0 : List (BitVec 64)} {zs0 : List Nat} {M : Mem} {rd wr : Bool} (hrw : (rd || wr) = true) (all : List Part) (ls : List Lens) :
    ∀ {ps : List (BitVec 64)} {zs : List Nat}, ls.all Lens.ok = true → partsHold ⟨as, ps0, zs0, gs, M⟩ all (ls.map (Lens.part rd wr)) ps zs →
    (∀ b, b ∈ bufsOf as gs ls → b.1.toNat + b.2 < 2 ^ 64) ∧ Covers (bufsOf as gs ls) M ∧
      (wr = true → ∀ b, b ∈ bufsOf as gs ls → b ∈ writes ⟨as, ps0, zs0, gs, M⟩ (ls.map (Lens.part rd wr)) ps) := by
  induction ls with
  | nil => intro ps zs _ _; exact ⟨(fun b hb => by cases hb), (fun b hb => by cases hb), (fun _ b hb => by cases hb)⟩
  | cons l t ih =>
    intro ps zs ho h
    rw [List.all_cons, Bool.and_eq_true] at ho
    obtain ⟨⟨h1, h2, _, h3, h4⟩, h5⟩ := h
    obtain ⟨h6, h7, h8⟩ := ih ho.2 h5
    have hf : flat l.len = true := by have := ho.1; unfold Lens.ok at this; rw [Bool.and_eq_true] at this; exact this.1
    have e1 : nthB ps 0 = l.at_ as gs := lens_is (x := ⟨as, ps0, zs0, gs, M⟩) ho.1 h1
    have e2 : l.len.val ⟨as, ps0, zs0, gs, M⟩ = l.len.val (plainC as gs) := flat_val _ hf
    unfold Part.room at h2
    rw [lens_start, e1] at h2 h3 h4
    have main : (l.at_ as gs).toNat + l.len.val (plainC as gs) < 2 ^ 64 ∧ Covers [(l.at_ as gs, l.len.val (plainC as gs))] M := by
      rcases (Bool.or_eq_true _ _).mp hrw with hr | hr
      · subst hr
        exact ⟨e2 ▸ h2.1, e2 ▸ h3⟩
      · subst hr
        exact ⟨e2 ▸ h2.2, e2 ▸ h4⟩
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun hw b hb => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact main.1
      · exact h6 b hb
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact main.2 _ List.mem_cons_self
      · exact h7 b hb
    · subst hw
      rcases List.mem_cons.1 hb with rfl | hb
      · refine List.mem_cons.2 (.inl ?_)
        show _ = (nthB ps 0, l.len.val ⟨as, ps0, zs0, gs, M⟩)
        rw [e1, e2]
      · exact List.mem_cons_of_mem _ (h8 rfl b hb)

section

variable {name : String} {ws : List Width} {rd wr : Bool} {ls : List Lens} {cond : Cd} {as : List Val} {gs ps : List (BitVec 64)} {zs : List Nat} {M : Mem}

theorem cond_plain (h : (ofLens name ws rd wr ls cond).GivenAt ⟨as, ps, zs, gs, M⟩) (hc : flatC cond = true) :
    cond.P (plainC as gs) :=
  (flatC_val cond hc).1 h.2.2

theorem lens_room (h : (ofLens name ws rd wr ls cond).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true) :
    ∀ b, b ∈ bufsOf as gs ls → b.1.toNat + b.2 < 2 ^ 64 := (lens_hold hrw _ ls ho h.1).1

theorem lens_covers (h : (ofLens name ws rd wr ls cond).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true) :
    Covers (bufsOf as gs ls) M := (lens_hold hrw _ ls ho h.1).2.1

theorem lens_gives (h : (ofLens name ws rd wr ls cond).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true) {M' : Mem} {r : BitVec 64}
    (hk : M' = M ∨ (wr = true ∧ ∀ x, Off (bufsOf as gs ls) x → M' x = M x)) : (ofLens name ws rd wr ls cond).Gives ⟨as, ps, zs, gs, M⟩ r M' := by
  refine ⟨True.intro, fun x hx => ?_⟩
  rcases hk with rfl | ⟨hw, hk⟩
  · rfl
  · exact hk x fun b hb => hx b ((lens_hold hrw _ ls ho h.1).2.2 hw b hb)

theorem gets_lens {img : Mem} {o : OFn} {bs : List SBlk} {bs' : List Blk} {t : State} {entry : BitVec 64} {I : Nat → List Val → Prop} {ans : List Answer} {us : List Val}
    (hH : (ofLens name ws rd wr ls cond).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true) (hp : Pre img entry o.u.sig.depth t)
    (hM : Lends img o.u.sig.depth t M) (hs : Safe o bs t us M ans) (hb : bs.map SBlk.strip = bs') (hf : o.free = false) (hr : o.u.sig.fret = false)
    (hk : bs'.all (fun b => b.moves.all noStore) = true ∨ (wr = true ∧ bs'.all (fun b => b.moves.all noAsk) = true ∧
      (∀ h vs, I h vs → BlkP (bufsOf as gs ls) I (blockAt bs' h) vs) ∧ I 0 us)) :
    ∃ j u r M', runN j t = some u ∧ ResAt u o.u.sig.ret r ∧ Came img o.u.sig.keep M M' t u ∧ (ofLens name ws rd wr ls cond).Gives ⟨as, ps, zs, gs, M⟩ (zx o.u.sig.ret r) M' := by
  obtain ⟨_, k, r, M', h1, j, u, h2, h3, h4⟩ := hs
  have h5 := outerS_strip k h1
  rw [hb] at h5
  rw [hr] at h3
  rw [loose_plain hf] at h4
  refine ⟨j, u, r, M', h2, h3, came_of h4 rfl (code_of_rest hp hM fun a e1 e2 => h4.rest rfl rfl a e1 e2), lens_gives hH hrw ho ?_⟩
  rcases hk with hk | ⟨hw, ha, hb, hi⟩
  · exact .inl (outer_quiet hk k h5)
  · exact .inr ⟨hw, outer_keep (B := bufsOf as gs ls) hb ha k hi (lens_covers hH hrw ho) h5⟩

end

theorem cons_w {as : List Val} {ws : List Width} (h : as.map Val.wd = .w :: ws) : ∃ (a : BitVec 32) (t : List Val), as = .w a :: t ∧ t.map Val.wd = ws := by
  cases as with
  | nil => cases h
  | cons v t =>
    cases v with
    | w a => exact ⟨a, t, rfl, (List.cons.inj h).2⟩
    | x a => cases (List.cons.inj h).1

theorem cons_x {as : List Val} {ws : List Width} (h : as.map Val.wd = .x :: ws) : ∃ (a : BitVec 64) (t : List Val), as = .x a :: t ∧ t.map Val.wd = ws := by
  cases as with
  | nil => cases h
  | cons v t =>
    cases v with
    | x a => exact ⟨a, t, rfl, (List.cons.inj h).2⟩
    | w a => cases (List.cons.inj h).1

theorem cons_nil {as : List Val} (h : as.map Val.wd = []) : as = [] := List.map_eq_nil_iff.1 h

theorem args_at {s : State} {as : List Val} {locs : List Nat} (h : (List.range as.length).all (fun i => locs.getD i i == i) = true) (ha : ArgsAt s as) : ArgsAt s as locs := by
  intro i v hv
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 (List.getElem?_eq_some_iff.1 hv).1)
  rw [beq_iff_eq.1 h1]
  exact ha i v hv

def MixAt (s : State) (gs : List Val) : List Val → List Nat → Prop
  | [], _ => True
  | v :: as, l :: ls => (gs[l]? = some v ∨ ArgAt s l v) ∧ MixAt s gs as ls
  | _ :: _, [] => False

theorem mix_at {s : State} {gs : List Val} : ∀ {as : List Val} {locs : List Nat}, MixAt s gs as locs → ∀ (i : Nat) (v : Val), as[i]? = some v → ∃ l, locs[i]? = some l ∧ (gs[l]? = some v ∨ ArgAt s l v)
  | [], _, _, i, _, hv => by cases i <;> cases hv
  | _ :: _, [], h, _, _, _ => h.elim
  | _ :: _, l :: _, h, 0, _, hv => by cases hv; exact ⟨l, rfl, h.1⟩
  | _ :: _, _ :: _, h, i + 1, v, hv => mix_at h.2 i v hv

theorem args_mix {s : State} {gs as : List Val} {locs : List Nat} (ha : ArgsAt s gs) (h : MixAt s gs as locs) : ArgsAt s as locs := by
  intro i v hv
  obtain ⟨l, h1, h2⟩ := mix_at h i v hv
  rw [List.getD_eq_getElem?_getD, h1]
  exact h2.elim (ha l v) id

end A64Safe.Pass
