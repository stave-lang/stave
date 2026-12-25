import IrArms.Rules
import IrKit.Exact
set_option autoImplicit false

namespace Ir.Arms

open Tab Duo

variable {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val}

def boolish : Total → Bool
  | .eq | .ne | .lt | .le | .gt | .ge | .and | .or | .xor | .not => true
  | _ => false

theorem boolish_run {T : Types} {o : Total} (h : boolish o = true) {ty arg : Ty} (hk : T.key ty = .bool) (a b : Val) :
    ∃ c, o.run T ty arg a b = .bool c := by
  unfold boolish at h
  split at h <;> first | (cases h; done) | exact ⟨_, rfl⟩ | (simp only [Total.run, hk, Key.val]; exact ⟨_, rfl⟩)

def firm (T : Types) (tab : Tab) (k : Nat) : Bool :=
  match tab.nodes[k]? with
  | some (.app (.total o) ty tys _) => boolish o && T.plain (.total o) ty tys && isBool T ty
  | _ => false

theorem firm_spec (h : Fit F T tab φ) {k : Nat} (hf : firm T.types tab k = true) : ∃ c, φ k = .bool c := by
  unfold firm at hf
  split at hf
  · rename_i o ty tys as hn
    simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    rw [← h.node k _ hn]
    simp only [Tm.eval, got_plain h2 rfl, runScalar, Got.out]
    exact boolish_run h1 h3 _ _
  · cases hf

def sharp (T : Types) (tab : Tab) (k : Nat) : Option Bool := if firm T tab k then tab.truth[k]? else none

theorem sharp_spec (h : Fit F T tab φ) {k : Nat} {b : Bool} (hs : sharp T.types tab k = some b) : φ k = .bool b := by
  unfold sharp at hs
  split at hs
  · rename_i hf
    obtain ⟨c, hc⟩ := firm_spec h hf
    have := (h.truth k b hs).2
    rw [hc] at this
    rw [hc, ← this]; rfl
  · cases hs

def plainly (T : Types) (tab : Tab) (t : Tm) : Tm :=
  match t with
  | .name k => match sharp T tab k with
    | some b => .bool b
    | none => match tab.nodes[k]? with | some u => if u.atom then u else .name k | none => .name k
  | t => t

theorem plainly_eval (h : Fit F T tab φ) (t : Tm) : (plainly T.types tab t).eval F T φ = t.eval F T φ := by
  unfold plainly
  split
  · rename_i k
    split
    · rename_i b hb
      exact (sharp_spec h hb).symm
    · split
      · rename_i u hu
        split
        · exact h.node k u hu
        · rfl
      · rfl
  · rfl

theorem plainly_upto (h : Fit F T tab φ) {t : Tm} (ht : t.upto tab.size = true) : (plainly T.types tab t).upto tab.size = true := by
  unfold plainly
  split
  · rename_i k
    split
    · rfl
    · split
      · rename_i u hu
        split
        · exact upto_mono (Array.getElem?_eq_some_iff.mp hu).1 u (h.bound k u hu)
        · exact ht
      · exact ht
  · exact ht

def fix (tab : Tab) (i : Nat) (u : Tm) : Tab := { tab with nodes := tab.nodes.setIfInBounds i u }

theorem fix_size (i : Nat) (u : Tm) : (fix tab i u).size = tab.size := by simp [fix, Tab.size]

def file (tab : Tab) (t : Tm) (i : Nat) : Tab := { tab with index := tab.index.insert t.key (i :: tab.index.getD t.key []) }

theorem Fit.file (h : Fit F T tab φ) (t : Tm) (i : Nat) : Fit F T (Arms.file tab t i) φ := ⟨h.bound, h.node, h.passed, h.truth, h.ints⟩

theorem Fit.fix (h : Fit F T tab φ) {i : Nat} {u : Tm} (hu : u.upto (i + 1) = true) (he : u.eval F T φ = φ i)
    (ha : ∀ t, tab.nodes[i]? = some t → t.passes F T φ → u.passes F T φ) : Fit F T (fix tab i u) φ := by
  have get : ∀ (k : Nat) (t : Tm), (Arms.fix tab i u).nodes[k]? = some t → (k = i ∧ t = u) ∨ tab.nodes[k]? = some t := by
    intro k t ht
    simp only [Arms.fix, Array.getElem?_setIfInBounds] at ht
    split at ht
    · rename_i e
      split at ht
      · cases ht; exact .inl ⟨e.symm, rfl⟩
      · cases ht
    · exact .inr ht
  refine ⟨fun k t ht => ?_, fun k t ht => ?_, fun k b hb => ?_, fun k b hb => ?_, fun k l hl => ?_⟩
  · rcases get k t ht with ⟨rfl, rfl⟩ | ht
    · exact hu
    · exact h.bound k t ht
  · rcases get k t ht with ⟨rfl, rfl⟩ | ht
    · exact he
    · exact h.node k t ht
  · obtain ⟨t, h1, h2⟩ := h.passed k b hb
    by_cases e : i = k
    · subst e
      refine ⟨u, ?_, ha t h1 h2⟩
      simp only [Arms.fix, Array.getElem?_setIfInBounds]
      rw [ite_eq_left trivial, ite_eq_left (Array.getElem?_eq_some_iff.mp h1).1]
    · refine ⟨t, ?_, h2⟩
      simp only [Arms.fix, Array.getElem?_setIfInBounds]
      rw [ite_eq_right e]; exact h1
  · rw [fix_size]; exact h.truth k b hb
  · rw [fix_size]; exact h.ints k l hl

theorem atom_passes {u : Tm} (h : u.atom = true) : u.passes F T φ := by cases u <;> first | trivial | cases h

theorem plainly_evals (h : Fit F T tab φ) (as : List Tm) : Tm.evals F T φ (as.map (plainly T.types tab)) = Tm.evals F T φ as := by
  rw [Tm.evals_map, Tm.evals_map, List.map_map]
  exact List.map_congr_left fun a _ => plainly_eval h a

structure Aid where
  rules : List Rule
  soft : Bool := false

def Aid.Good (r : Aid) (F : Fixed) (T : Tables) : Prop := r.soft = true → F.Exact T.types

def shorter (rs : Aid) (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (bs : List Tm) : Option Tm :=
  match tys with
  | [] => (rewrite rs.rules T op ty [] bs).filter Tm.atom
  | _ => if rs.soft then Soft.fold T.types op ty tys bs else none

theorem shorter_spec {rs : Aid} (E : rs.Good F T) {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {bs : List Tm} {u : Tm}
    (h : shorter rs T op ty tys bs = some u) : u.atom = true ∧ (Tm.app op ty tys bs).eval F T φ = u.eval F T φ := by
  unfold shorter at h
  split at h
  · rw [Option.filter_eq_some_iff] at h
    have e := rewrite_sound (F := F) (φ := φ) (tys := []) (fun k t v hk _ => by simp at hk) h.1
    exact ⟨h.2, by simp only [Tm.eval, e, Got.out]⟩
  · split at h
    · rename_i e
      obtain ⟨h1, h2, _⟩ := Soft.fold_got (φ := φ) (E e) h
      exact ⟨h2, by simp only [Tm.eval, h1, Got.out]⟩
    · cases h

def revise (rs : Aid) (T : Tables) (tab : Tab) (i : Nat) : Tab :=
  match tab.nodes[i]? with
  | some (.app op ty tys as) =>
    let bs := as.map (plainly T.types tab)
    if Tm.sames as bs then tab else match shorter rs T op ty tys bs with
      | some u => if u.upto (i + 1) then fix tab i u else tab
      | none => if Tm.uptos (i + 1) bs then file (fix tab i (.app op ty tys bs)) (.app op ty tys bs) i else tab
  | _ => tab

theorem revise_spec {rs : Aid} (E : rs.Good F T) (h : Fit F T tab φ) (i : Nat) : Fit F T (revise rs T tab i) φ ∧ (revise rs T tab i).size = tab.size := by
  unfold revise
  split
  · rename_i op ty tys as hn
    have e : (Tm.app op ty tys (as.map (plainly T.types tab))).eval F T φ = φ i := by
      rw [← h.node i _ hn]
      simp only [Tm.eval, plainly_evals h]
    dsimp only
    split
    · exact ⟨h, rfl⟩
    · split
      · rename_i u hu
        obtain ⟨h1, h2⟩ := shorter_spec (φ := φ) E hu
        split
        · rename_i h3
          exact ⟨Fit.fix h h3 (h2.symm.trans e) fun _ _ _ => atom_passes h1, fix_size _ _⟩
        · exact ⟨h, rfl⟩
      · split
        · rename_i h3
          refine ⟨Fit.file (Fit.fix (u := .app op ty tys (as.map (plainly T.types tab))) h (show Tm.uptos _ _ = true from h3) e fun t ht hp => ?_) _ _, fix_size _ _⟩
          rw [hn] at ht
          cases ht
          obtain ⟨v, hv⟩ := hp
          exact ⟨v, by rw [plainly_evals h]; exact hv⟩
        · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩

def reviseAll (rs : Aid) (T : Tables) : List Nat → Tab → Tab
  | [], tab => tab
  | i :: l, tab => reviseAll rs T l (revise rs T tab i)

theorem reviseAll_spec {rs : Aid} (E : rs.Good F T) : ∀ (l : List Nat) {tab : Tab}, Fit F T tab φ →
    Fit F T (reviseAll rs T l tab) φ ∧ (reviseAll rs T l tab).size = tab.size
  | [], _, h => ⟨h, rfl⟩
  | i :: l, tab, h => by
    obtain ⟨h1, h2⟩ := revise_spec E h i
    obtain ⟨h3, h4⟩ := reviseAll_spec E l h1
    exact ⟨h3, h4.trans h2⟩

def source (T : Types) (tab : Tab) (k : Nat) : Option (Nat × Bool) :=
  match tab.nodes[k]? with
  | some (.app (.total .eq) ty tys [.name j, .bool false]) => if T.plain (.total .eq) ty tys then some (j, true) else none
  | some (.app (.total .ne) ty tys [.name j, .bool false]) => if T.plain (.total .ne) ty tys then some (j, false) else none
  | _ => none

theorem same_no (v : Val) : v.same (.bool false) = !v.isTrue := by
  cases v with
  | bool b => cases b <;> rfl
  | _ => simp [Val.same, Val.isTrue, Val.toInt, bne]

theorem source_spec (h : Fit F T tab φ) {k j : Nat} {n : Bool} (hs : source T.types tab k = some (j, n)) :
    j < tab.size ∧ φ k = .bool (n ^^ (φ j).isTrue) := by
  unfold source at hs
  split at hs
  · rename_i ty tys i hn
    split at hs
    · rename_i hp
      cases hs
      have e := h.node k _ hn
      have u := h.bound k _ hn
      simp only [Tm.upto, Tm.uptos, Bool.and_true, decide_eq_true_eq] at u
      have hk := (Array.getElem?_eq_some_iff.mp hn).1
      refine ⟨?_, ?_⟩
      · by_cases c : j < tab.size
        · exact c
        · have : j = k := by simp only [Tab.size] at c; omega
          subst this; exact hk
      · rw [← e]
        simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Total.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, same_no,
          Bool.true_xor]
    · cases hs
  · rename_i ty tys i hn
    split at hs
    · rename_i hp
      cases hs
      have e := h.node k _ hn
      have u := h.bound k _ hn
      simp only [Tm.upto, Tm.uptos, Bool.and_true, decide_eq_true_eq] at u
      have hk := (Array.getElem?_eq_some_iff.mp hn).1
      refine ⟨?_, ?_⟩
      · by_cases c : j < tab.size
        · exact c
        · have : j = k := by simp only [Tab.size] at c; omega
          subst this; exact hk
      · rw [← e]
        simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Total.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, same_no,
          Bool.false_xor, Bool.not_not]
    · cases hs
  · cases hs

def mirror (T : Types) (tab : Tab) (k : Nat) : Option Nat :=
  match tab.nodes[k]? with
  | some (.app (.total o) ty tys as) => match flip o with
    | some p => if T.plain (.total o) ty tys && T.plain (.total p) ty tys && isBool T ty then tab.look (.app (.total p) ty tys as) else none
    | none => none
  | _ => none

theorem mirror_spec (h : Fit F T tab φ) {j k : Nat} {b : Bool} (hm : mirror T.types tab j = some k) (hb : φ j = .bool b) :
    k < tab.size ∧ φ k = .bool (!b) := by
  unfold mirror at hm
  split at hm
  · rename_i o ty tys as hn
    split at hm
    · rename_i p hp
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        have hk := look_spec hm
        refine ⟨(Array.getElem?_eq_some_iff.mp hk).1, ?_⟩
        have e := h.node j _ hn
        rw [hb] at e
        rw [← h.node k _ hk]
        simp only [Tm.eval, got_plain h1 rfl, got_plain h2 rfl, runScalar, Got.out] at e ⊢
        exact flip_run hp h3 e
      · cases hm
    · cases hm
  · cases hm

def setTo (T : Types) (tab : Tab) (j : Nat) (b : Bool) : Tab :=
  if firm T tab j then tab.know j b else (fix tab j (.bool b)).know j b

theorem setTo_spec (h : Fit F T tab φ) {j : Nat} {b : Bool} (hj : j < tab.size) (hb : φ j = .bool b) :
    Fit F T (setTo T.types tab j b) φ ∧ (setTo T.types tab j b).size = tab.size := by
  unfold setTo
  split
  · exact ⟨h.know hj (by rw [hb]; rfl), rfl⟩
  · exact ⟨(Fit.fix h (i := j) (u := .bool b) rfl hb.symm fun _ _ _ => trivial).know (i := j) (b := b) (by rw [fix_size]; exact hj) (by rw [hb]; rfl),
      fix_size (tab := tab) j (.bool b)⟩

def learn (rs : Aid) (T : Tables) (tab : Tab) (j : Nat) (b : Bool) : Tab :=
  let one := setTo T.types (match source T.types tab j with | some (i, n) => tab.know i (n ^^ b) | none => tab) j b
  let r := match mirror T.types tab j with | some k => (setTo T.types one k (!b), min j k) | none => (one, j)
  reviseAll rs T (List.range' (r.2 + 1) (tab.size - r.2 - 1)) r.1

theorem learn_spec {rs : Aid} (E : rs.Good F T) (h : Fit F T tab φ) {j : Nat} {b : Bool} (hj : j < tab.size) (hb : φ j = .bool b) :
    Fit F T (learn rs T tab j b) φ ∧ (learn rs T tab j b).size = tab.size := by
  have h1 : Fit F T (match source T.types tab j with | some (i, n) => tab.know i (n ^^ b) | none => tab) φ ∧
      (match source T.types tab j with | some (i, n) => tab.know i (n ^^ b) | none => tab).size = tab.size := by
    split
    · rename_i i n hs
      obtain ⟨u, v⟩ := source_spec h hs
      refine ⟨h.know u ?_, rfl⟩
      rw [hb, Val.bool.injEq] at v
      rw [v]; cases n <;> simp
    · exact ⟨h, rfl⟩
  unfold learn
  generalize (match source T.types tab j with | some (i, n) => tab.know i (n ^^ b) | none => tab) = tab1 at h1 ⊢
  obtain ⟨h1, h2⟩ := h1
  obtain ⟨h3, h4⟩ := setTo_spec h1 (b := b) (h2 ▸ hj) hb
  have h5 : Fit F T (match mirror T.types tab j with | some k => (setTo T.types (setTo T.types tab1 j b) k (!b), min j k) | none => (setTo T.types tab1 j b, j)).1 φ ∧
      (match mirror T.types tab j with | some k => (setTo T.types (setTo T.types tab1 j b) k (!b), min j k) | none => (setTo T.types tab1 j b, j)).1.size = tab.size := by
    split
    · rename_i k hk
      obtain ⟨u, v⟩ := mirror_spec h hk hb
      obtain ⟨h6, h7⟩ := setTo_spec h3 (j := k) (b := !b) (by rw [h4, h2]; exact u) v
      exact ⟨h6, h7.trans (h4.trans h2)⟩
    · exact ⟨h3, h4.trans h2⟩
  dsimp only
  generalize (match mirror T.types tab j with | some k => (setTo T.types (setTo T.types tab1 j b) k (!b), min j k) | none => (setTo T.types tab1 j b, j)) = r at h5 ⊢
  obtain ⟨h8, h9⟩ := reviseAll_spec E (List.range' (r.2 + 1) (tab.size - r.2 - 1)) h5.1
  exact ⟨h8, h9.trans h5.2⟩

def here (h : Half) : List Vid := match h.body[h.blk]? with | some b => b.usesAt h.pos | none => []

def boolAt (T : Types) (h : Half) (j : Nat) : Bool :=
  (here h).any fun v => (match h.tys[v]? with | some t => T.key t == .bool | none => false) &&
    match h.env[v]? with | some (.name i) => i == j | _ => false

theorem boolAt_spec {M : Module} {n : Nat} {h : Half} {f : Frame} (o : HalfOk F T M n φ h f) (hf : f.Fine M) (hT : M.tab = T) {j : Nat}
    (hb : boolAt T.types h j = true) : ∃ b, φ j = .bool b := by
  unfold boolAt at hb
  obtain ⟨v, hv, h1⟩ := List.any_eq_true.mp hb
  rw [Bool.and_eq_true] at h1
  obtain ⟨h1, h2⟩ := h1
  split at h1
  · rename_i t ht
    split at h2
    · rename_i i hi
      have hi := o.env v _ hi
      rw [eq_of_beq h2] at hi
      unfold here at hv
      split at hv
      · rename_i blk hblk
        have hb := hf.bound blk v (by rw [o.block, o.blk]; exact hblk) (by rw [o.pos]; exact hv)
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
        have e : f.env.val v = y := by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hy, Option.getD_some]
        have ok := hf.typed v y t hy (by
          rw [o.tys, typeMap_get] at ht
          simp only [Module.tyOf, o.fn, o.body, Option.bind_some, ht])
        rw [hT] at ok
        obtain ⟨b, rfl⟩ := ok_bool ok (by simpa using h1)
        exact ⟨b, by rw [e] at hi; exact hi.2.symm⟩
      · cases hv
    · cases h2
  · cases h1

def plainHalf (T : Types) (tab : Tab) (h : Half) : Half := { h with env := h.env.map fun _ t => plainly T tab t }

theorem plainHalf_ok {M : Module} {h : Half} {f : Frame} (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f) :
    HalfOk F T M tab.size φ (plainHalf T.types tab h) f := by
  refine ⟨o.fn, o.blk, o.pos, o.body, o.tys, fun v t e => ?_⟩
  simp only [plainHalf, Std.TreeMap.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨u, hu, rfl⟩ := e
  obtain ⟨h1, h2⟩ := o.env v u hu
  exact ⟨plainly_upto ht h1, h2.trans (plainly_eval ht u).symm⟩

structure Court extends Judge where
  soft : Bool

instance : Coe Court Judge := ⟨Court.toJudge⟩

def Court.aid (J : Court) : Aid := ⟨J.rules, J.soft⟩

structure Fair (J : Court) (K : Duo) : Prop extends Fits J.toJudge K where
  good : J.aid.Good K.W.toFixed K.A.tab

def taught (J : Court) (x : Cfg) (j : Nat) (b : Bool) : Cfg :=
  let tab := learn J.aid J.A.tab x.tab j b
  { x with tab := tab, top := plainHalf J.A.tab.types tab x.top, out := plainHalf J.A.tab.types tab x.out }

variable {J : Court} {K : Duo} {x : Cfg} {f : Frame} {fs : List Frame} {g : Frame}

theorem taught_shows (H : Fair J K) (s : Shows K x φ f fs g) {j : Nat} {b : Bool} (hj : j < x.tab.size) (hb : φ j = .bool b) :
    Shows K (taught J x j b) φ f fs g := by
  obtain ⟨h1, h2⟩ := learn_spec H.good s.fit hj hb
  unfold taught
  rw [← H.a]
  generalize learn J.aid K.A.tab x.tab j b = tab at h1 h2
  have s1 := s.moveTab h1 (fun _ _ => rfl) (Nat.le_of_eq h2.symm)
  have s2 := s1.moveTop (h' := plainHalf K.A.tab.types tab x.top) (f' := f) ⟨h1, fun _ _ => rfl, Nat.le_refl _, plainHalf_ok h1 s1.top, rfl, rfl⟩ rfl rfl
  exact s2.moveOut (h' := plainHalf K.A.tab.types tab x.out) (g' := g) ⟨h1, fun _ _ => rfl, Nat.le_refl _, plainHalf_ok h1 s2.out, rfl, rfl⟩ rfl

def teach (J : Court) (x : Cfg) (j : Nat) : Option (Cfg × Cfg) :=
  if decide (j < x.tab.size) && (boolAt J.A.tab.types x.top j || boolAt J.A.tab.types x.out j) then
    some (taught J x j true, taught J x j false) else none

theorem teach_good (H : Fair J K) {j : Nat} {y z : Cfg} {k : Nat} {i o : Bool} (hs : teach J x j = some (y, z)) (h1 : Good K y k i o)
    (h2 : Good K z k i o) : Good K x k i o := by
  unfold teach at hs
  split at hs
  · rename_i hc
    cases hs
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hj, hc⟩ := hc
    intro φ f fs g n m sh
    refine Goal.on fun s t on => ?_
    have hb : ∃ b, φ j = .bool b := by
      rw [← H.a] at hc
      rcases hc with hc | hc
      · exact boolAt_spec sh.top (on.fineIn H.sane) rfl hc
      · exact boolAt_spec sh.out (on.fineOut H.sane) H.sane.tab.symm hc
    refine Goal.fork (φ j) (fun e => ?_) fun e => ?_
    · obtain ⟨b, hb⟩ := hb
      rw [hb] at e
      cases b
      · cases e
      · exact h1 φ f fs g n m (taught_shows H sh hj hb)
    · obtain ⟨b, hb⟩ := hb
      rw [hb] at e
      cases b
      · exact h2 φ f fs g n m (taught_shows H sh hj hb)
      · cases e
  · cases hs

end Ir.Arms
