import Checked.Dfs
import Checked.Inv

/-!
# What an accepted `new_cx` says about the body

`CxOk cx` collects the facts the rest of the proof reads off a context `new_cx` built: the
checker's reachable set contains every reachable block, `in_count = 1` names the only
reachable predecessor, and `encloses a b` (the DFS interval test) implies that `a` dominates
`b` on every path.
-/

namespace Checked

theorem E.bind_ok {α β : Type} {m : E α} {f : α → E β} {x : β} (h : (m >>= f) = .ok x) :
    ∃ a, m = .ok a ∧ f a = .ok x := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem chk_ok {β : Type} {c : Bool} {e : Nat} {f : Unit → E β} {x : β} (h : (chk c e >>= f) = .ok x) :
    c = true ∧ f () = .ok x := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

theorem chk_eq {c : Bool} {e : Nat} {x : Unit} (h : chk c e = .ok x) : c = true := by
  cases c
  · cases h
  · rfl

/-! ## The reachable set -/

theorem reachStep_fold : ∀ (ys : List Nat) (acc : (Nat → Bool) × List Nat),
    (∀ x, acc.1 x = true → (ys.foldl reachStep acc).1 x = true) ∧
    (∀ y ∈ ys, (ys.foldl reachStep acc).1 y = true) ∧
    (∀ x, (ys.foldl reachStep acc).1 x = true → acc.1 x = true ∨ x ∈ (ys.foldl reachStep acc).2) ∧
    (∀ x ∈ acc.2, x ∈ (ys.foldl reachStep acc).2) := by
  intro ys
  induction ys with
  | nil => intro acc; exact ⟨fun _ h => h, by simp, fun _ h => .inl h, fun _ h => h⟩
  | cons y ys ih =>
    intro acc
    have hs : (∀ x, acc.1 x = true → (reachStep acc y).1 x = true) ∧ (reachStep acc y).1 y = true ∧
        (∀ x, (reachStep acc y).1 x = true → acc.1 x = true ∨ x ∈ (reachStep acc y).2) ∧
        (∀ x ∈ acc.2, x ∈ (reachStep acc y).2) := by
      unfold reachStep
      by_cases hy : acc.1 y = true
      · simp only [hy, ↓reduceIte]; exact ⟨fun _ h => h, trivial, fun _ h => .inl h, fun _ h => h⟩
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, upd_same, List.mem_cons]
        refine ⟨fun x hx => ?_, trivial, fun x hx => ?_, fun x hx => .inr hx⟩
        · by_cases e : x = y
          · subst e; simp
          · rw [upd_other _ _ e]; exact hx
        · by_cases e : x = y
          · exact .inr (.inl e)
          · rw [upd_other _ _ e] at hx; exact .inl hx
    obtain ⟨a1, a2, a3, a4⟩ := ih (reachStep acc y)
    simp only [List.foldl_cons]
    refine ⟨fun x hx => a1 x (hs.1 x hx), ?_, ?_, fun x hx => a4 x (hs.2.2.2 x hx)⟩
    · intro z hz
      simp at hz
      rcases hz with rfl | hz
      · exact a1 _ hs.2.1
      · exact a2 z hz
    · intro x hx
      rcases a3 x hx with h | h
      · rcases hs.2.2.1 x h with h' | h'
        · exact .inl h'
        · exact .inr (a4 x h')
      · exact .inr h

theorem reachWl_spec (succ : Nat → List Nat) (nb : Nat) : ∀ fuel work r r',
    reachWl succ nb fuel work r = .ok r' →
    (∀ x, r x = true → x ∈ work ∨ ∀ y ∈ succ x, r y = true ∧ y < nb) →
    (∀ x, r x = true → r' x = true) ∧ (∀ x, r' x = true → ∀ y ∈ succ x, r' y = true ∧ y < nb) := by
  intro fuel
  induction fuel with
  | zero =>
    intro work r r' h hinv
    cases work with
    | nil =>
      simp [reachWl] at h; subst h
      refine ⟨fun _ h => h, fun x hx => ?_⟩
      rcases hinv x hx with h | h
      · simp at h
      · exact h
    | cons => simp [reachWl] at h
  | succ n ih =>
    intro work r r' h hinv
    cases work with
    | nil =>
      simp [reachWl] at h; subst h
      refine ⟨fun _ h => h, fun x hx => ?_⟩
      rcases hinv x hx with h | h
      · simp at h
      · exact h
    | cons u work =>
      simp only [reachWl] at h
      by_cases hany : ((succ u).any (· ≥ nb)) = true
      · rw [iteT hany] at h; cases h
      · rw [iteF hany] at h
        have hlt : ∀ y ∈ succ u, y < nb := by
          intro y hy
          have : ¬ y ≥ nb := fun hge => hany (List.any_eq_true.mpr ⟨y, hy, by simpa using hge⟩)
          omega
        obtain ⟨a1, a2, a3, _⟩ := reachStep_fold (succ u) (r, [])
        have := ih _ _ r' h (by
          intro x hx
          rcases a3 x hx with h1 | h1
          · rcases hinv x h1 with h2 | h2
            · simp at h2
              rcases h2 with rfl | h2
              · exact .inr (fun y hy => ⟨a2 y hy, hlt y hy⟩)
              · exact .inl (List.mem_append_right _ h2)
            · exact .inr (fun y hy => ⟨a1 y (h2 y hy).1, (h2 y hy).2⟩)
          · exact .inl (List.mem_append_left _ h1))
        exact ⟨fun x hx => this.1 x (a1 x hx), this.2⟩

/-! ## Instruction numbering -/

theorem flatFrom_get : ∀ (bs : List Block) (k q b j : Nat) (I : Inst), (flatFrom k bs)[q]? = some (b, j, I) →
    k ≤ b ∧ ∃ B, bs[b - k]? = some B ∧ B.insts[j]? = some I ∧
      q = ((bs.take (b - k)).map (·.insts.length)).sum + j := by
  intro bs
  induction bs with
  | nil => intro k q b j I h; simp [flatFrom] at h
  | cons B bs ih =>
    intro k q b j I h
    simp only [flatFrom] at h
    by_cases hq : q < B.insts.length
    · rw [List.getElem?_append_left (by simpa using hq)] at h
      rw [List.getElem?_map, List.getElem?_zipIdx] at h
      rw [List.getElem?_eq_getElem hq] at h
      simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, B, by simp, by simp, by simp⟩
    · rw [List.getElem?_append_right (by simp; omega)] at h
      simp only [List.length_map, List.length_zipIdx] at h
      obtain ⟨hk, B', h1, h2, h3⟩ := ih (k + 1) _ b j I h
      have e : b - k = (b - (k + 1)) + 1 := by omega
      refine ⟨by omega, B', by rw [e]; simpa using h1, h2, ?_⟩
      rw [e, List.take_succ_cons]
      simp only [List.map_take] at h3 ⊢
      simp; omega

theorem blockAt_get {bs : List Block} {b : Nat} {B : Block} (h : bs[b]? = some B) : blockAt bs b = B := by
  simp [blockAt, h]

theorem flat_get {bs : List Block} {q b j : Nat} {I : Inst} (h : (flat bs)[q]? = some (b, j, I)) :
    b < bs.length ∧ (blockAt bs b).insts[j]? = some I ∧ q = ilo bs b + j := by
  obtain ⟨-, B, h1, h2, h3⟩ := flatFrom_get bs 0 q b j I h
  simp only [Nat.sub_zero] at h1 h3
  exact ⟨lt_of_get h1, by rw [blockAt_get h1]; exact h2, h3⟩

theorem defInstOf_some {bs : List Block} {nv v q : Nat} (h : defInstOf bs nv v = some q) :
    ∃ b j I, (flat bs)[q]? = some (b, j, I) ∧ I.res = some v := by
  unfold defInstOf at h
  split at h
  · obtain ⟨hl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    refine ⟨_, _, _, List.getElem?_eq_getElem hl, ?_⟩
    simp at hp
    exact hp.1
  · cases h

theorem defBlkOf_some {bs : List Block} {nv v db : Nat} (h : defBlkOf bs nv v = some db) :
    db < bs.length ∧ v ∈ (blockAt bs db).params := by
  unfold defBlkOf at h
  split at h
  · have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp at h1 h2
    exact ⟨h2, h1⟩
  · cases h

/-! ## In-edges -/

theorem mem_inEdges {bs : List Block} {reach : Nat → Bool} {v u : Nat} {fl : Bool} :
    (u, fl) ∈ inEdges bs reach v ↔ u < bs.length ∧ reach u = true ∧ (v, fl) ∈ (blockAt bs u).term.succsThen := by
  unfold inEdges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hm⟩
    rw [List.mem_range] at ha
    by_cases hra : reach a = true
    · rw [iteT hra, List.mem_map] at hm
      obtain ⟨p, hp, he⟩ := hm
      rw [List.mem_filter] at hp
      injection he with e1 e2
      subst e1; subst e2
      have : p.1 = v := by simpa using hp.2
      refine ⟨ha, hra, ?_⟩
      have hp1 := hp.1
      rw [show p = (v, p.2) from by rw [← this]] at hp1
      exact hp1
    · rw [iteF hra] at hm; simp at hm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨u, List.mem_range.mpr h1, ?_⟩
    rw [iteT h2, List.mem_map]
    exact ⟨(v, fl), List.mem_filter.mpr ⟨h3, by simp⟩, rfl⟩

theorem mem_succs_iff {t : Term} {v : Nat} : v ∈ t.succs ↔ ∃ fl, (v, fl) ∈ t.succsThen := by
  cases t with
  | cbr c tt ta ff fa =>
    simp only [Term.succs, Term.succsThen]
    constructor
    · intro h
      simp at h
      rcases h with h | h
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp [h]⟩
    · rintro ⟨fl, h⟩
      simp at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  | _ => simp [Term.succs, Term.succsThen]

/-! ## The context -/

/-- The program `cx` describes. -/
def Cx.prog (cx : Cx) : Prog := ⟨cx.M, cx.fn, cx.bs⟩

structure CxOk (M : Module) (w : FnWitness) (cx : Cx) : Prop where
  hM : cx.M = M
  hf : cx.f = w.func
  hfn : M.fns[w.func]? = some cx.fn
  hbody : cx.fn.body = some cx.bs
  hnb : cx.nb = cx.bs.length
  hpos : 0 < cx.nb
  hnv : cx.nv = cx.fn.valTy.length
  hfl : cx.fl = flat cx.bs
  hdefInst : ∀ {v q}, cx.defInst v = some q → ∃ b j I, (flat cx.bs)[q]? = some (b, j, I) ∧ I.res = some v
  hdefBlk : ∀ {v b}, cx.defBlk v = some b → b < cx.bs.length ∧ v ∈ (blockAt cx.bs b).params
  hinCount : ∀ v, cx.inCount v = (inEdges cx.bs cx.reach v).length
  hinFrom : ∀ v, cx.inFrom v = ((inEdges cx.bs cx.reach v).head?).map (·.1)
  hinThen : ∀ v, cx.inThen v = (((inEdges cx.bs cx.reach v).head?).map (·.2)).getD false
  hret : (cx.retOk, cx.retSigned, cx.retBits) = (match cx.fn.ret with | some t => intOfTy M t | none => (false, false, 0))
  reachS : ∀ u, Reachable cx.bs u → cx.reach u = true ∧ u < cx.nb
  enc : ∀ a b, cx.encloses a b = true → Dom cx.bs a b

theorem sub_of_length {l m : List Nat} (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ m) (hl : m.length ≤ l.length) :
    ∀ x ∈ m, x ∈ l := by
  intro x hx
  by_cases hxl : x ∈ l
  · exact hxl
  exfalso
  have hnx := hxl
  have : ∀ y ∈ l, y ∈ m.erase x := fun y hy =>
    (List.mem_erase_of_ne (fun (e : y = x) => hnx (e ▸ hy))).mpr (hs y hy)
  have h2 := nodup_length_le hn this
  rw [List.length_erase_of_mem hx] at h2
  have := List.length_pos_of_mem hx
  omega

theorem newCx_ok {M : Module} {w : FnWitness} {cx : Cx} (h : newCx M w = .ok cx) : CxOk M w cx ∧ cx.assume = false := by
  unfold newCx at h
  simp only [] at h
  cases hfn : M.fns[w.func]? with
  | none => rw [hfn] at h; cases h
  | some fn =>
  rw [hfn] at h
  cases hbs : fn.body with
  | none => simp only [hbs] at h; cases h
  | some bs =>
  simp only [hbs] at h
  obtain ⟨c1, h⟩ := chk_ok h
  obtain ⟨reach, hr, h⟩ := E.bind_ok h
  obtain ⟨c2, h⟩ := chk_ok h
  obtain ⟨c3, h⟩ := chk_ok h
  obtain ⟨d, hd, h⟩ := E.bind_ok h
  obtain ⟨c4, h⟩ := chk_ok h
  obtain ⟨c5, h⟩ := chk_ok h
  cases h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at c1
  have hnb0 : 0 < bs.length := by omega
  let dom := fun v => w.dom.getD v NONE
  have hdom0 : dom 0 = 0 := by simp only [dom]; simpa using c2
  -- the reachable set
  have ⟨hr1, hr2⟩ := reachWl_spec _ _ _ _ _ _ hr (by
    intro x hx
    by_cases e : x = 0
    · exact .inl (by simp [e])
    · rw [upd_other _ _ e] at hx; cases hx)
  have hreach0 : reach 0 = true := hr1 0 (by simp)
  have reachS : ∀ u, Reachable bs u → reach u = true ∧ u < bs.length := by
    intro u ⟨p, hp⟩
    induction hp with
    | start => exact ⟨hreach0, hnb0⟩
    | step _ he ih => exact hr2 _ ih.1 _ he.2
  -- the DFS
  let Q := fun x => 1 ≤ x ∧ reach x = true ∧ x < bs.length
  have hch : ∀ c x, x ∈ children w.dom reach bs.length c → dom x = c ∧ Q x := by
    intro c x hx
    simp [children] at hx
    exact ⟨hx.2.2, hx.2.1.1, hx.2.1.2, hx.1⟩
  obtain ⟨N, hV⟩ := dfsVisit_spec (dom := dom) (Q := Q) hch _ 0 _ d hd (by simp) (by simp)
  have hseen : d.seen = 0 :: N := by rw [hV.seen]; rfl
  have hsub : ∀ x ∈ d.seen, x ∈ (List.range bs.length).filter reach := by
    intro x hx
    rw [hseen] at hx
    simp at hx ⊢
    rcases hx with rfl | hx
    · exact ⟨hnb0, hreach0⟩
    · have := (hV.par x hx).2; exact ⟨this.2.2, this.2.1⟩
  have hall : ∀ x, reach x = true → x < bs.length → x ∈ 0 :: N := by
    intro x h1 h2
    rw [← hseen]
    apply sub_of_length hV.nodup hsub (by simp at c4; omega)
    simp [h1, h2]
  have hN0 : 0 ∉ N := by
    have := hV.nodup; rw [hseen] at this; exact (List.nodup_cons.mp this).1
  have F1 : ∀ x ∈ 0 :: N, x ≠ 0 → dom x ∈ 0 :: N ∧ d.pre (dom x) ≤ d.pre x ∧ d.post x ≤ d.post (dom x) := by
    intro x hx hx0
    simp at hx
    rcases hx with rfl | hx
    · exact absurd rfl hx0
    · have := (hV.par x hx).1; exact ⟨this.1, by omega, by omega⟩
  have ancEnc : ∀ y x, Anc dom y x → x ∈ 0 :: N → y ∈ 0 :: N ∧ d.pre y ≤ d.pre x ∧ d.post x ≤ d.post y := by
    intro y x ha
    induction ha with
    | refl => intro hx; exact ⟨hx, Nat.le_refl _, Nat.le_refl _⟩
    | @up x _ ih =>
      intro hx
      by_cases hx0 : x = 0
      · subst hx0; rw [hdom0] at ih; exact ih hx
      · have ⟨h1, h2, h3⟩ := F1 x hx hx0
        have ⟨h4, h5, h6⟩ := ih h1
        exact ⟨h4, by omega, by omega⟩
  -- the certificate
  have cert : ∀ u, reach u = true → u < bs.length → ∀ t ∈ (blockAt bs u).term.succs,
      dom t < bs.length ∧ reach (dom t) = true ∧ d.pre (dom t) ≤ d.pre u ∧ d.post u ≤ d.post (dom t) := by
    intro u hu hul t ht
    have := List.all_eq_true.mp c5 u (by simp [hul])
    simp [hu] at this
    have := this t ht
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have enc : ∀ a b, (a < bs.length ∧ reach a = true ∧ d.pre a ≤ d.pre b ∧ d.post b ≤ d.post a) → Dom bs a b := by
    intro a b hab p hp
    induction hp generalizing a with
    | start =>
      have ha := hall a hab.2.1 hab.1
      have := hV.lam 0 (by simp) a ha hab.2.2.1 hab.2.2.2
      have := Anc.eq_zero hdom0 this rfl
      simp [this]
    | @step u v r hr' he ih =>
      by_cases hav : a = v
      · subst hav; simp
      · have hu := reachS u ⟨r, hr'⟩
        have hv := reachS v ⟨_, .step hr' he⟩
        have ha := hall a hab.2.1 hab.1
        have hvN := hall v hv.1 hv.2
        have hanc := (hV.lam v hvN a ha hab.2.2.1 hab.2.2.2).of_ne hav
        have ⟨k1, k2, k3, k4⟩ := cert u hu.1 hu.2 v he.2
        have ⟨_, k5, k6⟩ := ancEnc a (dom v) hanc (hall _ k2 k1)
        exact List.mem_cons_of_mem _ (ih a ⟨hab.1, hab.2.1, by omega, by omega⟩)
  refine ⟨⟨rfl, rfl, hfn, hbs, rfl, hnb0, rfl, rfl, defInstOf_some, defBlkOf_some, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, rfl, reachS, ?_⟩, rfl⟩
  intro a b hab
  simp only [Cx.encloses, Bool.and_eq_true, decide_eq_true_eq] at hab
  exact enc a b ⟨hab.1.1.1.1.1, hab.1.1.1.2, hab.1.2, hab.2⟩

end Checked
