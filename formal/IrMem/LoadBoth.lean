import IrMem.LoadStep
set_option autoImplicit false

namespace Ir.Opt.Load

open Tab Duo Arms

variable {J : Court} {a b : Inst} {K : Duo} {x : Sit} {y : Cfg} {n m : Mem} {k : Nat} {i o : Bool} {φ ψ : Nat → Val} {f g : Frame} {fs : List Frame}
  {ks : List Know}

def natural (T : Types) (h : Half) (i : Tm) : Bool :=
  h.env.toList.any fun p => p.2.same i && match h.env[p.1]?, h.tys[p.1]? with
    | some t, some u => t.same i && match T.key u with | .int false _ => true | _ => false
    | _, _ => false

theorem natural_spec {F : Fixed} {T : Tables} {M : Module} {N : Nat} {h : Half} {i : Tm} (o : HalfOk F T M N φ h f) (hf : f.Fine M) (hT : M.tab = T)
    (hn : natural T.types h i = true) : 0 ≤ (i.eval F T φ).toInt := by
  obtain ⟨⟨v, _⟩, _, h1⟩ := List.any_eq_true.mp hn
  rw [Bool.and_eq_true] at h1
  obtain ⟨_, h1⟩ := h1
  dsimp only at h1
  split at h1
  · rename_i t u ht hu
    rw [Bool.and_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    obtain ⟨_, e⟩ := o.env v t ht
    rw [← Tm.same_eq h1, ← e]
    cases hx : f.env[v]? with
    | none =>
      have : f.env.val v = .int 0 := by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hx, Option.getD_none]
      rw [this]; exact Int.le_refl _
    | some y =>
      have e : f.env.val v = y := by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hx, Option.getD_some]
      rw [e]
      have ok := hf.typed v y u hx (by
        rw [o.tys, typeMap_get] at hu
        simp only [Module.tyOf, o.fn, o.body, Option.bind_some, hu])
      rw [hT] at ok
      unfold Types.ok Types.depth Types.has at ok
      split at h2
      · rename_i w hk
        rw [hk] at ok
        cases y <;> simp only at ok <;> first | (cases ok; done) | skip
        simp only [IT.fits, IT.lo, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at ok
        exact ok.1
      · cases h2
  · cases h1

def limit (T : Types) (tab : Tab) (h : Half) (i : Tm) : Option Nat :=
  if natural T h i then tab.passed.toList.findSome? fun (p : Nat × Bool) => match tab.passed[p.1]?, tab.nodes[p.1]? with
    | some _, some (Tm.app .checkBounds _ _ [j, .int (.ofNat n)]) => if j.same i then some n else none
    | _, _ => none
  else none

theorem limit_spec {F : Fixed} {T : Tables} {M : Module} {N : Nat} {tab : Tab} {h : Half} {i : Tm} {l : Nat} (ht : Fit F T tab φ)
    (o : HalfOk F T M N φ h f) (hf : f.Fine M) (hT : M.tab = T) (hl : limit T.types tab h i = some l) :
    ∃ z : Nat, (i.eval F T φ).toInt = z ∧ z < l := by
  unfold limit at hl
  split at hl
  · rename_i hn
    have h0 := natural_spec o hf hT hn
    obtain ⟨p, _, hp⟩ := List.exists_of_findSome?_eq_some hl
    split at hp
    · rename_i c ty tys j n h1 h2
      split at hp
      · rename_i hj
        cases hp
        obtain ⟨t, e1, e2⟩ := ht.passed _ _ h1
        rw [h2] at e1
        cases e1
        obtain ⟨v, e2⟩ := e2
        rw [Tm.same_eq hj] at e2
        have lt : (i.eval F T φ).toInt < (l : Int) := by
          unfold got at e2
          change (match (if (i.eval F T φ).toInt < (Val.int (Int.ofNat l)).toInt then Act.val none _ else .trap .bounds) with
            | .val v _ => Got.val v | .trap k => .trap k | .wrong w => .wrong w | _ => .wrong .stuck) = _ at e2
          split at e2
          · rename_i h
            split at h
            · assumption
            · cases h
          all_goals cases e2
        exact ⟨(i.eval F T φ).toInt.toNat, by omega, by omega⟩
      · cases hp
    · cases hp
  · cases hl

def span (T : Types) (tab : Tab) (h : Half) (t : Tm) (k : Nat) : Tm × Nat × Nat :=
  let far := fun (b i : Tm) (s n : Nat) (t : Tm) => match limit T tab h i with
    | some l => let p := parted b; (p.1, p.2 + n, p.2 + n + (l - 1) * s + k)
    | none => (t, 0, k)
  match t with
  | .elem b i s => far b i s 0 t
  | .off (.elem b i s) n => far b i s n t
  | .off b n => (b, n, n + k)
  | t => (t, 0, k)

theorem span_spec {F : Fixed} {T : Tables} {M : Module} {N : Nat} {tab : Tab} {h : Half} (ht : Fit F T tab φ) (o : HalfOk F T M N φ h f) (hf : f.Fine M)
    (hT : M.tab = T) (t : Tm) (k : Nat) : ∃ d, (t.eval F T φ).word = ((span T.types tab h t k).1.eval F T φ).word + BitVec.ofNat 64 d ∧
      (span T.types tab h t k).2.1 ≤ d ∧ d + k ≤ (span T.types tab h t k).2.2 := by
  have plain : ∀ t : Tm, ∃ d, (t.eval F T φ).word = (t.eval F T φ).word + BitVec.ofNat 64 d ∧ 0 ≤ d ∧ d + k ≤ k :=
    fun t => ⟨0, by simp, by omega, by omega⟩
  have far : ∀ (b i : Tm) (s n l : Nat), limit T.types tab h i = some l →
      ∃ d, ((Tm.elem b i s).eval F T φ).word + BitVec.ofNat 64 n = ((parted b).1.eval F T φ).word + BitVec.ofNat 64 d ∧
        (parted b).2 + n ≤ d ∧ d + k ≤ (parted b).2 + n + (l - 1) * s + k := by
    intro b i s n l hl
    obtain ⟨z, h1, h2⟩ := limit_spec ht o hf hT hl
    refine ⟨(parted b).2 + n + z * s, ?_, by omega, ?_⟩
    · have e : ((Tm.elem b i s).eval F T φ).word = (b.eval F T φ).word + BitVec.ofInt 64 ((i.eval F T φ).toInt * s) := rfl
      rw [e, h1, ← Int.natCast_mul, BitVec.ofInt_natCast, parted_word b, BitVec.ofNat_add, BitVec.ofNat_add]
      ac_rfl
    · have : z * s ≤ (l - 1) * s := Nat.mul_le_mul_right _ (by omega)
      omega
  unfold span
  dsimp only
  split
  · rename_i b i s
    split
    · rename_i l hl
      obtain ⟨d, h1, h2, h3⟩ := far b i s 0 l hl
      refine ⟨d, ?_, h2, h3⟩
      rw [← h1]; simp
    · exact plain _
  · rename_i b i s n
    split
    · rename_i l hl
      obtain ⟨d, h1, h2, h3⟩ := far b i s n l hl
      exact ⟨d, h1, h2, h3⟩
    · exact plain _
  · rename_i b n _
    exact ⟨n, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · exact plain _

def clearOf (slots : Std.TreeMap Nat Tm) (lays : List Lay) (a b : Tm × Nat × Nat) : Bool :=
  (a.1.same b.1 && (decide (a.2.2 ≤ b.2.1) || decide (b.2.2 ≤ a.2.1)) && decide (a.2.2 < 2 ^ 64) && decide (b.2.2 < 2 ^ 64)) ||
    match home slots a.1, home slots b.1 with
    | some i, some j => decide (i ≠ j) && inside slots lays i a.1 a.2.2 && inside slots lays j b.1 b.2.2
    | _, _ => false

theorem clearOf_sep {F : Fixed} {T : Tables} {N : Nat} {slots : Std.TreeMap Nat Tm} {lays : List Lay} {a b : Tm × Nat × Nat} {p q : Word} {s t c d : Nat}
    {rs : List Region} (hs : ∀ (k : Nat) (t : Tm), slots[k]? = some t → t.upto N = true ∧ ∃ r, rs[k]? = some r ∧ t.eval F T φ = .addr r.base)
    (hl : Placeds lays rs) (hm : m.Ok) (live : ∀ r ∈ rs, r ∈ m.live) (nd : rs.Nodup) (h : clearOf slots lays a b = true)
    (hp : p = (a.1.eval F T φ).word + BitVec.ofNat 64 c) (p1 : a.2.1 ≤ c) (p2 : c + s ≤ a.2.2)
    (hq : q = (b.1.eval F T φ).word + BitVec.ofNat 64 d) (q1 : b.2.1 ≤ d) (q2 : d + t ≤ b.2.2) : Sep p s q t := by
  unfold clearOf at h
  rw [hp, hq]
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro i hi j hj he
    rw [Tm.same_eq h1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · split at h
    · rename_i i j _ _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨r, e1, e2⟩ := inside_spec hs hl h2 p2
      obtain ⟨u, e3, e4⟩ := inside_spec hs hl h3 q2
      refine live_sep hm (live r (List.mem_of_getElem? e1)) (live u (List.mem_of_getElem? e3)) (fun e => h1 ?_) e2 e4
      subst e
      obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.mp e1
      obtain ⟨l3, l4⟩ := List.getElem?_eq_some_iff.mp e3
      exact (List.Nodup.getElem_inj nd).mp (l2.trans l4.symm)
    · cases h

theorem readBoth_more (H : K.Sane) {F : List Form} {p : Pairs} (sh : Shows K y φ f fs g)
    (hs : readBoth F K.A.tab y a b = some p) :
    ∃ ψ, Shows K p.x ψ f fs g ∧ Agree y.tab.size φ ψ ∧ y.tab.size ≤ p.x.tab.size ∧
      Tm.uptos p.x.tab.size p.as = true ∧ Tm.uptos p.x.tab.size p.bs = true ∧
      Tm.evals K.W.toFixed K.A.tab ψ p.as = inputs K.W.toFixed K.A f a ∧
      Tm.evals K.W.toFixed K.A.tab ψ p.bs = inputs K.W.toFixed K.B g b ∧
      (∀ m fill, act K.W.toFixed K.A.tab m fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
        act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b)) ∧ a.ty = b.ty ∧ a.op = b.op ∧
      p.x.top.code = y.top.code ∧ p.x.out.code = y.out.code ∧ p.x.slots = y.slots ∧ p.x.lays = y.lays := by
  unfold readBoth at hs
  dsimp only at hs
  split at hs
  · rename_i h
    cases hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h2 := Tm.sames_eq h2
    obtain ⟨ψ, r⟩ := reads_spec a.args sh.fit sh.top
    have s1 := sh.moveTop (Moved.of_reads r) rfl rfl
    obtain ⟨χ, q⟩ := reads_spec b.args s1.fit s1.out
    have s2 := s1.moveOut (Moved.of_reads q) rfl
    have ua := uptos_mono q.grown.size _ r.grown.uptos
    obtain ⟨ω, u⟩ := formOf_spec F a s2.fit ua
    have s3 := s2.moveTab u.fit u.agree u.size
    obtain ⟨ξ, v⟩ := formOf_spec F b s3.fit (uptos_mono u.size _ q.grown.uptos)
    have s4 := s3.moveTab v.fit v.agree v.size
    have e1 : Tm.evals K.W.toFixed K.A.tab χ (y.top.reads K.A.tab y.tab a.args).2.2 = inputs K.W.toFixed K.A f a := by
      rw [← Tm.evals_congr q.grown.agree _ r.grown.uptos]; exact r.grown.evals
    have e2 : Tm.evals K.W.toFixed K.A.tab χ (y.out.reads K.A.tab (y.top.reads K.A.tab y.tab a.args).1 b.args).2.2 =
        inputs K.W.toFixed K.B g b := by
      rw [inputs, ← H.tab]; exact q.grown.evals
    have h3 := h1
    simp only [alike, Bool.and_eq_true, decide_eq_true_eq] at h3
    refine ⟨ξ, s4, ((r.grown.agree.trans q.grown.agree r.grown.size).trans u.agree (Nat.le_trans r.grown.size q.grown.size)).trans v.agree
        (Nat.le_trans (Nat.le_trans r.grown.size q.grown.size) u.size),
      Nat.le_trans (Nat.le_trans (Nat.le_trans r.grown.size q.grown.size) u.size) v.size,
      uptos_mono (Nat.le_trans u.size v.size) _ ua, uptos_mono (Nat.le_trans u.size v.size) _ q.grown.uptos,
      ?_, ?_, fun m fill => ?_, h3.1.2, h3.1.1, ?_, ?_, rfl, rfl⟩
    · rw [← Tm.evals_congr v.agree _ (uptos_mono u.size _ ua), ← Tm.evals_congr u.agree _ ua]; exact e1
    · rw [← Tm.evals_congr v.agree _ (uptos_mono u.size _ q.grown.uptos), ← Tm.evals_congr u.agree _ q.grown.uptos]; exact e2
    · rw [← e1, ← e2, ← H.tab, u.same m fill, Tm.evals_congr u.agree _ q.grown.uptos, v.same m fill,
        Tm.evals_congr v.agree _ u.uptos, h2]
      exact alike_act h1 _ _ _ _
    · show (y.top.reads K.A.tab y.tab a.args).2.1.code = _
      rw [r.same]; rfl
    · show (y.out.reads K.A.tab (y.top.reads K.A.tab y.tab a.args).1 b.args).2.1.code = _
      rw [q.same]; rfl
  · cases hs

theorem stamp_more (s : Shows K y φ f fs g) (d e : Option Vid) (w : Val) :
    ∃ ψ, Shows K (y.stamp d e) ψ (f.put d w) fs (g.put e w) ∧ Agree y.tab.size φ ψ ∧ y.tab.size ≤ (y.stamp d e).tab.size ∧
      y.tab.free.2.upto (y.stamp d e).tab.size = true ∧ y.tab.free.2.eval K.W.toFixed K.A.tab ψ = w := by
  obtain ⟨ψ, v⟩ := free_spec s.fit w
  have s1 := s.moveTop (f' := f.put d w) (tab' := y.tab.free.1) (h' := y.top.put d y.tab.free.2) (ψ := ψ)
    ⟨v.fit, v.agree, v.size, (s.top.mono v.agree v.size).put d v.upto v.eval, y.top.put_pick _ _, y.top.put_dest _ _⟩
    (f.put_slots _ _) (f.put_dest _ _)
  exact ⟨ψ, s1.moveOut (g' := g.put e w) (tab' := y.tab.free.1) (h' := y.out.put e y.tab.free.2) (ψ := ψ)
    ⟨v.fit, fun _ _ => rfl, Nat.le_refl _, s1.out.put e v.upto v.eval, y.out.put_pick _ _, y.out.put_dest _ _⟩ (g.put_slots _ _),
    v.agree, v.size, v.upto, v.eval⟩

def kept (T : Tables) (tab : Tab) (y : Cfg) (p : Tm) (s : Nat) (ks : List Know) : List Know :=
  let q := span T.types tab y.top p s
  ks.map fun k => if s == 0 || clearOf y.slots y.lays (span T.types tab y.top k.place (T.types.lay k.ty).size) q then k else { k with val := none }

def learnStore (T : Tables) (tab : Tab) (sure : Bool) (t : Ty) (p v : Tm) (ks : List Know) : List Know :=
  if sure && neat T.types T.types.depth t && decide ((T.types.lay t).size < 2 ^ 63) then ⟨norm T.types tab 8 p, t, some v⟩ :: ks else ⟨norm T.types tab 8 p, t, none⟩ :: ks

def afterStep (T : Tables) (tab : Tab) (y : Cfg) (sure : Bool) (a : Inst) (as : List Tm) (v : Tm) (ks : List Know) : List Know :=
  match a.op, as with
  | .load, [p] => learnLoad T tab p (a.ty.getD 0) v ks
  | .store, [p, v] =>
    let t := T.types.pointee ((a.tys.getD 0 none).getD 0)
    learnStore T tab (sure && a.tys.getD 1 none == some t) t p v (kept T tab y (norm T.types tab 8 p) (T.types.lay t).size ks)
  | .threadBlock, _ => ks
  | _, _ => []

def sureArgs (T : Tables) (y : Cfg) (a : Inst) : Bool := y.top.typed T a.args (mask T.types a.args a.tys)

theorem did_store {W : World} {T : Tables} {as : List Val} {n' : Mem} {v : Option Val} (hi : a.op = .store) (h : Did W T a as n v n') :
    n.reach (as.getD 0 (.int 0)).word (T.types.lay (T.types.pointee ((a.tys.getD 0 none).getD 0))).size true = none ∧
    n' = n.write (as.getD 0 (.int 0)).word (T.types.store (T.types.pointee ((a.tys.getD 0 none).getD 0)) (as.getD 1 (.int 0))) := by
  have key : ∀ fill, act W.toFixed T n fill .store a.ty a.tys as =
      storeAt T.types n (as.getD 0 (.int 0)).word (T.types.pointee ((a.tys.getD 0 none).getD 0)) (as.getD 1 (.int 0)) := fun _ => rfl
  cases h with
  | val e =>
    rw [hi, key] at e
    unfold storeAt at e
    split at e <;> cases e
    rename_i hr
    exact ⟨hr, rfl⟩
  | ask e =>
    rw [hi, key] at e
    unfold storeAt at e
    split at e <;> cases e

theorem did_thread {W : World} {T : Tables} {as : List Val} {n' : Mem} {v : Option Val} (hi : a.op = .threadBlock) (h : Did W T a as n v n') : n' = n := by
  cases h with
  | val e =>
    rw [hi] at e
    change (if T.selfThread then loadAt _ _ _ _ _ else _) = _ at e
    split at e
    · unfold loadAt at e; split at e <;> cases e; rfl
    · cases e; rfl
  | ask e =>
    rw [hi] at e
    change (if T.selfThread then loadAt _ _ _ _ _ else _) = _ at e
    split at e
    · unfold loadAt at e; split at e <;> cases e
    · cases e

theorem afterStep_spec {W : World} {T : Tables} {as : List Tm} {n' : Mem} {v : Option Val} {w : Tm} {sure : Bool} {rs : List Region} {tab : Tab} {M : Module} {h : Frame} {N : Nat} (ht : Fit W.toFixed T tab φ)
    (o : HalfOk W.toFixed T M N φ y.top h) (hf : h.Fine M) (hT : M.tab = T)
    (kn : ∀ k ∈ ks, k.Holds W.toFixed T tab.size φ n) (ua : Tm.uptos tab.size as = true) (uw : w.upto tab.size = true)
    (ew : w.eval W.toFixed T φ = v.getD (.int 0))
    (hs : ∀ (k : Nat) (t : Tm), y.slots[k]? = some t → t.upto tab.size = true ∧ ∃ r, rs[k]? = some r ∧ t.eval W.toFixed T φ = .addr r.base)
    (hl : Placeds y.lays rs) (hm : m.Ok) (live : ∀ r ∈ rs, r ∈ m.live) (nd : rs.Nodup)
    (ty : sure = true → Typed T a.tys (Tm.evals W.toFixed T φ as))
    (d : Did W T a (Tm.evals W.toFixed T φ as) n v n') :
    ∀ k ∈ afterStep T tab y sure a as w ks, k.Holds W.toFixed T tab.size φ n' := by
  unfold afterStep
  split
  · rename_i p hop
    obtain ⟨rfl, z, rfl, h⟩ := Did.reads hop d
    simp only [Tm.uptos, Bool.and_eq_true] at ua
    refine learnLoad_spec ht kn ua.1 uw ?_
    rw [ew]
    exact h
  · rename_i p u hop
    simp only [Tm.uptos, Bool.and_eq_true] at ua
    obtain ⟨hr, rfl⟩ := did_store hop d
    dsimp only
    simp only [Tm.evals, List.getD_cons_zero, List.getD_cons_succ] at hr ⊢
    have len := store_length T.types (T.types.pointee ((a.tys.getD 0 none).getD 0)) (u.eval W.toFixed T φ)
    have rest : ∀ k ∈ kept T tab y (norm T.types tab 8 p) (T.types.lay (T.types.pointee ((a.tys.getD 0 none).getD 0))).size ks,
        k.Holds W.toFixed T tab.size φ (n.write (p.eval W.toFixed T φ).word
          (T.types.store (T.types.pointee ((a.tys.getD 0 none).getD 0)) (u.eval W.toFixed T φ))) := by
      intro k hk
      unfold kept at hk
      obtain ⟨k, h1, rfl⟩ := List.mem_map.mp hk
      obtain ⟨k1, k2, k3⟩ := kn k h1
      split
      · rename_i h2
        refine ⟨k1, (Ir.Opt.reach_write _ _ _ _ _ _).trans k2, fun v e => ?_⟩
        obtain ⟨k4, k5⟩ := k3 v e
        refine ⟨k4, k5.write ?_⟩
        rw [len, ← (norm_spec ht 8 p).1]
        obtain ⟨c, c1, c2, c3⟩ := span_spec ht o hf hT k.place (T.types.lay k.ty).size
        obtain ⟨d, d1, d2, d3⟩ := span_spec ht o hf hT (norm T.types tab 8 p) (T.types.lay (T.types.pointee ((a.tys.getD 0 none).getD 0))).size
        rcases Bool.or_eq_true .. |>.mp h2 with h2 | h2
        · rw [beq_iff_eq] at h2
          intro i _ j hj
          rw [h2] at hj
          exact absurd hj (Nat.not_lt_zero _)
        · exact clearOf_sep hs hl hm live nd h2 c1 c2 c3 d1 d2 d3
      · exact ⟨k1, (Ir.Opt.reach_write _ _ _ _ _ _).trans k2, fun v e => by cases e⟩
    have room : Room T (n.write (p.eval W.toFixed T φ).word (T.types.store (T.types.pointee ((a.tys.getD 0 none).getD 0)) (u.eval W.toFixed T φ)))
        ((norm T.types tab 8 p).eval W.toFixed T φ).word (T.types.pointee ((a.tys.getD 0 none).getD 0)) := by
      rw [(norm_spec ht 8 p).1]
      exact (Ir.Opt.reach_write _ _ _ _ _ _).trans (reach_read hr)
    unfold learnStore
    split
    · rename_i hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := hf
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · refine ⟨(norm_spec ht 8 p).2 ua.1, room, fun v e => ?_⟩
        cases e
        refine ⟨ua.2.1, ?_⟩
        dsimp only
        rw [(norm_spec ht 8 p).1]
        refine Reads.stored_whole h3 (ty h1 1 _ _ ?_ (by simp [Tm.evals])) (by omega) (reach_read hr)
        rw [List.getD_eq_getElem?_getD] at h2
        cases e : a.tys[1]? with
        | none => rw [e] at h2; cases h2
        | some q => rw [e] at h2; exact congrArg some h2
      · exact rest k hk
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨(norm_spec ht 8 p).2 ua.1, room, fun v e => by cases e⟩
      · exact rest k hk
  · rename_i hop
    rw [did_thread hop d]
    exact kn
  · exact fun _ h => by cases h

def heavy (J : Court) (x : Sit) (a b : Inst) : Option Sit :=
  match readBoth J.forms J.A.tab x a b with
  | some p =>
    if a.site = b.site then
      if !a.op.calls && a.op != .slot && (a.op.voiced a.ty || (a.res.isNone && b.res.isNone)) then
        some ⟨p.x.stamp a.res b.res, afterStep J.A.tab (p.x.stamp a.res b.res).tab p.x (sureArgs J.A.tab p.x a) a p.as p.x.tab.free.2 x.facts⟩
      else none
    else none
  | none => none

theorem heavy_good (H : Ir.Fits J.toJudge K) (ha : x.top.code = some (.inl a)) (hb : x.out.code = some (.inl b)) {z : Sit}
    (hs : heavy J x a b = some z) (next : GoodF K z k true true) : GoodF K x (k + 2) i o := by
  intro φ f fs g n m sh kn
  refine Goal.on fun s t on => ?_
  unfold heavy at hs
  rw [← H.a] at hs
  split at hs
  · rename_i p hp
    obtain ⟨ψ, sp, ag, sz, ps, qs, pe, qe, pa, pt, po, pc, pd, p3, p4⟩ := readBoth_more H.sane sh hp
    split at hs
    · rename_i site
      split at hs
      · rename_i h
        cases hs
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        refine Goal.both H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) h2 (po ▸ h2) pa pt.symm (.inl site.symm)
          (fun m fill q as st => act_calm h1 _ _ _ _ _ _ _ _ _ _) fun v n' m' d1 d2 _ _ _ => ?_
        obtain ⟨χ, s2, ag2, sz2, u2, e2⟩ := stamp_more sp a.res b.res (v.getD (.int 0))
        have h4 : (a.res = none ∧ b.res = none) ∨ v.isSome := by
          rcases h3 with h3 | h3
          · exact .inr (did_voiced h3 d1)
          · exact .inl ⟨by simpa using h3.1, by simpa using h3.2⟩
        rw [Frame.after_put (h4.imp_left (·.1)), Frame.after_put (h4.imp_left (·.2))]
        refine next χ _ fs _ n' m' s2 ?_
        have nd : g.slots.Nodup := by
          obtain ⟨⟨_, _, _, _, _, _, h, _⟩, _, _⟩ := on; exact h.once
        have pe2 : Tm.evals K.W.toFixed K.A.tab χ p.as = inputs K.W.toFixed K.A f a := by
          rw [← Tm.evals_congr ag2 _ ps]; exact pe
        refine afterStep_spec (rs := g.slots) s2.fit (sp.top.mono ag2 sz2) (on.fineIn H.sane) rfl ((kn.mono ag sz).mono ag2 sz2) (uptos_mono sz2 _ ps) u2 e2 (fun k t e => ?_) sp.lays (on.okOut H.sane)
          (fun r hr => (on.slotsOut hr).1) nd (fun h => ?_) (by rw [pe2]; exact d2)
        · obtain ⟨c1, r, c2, c3⟩ := sp.slots k t e
          exact ⟨upto_mono sz2 _ c1, r, c2, by rw [← Tm.eval_congr ag2 _ c1]; exact c3⟩
        · rw [pe2]
          exact Arms.typed_mask sp.top (on.fineIn H.sane) rfl (pc.trans ha) h
      · cases hs
    · cases hs
  · cases hs

def light (J : Court) (x : Sit) (a b : Inst) : Option Sit :=
  match readBoth J.forms J.A.tab x a b with
  | some p =>
    if a.site = b.site then
      (settle J.rules J.depth J.A.tab p.x.tab p.x.top a p.as (p.x.top.typed J.A.tab a.args a.tys)).bind fun u =>
        (settle J.rules J.depth J.A.tab u.1 p.x.out b p.bs (p.x.out.typed J.A.tab b.args b.tys)).map fun w =>
          { p.x with tab := w.1, top := u.2, out := w.2, facts := x.facts }
    else none
  | none => none

theorem light_good (H : Ir.Fits J.toJudge K) (ha : x.top.code = some (.inl a)) (hb : x.out.code = some (.inl b)) (pu : a.op.pure = true) {z : Sit}
    (hs : light J x a b = some z) (next : GoodF K z k true true) : GoodF K x (k + 2) i o := by
  intro φ f fs g n m sh kn
  refine Goal.on fun s t on => ?_
  unfold light at hs
  rw [← H.a] at hs
  split at hs
  · rename_i p hp
    obtain ⟨ψ, sp, ag, sz, ps, qs, pe, qe, pa, pt, po, pc, pd, _, _⟩ := readBoth_more H.sane sh hp
    split at hs
    · rename_i site
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨u, hu, w, hw, rfl⟩ := hs
      have ty1 : p.x.top.typed K.A.tab a.args a.tys = true → Typed K.A.tab a.tys (inputs K.W.toFixed K.A f a) :=
        fun h => typed_inst sp.top (on.fineIn H.sane) rfl (pc.trans ha) h
      have ty2 : p.x.out.typed K.A.tab b.args b.tys = true → Typed K.A.tab b.tys (inputs K.W.toFixed K.B g b) :=
        fun h => by
          have := typed_inst (F := K.W.toFixed) sp.out (on.fineOut H.sane) H.sane.tab.symm (pd.trans hb) h
          rw [inputs, ← H.sane.tab]; exact this
      refine Goal.both H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) (Op.pure_slot pu) (Op.pure_slot (po ▸ pu)) pa pt.symm
        (.inl site.symm) (fun m fill q as st e => ?_) fun v n' m' d1 d2 _ _ _ => ?_
      · rw [act_pure pu] at e
        cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e
      · have e1 : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v ∧ n' = n := by
          cases d1 with
          | val e =>
            rw [act_pure pu] at e
            cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e; exact ⟨rfl, rfl⟩
          | ask e =>
            rw [act_pure pu] at e
            cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e
        obtain ⟨e1, rfl⟩ := e1
        have e2 : got K.W.toFixed K.A.tab b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .val v := by
          have := pa ⟨∅, [], 0⟩ (fun _ => 0)
          rw [← H.sane.tab] at this
          rw [← e1]; unfold got; rw [this]
        obtain ⟨χ, m1⟩ := settle_spec sp.fit sp.top pu ps pe ty1 e1 hu
        have s1 := sp.moveTop m1 rfl rfl
        have qe' : Tm.evals K.W.toFixed K.A.tab χ p.bs = inputs K.W.toFixed K.B g b := by
          rw [← Tm.evals_congr m1.agree _ qs]; exact qe
        obtain ⟨ω, m2⟩ := settle_spec s1.fit s1.out (po ▸ pu) (uptos_mono m1.size _ qs) qe' ty2 e2 hw
        have e3 : m' = m := by
          cases d2 with
          | val e =>
            rw [act_pure pu] at e
            cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e; rfl
          | ask e =>
            rw [act_pure pu] at e
            cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e
        rw [e3]
        exact next ω _ fs _ n' m (s1.moveOut m2 rfl) (((kn.mono ag sz).mono m1.agree m1.size).mono m2.agree m2.size)
    · cases hs
  · cases hs

end Ir.Opt.Load
