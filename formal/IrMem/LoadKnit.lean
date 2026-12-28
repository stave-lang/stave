import IrMem.LoadStep
set_option autoImplicit false

namespace Ir.Opt.Load

open Tab Duo Arms

variable {T : Types} {m : Mem} {a : Word}

def scalar (T : Types) (t : Ty) : Bool := match T.key t with
  | .int _ w => decide (w.bits / 8 ≤ (T.lay t).size)
  | .bool => decide (1 ≤ (T.lay t).size)
  | .ref _ _ | .ptr _ _ => decide (16 ≤ (T.lay t).size) || decide (8 ≤ (T.lay t).size) && (match T.key t with | .ref _ u | .ptr _ u => !T.wide u | _ => false)
  | _ => false

theorem at_near {r q : Raw} {o p s : Nat} (e : ∀ i < s, r (o + i) = q (p + i)) {j k : Nat} (h : j + k ≤ s) : r.at (o + j) k = q.at (p + j) k := by
  unfold Raw.at
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  rw [Nat.add_assoc, Nat.add_assoc]
  exact e _ (by omega)

theorem decode_near {t : Ty} (h : scalar T t = true) {r q : Raw} {o p : Nat} (e : ∀ i < (T.lay t).size, r (o + i) = q (p + i)) (n k : Nat) :
    T.decode (n + 1) t r o = T.decode (k + 1) t q p := by
  have word : ∀ j, j + 8 ≤ (T.lay t).size → r.word (o + j) = q.word (p + j) := fun j hj => by
    unfold Raw.word Raw.nat; rw [at_near e hj]
  have ptr : ∀ u, (decide (16 ≤ (T.lay t).size) || decide (8 ≤ (T.lay t).size) && !T.wide u) = true →
      (if T.wide u then Val.fat (r.word o) (r.word (o + 8)) else .addr (r.word o)) = if T.wide u then Val.fat (q.word p) (q.word (p + 8)) else .addr (q.word p) := by
    intro u h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have w0 := word 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at w0
    split
    · rename_i hw
      have : 8 + 8 ≤ (T.lay t).size := by
        rcases h with h | h
        · exact h
        · rw [h.2] at hw; cases hw
      rw [w0, word 8 this]
    · rw [w0]
  unfold scalar at h
  unfold Types.decode
  cases hk : T.key t <;> rw [hk] at h <;> dsimp only at h ⊢ <;> try cases h
  · have := at_near e (j := 0) (by simpa using h)
    rw [Nat.add_zero, Nat.add_zero] at this
    unfold Raw.nat; rw [this]
  · have := e 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one (of_decide_eq_true h))
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [this]
  · exact ptr _ h
  · exact ptr _ h

def fieldsOf (T : Types) (t : Ty) : Option (List (Ty × Nat)) := match T.key t with
  | .tuple us => some (us.zip ((T.lay t).offs.headD []))
  | .array u k => if k ≤ 16 then some ((List.range k).map fun i => (u, i * (T.lay u).size)) else none
  | .adt _ _ => match T.shape t with
    | .struct us => some (us.zip ((T.lay t).offs.headD []))
    | .enum _ => none
  | _ => none

theorem fieldsOf_spec {t : Ty} {l : List (Ty × Nat)} (h : fieldsOf T t = some l) (n : Nat) (r : Raw) (o : Nat) :
    T.decode (n + 1) t r o = .agg (l.map fun p => T.decode n p.1 r (o + p.2)) := by
  unfold fieldsOf at h
  conv => lhs; unfold Types.decode
  split at h
  · rename_i us hk; cases h; rw [hk]
  · rename_i u k hk
    split at h
    · cases h; rw [hk]; dsimp only; rw [List.map_map]; rfl
    · cases h
  · rename_i hk
    split at h
    · rename_i us hs; cases h; rw [hk]; dsimp only; rw [hs]
    · cases h
  · cases h

abbrev Slip := (Ty × Nat) × Option Tm

def fitting (T : Types) (s : Nat) : List Slip → Bool
  | [] => true
  | ((_, _), none) :: l => fitting T s l
  | ((u, d), some _) :: l => scalar T u && decide (d + (T.lay u).size ≤ s) &&
      l.all (fun q => q.2.isNone || decide (d + (T.lay u).size ≤ q.1.2) || decide (q.1.2 + (T.lay q.1.1).size ≤ d)) && fitting T s l

theorem fitting_scalar {s : Nat} : ∀ {l : List Slip}, fitting T s l = true → ∀ q ∈ l, q.2.isSome = true → scalar T q.1.1 = true
  | [], _, _, h, _ => by cases h
  | ((u, d), none) :: l, h, q, hq, hs => by
    rcases List.mem_cons.mp hq with rfl | hq
    · cases hs
    · exact fitting_scalar (l := l) h q hq hs
  | ((u, d), some w) :: l, h, q, hq, hs => by
    simp only [fitting, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1.1.1
    · exact fitting_scalar h.2 q hq hs

theorem patch {s : Nat} (e : Tm → Val) (dep : 0 < T.depth) : ∀ (l : List Slip), fitting T s l = true →
    (∀ q ∈ l, ∀ v, q.2 = some v → Reads T m (a + BitVec.ofNat 64 q.1.2) q.1.1 (e v)) →
    ∃ r, Fits m a s r ∧ ∀ q ∈ l, ∀ v, q.2 = some v → ∀ n, T.decode (n + 1) q.1.1 r q.1.2 = e v
  | [], _, _ => ⟨m.raw a (fun _ => 0), fun i _ b hb => by simp only [Mem.raw, hb, Option.getD_some], fun _ h => by cases h⟩
  | ((u, d), none) :: l, h, k => by
    obtain ⟨r, h1, h2⟩ := patch e dep l h fun q hq => k q (List.mem_cons_of_mem _ hq)
    refine ⟨r, h1, fun q hq v hv => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · cases hv
    · exact h2 q hq v hv
  | ((u, d), some w) :: l, h, k => by
    simp only [fitting, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨sc, le⟩, ap⟩, rest⟩ := h
    obtain ⟨r, h1, h2⟩ := patch e dep l rest fun q hq => k q (List.mem_cons_of_mem _ hq)
    obtain ⟨_, r1, f1, e1⟩ := k _ (List.mem_cons_self ..) w rfl
    refine ⟨fun x => if d ≤ x ∧ x < d + (T.lay u).size then r1 (x - d) else r x, fun i hi b hb => ?_, fun q hq v hv n => ?_⟩
    · dsimp only
      split
      · rename_i c
        refine f1 (i - d) (show i - d < (T.lay u).size by omega) b ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show d + (i - d) = i by omega]
        exact hb
      · exact h1 i hi b hb
    · rcases List.mem_cons.mp hq with rfl | hq
      · cases hv
        obtain ⟨j, hj⟩ : ∃ j, T.depth = j + 1 := ⟨T.depth - 1, by omega⟩
        rw [← e1]
        unfold Types.load
        rw [hj]
        refine decode_near sc (fun i hi => ?_) n j
        dsimp only at hi ⊢
        rw [ite_eq_left ⟨by omega, by omega⟩, show d + i - d = 0 + i by omega]
      · rw [← h2 q hq v hv n]
        refine decode_near (fitting_scalar rest q hq (by rw [hv]; rfl)) (fun i hi => ?_) n n
        have := List.all_eq_true.mp ap q hq
        rw [hv] at this
        simp only [Option.isNone_some, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
        rw [ite_eq_right (by omega)]

def slips (T : Types) (tab : Tab) (ks : List Know) (p : Tm) (l : List (Ty × Nat)) : List Slip := l.map fun q => (q, told ks (norm T tab 8 (.off p q.2)) q.1)

def knitted (z : Tm) : Nat → List Slip → List Tm
  | _, [] => []
  | i, q :: l => (match q.2 with | some v => v | none => .app .get none [] [z, .int i]) :: knitted z (i + 1) l

def knit (T : Tables) (tab : Tab) (ks : List Know) (p : Tm) (t : Ty) : Option (Tab × Tm) :=
  (fieldsOf T.types t).bind fun l =>
    let qs := slips T.types tab ks p l
    if decide (2 ≤ T.types.depth) && qs.any (·.2.isSome) && fitting T.types (T.types.lay t).size qs then
      let r := tab.free
      some (r.1.put (.app .make none [] (knitted r.2 0 qs)))
    else none

theorem knitted_spec {F : Fixed} {T : Tables} {φ : Nat → Val} {N : Nat} {z : Tm} {vs : List Val} (hz : z.upto N = true) (ez : z.eval F T φ = .agg vs) :
    ∀ (l : List Slip) (i : Nat), (∀ q ∈ l, ∀ v, q.2 = some v → v.upto N = true) → (∀ j q, l[j]? = some q → ∃ x, vs[i + j]? = some x ∧ ∀ v, q.2 = some v → v.eval F T φ = x) →
    Tm.uptos N (knitted z i l) = true ∧ Tm.evals F T φ (knitted z i l) = (vs.drop i).take l.length
  | [], _, _, _ => ⟨rfl, by simp [knitted, Tm.evals]⟩
  | q :: l, i, h1, h2 => by
    obtain ⟨r1, r2⟩ := knitted_spec hz ez l (i + 1) (fun p hp => h1 p (List.mem_cons_of_mem _ hp)) fun j p hp => by
      have := h2 (j + 1) p (by simpa using hp)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    obtain ⟨x, hx, ex⟩ := h2 0 q rfl
    rw [Nat.add_zero] at hx
    have cut : (vs.drop i).take (q :: l).length = x :: (vs.drop (i + 1)).take l.length := by
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hx
      rw [List.drop_eq_getElem_cons hi, List.length_cons, List.take_succ_cons, e]
    unfold knitted
    simp only [Tm.uptos, Tm.evals, r1, r2, cut, Bool.and_true]
    cases hq : q.2 with
    | some v => exact ⟨h1 q (List.mem_cons_self ..) v hq, by rw [ex v hq]⟩
    | none =>
      refine ⟨by simp only [Tm.upto, Tm.uptos, hz, Bool.and_true], ?_⟩
      rw [Tm.eval, Tm.evals, Tm.evals, Tm.evals, ez, Tm.eval, got_get hx]
      rfl

theorem knit_spec {F : Fixed} {T : Tables} {φ : Nat → Val} {tab tab' : Tab} {ks : List Know} {p w : Tm} {t : Ty} (ht : Fit F T tab φ)
    (kn : ∀ k ∈ ks, k.Holds F T tab.size φ m) (room : m.reach (p.eval F T φ).word (T.types.lay t).size false = none)
    (h : knit T tab ks p t = some (tab', w)) : ∃ v ψ, Grown F T tab φ tab' w v ψ ∧ Reads T.types m (p.eval F T φ).word t v := by
  unfold knit at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have known : ∀ q ∈ slips T.types tab ks p l, ∀ v, q.2 = some v → v.upto tab.size = true ∧
        Reads T.types m ((p.eval F T φ).word + BitVec.ofNat 64 q.1.2) q.1.1 (v.eval F T φ) := by
      intro q hq v hv
      obtain ⟨q0, _, rfl⟩ := List.mem_map.mp hq
      obtain ⟨_, _, k⟩ := kn _ (told_spec hv)
      obtain ⟨k1, k2⟩ := k v rfl
      rw [(norm_spec ht 8 _).1] at k2
      exact ⟨k1, k2⟩
    obtain ⟨r, r1, r2⟩ := patch (T := T.types) (fun v => v.eval F T φ) (by omega) _ c.2 fun q hq v hv => (known q hq v hv).2
    obtain ⟨d, hd⟩ : ∃ d, T.types.depth = d + 2 := ⟨T.types.depth - 2, by omega⟩
    have val : T.types.load t r = .agg (l.map fun q => T.types.decode (d + 1) q.1 r (0 + q.2)) := by
      unfold Types.load; rw [hd]; exact fieldsOf_spec hl (d + 1) r 0
    obtain ⟨ψ, g⟩ := free_spec ht (T.types.load t r)
    have sp := knitted_spec (vs := l.map fun q => T.types.decode (d + 1) q.1 r (0 + q.2)) g.upto (g.eval.trans val) (slips T.types tab ks p l) 0
      (fun q hq v hv => upto_mono g.size _ (known q hq v hv).1) fun j q hq => by
        have hq' := List.mem_of_getElem? hq
        unfold slips at hq
        rw [List.getElem?_map, Option.map_eq_some_iff] at hq
        obtain ⟨q0, h0, rfl⟩ := hq
        refine ⟨_, by rw [Nat.zero_add, List.getElem?_map, h0]; rfl, fun v hv => ?_⟩
        have := r2 _ hq' v hv d
        show v.eval F T ψ = T.types.decode (d + 1) q0.1 r (0 + q0.2)
        rw [Nat.zero_add]
        rw [← Tm.eval_congr g.agree v (known _ hq' v hv).1]
        exact this.symm
    obtain ⟨χ, g2⟩ := put_spec (.app .make none [] (knitted tab.free.2 0 (slips T.types tab ks p l))) g.fit sp.1
    have h := Option.some.inj h
    rw [h] at g2
    refine ⟨T.types.load t r, χ, ⟨g2.fit, g.agree.trans g2.agree g.size, Nat.le_trans g.size g2.size, g2.upto, ?_⟩, room, r, r1, rfl⟩
    rw [g2.eval, Tm.eval, sp.2, val]
    have : (List.drop 0 (l.map fun q => T.types.decode (d + 1) q.1 r (0 + q.2))).take (slips T.types tab ks p l).length =
        l.map fun q => T.types.decode (d + 1) q.1 r (0 + q.2) := by
      rw [List.drop_zero, List.take_of_length_le (by simp [slips])]
    rw [this]
    rfl
  · cases h

def loadKnit (T : Tables) (x : Sit) (a : Inst) : Option Sit :=
  match a.args with
  | [p] =>
    let r := x.top.read T x.tab p
    match knit T r.1 x.facts (norm T.types r.1 8 r.2.2) (a.ty.getD 0) with
    | some u => if narrow T.types (a.ty.getD 0) then some { x with tab := u.1, top := r.2.1.put a.res u.2 } else none
    | none => none
  | _ => none

variable {F : Fixed} {K : Duo} {J : Court} {φ : Nat → Val} {f g : Frame} {fs : List Frame} {n : Mem} {x : Sit} {k : Nat} {i o : Bool} {b : Inst}

theorem loadKnit_good (H : Ir.Fits J.toJudge K) (hc : x.top.code = some (.inl b)) (ha : b.op = .load) {z : Sit} (hs : loadKnit J.A.tab x b = some z)
    (next : GoodF K z k true o) : GoodF K x (k + 1) i o := by
  intro φ f fs g n m sh kn
  refine Goal.on fun s t on => ?_
  rw [← H.a] at hs
  unfold loadKnit at hs
  split at hs
  · rename_i p hp
    dsimp only at hs
    split at hs
    · rename_i u hu
      split at hs
      · rename_i nr
        cases hs
        obtain ⟨ψ, r⟩ := read_spec sh.fit sh.top p
        have kn' := kn.mono r.grown.agree r.grown.size
        have ne : b.op ≠ .slot := by rw [ha]; exact fun h => by cases h
        have ev : ∀ fill, act K.W.toFixed K.A.tab n fill b.op b.ty b.tys (inputs K.W.toFixed K.A f b) =
            loadAt K.A.tab.types n fill (opnd K.W.toFixed K.A.tab f.env p).word (b.ty.getD 0) := fun fill => by rw [ha, inputs, hp]; rfl
        cases hr : n.reach (opnd K.W.toFixed K.A.tab f.env p).word (K.A.tab.types.lay (b.ty.getD 0)).size false with
        | some w => exact Goal.wrongIn (fill := fun _ => 0) (w := w) (sh.top.code.trans hc) ne (by rw [ev]; exact load_wrong hr)
        | none =>
          have e0 := (norm_spec r.grown.fit 8 _).1.trans (congrArg Val.word r.grown.eval)
          obtain ⟨v, χ, gr, h3⟩ := knit_spec r.grown.fit kn' (by rw [e0]; exact Mem.reach_less on.less hr) hu
          rw [e0] at h3
          obtain ⟨fill, hl⟩ := (h3.less on.less hr).give (narrow_spec nr)
          refine Goal.skipIn (fill := fill) (sh.top.code.trans hc) ne (v := some v) (by rw [ev]; exact hl) ?_
          rw [Frame.after_put (.inr rfl)]
          have kn2 := kn'.mono gr.agree gr.size
          refine next χ _ fs g n m (sh.moveTop (f' := f.put b.res v) (ψ := χ)
            ⟨gr.fit, r.grown.agree.trans gr.agree r.grown.size, Nat.le_trans r.grown.size gr.size, (r.half.mono gr.agree gr.size).put b.res gr.upto gr.eval, ?_, ?_⟩
            (f.put_slots _ _) (f.put_dest _ _)) kn2
          · rw [Half.put_pick, r.same]
          · rw [Half.put_dest, r.same]
      · cases hs
    · cases hs
  · cases hs

end Ir.Opt.Load
