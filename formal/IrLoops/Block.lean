import IrLoops.Steps
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

section
variable {F : Fixed} {T : Tables} {M : Module} {tab : Tab} {φ ψ : Nat → Val} {h : Half} {f : Frame}

def aim (T : Tables) (tab : Tab) (p j : Tm) (s : Nat) : Option Addr :=
  seat (spot T tab 8 p) (flat T tab 8 p) (lin T tab 4 j) s

theorem aim_word (hf : Fit F T tab φ) {p j : Tm} {s : Nat} {r : Addr} (h : aim T tab p j s = some r) (h0 : 0 ≤ (j.eval F T φ).toInt) (l : Nat) :
    offset (p.eval F T φ).word ((j.eval F T φ).toInt.toNat + l) s = r.word F T φ + BitVec.ofNat 64 (l * s) := by
  unfold aim at h
  rw [seat_word h ((spot_spec hf 8 p).trans (flat_spec hf 8 p).symm) (lin_spec hf 4 j).word, spot_spec hf 8 p]
  unfold offset
  generalize hz : (j.eval F T φ).toInt = z at h0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.toNat_natCast, Nat.add_mul, BitVec.ofNat_add, ← BitVec.add_assoc, ← Int.natCast_mul, BitVec.ofInt_natCast]

structure Cut where
  elem : Ty
  lanes : Nat
  size : Nat

def cutOf (T : Types) (t : Ty) : Option Cut :=
  match T.key t with
  | .vec u n => let s := (T.lay u).size
    if whole T u && (T.lay t).size == n * s && decide (n * s < 4294967296) then some ⟨u, n, s⟩ else none
  | _ => none

structure CutOk (T : Types) (t : Ty) (c : Cut) : Prop where
  key : T.key t = .vec c.elem c.lanes
  whole : whole T c.elem = true
  size : (T.lay c.elem).size = c.size
  all : (T.lay t).size = c.lanes * c.size
  small : c.lanes * c.size < 4294967296

theorem cutOf_ok {T : Types} {t : Ty} {c : Cut} (h : cutOf T t = some c) : CutOk T t c := by
  unfold cutOf at h
  split at h
  · rename_i u n hk
    dsimp only at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact ⟨hk, hc.1.1, rfl, hc.1.2, hc.2⟩
    · cases h
  · cases h

def natural (T : Types) (t : Ty) : Bool := match T.key t with | .int false _ => true | _ => false

theorem natural_le {T : Types} {t : Ty} {v : Val} (h : natural T t = true) (k : T.ok t v) : 0 ≤ v.toInt := by
  unfold natural at h
  split at h
  · rename_i w hk
    obtain ⟨z, rfl, hz⟩ := ok_int k hk
    unfold IT.fits IT.lo at hz
    simp at hz
    exact hz.1
  · cases h

theorem store_act {m : Mem} {fill : Raw} {ty : Option Ty} {u0 u1 : Option Ty} {tv : Ty} {a i v : Val} {c : Cut} (hc : CutOk T.types tv c) :
    act F T m fill (.vecMem .store) ty [u0, u1, some tv] [a, i, v] =
      match storeLanes m c.size ((List.range' 0 c.lanes).map fun k => (some (offset a.word (i.toInt.toNat + k) c.size), v.lane c.size k)) with
      | .ok m => .val none m
      | .error e => .wrong e := by
  rw [act_vecMem]
  have e : vecPlan T.types .store ty [u0, u1, some tv] [a, i, v] =
      some ⟨tv, c.size, (List.range c.lanes).map fun k => some (offset a.word (i.toInt.toNat + k) c.size)⟩ := by
    simp only [vecPlan, VecMem.loads, VecMem.aligned, VecMem.tests, Types.lanes, List.getD_cons_zero, List.getD_cons_succ, Option.getD_some,
      Bool.false_eq_true, ite_false, Bool.false_and, hc.key, hc.size, List.map_map]
    rfl
  unfold vecMem
  rw [e]
  simp only [VecMem.loads, Bool.false_eq_true, ite_false, runStore, List.getD_cons_zero, List.getD_cons_succ, zip_range]
  split <;> rename_i h <;> rw [h]

theorem load_act {m : Mem} {fill : Raw} {tys : List (Option Ty)} {t : Ty} {a i : Val} {c : Cut} (hc : CutOk T.types t c) :
    act F T m fill (.vecMem .load) (some t) tys [a, i] =
      match loadLanes m fill c.size 0 ((List.range' 0 c.lanes).map fun k => some (offset a.word (i.toInt.toNat + k) c.size)) with
      | .ok bs => .val (some (T.types.load t fun i => bs.getD i 0)) m
      | .error e => .wrong e := by
  rw [act_vecMem]
  have e : vecPlan T.types .load (some t) tys [a, i] =
      some ⟨t, c.size, (List.range' 0 c.lanes).map fun k => some (offset a.word (i.toInt.toNat + k) c.size)⟩ := by
    simp only [vecPlan, VecMem.loads, VecMem.aligned, VecMem.tests, Types.lanes, List.getD_cons_zero, List.getD_cons_succ, Option.getD_some,
      Bool.false_eq_true, ite_false, ite_true, Bool.false_and, hc.key, hc.size, List.map_map, List.range_eq_range']
    rfl
  unfold vecMem
  rw [e]
  simp only [VecMem.loads, ite_true, runLoad]
  split <;> rename_i h <;> rw [h]

structure Aims where
  tab : Tab
  out : Half
  to : Addr
  idx : Tm
  val : Tm
  vec : Ty
  cut : Cut

def firm (T : Tables) (tab : Tab) (j : Tm) : Tm := if (lin T tab 4 j).1 = .int 0 then .int 0 else j

def least (T : Tables) (tab : Tab) (h : Half) (b : Inst) (k : Option Tm) (j : Tm) (t : Ty) : Bool :=
  match k with
  | some i => i == j || (lin T tab 4 j).1 == i || (lin T tab 4 j).1 == .int 0
  | none => h.typed T b.args b.tys && natural T.types t

def aims (T : Tables) (tab : Tab) (h : Half) (b : Inst) (k : Option Tm) : Option Aims :=
  if b.op = .vecMem .store ∧ b.res = none then
    let r := h.reads T tab b.args
    match r.2.2, b.tys with
    | [p, j, v], [_, some tj, some tv] => match cutOf T.types tv with
      | some c => match aim T r.1 p j c.size with
        | some s => if least T r.1 h b k j tj && s.upto r.1.size then some ⟨r.1, r.2.1, s, firm T r.1 j, v, tv, c⟩ else none
        | none => none
      | none => none
    | _, _ => none
  else none

structure Aimed (F : Fixed) (T : Tables) (M : Module) (tab : Tab) (φ : Nat → Val) (h : Half) (f : Frame) (b : Inst) (a : Aims)
    (ψ : Nat → Val) : Prop where
  moved : Moved F T M tab φ h a.tab (Half.on a.out) (f.after b.res none) ψ
  up : a.to.upto a.tab.size = true
  idxUp : a.idx.upto a.tab.size = true
  idxIs : 0 ≤ (a.idx.eval F T ψ).toInt
  valUp : a.val.upto a.tab.size = true
  cut : CutOk T.types a.vec a.cut
  slot : b.op ≠ .slot
  act : ∀ m fill, act F T m fill b.op b.ty b.tys (b.args.map (opnd F T f.env)) =
    match storeLanes m a.cut.size ((List.range' 0 a.cut.lanes).map fun k =>
      (some (a.to.word F T ψ + BitVec.ofNat 64 (k * a.cut.size)), (a.val.eval F T ψ).lane a.cut.size k)) with
    | .ok m => .val none m
    | .error e => .wrong e

theorem aims_spec (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f) (hT : M.tab = T) {b : Inst} {k : Option Tm}
    (hf : k = none → f.Fine M) (hk : ∀ i, k = some i → i.upto tab.size = true ∧ 0 ≤ (i.eval F T φ).toInt)
    (hc : h.code = some (.inl b)) {a : Aims} (ha : aims T tab h b k = some a) : ∃ ψ, Aimed F T M tab φ h f b a ψ := by
  unfold aims at ha
  split at ha
  · rename_i hop
    obtain ⟨op, res⟩ := hop
    dsimp only at ha
    obtain ⟨ψ, r⟩ := reads_spec b.args ht o
    split at ha
    · rename_i p j v u0 tj tv hr htys
      split at ha
      · rename_i c hcut
        split at ha
        · rename_i s hs
          split at ha
          · rename_i hl
            cases ha
            rw [Bool.and_eq_true] at hl
            obtain ⟨k1, k3⟩ := hl
            have ev := r.grown.evals
            have up := r.grown.uptos
            rw [hr] at ev up
            simp only [Tm.uptos, Bool.and_eq_true] at up
            have h0 : 0 ≤ (j.eval F T ψ).toInt := by
              unfold least at k1
              split at k1
              · rename_i i
                obtain ⟨h1, h2⟩ := hk i rfl
                rw [Tm.eval_congr r.grown.agree i h1] at h2
                rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at k1
                rcases k1 with (k1 | k1) | k1
                · rw [← k1]; exact h2
                · exact ((lin_spec r.grown.fit 4 j).le (by rw [k1]; exact h2)).1
                · exact ((lin_spec r.grown.fit 4 j).le (by rw [k1]; exact Int.le_refl _)).1
              · rw [Bool.and_eq_true] at k1
                have ty := typed_inst o (hf rfl) hT hc k1.1
                rw [← ev, htys] at ty
                exact natural_le k1.2 (ty 1 tj (j.eval F T ψ) rfl rfl)
            have cut := cutOf_ok hcut
            refine ⟨ψ, ⟨⟨r.grown.fit, r.grown.agree, r.grown.size, ?_, ?_, ?_⟩, k3, ?_, ?_, up.2.2.1, cut, (by rw [op]; intro h; cases h), fun m fill => ?_⟩⟩
            · rw [res]; exact r.half.go _ _ (by simp only [Frame.after, Env.set, r.half.blk, r.half.pos])
            · show (Half.on _).pick = _; unfold Half.on; rw [r.same]
            · show (Half.on _).dest = _; unfold Half.on; rw [r.same]
            · show (firm T _ j).upto _ = true
              unfold firm; split
              · rfl
              · exact up.2.1
            · show 0 ≤ ((firm T _ j).eval F T ψ).toInt
              unfold firm; split
              · exact Int.le_refl _
              · exact h0
            · rw [op, htys, ← ev]
              simp only [Tm.evals]
              rw [store_act cut]
              simp only [aim_word r.grown.fit hs h0]
          · cases ha
        · cases ha
      · cases ha
    · cases ha
  · cases ha

def splatted (tab : Tab) (v : Tm) (t : Ty) : Option Tm :=
  match v with
  | .name k => match tab.nodes[k]? with
    | some (.app (.lane .vecSplat) (some u) _ [e]) => if u = t then some e else none
    | _ => none
  | _ => none

theorem splatted_spec (ht : Fit F T tab φ) (law : F.Splat T.types) {v e : Tm} {t : Ty} {c : Cut} (hc : CutOk T.types t c)
    (hs : splatted tab v t = some e) : e.upto tab.size = true ∧ (T.types.ok c.elem (e.eval F T φ) → ∀ i < c.lanes,
      T.types.store c.elem (e.eval F T φ) = fit c.size (cells ((v.eval F T φ).lane c.size i))) := by
  unfold splatted at hs
  split at hs
  · rename_i k
    split at hs
    · rename_i u tys e' hn
      split at hs
      · rename_i hu
        cases hs
        subst hu
        have bd := ht.bound k _ hn
        simp only [Tm.upto, Tm.uptos, Bool.and_true] at bd
        have ks : k < tab.size := (Array.getElem?_eq_some_iff.mp hn).1
        refine ⟨upto_mono ks _ bd, fun ok i hi => ?_⟩
        have ev := ht.node k _ hn
        have e1 : ∃ ks, (Tm.app (.lane .vecSplat) (some u) tys [e]).eval F T φ = T.types.load u (F.pure (.lane .vecSplat) ks [e.eval F T φ]) := ⟨_, rfl⟩
        obtain ⟨ks, e1⟩ := e1
        have := law u c.elem c.lanes ks (e.eval F T φ) hc.key (by rw [hc.all, hc.size]) hc.whole ok i hi
        rw [hc.size] at this
        rw [← this]
        show _ = fit c.size (cells ((φ k).lane c.size i))
        rw [← ev, e1]
      · cases hs
    · cases hs
  · cases hs

theorem word_nat (v : Val) : v.toInt % 18446744073709551616 = v.word.toNat := by
  have big : ∀ a : Word, (a.toNat : Int) % 18446744073709551616 = a.toNat := fun a => by have := a.isLt; omega
  cases v <;> first | exact big _ | skip
  all_goals
    simp only [Val.word, BitVec.toNat_ofInt]
    omega

def root (T : Tables) (tab : Tab) (p : Tm) : Option Tm :=
  match p with
  | .name k => match tab.nodes[k]? with
    | some (.app (.cast .exact) ty tys [b]) => if T.types.plain (.cast .exact) ty tys && wide T.types ty then some b else none
    | _ => none
  | _ => none

theorem root_spec (ht : Fit F T tab φ) {p b : Tm} (h : root T tab p = some b) : (p.eval F T φ).toInt = (b.eval F T φ).word.toNat := by
  unfold root at h
  split at h
  · rename_i k
    split at h
    · rename_i ty tys b hn
      split at h
      · rename_i hc
        cases h
        rw [Bool.and_eq_true] at hc
        obtain ⟨w, hk, hb⟩ := wide_key hc.2
        rw [← word_nat]
        have ev := ht.node k _ hn
        simp only [Tm.eval, got_plain hc.1 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero] at ev
        show (φ k).toInt = _
        rw [← ev]
        unfold Cast.run
        simp only [hk, Key.isInt, ite_true, Key.val, Key.it, hb, wrap_wide, int_int]
      · cases h
    · cases h
  · cases h

theorem shift {a b c d p q r s : Word} (h : p + s = q + r) : a + c + p - (b + d + q) = a + c + r - (b + d + s) := by grind

theorem shift2 {a b c d p q r s : Word} (h : p + s = q + r) : a + c + p - (b + c + q) = a + d + r - (b + d + s) := by grind

theorem shift0 (a c p q : Word) : a + c + p - (a + c + q) = p - q := by grind

def Addr.alike (a b : Addr) : Bool := a.idx == b.idx && a.step == b.step

theorem Addr.alike_turn {a b : Addr} (h : a.alike b = true) : a.turn F T φ = b.turn F T φ := by
  unfold Addr.alike at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold Addr.turn; rw [h.1, h.2]

def between (a b p q : Addr) : Bool :=
  a.base == p.base && b.base == q.base && a.off + q.off == b.off + p.off && (a.alike p && b.alike q || a.alike b && p.alike q)

theorem between_word {a b p q : Addr} (h : between a b p q = true) : a.word F T φ - b.word F T φ = p.word F T φ - q.word F T φ := by
  unfold between at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e : BitVec.ofNat 64 a.off + BitVec.ofNat 64 q.off = BitVec.ofNat 64 b.off + BitVec.ofNat 64 p.off := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, h3]
  unfold Addr.word
  rw [h1, h2]
  rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [Addr.alike_turn h4, Addr.alike_turn h5]; exact shift e
  · rw [Addr.alike_turn h4, Addr.alike_turn h5]; exact shift2 e

def reads (T : Tables) (tab : Tab) (t : Tm) : List Addr := [spot T tab 8 t, flat T tab 8 t]

theorem reads_word (ht : Fit F T tab φ) {t : Tm} {a : Addr} (h : a ∈ reads T tab t) : a.word F T φ = (t.eval F T φ).word := by
  unfold reads at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · rw [h]; exact spot_spec ht 8 t
  · rw [h]; exact flat_spec ht 8 t

def gaps (T : Tables) (tab : Tab) (a b : Addr) (n : Nat) (t : Tm) : Bool :=
  match t with
  | .app (.total .ge) ty tys [.name x, .int c] => asks T.types .ge ty tys && decide ((n : Int) ≤ c) && match tab.nodes[x]? with
    | some (.app (.total .subWrap) ty tys [p, q]) => T.types.plain (.total .subWrap) ty tys && wide T.types ty &&
      match root T tab p, root T tab q with
      | some p, some q => (reads T tab p).any fun p => (reads T tab q).any fun q => between a b p q
      | _, _ => false
    | _ => false
  | _ => false

def parted (T : Tables) (tab : Tab) (a b : Addr) (n : Nat) : Bool :=
  fact tab (gaps T tab a b n) || a.alike b && (
    a.base == b.base && (a.off == b.off || decide (b.off + n ≤ a.off ∧ a.off < 18446744073709551616) ||
      decide (a.off < b.off ∧ b.off + n ≤ 18446744073709551616 + a.off)))

theorem parted_spec (ht : Fit F T tab φ) {a b : Addr} {n : Nat} (h : parted T tab a b n = true) :
    (a.word F T φ - b.word F T φ).toNat = 0 ∨ n ≤ (a.word F T φ - b.word F T φ).toNat := by
  unfold parted at h
  rw [Bool.or_eq_true] at h
  rcases h with h3 | h3
  · obtain ⟨t, h4, h5⟩ := fact_spec ht h3
    unfold gaps at h4
    split at h4
    · rename_i ty tys x c
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨⟨h4, h6⟩, h7⟩ := h4
      have ge := ((less_true h4).2.2 rfl).mp h5
      split at h7
      · rename_i ty' tys' p q hn
        simp only [Bool.and_eq_true] at h7
        obtain ⟨⟨h7, h8⟩, h9⟩ := h7
        split at h9
        · rename_i p' q' hp hq
          simp only [List.any_eq_true] at h9
          obtain ⟨a1, m1, a2, m2, h9⟩ := h9
          have rp := root_spec ht hp
          have rq := root_spec ht hq
          obtain ⟨w, hk, hb⟩ := wide_key h8
          have ev := ht.node x _ hn
          simp only [Tm.eval, got_plain h7 rfl, runScalar, Total.run, hk, Key.it, hb, Total.int, wrap_wide, Key.val, Got.out, Tm.evals,
            List.getD_cons_zero, List.getD_cons_succ, rp, rq] at ev
          simp only [Tm.eval, ← ev, int_int] at ge
          right
          rw [between_word h9, reads_word ht m1, reads_word ht m2, BitVec.toNat_sub]
          have l1 := (p'.eval F T φ).word.isLt
          have l2 := (q'.eval F T φ).word.isLt
          omega
        · cases h9
      · cases h7
    · cases h4
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    obtain ⟨h1, h3, h4⟩ := h3
    have e1 : a.word F T φ - b.word F T φ = BitVec.ofNat 64 a.off - BitVec.ofNat 64 b.off := by
      simp only [Addr.word, Addr.alike_turn h1, h3]
      exact shift0 _ _ _ _
    rw [e1, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end

end Ir.Loops
