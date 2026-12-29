import IrLoops.Cover
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

def fills : Bool := false

def fillOut (T : Tables) (x : Cfg) (b : Inst) (c : Nat) : Option (Job × Lap) :=
  match aims T x.tab x.out b none with
  | some a => match splatted a.tab a.val a.vec with
    | some e =>
      let r := more T a c a.tab (Half.on a.out) a.cut.lanes
      if r.1.length ≤ c then
        some (⟨a.to, none, a.idx, a.cut.elem, a.cut.size, r.2.2.2⟩, { x := x.withOut (r.2.1, r.2.2.1), val := some e })
      else none
    | none => none
  | none => none

def copyOut (T : Tables) (x : Cfg) (b : Inst) : Option (Job × Lap) :=
  let r := x.out.reads T x.tab b.args
  match r.2.2, b.res, b.ty, b.tys with
  | [p, j], some v, some t, [_, some tj] =>
    let z := r.1.free
    let h := Half.give r.2.1 v z.2
    match h.code, cutOf T.types t with
    | some (.inl d), some c => match aims T z.1 h d (some j), aim T r.1 p j c.size with
      | some a, some s =>
        if b.op == .vecMem .load && x.out.typed T b.args b.tys && natural T.types tj && a.val == z.2 && a.vec == t && s.upto r.1.size &&
            parted T a.tab a.to s (c.lanes * c.size) then
          some (⟨a.to, some s, a.idx, a.cut.elem, a.cut.size, a.cut.lanes⟩, { x := x.withOut (a.tab, Half.on a.out) })
        else none
      | _, _ => none
    | _, _ => none
  | _, _, _, _ => none

def blockOut (T : Tables) (x : Cfg) (b : Inst) (c : Nat) : Option (Job × Lap) :=
  if b.op = .vecMem .store then if fills then fillOut T x b c else none else copyOut T x b

def block (J : Court) (x : Cfg) (c : Nat) (b : Inst) : Option Cfg :=
  match blockOut J.A.tab x b c with
  | some r => match many (lapTop J r.1) (c + 1) r.2 with
    | some s => if s.at_ = r.1.lanes then some s.x else none
    | none => none
  | none => none

variable {J : Court} {K : Duo} {x : Cfg} {φ : Nat → Val} {f g : Frame} {fs ss ts : List Frame} {n m : Mem} {k : Nat} {i o : Bool}

theorem Work.laid_all {w : Work K} {a : Word} {s : Nat} {bs : Nat → List UInt8} (h1 : w.to = a) (h2 : w.q.size = s)
    (h3 : w.cs = fun l => fit s (cells (bs l))) (c : Nat) :
    w.laid c = Loops.laid (fun k => a + BitVec.ofNat 64 (k * s)) (fun k => fit s (cells (bs k))) w.m c := by
  unfold Work.laid
  rw [h3, ← h1, ← h2]; rfl

theorem land (H : K.Sane) {w : Work K} {b : Inst} {a : Aims} {χ : Nat → Val} {e : Lap} {tab : Tab} {h : Half}
    (hb : K.B.code g = some (.inl b)) (A : Aimed K.W.toFixed K.A.tab K.B tab φ h g b a χ)
    (wl : w.q.lanes = a.cut.lanes) (wz : w.q.size = a.cut.size) (wt : w.to = a.to.word K.W.toFixed K.A.tab χ)
    (wc : w.cs = fun l => fit a.cut.size (cells ((a.val.eval K.W.toFixed K.A.tab χ).lane a.cut.size l))) (wg : w.g = g.after b.res none)
    (hr : K.Rest (w.f0 :: w.fs) g w.n0 w.m w.ss ts) (h7 : Reached K.W K.B ⟨g :: ts, w.m⟩)
    (main : WrongBy K.W K.A ⟨w.f0 :: w.fs ++ w.ss, w.n0⟩ [] ∨
      ∃ ψ f' n', Plus K.W K.A ⟨w.f0 :: w.fs ++ w.ss, w.n0⟩ ⟨f' :: w.fs ++ w.ss, n'⟩ ∧ w.Held e ψ f' n')
    (he : e.at_ = w.q.lanes) (next : Good K e.x k i true) :
    Walk K.W K.A K.B K.Cut (k + 1 + 1 + 1) i o ⟨w.f0 :: w.fs ++ w.ss, w.n0⟩ ⟨g :: ts, w.m⟩ := by
  have hO := fun c => step_act (F := K.W.toFixed) (c := c) (ss := ts) (n := w.m) hb A.slot
  rw [← H.tab] at hO
  simp only [A.act] at hO
  have less := hr.less
  rcases store_row (to := fun k => a.to.word K.W.toFixed K.A.tab χ + BitVec.ofNat 64 (k * a.cut.size))
      (bs := fun k => (a.val.eval K.W.toFixed K.A.tab χ).lane a.cut.size k) (m := w.m) (w := a.cut.size) a.cut.lanes 0 with ⟨_, h2⟩ | ⟨⟨l, _, h1, h2⟩, er, h3⟩
  · simp only [Loops.laid] at h2
    simp only [h2, Nat.zero_add] at hO
    refine .inr (.inr (.inr ⟨fun {c t'} e' => ?_, fun {c _} e' => ?_, fun {c _ _ _} e' => ?_⟩))
    · have st := e'
      rw [hO c] at e'
      cases e'
      rcases main with hw | ⟨ψ, f', n', plus, hd⟩
      · exact .inr (.inl hw)
      · refine .inr (.inr (.inl ⟨_, plus, ?_⟩))
        have hl := hd.less
        rw [he, wl, Work.laid_all wt wz wc] at hl
        have h7' := h7.step (.silent st)
        have sh := hd.shows
        rw [wg] at sh
        refine (next ψ f' w.fs _ n' _ sh _ _ ⟨?_, hd.come, h7'⟩).mono (fun _ => rfl) (fun _ => rfl) (Nat.lt_succ_self k)
        obtain ⟨_, n0, m0, d, r2, r3, r4, r5⟩ := hr
        refine ⟨hl, n0, m0, d, (bottom_same hd.dest).trans r2, ?_, r4.same (.of_live (laid_live _ _ _ _)), r5⟩
        rw [slotsOf_cons, hd.slots, ← slotsOf_cons]
        exact r3.same (.of_live hd.live)
    · rw [hO c] at e'; cases e'
    · rw [hO c] at e'; cases e'
  · simp only [Loops.laid] at h3
    simp only [h3] at hO
    refine .inr (.inr (.inr ⟨fun {c t'} e' => ?_, fun {c _} e' => ?_, fun {c _ _ _} e' => ?_⟩))
    · rw [hO c] at e'; cases e'
    · rcases main with hw | ⟨ψ, f', n', plus, hd⟩
      · exact .inr hw
      · have := hd.wrote l (by rw [he, wl]; omega)
        unfold Work.lane at this
        rw [wt, wz] at this
        exact absurd (Mem.reach_less less this) h2
    · rw [hO c] at e'; cases e'

theorem fill_good (H : Fair J K) (law : K.W.toFixed.Splat K.A.tab.types) {b : Inst} (hc : x.out.code = some (.inl b)) {q : Job} {s e : Lap} {c : Nat}
    (hb : fillOut J.A.tab x b c = some (q, s)) (hl : many (lapTop J q) (c + 1) s = some e) (he : e.at_ = q.lanes)
    (next : Good K e.x k i true) : Good K x (k + c + 4) i o := by
  intro φ f fs g n m sh
  rintro s0 t0 @⟨ss, ts, hr, h6, h7⟩
  have fineB := (H.sane.fineB.at h7).2 g rfl
  unfold fillOut at hb
  rw [← H.a] at hb
  split at hb
  · rename_i a ha
    split at hb
    · rename_i u hu
      dsimp only at hb
      split at hb
      · rename_i short
        cases hb
        obtain ⟨ψ, A⟩ := aims_spec sh.fit sh.out H.sane.tab.symm (fun _ => fineB) (fun _ h => by cases h) hc ha
        obtain ⟨eu, es⟩ := splatted_spec A.moved.fit law A.cut hu
        obtain ⟨χ, g', m2, row, tight⟩ := more_spec H.sane.tab.symm A.cut c a.tab ψ (Half.on a.out) _ a.cut.lanes A.moved.fit A.moved.half
          A.up A.idxUp A.valUp rfl rfl A.idxIs
        generalize more K.A.tab a c a.tab (Half.on a.out) a.cut.lanes = r at m2 row tight hl he short
        have ag := m2.agree
        have sz := m2.size
        have full : Row K.W.toFixed K.A.tab K.B (a.to.word K.W.toFixed K.A.tab ψ) (a.val.eval K.W.toFixed K.A.tab ψ) a.cut.size a.cut.lanes g
            (0 :: r.1) g' :=
          .cons (sh.out.code.trans hc) A.slot (fun m fill => by simp only [A.act m fill, Nat.zero_add]; split <;> (rename_i h; rw [h])) row
        refine (row_walk (m := m) (k := k + 1) (N := r.2.2.2) H.sane ?_ full (e := 0)
          (fun _ => fit a.cut.size (cells ((a.val.eval K.W.toFixed K.A.tab ψ).lane a.cut.size 0)))
          ⟨Nat.le_refl _, Nat.zero_le _, by rw [Nat.zero_add]; exact tight⟩ (fun _ => fit_length _ _) (fun i h => absurd h (Nat.not_lt_zero i))
          (Mem.Less.refl _) rfl h7 (.inr (by simp))).mono id id (by simp only [List.length_cons]; omega)
        intro cs hcs
        let w : Work K := ⟨⟨a.to, none, a.idx, a.cut.elem, a.cut.size, r.2.2.2⟩, ss, fs, g', f, m, n,
          a.to.word K.W.toFixed K.A.tab ψ, 0, fun _ => 0, cs⟩
        have ok : w.Ok := ⟨A.cut.whole, A.cut.size, fun h => by cases h⟩
        have held : w.Held { x := x.withOut (r.2.1, r.2.2.1), val := some u } χ f n := {
          shows := sh.moveOut (A.moved.trans m2) (row_slots full).1, less := hr.less, live := rfl, come := h6
          toUp := Addr.upto_mono sz A.up, toIs := (Addr.congr ag A.up).symm
          srcUp := fun p h => by cases h
          srcIs := fun p h => by cases h
          idxUp := Tab.upto_mono sz _ A.idxUp, idxIs := by rw [← Tm.eval_congr ag _ A.idxUp]; exact A.idxIs
          valUp := fun v h => by cases h; exact Tab.upto_mono sz _ eu
          valIs := fun v h k l _ hl _ => by
            cases h
            obtain ⟨j, hj, e⟩ := hcs l hl
            rw [← Tm.eval_congr ag _ eu] at k ⊢
            exact (es k j hj).trans e.symm
          valRead := fun _ _ h => by cases h
          wrote := fun l h => absurd h (Nat.not_lt_zero l)
          read := fun h => by cases h
          slots := rfl, dest := rfl }
        rcases held.done H ok hl with hw | ⟨ψ', f', n', plus, hd⟩
        · exact .inl hw
        · refine .inr ⟨fun l hl' => ?_, _, plus, fun m2 less live come => ?_⟩
          · have := hd.wrote l (by rw [he]; exact hl')
            exact Mem.reach_less hr.less this
          · have hl2 := hd.less
            rw [he] at hl2
            refine (next ψ' f' fs _ n' _ hd.shows _ _ ⟨?_, hd.come, come⟩).mono (fun _ => rfl) (fun _ => rfl) (Nat.lt_succ_self k)
            obtain ⟨_, n0, m0, d, r2, r3, r4, r5⟩ := hr
            refine ⟨Mem.Less.trans hl2 less, n0, m0, d, (bottom_same hd.dest).trans r2, ?_, ?_, (row_slots full).2.symm ▸ r5⟩
            · rw [slotsOf_cons, hd.slots, ← slotsOf_cons]
              exact r3.same (.of_live hd.live)
            · have : g'.slots = g.slots := (row_slots full).1
              rw [this]
              exact r4.same (.of_live live)
      · cases hb
    · cases hb
  · cases hb

theorem moved_apart {a b : Word} {p q : Nat} (h : a + BitVec.ofNat 64 p = b + BitVec.ofNat 64 q) (l : q ≤ p) :
    b - a = BitVec.ofNat 64 (p - q) := by
  have e : BitVec.ofNat 64 p = BitVec.ofNat 64 (p - q) + BitVec.ofNat 64 q := by rw [← BitVec.ofNat_add, Nat.sub_add_cancel l]
  rw [e] at h
  generalize BitVec.ofNat 64 (p - q) = u at *
  generalize BitVec.ofNat 64 q = v at *
  grind

theorem clash {a b : Word} {p q n : Nat} (h : a + BitVec.ofNat 64 p = b + BitVec.ofNat 64 q) (l : q < p) (r : p < n) (s : n < 4294967296)
    (k : (b - a).toNat = 0 ∨ n ≤ (b - a).toNat) : False := by
  rw [moved_apart h (Nat.le_of_lt l), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at k
  omega

theorem copy_start (H : Fair J K) {b d : Inst} {a : Aims} {v : Vid} {j : Tm} {tab : Tab} {h : Half} {R : Raw} {t : Ty} {ψ : Nat → Val} {c : Nat} {e : Lap} {s : Addr} {cut : Cut}
    (sh : Shows K x φ f fs g) (hr : K.Rest (f :: fs) g n m ss ts) (h6 : Reached K.W K.A ⟨f :: fs ++ ss, n⟩) (res : b.res = some v)
    (mv : Moved K.W.toFixed K.A.tab K.B x.tab φ x.out tab h g ψ) (up : j.upto tab.size = true) (h0 : 0 ≤ (j.eval K.W.toFixed K.A.tab ψ).toInt)
    (code : (Half.give h v tab.free.2).code = some (.inl d)) (ct : CutOk K.A.tab.types t cut)
    (ha : aims K.A.tab tab.free.1 (Half.give h v tab.free.2) d (some j) = some a) (e1 : a.val = tab.free.2) (e2 : a.vec = t)
    (su : s.upto tab.size = true) (sep : parted K.A.tab a.tab a.to s (cut.lanes * cut.size) = true)
    (from_ : ∀ l < cut.lanes, ∀ y < cut.size, ∀ z, m.byte (s.word K.W.toFixed K.A.tab ψ + BitVec.ofNat 64 (l * cut.size) + BitVec.ofNat 64 y) = some z →
      R (l * cut.size + y) = z)
    (hl : many (lapTop J ⟨a.to, some s, a.idx, a.cut.elem, a.cut.size, a.cut.lanes⟩) (c + 1) { x := x.withOut (a.tab, Half.on a.out) } = some e) :
    a.cut.lanes = cut.lanes ∧ a.cut.size = cut.size ∧ ∃ χ1 χ, Aimed K.W.toFixed K.A.tab K.B tab.free.1 χ1 (Half.give h v tab.free.2) (g.after b.res (some (K.A.tab.types.load t R))) d a χ ∧
      K.B.code (g.after b.res (some (K.A.tab.types.load t R))) = some (.inl d) ∧
      ∃ w : Work K, w.q = ⟨a.to, some s, a.idx, a.cut.elem, a.cut.size, a.cut.lanes⟩ ∧ w.ss = ss ∧ w.fs = fs ∧
        w.g = (g.after b.res (some (K.A.tab.types.load t R))).after d.res none ∧ w.f0 = f ∧ w.m = m ∧ w.n0 = n ∧
        w.to = a.to.word K.W.toFixed K.A.tab χ ∧ w.src = s.word K.W.toFixed K.A.tab ψ ∧
        (w.cs = fun l => fit a.cut.size (cells ((a.val.eval K.W.toFixed K.A.tab χ).lane a.cut.size l))) ∧
        (WrongBy K.W K.A ⟨f :: fs ++ ss, n⟩ [] ∨ ∃ ψ' f' n', Plus K.W K.A ⟨f :: fs ++ ss, n⟩ ⟨f' :: fs ++ ss, n'⟩ ∧ w.Held e ψ' f' n') := by
  obtain ⟨χ1, z⟩ := free_spec mv.fit (K.A.tab.types.load t R)
  have o1 : HalfOk K.W.toFixed K.A.tab K.B tab.free.1.size χ1 (Half.give h v tab.free.2) (g.after b.res (some (K.A.tab.types.load t R))) := by
    rw [res]; exact (mv.half.mono z.agree z.size).assign z.upto z.eval (by simp only [Frame.after, Env.set, mv.half.blk, mv.half.pos])
  obtain ⟨χ, A⟩ := aims_spec (k := some j) z.fit o1 H.sane.tab.symm (fun h => by cases h) (fun i hi => by
    cases hi; exact ⟨upto_mono z.size _ up, by rw [← Tm.eval_congr z.agree j up]; exact h0⟩) code ha
  have ag := z.agree.trans A.moved.agree z.size
  have sz := Nat.le_trans z.size A.moved.size
  have cu := A.cut
  rw [e2] at cu
  have k0 := cu.key.symm.trans ct.key
  have e3 : a.cut.elem = cut.elem ∧ a.cut.lanes = cut.lanes := by injection k0 with h1 h2; exact ⟨h1, h2⟩
  have e4 : a.cut.size = cut.size := by rw [← cu.size, ← ct.size, e3.1]
  have ve : a.val.eval K.W.toFixed K.A.tab χ = .bits (R.at 0 (K.A.tab.types.lay t).size) := by
    rw [e1, ← Tm.eval_congr A.moved.agree _ z.upto, z.eval, load_vec ct.key]
  have mv2 : Moved K.W.toFixed K.A.tab K.B x.tab φ x.out a.tab (Half.on a.out) ((g.after b.res (some (K.A.tab.types.load t R))).after d.res none) χ :=
    ⟨A.moved.fit, (mv.agree.trans z.agree mv.size).trans A.moved.agree (Nat.le_trans mv.size z.size), Nat.le_trans mv.size sz, A.moved.half,
      A.moved.pick.trans mv.pick, A.moved.dest.trans mv.dest⟩
  let w : Work K := ⟨⟨a.to, some s, a.idx, a.cut.elem, a.cut.size, a.cut.lanes⟩, ss, fs, (g.after b.res (some (K.A.tab.types.load t R))).after d.res none, f, m, n,
    a.to.word K.W.toFixed K.A.tab χ, s.word K.W.toFixed K.A.tab ψ, R, fun l => fit a.cut.size (cells ((a.val.eval K.W.toFixed K.A.tab χ).lane a.cut.size l))⟩
  have wsrc : w.src = s.word K.W.toFixed K.A.tab χ := Addr.congr ag su
  have small := cu.small
  have row : ∀ l < a.cut.lanes, l * a.cut.size + a.cut.size ≤ a.cut.lanes * a.cut.size := fun l hl => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl
  have ok : w.Ok := by
    refine ⟨A.cut.whole, A.cut.size, fun _ => ⟨fun l hl => ?_, fun l hl y hy b hb => ?_, fun i hi l hl y hy k hk e => ?_⟩⟩
    · show fit a.cut.size (cells ((a.val.eval K.W.toFixed K.A.tab χ).lane a.cut.size l)) = _
      rw [ve, lane_bits _ _ _ _ (by rw [cu.all, Nat.succ_mul]; exact row l hl)]
      exact fit_same (by simp [Ir.cells, at_length])
    · have hy : y < a.cut.size := hy
      have hl : l < a.cut.lanes := hl
      have hb : m.byte (s.word K.W.toFixed K.A.tab ψ + BitVec.ofNat 64 (l * a.cut.size) + BitVec.ofNat 64 y) = some b := hb
      show R (l * a.cut.size + y) = b
      rw [e4] at hy hb ⊢
      exact from_ l (e3.2 ▸ hl) y hy b hb
    · have hy : y < a.cut.size := hy
      have hk : k < a.cut.size := hk
      have hi : i < a.cut.lanes := hi
      have e : w.src + BitVec.ofNat 64 (i * a.cut.size) + BitVec.ofNat 64 y =
        a.to.word K.W.toFixed K.A.tab χ + BitVec.ofNat 64 (l * a.cut.size) + BitVec.ofNat 64 k := e
      rw [wsrc] at e
      have pt := parted_spec A.moved.fit sep
      rw [← e3.2, ← e4] at pt
      have r1 := row i hi
      have r2 : l * a.cut.size + a.cut.size ≤ i * a.cut.size := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hl
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
      exact clash e (by omega) (by omega) small pt
  have held : w.Held { x := x.withOut (a.tab, Half.on a.out) } χ f n := {
    shows := sh.moveOut mv2 rfl, less := hr.less, live := rfl, come := h6, toUp := A.up, toIs := rfl
    srcUp := fun p h => by cases h; exact Addr.upto_mono sz su
    srcIs := fun p h => by cases h; exact wsrc.symm
    idxUp := A.idxUp, idxIs := A.idxIs
    valUp := fun v h => by cases h
    valIs := fun v h => by cases h
    valRead := fun _ h => by cases h
    wrote := fun l h => absurd h (Nat.not_lt_zero l)
    read := fun _ l h => absurd h (Nat.not_lt_zero l)
    slots := rfl, dest := rfl }
  exact ⟨e3.2, e4, χ1, χ, A, o1.code.trans code, w, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, held.done H ok hl⟩

theorem copy_good (H : Fair J K) {b : Inst} (hc : x.out.code = some (.inl b)) {q : Job} {s e : Lap} {c : Nat}
    (hb : copyOut J.A.tab x b = some (q, s)) (hl : many (lapTop J q) (c + 1) s = some e) (he : e.at_ = q.lanes)
    (next : Good K e.x k i true) : Good K x (k + 4) i o := by
  intro φ f fs g n m sh
  rintro s0 t0 @⟨ss, ts, hr, h6, h7⟩
  have fineB := (H.sane.fineB.at h7).2 g rfl
  unfold copyOut at hb
  dsimp only at hb
  rw [← H.a] at hb
  obtain ⟨ψ, r⟩ := reads_spec b.args sh.fit sh.out
  split at hb
  · rename_i p j v t u0 tj hargs hres hty htys
    split at hb
    · rename_i d cut hd hcut
      split at hb
      · rename_i a s' ha hs'
        split at hb
        · rename_i hk
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          obtain ⟨⟨⟨⟨⟨⟨op, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hk
          cases hb
          have ev := r.grown.evals
          have up := r.grown.uptos
          rw [hargs] at ev up
          simp only [Tm.uptos, Bool.and_eq_true] at up
          have ty := typed_inst sh.out fineB H.sane.tab.symm hc k1
          rw [← ev, htys] at ty
          have h0 := natural_le k2 (ty 1 tj (j.eval K.W.toFixed K.A.tab ψ) rfl rfl)
          have ct := cutOf_ok hcut
          have start := fun (R : Raw) from_ => copy_start (R := R) H sh hr h6 hres (Moved.of_reads r) up.2.1 h0 hd ct ha k3 k4 k5 k6 from_ hl
          have slot : b.op ≠ .slot := by rw [op]; intro h; cases h
          have hO := fun c => step_act (F := K.W.toFixed) (c := c) (ss := ts) (n := m) (sh.out.code.trans hc) slot
          rw [← H.sane.tab] at hO
          have act : ∀ fill, act K.W.toFixed K.A.tab m fill b.op b.ty b.tys (b.args.map (opnd K.W.toFixed K.A.tab g.env)) =
              match loadLanes m fill cut.size 0 ((List.range' 0 cut.lanes).map fun k =>
                some (s'.word K.W.toFixed K.A.tab ψ + BitVec.ofNat 64 (k * cut.size))) with
              | .ok bs => .val (some (K.A.tab.types.load t fun i => bs.getD i 0)) m
              | .error e => .wrong e := fun fill => by
            rw [op, hty, ← ev]
            have := load_act (F := K.W.toFixed) (tys := b.tys) (fill := fill) (m := m) (a := p.eval K.W.toFixed K.A.tab ψ) (i := j.eval K.W.toFixed K.A.tab ψ) ct
            simp only [aim_word r.grown.fit hs' h0] at this
            exact this
          simp only [act] at hO
          refine .inr (.inr (.inr ⟨fun {c t'} e' => ?_, fun {c _} e' => ?_, fun {c _ _ _} e' => ?_⟩))
          all_goals
            have st := e'
            rw [hO c] at e'
            rcases load_row (src := fun k => s'.word K.W.toFixed K.A.tab ψ + BitVec.ofNat 64 (k * cut.size)) (m := m) (fill := c.fill) (w := cut.size)
              cut.lanes 0 with ⟨_, bs, h2, h3, h4⟩ | ⟨⟨l, _, h1, h2⟩, er, h3⟩
          · simp only [h2] at e'
            cases e'
            obtain ⟨el, ez, χ1, χ, A, code, w, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, main⟩ := start (fun i => bs.getD i 0) fun l hl y hy z hz => by
              have := h4 l hl y hy
              rw [Nat.zero_add, hz] at this
              rw [List.getD_eq_getElem?_getD, this]; rfl
            subst w2 w3 w5 w6 w7
            have hr' : K.Rest (w.f0 :: w.fs) (g.after b.res (some (K.A.tab.types.load t fun i => bs.getD i 0))) w.n0 w.m w.ss ts := by
              obtain ⟨l, n0, m0, x, r2, r3, r4, r5⟩ := hr
              exact ⟨l, n0, m0, x, r2, r3, r4, r5⟩
            exact land H.sane (w := w) code A (by rw [w1]) (by rw [w1]) w8 w10 w4 hr' (h7.step (.silent st)) main (by rw [w1]; exact he) next
          · simp only [h3] at e'; cases e'
          · simp only [h2] at e'; cases e'
          · obtain ⟨el, ez, χ1, χ, A, code, w, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, main⟩ := start
              (fun i => (m.byte (s'.word K.W.toFixed K.A.tab ψ + BitVec.ofNat 64 i)).getD 0) fun l hl y hy z hz => by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hz
                show (m.byte _).getD 0 = z
                rw [hz]; rfl
            rcases main with hw | ⟨ψ', f', n', plus, hd'⟩
            · exact .inr hw
            · have := hd'.read (by rw [w1]; rfl) l (by rw [he]; show l < a.cut.lanes; omega)
              unfold Work.lane at this
              rw [w9, w1, w7] at this
              dsimp only at this
              rw [ez] at this
              exact absurd (Mem.reach_less hr.less this) h2
          · simp only [h2] at e'; cases e'
          · simp only [h3] at e'; cases e'
        · cases hb
      · cases hb
    · cases hb
  · cases hb

theorem block_good (H : Fair J K) (law : fills = true → K.W.toFixed.Splat K.A.tab.types) {b : Inst} (hc : x.out.code = some (.inl b))
    {y : Cfg} {c : Nat} (hs : block J x c b = some y) (next : Good K y k i true) : Good K x (k + c + 4) i o := by
  unfold block at hs
  split at hs
  · rename_i r hr
    split at hs
    · rename_i e he
      split at hs
      · rename_i h1
        cases hs
        unfold blockOut at hr
        split at hr
        · split at hr
          · rename_i h2; exact fill_good H (law h2) hc hr he h1 next
          · cases hr
        · exact (copy_good H hc hr he h1 next).at_least (by omega)
      · cases hs
    · cases hs
  · cases hs

end Ir.Loops
