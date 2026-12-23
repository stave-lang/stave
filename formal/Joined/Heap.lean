import Boundary
import Joined.Loop
import Joined.Machine

open Checked Model

namespace Joined

structure Heap where
  world : World
  bufs : List Buf
  views : List Buffers.Part

inductive Call where
  | vec (b : Nat) (o : Buffers.Op)
  | fill (v : Nat)
  | load (v i : Nat)
  | store (v i x : Nat)
  | each (v : Nat) (f : Nat → Nat → Nat)

def fillView (q : Buffers.Part) : Act Nat := do
  let r ← Act.foreign q.ptr q.len
  if r < 0 then return 0
  Act.guard (r.toNat ≤ q.len)
  return r.toNat

def after {α : Type} (h : Heap) (tell : α → Option Val) (keep : α → World → Heap) : Res α → Out Heap
  | .ok a w => .done (.ret (tell a)) (keep a w)
  | .stop w => .done (.trap .bounds) { h with world := w }
  | .ub => .broken

def word (v : Nat) : Int := (v % 2 ^ 64 : Nat)

def told : Buffers.Op → List Nat → Option Val
  | .pop, out => some (.int (word (out.headD 0)))
  | .swapRemove _, out => some (.int (word (out.headD 0)))
  | _, _ => none

abbrev Workers := Threads.PState Threads.Thread Mem

inductive Each (q : Buffers.Part) (f : Nat → Nat → Nat) (h : Heap) : Out Heap → Prop
  | empty : q.len = 0 → Each q f h (.done (.ret none) h)
  | ends {ch workers : Nat} {s : Workers} : 0 < q.len → 0 < ch → 0 < workers →
      Threads.PSteps 0 q.len ch (eachBody q f) (.start h.world.mem workers) s → s.over →
      Each q f h (.done (.ret none) { h with world := { h.world with mem := s.state } })
  | races {ch workers : Nat} {s : Workers} : 0 < q.len → 0 < ch → 0 < workers →
      Threads.PSteps 0 q.len ch (eachBody q f) (.start h.world.mem workers) s → Threads.PRacy s.workers → Each q f h .broken
  | sticks {ch workers : Nat} {s : Workers} {i : Nat} {w : Threads.Worker Threads.Thread} : 0 < q.len → 0 < ch → 0 < workers →
      Threads.PSteps 0 q.len ch (eachBody q f) (.start h.world.mem workers) s → s.workers[i]? = some w → w ≠ .stopped →
      (¬ ∃ s', Threads.PStep 0 q.len ch (eachBody q f) s s' ∧ ∀ j, j ≠ i → s'.workers[j]? = s.workers[j]?) → Each q f h .broken

def Call.runs (h : Heap) (r : Out Heap) : Call → Prop
  | .vec b o => match h.bufs[b]? with
    | none => r = .done (.trap .bounds) h
    | some u => r = after h (fun a => told o a.1) (fun a w => { h with world := w, bufs := h.bufs.set b a.2 })
        (Buffers.step u o h.world)
  | .fill v => match h.views[v]? with
    | none => r = .done (.ret (some (.int 0))) h
    | some q => r = after h (fun n : Nat => some (.int (n : Int))) (fun _ w => { h with world := w }) (fillView q h.world)
  | .load v i => match h.views[v]? with
    | none => r = .broken
    | some q => r = after h (fun x => some (.int (word x))) (fun _ w => { h with world := w }) (Act.read (q.ptr.add i) h.world)
  | .store v i x => match h.views[v]? with
    | none => r = .broken
    | some q => r = after h (fun _ => none) (fun _ w => { h with world := w }) (Act.write (q.ptr.add i) x h.world)
  | .each v f => match h.views[v]? with
    | none => r = .done (.ret none) h
    | some q => Each q f h r

def Call.Need (size : Nat → Nat) : Call → Prop
  | .load v i => i < size v
  | .store v i _ => i < size v
  | _ => True

def Call.Says (size : Nat → Nat) : Call → Option Val → Prop
  | .fill v, r => ∃ n : Nat, n ≤ size v ∧ r = some (.int n)
  | .load _ _, r => ∃ x : Nat, r = some (.int (word x))
  | _, _ => True

structure Good (size : Nat → Nat) (h : Heap) : Prop where
  fresh : h.world.mem.Fresh
  tidy : Boundary.Tidy h.world
  bufs : ∀ (i : Nat) (u : Buf), h.bufs[i]? = some u → ∃ xs, u.Holds h.world.mem xs
  lone : ∀ (i j : Nat) (u v : Buf), i ≠ j → h.bufs[i]? = some u → h.bufs[j]? = some v → 0 < v.cap → ¬ Buffers.Mine u v.ptr.block
  views : ∀ q ∈ h.views, Buffers.Full h.world.mem q
  split : h.views.Pairwise Buffers.Apart
  away : ∀ (i : Nat) (u : Buf), h.bufs[i]? = some u → ∀ q ∈ h.views, 0 < q.len → ¬ Buffers.Mine u q.ptr.block
  sized : ∀ v, size v = ((h.views[v]?).map (·.len)).getD 0

theorem nothing_inside {w : World} (h : Boundary.Tidy w) (B : Nat) : Buffers.Spared w B := fun t e he => by
  obtain ⟨_, _, _, h4⟩ := h.inside t Act.nowhere 0 e he
  exact absurd h4 (by omega)

theorem holds_unless {m m' : Mem} {u : Buf} {xs : List Nat} (h : u.Holds m xs)
    (hs : 0 < u.cap → ∀ i, m'.slotAt u.ptr.block i = m.slotAt u.ptr.block i) : u.Holds m' xs := by
  by_cases hc : 0 < u.cap
  · exact Buffers.holds_same h (hs hc)
  · have hl := h.room.len
    exact ⟨⟨hl, h.room.off, h.room.root, fun i hi => absurd hi (by omega), fun hc' => absurd hc' hc⟩, h.len,
      fun i hi => absurd hi (by omega)⟩

section
variable {size : Nat → Nat} {h : Heap}

theorem Good.at_view (hg : Good size h) {v : Nat} {q : Buffers.Part} (hq : h.views[v]? = some q) : q.len = size v := by
  rw [hg.sized v, hq]; rfl

theorem Good.view_step (hg : Good size h) {q : Buffers.Part} (hq : q ∈ h.views) {w : World} (ha : w.ask = h.world.ask)
    (hf : w.mem.Fresh) (hfull : Buffers.Full w.mem q) (ho : ∀ b o, ¬ q.covers b o → w.mem.slotAt b o = h.world.mem.slotAt b o) :
    Good size { h with world := w } where
  fresh := hf
  tidy := hg.tidy.same ha
  bufs := fun i u hu => by
    obtain ⟨xs, hx⟩ := hg.bufs i u hu
    refine ⟨xs, holds_unless hx (fun hc j => ho _ _ (fun hcov => ?_))⟩
    obtain ⟨k, hk, hb, _⟩ := Buffers.covers_index hcov
    exact hg.away i u hu q hq (by omega) ⟨hc, hb.symm⟩
  lone := hg.lone
  views := fun p hp => by
    rcases Buffers.pair_apart hg.split hq hp with rfl | hap
    · exact hfull
    · exact Buffers.full_same (hg.views p hp) (fun b o hc => ho b o (fun hc' => Buffers.apart_covers hap hc' hc))
  split := hg.split
  away := hg.away
  sized := hg.sized

theorem Good.vec_step (hg : Good size h) {b : Nat} {u : Buf} (hu : h.bufs[b]? = some u) {w : World} {u' : Buf}
    {ys : List Nat} (hh : u'.Holds w.mem ys) (hf : Buffers.Frame h.world u w u') :
    Good size { h with world := w, bufs := h.bufs.set b u' } := by
  have hat : ∀ {i v}, (h.bufs.set b u')[i]? = some v → (i = b ∧ v = u') ∨ (i ≠ b ∧ h.bufs[i]? = some v) :=
    fun hi => Threads.set_at hu hi
  have hside : ∀ {i v}, i ≠ b → h.bufs[i]? = some v → 0 < v.cap → v.ptr.block < h.world.mem.blocks.length ∧
      ∀ j, w.mem.slotAt v.ptr.block j = h.world.mem.slotAt v.ptr.block j := by
    intro i v hne hv hc
    obtain ⟨xs, hx⟩ := hg.bufs i v hv
    have hlt := Buffers.room_lt hx.room hc
    exact ⟨hlt, fun j => hf.other _ j hlt (hg.lone b i u v (Ne.symm hne) hu hv hc) (nothing_inside hg.tidy _)⟩
  have hview : ∀ q ∈ h.views, ∀ i, i < q.len → q.ptr.block < h.world.mem.blocks.length ∧
      ∀ j, w.mem.slotAt q.ptr.block j = h.world.mem.slotAt q.ptr.block j := by
    intro q hq i hi
    have hlt := Buffers.owns_lt (hg.views q hq i hi).1
    exact ⟨hlt, fun j => hf.other _ j hlt (hg.away b u hu q hq (by omega)) (nothing_inside hg.tidy _)⟩
  constructor
  · exact hf.fresh hg.fresh
  · exact hg.tidy.same hf.ask
  · intro i v hv
    rcases hat hv with ⟨rfl, rfl⟩ | ⟨hne, hv⟩
    · exact ⟨ys, hh⟩
    · obtain ⟨xs, hx⟩ := hg.bufs i v hv
      exact ⟨xs, holds_unless hx (fun hc => (hside hne hv hc).2)⟩
  · intro i j x y hij hx hy hc hm
    rcases hat hx with ⟨rfl, rfl⟩ | ⟨hi, hx'⟩ <;> rcases hat hy with ⟨rfl, rfl⟩ | ⟨hj, hy'⟩
    · exact hij rfl
    · rcases hf.home hm.1 with g | g
      · exact hg.lone _ j u y hij hu hy' hc ⟨g.1, hm.2.trans g.2⟩
      · have := (hside hj hy' hc).1; have := hm.2; omega
    · rcases hf.home hc with g | g
      · exact hg.lone _ _ u x hij.symm hu hx' hm.1 ⟨g.1, hm.2.symm.trans g.2⟩
      · have := (hside hi hx' hm.1).1; have := hm.2; omega
    · exact hg.lone i j x y hij hx' hy' hc hm
  · exact fun q hq => fun i hi => by
      obtain ⟨g1, g2⟩ := hg.views q hq i hi
      have hs := (hview q hq i hi).2
      exact ⟨g1.of_slot (hs _), by unfold Mem.valAt at g2 ⊢; rw [hs]; exact g2⟩
  · exact hg.split
  · intro i v hv q hq hl hm
    rcases hat hv with ⟨rfl, rfl⟩ | ⟨hne, hv⟩
    · rcases hf.home hm.1 with g | g
      · exact hg.away _ u hu q hq hl ⟨g.1, hm.2.trans g.2⟩
      · have := (hview q hq 0 hl).1; have := hm.2; omega
    · exact hg.away i v hv q hq hl hm
  · exact hg.sized

theorem fill_view_ok {w : World} {q : Buffers.Part} (hq : Buffers.Full w.mem q) (hf : w.mem.Fresh) (ht : Boundary.Tidy w) :
    Act.Ensures (fillView q) w (fun n w' => n ≤ q.len ∧ w'.ask = w.ask ∧ w'.mem.Fresh ∧ Buffers.Full w'.mem q ∧
      ∀ b o, ¬ q.covers b o → w'.mem.slotAt b o = w.mem.slotAt b o) := by
  unfold fillView
  refine Act.ensures_bind (R := fun _ w' => w'.ask = w.ask ∧ w'.mem.Fresh ∧ Buffers.Full w'.mem q ∧
      ∀ b o, ¬ q.covers b o → w'.mem.slotAt b o = w.mem.slotAt b o) ?_ ?_
  · obtain ⟨m', hp, H⟩ := Boundary.pokes_owned (b := q.ptr.block) (lo := q.ptr.off) (n := q.len) (t := q.ptr.tag) _ (m := w.mem)
      (ht.inside w.time q.ptr q.len) (fun i h1 h2 => by
        have := (hq (i - q.ptr.off) (by omega)).1
        rwa [show q.ptr.off + (i - q.ptr.off) = i by omega] at this)
    refine Boundary.ensures_foreign hp trivial ⟨rfl, H.fresh hf, fun i hi => ?_, fun b o hn => H.other b o ?_⟩
    · obtain ⟨g1, g2⟩ := hq i hi
      exact ⟨H.owns _ _ (Above.refl _) g1, H.keeps _ g2⟩
    · have hn : ¬ (q.ptr.block = b ∧ q.ptr.off ≤ o ∧ o < q.ptr.off + q.len) := hn
      omega
  · intro r w' hw
    by_cases hr : r < 0
    · simp only [hr, ite_true]; exact ⟨Nat.zero_le _, hw⟩
    · simp only [hr, ite_false]
      refine Act.ensures_bind (R := fun _ w₂ => r.toNat ≤ q.len ∧ w' = w₂) (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun _ => trivial)) ?_
      rintro _ _ ⟨hi, rfl⟩
      exact ⟨hi, hw⟩

theorem view_access {m : Mem} {q : Buffers.Part} (hq : Buffers.Full m q) {i : Nat} (hi : i < q.len) (a : Access)
    (ha : a.ptr = q.ptr.add i) : ∃ m', m.access a = some m' ∧ Buffers.Full m' q ∧ (m.Fresh → m'.Fresh) ∧
      ∀ b o, ¬ q.covers b o → m'.slotAt b o = m.slotAt b o := by
  obtain ⟨m', e, h1, h2, h3⟩ := Buffers.access_parts (ps := [q]) (List.pairwise_singleton _ _) (by simpa using hq)
    ⟨q, List.mem_singleton.mpr rfl, Buffers.through_index hi a ha⟩
  exact ⟨m', e, h1 q (List.mem_singleton.mpr rfl), h2.fresh, fun b o hn => h3 b o (by simpa using hn)⟩

theorem after_ensures {α : Type} {x : Act α} {tell : α → Option Val} {keep : α → World → Heap} {Q : α → World → Prop}
    {S : World → Prop} (hx : Act.Ensures x h.world Q S) {r : Out Heap} (hr : r = after h tell keep (x h.world)) :
    r ≠ .broken ∧ ∀ v h', r = .done (.ret v) h' → ∃ a w, Q a w ∧ v = tell a ∧ h' = keep a w := by
  unfold Act.Ensures at hx
  cases hw : x h.world with
  | ok a w =>
    rw [hw] at hx hr; subst hr
    exact ⟨(by intro e; cases e), fun v h' e => by cases e; exact ⟨a, w, hx, rfl, rfl⟩⟩
  | stop w =>
    rw [hw] at hr; subst hr
    exact ⟨(by intro e; cases e), fun v h' e => by cases e⟩
  | ub => rw [hw] at hx; exact hx.elim

theorem call_ok (hg : Good size h) (c : Call) (hn : c.Need size) {r : Out Heap} (hr : c.runs h r) :
    r ≠ .broken ∧ ∀ v h', r = .done (.ret v) h' → Good size h' ∧ c.Says size v := by
  cases c with
  | vec b o =>
    simp only [Call.runs] at hr
    cases hu : h.bufs[b]? with
    | none =>
      rw [hu] at hr; subst hr
      exact ⟨(by intro e; cases e), fun v h' e => by cases e⟩
    | some u =>
      rw [hu] at hr
      obtain ⟨xs, hx⟩ := hg.bufs b u hu
      obtain ⟨h1, h2⟩ := after_ensures (Buffers.step_full hx o) hr
      refine ⟨h1, fun v h' e => ?_⟩
      obtain ⟨a, w, ⟨ys, hy, _, hf⟩, _, rfl⟩ := h2 v h' e
      exact ⟨hg.vec_step hu hy hf, trivial⟩
  | fill v =>
    simp only [Call.runs] at hr
    cases hq : h.views[v]? with
    | none =>
      rw [hq] at hr; subst hr
      refine ⟨(by intro e; cases e), fun v h' e => ?_⟩
      cases e
      exact ⟨hg, 0, Nat.zero_le _, rfl⟩
    | some q =>
      rw [hq] at hr
      have hm := Threads.mem_of_at hq
      obtain ⟨h1, h2⟩ := after_ensures (fill_view_ok (hg.views q hm) hg.fresh hg.tidy) hr
      refine ⟨h1, fun v h' e => ?_⟩
      obtain ⟨n, w, ⟨hl, ha, hf, hfu, ho⟩, rfl, rfl⟩ := h2 v h' e
      exact ⟨hg.view_step hm ha hf hfu ho, n, by rw [← hg.at_view hq]; exact hl, rfl⟩
  | load v i =>
    simp only [Call.runs] at hr
    simp only [Call.Need] at hn
    cases hq : h.views[v]? with
    | none => rw [hg.sized v, hq] at hn; exact absurd hn (Nat.not_lt_zero _)
    | some q =>
      rw [hq] at hr
      rw [← hg.at_view hq] at hn
      have hm := Threads.mem_of_at hq
      obtain ⟨m', e, hfu, hf, ho⟩ := view_access (hg.views q hm) hn (.read (q.ptr.add i)) rfl
      obtain ⟨⟨x, m''⟩, hx, e'⟩ := Option.map_eq_some_iff.mp e
      have e' : m'' = m' := e'
      subst e'
      obtain ⟨h1, h2⟩ := after_ensures (x := Act.read (q.ptr.add i)) (S := fun _ => True)
        (Q := fun _ w => w = { h.world with mem := m'' }) (Act.ensures_onMem hx rfl) hr
      refine ⟨h1, fun v h' e => ?_⟩
      obtain ⟨y, w, rfl, rfl, rfl⟩ := h2 v h' e
      exact ⟨hg.view_step hm rfl (hf hg.fresh) hfu ho, y, rfl⟩
  | store v i x =>
    simp only [Call.runs] at hr
    simp only [Call.Need] at hn
    cases hq : h.views[v]? with
    | none => rw [hg.sized v, hq] at hn; exact absurd hn (Nat.not_lt_zero _)
    | some q =>
      rw [hq] at hr
      rw [← hg.at_view hq] at hn
      have hm := Threads.mem_of_at hq
      obtain ⟨m', e, hfu, hf, ho⟩ := view_access (hg.views q hm) hn (.write (q.ptr.add i) x) rfl
      have e : h.world.mem.write (q.ptr.add i) x = some m' := e
      obtain ⟨h1, h2⟩ := after_ensures (x := Act.write (q.ptr.add i) x) (S := fun _ => True)
        (Q := fun _ w => w = { h.world with mem := m' }) (Act.ensures_onMem (by rw [e]; rfl) rfl) hr
      refine ⟨h1, fun v h' e => ?_⟩
      obtain ⟨y, w, rfl, rfl, rfl⟩ := h2 v h' e
      exact ⟨hg.view_step hm rfl (hf hg.fresh) hfu ho, trivial⟩
  | each v f =>
    simp only [Call.runs] at hr
    cases hq : h.views[v]? with
    | none =>
      rw [hq] at hr; subst hr
      refine ⟨(by intro e; cases e), fun v h' e => ?_⟩
      cases e; exact ⟨hg, trivial⟩
    | some q =>
      rw [hq] at hr
      have hm := Threads.mem_of_at hq
      have hfull := hg.views q hm
      cases hr with
      | empty _ => exact ⟨(by intro e; cases e), fun v h' e => by cases e; exact ⟨hg, trivial⟩⟩
      | ends h1 h2 _ h4 _ =>
        refine ⟨(by intro e; cases e), fun v h' e => ?_⟩
        cases e
        obtain ⟨g1, g2, g3⟩ := each_frame hfull h1 h2 h4
        exact ⟨hg.view_step hm rfl (g2 hg.fresh) g1 g3, trivial⟩
      | races h1 h2 _ h4 h5 => exact absurd h5 (Threads.par_for_never_races (each_bodies hfull f) h1 h2 h4)
      | sticks h1 h2 _ h4 h5 h6 h7 => exact absurd (Threads.par_for_never_fails (each_bodies hfull f) h1 h2 h4 h5 h6) h7

end

def serve (desk : Nat → List Val → Option Call) : Host Heap := fun g ys h r =>
  match desk g (ys.map seen) with
  | some c => c.runs h r
  | none => r = .broken

structure Served (M : Module) (T X : Nat → Pact) (size : Nat → Nat) (desk : Nat → List Val → Option Call) : Prop where
  needs : ∀ g ys, Outer M g → (T g).pre ys → ∃ c, desk g ys = some c ∧ c.Need size
  says : ∀ g ys c v, Outer M g → (T g).pre ys → desk g ys = some c → c.Says size v →
    (X g).post ys (v.map seen) ∧ (T g).post ys (v.map seen)

theorem heap_proved {M : Module} {T X : Nat → Pact} {size : Nat → Nat} {desk : Nat → List Val → Option Call}
    (h : Served M T X size desk) : Proved M T X (serve desk) (Good size) := by
  have key : ∀ {g ys s r}, Outer M g → Good size s → (T g).pre (ys.map seen) → serve desk g ys s r →
      r ≠ .broken ∧ ∀ v s', r = .done (.ret v) s' → Good size s' ∧ ∃ c, desk g (ys.map seen) = some c ∧ c.Says size v := by
    intro g ys s r hp hg hpre hr
    obtain ⟨c, hc, hn⟩ := h.needs g _ hp hpre
    unfold serve at hr
    rw [hc] at hr
    obtain ⟨h1, h2⟩ := call_ok hg c hn hr
    exact ⟨h1, fun v s' e => ⟨(h2 v s' e).1, c, hc, (h2 v s' e).2⟩⟩
  exact ⟨fun g ys s hp hg hpre hr => (key hp hg hpre hr).1 rfl, fun g ys s v s' hp hg hpre hr => ((key hp hg hpre hr).2 v s' rfl).1,
    fun g ys s v s' hp hg hpre hr => by
      obtain ⟨_, c, hc, hs⟩ := (key hp hg hpre hr).2 v s' rfl
      exact h.says g _ c v hp hpre hc hs⟩

end Joined
