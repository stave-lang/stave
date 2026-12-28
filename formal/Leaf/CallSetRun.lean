import Leaf.CallLeaf

set_option autoImplicit false

namespace Leaf

open Ir (World Module Mem Val FnId Region Frame)
open A64Leaf (LeafBody LoadsSized Extra extraMem extraMem_extra extraMem_ok)

inductive Chain (v : Ir.Word → UInt8) : List Ir.Word → Mem → Mem → Prop
  | nil (n : Mem) : Chain v [] n n
  | cons {p : Ir.Word} {ps : List Ir.Word} {n k m : Mem} : Chain v ps n k → Extra p (v p) k m → Chain v (p :: ps) n m

theorem Chain.live {v : Ir.Word → UInt8} {ps : List Ir.Word} {n m : Mem} (h : Chain v ps n m) :
    (∀ r ∈ n.live, r.size ≠ 0 → r ∈ m.live) ∧ (∀ p ∈ ps, ⟨p, 1, .heap⟩ ∈ m.live ∧ m.byte p = some (v p)) ∧ m.thread = n.thread := by
  induction h with
  | nil n => exact ⟨fun r hr _ => hr, fun p hp => (nomatch hp), rfl⟩
  | @cons p ps n k m hc hx ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun r hr hz => ?_, fun q hq => ?_, hx.thread.trans h3⟩
    · rw [hx.live]
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h1 r hr hz, by simpa using hz⟩)
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [hx.live]; exact ⟨List.mem_cons_self, hx.kept⟩
      · obtain ⟨h4, h5⟩ := h2 q hq
        refine ⟨by rw [hx.live]; exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h4, rfl⟩), ?_⟩
        have h6 := hx.away _ h4
        rw [hx.bytes q fun e => ?_]
        · exact h5
        · rw [e] at h6
          unfold Region.has at h6
          simp at h6

theorem Chain.byte {v : Ir.Word → UInt8} {ps : List Ir.Word} {n m : Mem} (h : Chain v ps n m) {a : Ir.Word} (ha : a ∉ ps) :
    m.byte a = n.byte a := by
  induction h with
  | nil n => rfl
  | @cons p ps n k m hc hx ih =>
    simp only [List.mem_cons, not_or] at ha
    exact (hx.bytes a ha.1).trans (ih ha.2)

theorem chain_step {F : Ir.Fixed} {M : Module} {c : Ir.Choice} {v : Ir.Word → UInt8} {fr : Frame} {ps : List Ir.Word} {n m : Mem}
    (h : Chain v ps n m) (hn : Tidy n) (hs : fr.slots = []) (hb : LeafBody M fr.fn) (hz : LoadsSized M fr.fn) :
    (∀ s', Ir.step F M c ⟨[fr], n⟩ = .next s' → ∃ fr' n' m', s' = ⟨[fr'], n'⟩ ∧ fr'.fn = fr.fn ∧ fr'.slots = [] ∧
      Ir.step F M c ⟨[fr], m⟩ = .next ⟨[fr'], m'⟩ ∧ Chain v ps n' m') ∧
    (∀ x n', Ir.step F M c ⟨[fr], n⟩ = .fin (.ret x n') →
      ∃ m', Ir.step F M c ⟨[fr], m⟩ = .fin (.ret x m') ∧ Chain v ps n' m') ∧
    (∀ k s n', Ir.step F M c ⟨[fr], n⟩ = .fin (.trap k s n') →
      ∃ m', Ir.step F M c ⟨[fr], m⟩ = .fin (.trap k s m') ∧ Chain v ps n' m') := by
  induction h with
  | nil n =>
    have k := step_plain (F := F) (c := c) hn hs hb hz
    refine ⟨fun s' e => ?_, fun x n' e => ⟨n', e, .nil _⟩, fun k s n' e => ⟨n', e, .nil _⟩⟩
    rw [e] at k
    cases k with
    | next fr' n' h1 h2 _ => exact ⟨fr', n', n', rfl, h1, h2, e, .nil _⟩
  | cons hc hx ih =>
    obtain ⟨i1, i2, i3⟩ := ih hn
    obtain ⟨g1, g2, g3⟩ := A64Leaf.step_extra (F := F) (c := c) hx hs hb hz
    refine ⟨fun s' e => ?_, fun x n' e => ?_, fun k s n' e => ?_⟩
    · obtain ⟨fr', n', k', rfl, h1, h2, h3, h4⟩ := i1 _ e
      obtain ⟨fr2, k2, m', h5, _, _, h6, h7⟩ := g1 _ h3
      cases h5
      exact ⟨fr', n', m', rfl, h1, h2, h6, .cons h4 h7⟩
    · obtain ⟨k', h1, h2⟩ := i2 _ _ e
      obtain ⟨m', h3, h4⟩ := g2 _ _ h1
      exact ⟨m', h3, .cons h2 h4⟩
    · obtain ⟨k', h1, h2⟩ := i3 _ _ _ e
      obtain ⟨m', h3, h4⟩ := g3 _ _ _ h1
      exact ⟨m', h3, .cons h2 h4⟩

structure Stays (n m : Mem) : Prop where
  keeps : Keeps n m
  ok : n.Ok → m.Ok

theorem Stays.refl (n : Mem) : Stays n n := ⟨.refl n, id⟩

theorem Stays.trans {a b c : Mem} (h : Stays a b) (k : Stays b c) : Stays a c :=
  ⟨h.keeps.trans k.keeps, fun x => k.ok (h.ok x)⟩

theorem act_ok {F : Ir.Fixed} {B : Ir.Tables} {n : Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Val} (hl : A64Leaf.isLeafOp op = true) {v : Option Val} {n' : Mem}
    (ha : Ir.act F B n fill op ty tys as = .val v n') (h : n.Ok) : n'.Ok := by
  by_cases hs : op = .store
  · subst hs
    unfold Ir.act at ha
    dsimp only at ha
    split at ha
    · unfold Ir.Fixed.lanes at ha
      dsimp only at ha
      split at ha <;> cases ha
      exact h
    · unfold Ir.storeAt at ha
      split at ha
      · cases ha
      · rename_i hr
        cases ha
        refine Ir.Mem.write_ok _ h _ fun i hi => ?_
        rw [Ir.store_length] at hi
        obtain ⟨r, h1, h2⟩ := Ir.Mem.reach_region hr (by omega)
        refine ⟨r, h1, ?_⟩
        have h3 := h.fits r h1
        unfold Region.has at h2 ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
  · have e : n' = n := by
      unfold Ir.act at ha
      dsimp only at ha
      split at ha
      · unfold Ir.Fixed.lanes at ha
        dsimp only at ha
        split at ha <;> cases ha
        rfl
      · cases op <;> try (cases hl; done)
        case store => exact absurd rfl hs
        case load => exact Ir.loadAt_val ha
        case threadBlock =>
          dsimp only at ha
          split at ha
          · exact Ir.loadAt_val ha
          · cases ha; rfl
        all_goals
          dsimp only at ha
          repeat' split at ha
          all_goals first | cases ha; rfl | cases ha
    rw [e]
    exact h

theorem step_stays {F : Ir.Fixed} {M : Module} {c : Ir.Choice} {fr : Frame} {n : Mem} (h : Tidy n) (hs : fr.slots = [])
    (hb : LeafBody M fr.fn) (hz : LoadsSized M fr.fn) :
    (∀ t, Ir.step F M c ⟨[fr], n⟩ = .next t → Stays n t.mem) ∧
      (∀ v n', Ir.step F M c ⟨[fr], n⟩ = .fin (.ret v n') → Stays n n') ∧
      (∀ k s n', Ir.step F M c ⟨[fr], n⟩ = .fin (.trap k s n') → Stays n n') := by
  have hk := step_plain (F := F) (c := c) h hs hb hz
  suffices H : (∀ t, Ir.step F M c ⟨[fr], n⟩ = .next t → n.Ok → t.mem.Ok) ∧
      (∀ v n', Ir.step F M c ⟨[fr], n⟩ = .fin (.ret v n') → n.Ok → n'.Ok) ∧
      (∀ k s n', Ir.step F M c ⟨[fr], n⟩ = .fin (.trap k s n') → n.Ok → n'.Ok) by
    refine ⟨fun t e => ⟨?_, H.1 t e⟩, fun v n' e => ⟨?_, H.2.1 v n' e⟩, fun k s n' e => ⟨?_, H.2.2 k s n' e⟩⟩ <;>
      rw [e] at hk <;> cases hk <;> assumption
  have hj : ∀ t : Ir.Target, ∀ o, Ir.jump F M fr [] n t = o → (∀ s, o = .next s → n.Ok → s.mem.Ok) ∧
      (∀ v n', o ≠ .fin (.ret v n')) ∧ ∀ k s n', o ≠ .fin (.trap k s n') := by
    intro t o e
    subst e
    unfold Ir.jump
    split
    · exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    · exact ⟨fun _ e => (by cases e; exact id), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  clear hk
  unfold Ir.step
  dsimp only
  cases hbk : M.block? fr.fn fr.blk with
  | none => exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  | some b =>
    dsimp only
    cases hi : b.insts[fr.pos]? with
    | some i =>
      dsimp only
      have hm := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)
      obtain ⟨hl, hns⟩ := hb _ b hbk i hm
      unfold Ir.stepInst
      rw [ite_eq_right hns]
      cases ha : Ir.act F M.tab n c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)) with
      | val v n' =>
        exact ⟨fun _ e => (by cases e; exact act_ok hl ha), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
      | trap k => exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e; exact id)⟩
      | wrong w => exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
      | call g as' st => exact absurd ha ((act_here hl).1 g as' st)
      | ask o as' => exact absurd ha ((act_here hl).2 o as')
    | none =>
      dsimp only
      unfold Ir.stepTerm
      cases b.term with
      | br t => obtain ⟨h1, h2, h3⟩ := hj t _ rfl; exact ⟨h1, fun v n' e => absurd e (h2 v n'), fun k s n' e => absurd e (h3 k s n')⟩
      | cbr o t u => obtain ⟨h1, h2, h3⟩ := hj _ _ rfl; exact ⟨h1, fun v n' e => absurd e (h2 v n'), fun k s n' e => absurd e (h3 k s n')⟩
      | switch o cs d => obtain ⟨h1, h2, h3⟩ := hj _ _ rfl; exact ⟨h1, fun v n' e => absurd e (h2 v n'), fun k s n' e => absurd e (h3 k s n')⟩
      | ret o =>
        dsimp only
        rw [hs, A64Leaf.close_nil]
        exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e; exact id), fun _ _ _ e => (by cases e)⟩
      | unreachable => exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩

section Back

variable {W : World} {M : Module} {f : FnId} {v : Ir.Word → UInt8} {ps : List Ir.Word}

theorem step_back (hb : LeafBody M f) (hz : LoadsSized M f) {fr : Frame} {n m : Mem} {t : Ir.State}
    (h : Ir.Step W M ⟨[fr], m⟩ [] t) (hf : fr.fn = f) (hs : fr.slots = []) (hn : Tidy n) (hx : Chain v ps n m) :
    GoesWrong W M ⟨[fr], n⟩ ∨ ∃ fr' n' m', t = ⟨[fr'], m'⟩ ∧ fr'.fn = f ∧ fr'.slots = [] ∧
      Ir.Step W M ⟨[fr], n⟩ [] ⟨[fr'], n'⟩ ∧ Chain v ps n' m' ∧ Stays n n' := by
  subst hf
  cases h with
  | @silent d _ _ h1 =>
    have k := step_plain (F := W.toFixed) (c := d) hn hs hb hz
    obtain ⟨g1, g2, g3⟩ := chain_step (F := W.toFixed) (c := d) hx hn hs hb hz
    cases ho : Ir.step W.toFixed M d ⟨[fr], n⟩ with
    | next s =>
      rw [ho] at k
      cases k with
      | next fr' n' h4 h5 _ =>
        obtain ⟨fr2, n2, m2, e1, _, _, h7, h8⟩ := g1 _ ho
        cases e1
        rw [h1] at h7
        cases h7
        exact .inr ⟨fr', n', m2, rfl, h4, h5, .silent ho, h8, (step_stays hn hs hb hz).1 _ ho⟩
    | noChoice => rw [ho] at k; cases k
    | ask o as r => rw [ho] at k; cases k
    | fin e =>
      cases e with
      | wrong w => exact .inl ⟨w, _, d, .here _, ho⟩
      | ret x n' => obtain ⟨m', h7, _⟩ := g2 _ _ ho; rw [h1] at h7; cases h7
      | trap q st n' => obtain ⟨m', h7, _⟩ := g3 _ _ _ ho; rw [h1] at h7; cases h7

theorem runs_back (hb : LeafBody M f) (hz : LoadsSized M f) {s t : Ir.State} (h : Ir.Runs W M s [] t) :
    ∀ {fr : Frame} {n m : Mem}, s = ⟨[fr], m⟩ → fr.fn = f → fr.slots = [] → Tidy n → Chain v ps n m →
      GoesWrong W M ⟨[fr], n⟩ ∨ ∃ fr' n' m', t = ⟨[fr'], m'⟩ ∧ fr'.fn = f ∧ fr'.slots = [] ∧
        Ir.Runs W M ⟨[fr], n⟩ [] ⟨[fr'], n'⟩ ∧ Chain v ps n' m' ∧ Stays n n' := by
  generalize ht : ([] : List Ir.Event) = tr at h
  induction h with
  | here s =>
    rintro fr n m rfl hf hs hn hx
    exact .inr ⟨fr, n, m, rfl, hf, hs, .here _, hx, .refl _⟩
  | more h1 _ ih =>
    obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.mp ht.symm
    subst h2 h3
    rintro fr n m rfl hf hs hn hx
    rcases step_back hb hz h1 hf hs hn hx with h4 | ⟨fr', n', m', rfl, h5, h6, h7, h8, h9⟩
    · exact .inl h4
    rcases ih rfl rfl h5 h6 (h9.keeps.tidy hn) h8 with h4 | ⟨fr2, n2, m2, rfl, k1, k2, k3, k4, k5⟩
    · exact .inl (wrong_pre h7 h4)
    · exact .inr ⟨fr2, n2, m2, rfl, k1, k2, .more (tr := []) h7 k3, k4, h9.trans k5⟩

theorem plus_back (hb : LeafBody M f) (hz : LoadsSized M f) {fr : Frame} {n m : Mem} {t : Ir.State}
    (h : Ir.Plus W M ⟨[fr], m⟩ t) (hf : fr.fn = f) (hs : fr.slots = []) (hn : Tidy n) (hx : Chain v ps n m) :
    GoesWrong W M ⟨[fr], n⟩ ∨ ∃ fr' n' m', t = ⟨[fr'], m'⟩ ∧ fr'.fn = f ∧ fr'.slots = [] ∧
      Ir.Plus W M ⟨[fr], n⟩ ⟨[fr'], n'⟩ ∧ Chain v ps n' m' ∧ Stays n n' := by
  obtain ⟨x, h1, h2⟩ := h
  rcases step_back hb hz h1 hf hs hn hx with h4 | ⟨fr', n', m', rfl, h5, h6, h7, h8, h9⟩
  · exact .inl h4
  rcases runs_back hb hz h2 rfl h5 h6 (h9.keeps.tidy hn) h8 with h4 | ⟨fr2, n2, m2, rfl, k1, k2, k3, k4, k5⟩
  · exact .inl (wrong_pre h7 h4)
  · exact .inr ⟨fr2, n2, m2, rfl, k1, k2, ⟨_, h7, k3⟩, k4, h9.trans k5⟩

theorem ends_back (hb : LeafBody M f) (hz : LoadsSized M f) {fr : Frame} {n m : Mem} {e : Ir.End}
    (h : Ir.Ends W M ⟨[fr], m⟩ [] e) (hf : fr.fn = f) (hs : fr.slots = []) (hn : Tidy n) (hx : Chain v ps n m) :
    GoesWrong W M ⟨[fr], n⟩ ∨ (∀ w, e ≠ .wrong w) ∧
      (∀ x m', e = .ret x m' → ∃ n', Ir.Ends W M ⟨[fr], n⟩ [] (.ret x n') ∧ Chain v ps n' m' ∧ Stays n n') ∧
      (∀ k st m', e = .trap k st m' → ∃ n', Ir.Ends W M ⟨[fr], n⟩ [] (.trap k st n') ∧ Chain v ps n' m' ∧ Stays n n') := by
  obtain ⟨s', c, hr, he⟩ := h
  rcases runs_back hb hz hr rfl hf hs hn hx with h4 | ⟨fr', n', m', rfl, h5, h6, h7, h8, h9⟩
  · exact .inl h4
  subst hf
  have hb' : LeafBody M fr'.fn := h5 ▸ hb
  have hz' : LoadsSized M fr'.fn := h5 ▸ hz
  have k := step_plain (F := W.toFixed) (c := c) (h9.keeps.tidy hn) h6 hb' hz'
  obtain ⟨g1, g2, g3⟩ := chain_step (F := W.toFixed) (c := c) h8 (h9.keeps.tidy hn) h6 hb' hz'
  cases ho : Ir.step W.toFixed M c ⟨[fr'], n'⟩ with
  | next t => obtain ⟨_, _, _, _, _, _, h1, _⟩ := g1 _ ho; rw [h1] at he; cases he
  | noChoice => rw [ho] at k; cases k
  | ask o as r => rw [ho] at k; cases k
  | fin e' =>
    rw [ho] at k
    cases e' with
    | wrong w => exact .inl ⟨w, _, c, h7, ho⟩
    | ret x n2 =>
      obtain ⟨m2, h1, h2⟩ := g2 _ _ ho
      rw [h1] at he
      cases he
      have hk := (step_stays (h9.keeps.tidy hn) h6 hb' hz').2.1 _ _ ho
      exact .inr ⟨fun w e => (by cases e), fun _ _ e => (by cases e; exact ⟨n2, ⟨_, c, h7, ho⟩, h2, h9.trans hk⟩),
        fun _ _ _ e => (by cases e)⟩
    | trap q st n2 =>
      obtain ⟨m2, h1, h2⟩ := g3 _ _ _ ho
      rw [h1] at he
      cases he
      have hk := (step_stays (h9.keeps.tidy hn) h6 hb' hz').2.2 _ _ _ ho
      exact .inr ⟨fun w e => (by cases e), fun _ _ e => (by cases e),
        fun _ _ _ e => (by cases e; exact ⟨n2, ⟨_, c, h7, ho⟩, h2, h9.trans hk⟩)⟩

end Back

def bigMem (v : Ir.Word → UInt8) (m : Mem) : List Ir.Word → Mem
  | [] => m
  | p :: ps => extraMem (bigMem v m ps) p (v p)

theorem big_live {v : Ir.Word → UInt8} {m : Mem} : ∀ {ps : List Ir.Word} {r : Region}, r ∈ (bigMem v m ps).live →
    r ∈ m.live ∨ ∃ p ∈ ps, r = ⟨p, 1, .heap⟩
  | [], _, h => .inl h
  | p :: ps, r, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨p, List.mem_cons_self, rfl⟩
    · rcases big_live (List.mem_filter.mp h).1 with h | ⟨q, hq, h⟩
      · exact .inl h
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem big_away {v : Ir.Word → UInt8} {m : Mem} {p : Ir.Word} {ps : List Ir.Word} (hp : p ∉ ps)
    (h : ∀ r ∈ m.live, r.has p 1 = false) : ∀ r ∈ (bigMem v m ps).live, r.has p 1 = false := by
  intro r hr
  rcases big_live hr with h1 | ⟨q, hq, rfl⟩
  · exact h r h1
  · cases hh : Region.has ⟨q, 1, .heap⟩ p 1 with
    | false => rfl
    | true =>
      unfold Region.has at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      have e : p = q := BitVec.eq_of_toNat_eq (by omega)
      exact absurd (e ▸ hq) hp

theorem big_ok {v : Ir.Word → UInt8} {m : Mem} (hm : m.Ok) : ∀ {ps : List Ir.Word}, ps.Nodup →
    (∀ p ∈ ps, ∀ r ∈ m.live, r.has p 1 = false) → (bigMem v m ps).Ok ∧ Chain v ps m (bigMem v m ps)
  | [], _, _ => ⟨hm, .nil _⟩
  | p :: ps, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    obtain ⟨h3, h4⟩ := big_ok hm h2 fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h5 := big_away (v := v) h1 (h p List.mem_cons_self)
    exact ⟨extraMem_ok h3 h5, .cons h4 (extraMem_extra h3 h5)⟩

theorem words_of (p : BitVec 64 → Prop) : ∃ ps : List (BitVec 64), ps.Nodup ∧ ∀ x, x ∈ ps ↔ p x := by
  classical
  refine ⟨((List.finRange (2 ^ 64)).map BitVec.ofFin).filter fun x => decide (p x), ?_, fun x => ?_⟩
  · refine List.Pairwise.filter _ ?_
    refine List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h e => h ?_)
    exact congrArg BitVec.toFin e
  · rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, rfl⟩, h⟩⟩

end Leaf
