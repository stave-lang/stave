import A64Run.VMemO
import A64Run.AtomO
import A64Run.FanO
import A64Run.KnowTail
import A64Run.GotSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive CallAt (u : Fn) (base : BitVec 64) (pc : Nat) (t : State) : Prop
  | call (g : Nat) : u.code[pc]? = some (.call g) → u.callees[g]? = none → t.pc = pcOf base (pc + 1) → CallAt u base pc t
  | tail (g : Nat) : u.code[pc]? = some (.tail g) → u.callees[g]? = none → CallAt u base pc t
  | reg (w : BitVec 32) (i : Instr) (rn : Reg) : u.code[pc]? = some (.word w) → decode w = some i → viaReg i = some rn →
      t.pc = pcOf base (pc + 1) → CallAt u base pc t
  | out (w : BitVec 32) (rn : Reg) : u.code[pc]? = some (.word w) → decode w = some (.br rn) → u.outs.contains pc = true → CallAt u base pc t

theorem via_out {u : Fn} {pc : Nat} {i : Instr} {rn : Reg} (h : viaReg i = some rn) : outReg u pc i = some rn := by
  cases i <;> simp only [viaReg, reduceCtorEq] at h
  exact h

def Trace (u : Fn) (base : BitVec 64) : State → List Answer → State → Prop
  | s, [], v => ∃ i, runN i s = some v
  | s, a :: l, v => (∃ i t pc, runN i s = some t ∧ CallAt u base pc t ∧ Said a t ∧ Trace u base t l v) ∨
      ∃ i t, runN i s = some t ∧ Shown a t ∧ Trace u base t l v

def Heard (u : Fn) (base : BitVec 64) (s : State) (l : List Answer) : Prop := ∃ v, Trace u base s l v

theorem Trace.late {u : Fn} {base : BitVec 64} {l : List Answer} {s v w : State} {i : Nat} (hi : runN i s = some v) (h : Trace u base v l w) :
    Trace u base s l w := by
  cases l with
  | nil =>
    obtain ⟨j, hj⟩ := h
    exact ⟨i + j, by rw [runN_of hi]; exact hj⟩
  | cons a l =>
    rcases h with ⟨j, t, pc, hj, h⟩ | ⟨j, t, hj, h⟩
    · exact .inl ⟨i + j, t, pc, by rw [runN_of hi]; exact hj, h⟩
    · exact .inr ⟨i + j, t, by rw [runN_of hi]; exact hj, h⟩

theorem Trace.trans {u : Fn} {base : BitVec 64} {l l' : List Answer} : ∀ {s v w : State}, Trace u base s l v → Trace u base v l' w →
    Trace u base s (l ++ l') w := by
  induction l with
  | nil =>
    intro s v w h h'
    obtain ⟨i, hi⟩ := h
    exact h'.late hi
  | cons a l ih =>
    intro s v w h h'
    rcases h with ⟨j, t, pc, hj, h1, h2, h3⟩ | ⟨j, t, hj, h1, h3⟩
    · exact .inl ⟨j, t, pc, hj, h1, h2, ih h3 h'⟩
    · exact .inr ⟨j, t, hj, h1, ih h3 h'⟩

theorem Trace.run {u : Fn} {base : BitVec 64} {l : List Answer} {s v w : State} {i : Nat} (h : Trace u base s l v) (hi : runN i v = some w) :
    Trace u base s l w := by
  have := h.trans (l' := []) ⟨i, hi⟩
  rwa [List.append_nil] at this

theorem quiet_append {l l' : List Move} (h : quiet (l ++ l') = true) : quiet l = true ∧ quiet l' = true := by
  unfold quiet at *
  rwa [List.all_append, Bool.and_eq_true] at h

theorem heard_nil {u : Fn} {base : BitVec 64} {s : State} : Heard u base s [] := ⟨s, 0, rfl⟩

theorem one_step {u : Fn} {base : BitVec 64} {s t : State} (h : runN 1 s = some t) :
    (∃ i, 1 ≤ i ∧ runN i s = some t) ∧ Trace u base s [] t := ⟨⟨1, Nat.le_refl _, h⟩, 1, h⟩

theorem fast_of {img : Mem} {u : Fn} {base : BitVec 64} {callee data : Nat → BitVec 64} (hpl : Placed img base u.code callee data) {rv : RV}
    (h : stays u rv = true) : Fast img base rv := by
  have two {i j : Nat} (h : ((pageKey u i).isSome && match u.code[j]? with | some (.tabLo ..) => true | _ => false) = true) :
      (wordAt img (pcOf base i)).isSome = true ∧ (wordAt img (pcOf base j)).isSome = true := by
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · unfold pageKey at h1
      split at h1
      · rename_i hs
        obtain ⟨w, _, g1, _⟩ := hpl i _ hs
        rw [g1]; rfl
      · cases h1
    · split at h2
      · rename_i hs
        obtain ⟨⟨w, _, g1, _⟩, _⟩ := hpl j _ hs
        rw [g1]; rfl
      · cases h2
  cases rv with
  | spot a =>
    cases a with
    | code t => trivial
    | tab i j => exact two h
    | rel i j t => exact two h
    | tp => trivial
    | tpHi i =>
      have h : (match u.code[i]? with | some (.tls true ..) => true | _ => false) = true := h
      split at h
      · rename_i hs
        obtain ⟨w, _, g1, _⟩ := hpl i _ hs
        show (wordAt img (pcOf base i)).isSome = true
        rw [g1]; rfl
      · cases h
    | pg i =>
      have h : (pageKey u i).isSome = true := h
      unfold pageKey at h
      split at h
      · rename_i hs
        obtain ⟨w, _, g1, _⟩ := hpl i _ hs
        show (wordAt img (pcOf base i)).isSome = true
        rw [g1]; rfl
      · cases h
  | _ => trivial

theorem spots_of {img : Mem} {u : Fn} {base : BitVec 64} {callee data : Nat → BitVec 64} {s0 : State} (he : s0.pc = base)
    (hpl : Placed img base u.code callee data) {st : St} (h : steady u st = true) : Spots img s0.pc st := by
  unfold steady at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  rw [he]
  refine ⟨fun r => ?_, fun c hc => fast_of hpl (h.2 c hc)⟩
  by_cases h1 : getR st.regs r = .init r
  · rw [h1]; trivial
  · exact fast_of hpl (h.1 _ (getR_mem rfl h1))

theorem ask_ok {img : Mem} {u : Fn} {s0 : State} {mj M : Mem} (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj)
    {ρ : Env} {st st' : St} {m : Mem} {s s1 t : State} {room room' : Nat} {K : Shelf} (hK : K.Laws) (hF : ∀ a, InStack s0.sp u.sig.depth a → K.frame a) {hp0 : HeapB}
    (hvw : View K hp0 s0 M mj) (hr : Rel u (onMem s0 mj) ρ st m s) (hp : noPage st = true) (hst : Spots img s0.pc st)
    (ha : askSt u.zone room st = some st') (hg : Enters s s1) (hroom : u.sig.depth ≤ st.sp + room') (hc : Comes .none_ img room' K hp0 s1 t) :
    ∃ (a : Answer) (mj' : Mem), Said a t ∧ st'.n = st.n + 1 ∧ Rel u (onMem s0 mj') (ρ.set st.n (.x a.r)) st' m t ∧
      Lent img s0.sp u.sig.depth (a.on M) mj' ∧ ∀ W, Pace K s0 W ⟨true, false⟩ M mj hp0 (a.on M) mj' hp0 := by
  have hmem := hg.mem
  have hsp := hg.sp
  have hreg := hg.regs
  have hlow := hg.low
  unfold askSt at ha
  split at ha
  · rename_i hcond
    obtain ⟨_, _, hzone, _⟩ := hcond
    have hzone : u.size = 0 ∨ st.sp ≤ u.lo := hzone
    cases ha
    have hdl := hw.depthLt
    have hcore := hr.core ρ (Agree.refl _ _)
    have hspe : s1.sp = bot u (onMem s0 mj) + BitVec.ofNat 64 st.sp := by rw [hsp]; exact hcore.sp
    have hhigh (i : Nat) (h1 : st.sp ≤ i) (h2 : i < u.sig.depth) :
        t.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 i) = s.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 i) := by
      rw [hc.frame _ ?_ ?_ (none_hits _ _), hmem]
      rotate_left
      · rw [hmem]
        exact hcore.mapped _ (hw.stack _ (by
          show (bot u (onMem s0 mj) + BitVec.ofNat 64 i - bot u (onMem s0 mj)).toNat < _
          rw [sub_self_add, BitVec.toNat_ofNat]
          omega))
      rw [hspe, show i = st.sp + (i - st.sp) by omega, ← add_off, sub_self_add, BitVec.toNat_ofNat]
      omega
    have hout (x : BitVec 64) (b : BitVec 8) (hx : M x = some b) : s1.mem x = some b := by
      rw [hmem]; exact lent_reads hl hr x b hx
    have hkept (x : BitVec 64) (b : BitVec 8) (hb : img x = some b) :
        (fun x => if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) x = some b := by
      show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
      have h1 := hl.code x b hb
      split
      · exact h1
      · rename_i h2
        refine hc.code x b hb ?_
        rw [hmem, hcore.out x (fun h => h2 h)]
        exact h1
    have hz : ∀ x : BitVec 64, (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth ↔ InStack s0.sp u.sig.depth x := fun _ => Iff.rfl
    have hown' : K.own t.mem hp0 := hc.own
    have hlive (x : BitVec 64) (hx : (M x).isSome = true) (h1 : (s1.mem x).isSome = true) : (t.mem x).isSome = true := by
      rcases hvw.sees x hx with h2 | h2
      · exact hc.mapped x (.inr (.inr h2)) h1
      · exact hK.mapped _ _ x hown' h2
    refine ⟨heard t, fun x => if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x,
      heard_said t, rfl, ⟨fun ρ' hρ => ?_, fun o b ho => ?_⟩, ⟨fun x b hb => ?_, fun x b hb => ?_, fun x hx => ?_⟩,
      fun W => ⟨fun _ x => ?_, fun h => (by cases h), fun x p hx => ?_, fun x hx => ?_, fun _ => ⟨fun x hx => hvw.sees x ?_, fun x p hx => ?_, hK.keep _ _ _ hown' (fun x => ?_) fun x hx => ?_⟩⟩⟩
    · obtain ⟨hag, hn⟩ := Agree.set hρ
      have hc' := hr.core ρ' hag
      refine ⟨fun r' hr' => ⟨?_, fun hh => ?_, fun b hh => (havoc_cap (getR_cap (havoc strangers st.regs) 0 (resRV st.n .x) r' b (by decide) hh).1).elim⟩, fun _ _ hx => (by cases hx),
        fun r' => ⟨?_, fun hh => ?_, fun b hh => (havoc_cap (getR_cap (havoc strangers st.regs) 0 (resRV st.n .x) (vkey r') b (by decide) hh).1).elim⟩, ?_, hc'.spLe, fun d hd => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · show RVok _ _ _ (getR (putR (havoc strangers st.regs) 0 (resRV st.n .x)) r') _
        rw [getR_put _ _ _ _ (by omega)]
        by_cases h0 : r' = 0
        · subst h0
          rw [ite_eq_left ⟨rfl, by decide⟩]
          exact res_ok (w := .x) (r := gpr t 0) rfl hn
        · rw [ite_eq_right (fun c => h0 c.1)]
          unfold havoc
          rw [getR_map _ _ _ _ (List.mem_append_left _ (List.mem_range.2 hr')), ite_eq_left (by omega)]
          split
          · rename_i hkeep
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hkeep
            rw [hc.regs r' (Deal.held_of hkeep.2), hreg r' hkeep.1]
            exact rv_on hl.code hkept (getR_plain hp r') (hst.1 r') (hc'.regs r' hr').1
          · trivial
      · obtain ⟨h9, h10, h11⟩ := havoc_held (getR_held (havoc strangers st.regs) 0 (resRV st.n .x) r' (by decide) hh).1
        rw [hc.regs r' (Deal.held_of h10), hreg r' h11]
        exact (hc'.regs r' hr').2.1 h9
      · show VOk _ _ (getR (putR (havoc strangers st.regs) 0 (resRV st.n .x)) (vkey r')) _
        rw [getR_put _ _ _ _ (by unfold vkey; omega), ite_eq_right (by unfold vkey; omega)]
        unfold havoc
        have h64 : 64 ≤ vkey r' ∧ vkey r' < 96 := by unfold vkey; omega
        have hm : vkey r' ∈ List.range 31 ++ (List.range 32).map (64 + ·) :=
          List.mem_append_right _ (List.mem_map.2 ⟨r'.toNat, List.mem_range.2 (by omega), rfl⟩)
        rw [getR_map _ _ _ _ hm, ite_eq_right (by omega)]
        split
        · rename_i hkeep
          rw [List.contains_iff_mem] at hkeep
          have h7 := hc.fregs _ (Deal.held_of hkeep) h64.1 h64.2
          rw [hlow, low64_key, low64_key] at h7
          exact v_on (lowOf_ok h7 (hc'.vec r').1)
        · trivial
      · obtain ⟨h9, h10, _⟩ := havoc_held (getR_held (havoc strangers st.regs) 0 (resRV st.n .x) (vkey r') (by decide) hh).1
        have h7 := hc.fregs _ (Deal.held_of h10) (by unfold vkey; omega) (by unfold vkey; omega)
        rw [hlow, low64_key, low64_key] at h7
        exact h7.trans ((hc'.vec r').2.1 h9)
      · rw [hc.sp]; exact hspe
      · have hd : d ∈ st.cells.filter fun c => decide (st.sp ≤ c.off) := hd
        rw [List.mem_filter, decide_eq_true_eq] at hd
        obtain ⟨⟨x, h4, h5⟩, h6, h7⟩ := hc'.cells d hd.1
        refine ⟨⟨x, rv_on hl.code hkept (cell_plain hp hd.1) (hst.2 d hd.1) h4, fun i hi => ?_⟩, h6, h7⟩
        have := hhigh (d.off + i) (by omega) (by omega)
        exact this.trans (h5 i hi)
      · exact (ite_eq_right (fun h => ha h)).symm
      · by_cases hi : (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth
        · have ha : ((if (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj a else t.mem a)).isSome = true := ha
          rw [ite_eq_left hi] at ha
          exact hc.mapped a (.inr (.inl (hF a hi))) (by rw [hmem]; exact hcore.mapped a ha)
        · have ha : ((if (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj a else t.mem a)).isSome = true := ha
          rwa [ite_eq_right hi] at ha
    · obtain ⟨h4, h5⟩ := hr.zone o b ho
      refine ⟨h4, ?_⟩
      have h6 : o = BitVec.ofNat 64 o.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have h7 : bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o = bot u (onMem s0 mj) + BitVec.ofNat 64 (u.lo + o.toNat) := by
        rw [← add_off, ← h6]
      have h8 := hw.zoneLe
      rw [← h5]
      show t.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o) = _
      rw [h7]
      exact hhigh _ (by omega) (by omega)
    · unfold Answer.on at hb
      rw [Option.map_eq_some_iff] at hb
      obtain ⟨y, h1, rfl⟩ := hb
      have h2 := (hl.off x (by rw [h1]; rfl)).1
      have h3 := hlive x (by rw [h1]; rfl) (by rw [hout x y h1]; rfl)
      obtain ⟨z, h4⟩ := Option.isSome_iff_exists.1 h3
      show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
      have h5 : ¬ (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth := h2
      rw [ite_eq_right h5, h4]
      show some z = some ((t.mem x).getD 0)
      rw [h4]
      rfl
    · exact hkept x b hb
    · refine hl.off x ?_
      unfold Answer.on at hx
      rwa [Option.isSome_map] at hx
    · unfold Answer.on
      rw [Option.isSome_map]
    · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
      split
      · exact hx
      · rename_i h2
        refine hc.mapped x p ?_
        rw [hmem, hcore.out x (fun h => h2 h)]
        exact hx
    · left
      unfold Answer.on at hx
      rwa [Option.isSome_map] at hx
    · unfold Answer.on at hx
      rwa [Option.isSome_map] at hx
    · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
      have h1 := hvw.kept x p hx
      split
      · exact h1
      · refine hc.mapped x p ?_
        rw [hmem]
        exact hcore.mapped x h1
    · by_cases hi : (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth
      · exact .inl (hF x hi)
      · exact .inr (.inr (ite_eq_right hi))
    · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
      split
      · rename_i hi
        exact hw.stack x hi
      · exact hx
  · cases ha

theorem ask_pre {img : Mem} {u : Fn} {s0 : State} {mj M : Mem} (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj)
    {ρ : Env} {st : St} {m : Mem} {s s1 : State} {room : Nat} {K : Shelf} {hp : HeapB} (hr : Rel u (onMem s0 mj) ρ st m s)
    (h16 : st.sp % 16 = 0) (hroom : u.sig.depth ≤ st.sp + room) (hz : u.size = 0 ∨ st.sp ≤ u.lo) (hg : Enters s s1)
    (hV : View K hp s0 M mj) (hap : ∀ a b, img a = some b → ¬ InStack s0.sp u.sig.depth a) :
    Meant .none_ hp s1 = true ∧ Ready img room (K.has hp) K.stays .none_ s0 s1 :=
  deal_pre (D := .none_) (as := []) (vs := []) (hp := hp) hw hl hV.sees hr hg (Nat.zero_le _) h16 hroom hz rfl rfl rfl rfl hap hV.kept

def Fn.dealOf (u : Fn) (g : Nat) : Deal := (u.deal g).getD .none_

inductive SiteOf (u : Fn) (base : BitVec 64) (s s1 : State) : Nat → Prop
  | call (pc g : Nat) : (u.code[pc]? = some (.call g) ∨ u.code[pc]? = some (.tail g)) → u.callees[g]? = none → s.pc = pcOf base pc →
      runN 1 s = some s1 → SiteOf u base s s1 g
  | reg (pc : Nat) (w : BitVec 32) (i : Instr) (rn : Reg) : u.code[pc]? = some (.word w) → decode w = some i → outReg u pc i = some rn →
      s.pc = pcOf base pc → runN 1 s = some s1 → SiteOf u base s s1 (regBase + pc)

structure Hands (u : Fn) (base : BitVec 64) (sS : State) (g : Nat) (s1 t : State) (a : BitVec 64) : Prop where
  site : ∃ i s, runN i sS = some s ∧ SiteOf u base s s1 g
  ends : ∃ k, runN k s1 = some t ∧ Firsts s1 k
  pc : t.pc = gpr s1 30
  sp : t.sp = s1.sp
  block : inBlock ((u.dealOf g).given s1.mem noMem ((u.dealOf g).seen s1) (gpr t 0)) a = true

def Leaves (u : Fn) (base : BitVec 64) (s : State) (pc : Nat) : Prop :=
  ∃ i v v1 g hp, runN i s = some v ∧ v.pc = pcOf base pc ∧ SiteOf u base v v1 g ∧ (u.dealOf g).gone = true ∧ Meant (u.dealOf g) hp v1 = true

def Stuck (u : Fn) (base : BitVec 64) (s : State) (e : Halt) : Prop := e.stops = true ∧ ∀ pc, e = .gone pc → Leaves u base s pc

theorem Leaves.run {u : Fn} {base : BitVec 64} {i pc : Nat} {s t : State} (h : runN i s = some t) (hl : Leaves u base t pc) : Leaves u base s pc := by
  obtain ⟨j, v, v1, g, hp, h1, h2⟩ := hl
  exact ⟨i + j, v, v1, g, hp, by rw [runN_of h]; exact h1, h2⟩

theorem Stuck.run {u : Fn} {base : BitVec 64} {i : Nat} {s t : State} {e : Halt} (h : runN i s = some t) (hs : Stuck u base t e) : Stuck u base s e :=
  ⟨hs.1, fun pc he => (hs.2 pc he).run h⟩

def Held (u : Fn) (base : BitVec 64) (sS : State) (M : Mem) (s : State) (a : BitVec 64) : Prop :=
  (M a).isSome = true ∨ ∃ g s1 t j, Hands u base sS g s1 t a ∧ runN j t = some s

structure Told (img : Mem) (at_ : BitVec 64) (room : Nat) (free : Loose) (K : Shelf) (sS : State) (D : Deal) : Prop where
  may : free.f = true
  heap : D.heapy = true → free.h = true
  obeys : Obeys img at_ room sS K D

structure Told1 (img : Mem) (at_ : BitVec 64) (room : Nat) (free : Loose) (K : Shelf) (sS : State) (D : Deal) : Prop where
  may : free.f = true
  heap : D.heapy = true → free.h = true
  obeys : Returns1 img at_ room sS K D

theorem fails_stop {u : Fn} {base : BitVec 64} {s : State} {l : List Move} {n : Nat} {ρ : Env} {M : Mem} (h : Fails M ρ n l) {m : Mem} {hp : HeapB} (t : List Answer) :
    ∃ e, runs l ⟨n, ρ, M, [] ++ t, m, hp⟩ = .error e ∧ Stuck u base s e := by
  obtain ⟨pc, h1⟩ := h t m hp
  exact ⟨_, h1, rfl, fun _ h => by cases h⟩

structure Two (st : St) (ρ' : Env) (n : Nat) (a : Answer) : Prop where
  n : n = st.n + 2
  r : ρ' st.n = .x a.r
  d : ρ' (st.n + 1) = .x a.d

theorem two_of {st st' : St} {ρ : Env} {a : Answer} {t : State} (h1 : st'.n = st.n + 1) (hd : a.d = low64 t 0) :
    Two st ((ρ.set st.n (.x a.r)).set st'.n (.x ((vreg t 0#5).setWidth 64))) (gotD st' 0#5).n a := by
  have hne : Nat.beq st.n (st.n + 1) = false := Bool.eq_false_iff.2 fun c => by
    have := Nat.eq_of_beq_eq_true c; omega
  refine ⟨by show st'.n + 1 = _; omega, ?_, ?_⟩
  · rw [h1]; simp [Env.set, hne]
  · rw [h1, hd]; simp [Env.set]; rfl

theorem own_on {u : Fn} {s0 : State} {mj M : Mem} (hw : World u (onMem s0 mj)) {K : Shelf} (hK : K.Laws) (hF : ∀ a, InStack s0.sp u.sig.depth a → K.frame a)
    {hp : HeapB} (hV : View K hp s0 M mj) {ρ : Env} {st : St} {m : Mem} {s s1 : State} (hr : Rel u (onMem s0 mj) ρ st m s) (hg : Enters s s1) : K.own s1.mem hp := by
  have hcore := hr.core ρ (Agree.refl _ _)
  rw [hg.mem]
  refine hK.keep _ _ _ hV.own (fun a => ?_) hcore.mapped
  by_cases h : InStack s0.sp u.sig.depth a
  · exact .inl (hF a h)
  · exact .inr (.inr (hcore.out a h))

theorem ask_move {img : Mem} {u : Fn} {s0 : State} {mj M : Mem} (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj)
    {room : Nat} {K : Shelf} (hK : K.Laws) (hF : ∀ a, InStack s0.sp u.sig.depth a → K.frame a) {hp : HeapB} (hV : View K hp s0 M mj) (hap : ∀ a b, img a = some b → ¬ InStack s0.sp u.sig.depth a)
    {ρ : Env} {st st' : St} {m : Mem} {s s1 : State} (hr : Rel u (onMem s0 mj) ρ st m s) (hpg : noPage st = true) (hsy : Spots img s0.pc st)
    (hst : askSt u.zone room st = some st') (hg : Enters s s1)
    (hob : K.own s1.mem hp → Ready img room (K.has hp) K.stays .none_ s0 s1 → Meant .none_ hp s1 = true → ∃ k t, runN k s1 = some t ∧ (Deal.none_.back.hands = true → Firsts s1 k) ∧ Comes .none_ img (s0.sp - s1.sp).toNat K hp s1 t)
    (pc g : Nat) :
    ∃ (a : Answer) (ρ' : Env) (M' mj' : Mem) (k : Nat) (t : State), (∀ l, (Move.ask pc g).run ⟨st.n, ρ, M, a :: l, m, hp⟩ = .ok ⟨(gotD st' 0#5).n, ρ', M', l, m, hp⟩) ∧
      runN k s1 = some t ∧ Comes .none_ img (s0.sp - s1.sp).toNat K hp s1 t ∧ Said a t ∧ Two st ρ' (gotD st' 0#5).n a ∧ Rel u (onMem s0 mj') ρ' (gotD st' 0#5) m t ∧ Lent img s0.sp u.sig.depth M' mj' ∧
      ∀ W, Pace K s0 W ⟨true, false⟩ M mj hp M' mj' hp := by
  have hst' := hst
  unfold askSt at hst'
  split at hst'
  · rename_i hc
    obtain ⟨h1, h2⟩ := ask_pre (room := room) hw hl hr hc.1 hc.2.1 hc.2.2.1 hg hV hap
    obtain ⟨k, t, hk, _, hcm⟩ := hob (own_on hw hK hF hV hr hg) h2 h1
    obtain ⟨a, mj', n0, n1, k1, k2, k3⟩ := ask_ok hw hl hK hF hV hr hpg hsy hst hg (room_of hw hr hg) hcm
    refine ⟨a, _, _, mj', k, t, fun l => ?_, hk, hcm, n0, two_of n1 n0.2.1, know_ok k1 0#5, k2, k3⟩
    have h9 := n0.2.1
    simp only [Move.run, n1, gotD, h9]
    rfl
  · cases hst'

theorem deal_move {img : Mem} {u : Fn} {s0 : State} {mj M : Mem} (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj)
    {room : Nat} {K : Shelf} (hK : K.Laws) (hF : ∀ a, InStack s0.sp u.sig.depth a → K.frame a) {W : State → BitVec 64 → Prop} {hp : HeapB} (hV : View K hp s0 M mj) (hap : ∀ a b, img a = some b → ¬ InStack s0.sp u.sig.depth a)
    {ρ : Env} {st st' : St} {m : Mem} {s s1 : State} (hr : Rel u (onMem s0 mj) ρ st m s) (hpg : noPage st = true) (hsy : Spots img s0.pc st) {D : Deal} {as : List Given}
    (hst : dealSt u.zone room st D = some (st', as)) (hg : Enters s s1)
    (hob : D.gone = false → K.own s1.mem hp → Ready img room (K.has hp) K.stays D s0 s1 → Meant D hp s1 = true → ∃ k t, runN k s1 = some t ∧ (D.back.hands = true → Firsts s1 k) ∧ Comes D img (s0.sp - s1.sp).toNat K hp s1 t)
    (hadd : ∀ k t, runN k s1 = some t → Firsts s1 k → t.pc = gpr s1 30 → t.sp = s1.sp →
      ∀ a, inBlock (D.given s1.mem noMem (D.seen s1) (gpr t 0)) a = true → W t a)
    (pc g : Nat) :
    (∃ (a : Answer) (ρ' : Env) (M' mj' m' : Mem) (hp' : HeapB) (k : Nat) (t : State),
      (∀ l, (Move.deal pc g D (u.lo - st.sp) as).run ⟨st.n, ρ, M, a :: l, m, hp⟩ = .ok ⟨(gotD st' 0#5).n, ρ', M', l, m', hp'⟩) ∧
      runN k s1 = some t ∧ Comes D img (s0.sp - s1.sp).toNat K hp s1 t ∧ Said a t ∧ Two st ρ' (gotD st' 0#5).n a ∧ Rel u (onMem s0 mj') ρ' (gotD st' 0#5) m' t ∧ Lent img s0.sp u.sig.depth M' mj' ∧
      Pace K s0 (W t) ⟨true, D.heapy⟩ M mj hp M' mj' hp') ∨
    ∀ l, ∃ e, (Move.deal pc g D (u.lo - st.sp) as).run ⟨st.n, ρ, M, l, m, hp⟩ = .error e ∧ e.stops = true ∧ ∀ p, e = .gone p → p = pc ∧ D.gone = true ∧ Meant D hp s1 = true := by
  obtain ⟨h16, hroom, hzone, h8, hga, _⟩ := dealSt_inv hst
  cases hall : D.all M m (as.map (Given.ev ρ)) with
  | none => exact .inr fun l => ⟨.outside pc, by simp only [Move.run, hall], rfl, fun _ h => by cases h⟩
  | some vs =>
    cases hown : D.ownOk M m vs with
    | false => exact .inr fun l => ⟨.inner, by simp only [Move.run, hall, hown, Bool.false_eq_true, ite_false], rfl, fun _ h => by cases h⟩
    | true =>
      cases hlent : D.lentOk M m hp vs with
      | false => exact .inr fun l => ⟨.outside pc, by simp only [Move.run, hall, hlent, hown, Bool.false_eq_true, ite_false, ite_true], rfl, fun _ h => by cases h⟩
      | true =>
        obtain ⟨h1, h2⟩ := deal_pre hw hl hV.sees hr hg h8 h16 hroom hzone hga hall hlent hown hap hV.kept
        cases hgo : D.gone with
        | true => exact .inr fun l => ⟨.gone pc, by simp only [Move.run, hall, hlent, hown, hgo, ite_true], rfl, fun p h => by cases h; exact ⟨rfl, rfl, h1⟩⟩
        | false =>
          obtain ⟨k, t, hk, hfst, hcm⟩ := hob hgo (own_on hw hK hF hV hr hg) h2 h1
          obtain ⟨n0, n1, mj', k1, k2, k3⟩ := deal_ok hw hl hK hF hV hr hpg hsy hst hg (room_of hw hr hg) hcm hall hlent hown (W := W t) (fun a ha => hadd k t hk (hfst (given_hands ha)) hcm.pc hcm.sp a ha)
          refine .inl ⟨heard t, _, _, mj', _, D.heap M m hp vs (heard t), k, t, fun l => ?_, hk, hcm, heard_said t, two_of n1 rfl, know_ok k1 0#5, k2, k3⟩
          simp only [Move.run, hall, hlent, hown, hgo, n0, Bool.false_eq_true, ite_false, ite_true, n1, gotD]
          rfl

theorem enters_link (s : State) (tgt : BitVec 64) {s1 : State} (h : (s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc tgt = s1) :
    Enters s s1 ∧ gpr s1 30 = s.pc + 4#64 := by
  subst h
  refine ⟨⟨write_mem _ _ _ _, write_sp _ _ _ _, fun r hr => gpr_write_ne s 30#5 .x _ r hr, fun r => ?_⟩, gpr_write_self s 30#5 .x _ (by decide)⟩
  have hvr : ((s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc tgt).vregs = s.vregs := write_vregs _ _ _ _
  unfold low64 vreg
  rw [hvr]

structure Host (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (u : Fn) (C : Calls) (room : Nat) (free : Loose) (sS : State)
    (K : Shelf) (V : State → BitVec 64 → Prop) : Prop where
  su : Setup img base callee u C sS
  asks : ∀ g, (.call g ∈ u.code ∨ .tail g ∈ u.code) → u.callees[g]? = none → Told img (callee g) room free K sS (u.dealOf g)
  regs : ∀ (pc : Nat) w i rn, u.code[pc]? = some (.word w) → decode w = some i → outReg u pc i = some rn →
    Told1 img (pcOf base pc) room free K sS (u.dealOf (regBase + pc))
  few : u.callees.length ≤ outBase
  loose : u.sig.exact = false
  laws : K.Laws
  frm : ∀ a, InStack sS.sp u.sig.depth a → K.frame a
  mono : ∀ i s t a, runN i s = some t → V s a → V t a
  adds : ∀ g s1 t a, Hands u base sS g s1 t a → V t a

theorem move_mono {s : Move} {q q' : Now} (h : s.run q = .ok q') : q.n ≤ q'.n ∧ Agree q.n q'.ρ q.ρ := by
  cases s with
  | bind w r =>
    simp only [Move.run, Except.ok.injEq] at h; subst h
    exact ⟨Nat.le_succ _, (Agree.set (Agree.refl _ _)).1⟩
  | load pc l a =>
    simp only [Move.run] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_succ _, (Agree.set (Agree.refl _ _)).1⟩
    · cases h
  | store pc mw a w v =>
    simp only [Move.run] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_refl _, Agree.refl _ _⟩
    · cases h
  | ask pc g =>
    simp only [Move.run] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_add_right _ _, ((Agree.set (Agree.refl _ _)).1.le (Nat.le_succ _)).trans (Agree.set (Agree.refl _ _)).1⟩
  | deal pc g D up as =>
    simp only [Move.run] at h
    split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · simp only [Except.ok.injEq] at h; subst h
                exact ⟨Nat.le_add_right _ _, ((Agree.set (Agree.refl _ _)).1.le (Nat.le_succ _)).trans (Agree.set (Agree.refl _ _)).1⟩
              · cases h
        · cases h
      · cases h
  | live pc a =>
    simp only [Move.run] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_refl _, Agree.refl _ _⟩
  | fop w g as =>
    simp only [Move.run, Except.ok.injEq] at h; subst h
    exact ⟨Nat.le_succ _, (Agree.set (Agree.refl _ _)).1⟩
  | free =>
    simp only [Move.run] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_succ _, (Agree.set (Agree.refl _ _)).1⟩

theorem runs_mono {l : List Move} : ∀ {q q' : Now}, runs l q = .ok q' → q.n ≤ q'.n ∧ Agree q.n q'.ρ q.ρ := by
  induction l with
  | nil =>
    intro q q' h
    cases h
    exact ⟨Nat.le_refl _, Agree.refl _ _⟩
  | cons s t ih =>
    intro q q' h
    simp only [runs] at h
    cases hs : s.run q with
    | error e => rw [hs] at h; cases h
    | ok q1 =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := move_mono hs
      obtain ⟨h3, h4⟩ := ih h
      exact ⟨Nat.le_trans h1 h3, (h4.le h1).trans h2⟩

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {room : Nat} {free : Loose} {sS : State} {K : Shelf} {V : State → BitVec 64 → Prop}

theorem Host.on (h : Host img base callee u C room free sS K V) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hm : ∀ a, InStack sS.sp u.sig.depth a → (mj a).isSome = true) : Setup img base callee u (C.on M) (onMem sS mj) := by
  refine ⟨h.su.placed, h.su.entry, hl.code, h.su.apart, h.su.al, h.su.codeLt, h.su.heads, fun g c hc => ?_,
    ⟨h.su.world.spAl, hm, h.su.world.depthLt, h.su.world.depthAl, h.su.world.zoneLe, h.su.world.exact⟩, h.su.flt⟩
  have h1 := h.su.calls g c hc
  have h2 : g < outBase := by
    have := h.few
    rcases Nat.lt_or_ge g u.callees.length with h3 | h3
    · omega
    · rw [List.getElem?_eq_none h3] at hc; cases hc
  have h3 : (C.on M).p c.sig.ret g = C.p c.sig.ret g := by
    funext as
    show (if g < outBase then _ else _) = _
    rw [ite_eq_left h2]
  rw [h3]
  exact h1

theorem world_on (hh : Host img base callee u C room free sS K V) {mj mj' M M' : Mem} {hp hp' : HeapB} {W : BitVec 64 → Prop} (hw : World u (onMem sS mj))
    (hs : Pace K sS W free M mj hp M' mj' hp') : World u (onMem sS mj') :=
  ⟨hw.spAl, fun x hx => hs.mapped x (.inr (.inl (hh.frm x hx))) (hw.stack x hx), hw.depthLt, hw.depthAl, hw.zoneLe, hw.exact⟩


theorem tail_done {img : Mem} {u : Fn} {room : Nat} {sS : State} {K : Shelf} {hp : HeapB} {D : Deal} {mj mj' : Mem} {ρ ρ' : Env} {st st' : St}
    {m m' : Mem} {s s1 t : State} (hr : Rel u (onMem sS mj) ρ st m s) (hdep : st.sp = u.sig.depth) (hr30 : getR st.regs 30 = .init 30)
    (hkeep : ∀ r, r ∈ u.sig.keep → D.held.contains r = true ∧ (getR st.regs r = .init r ∨ getR st.regs (r + 128) = .init r))
    (hent : Enters s s1) (h31 : gpr s1 30 = gpr s 30) (hc : Comes D img room K hp s1 t) (hr' : Rel u (onMem sS mj') ρ' st' m' t) (a : Answer)
    (ha : Said a t) : Done u (onMem sS mj') t (of64 u.sig.ret (if u.sig.fret then a.d else a.r)) := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hcore' := hr'.core ρ' (Agree.refl _ _)
  have hspe : s1.sp = sS.sp := by
    rw [hent.sp, hcore.sp, hdep]
    unfold bot bottom
    exact BitVec.sub_add_cancel _ _
  have h30 : gpr s1 30 = gpr sS 30 := by
    rw [h31]
    have := (hcore.regs 30 (by decide)).1
    rw [hr30] at this
    exact this.trans (keyReg_lt _ (by decide))
  refine ⟨by rw [ha.1, ha.2.1]; cases u.sig.ret <;> cases u.sig.fret <;> rfl,
    hc.pc.trans h30, hc.sp.trans hspe, fun r hrk => ?_, fun r hrk h64 h96 => ?_, hcore'.out, hcore'.mapped⟩
  · obtain ⟨hstr, hrr⟩ := hkeep r hrk
    have hstr : r ∈ D.held := by simpa [List.contains_iff_mem] using hstr
    have hsame : gpr s1 r = gpr s r := by
      by_cases h30' : r = 30
      · rw [h30', h31]
      · exact hent.regs r h30'
    rw [hc.regs r hstr, hsame]
    by_cases hlt : r < 31
    · rcases hrr with hrr | hrr
      · have h1 := (hcore.regs r hlt).1
        rw [hrr] at h1
        exact h1.trans (keyReg_lt _ (by omega))
      · exact (hcore.regs r hlt).2.1 hrr
    · rw [gpr_ge _ _ (by omega), gpr_ge _ _ (by omega)]
  · obtain ⟨hstr, hrr⟩ := hkeep r hrk
    have hstr : r ∈ D.held := by simpa [List.contains_iff_mem] using hstr
    rw [hc.fregs r hstr h64 h96, hent.low]
    let vr : Reg := BitVec.ofNat 5 (r - 64)
    have hvkey : vkey vr = r := by
      unfold vkey
      show 64 + (BitVec.ofNat 5 (r - 64)).toNat = r
      rw [BitVec.toNat_ofNat]
      omega
    rcases hrr with hrr | hrr
    · have h1 := (hcore.vec vr).1
      rw [hvkey, hrr] at h1
      show (vreg s vr).setWidth 64 = low64 sS (r - 64)
      exact h1
    · have h1 := (hcore.vec vr).2.1 (by rw [hvkey]; exact hrr)
      show (vreg s vr).setWidth 64 = (vreg sS vr).setWidth 64
      exact h1

theorem var_two {st : St} {ρ' : Env} {n : Nat} {a : Answer} (h : Two st ρ' n a) (w : Width) (fr : Bool) :
    (E.var w (if fr then st.n + 1 else st.n)).ev ρ' w = of64 w (if fr then a.d else a.r) := by
  have ev_var (idx : Nat) (x : BitVec 64) (h : ρ' idx = .x x) : (E.var w idx).ev ρ' w = of64 w x := by
    cases w <;> simp [E.ev, h, Val.at32, Val.at64, of32, of64] <;> rfl
  cases fr with
  | true => exact ev_var _ _ h.d
  | false => exact ev_var _ _ h.r

theorem tailAt_ok (hh : Host img base callee u C room free sS K V) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s s1 : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc g : Nat} {st : St} {ρ : Env} {m : Mem} {l0 : List Move} {b : Blk}
    (hcall : ∀ t, CallAt u base pc t) (hsite : SiteOf u base s s1 g) (hstep : runN 1 s = some s1) (hent : Enters s s1) (h31 : gpr s1 30 = gpr s 30)
    (hmay : free.f = true) (hheap : (u.dealOf g).heapy = true → free.h = true)
    (hob : (u.dealOf g).gone = false → K.own s1.mem hp0 → Ready img room (K.has hp0) K.stays (u.dealOf g) sS s1 → Meant (u.dealOf g) hp0 s1 = true →
      ∃ k t, runN k s1 = some t ∧ ((u.dealOf g).back.hands = true → Firsts s1 k) ∧ Comes (u.dealOf g) img (sS.sp - s1.sp).toNat K hp0 s1 t)
    (h : tailBlk u pc st g l0 = .ok b)
    (hr : Rel u (onMem sS mj) ρ st m s) (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ mv, b = ⟨l0 ++ [mv], .ret (.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n))⟩ ∧ mv.mark = some false ∧
      ((∃ (a : Answer) (n' : Nat) (ρ' : Env) (M' mj' m' : Mem) (hp' : HeapB) (i : Nat) (t : State) (r : BitVec u.sig.ret.bits), free.f = true ∧
        (∀ l, runs [mv] ⟨st.n, ρ, M, a :: l, m, hp0⟩ = .ok ⟨n', ρ', M', l, m', hp'⟩) ∧ 1 ≤ i ∧ runN i s = some t ∧ Trace u base s [a] t ∧
        Done u (onMem sS mj') t r ∧ (E.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n)).ev ρ' u.sig.ret = r ∧
        Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V t) free M mj hp0 M' mj' hp') ∨
      ∀ l, ∃ e, runs [mv] ⟨st.n, ρ, M, l, m, hp0⟩ = .error e ∧ Stuck u base s e) := by
  have hu := hh.on hl hw.stack
  obtain ⟨data, hpl, _⟩ := hu.placed
  obtain ⟨i, hi⟩ := hre
  have hV1 : View K hp0 sS M mj := hV
  unfold tailBlk at h
  split at h
  · rename_i hD
    rw [show u.dealOf g = .none_ by unfold Fn.dealOf; rw [hD]; rfl] at hob hheap
    split at h
    · rename_i htok
      cases h
      simp only [tailAskOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at htok
      obtain ⟨⟨⟨⟨⟨⟨hpg, hsd⟩, hdep⟩, hsp16⟩, hr30⟩, hkeep⟩, hhid⟩ := htok
      simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hkeep
      have hst : askSt u.bare.zone room st = some (afterCall st askSig) :=
        ite_eq_left ⟨hsp16, by show u.sig.depth ≤ st.sp + room; omega, .inl rfl, hhid⟩
      obtain ⟨a, ρ', M', mj', k, t, e1, hk, e2, e3, e7, e4, e5, e6⟩ := ask_move (world_bare hw) hl hh.laws hh.frm hV1 hh.su.apart (rel_bare hr) hpg (spots_of hu.entry hpl hsd) hst hent
        (hob rfl) pc g
      have hrun : runN (1 + k) s = some t := by rw [runN_of hstep]; exact hk
      have e8 (l : List Answer) : (Move.ask pc g).run ⟨st.n, ρ, M, a :: l, m, hp0⟩ = .ok ⟨(gotD (afterCall st askSig) 0#5).n, ρ', M', l, m, hp0⟩ := by
        have h9 := e1 l
        simp only [Move.run, Except.ok.injEq, Now.mk.injEq] at h9
        obtain ⟨h9, h10, h11, _⟩ := h9
        simp only [Move.run, h9, h10, h11]
      exact ⟨_, rfl, rfl, .inl ⟨a, _, ρ', M', mj', m, hp0, 1 + k, t, _, hmay, fun l => (by rw [runs, e8]; rfl), by omega, hrun,
        .inl ⟨1 + k, t, pc, hrun, hcall t, e3, 0, rfl⟩, tail_done (rel_bare hr) hdep hr30 (fun r h => ⟨List.contains_iff_mem.2 (Deal.held_of (List.contains_iff_mem.1 (hkeep r h).1)), (hkeep r h).2⟩) hent h31 e2 e4 a e3, var_two e7 _ _, e5,
        (e6 _).weak (fun _ => hmay) (fun h => by cases h)⟩⟩
    · cases h
  · rename_i D hD
    have hDe : u.dealOf g = D := by unfold Fn.dealOf; rw [hD]; rfl
    rw [hDe] at hob hheap
    split at h
    · rename_i htok
      split at h
      · rename_i as has
        split at h
        · cases h
        · rename_i hval
          have hval : ∀ a, a ∈ as → isOwn (some a) = false := by simpa using hval
          cases h
          simp only [tailDealOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at htok
          obtain ⟨⟨⟨⟨⟨⟨hpg, hsd⟩, hdep⟩, hsp16⟩, hr30⟩, hkeep⟩, h8⟩ := htok
          simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hkeep
          have hst : dealSt u.bare.zone room st D = some (_, as) :=
            (ite_eq_left ⟨hsp16, by show u.sig.depth ≤ st.sp + room; omega, .inl rfl, h8⟩).trans (by rw [giveAll_bare _ _ _ has hval]; rfl)
          have hup : u.bare.lo - st.sp = 0 := Nat.zero_sub _
          have hmv := deal_move (W := V) (world_bare hw) hl hh.laws hh.frm hV1 hh.su.apart (rel_bare hr) hpg (spots_of hu.entry hpl hsd) hst hent hob
            (fun k t h1 h2 h3 h4 a h5 => hh.adds g s1 t a ⟨⟨i, s, hi, hsite⟩, ⟨k, h1, h2⟩, h3, h4, by rw [hDe]; exact h5⟩) pc g
          rw [hup] at hmv
          rcases hmv with ⟨a, ρ', M', mj', m', hp', k, t, e1, hk, e2, e3, e7, e4, e5, e6⟩ | e1
          · have hrun : runN (1 + k) s = some t := by rw [runN_of hstep]; exact hk
            obtain ⟨y, hy⟩ := (deal_run_z m noMem hval).2 a
            exact ⟨_, rfl, rfl, .inl ⟨a, _, ρ', M', mj', y, hp', 1 + k, t, _, hmay, fun l => (by rw [runs, hy l _ (e1 l)]; rfl), by omega, hrun,
              .inl ⟨1 + k, t, pc, hrun, hcall t, e3, 0, rfl⟩, tail_done (rel_bare hr) hdep hr30 hkeep hent h31 e2 e4 a e3, var_two e7 _ _, e5,
              e6.weak (fun _ => hmay) hheap⟩⟩
          · refine ⟨_, rfl, rfl, .inr fun l => ?_⟩
            obtain ⟨e, e2, e3, e4⟩ := e1 l
            exact ⟨e, by simp only [runs, (deal_run_z m noMem hval).1 l e e2], e3, fun p h => by
              obtain ⟨rfl, h2, h3⟩ := e4 p h
              exact ⟨0, s, s1, g, _, rfl, hpc, hsite, by rw [hDe]; exact h2, by rw [hDe]; exact h3⟩⟩
      · cases h
    · cases h

theorem tailO_ok (hh : Host img base callee u C room free sS K V) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc g : Nat} {st : St} {ρ : Env} {m : Mem} {l0 : List Move} {b : Blk}
    (hcode : u.code[pc]? = some (.tail g)) (hnone : u.callees[g]? = none) (h : tailBlk u pc st g l0 = .ok b)
    (hr : Rel u (onMem sS mj) ρ st m s) (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ mv, b = ⟨l0 ++ [mv], .ret (.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n))⟩ ∧ mv.mark = some false ∧
      ((∃ (a : Answer) (n' : Nat) (ρ' : Env) (M' mj' m' : Mem) (hp' : HeapB) (i : Nat) (t : State) (r : BitVec u.sig.ret.bits), free.f = true ∧
        (∀ l, runs [mv] ⟨st.n, ρ, M, a :: l, m, hp0⟩ = .ok ⟨n', ρ', M', l, m', hp'⟩) ∧ 1 ≤ i ∧ runN i s = some t ∧ Trace u base s [a] t ∧
        Done u (onMem sS mj') t r ∧ (E.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n)).ev ρ' u.sig.ret = r ∧
        Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V t) free M mj hp0 M' mj' hp') ∨
      ∀ l, ∃ e, runs [mv] ⟨st.n, ρ, M, l, m, hp0⟩ = .error e ∧ Stuck u base s e) := by
  have hu := hh.on hl hw.stack
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨data, hpl, _⟩ := hu.placed
  have hdeal := hh.asks g (.inr (List.mem_of_getElem? hcode)) hnone
  obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
  have hload := word_loaded g1 (loaded hu hcore)
  rw [← hpc] at hload g3
  have hs := next1_word hal hload g2
  generalize hs1 : s.setPc (callee g) = s1
  have hstep : runN 1 s = some s1 := by
    refine one (hs.trans ?_)
    show StepOut.next (s.setPc (s.pc + (imm.signExtend 64 <<< 2))) = _
    rw [g3, hs1]
  have hent : Enters s s1 := by rw [← hs1]; exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  have h31 : gpr s1 30 = gpr s 30 := by rw [← hs1]; rfl
  have hre0 := hre
  obtain ⟨i, hi⟩ := hre
  have hre1 : runN (i + 1) sS = some s1 := by rw [runN_of hi]; exact hstep
  have hsite : SiteOf u base s s1 g := .call pc g (.inr hcode) hnone hpc hstep
  exact tailAt_ok hh hl hw hV (fun _ => .tail g hcode hnone) hsite hstep hent h31 hdeal.may hdeal.heap
    (fun hg => hdeal.obeys hg (i + 1) s1 _ hre1 (by rw [← hs1]; rfl)) h hr hpc hre0

theorem outO_ok (hh : Host img base callee u C room free sS K V) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc : Nat} {st : St} {ρ : Env} {m : Mem} {l0 : List Move} {b : Blk}
    {w : BitVec 32} {rn : Reg} (hcode : u.code[pc]? = some (.word w)) (hd : decode w = some (.br rn)) (hout : u.outs.contains pc = true)
    (h : tailBlk u pc st (regBase + pc) l0 = .ok b)
    (hr : Rel u (onMem sS mj) ρ st m s) (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ mv, b = ⟨l0 ++ [mv], .ret (.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n))⟩ ∧ mv.mark = some false ∧
      ((∃ (a : Answer) (n' : Nat) (ρ' : Env) (M' mj' m' : Mem) (hp' : HeapB) (i : Nat) (t : State) (r : BitVec u.sig.ret.bits), free.f = true ∧
        (∀ l, runs [mv] ⟨st.n, ρ, M, a :: l, m, hp0⟩ = .ok ⟨n', ρ', M', l, m', hp'⟩) ∧ 1 ≤ i ∧ runN i s = some t ∧ Trace u base s [a] t ∧
        Done u (onMem sS mj') t r ∧ (E.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n)).ev ρ' u.sig.ret = r ∧
        Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V t) free M mj hp0 M' mj' hp') ∨
      ∀ l, ∃ e, runs [mv] ⟨st.n, ρ, M, l, m, hp0⟩ = .error e ∧ Stuck u base s e) := by
  have hu := hh.on hl hw.stack
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨data, hpl, _⟩ := hu.placed
  have hvia : outReg u pc (.br rn) = some rn := by
    unfold outReg
    rw [hout]
    rfl
  have hdeal := hh.regs pc w _ rn hcode hd hvia
  have hload := word_loaded (by exact hpl pc _ hcode) (loaded hu hcore)
  rw [← hpc] at hload
  have hs := next1_word hal hload hd
  generalize hs1 : s.setPc (s.readGpr rn .x) = s1
  have hstep : runN 1 s = some s1 := one (hs.trans (congrArg StepOut.next hs1))
  have hent : Enters s s1 := by rw [← hs1]; exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  have h31 : gpr s1 30 = gpr s 30 := by rw [← hs1]; rfl
  obtain ⟨i, hi⟩ := hre
  exact tailAt_ok hh hl hw hV (fun _ => .out w rn hcode hd hout) (.reg pc w _ rn hcode hd hvia hpc hstep) hstep hent h31 hdeal.may hdeal.heap
    (fun hg => hdeal.obeys hg i s s1 _ hi hpc hstep) h hr hpc ⟨i, hi⟩

theorem regCall_ok (hh : Host img base callee u C room free sS K V) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem}
    {w : BitVec 32} {i : Instr} {rn : Reg} (hp : noPage st = true) (hsy : Spots img sS.pc st) (hcode : u.code[pc]? = some (.word w)) (hd : decode w = some i)
    (hvia : viaReg i = some rn) (hs : step s = execInstr s w i)
    (h : regCall u room pc st rn = some (st', l)) (hr : Rel u (onMem sS mj) ρ st m s)
    (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  have hdeal := hh.regs pc w i rn hcode hd (via_out hvia)
  have hi : i = .blr rn := by
    cases i <;> simp only [viaReg, reduceCtorEq, Option.some.injEq] at hvia
    rw [hvia]
  subst hi
  unfold regCall at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  by_cases h0 : e.ev ρ .x = 0#64
  · have hlive (l' : List Move) (t : List Answer) : ∃ e', runs (.live pc e :: l') ⟨st.n, ρ, M, [] ++ t, m, hp0⟩ = .error e' ∧ Stuck u base s e' :=
      ⟨.outside pc, by rw [runs, show (Move.live pc e).run ⟨st.n, ρ, M, [] ++ t, m, hp0⟩ = .error (.outside pc) from ite_eq_left (beq_iff_eq.2 h0)], rfl, fun _ h => by cases h⟩
    refine ⟨[], fits_nil, .inr ⟨heard_nil, fun t => ?_⟩⟩
    split at h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      cases h
      exact hlive _ t
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      cases h
      exact hlive _ t
  · have hlive (l' : List Move) (q : Now) (hq : q.ρ = ρ) : runs (.live pc e :: l') q = runs l' q := by
      rw [runs, show (Move.live pc e).run q = .ok q from ite_eq_right (fun h => h0 (by rw [hq] at h; exact beq_iff_eq.1 h))]
    generalize hs1 : (s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (s.readGpr rn .x) = s1
    have hstep : runN 1 s = some s1 := one (hs.trans (congrArg StepOut.next hs1))
    obtain ⟨hent, g30⟩ := enters_link s _ hs1
    obtain ⟨i, hi⟩ := hre
    have hV1 : View K hp0 sS M mj := hV
    have hsite : SiteOf u base s s1 (regBase + pc) := .reg pc w _ rn hcode hd (via_out hvia) hpc hstep
    split at h
    · rename_i hD
      rw [show u.dealOf (regBase + pc) = .none_ by unfold Fn.dealOf; rw [hD]; rfl] at hdeal
      rw [Option.map_eq_some_iff] at h
      obtain ⟨st1, h1, h⟩ := h
      cases h
      obtain ⟨a, ρ', M', mj', k, t, e1, hk, e2, e3, _, e4, e5, e6⟩ := ask_move hw hl hh.laws hh.frm hV1 hh.su.apart hr hp hsy h1 hent
        (hdeal.obeys rfl i s s1 _ hi hpc hstep) pc (regBase + pc)
      have hrun : runN (1 + k) s = some t := by rw [runN_of hstep]; exact hk
      refine ⟨[a], fits_live (fits_ask rfl), .inl ⟨ρ', M', mj', t, m, hp0, fun l => ?_, ⟨⟨1 + k, by omega, hrun⟩, .inl ⟨1 + k, t, pc, hrun,
        .reg w _ rn hcode hd hvia (by rw [e2.pc, g30, hpc, pc_next]), e3, 0, rfl⟩⟩, e4, e5, (e6 _).weak (fun _ => hdeal.may) (fun h => by cases h), ?_⟩⟩
      · rw [hlive _ _ rfl]
        simp only [List.singleton_append, runs, e1]
      · rw [e2.pc, g30, hpc, pc_next]
    · rename_i D hD
      have hDe : u.dealOf (regBase + pc) = D := by unfold Fn.dealOf; rw [hD]; rfl
      rw [hDe] at hdeal
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨st1, as⟩, h1, h⟩ := h
      cases h
      rcases deal_move (W := V) hw hl hh.laws hh.frm hV1 hh.su.apart hr hp hsy h1 hent (fun hg => hdeal.obeys hg i s s1 _ hi hpc hstep)
          (fun k t h1 h2 h3 h4 a h5 => hh.adds (regBase + pc) s1 t a ⟨⟨i, s, hi, hsite⟩, ⟨k, h1, h2⟩, h3, h4, by rw [hDe]; exact h5⟩) pc (regBase + pc) with
        ⟨a, ρ', M', mj', m', hp', k, t, e1, hk, e2, e3, _, e4, e5, e6⟩ | e1
      · have hrun : runN (1 + k) s = some t := by rw [runN_of hstep]; exact hk
        refine ⟨[a], fits_live (fits_ask rfl), .inl ⟨ρ', M', mj', t, m', hp', fun l => ?_, ⟨⟨1 + k, by omega, hrun⟩, .inl ⟨1 + k, t, pc, hrun,
          .reg w _ rn hcode hd hvia (by rw [e2.pc, g30, hpc, pc_next]), e3, 0, rfl⟩⟩, e4, e5, e6.weak (fun _ => hdeal.may) hdeal.heap, ?_⟩⟩
        · rw [hlive _ _ rfl]
          simp only [List.singleton_append, runs, e1]
        · rw [e2.pc, g30, hpc, pc_next]
      · refine ⟨[], fits_nil, .inr ⟨heard_nil, fun l => ?_⟩⟩
        obtain ⟨e, e2, e3, e4⟩ := e1 l
        exact ⟨e, by rw [hlive _ _ rfl]; simp only [List.nil_append, runs, e2], e3, fun p h => by
          obtain ⟨rfl, h2, h3⟩ := e4 p h
          exact ⟨0, s, s1, _, _, rfl, hpc, hsite, by rw [hDe]; exact h2, by rw [hDe]; exact h3⟩⟩

theorem atom_step (hK : K.Laws) {base : BitVec 64} {M mj : Mem} (hw : World u (onMem sS mj)) (hl : Lent img sS.sp u.sig.depth M mj) (free : Loose) (W : State → BitVec 64 → Prop) (hp0 : HeapB)
    {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem} {s : State} (hr : Rel u (onMem sS mj) ρ st m s) {a : Atom}
    (h : movesA u.zone pc st a = some (st', l)) (hst : Spots img sS.pc st') (hpc : s.pc = pcOf base pc) (hx : ∀ t, execAtom s a = some t → runN 1 s = some t)
    (htry : a.tries = true → ∃ w, s.readU32 s.pc = some w ∧ triesAt w = true) (hdr : a.drops = true → ∃ w, s.readU32 s.pc = some w ∧ dropsAt w = true) :
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (W s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  rcases movesA_ok hw hl ⟨false, false⟩ hr h hst hdr with ⟨s', as0, h1, h2, h3, h4, ρ', M', mj', m', h5, h6, h7, h8⟩ | h1
  · have hr1 := hx _ h1
    refine ⟨as0, fits_mono (fun h => ⟨0, s, rfl, h.1, htry h.2⟩) h3, .inl ⟨ρ', M', mj', advance s', m', hp0, fun t => h5 t hp0, ⟨⟨1, Nat.le_refl _, hr1⟩, ?_⟩, h6.pc _, h7, (h8 _).pace hK free, ?_⟩⟩
    · rcases h4 with rfl | ⟨b, rfl, hb⟩
      · exact ⟨1, hr1⟩
      · exact .inr ⟨1, advance s', hr1, hb, 0, rfl⟩
    · show s'.pc + 4#64 = _
      rw [h2, hpc, pc_next]
  · exact ⟨[], fits_nil, .inr ⟨heard_nil, fails_stop h1⟩⟩

theorem calm_page {u : Fn} {pc : Nat} {st : St} (h : (noPage st || tame u pc) = true) (ht : tame u pc = false) : noPage st = true := by
  rw [ht, Bool.or_false] at h
  exact h

theorem tame_no {u : Fn} {pc : Nat} {x : Slot} (h : u.code[pc]? = some x) (hx : ∀ w, x ≠ .word w) : tame u pc = false := by
  unfold tame
  rw [h]
  split
  · rename_i w e
    cases e
    exact absurd rfl (hx w)
  · rfl

theorem spot_base {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hcore : Core u ρ s0 st s) {rn : Reg} {a : Spot}
    (hreg : getR st.regs rn.toNat = .spot a) (hrn : rn ≠ 31#5) : s.readGprSp rn .x = spotV s0 a := by
  have hrn' : rn.toNat < 31 := toNat_lt hrn
  have h5 := (hcore.regs rn.toNat hrn').1
  rw [hreg] at h5
  have h6 : gpr s rn.toNat = spotV s0 a := h5
  rw [← h6]
  unfold State.readGprSp gpr
  rw [dite_eq_left hrn', dite_eq_left hrn']
  rfl

theorem lowAt_of {s : State} {i : Nat} {w : BitVec 32} {op : AddSubOp} {wd : Width} {rd rn : Reg} {imm : BitVec 12} {hi : Bool}
    (h : s.readU32 (pcOf s.pc i) = some w) (hd : decode w = some (.addSubImm op wd rd rn imm hi)) : lowAt s i = imm.setWidth 64 := by
  unfold lowAt
  rw [h]
  dsimp only [Option.bind_some]
  rw [hd]

theorem add_exec {s : State} {w : BitVec 32} {rd rn : Reg} {imm : BitVec 12} {hi : Bool} (hrd : rd ≠ 31#5) :
    execInstr s w (.addSubImm .add .x rd rn imm hi) =
      .next (advance (s.writeGpr rd .x (s.readGprSp rn .x + if hi then imm.setWidth 64 <<< 12 else imm.setWidth 64))) := by
  have hres (a b : BitVec 64) : evalAddSub .add .x a b = (a + b, none) := rfl
  simp only [execInstr, hres, AddSubOp.setsFlags, Bool.false_eq_true, ite_false]
  rw [writeGprSp_eq _ _ _ _ hrd]

theorem tp_read {img : Mem} {base : BitVec 64} {u : Fn} {sS : State} {M mj : Mem} {free : Loose} {K : Shelf} {W : State → BitVec 64 → Prop} {st : St} {ρ : Env} {m : Mem} {s : State}
    {pc : Nat} {w : BitVec 32} {i : Instr} {rt : Reg}
    (hr : Rel u (onMem sS mj) ρ st m s) (hal : s.pc.toNat % 4 = 0) (hload : s.readU32 s.pc = some w) (hd : decode w = some i) (htp : tpReg i = some rt)
    (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) (hl : Lent img sS.sp u.sig.depth M mj) (hp0 : HeapB) :
    ∃ as0 : List Answer, Fits (Ahead s) ([] : List Move) as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs [] ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' { st with regs := putR st.regs rt.toNat (.spot .tp) } m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (W s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs [] ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  obtain ⟨rfl, hrt⟩ : i = .mrs rt .tpidr_el0 ∧ rt ≠ 31#5 := by
    unfold tpReg at htp
    split at htp
    · split at htp
      · cases htp
      · rename_i h
        cases htp
        exact ⟨rfl, h⟩
    · cases htp
  obtain ⟨j, hj⟩ := hre
  have hv : tpOf s = tpOf sS := runN_tp hj
  have hrel := gpr_put_rv (rd := rt) (rv := .spot .tp) (x := tpOf s) hr fun ρ' hρ => (show tpOf s = spotV (onMem sS mj) .tp from hv)
  refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rt .x (tpOf s)), m, hp0,
    fun _ => rfl, one_step (one ((next1_word hal hload hd).trans rfl)), hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
  show (s.writeGpr _ _ _).pc + 4#64 = _
  rw [write_pc, hpc, pc_next]

theorem tls_hi {img : Mem} {base : BitVec 64} {callee data : Nat → BitVec 64} {u : Fn} {C : Calls} {sS : State} {M mj : Mem} {free : Loose} {K : Shelf} {W : State → BitVec 64 → Prop}
    {st : St} {ρ : Env} {m : Mem} {s : State} {pc : Nat} {rd rn : Reg} {k : Nat}
    (hu : Setup img base callee u C (onMem sS mj)) (hpl : Placed img base u.code callee data) (hcode : u.code[pc]? = some (.tls true rd rn k))
    (hr : Rel u (onMem sS mj) ρ st m s) (hcond : getR st.regs rn.toNat = .spot .tp ∧ rd ≠ 31#5 ∧ rn ≠ 31#5) (hal : s.pc.toNat % 4 = 0)
    (hpc : s.pc = pcOf base pc) (hl : Lent img sS.sp u.sig.depth M mj) (hp0 : HeapB) :
    ∃ as0 : List Answer, Fits (Ahead s) ([] : List Move) as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs [] ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' { st with regs := putR st.regs rd.toNat (.spot (.tpHi pc)) } m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (W s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs [] ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  obtain ⟨hreg, hrd, hrn⟩ := hcond
  have hcore := hr.core ρ (Agree.refl _ _)
  obtain ⟨w, imm, g1, g2⟩ := hpl pc _ hcode
  have hload := word_loaded g1 (loaded hu hcore)
  rw [← hpc] at hload
  have hlow : lowAt (onMem sS mj) pc = imm.setWidth 64 := lowAt_of (by rw [hu.entry]; exact word_loaded g1 hu.code) g2
  have hrel := gpr_put_rv (rd := rd) (rv := .spot (.tpHi pc)) (x := s.readGprSp rn .x + (imm.setWidth 64 <<< 12)) hr fun ρ' hρ => by
    show _ = tpOf (onMem sS mj) + (lowAt (onMem sS mj) pc <<< 12)
    rw [hlow, spot_base hcore hreg hrn]
    rfl
  refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (s.readGprSp rn .x + (imm.setWidth 64 <<< 12))), m, hp0,
    fun _ => rfl, one_step (one ((next1_word hal hload g2).trans (add_exec hrd))), hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
  show (s.writeGpr _ _ _).pc + 4#64 = _
  rw [write_pc, hpc, pc_next]

theorem tls_lo {img : Mem} {base : BitVec 64} {callee data : Nat → BitVec 64} {u : Fn} {C : Calls} {sS : State} {M mj : Mem} {free : Loose} {K : Shelf} {W : State → BitVec 64 → Prop}
    {st : St} {ρ : Env} {m : Mem} {s : State} {pc : Nat} {rd rn : Reg} {k i g0 : Nat} {e : E} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)}
    (hu : Setup img base callee u C (onMem sS mj)) (hsc : ∀ a b, img a = some b → sS.mem a = some b) (hse : sS.pc = base)
    (hpl : Placed img base u.code callee data) (hd : GData gs gmap data) (ht : TlsAt u gs gmap sS) (hgat : GAt g0 gs gmap st.n ρ)
    (hcode : u.code[pc]? = some (.tls false rd rn k))
    (hr : Rel u (onMem sS mj) ρ st m s) (hreg : getR st.regs rn.toNat = .spot (.tpHi i)) (he : gmapExpr g0 gmap k = some e)
    (hcond : hiSlot u i k = true ∧ rd ≠ 31#5 ∧ rn ≠ 31#5) (hal : s.pc.toNat % 4 = 0)
    (hpc : s.pc = pcOf base pc) (hl : Lent img sS.sp u.sig.depth M mj) (hp0 : HeapB) :
    ∃ as0 : List Answer, Fits (Ahead s) ([] : List Move) as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs [] ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' { st with regs := putR st.regs rd.toNat (.full e) } m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (W s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs [] ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  obtain ⟨hhi, hrd, hrn⟩ := hcond
  have hcore := hr.core ρ (Agree.refl _ _)
  obtain ⟨rd', rn', hhi⟩ : ∃ rd' rn', u.code[i]? = some (.tls true rd' rn' k) := by
    unfold hiSlot at hhi
    split at hhi
    · rename_i rd' rn' k' hs
      have := eq_of_beq hhi
      subst this
      exact ⟨rd', rn', hs⟩
    · cases hhi
  obtain ⟨w, imm, g1, g2⟩ := hpl pc _ hcode
  obtain ⟨w', imm', g1', g2'⟩ := hpl i _ hhi
  have hload := word_loaded g1 (loaded hu hcore)
  rw [← hpc] at hload
  have hl1 : lowAt sS pc = imm.setWidth 64 := lowAt_of (by rw [hse]; exact word_loaded g1 hsc) g2
  have hl2 : lowAt sS i = imm'.setWidth 64 := lowAt_of (by rw [hse]; exact word_loaded g1' hsc) g2'
  have hl3 : lowAt (onMem sS mj) i = imm'.setWidth 64 := lowAt_of (by rw [hu.entry]; exact word_loaded g1' hu.code) g2'
  have hval : s.readGprSp rn .x + imm.setWidth 64 = data k := by
    have he' := he
    unfold gmapExpr at he'
    rw [Option.map_eq_some_iff] at he'
    obtain ⟨⟨m, off⟩, hf, _⟩ := he'
    have hmem := gmapFind_mem hf
    rw [hd k m off hmem, ← ht i pc _ _ _ _ k m off hhi hcode hmem, hl1, hl2, spot_base hcore hreg hrn]
    show tpOf (onMem sS mj) + (lowAt (onMem sS mj) i <<< 12) + _ = _
    rw [hl3]
    rfl
  have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k) hr fun ρ' hρ => by
    obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
    exact ⟨hx.symm, hw'.symm⟩
  refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (data k)), m, hp0,
    fun _ => rfl, one_step (one ((next1_word hal hload g2).trans ((add_exec hrd).trans (by rw [← hval]; rfl)))), hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
  show (s.writeGpr _ _ _).pc + 4#64 = _
  rw [write_pc, hpc, pc_next]

theorem step_okG (hh : Host img base callee u C room free sS K V) {data : Nat → BitVec 64}
    (hpl : Placed img base u.code callee data) (hval : Holds img u.data data) {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)}
    (hd : GData gs gmap data) (ht : TlsAt u gs gmap sS) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem}
    (h : stepOutG u room g0 gmap pc st = some (st', l)) (hr : Rel u (onMem sS mj) ρ st m s) (hgat : GAt g0 gs gmap st.n ρ)
    (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  have hu := hh.on hl hw.stack
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  unfold stepOutG at h
  split at h
  · rename_i hp
    rw [Bool.and_eq_true] at hp
    obtain ⟨hp, hsteady⟩ := hp
    have hst : Spots img sS.pc st := spots_of hu.entry hpl hsteady
    split at h
    · rename_i w hcode
      have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hcode) (loaded hu hcore)
      rw [← hpc] at hload
      split at h
      · rename_i i hd'
        split at h
        · rename_i a ha
          obtain ⟨h, hst'⟩ := Option.filter_eq_some_iff.1 h
          exact atom_step hh.laws hw hl free V hp0 hr h (spots_of hu.entry hpl hst') hpc (fun s' h1 => next1_atom hal hload hd' ha h1)
            (fun h => ⟨w, hload, tries_word hd' ha h⟩) fun h => ⟨w, hload, drops_word hd' ha h⟩
        split at h
        · rename_i hpac
          cases h
          refine ⟨[], fits_nil, ?_⟩
          left
          refine ⟨ρ, M, mj, advance s, m, hp0, fun _ => rfl, one_step (runN1_pac hal hload hd' hpac), hr.pc _, hl, Pace.refl _ _ _ _, ?_⟩
          show s.pc + 4#64 = _
          rw [hpc, pc_next]
        split at h
        · rename_i rt htp
          cases h
          exact tp_read hr hal hload hd' htp hpc hre hl hp0
        · split at h
          · rename_i rn hvia
            split at h
            · rename_i hnp
              exact regCall_ok hh hl hw hV hnp hst hcode hd' hvia (next1_word hal hload hd') h hr hpc hre
            · cases h
          obtain ⟨h, hst'⟩ := Option.filter_eq_some_iff.1 h
          refine ⟨[], fits_nil, ?_⟩
          rcases movesOf_ok hw hl ⟨false, false⟩ hr h (spots_of hu.entry hpl hst') w with ⟨s', h1, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h1
          · left
            refine ⟨ρ', M', mj', advance s', m', hp0, fun t => h3 t hp0, one_step (one ((next1_word hal hload hd').trans h1)), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩
            show s'.pc + 4#64 = _
            rw [h2, hpc, pc_next]
          · exact .inr ⟨heard_nil, fails_stop h1⟩
      · rename_i hd'
        split at h
        · rename_i d hdm
          obtain ⟨h, hst'⟩ := Option.filter_eq_some_iff.1 h
          refine ⟨[], fits_nil, ?_⟩
          rcases movesD_ok hw hl ⟨false, false⟩ hr h (spots_of hu.entry hpl hst') with ⟨s', h1, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h1
          · left
            refine ⟨ρ', M', mj', advance s', m', hp0, fun t => h3 t hp0, one_step (next1_dm hal hload hd' hdm h1), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩
            show s'.pc + 4#64 = _
            rw [h2, hpc, pc_next]
          · exact .inr ⟨heard_nil, fails_stop h1⟩
        · rename_i hdm
          split at h
          · rename_i v hv
            refine ⟨[], fits_nil, ?_⟩
            obtain ⟨h, hst'⟩ := Option.filter_eq_some_iff.1 h
            rcases movesV_ok hw hl ⟨false, false⟩ hr h (spots_of hu.entry hpl hst') with ⟨s', h1, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h1
            · left
              refine ⟨ρ', M', mj', advance s', m', hp0, fun t => h3 t hp0, one_step (next1_vec hal hload hd' hdm hv h1), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · exact .inr ⟨heard_nil, fails_stop h1⟩
          · rename_i hv
            split at h
            · rename_i a ha
              unfold lax at ha
              split at ha
              · rename_i hn
                rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none] at hn
                obtain ⟨h, hst'⟩ := Option.filter_eq_some_iff.1 h
                exact atom_step hh.laws hw hl free V hp0 hr h (spots_of hu.entry hpl hst') hpc (fun s' h1 => next1_relaxed hal hload hd' hdm hv hn.1 hn.2 ha h1)
                  (fun h => ⟨w, hload, tries_lax hd' ha h⟩) fun h => ⟨w, hload, drops_lax hd' ha h⟩
              · cases ha
            split at h
            · rename_i d ha
              unfold fans at ha
              split at ha
              · rename_i hn
                simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hn
                refine ⟨[], fits_nil, ?_⟩
                obtain ⟨h, hst'⟩ := Option.filter_eq_some_iff.1 h
                rcases movesS_ok hw hl ⟨false, false⟩ hr h (spots_of hu.entry hpl hst') with ⟨s', h1, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h1
                · left
                  refine ⟨ρ', M', mj', advance s', m', hp0, fun t => h3 t hp0, one_step (next1_fan hal hload hd' hdm hv hn.1.1 hn.1.2 hn.2 ha h1), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩
                  show s'.pc + 4#64 = _
                  rw [h2, hpc, pc_next]
                · exact .inr ⟨heard_nil, fails_stop h1⟩
              · cases ha
            refine ⟨[], fits_nil, ?_⟩
            obtain ⟨s', h1, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ := movesF_ok hl ⟨false, false⟩ hr h
            left
            refine ⟨ρ', M', mj', advance s', m', hp0, fun t => h3 t hp0, one_step (next1_fp hal hload hd' hdm hv h1), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩
            show s'.pc + 4#64 = _
            rw [h2, hpc, pc_next]
    · rename_i g hcode
      split at h
      · rename_i hnone
        have hdeal := hh.asks g (.inl (List.mem_of_getElem? hcode)) hnone
        obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
        have hload := word_loaded g1 (loaded hu hcore)
        rw [← hpc] at hload g3
        have hs := next1_word hal hload g2
        generalize hs1 : (s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (callee g) = s1
        have hstep : runN 1 s = some s1 := by
          refine one (hs.trans ?_)
          show StepOut.next ((s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (s.pc + (imm.signExtend 64 <<< 2))) = _
          rw [g3, hs1]
        obtain ⟨hent, g30⟩ := enters_link s (callee g) hs1
        obtain ⟨i, hi⟩ := hre
        have hre1 : runN (i + 1) sS = some s1 := by rw [runN_of hi]; exact hstep
        have hV1 : View K hp0 sS M mj := hV
        have hsite : SiteOf u base s s1 g := .call pc g (.inl hcode) hnone hpc hstep
        split at h
        · rename_i hD
          rw [show u.dealOf g = .none_ by unfold Fn.dealOf; rw [hD]; rfl] at hdeal
          rw [Option.map_eq_some_iff] at h
          obtain ⟨st1, h1, h⟩ := h
          cases h
          obtain ⟨a, ρ', M', mj', k, t, e1, hk, e2, e3, _, e4, e5, e6⟩ := ask_move hw hl hh.laws hh.frm hV1 hh.su.apart hr (calm_page hp (tame_no hcode nofun)) hst h1 hent
            (hdeal.obeys rfl (i + 1) s1 _ hre1 (by rw [← hs1]; rfl)) pc g
          have hrun : runN (1 + k) s = some t := by rw [runN_of hstep]; exact hk
          refine ⟨[a], fits_ask rfl, .inl ⟨ρ', M', mj', t, m, hp0, fun l => ?_, ⟨⟨1 + k, by omega, hrun⟩, .inl ⟨1 + k, t, pc, hrun,
            .call g hcode hnone (by rw [e2.pc, g30, hpc, pc_next]), e3, 0, rfl⟩⟩, e4, e5, (e6 _).weak (fun _ => hdeal.may) (fun h => by cases h), ?_⟩⟩
          · simp only [List.singleton_append, runs, e1]
          · rw [e2.pc, g30, hpc, pc_next]
        · rename_i D hD
          have hDe : u.dealOf g = D := by unfold Fn.dealOf; rw [hD]; rfl
          rw [hDe] at hdeal
          rw [Option.map_eq_some_iff] at h
          obtain ⟨⟨st1, as⟩, h1, h⟩ := h
          cases h
          rcases deal_move (W := V) hw hl hh.laws hh.frm hV1 hh.su.apart hr (calm_page hp (tame_no hcode nofun)) hst h1 hent (fun hg => hdeal.obeys hg (i + 1) s1 _ hre1 (by rw [← hs1]; rfl))
              (fun k t h1 h2 h3 h4 a h5 => hh.adds g s1 t a ⟨⟨i, s, hi, hsite⟩, ⟨k, h1, h2⟩, h3, h4, by rw [hDe]; exact h5⟩) pc g with
            ⟨a, ρ', M', mj', m', hp', k, t, e1, hk, e2, e3, _, e4, e5, e6⟩ | e1
          · have hrun : runN (1 + k) s = some t := by rw [runN_of hstep]; exact hk
            refine ⟨[a], fits_ask rfl, .inl ⟨ρ', M', mj', t, m', hp', fun l => ?_, ⟨⟨1 + k, by omega, hrun⟩, .inl ⟨1 + k, t, pc, hrun,
              .call g hcode hnone (by rw [e2.pc, g30, hpc, pc_next]), e3, 0, rfl⟩⟩, e4, e5, e6.weak (fun _ => hdeal.may) hdeal.heap, ?_⟩⟩
            · simp only [List.singleton_append, runs, e1]
            · rw [e2.pc, g30, hpc, pc_next]
          · refine ⟨[], fits_nil, .inr ⟨heard_nil, fun l => ?_⟩⟩
            obtain ⟨e, e2, e3, e4⟩ := e1 l
            exact ⟨e, by simp only [List.nil_append, runs, e2], e3, fun p h => by
              obtain ⟨rfl, h2, h3⟩ := e4 p h
              exact ⟨0, s, s1, g, _, rfl, hpc, hsite, by rw [hDe]; exact h2, by rw [hDe]; exact h3⟩⟩
      · cases h
    · rename_i rd k hcode
      split at h
      · rename_i e he
        split at h
        · cases h
        · rename_i hrd
          cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload g3
          have hrel := gpr_put_rv (rd := rd) (rv := .gpage k e) (x := pageOf s.pc + (imm.signExtend 64 <<< 12)) hr fun ρ' hρ => by
            show pageOf s.pc + (imm.signExtend 64 <<< 12) = pageOf (e.ev ρ' .x)
            rw [g3, (gmapExpr_ok hd hgat he hρ).1]
          refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (pageOf s.pc + (imm.signExtend 64 <<< 12))), m, hp0,
            fun _ => rfl, one_step (one (next1_word hal hload g2)), hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
          show (s.writeGpr _ _ _).pc + 4#64 = _
          rw [write_pc, hpc, pc_next]
      · split at h
        · cases h
        · rename_i hrd
          cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload
          have hpage : pageAt (onMem sS mj) pc = pageOf (pcOf base pc) + (imm.signExtend 64 <<< 12) := by
            unfold pageAt
            rw [hu.entry, word_loaded g1 hu.code, Option.bind_some, g2]
          have hrel := gpr_put_rv (rd := rd) (rv := .spot (.pg pc)) (x := pageOf s.pc + (imm.signExtend 64 <<< 12)) hr fun ρ' hρ => by
            show pageOf s.pc + (imm.signExtend 64 <<< 12) = pageAt (onMem sS mj) pc
            rw [hpage, hpc]
          refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (pageOf s.pc + (imm.signExtend 64 <<< 12))), m, hp0,
            fun _ => rfl, one_step (one (next1_word hal hload g2)), hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
          show (s.writeGpr _ _ _).pc + 4#64 = _
          rw [write_pc, hpc, pc_next]
    · rename_i rt rn g k hcode
      split at h
      · rename_i i hreg
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨e, he, h⟩ := h
        split at h
        · rename_i hcond
          obtain ⟨hkey, hrt, hrn⟩ := hcond
          cases h
          have hv := (hcore.regs rn.toNat (toNat_lt hrn)).1
          rw [hreg] at hv
          have hrel := gpr_put_rv (rd := rt) (rv := .full e) (x := data k) hr fun ρ' hρ => by
            obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
            exact ⟨hx.symm, hw'.symm⟩
          refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rt .x (data k)), m, hp0,
            fun _ => rfl, one_step (one (gotLo_step hu.entry hu.code hpl (loaded hu hcore) hal hpc hcode hkey hrn hv)), hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
          show (s.writeGpr _ _ _).pc + 4#64 = _
          rw [write_pc, hpc, pc_next]
        · cases h
      · cases h
    · rename_i rd rn k hcode
      split at h
      · rename_i k' e hreg
        split at h
        · rename_i hcond
          obtain ⟨rfl, he, hrd, hrn⟩ := hcond
          cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload
          have hev := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
          have hbase := gpage_base hcore hreg hrn hev
          have hres : evalAddSub .add .x (s.readGprSp rn .x) (imm.setWidth 64) = (data k', none) := by
            rw [hbase, g3]
            show (pageOf (data k') + (data k' &&& 0xfff#64), none) = (data k', none)
            rw [page_low]
          have hstep : runN 1 s = some (advance (s.writeGpr rd .x (data k'))) := by
            refine one ((next1_word hal hload g2).trans ?_)
            simp only [execInstr, hres, AddSubOp.setsFlags, Bool.false_eq_true, ite_false]
            rw [writeGprSp_eq _ _ _ _ hrd]
          have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k') hr fun ρ' hρ => by
            obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
            exact ⟨hx.symm, hw'.symm⟩
          refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (data k')), m, hp0,
            fun _ => rfl, one_step hstep, hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
          show (s.writeGpr _ _ _).pc + 4#64 = _
          rw [write_pc, hpc, pc_next]
        · cases h
      · cases h
    · rename_i rd k hcode
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      split at h
      · cases h
      · rename_i hrd
        cases h
        obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
        have hload := word_loaded g1 (loaded hu hcore)
        rw [← hpc] at hload g3
        have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k) hr fun ρ' hρ => by
          obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
          exact ⟨hx.symm, hw'.symm⟩
        refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (data k)), m, hp0,
          fun _ => rfl, one_step (one ((next1_word hal hload g2).trans (by rw [adr_exec, g3]))), hrel.pc _, hl, Pace.refl _ _ _ _, ?_⟩⟩
        show (s.writeGpr _ _ _).pc + 4#64 = _
        rw [write_pc, hpc, pc_next]
    · rename_i op rt rn k hcode
      split at h
      · rename_i k' e hreg
        split at h
        · rename_i hcond
          obtain ⟨rfl, he, hrn⟩ := hcond
          have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
          have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
          have hev : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' e = ev64 ρ e ∧ wbVal ρ' none = wbVal ρ none :=
            fun ρ' hρ => ⟨(gmapExpr_ok hd hgat he hρ).1.trans hev0.symm, rfl⟩
          have hbase := gpage_base hcore hreg hrn hev0
          cases op with
          | ldr mw sg wd =>
            cases sg with
            | false =>
              dsimp only at h
              split at h
              · rename_i hwd
                have hwd : wd = mw.toWidth := by simpa [beq_iff_eq] using hwd
                subst hwd
                cases h
                obtain ⟨w, imm, g1, g2, g3⟩ := (hpl pc _ hcode).2
                have hload := word_loaded g1 (loaded hu hcore)
                rw [← hpc] at hload
                have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                  simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
                rcases load_one (l := ⟨mw, false, mw.toWidth⟩) (rt := rt) (wb := none) hl ⟨false, false⟩ hr pc (fun _ _ e => by cases e) hev with
                  ⟨x, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h2
                · refine ⟨[], fits_nil, .inl ⟨ρ', M', mj', advance (s.writeGpr rt mw.toWidth x), m', hp0, fun t => h3 t hp0,
                    one_step (one ((next1_word hal hload g2).trans (ldr_exec haddr rfl h2 w))), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩⟩
                  show (s.writeGpr _ _ _).pc + 4#64 = _
                  rw [write_pc, hpc, pc_next]
                · exact ⟨[], fits_nil, .inr ⟨heard_nil, fails_stop h2⟩⟩
              · cases h
            | true =>
              cases h
              obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload
              have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
              rcases load_one (l := ⟨mw, true, wd⟩) (rt := rt) (wb := none) hl ⟨false, false⟩ hr pc (fun _ _ e => by cases e) hev with
                ⟨x, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h2
              · refine ⟨[], fits_nil, .inl ⟨ρ', M', mj', advance (s.writeGpr rt wd x), m', hp0, fun t => h3 t hp0,
                  one_step (one ((next1_word hal hload g2).trans (ldrs_exec haddr rfl h2 w))), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩⟩
                show (s.writeGpr _ _ _).pc + 4#64 = _
                rw [write_pc, hpc, pc_next]
              · exact ⟨[], fits_nil, .inr ⟨heard_nil, fails_stop h2⟩⟩
          | str mw wd =>
            dsimp only at h
            split at h
            · rename_i hwd
              have hwd : wd = mw.toWidth := by simpa [beq_iff_eq] using hwd
              subst hwd
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨v, hv, h⟩ := h
              cases h
              obtain ⟨w, imm, g1, g2, g3⟩ := (hpl pc _ hcode).2
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload
              have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
              have hval := store_reg hr hv
              cases hpu : push M mw (ev64 ρ e) (zx mw.toWidth (v.ev ρ mw.toWidth)) with
              | none => exact ⟨[], fits_nil, .inr ⟨heard_nil, fun ans => ⟨.outside pc, by simp only [runs, Move.run, hpu], rfl, fun _ h => by cases h⟩⟩⟩
              | some M' =>
                have hmap := (push_some hpu).1
                obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl ⟨false, false⟩ hr (calm_page hp (tame_no hcode nofun)) hst hpu
                refine ⟨[], fits_nil, .inl ⟨ρ, M', _, advance (writeMem s mw (ev64 ρ e) (s.readGpr rt mw.toWidth)), m, hp0,
                  fun ans => by simp only [List.nil_append, runs, Move.run, hpu],
                  one_step (one ((next1_word hal hload g2).trans (str_exec haddr rfl (checked hl hr hmap) w))),
                  ?_, p2, (p3 _).pace hh.laws free, ?_⟩⟩
                · rw [← hval]; exact p1.pc _
                · show (writeMem _ _ _ _).pc + 4#64 = _
                  rw [writeMem_pc, hpc, pc_next]
            · cases h
          | fldr =>
            cases h
            obtain ⟨w, imm, g1, g2, g3, g4⟩ := hpl pc _ hcode
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload
            have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
              simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
              rw [show imm.setWidth 64 <<< MemWidth.scale .x = data k' &&& 0xfff#64 from g4, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
            rcases load_oneD (rt := rt) (wb := none) hl ⟨false, false⟩ hr pc (fun _ _ e => by cases e) hev with
              ⟨x, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h2
            · have h2 : readMem s .x (ev64 ρ e) = some x := h2
              refine ⟨[], fits_nil, .inl ⟨ρ', M', mj', advance (putD s rt x), m', hp0, fun t => h3 t hp0,
                one_step (next1_dm hal hload g2 g3 (by simp only [execDM, haddr, h2, Option.map_some]; rfl)), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩⟩
              show s.pc + 4#64 = _
              rw [hpc, pc_next]
            · exact ⟨[], fits_nil, .inr ⟨heard_nil, fails_stop h2⟩⟩
          | fstr =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨v, hv, h⟩ := h
            cases h
            obtain ⟨w, imm, g1, g2, g3, g4⟩ := hpl pc _ hcode
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload
            have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
              simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
              rw [show imm.setWidth 64 <<< MemWidth.scale .x = data k' &&& 0xfff#64 from g4, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
            have hval := store_d hr hv
            cases hpu : push M .x (ev64 ρ e) (zx .x (v.ev ρ .x)) with
            | none => exact ⟨[], fits_nil, .inr ⟨heard_nil, fun ans => ⟨.outside pc, by simp only [runs, Move.run, hpu], rfl, fun _ h => by cases h⟩⟩⟩
            | some M' =>
              have hmap := (push_some hpu).1
              obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl ⟨false, false⟩ hr (calm_page hp (tame_no hcode nofun)) hst hpu
              have hck : checkMapped s (ev64 ρ e) 8 = true := checked hl hr hmap
              refine ⟨[], fits_nil, .inl ⟨ρ, M', _, advance (writeMem s .x (ev64 ρ e) (getD64 s rt)), m, hp0,
                fun ans => by simp only [List.nil_append, runs, Move.run, hpu],
                one_step (next1_dm hal hload g2 g3 (by simp only [execDM, haddr, hck, ite_true]; rfl)),
                ?_, p2, (p3 _).pace hh.laws free, ?_⟩⟩
              · rw [← hval]; exact p1.pc _
              · show (writeMem _ _ _ _).pc + 4#64 = _
                rw [writeMem_pc, hpc, pc_next]
        · cases h
      · cases h
    · rename_i op rt k hcode
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
      have hev : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' e = ev64 ρ e ∧ wbVal ρ' none = wbVal ρ none :=
        fun ρ' hρ => ⟨(gmapExpr_ok hd hgat he hρ).1.trans hev0.symm, rfl⟩
      cases op with
      | ldr mw sg wd =>
        cases mw <;> cases sg <;> cases wd <;> try (cases h; done)
        · cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload g3
          rcases load_one (l := ⟨.w, false, .w⟩) (rt := rt) (wb := none) hl ⟨false, false⟩ hr pc (fun _ _ e => by cases e) hev with
            ⟨x, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h2
          · have h2 : readMem s .w (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact h2
            refine ⟨[], fits_nil, .inl ⟨ρ', M', mj', advance (s.writeGpr rt .w x), m', hp0, fun t => h3 t hp0,
              one_step (one ((next1_word hal hload g2).trans (ldrLit_exec h2))), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩⟩
            show (s.writeGpr _ _ _).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
          · exact ⟨[], fits_nil, .inr ⟨heard_nil, fails_stop h2⟩⟩
        · cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload g3
          rcases load_one (l := ⟨.w, true, .x⟩) (rt := rt) (wb := none) hl ⟨false, false⟩ hr pc (fun _ _ e => by cases e) hev with
            ⟨x, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h2
          · have h2 : readMemSigned s .w .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact h2
            refine ⟨[], fits_nil, .inl ⟨ρ', M', mj', advance (s.writeGpr rt .x x), m', hp0, fun t => h3 t hp0,
              one_step (one ((next1_word hal hload g2).trans (ldrswLit_exec h2))), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩⟩
            show (s.writeGpr _ _ _).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
          · exact ⟨[], fits_nil, .inr ⟨heard_nil, fails_stop h2⟩⟩
        · cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload g3
          rcases load_one (l := ⟨.x, false, .x⟩) (rt := rt) (wb := none) hl ⟨false, false⟩ hr pc (fun _ _ e => by cases e) hev with
            ⟨x, h2, ρ', M', mj', m', h3, h4, h5, h6⟩ | h2
          · have h2 : readMem s .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact h2
            refine ⟨[], fits_nil, .inl ⟨ρ', M', mj', advance (s.writeGpr rt .x x), m', hp0, fun t => h3 t hp0,
              one_step (one ((next1_word hal hload g2).trans (ldrLit_exec h2))), h4.pc _, h5, (h6 _).pace hh.laws free, ?_⟩⟩
            show (s.writeGpr _ _ _).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
          · exact ⟨[], fits_nil, .inr ⟨heard_nil, fails_stop h2⟩⟩
      | _ => cases h
    · rename_i rt rn k hcode
      split at h
      · rename_i i v hreg hv
        split at h
        · rename_i hcond
          cases h
          obtain ⟨s', q1, q2, q3, q4⟩ := dataD_step hu hpl hval hreg hv hcond.1 hcond.2 hr hpc (hpl pc _ hcode)
          exact ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance s', m, hp0, fun _ => rfl, one_step q1, q4.pc _, hl, Pace.refl _ _ _ _,
            by show s'.pc + 4#64 = _; rw [q2, hpc, pc_next]⟩⟩
        · cases h
      · cases h
    · rename_i rt rn k hcode
      split at h
      · rename_i i lo hi hreg hlo hhi
        split at h
        · rename_i hcond
          cases h
          obtain ⟨s', q1, q2, q3, q4⟩ := dataQ_step hu hpl hval hreg hlo hhi hcond.1 hcond.2 hr hpc (hpl pc _ hcode)
          exact ⟨[], fits_nil, .inl ⟨ρ, M, mj, advance s', m, hp0, fun _ => rfl, one_step q1, q4.pc _, hl, Pace.refl _ _ _ _,
            by show s'.pc + 4#64 = _; rw [q2, hpc, pc_next]⟩⟩
        · cases h
      · cases h
    · rename_i rd rn k hcode
      split at h
      · rename_i hcond
        cases h
        exact tls_hi hu hpl hcode hr hcond hal hpc hl hp0
      · cases h
    · rename_i rd rn k hcode
      split at h
      · rename_i i hreg
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨e, he, h⟩ := h
        split at h
        · rename_i hcond
          cases h
          exact tls_lo hu hh.su.code hh.su.entry hpl hd ht hgat hcode hr hreg he hcond hal hpc hl hp0
        · cases h
      · cases h
    · cases h
  · cases h

theorem write_self (s : State) (r : Reg) : s.writeGpr r .x (s.readGpr r .x) = s := by
  unfold State.writeGpr State.readGpr
  split
  · rename_i hr
    show ({ s with gprs := fun i => if i.val = r.toNat then s.gprs ⟨r.toNat, hr⟩ else s.gprs i } : State) = s
    have : (fun i : Fin 31 => if i.val = r.toNat then s.gprs ⟨r.toNat, hr⟩ else s.gprs i) = s.gprs := by
      funext i
      split
      · rename_i hi
        exact congrArg s.gprs (Fin.ext hi.symm)
      · rfl
    rw [this]
  · rfl

theorem knowQ_ok {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) (r : Reg) :
    Rel u s0 ((ρ.set st.n (.x ((vreg s r).setWidth 64))).set (st.n + 1) (.x ((vreg s r >>> 64).setWidth 64))) (gotQ st r) m s := by
  refine ⟨fun ρ' hρ => ?_, hr.zone⟩
  obtain ⟨h1, h2⟩ := Agree.set hρ
  obtain ⟨h3, h4⟩ := Agree.set h1
  have h := hr.core ρ' h3
  refine h.of_same (regs_vec h.regs r fun _ => rfl) h.fl (h.vec.set (v := vreg s r) r (fun r' => ?_) ⟨(var_ev (w := .x) h4).1, (var_ev (w := .x) h2).1⟩) h.sp h.spLe rfl rfl
  split
  · rename_i hk
    rw [BitVec.eq_of_toNat_eq hk]
  · rfl

theorem look1_ok {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) (k : Look) (M : Mem) (hp : HeapB) :
    ∃ (as0 : List Answer) (ρ' : Env), Fits (Ahead s) (look1 st k).2 as0 ∧
      (∀ t, runs (look1 st k).2 ⟨st.n, ρ, M, as0 ++ t, m, hp⟩ = .ok ⟨(look1 st k).1.n, ρ', M, t, m, hp⟩) ∧ Trace u base s as0 s ∧ Rel u s0 ρ' (look1 st k).1 m s := by
  have same : ∃ (as0 : List Answer) (ρ' : Env), Fits (Ahead s) [] as0 ∧
      (∀ t, runs [] ⟨st.n, ρ, M, as0 ++ t, m, hp⟩ = .ok ⟨st.n, ρ', M, t, m, hp⟩) ∧ Trace u base s as0 s ∧ Rel u s0 ρ' st m s :=
    ⟨[], ρ, fits_nil, fun _ => rfl, ⟨0, rfl⟩, hr⟩
  have one_ (a : Answer) (ha : Shown a s) : Trace u base s [a] s := .inr ⟨0, s, rfl, ha, 0, rfl⟩
  cases k with
  | g r =>
    by_cases hc : getR st.regs r.toNat = .junk
    · rw [show look1 st (.g r) = (got st r .x, [.free (k := false)]) from ite_eq_left hc]
      refine ⟨[shown s (s.readGpr r .x)], ρ.set st.n (.x (s.readGpr r .x)), .inr ⟨_, _, rfl, nofun, rfl⟩, fun t => rfl, one_ _ (shown_ok (.inl ⟨r, .inl rfl⟩)), ?_⟩
      have := got_ok hr r .x (s.readGpr r .x)
      rwa [write_self] at this
    · rw [show look1 st (.g r) = (st, []) from ite_eq_right hc]
      exact same
  | d r =>
    by_cases hc : getR st.regs (vkey r) = .junk
    · rw [show look1 st (.d r) = (gotD st r, [.free (k := false)]) from ite_eq_left hc]
      exact ⟨[shown s ((vreg s r).setWidth 64)], _, .inr ⟨_, _, rfl, nofun, rfl⟩, fun t => rfl, one_ _ (shown_ok (.inl ⟨r, .inr (.inl rfl)⟩)), know_ok hr r⟩
    · rw [show look1 st (.d r) = (st, []) from ite_eq_right hc]
      exact same
  | q r =>
    by_cases hc : (blank st ⟨r, false, .x⟩ || blank st ⟨r, true, .x⟩) = true
    · rw [show look1 st (.q r) = (gotQ st r, [.free (k := false), .free (k := false)]) from ite_eq_left hc]
      refine ⟨[shown s ((vreg s r).setWidth 64), shown s ((vreg s r >>> 64).setWidth 64)], _, .inr ⟨_, _, rfl, nofun, .inr ⟨_, _, rfl, nofun, rfl⟩⟩, fun t => rfl, ?_, knowQ_ok hr r⟩
      exact .inr ⟨0, s, rfl, shown_ok (.inl ⟨r, .inr (.inl rfl)⟩), one_ _ (shown_ok (.inl ⟨r, .inr (.inr rfl)⟩))⟩
    · rw [show look1 st (.q r) = (st, []) from ite_eq_right hc]
      exact same
  | fl =>
    by_cases hc : st.fl = .junk
    · rw [show look1 st (.fl) = ({ st with n := st.n + 1, fl := .raw (.var .x st.n) }, [.free (k := false)]) from ite_eq_left hc]
      refine ⟨[shown s (s.nzcv.toBitVec.setWidth 64)], ρ.set st.n (.x (s.nzcv.toBitVec.setWidth 64)), .inr ⟨_, _, rfl, nofun, rfl⟩, fun t => rfl, one_ _ (shown_ok (.inr rfl)), fun ρ' hρ => ?_, hr.zone⟩
      obtain ⟨h1, h2⟩ := Agree.set hρ
      have h := hr.core ρ' h1
      refine h.of_same h.regs (flags_of (fun _ => ?_) nofun) h.vec h.sp h.spLe rfl rfl
      show s.nzcv = Nzcv.ofBitVec (((E.var .x st.n).ev ρ' .w).setWidth 4)
      rw [← (var_ev (w := .x) h2).2]
      show s.nzcv = Nzcv.ofBitVec (((s.nzcv.toBitVec.setWidth 64).setWidth 32).setWidth 4)
      obtain ⟨n, z, c, v⟩ := s.nzcv
      cases n <;> cases z <;> cases c <;> cases v <;> rfl
    · rw [show look1 st (.fl) = (st, []) from ite_eq_right hc]
      exact same

theorem looks_ok {s0 : State} {m : Mem} {s : State} (ks : List Look) (M : Mem) (hp : HeapB) : ∀ {ρ : Env} {st : St}, Rel u s0 ρ st m s →
    ∃ (as0 : List Answer) (ρ' : Env), Fits (Ahead s) (looks st ks).2 as0 ∧
      (∀ t, runs (looks st ks).2 ⟨st.n, ρ, M, as0 ++ t, m, hp⟩ = .ok ⟨(looks st ks).1.n, ρ', M, t, m, hp⟩) ∧ Trace u base s as0 s ∧ Rel u s0 ρ' (looks st ks).1 m s := by
  induction ks with
  | nil => exact fun hr => ⟨[], _, fits_nil, fun _ => rfl, ⟨0, rfl⟩, hr⟩
  | cons k ks ih =>
    intro ρ st hr
    obtain ⟨as0, ρ1, h1, h2, h3, h4⟩ := look1_ok (base := base) hr k M hp
    obtain ⟨as1, ρ2, k1, k2, k3, k4⟩ := ih h4
    refine ⟨as0 ++ as1, ρ2, fits_join id (h2 []) h1 k1, fun t => ?_, h3.trans k3, k4⟩
    show runs ((look1 st k).2 ++ (looks (look1 st k).1 ks).2) _ = _
    rw [runs_append, List.append_assoc, h2]
    exact k2 t

theorem step_anyG (hh : Host img base callee u C room free sS K V) {data : Nat → BitVec 64}
    (hpl : Placed img base u.code callee data) (hval : Holds img u.data data) {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)}
    (hd : GData gs gmap data) (ht : TlsAt u gs gmap sS) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem}
    (h : stepAny u room g0 gmap pc st = some (st', l)) (hr : Rel u (onMem sS mj) ρ st m s) (hgat : GAt g0 gs gmap st.n ρ)
    (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  unfold stepAny at h
  split at h
  · rename_i r h1
    cases h
    exact step_okG hh hpl hval hd ht hl hw hV h1 hr hgat hpc hre
  dsimp only at h
  split at h
  · rename_i st1 l1 h1
    cases h
    obtain ⟨as0, ρ1, k1, k2, k3, k4⟩ := looks_ok (base := base) (readsAt u pc) M hp0 hr
    obtain ⟨hle, hag⟩ := runs_mono (k2 [])
    obtain ⟨as1, j1, j2⟩ := step_okG hh hpl hval hd ht hl hw hV h1 k4 (hgat.agree hag hle) hpc hre
    refine ⟨as0 ++ as1, fits_join id (k2 []) k1 j1, ?_⟩
    rcases j2 with ⟨ρ', M', mj', s', m', hp', g1, ⟨g2, gt⟩, g3⟩ | ⟨⟨v, gt⟩, g1⟩
    · refine .inl ⟨ρ', M', mj', s', m', hp', fun t => ?_, ⟨g2, k3.trans gt⟩, g3⟩
      rw [runs_append, List.append_assoc, k2]
      exact g1 t
    · refine .inr ⟨⟨v, k3.trans gt⟩, fun t => ?_⟩
      rw [runs_append, List.append_assoc, k2]
      exact g1 t
  · split at h
    · rename_i w hcode
      rw [Option.map_eq_some_iff] at h
      obtain ⟨st1, h1, h⟩ := h
      cases h
      have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hh.su.al pc
      have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hcode)
        (loaded (hh.on hl hw.stack) (hr.core ρ (Agree.refl _ _)))
      rw [← hpc] at hload
      obtain ⟨t, h2, h3, h4, h5⟩ := effAny_ok h1 hr hal hload
      refine ⟨[], fits_nil, .inl ⟨ρ, M, mj, t, m, hp0, fun t => by rw [h4]; rfl, one_step h2, h5, hl, Pace.refl _ _ _ _, ?_⟩⟩
      rw [h3, hpc, pc_next]
    · cases h

theorem step_ok (hh : Host img base callee u C room free sS K V) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem}
    (h : stepOut u room pc st = some (st', l)) (hr : Rel u (onMem sS mj) ρ st m s) (hpc : s.pc = pcOf base pc)
    (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  obtain ⟨data, hpl, hval⟩ := hh.su.placed
  exact step_okG hh hpl hval (GData.nil [] data) (TlsAt.nil u [] sS) hl hw hV h hr (GAt.nil 0 [] st.n ρ) hpc hre

theorem walk_okG (hh : Host img base callee u C room free sS K V) {data : Nat → BitVec 64}
    (hpl : Placed img base u.code callee data) (hval : Holds img u.data data) {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)}
    (hd : GData gs gmap data) (ht : TlsAt u gs gmap sS) (j : Nat) : ∀ {M mj : Mem}, Lent img sS.sp u.sig.depth M mj →
    World u (onMem sS mj) → ∀ {s : State} {hp0 : HeapB}, View K hp0 sS M mj → ∀ {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem},
    walkG u room g0 gmap j pc st = some (st', l) → Rel u (onMem sS mj) ρ st m s → GAt g0 gs gmap st.n ρ → s.pc = pcOf base pc → (∃ i, runN i sS = some s) →
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, j ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + j)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  induction j with
  | zero =>
    intro M mj hl _ s hp0 _ pc st st' l ρ m h hr _ hpc _
    cases h
    exact ⟨[], fits_nil, .inl ⟨ρ, M, mj, s, m, hp0, fun _ => rfl, ⟨⟨0, Nat.le_refl _, rfl⟩, 0, rfl⟩, hr, hl, Pace.refl _ _ _ _, hpc⟩⟩
  | succ j ih =>
    intro M mj hl hw s hp0 hV pc st st' l ρ m h hr hgat hpc hre
    unfold walkG at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨st1, l1⟩, h1, ⟨st2, l2⟩, h2, h⟩ := h
    cases h
    obtain ⟨as0, h0, h3⟩ := step_anyG hh hpl hval hd ht hl hw hV h1 hr hgat hpc hre
    rcases h3 with ⟨ρ1, M1, mj1, s1, m1, hp1, g1, ⟨⟨i1, gi, g2⟩, gt⟩, g3, g4, g5, g6⟩ | h3
    · obtain ⟨hle, hag⟩ := runs_mono (g1 [])
      obtain ⟨as1, h0', h4⟩ := ih g4 (world_on hh hw g5) (g5.next hV) h2 g3 (hgat.agree hag hle) g6 (by obtain ⟨i, hi⟩ := hre; exact ⟨i + i1, by rw [runN_of hi]; exact g2⟩)
      refine ⟨as0 ++ as1, fits_join (ahead_late g2) (g1 []) h0 h0', ?_⟩
      rcases h4 with ⟨ρ2, M2, mj2, s2, m2, hp2, k1, ⟨⟨i2, ki, k2⟩, kt⟩, k3, k4, k5, k6⟩ | ⟨kt, h4⟩
      · refine .inl ⟨ρ2, M2, mj2, s2, m2, hp2, fun t => ?_, ⟨⟨i1 + i2, by omega, by rw [runN_of g2]; exact k2⟩, gt.trans kt⟩, k3, k4, g5.trans k5 fun a => hh.mono i2 s1 s2 a k2, ?_⟩
        · rw [runs_append, List.append_assoc, g1]
          exact k1 t
        · rw [k6, show pc + 1 + j = pc + (j + 1) by omega]
      · refine .inr ⟨by obtain ⟨v, kt⟩ := kt; exact ⟨v, gt.trans kt⟩, fun t => ?_⟩
        obtain ⟨e, h5, h6⟩ := h4 t
        exact ⟨e, by rw [runs_append, List.append_assoc, g1]; exact h5, h6.run g2⟩
    · refine ⟨as0, fits_left h0, .inr ⟨h3.1, fun t => ?_⟩⟩
      have h3 := h3.2
      obtain ⟨e, he⟩ := h3 t
      exact ⟨e, by rw [runs_append, he.1], he.2⟩

theorem walk_ok (hh : Host img base callee u C room free sS K V) (j : Nat) : ∀ {M mj : Mem}, Lent img sS.sp u.sig.depth M mj →
    World u (onMem sS mj) → ∀ {s : State} {hp0 : HeapB}, View K hp0 sS M mj → ∀ {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem},
    walk u room j pc st = some (st', l) → Rel u (onMem sS mj) ρ st m s → s.pc = pcOf base pc → (∃ i, runN i sS = some s) →
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, j ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + j)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  obtain ⟨data, hpl, hval⟩ := hh.su.placed
  intro M mj hl hw s hp0 hV pc st st' l ρ m h hr hpc hre
  exact walk_okG hh hpl hval (GData.nil [] data) (TlsAt.nil u [] sS) j hl hw hV h hr (GAt.nil 0 [] st.n ρ) hpc hre

theorem walkL_ok (hh : Host img base callee u C room free sS K V) {data : Nat → BitVec 64}
    (hpl : Placed img base u.code callee data) (hval : Holds img u.data data) {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)}
    (hd : GData gs gmap data) (ht : TlsAt u gs gmap sS) (j : Nat) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {s : State} {hp0 : HeapB} (hV : View K hp0 sS M mj) {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem}
    (h : walkL u room g0 gmap j pc st = some (st', l)) (hr : Rel u (onMem sS mj) ρ st m s) (hgat : GAt g0 gs gmap st.n ρ)
    (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, Fits (Ahead s) l as0 ∧ ((∃ ρ' M' mj' s' m' hp', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .ok ⟨st'.n, ρ', M', t, m', hp'⟩) ∧ ((∃ i, j ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m' s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Pace K sS (V s') free M mj hp0 M' mj' hp' ∧ s'.pc = pcOf base (pc + j)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp0⟩ = .error e ∧ Stuck u base s e)) := by
  unfold walkL at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨st1, l1⟩, h1, h⟩ := h
  cases h
  obtain ⟨as0, k0, k1⟩ := walk_okG hh hpl hval hd ht j hl hw hV h1 hr hgat hpc hre
  rcases k1 with ⟨ρ1, M1, mj1, s1, m1, hp1, g1, ⟨g2, gt⟩, g3, g4, g5, g6⟩ | ⟨kt, k1⟩
  · obtain ⟨as1, ρ2, j1, j2, j3, j4⟩ := looks_ok (base := base) (readsAt u (pc + j)) M1 hp1 g3
    refine ⟨as0 ++ as1, fits_join (by obtain ⟨_, _, hi⟩ := g2; exact ahead_late hi) (g1 []) k0 j1,
      .inl ⟨ρ2, M1, mj1, s1, m1, hp1, fun t => ?_, ⟨g2, gt.trans j3⟩, j4, g4, g5, g6⟩⟩
    rw [runs_append, List.append_assoc, g1]
    exact j2 t
  · refine ⟨as0, fits_left k0, .inr ⟨kt, fun t => ?_⟩⟩
    obtain ⟨e, he⟩ := k1 t
    exact ⟨e, by rw [runs_append, he.1], he.2⟩

end

theorem pull_no (l : Pull) : pullOf l.wd (l.no - outBase) = l := by
  obtain ⟨mw, sg, wd⟩ := l
  unfold Pull.no
  rw [Nat.add_sub_cancel_left]
  cases mw <;> cases sg <;> rfl

theorem on_pull (C : Calls) (M : Mem) (l : Pull) (a b : BitVec 64) : (C.on M).p l.wd l.no [.x a, .x b] = l.get M a := by
  show (if l.no < outBase then _ else _) = _
  rw [ite_eq_right (by unfold Pull.no; omega), pull_no]
  rfl

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State} {M mj : Mem}

theorem pull_ok (hl : Lent img s0.sp u.sig.depth M mj) {pc : Nat} {l : Pull} {a : E} {rt : Reg} {g : St → Res} {st : St} {p : Prog}
    {ρ : Env} {m : Mem} {s : State} (h : pull pc l a rt g st = .ok p) (hr : Rel u (onMem s0 mj) ρ st m s) :
    (∃ x q ρ', l.raw s (ev64 ρ a) = some x ∧ g (got st rt l.wd) = .ok q ∧ Rel u (onMem s0 mj) ρ' (got st rt l.wd) m (s.writeGpr rt l.wd x) ∧
      Agree st.n ρ' ρ ∧ ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = q.run (C.on M) F (st.n + 1) ρ' m) ∨
    ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none := by
  unfold pull at h
  obtain ⟨q, hq, rfl⟩ := map_ok h
  have hrun (F : Blocks u.sig.ret) : (Prog.callP l.wd l.no [(.x, a), (.x, .lit pc)] q).run (C.on M) F st.n ρ m =
      (l.get M (ev64 ρ a)).bind fun v => q.run (C.on M) F (st.n + 1) (ρ.set st.n (Val.mk l.wd v)) m := by
    rw [← on_pull C M l (ev64 ρ a) ((E.lit pc).ev ρ .x)]
    simp only [Prog.run, onTop_eq]
    rfl
  cases hg : l.get M (ev64 ρ a) with
  | none => exact .inr fun F => by rw [hrun, hg]; rfl
  | some v =>
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    refine .inl ⟨x, q, _, h5, hq, got_ok hr rt l.wd x, (Agree.set (Agree.refl _ _)).1, fun F => ?_⟩
    rw [hrun, hg, h6]
    rfl

theorem pullF_ok (hl : Lent img s0.sp u.sig.depth M mj) {pc : Nat} {a : E} {rt : Reg} {g : St → Res} {st : St} {p : Prog}
    {ρ : Env} {m : Mem} {s : State} (h : pullF pc a rt g st = .ok p) (hr : Rel u (onMem s0 mj) ρ st m s) :
    (∃ x q ρ', bits8.raw s (ev64 ρ a) = some x ∧ g (gotD st rt) = .ok q ∧ Rel u (onMem s0 mj) ρ' (gotD st rt) m (putD s rt x) ∧
      Agree st.n ρ' ρ ∧ ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = q.run (C.on M) F (st.n + 1) ρ' m) ∨
    ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none := by
  unfold pullF at h
  obtain ⟨q, hq, rfl⟩ := map_ok h
  have hrun (F : Blocks u.sig.ret) : (Prog.callP .x bits8.no [(.x, a), (.x, .lit pc)] q).run (C.on M) F st.n ρ m =
      (bits8.get M (ev64 ρ a)).bind fun v => q.run (C.on M) F (st.n + 1) (ρ.set st.n (Val.mk .x v)) m := by
    rw [← on_pull C M bits8 (ev64 ρ a) ((E.lit pc).ev ρ .x)]
    simp only [Prog.run, onTop_eq]
    rfl
  cases hg : bits8.get M (ev64 ρ a) with
  | none => exact .inr fun F => by rw [hrun, hg]; rfl
  | some v =>
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    refine .inl ⟨x, q, _, h5, hq, gotD_ok hr rt x, (Agree.set (Agree.refl _ _)).1, fun F => ?_⟩
    rw [hrun, hg, ← h6]
    rfl

theorem commit_split {st : St} {v : VI} {k : St → Res} {p : Prog} (h : commit st v k = .ok p) :
    ∃ p', k (commitSt st v).1 = .ok p' ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw) (ρ ρ' : Env) (m M : Mem),
      runs (commitSt st v).2 ⟨st.n, ρ, M, [], noMem, []⟩ = .ok ⟨(commitSt st v).1.n, ρ', M, [], noMem, []⟩ →
      p.run C F st.n ρ m = p'.run C F (commitSt st v).1.n ρ' m := by
  unfold commit at h
  unfold commitSt
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    refine ⟨p, h, fun C F ρ ρ' m M hr => ?_⟩
    simp only [runs, Except.ok.injEq, Now.mk.injEq] at hr
    rw [hr.2.1]
  · rename_i hc
    rw [ite_eq_right hc]
    dsimp only at h ⊢
    split at h
    · rename_i e he
      rw [he]
      refine ⟨p, h, fun C F ρ ρ' m M hr => ?_⟩
      simp only [runs, Except.ok.injEq, Now.mk.injEq] at hr
      rw [hr.2.1]
    · rename_i he
      rw [he]
      obtain ⟨q, hq, rfl⟩ := map_ok h
      refine ⟨q, hq, fun C F ρ ρ' m M hr => ?_⟩
      simp only [runs, Move.run, Except.ok.injEq, Now.mk.injEq] at hr
      rw [← hr.2.1]
      rfl

theorem based_ok {st : St} {ρ : Env} {m : Mem} {s : State} {wb : Option (Reg × E)} {g : St → Res} {p : Prog}
    (h : based st wb g = .ok p) (hr : Rel u s0 ρ st m s) (hb : ∀ b e, wb = some (b, e) → b ≠ 31#5)
    (hs : ∀ ρ', Agree st.n ρ' ρ → wbVal ρ' wb = wbVal ρ wb) :
    ∃ st' ρ' p', g st' = .ok p' ∧ Rel u s0 ρ' st' m (applyWb s (wbVal ρ wb)) ∧ st.n ≤ st'.n ∧ Agree st.n ρ' ρ ∧
      (∀ (C : Calls) (F : Blocks u.sig.ret), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) := by
  cases wb with
  | none => exact ⟨st, ρ, p, h, hr, Nat.le_refl _, Agree.refl _ _, fun _ _ => rfl⟩
  | some q =>
    obtain ⟨b, e⟩ := q
    have hb := hb b e rfl
    obtain ⟨p', h1, h2⟩ := commit_split h
    obtain ⟨ρ', k1, k2, k3⟩ := commitSt_ok (s' := applyWb s (wbVal ρ (some (b, e)))) (v := ⟨b, .x, .val e, .keep⟩) hr fun ρ' hρ => by
      refine ⟨s.nzcv, ?_, rfl⟩
      rw [← hs ρ' hρ]
      exact wb_wrt hb
    exact ⟨_, ρ', p', h1, k2, commitSt_n _ _, k3, fun C F => h2 C F ρ ρ' m noMem (k1 noMem [] noMem [])⟩

theorem raw_wb (l : Pull) (s : State) (wb : Option (Reg × BitVec 64)) (a : BitVec 64) : l.raw (applyWb s wb) a = l.raw s a :=
  raw_mem (applyWb_mem s wb) a

theorem pullAt_ok (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false) {k : Nat → St → Res}
    (hk : Cont u base (C.on M) (onMem s0 mj) k) {pc : Nat} {i : Instr} {st : St} {p : Prog} {ρ : Env} {m : Mem} {s : State}
    {w : BitVec 32} (h : pullAt st pc i (k (pc + 1)) = some (.ok p)) (hr : Rel u (onMem s0 mj) ρ st m s) (hpc : s.pc = pcOf base pc)
    (hs : step s = execInstr s w i) : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have none_ (h : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none) : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s :=
    .inr ⟨h, fun c => by rw [hx] at c; cases c⟩
  have go_ {st' : St} {ρ' : Env} {p' : Prog} {s' : State} (h1 : step s = .next (advance s')) (h2 : s'.pc = s.pc) (h3 : k (pc + 1) st' = .ok p')
      (h4 : Rel u (onMem s0 mj) ρ' st' m s') (h5 : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = p'.run (C.on M) F st'.n ρ' m) :
      Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
    refine Out.after (a := 1) (one h1) (hk (pc + 1) st' p' ρ' m (advance s') h3 (h4.pc _) ?_) h5
    show s'.pc + 4#64 = _
    rw [h2, hpc, pc_next]
  have wpc (b : Option (Reg × BitVec 64)) (r : Reg) (w : Width) (x : BitVec 64) : ((applyWb s b).writeGpr r w x).pc = s.pc :=
    (write_pc _ _ _ _).trans (applyWb_pc _ _)
  unfold pullAt at h
  split at h
  · rename_i mw rt addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      injection h with h
      obtain ⟨g1, g2⟩ := outAddr_ok hcore h1
      obtain ⟨st1, ρ1, p1, k1, k2, _, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (addr_same hr h1 ρ' h).2
      rcases pull_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, _, j4⟩ | j
      · rw [raw_wb, (addr_same hr h1 ρ1 k3).1] at j1
        exact go_ (hs.trans (ldr_exec g1 (no_clash (Bool.eq_false_iff.2 hcl) ρ) j1 w)) (wpc _ _ _ _) j2 j3 fun F => (k4 _ F).trans (j4 F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  · rename_i mw wd rt addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      injection h with h
      obtain ⟨g1, g2⟩ := outAddr_ok hcore h1
      obtain ⟨st1, ρ1, p1, k1, k2, _, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (addr_same hr h1 ρ' h).2
      rcases pull_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, _, j4⟩ | j
      · rw [raw_wb, (addr_same hr h1 ρ1 k3).1] at j1
        exact go_ (hs.trans (ldrs_exec g1 (no_clash (Bool.eq_false_iff.2 hcl) ρ) j1 w)) (wpc _ _ _ _) j2 j3 fun F => (k4 _ F).trans (j4 F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  · rename_i wd r1 r2 addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      injection h with h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq] at hcl
      obtain ⟨g1, g2⟩ := outPair_ok hcore h1
      have hmw : (⟨pairW wd, false, wd⟩ : Pull) = ⟨mwOf wd, false, wd⟩ := by cases wd <;> rfl
      rw [hmw] at h
      obtain ⟨st1, ρ1, p1, k1, k2, k0, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (pair_same hr h1 ρ' h).2
      rcases pull_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, j0, j4⟩ | j
      · rw [raw_wb, (pair_same hr h1 ρ1 k3).1] at j1
        rcases pull_ok (C := C) hl j2 j3 with ⟨y, q', ρ3, i1, i2, i3, _, i4⟩ | j
        · rw [raw_mem (write_mem _ _ _ _), raw_wb, plus_ev, (pair_same hr h1 ρ2 ((j0.le k0).trans k3)).1] at i1
          exact go_ (hs.trans (ldp_exec hcl.2 g1 (no_clash hcl.1.1 ρ) (no_clash hcl.1.2 ρ) j1 i1 w)) ((write_pc _ _ _ _).trans (wpc _ _ _ _))
            i2 i3 fun F => ((k4 _ F).trans (j4 F)).trans (i4 F)
        · exact none_ fun F => ((k4 _ F).trans (j4 F)).trans (j F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  · cases h

theorem pullD_ok (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false) {k : Nat → St → Res}
    (hk : Cont u base (C.on M) (onMem s0 mj) k) {pc : Nat} {d : DM} {st : St} {p : Prog} {ρ : Env} {m : Mem} {s : State}
    (h : pullD st pc d (k (pc + 1)) = some (.ok p)) (hr : Rel u (onMem s0 mj) ρ st m s) (hpc : s.pc = pcOf base pc)
    (hs : ∀ s', execDM s d = some s' → runN 1 s = some s') : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have none_ (h : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none) : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s :=
    .inr ⟨h, fun c => by rw [hx] at c; cases c⟩
  have go_ {st' : St} {ρ' : Env} {p' : Prog} {s' : State} (h1 : execDM s d = some (advance s')) (h2 : s'.pc = s.pc) (h3 : k (pc + 1) st' = .ok p')
      (h4 : Rel u (onMem s0 mj) ρ' st' m s') (h5 : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = p'.run (C.on M) F st'.n ρ' m) :
      Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
    refine Out.after (a := 1) (hs _ h1) (hk (pc + 1) st' p' ρ' m (advance s') h3 (h4.pc _) ?_) h5
    show s'.pc + 4#64 = _
    rw [h2, hpc, pc_next]
  cases d with
  | ldr r addr =>
    simp only [pullD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    injection h with h
    obtain ⟨g1, g2⟩ := outAddr_ok (mw := .x) hcore h1
    obtain ⟨st1, ρ1, p1, k1, k2, _, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (addr_same (mw := .x) hr h1 ρ' h).2
    rcases pullF_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, _, j4⟩ | j
    · rw [raw_wb, (addr_same (mw := .x) hr h1 ρ1 k3).1] at j1
      have j1 : readMem s .x (ev64 ρ a) = some x := j1
      refine go_ (s' := putD (applyWb s (wbVal ρ wb)) r x) ?_ (applyWb_pc _ _) j2 j3 fun F => (k4 _ F).trans (j4 F)
      simp only [execDM, g1, j1, Option.map_some]
    · exact none_ fun F => (k4 _ F).trans (j F)
  | ldp r1 r2 addr =>
    simp only [pullD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      injection h with h
      obtain ⟨g1, g2⟩ := outPair_ok hcore h1
      obtain ⟨st1, ρ1, p1, k1, k2, k0, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (pair_same hr h1 ρ' h).2
      rcases pullF_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, j0, j4⟩ | j
      · rw [raw_wb, (pair_same hr h1 ρ1 k3).1] at j1
        rcases pullF_ok (C := C) hl j2 j3 with ⟨y, q', ρ3, i1, i2, i3, _, i4⟩ | j
        · rw [raw_mem (show (putD (applyWb s (wbVal ρ wb)) r1 x).mem = (applyWb s (wbVal ρ wb)).mem from rfl), raw_wb, plus_ev,
            (pair_same hr h1 ρ2 ((j0.le k0).trans k3)).1] at i1
          have j1 : readMem s .x (ev64 ρ a) = some x := j1
          have i1 : readMem s .x (ev64 ρ a + 8#64) = some y := i1
          refine go_ (s' := putD (putD (applyWb s (wbVal ρ wb)) r1 x) r2 y) ?_ (applyWb_pc _ _) i2 i3
            fun F => ((k4 _ F).trans (j4 F)).trans (i4 F)
          simp only [execDM, ite_eq_right hne, g1, j1, i1, Option.map_some, Option.bind_some]
        · exact none_ fun F => ((k4 _ F).trans (j4 F)).trans (j F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  | str r addr => cases h
  | stp r1 r2 addr => cases h

theorem gArgs_wd (g0 ng : Nat) : (gArgs g0 ng).map Prod.fst = List.replicate ng .x := by
  unfold gArgs
  simp [List.map_map, Function.comp_def, List.map_const']

theorem jumpToG_ok {g0 ng : Nat} (hu : Setup img base callee u C s0) {ρ : Env} {st : St} {m : Mem} {s : State}
    {h pc : Nat} {p : Prog} {t : Head} (ht : u.heads[h]? = some t) (hj : jumpToG g0 ng u.heads h pc st = .ok p)
    (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base t.pc) : Out u base C s0 0 ρ st.n m p s := by
  unfold jumpToG at hj
  split at hj
  · exact jump_ok hu ht hj hr hpc
  · rw [ht] at hj
    dsimp only at hj
    split at hj
    · cases hj
    · rename_i rest hrest
      split at hj
      · rename_i hok
        cases hj
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨htk, hok⟩ := hok
        let as := gArgs g0 ng ++ rest
        have hwd : as.map Prod.fst = t.params := by
          rw [show as.map Prod.fst = (gArgs g0 ng).map Prod.fst ++ rest.map Prod.fst from List.map_append ..,
            gArgs_wd, argsFor_wd hrest, ← htk, List.take_append_drop]
        left
        refine ⟨0, s, Nat.le_refl _, rfl, .inr ⟨h, argVals ρ as, m, ⟨t, ht, ?_, ⟨fun ρ' hρ => ?_, hr.zone⟩, hpc⟩, fun _ => rfl⟩⟩
        · rw [argVals_wd, hwd]
        · have hcore := hr.core ρ (Agree.refl _ _)
          obtain ⟨hf, _⟩ := hu.heads h t ht
          have hlen : as.length = t.params.length := by rw [← hwd, List.length_map]
          have ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w) := by
            intro j w e hj
            have hlt : j < as.length := by
              rcases Nat.lt_or_ge j as.length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at hj; cases hj
            rw [hρ j (by omega)]
            simp only [envOf, argVals, List.getD_eq_getElem?_getD, List.getElem?_map, hj, Option.map_some, Option.getD_some]
          simp only [okHead, Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := hok
          simp only [List.all_eq_true, List.mem_range] at h2 h3
          refine ⟨fun r hr31 => ⟨okRV_ok (h2 r hr31) (hcore.regs r hr31).1 ha, fun c => (hcore.regs r hr31).2.1 (okVec_held h0 (by omega) c), fun b c => absurd c (okVec_cap h0)⟩, fun c g hk => ?_, okVec_ok h0 hcore.vec ha, ?_, ?_, fun c hc => ?_, hcore.out, hcore.mapped⟩
          · rw [hf] at hk; cases hk
          · rw [h1]; exact hcore.sp
          · rw [h1]; exact hcore.spLe
          · have h4 := h3 c hc
            split at h4
            · rename_i v hv
              obtain ⟨⟨x, h5, h6⟩, h7, h8⟩ := hcore.cells _ (findCell_mem hv)
              exact ⟨⟨x, okRV_ok h4 h5 ha, h6⟩, h7, h8⟩
            · cases h4
      · cases hj

theorem astray_none {rw : Width} {C : Calls} {M : Mem} {n : Nat} {ρ : Env} {m : Mem} (F : Blocks rw) (pc : Nat) :
    (astray pc).run (C.on M) F n ρ m = none := by
  show ((onTop ((C.on M).p .x outBase _)).bind _ : Option _) = none
  rw [onTop_eq]
  rfl

theorem liftO_okG {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data) (hval : Holds img u.data data)
    (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false)
    (hu : Setup img base callee u (C.on M) (onMem s0 mj)) (gA ng : Nat) (f : Nat) :
    ∀ (g0 : Nat) (gs : List (BitVec 64)) (gmap : List (Nat × Nat × Nat)), GData gs gmap data →
    ∀ (first : Bool) (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem)
    (s : State), liftOG u g0 gmap (jumpToG gA ng u.heads) f first pc st = .ok p → Rel u (onMem s0 mj) ρ st m s → GAt g0 gs gmap st.n ρ → s.pc = pcOf base pc →
    Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s := by
  induction f with
  | zero => intro g0 gs gmap _ first pc st p ρ m s h; cases h
  | succ f ih =>
    intro g0 gs gmap hd first pc st p ρ m s h hr hgat hpc
    have ih' := ih g0 gs gmap hd
    have weak {p : Prog} (ho : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s) :
        Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s := by
      rcases ho with ⟨k, t, h1, h2⟩ | h1
      · exact .inl ⟨k, t, by split <;> omega, h2⟩
      · exact .inr h1
    have none_ (h : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none) :
        Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s :=
      .inr ⟨h, fun c => by rw [hx] at c; cases c⟩
    have hk : Cont u base (C.on M) (onMem s0 mj) (liftOG u 0 [] (jumpToG gA ng u.heads) f false) :=
      fun pc st p ρ m s h hr hpc => ih 0 [] [] (GData.nil [] data) false pc st p ρ m s h hr (GAt.nil 0 [] st.n ρ) hpc
    have hcore := hr.core ρ (Agree.refl _ _)
    unfold liftOG at h
    split at h
    · rename_i j hj
      cases first with
      | true => simp at hj
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hj
        obtain ⟨t, h1, h2⟩ := lift_ok.findHead_ok hj
        rw [Nat.sub_zero] at h1
        subst h2
        exact jumpToG_ok hu h1 h hr hpc
    · split at h
      · cases h
      · rename_i g hg
        exact weak (callI_ok hu hk h hr hpc (hpl pc _ hg))
      · rename_i rd k' hg
        split at h
        · rename_i e he
          split at h
          · cases h
          · rename_i hrd
            obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
            have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload g3
            have hrel := gpr_put_rv (rd := rd) (rv := .gpage k' e) (x := pageOf s.pc + (imm.signExtend 64 <<< 12)) hr fun ρ' hρ => by
              show pageOf s.pc + (imm.signExtend 64 <<< 12) = pageOf (e.ev ρ' .x)
              rw [g3, (gmapExpr_ok hd hgat he hρ).1]
            refine weak (Out.after (a := 1) (one (next1_word hal hload g2))
              (ih' false (pc + 1) _ p ρ m _ h (hrel.pc _) hgat (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
              fun _ => rfl)
        · exact weak (page_ok hu hk h hr hpc (hpl pc _ hg))
      · rename_i rd rn k' hg
        split at h
        · rename_i k'' e hreg
          split at h
          · rename_i hcond
            obtain ⟨rfl, he, hrd, hrn⟩ := hcond
            obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
            have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload
            have hev := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
            have hbase := gpage_base hcore hreg hrn hev
            have hres : evalAddSub .add .x (s.readGprSp rn .x) (imm.setWidth 64) = (data k'', none) := by
              rw [hbase, g3]
              show (pageOf (data k'') + (data k'' &&& 0xfff#64), none) = (data k'', none)
              rw [page_low]
            have hstep : runN 1 s = some (advance (s.writeGpr rd .x (data k''))) := by
              refine one ((next1_word hal hload g2).trans ?_)
              simp only [execInstr, hres, AddSubOp.setsFlags, Bool.false_eq_true, ite_false]
              rw [writeGprSp_eq _ _ _ _ hrd]
            have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k'') hr fun ρ' hρ => by
              obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
              exact ⟨hx.symm, hw'.symm⟩
            refine weak (Out.after (a := 1) hstep
              (ih' false (pc + 1) _ p ρ m _ h (hrel.pc _) hgat (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
              fun _ => rfl)
          · cases h
        · cases h
      · rename_i rd rn k' _ _ _ hg
        obtain ⟨s', st', h1, h2, h3, h4, h5⟩ := tabLo_ok hu.entry hu.code hpl (loaded hu hcore) hu.al hg h hr hpc
        exact weak (Out.after (a := 1) (one h1) (hk (pc + 1) st' p ρ m s' h2 h3 h4) fun F => by rw [h5])
      · rename_i rd k' hg
        split at h
        · rename_i e he
          split at h
          · cases h
          · rename_i hrd
            obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
            have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload g3
            have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k') hr fun ρ' hρ => by
              obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
              exact ⟨hx.symm, hw'.symm⟩
            refine weak (Out.after (a := 1) (s' := advance (s.writeGpr rd .x (data k')))
              (one ((next1_word hal hload g2).trans (by rw [adr_exec, g3])))
              (ih' false (pc + 1) _ p ρ m _ h (hrel.pc _) hgat (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
              fun _ => rfl)
        · cases h
      · rename_i op rt rn k' hg
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        split at h
        · rename_i k'' e hreg
          split at h
          · rename_i hcond
            obtain ⟨rfl, he, hrn⟩ := hcond
            have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
            have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
            have hbase := gpage_base hcore hreg hrn hev0
            cases op with
            | ldr mw sg wd =>
              cases sg with
              | false =>
                dsimp only at h
                split at h
                · rename_i hwd
                  have hwd : wd = mw.toWidth := by simpa [beq_iff_eq] using hwd
                  subst hwd
                  obtain ⟨w, imm, g1, g2, g3⟩ := (hpl pc _ hg).2
                  have hload := word_loaded g1 (loaded hu hcore)
                  rw [← hpc] at hload
                  have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                    simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
                  rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
                  · refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldr_exec haddr rfl j1 w)))
                      (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                      j4)
                  · exact none_ j
                · cases h
              | true =>
                obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
                have hload := word_loaded g1 (loaded hu hcore)
                rw [← hpc] at hload
                have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                  simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
                rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
                · refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrs_exec haddr rfl j1 w)))
                    (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                    j4)
                · exact none_ j
            | fldr =>
              obtain ⟨w, imm, g1, g2, g3, g4⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload
              have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
                rw [show imm.setWidth 64 <<< MemWidth.scale .x = data k'' &&& 0xfff#64 from g4, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
              rcases pullF_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMem s .x (ev64 ρ e) = some x := j1
                refine weak (Out.after (a := 1) (s' := advance (putD s rt x))
                  (next1_dm hal hload g2 g3 (by simp only [execDM, haddr, j1, Option.map_some]; rfl))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show s.pc + 4#64 = _; rw [hpc, pc_next]))
                  j4)
              · exact none_ j
            | str _ _ => cases h
            | fstr => cases h
          · cases h
        · cases h
      · rename_i op rt k' hg
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        split at h
        · rename_i e he
          have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
          cases op with
          | ldr mw sg wd =>
            cases mw <;> cases sg <;> cases wd <;> try (cases h; done)
            · obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload g3
              rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMem s .w (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact j1
                refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrLit_exec j1)))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                  j4)
              · exact none_ j
            · obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload g3
              rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMemSigned s .w .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact j1
                refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrswLit_exec j1)))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                  j4)
              · exact none_ j
            · obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload g3
              rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMem s .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact j1
                refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrLit_exec j1)))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                  j4)
              · exact none_ j
          | _ => cases h
        · cases h
      · rename_i rt rn k' hg
        exact weak (dataI_ok hu hpl hval hk h hr hpc (hpl pc _ hg))
      · rename_i rt rn k' hg
        exact weak (dataQ_ok hu hpl hval hk h hr hpc (hpl pc _ hg))
      · cases h
      · cases h
      · cases h
      · rename_i w hw
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hw) (loaded hu hcore)
        rw [← hpc] at hload
        split at h
        · rename_i st' he
          obtain ⟨t, h1, h2, h3, h4⟩ := effAt_ok he hr hal hload
          exact weak (Out.after (a := 1) h1 (ih' false (pc + 1) st' p ρ m t h h4 (by rwa [h3]) (by rw [h2, hpc, pc_next])) fun F => by rw [h3])
        split at h
        · rename_i hd'
          split at h
          · rename_i d hdm
            split at h
            · rename_i r hq
              subst h
              exact weak (pullD_ok hl hx hk hq hr hpc fun s' h1 => next1_dm hal hload hd' hdm h1)
            · rcases dmI_ok hu.world h hr with ⟨s', h1, h2, st', ρ', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (Out.after (a := 1) (next1_dm hal hload hd' hdm h1) (hk (pc + 1) st' p' ρ' m' _ h3 (h4.pc _) ?_)
                  fun F => h5 _ F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 _ F, fun hx => absurd (hu.world.exact hx) h2⟩)
          · rename_i hdm
            split at h
            · rename_i hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := floatI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_fp hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i rd rn j hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := fixI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_vec hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i gt rd rn rm hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := maskI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_vec hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i v _ _ hv
              rcases vecJ_ok hu.world h hr with ⟨s', h1, h2, st', ρ', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (Out.after (a := 1) (next1_vec hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ' m' _ h3 (h4.pc _) ?_)
                  fun F => h5 _ F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 _ F, fun hx => absurd (hu.world.exact hx) h2⟩)
        · rename_i i hi
          split at h
          · rename_i hpac
            refine weak (Out.after (a := 1) (runN1_pac hal hload hi hpac) (ih' false (pc + 1) st p ρ m (advance s) h (hr.pc _) hgat ?_) fun _ => rfl)
            show s.pc + 4#64 = _
            rw [hpc, pc_next]
          · split at h
            · cases h
              exact none_ fun F => astray_none F pc
            · split at h
              · rename_i r hq
                subst h
                rcases tabI_ok (rw := u.sig.ret) (C := C.on M) hu.entry hu.code hpl (loaded hu hcore) (fun F => astray_none F pc) hq hr hpc with
                  ⟨s', pc', st', q, h1, h2, h3, h4, _, h6⟩ | ⟨h1, _⟩
                · exact weak (Out.after (a := 1) (one ((next1_word hal hload hi).trans h1)) (hk pc' st' q ρ m s' h2 h3 h4) h6)
                · exact none_ h1
              · split at h
                · rename_i r hq
                  subst h
                  exact weak (pullAt_ok hl hx hk hq hr hpc (next1_word hal hload hi))
                · exact weak (instr_ok hu hk h hr hpc (next1_word hal hload hi))

theorem liftO_ok (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false)
    (hu : Setup img base callee u (C.on M) (onMem s0 mj)) (f : Nat) : ∀ (first : Bool) (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem)
    (s : State), liftO u (jumpTo u.heads) f first pc st = .ok p → Rel u (onMem s0 mj) ρ st m s → s.pc = pcOf base pc →
    Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s := by
  obtain ⟨data, hpl, hval⟩ := hu.placed
  intro first pc st p ρ m s h hr hpc
  exact liftO_okG hpl hval hl hx hu 0 0 f 0 [] [] (GData.nil [] data) first pc st p ρ m s h hr (GAt.nil 0 [] st.n ρ) hpc

end

end A64Run
