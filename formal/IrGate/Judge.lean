import IrWf.Pair
set_option autoImplicit false

namespace Ir.Gate

structure Tally where
  same : Nat := 0
  fits : Nat := 0
  refused : List (FnId × Why) := []

def Tally.add (a b : Tally) : Tally := ⟨a.same + b.same, a.fits + b.fits, a.refused ++ b.refused⟩

def judge (chk : Check) (A B : Module) (f : FnId) (t : Tally) : Tally :=
  match Pair.look chk A B f with
  | .absent => t
  | .same => { t with same := t.same + 1 }
  | .fits => { t with fits := t.fits + 1 }
  | .refused w => { t with refused := (f, w) :: t.refused }

def judges (chk : Check) (A B : Module) (lo : Nat) : Nat → Tally → Tally
  | 0, t => t
  | n + 1, t => judge chk A B (lo + n) (judges chk A B lo n t)

def tallies (step : Nat) (chk : Check) (A B : Module) : List Tally :=
  ((List.range (B.fns.size / (step + 1) + 1)).map fun k => Task.spawn fun _ => judges chk A B (k * (step + 1)) (step + 1) {}).map
    Task.get

theorem judge_clean {chk : Check} {A B : Module} {f : FnId} {t : Tally} (h : (judge chk A B f t).refused = []) :
    Pair.Agree chk A B f ∧ t.refused = [] := by
  unfold judge at h
  split at h
  · rename_i e; exact ⟨Pair.look_agree (by rw [e]; rfl), h⟩
  · rename_i e; exact ⟨Pair.look_agree (by rw [e]; rfl), h⟩
  · rename_i e; exact ⟨Pair.look_agree (by rw [e]; rfl), h⟩
  · cases h

theorem judges_clean {chk : Check} {A B : Module} {lo : Nat} : ∀ {n : Nat} {t : Tally}, (judges chk A B lo n t).refused = [] →
    ∀ f, lo ≤ f → f < lo + n → Pair.Agree chk A B f
  | 0, _, _, f, h1, h2 => by omega
  | n + 1, t, h, f, h1, h2 => by
    have k := judge_clean h
    by_cases e : f = lo + n
    · exact e ▸ k.1
    · exact judges_clean k.2 f h1 (by omega)

theorem tallies_clean {step : Nat} {chk : Check} {A B : Module} (hs : A.fns.size = B.fns.size)
    (h : ∀ t ∈ tallies step chk A B, t.refused = []) (f : FnId) : Pair.Agree chk A B f := by
  by_cases hf : f < B.fns.size
  · have hp : 0 < step + 1 := Nat.succ_pos _
    refine judges_clean (t := {}) (h _ ?_) f (Nat.div_mul_le_self f (step + 1)) (Nat.lt_div_mul_add (a := f) hp)
    refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨f / (step + 1), List.mem_range.mpr ?_, rfl⟩, rfl⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hf))
  · exact Pair.outside hs hf

def Tally.all (ts : List Tally) : Tally := ts.foldl Tally.add {}

def lacks (M : Module) (f : FnId) : Option FnId :=
  (((M.body? f).getD #[]).toList.flatMap fun b => b.insts.toList.flatMap Face.instGoals ++ Face.termGoals b.term).find?
    fun g => (M.fn? g).isNone

theorem chain_cons {s : Stage} {ss : List Stage} {A B : Module} {r : Report} {k : Nat} {Ms : List Module}
    (h : Pairwise s.check A B) (t : Chain ss (r.texts k B Ms)) : Chain (s :: ss) (A :: r.texts k B Ms) := by
  cases Ms with
  | nil => exact ⟨h, t⟩
  | cons C Ms => exact ⟨h, t⟩

def loose (k : Nat) (M : Module) : List Refusal :=
  (List.range M.fns.size).filterMap fun f => (lacks M f).map fun g => ⟨f, k, .callee g⟩

def refusals (k : Nat) (ts : List Tally) : List Refusal := ts.flatMap fun t => t.refused.map fun r => ⟨r.1, k, r.2⟩

theorem refusals_none {k : Nat} {ts : List Tally} (h : refusals k ts = []) : ∀ t ∈ ts, t.refused = [] :=
  fun t ht => List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp h t ht)

def bare (rs : List Refusal) : Report := ⟨0, 0, rs⟩

structure Pass where
  refused : List Refusal
  tallies : List Tally
  rounds : Nat

def Pass.after (t : Tally) (n : Nat) (x : Pass) : Pass := ⟨x.refused, t :: x.tallies, max n x.rounds⟩

def again (step : Nat) (chk : Check) (k : Nat) (A B : Module) : Nat → List Refusal → Except Why (List Refusal × Tally × Nat)
  | 0, _ => .error .limit
  | n + 1, rs =>
    let C := mix A B ((bare rs).keep k)
    let ts := tallies step chk A C
    let new := refusals k ts
    match new ++ loose k (if new.isEmpty then C else mix A B ((bare (rs ++ new)).keep k)) with
    | [] => .ok (rs, .all ts, n)
    | r :: more => again step chk k A B n (rs ++ r :: more)

def pass (step limit : Nat) : List Stage → Nat → List Refusal → Module → List Module → Except Why Pass
  | [], _, rs, _, [] => .ok ⟨rs, [], 0⟩
  | s :: ss, k, rs, A, B :: Ms =>
    if A.fns.size = B.fns.size then
      match again step s.check k A B limit rs with
      | .error w => .error w
      | .ok (rs, t, n) => match pass step limit ss (k + 1) rs (mix A B ((bare rs).keep k)) Ms with
        | .error w => .error w
        | .ok x => .ok (x.after t (limit - n))
    else .error (.text 1 "texts of different size")
  | _, _, _, _, _ => .error (.text 1 "another number of texts than one more than the steps")

theorem mix_tab (I O : Module) (keep : List FnId) : (mix I O keep).tab = O.tab := rfl

theorem mix_size (I O : Module) (keep : List FnId) : (mix I O keep).fns.size = O.fns.size := by simp [mix]

theorem loose_stage {k : Nat} {M : Module} {r : Refusal} (h : r ∈ loose k M) : r.stage = k := by
  obtain ⟨f, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem refusals_stage {k : Nat} {ts : List Tally} {r : Refusal} (h : r ∈ refusals k ts) : r.stage = k := by
  obtain ⟨t, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem again_clean {step : Nat} {chk : Check} {k : Nat} {A B : Module} (hs : A.fns.size = B.fns.size) :
    ∀ {n : Nat} {rs : List Refusal} {x : List Refusal × Tally × Nat}, again step chk k A B n rs = .ok x →
    (∃ more, x.1 = rs ++ more ∧ ∀ r ∈ more, r.stage = k) ∧ ∀ f, Pair.Agree chk A (mix A B ((bare x.1).keep k)) f
  | 0, _, _, h => by cases h
  | n + 1, rs, x, h => by
    unfold again at h
    dsimp only at h
    split at h
    · rename_i hn
      cases h
      exact ⟨⟨[], by simp, by simp⟩, tallies_clean (hs.trans (mix_size ..).symm) (refusals_none (List.append_eq_nil_iff.mp hn).1)⟩
    · rename_i r more hn
      obtain ⟨⟨m, e, hm⟩, c⟩ := again_clean hs h
      refine ⟨⟨r :: more ++ m, by rw [e, List.append_assoc], fun q hq => ?_⟩, c⟩
      rcases List.mem_append.mp hq with hq | hq
      · rw [← hn] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact refusals_stage hq
        · exact loose_stage hq
      · exact hm q hq

theorem keep_more {rs more : List Refusal} {k : Nat} (h : ∀ r ∈ more, k < r.stage) :
    (bare (rs ++ more)).keep k = (bare rs).keep k := by
  have : more.filter (·.stage ≤ k) = [] := List.filter_eq_nil_iff.mpr fun r hr => by simpa using h r hr
  simp only [Report.keep, bare, List.filter_append, this, List.append_nil]

theorem pass_chain {step limit : Nat} {T : Tables} : ∀ {ss : List Stage} {k : Nat} {rs : List Refusal} {A : Module}
    {Ms : List Module} {x : Pass}, pass step limit ss k rs A Ms = .ok x → A.tab = T → (∀ M ∈ Ms, M.tab = T) →
    (∃ more, x.refused = rs ++ more ∧ ∀ r ∈ more, k ≤ r.stage) ∧ Chain ss ((bare x.refused).texts k A Ms)
  | [], _, _, _, [], _, h, _, _ => by cases h; exact ⟨⟨[], by simp, by simp⟩, trivial⟩
  | s :: ss, k, rs, A, B :: Ms, x, h, ha, ht => by
    unfold pass at h
    split at h
    · rename_i hs
      split at h
      · cases h
      · rename_i rs' t n h1
        obtain ⟨⟨m, e, hm⟩, clean⟩ := again_clean hs h1
        split at h
        · cases h
        · rename_i y h2
          cases h
          have hb := ht B (by simp)
          obtain ⟨⟨m', e', hm'⟩, c⟩ := pass_chain h2 ((mix_tab ..).trans hb) fun M hM => ht M (by simp [hM])
          dsimp only at e
          have kept : (bare y.refused).keep k = (bare rs').keep k := by rw [e']; exact keep_more fun r hr => hm' r hr
          refine ⟨⟨m ++ m', by simp only [Pass.after, e', e, List.append_assoc], fun r hr => ?_⟩, ?_⟩
          · rcases List.mem_append.mp hr with hr | hr
            · exact Nat.le_of_eq (hm r hr).symm
            · exact Nat.le_of_succ_le (hm' r hr)
          · show Chain (s :: ss) (A :: (bare y.refused).texts (k + 1) (mix A B ((bare y.refused).keep k)) Ms)
            rw [kept]
            exact chain_cons ⟨ha.trans hb.symm, hs.trans (mix_size ..).symm, clean⟩ c
    · cases h
  | [], _, _, _, _ :: _, _, h, _, _ => by cases h
  | _ :: _, _, _, _, [], _, h, _, _ => by cases h

def sick (wf : Module → Except Why Unit) (Ms : List Module) : Option Why :=
  (Ms.map fun M => Task.spawn fun _ => match M.flaw with
    | some x => some (.text 1 s!"{((M.head? x.fn).map (·.path)).getD "?"}, b{x.blk}, place {x.pos}: {x.what}")
    | none => match wf M with
      | .ok _ => none
      | .error w => some w).findSome? Task.get

def Sound (wf : Module → Except Why Unit) : Prop := ∀ {M : Module}, M.flaw = none → wf M = .ok () → ∀ W, Fine W M

theorem sick_none {wf : Module → Except Why Unit} {Ms : List Module} (h : sick wf Ms = none) :
    ∀ M ∈ Ms, M.flaw = none ∧ wf M = .ok () := by
  intro M hM
  have := List.findSome?_eq_none_iff.mp h _ (List.mem_map.mpr ⟨M, hM, rfl⟩)
  split at this
  · cases this
  · rename_i h1
    split at this
    · rename_i u h2; exact ⟨h1, h2⟩
    · cases this

structure Found where
  report : Report
  stages : List Tally
  rounds : Nat
  read : List Module

def nothing : Module := ⟨⟨"", false, ⟨#[], #[], #[]⟩, [], #[], #[], #[], none, none, none⟩, .opt, #[]⟩

def Found.pairs (x : Found) : Array (Module × Module) :=
  ((x.report.texts 0 (x.read.headD nothing) x.read.tail).zip x.read.tail).toArray

def settle (wf : Module → Except Why Unit) (step limit : Nat) (ss : List Stage) (I : Module) (Ms : List Module) : Except Why Found :=
  match pass step limit ss 0 [] I Ms with
  | .error w => .error w
  | .ok x => match sick wf ((bare x.refused).texts 0 I Ms) with
    | some w => .error w
    | none =>
      let t := Tally.all x.tallies
      .ok ⟨⟨t.same, t.fits, x.refused⟩, x.tallies, x.rounds, I :: Ms⟩

theorem texts_refused {r s : Report} (h : r.refused = s.refused) : ∀ (Ms : List Module) (k : Nat) (A : Module),
    r.texts k A Ms = s.texts k A Ms
  | [], _, _ => rfl
  | B :: Ms, k, A => by
    unfold Report.texts Report.keep
    rw [h, texts_refused h]

structure Holds (wf : Module → Except Why Unit) (ss : List Stage) (r : Report) (I : Module) (Ms : List Module) : Prop where
  well : ∀ M ∈ r.texts 0 I Ms, M.flaw = none ∧ wf M = .ok ()
  chain : Chain ss (r.texts 0 I Ms)

theorem Holds.of {wf : Module → Except Why Unit} {ss : List Stage} {r : Report} {I : Module} {Ms : List Module}
    (h : (∀ M ∈ (bare r.refused).texts 0 I Ms, M.flaw = none ∧ wf M = .ok ()) ∧ Chain ss ((bare r.refused).texts 0 I Ms)) :
    Holds wf ss r I Ms := by
  have e := texts_refused (r := r) (s := bare r.refused) rfl Ms 0 I
  exact ⟨e ▸ h.1, e ▸ h.2⟩

theorem settle_holds {wf : Module → Except Why Unit} {step limit : Nat} {ss : List Stage} {I : Module} {Ms : List Module}
    (ht : ∀ M ∈ Ms, M.tab = I.tab) {x : Found} (h : settle wf step limit ss I Ms = .ok x) : Holds wf ss x.report I Ms := by
  unfold settle at h
  split at h
  · cases h
  · rename_i y hp
    split at h
    · cases h
    · rename_i hs
      cases h
      exact .of ⟨sick_none hs, (pass_chain hp rfl ht).2⟩

theorem Holds.sound {Z : Starts} {wf : Module → Except Why Unit} {ss : List Stage} {r : Report} {I : Module} {Ms : List Module}
    (h : Holds wf ss r I Ms) (hw : Sound wf) (W : World) (g : Under Z W ss (r.texts 0 I Ms)) :
    RefinesFrom (fun f as m => Z f as m ∧ ¬ Inner ss (r.texts 0 I Ms) f) W I (r.last I Ms) :=
  Report.sound g (fun M hM => hw (h.well M hM).1 (h.well M hM).2 W) h.chain

theorem Holds.plain {wf : Module → Except Why Unit} {ss : List Stage} (p : ∀ s ∈ ss, s.Plain) {r : Report} {I : Module}
    {Ms : List Module} (h : Holds wf ss r I Ms) (hw : Sound wf) (W : World) : Refines W I (r.last I Ms) :=
  Report.plain_sound p (fun M hM => hw (h.well M hM).1 (h.well M hM).2 W) h.chain

def limit : Nat := 32

def full (wf : Module → Except Why Unit) (ss : List Stage) (ts : List ByteArray) : Except Why Found :=
  match Read.texts ts with
  | .error w => .error w
  | .ok [] => .error (.text 1 "no text")
  | .ok (I :: Ms) => settle wf 63 limit ss I Ms

def run (wf : Module → Except Why Unit) (ss : List Stage) (ts : List ByteArray) : Except Why Report :=
  match full wf ss ts with
  | .ok x => .ok x.report
  | .error w => .error w

theorem full_checked {wf : Module → Except Why Unit} {ss : List Stage} {ts : List ByteArray} {x : Found}
    (h : full wf ss ts = .ok x) : ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ Holds wf ss x.report I Ms := by
  unfold full at h
  split at h
  · cases h
  · cases h
  · rename_i I Ms hr
    exact ⟨I, Ms, hr, settle_holds (fun M hM => (Read.texts_same hr (by simp [hM]) (by simp)).1) h⟩

theorem checked {wf : Module → Except Why Unit} {ss : List Stage} {ts : List ByteArray} {r : Report}
    (h : run wf ss ts = .ok r) : ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ Holds wf ss r I Ms := by
  unfold run at h
  split at h
  · rename_i hf
    cases h
    exact full_checked hf
  · cases h

theorem under_sound {wf : Module → Except Why Unit} (hw : Sound wf) {ss : List Stage} {ts : List ByteArray} {r : Report}
    (h : run wf ss ts = .ok r) (W : World) : ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧
      ∀ Z : Starts, Under Z W ss (r.texts 0 I Ms) → RefinesFrom (fun f as m => Z f as m ∧ ¬ Inner ss (r.texts 0 I Ms) f) W I (r.last I Ms) := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  exact ⟨I, Ms, h1, fun _ => h2.sound hw W⟩

theorem sound {wf : Module → Except Why Unit} (hw : Sound wf) {ss : List Stage} (p : ∀ s ∈ ss, s.Plain) {ts : List ByteArray}
    {r : Report} (h : run wf ss ts = .ok r) (W : World) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ Refines W I (r.last I Ms) := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  exact ⟨I, Ms, h1, h2.plain p hw W⟩

theorem whole {wf : Module → Except Why Unit} (hw : Sound wf) {ss : List Stage} (p : ∀ s ∈ ss, s.Plain) {ts : List ByteArray}
    {r : Report} (h : run wf ss ts = .ok r) (hr : r.refused = []) (W : World) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ Refines W I ((I :: Ms).getLast (by simp)) := by
  obtain ⟨I, Ms, h1, h2⟩ := sound hw p h W
  exact ⟨I, Ms, h1, Report.last_none hr I Ms ▸ h2⟩

end Ir.Gate
