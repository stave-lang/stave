import Boundary.Counts

open Model

namespace Boundary

section Poison

def caught (x : Act Unit) : Act Unit := fun w =>
  match x w with
  | .stop w' => .ok () w'
  | r => r

def hostRun : List (Act Unit) → Act Unit
  | [] => return ()
  | e :: es => do
    caught e
    hostRun es

def guarded (flag : Ptr) (e : Act Unit) : Act Unit := do
  let f ← Act.read flag
  Act.guard (f = 0)
  Act.write flag 1
  e
  Act.write flag 0

structure Flagged (flag : Ptr) (v : Nat) (w : World) : Prop where
  owns : w.mem.Owns flag.block flag.off flag.tag
  value : w.mem.valAt flag.block flag.off = some v

inductive Export where
  | work (e : Act Unit)
  | report (e : Act Unit)

def Export.run (flag : Ptr) : Export → Act Unit
  | .work e => guarded flag e
  | .report e => e

def opened (flag : Ptr) (x : Act Unit) : Act Unit := do
  Act.write flag 0
  x
  let f ← Act.read flag
  Act.guard (f = 0)
  Act.write flag 1

def Steady (flag : Ptr) (Inv : World → Prop) : Prop :=
  ∀ w m, Inv w → SameShape w.mem m → (m.valAt flag.block flag.off).isSome → (∀ i t, w.mem.Owns flag.block i t → t = flag.tag → m.Owns flag.block i t) →
    (∀ b o, (b ≠ flag.block ∨ o ≠ flag.off) → m.slotAt b o = w.mem.slotAt b o) → Inv { w with mem := m }

def Apart (rep : Nat) (P : World → Prop) : Prop := ∀ w m, P w → Untouched rep w.mem m → P { w with mem := m }

structure Shielded (flag : Ptr) (rep : Nat) (Inv Keep : World → Prop) : Prop where
  apart : flag.block ≠ rep
  inv : Steady flag Inv
  invRep : Apart rep Inv
  keep : Steady flag Keep

def Settled (flag : Ptr) (Inv Keep : World → Prop) (w : World) : Prop :=
  Keep w ∧ ((Flagged flag 0 w ∧ Inv w) ∨ Flagged flag 1 w)

def Restores (flag : Ptr) (Inv Keep : World → Prop) (e : Act Unit) : Prop :=
  ∀ w, Inv w → Keep w → Flagged flag 1 w →
    Act.Ensures e w (fun _ w' => Inv w' ∧ Keep w' ∧ Flagged flag 1 w') (Settled flag Inv Keep)

def Reports (rep : Nat) (Keep : World → Prop) (e : Act Unit) : Prop :=
  ∀ w, Keep w → Act.Ensures e w (fun _ w' => ∃ m, w' = { w with mem := m } ∧ Untouched rep w.mem m ∧ Keep w')
    (fun w' => ∃ m, w' = { w with mem := m } ∧ Untouched rep w.mem m ∧ Keep w')

theorem ensures_caught {x : Act Unit} {w : World} {Q : Unit → World → Prop} {S : World → Prop} (h : Act.Ensures x w Q S) :
    Act.Ensures (caught x) w (fun _ w' => Q () w' ∨ S w') (fun _ => False) := by
  unfold Act.Ensures at h ⊢
  unfold caught
  cases hx : x w with
  | ok a w' => rw [hx] at h; exact .inl h
  | stop w' => rw [hx] at h; exact .inr h
  | ub => rw [hx] at h; exact h.elim

theorem flag_read {flag : Ptr} {v : Nat} {w : World} (hf : Flagged flag v w) :
    ∃ m', Act.read flag w = .ok v { w with mem := m' } ∧ Flagged flag v { w with mem := m' } ∧
      ∀ P, Steady flag P → P w → P { w with mem := m' } := by
  obtain ⟨m', hr, ho, hv, _, _, hoth⟩ := hf.owns.read hf.value
  refine ⟨m', by simp only [Act.read, Act.onMem, hr], ⟨ho, hv⟩, fun P hs hi => hs w m' hi (.read hr) (by rw [hv]; rfl) ?_ hoth⟩
  intro i t hi ht
  subst ht
  by_cases h : i = flag.off
  · subst h; exact ho
  · exact hi.of_slot (hoth _ _ (.inr h))

theorem flag_write {flag : Ptr} {v : Nat} {w : World} (hf : Flagged flag v w) (u : Nat) :
    ∃ m', Act.write flag u w = .ok () { w with mem := m' } ∧ Flagged flag u { w with mem := m' } ∧
      ∀ P, Steady flag P → P w → P { w with mem := m' } := by
  obtain ⟨m', hr, ho, hv, _, _, hoth⟩ := hf.owns.write u
  refine ⟨m', by simp only [Act.write, Act.onMem, hr, Option.map_some], ⟨ho, hv⟩,
    fun P hs hi => hs w m' hi (.write hr) (by rw [hv]; rfl) ?_ hoth⟩
  intro i t hi ht
  subst ht
  by_cases h : i = flag.off
  · subst h; exact ho
  · exact hi.of_slot (hoth _ _ (.inr h))

theorem Flagged.apart {flag : Ptr} {rep v : Nat} {w : World} {m : Mem} (hf : Flagged flag v w) (ha : flag.block ≠ rep)
    (hu : Untouched rep w.mem m) : Flagged flag v { w with mem := m } :=
  ⟨hf.owns.of_slot (hu.other _ _ ha), (valAt_same (hu.other _ _ ha)).trans hf.value⟩

theorem poisoned_refuses {flag : Ptr} {w : World} {v : Nat} (hf : Flagged flag v w) (hv : v ≠ 0) (e : Act Unit) :
    ∃ m', guarded flag e w = .stop { w with mem := m' } ∧ Flagged flag v { w with mem := m' } ∧
      ∀ P, Steady flag P → P w → P { w with mem := m' } := by
  obtain ⟨m', hr, hf', hp⟩ := flag_read hf
  refine ⟨m', ?_, hf', hp⟩
  unfold guarded
  simp only [Act.bind_def, hr, Act.guard, hv, ite_false]

theorem guarded_ok {flag : Ptr} {rep : Nat} {Inv Keep : World → Prop} {e : Act Unit} {w : World}
    (hs : Shielded flag rep Inv Keep) (he : Restores flag Inv Keep e) (h : Settled flag Inv Keep w) :
    Act.Ensures (guarded flag e) w (fun _ => Settled flag Inv Keep) (Settled flag Inv Keep) := by
  obtain ⟨hk, ⟨hf, hi⟩ | hf⟩ := h
  · obtain ⟨m₁, h₁, hf₁, p₁⟩ := flag_read hf
    obtain ⟨m₂, h₂, hf₂, p₂⟩ := flag_write hf₁ 1
    unfold guarded
    refine Act.ensures_bind (R := fun f w' => f = 0 ∧ w' = { w with mem := m₁ }) (by unfold Act.Ensures; rw [h₁]; exact ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Act.ensures_bind (R := fun _ w' => w' = { w with mem := m₁ }) (Act.ensures_guard (fun _ => rfl) (fun hn => absurd rfl hn)) ?_
    rintro _ _ rfl
    refine Act.ensures_bind (R := fun _ w' => Inv w' ∧ Keep w' ∧ Flagged flag 1 w') (by
      unfold Act.Ensures; rw [h₂]; exact ⟨p₂ _ hs.inv (p₁ _ hs.inv hi), p₂ _ hs.keep (p₁ _ hs.keep hk), hf₂⟩) ?_
    rintro _ w₂ ⟨hi', hk', hf'⟩
    refine Act.ensures_bind (he w₂ hi' hk' hf') ?_
    rintro _ w₃ ⟨hi₃, hk₃, hf₃⟩
    obtain ⟨m₄, h₄, hf₄, p₄⟩ := flag_write hf₃ 0
    unfold Act.Ensures
    rw [h₄]; exact ⟨p₄ _ hs.keep hk₃, .inl ⟨hf₄, p₄ _ hs.inv hi₃⟩⟩
  · obtain ⟨m', h', hf', p'⟩ := poisoned_refuses hf (by decide) e
    unfold Act.Ensures
    rw [h']; exact ⟨p' _ hs.keep hk, .inr hf'⟩

theorem report_ok {flag : Ptr} {rep : Nat} {Inv Keep : World → Prop} {e : Act Unit} {w : World}
    (hs : Shielded flag rep Inv Keep) (he : Reports rep Keep e) (h : Settled flag Inv Keep w) :
    Act.Ensures e w (fun _ => Settled flag Inv Keep) (Settled flag Inv Keep) := by
  have key : ∀ w', (∃ m, w' = { w with mem := m } ∧ Untouched rep w.mem m ∧ Keep w') → Settled flag Inv Keep w' := by
    rintro _ ⟨m, rfl, hu, hk⟩
    refine ⟨hk, ?_⟩
    rcases h.2 with ⟨hf, hi⟩ | hf
    · exact .inl ⟨hf.apart hs.apart hu, hs.invRep _ _ hi hu⟩
    · exact .inr (hf.apart hs.apart hu)
  exact Act.ensures_mono (he w h.1) (fun _ w' => key w') key

theorem poisoned_host_ok {flag : Ptr} {rep : Nat} {Inv Keep : World → Prop} (hs : Shielded flag rep Inv Keep) :
    ∀ (es : List Export) {w : World}, (∀ e, .work e ∈ es → Restores flag Inv Keep e) → (∀ e, .report e ∈ es → Reports rep Keep e) →
    Settled flag Inv Keep w →
    Act.Ensures (hostRun (es.map (Export.run flag))) w (fun _ => Settled flag Inv Keep) (fun _ => False)
  | [], _, _, _, h => Act.ensures_pure h
  | e :: es, w, he, hr, h => by
    have one : Act.Ensures (e.run flag) w (fun _ => Settled flag Inv Keep) (Settled flag Inv Keep) := by
      cases e with
      | work x => exact guarded_ok hs (he x List.mem_cons_self) h
      | report x => exact report_ok hs (hr x List.mem_cons_self) h
    refine Act.ensures_bind (ensures_caught one) ?_
    intro _ w' h'
    exact poisoned_host_ok hs es (fun e' h₁ => he e' (List.mem_cons_of_mem _ h₁)) (fun e' h₁ => hr e' (List.mem_cons_of_mem _ h₁))
      (h'.elim id id)

theorem callbacks_refused {flag : Ptr} {rep : Nat} {Keep : World → Prop} (ha : flag.block ≠ rep) (hk : Steady flag Keep) :
    ∀ (es : List Export) {w : World}, (∀ e, .report e ∈ es → Reports rep Keep e) → Keep w → Flagged flag 1 w →
    Act.Ensures (hostRun (es.map (Export.run flag))) w (fun _ w' => Keep w' ∧ Flagged flag 1 w' ∧
      ∀ P, Steady flag P → Apart rep P → P w → P w') (fun _ => False)
  | [], _, _, h, hf => Act.ensures_pure ⟨h, hf, fun _ _ _ hp => hp⟩
  | e :: es, w, hr, h, hf => by
    have one : Act.Ensures (caught (e.run flag)) w (fun _ w' => Keep w' ∧ Flagged flag 1 w' ∧
        ∀ P, Steady flag P → Apart rep P → P w → P w') (fun _ => False) := by
      cases e with
      | work x =>
        obtain ⟨m', h', hf', p'⟩ := poisoned_refuses hf (by decide) x
        unfold Act.Ensures caught Export.run
        simp only [h']
        exact ⟨p' _ hk h, hf', fun P hs _ hp => p' P hs hp⟩
      | report x =>
        have key : ∀ w', (∃ m, w' = { w with mem := m } ∧ Untouched rep w.mem m ∧ Keep w') → Keep w' ∧ Flagged flag 1 w' ∧
            ∀ P, Steady flag P → Apart rep P → P w → P w' := by
          rintro _ ⟨m, rfl, hu, hk'⟩
          exact ⟨hk', hf.apart ha hu, fun P _ hp' hp => hp' _ _ hp hu⟩
        exact Act.ensures_mono (ensures_caught (hr x List.mem_cons_self w h)) (fun _ w' hq => hq.elim (key w') (key w'))
          (fun _ hq => hq)
    refine Act.ensures_bind one ?_
    rintro _ w' ⟨h', hf', p'⟩
    exact Act.ensures_mono (callbacks_refused ha hk es (fun e' h₁ => hr e' (List.mem_cons_of_mem _ h₁)) h' hf')
      (fun _ _ ⟨h₂, hf₂, p₂⟩ => ⟨h₂, hf₂, fun P h1 h2 hp => p₂ P h1 h2 (p' P h1 h2 hp)⟩) (fun _ hq => hq)

theorem Restores.then {flag : Ptr} {Inv Keep : World → Prop} {x y : Act Unit} (hx : Restores flag Inv Keep x)
    (hy : Restores flag Inv Keep y) : Restores flag Inv Keep (do x; y) := fun w hi hk hf =>
  Act.ensures_bind (hx w hi hk hf) (fun _ w' ⟨h1, h2, h3⟩ => hy w' h1 h2 h3)

theorem opened_restores {flag : Ptr} {rep : Nat} {Inv Keep : World → Prop} (hs : Shielded flag rep Inv Keep) {x : Act Unit}
    (hx : ∀ w, Settled flag Inv Keep w → Act.Ensures x w (fun _ => Settled flag Inv Keep) (Settled flag Inv Keep)) :
    Restores flag Inv Keep (opened flag x) := by
  intro w hi hk hf
  obtain ⟨m₁, h₁, hf₁, p₁⟩ := flag_write hf 0
  unfold opened
  refine Act.ensures_bind (R := fun _ => Settled flag Inv Keep) (by
    unfold Act.Ensures; rw [h₁]; exact ⟨p₁ _ hs.keep hk, .inl ⟨hf₁, p₁ _ hs.inv hi⟩⟩) ?_
  intro _ w₁ h
  refine Act.ensures_bind (hx w₁ h) ?_
  rintro _ w₂ ⟨hk₂, ⟨hf₂, hi₂⟩ | hf₂⟩
  · obtain ⟨m₃, h₃, hf₃, p₃⟩ := flag_read hf₂
    obtain ⟨m₄, h₄, hf₄, p₄⟩ := flag_write hf₃ 1
    unfold Act.Ensures
    simp only [Act.bind_def, h₃, Act.guard, ite_true, h₄]
    exact ⟨p₄ _ hs.inv (p₃ _ hs.inv hi₂), p₄ _ hs.keep (p₃ _ hs.keep hk₂), hf₄⟩
  · obtain ⟨m₃, h₃, hf₃, p₃⟩ := flag_read hf₂
    unfold Act.Ensures
    simp only [Act.bind_def, h₃, Act.guard, show ¬ (1 : Nat) = 0 by decide, ite_false]
    exact ⟨p₃ _ hs.keep hk₂, .inr hf₃⟩

theorem opened_calls_restore {flag : Ptr} {rep : Nat} {Inv Keep : World → Prop} (hs : Shielded flag rep Inv Keep) (es : List Export)
    (he : ∀ e, .work e ∈ es → Restores flag Inv Keep e) (hr : ∀ e, .report e ∈ es → Reports rep Keep e) :
    Restores flag Inv Keep (opened flag (hostRun (es.map (Export.run flag)))) :=
  opened_restores hs (fun _ h => Act.ensures_mono (poisoned_host_ok hs es he hr h) (fun _ _ hq => hq) (fun _ hq => hq.elim))

def onStop (flag : Ptr) (e : Act Unit) : Act Unit := fun w =>
  match e w with
  | .stop w' =>
    match Act.write flag 1 w' with
    | .ok _ w'' => .stop w''
    | r => r
  | r => r

def entered (flag : Ptr) (e : Act Unit) : Act Unit := do
  let f ← Act.read flag
  Act.guard (f = 0)
  e

def table : Buf := packedBuf [0, 1, 7, 8] 0

def flagAt : Ptr := table.ptr.add 0

def lengthAt : Ptr := wordOf (packed [0, 1, 7, 8] 0)

def advance : Act Unit := do
  Act.write (table.ptr.add 1) 5
  Act.write lengthAt 26
  Act.guard False
  Act.write (table.ptr.add 1) 0

def lookup : Act Unit := do
  let i ← Act.read (table.ptr.add 1)
  let _ ← Act.read (table.ptr.add (2 + i))
  return ()

def readLength : Act Unit := do
  let _ ← Act.read lengthAt
  return ()

def tableWorld : World := { mem := withWord (packed [0, 1, 7, 8] 0) 0 }

def IndexOk (w : World) : Prop := ∃ f i x y, table.Holds w.mem [f, i, x, y] ∧ i < 2

def LengthOk (w : World) : Prop :=
  w.mem.Owns lengthAt.block lengthAt.off lengthAt.tag ∧ ∃ n, w.mem.valAt lengthAt.block lengthAt.off = some n

theorem call_after_trap_fails : hostRun [advance, lookup] tableWorld = .ub := rfl

theorem unlatched_trap_slips :
    hostRun [entered flagAt advance, entered flagAt (onStop flagAt lookup)] tableWorld = .ub := rfl

def callsBack (inner : Act Unit) : Act Unit := do
  caught inner
  lookup

theorem latched_nested_fails :
    hostRun [entered flagAt (onStop flagAt (callsBack (entered flagAt (onStop flagAt advance))))] tableWorld = .ub := rfl

theorem exempt_nested_fails : hostRun [guarded flagAt (callsBack advance)] tableWorld = .ub := rfl

def openedUntested (flag : Ptr) (x : Act Unit) : Act Unit := do
  Act.write flag 0
  x
  Act.write flag 1

theorem opened_untested_fails :
    hostRun [guarded flagAt (do openedUntested flagAt (hostRun [guarded flagAt advance]); lookup)] tableWorld = .ub := rfl

theorem length_after_trap : (∃ w', (do caught (guarded flagAt advance); Act.read lengthAt : Act Nat) tableWorld = .ok 26 w') ∧
    ∃ w', (do caught (guarded flagAt advance); guarded flagAt readLength : Act Unit) tableWorld = .stop w' := ⟨⟨_, rfl⟩, _, rfl⟩

theorem index_flagged {w : World} {f i x y : Nat} (h : table.Holds w.mem [f, i, x, y]) : Flagged flagAt f w := by
  refine ⟨h.room.owns 0 (by decide), h.elems 0 (by decide)⟩

theorem index_steady : Steady flagAt IndexOk := by
  rintro w m ⟨f, i, x, y, h, hi⟩ hs hv ho hoth
  obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hv
  refine ⟨f', i, x, y, ⟨Room.shape h.room hs (fun j hj => ho j _ hj rfl), h.len, fun j hj => ?_⟩, hi⟩
  match j with
  | 0 => exact hf'
  | j + 1 => exact (valAt_same (hoth _ _ (.inr (Nat.succ_ne_zero j)))).trans (h.elems (j + 1) hj)

theorem index_shielded : Shielded flagAt 1 IndexOk LengthOk where
  apart := by decide
  inv := index_steady
  invRep := fun _ _ ⟨f, i, x, y, h, hi⟩ hu => ⟨f, i, x, y, Holds.same h hu.shape (fun _ _ => hu.other _ _ (by decide)), hi⟩
  keep := fun _ _ ⟨ho, n, hn⟩ _ _ _ hoth => ⟨ho.of_slot (hoth _ _ (.inl (by decide))), n, (valAt_same (hoth _ _ (.inl (by decide)))).trans hn⟩

theorem table_start : Settled flagAt IndexOk LengthOk tableWorld :=
  have h : table.Holds tableWorld.mem [0, 1, 7, 8] := withWord_holds (packed_holds _ _) Nat.zero_lt_one
  ⟨⟨(withWord_word _ _).1, 0, (withWord_word _ _).2⟩, .inl ⟨index_flagged h, 0, 1, 7, 8, h, by decide⟩⟩

theorem flag_is {w : World} {f i x y v : Nat} (h : table.Holds w.mem [f, i, x, y]) (hf : Flagged flagAt v w) : f = v := by
  have h1 := (index_flagged h).value
  rw [hf.value] at h1
  exact (Option.some.inj h1).symm

theorem LengthOk.kept {w w' : World} (h : LengthOk w) (hu : Untouched table.ptr.block w.mem w'.mem) : LengthOk w' :=
  ⟨h.1.of_slot (hu.other _ _ (by decide)), h.2.imp fun _ hn => (valAt_same (hu.other _ _ (by decide))).trans hn⟩

theorem advance_restores : Restores flagAt IndexOk LengthOk advance := by
  rintro w ⟨f, i, x, y, h, hi⟩ hk hf
  cases flag_is h hf
  refine Act.ensures_bind (R := fun _ w' => table.Holds w'.mem [1, 5, x, y] ∧ LengthOk w')
    (ensures_write h (by decide) (fun m' hh hu => ⟨hh, hk.kept hu⟩)) ?_
  rintro _ w₁ ⟨h₁, ho, _⟩
  obtain ⟨m', hw, ho', hv, _, _, hoth⟩ := ho.write 26
  refine Act.ensures_bind (R := fun _ w' => table.Holds w'.mem [1, 5, x, y] ∧ LengthOk w')
    (Act.ensures_onMem (a := ()) (m := m') (by rw [hw]; rfl)
      ⟨Holds.same h₁ (.write hw) (fun _ _ => hoth _ _ (.inl (by decide))), ho', 26, hv⟩) ?_
  rintro _ w₂ ⟨h₂, hk₂⟩
  exact Act.ensures_bind (R := fun _ _ => False) (Act.ensures_guard (fun hc => hc.elim) (fun _ => ⟨hk₂, .inr (index_flagged h₂)⟩))
    (fun _ _ hc => hc.elim)

theorem lookup_restores : Restores flagAt IndexOk LengthOk lookup := by
  rintro w ⟨f, i, x, y, h, hi⟩ hk hf
  cases flag_is h hf
  refine Act.ensures_bind (R := fun u w' => u = i ∧ table.Holds w'.mem [1, i, x, y] ∧ LengthOk w')
    (ensures_read h (by decide) (fun u m' hv hh hu => ⟨(Option.some.inj hv).symm, hh, hk.kept hu⟩)) ?_
  rintro k w' ⟨rfl, h', hk'⟩
  have hlt : 2 + k < table.len := by
    show 2 + k < 4
    omega
  refine Act.ensures_bind (R := fun _ w' => table.Holds w'.mem [1, k, x, y] ∧ LengthOk w')
    (ensures_read h' hlt (fun _ m' _ hh hu => ⟨hh, hk'.kept hu⟩)) ?_
  rintro _ w₂ ⟨h₂, hk₂⟩
  exact Act.ensures_pure ⟨⟨_, _, _, _, h₂, hi⟩, hk₂, index_flagged h₂⟩

theorem read_length_reports : Reports 1 LengthOk readLength := by
  rintro w ⟨ho, n, hn⟩
  obtain ⟨m', hr, ho', hv, _, _, hoth⟩ := ho.read hn
  refine Act.ensures_bind (R := fun _ w' => ∃ m, w' = { w with mem := m } ∧ Untouched 1 w.mem m ∧ LengthOk w')
    (Act.ensures_onMem hr ⟨m', rfl, ⟨.read hr, fun _ _ hb => hoth _ _ (.inl hb)⟩, ho', n, hv⟩) (fun _ _ h => Act.ensures_pure h)

theorem call_after_trap_refused : Act.Ensures
    (hostRun ([.work advance, .report readLength, .work lookup, .report readLength].map (Export.run flagAt))) tableWorld
    (fun _ => Settled flagAt IndexOk LengthOk) (fun _ => False) := by
  refine poisoned_host_ok index_shielded _ (fun e he => ?_) (fun e he => ?_) table_start
  · simp only [List.mem_cons, Export.work.injEq, reduceCtorEq, List.not_mem_nil, false_or, or_false] at he
    rcases he with rfl | rfl
    · exact advance_restores
    · exact lookup_restores
  · simp only [List.mem_cons, Export.report.injEq, reduceCtorEq, List.not_mem_nil, false_or, or_false] at he
    rcases he with rfl | rfl <;> exact read_length_reports

theorem opened_nested_ok : Act.Ensures
    (guarded flagAt (do opened flagAt (hostRun ([.work advance].map (Export.run flagAt))); lookup)) tableWorld
    (fun _ => Settled flagAt IndexOk LengthOk) (Settled flagAt IndexOk LengthOk) := by
  refine guarded_ok index_shielded (Restores.then (opened_calls_restore index_shielded [.work advance] (fun e he => ?_)
    (fun e he => by simp at he)) lookup_restores) table_start
  cases List.mem_singleton.mp he
  exact advance_restores

theorem opened_nested_runs : (∃ w', guarded flagAt (do opened flagAt (hostRun [guarded flagAt lookup]); lookup) tableWorld = .ok () w') ∧
    ∃ w', guarded flagAt (do opened flagAt (hostRun [guarded flagAt advance]); lookup) tableWorld = .stop w' :=
  ⟨⟨_, rfl⟩, _, rfl⟩

end Poison

end Boundary
