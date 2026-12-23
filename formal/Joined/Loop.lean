import Threads
import Buffers

open Model

namespace Joined

section
variable {m m' : Mem} {ts ts' : Threads.Pool} {ls : List Threads.Lease}

theorem turn_frame (h : Threads.Split m ts ls) (hr : Threads.Turn m ts m' ts') :
    (m.Fresh → m'.Fresh) ∧ (∀ b o, (m.valAt b o).isSome → (m'.valAt b o).isSome) ∧
      ∀ b o, (∀ l ∈ ls, ¬ l.own.holds b o ∧ ¬ l.seen.holds b o) → m'.slotAt b o = m.slotAt b o := by
  cases hr with
  | go ht hm =>
    obtain ⟨l, hl, hs⟩ := h.lease_at ht
    have hmem := Threads.mem_of_at hl
    cases hm with
    | read hm =>
      obtain ⟨hp, _⟩ := hs
      refine ⟨fun hf => hf.read hm, fun b o hv => by rw [Threads.read_vals hm]; exact hv, fun b o hn => ?_⟩
      refine Threads.read_other hm (fun ⟨e1, e2⟩ => ?_)
      subst e1; subst e2
      exact hp.elim (fun g => (hn l hmem).1 g.holds) (fun g => (hn l hmem).2 g.holds)
    | write hm =>
      obtain ⟨hp, _⟩ := hs
      refine ⟨fun hf => hf.write hm, fun b o hv => ?_, fun b o hn => ?_⟩
      · rw [Threads.write_vals hm]
        unfold Threads.put
        split
        · rfl
        · exact hv
      · refine Threads.write_other hm (fun ⟨e1, e2⟩ => ?_)
        subst e1; subst e2
        exact (hn l hmem).1 hp.holds

theorem turns_frame (h : Threads.Split m ts ls) (hr : Threads.Turns m ts m' ts') :
    (m.Fresh → m'.Fresh) ∧ (∀ b o, (m.valAt b o).isSome → (m'.valAt b o).isSome) ∧
      ∀ b o, (∀ l ∈ ls, ¬ l.own.holds b o ∧ ¬ l.seen.holds b o) → m'.slotAt b o = m.slotAt b o := by
  induction hr with
  | refl => exact ⟨id, fun _ _ h => h, fun _ _ _ => rfl⟩
  | step h1 h2 ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    obtain ⟨b1, b2, b3⟩ := turn_frame (h.turns h1) h2
    exact ⟨fun hf => b1 (a1 hf), fun b o hv => b2 b o (a2 b o hv), fun b o hn => (b3 b o hn).trans (a3 b o hn)⟩

end

def regionOf (q : Buffers.Part) : Threads.Region := ⟨q.ptr.block, q.ptr.off, q.len, q.ptr.tag⟩

theorem holds_covers {q : Buffers.Part} {b o : Nat} : (regionOf q).holds b o ↔ q.covers b o := Iff.rfl

theorem full_is_ready {m : Mem} {q : Buffers.Part} : Buffers.Full m q ↔
    (regionOf q).Ready m ∧ ∀ b o, q.covers b o → (m.valAt b o).isSome := by
  rw [Buffers.full_covers]
  exact ⟨fun h => ⟨fun b o hc => (h b o hc).1, fun b o hc => (h b o hc).2⟩, fun h b o hc => ⟨h.1 b o hc, h.2 b o hc⟩⟩

theorem apart_is_apart {p q : Buffers.Part} (h : Buffers.Apart p q) : (regionOf p).apart (regionOf q) := Threads.apart_of h

def eachBody (q : Buffers.Part) (f : Nat → Nat → Nat) (k : Nat) : Threads.Thread :=
  .read (q.ptr.add k) (fun v => .write (q.ptr.add k) (f k v) .done)

def eachLease (q : Buffers.Part) (k : Nat) : Threads.Lease := ⟨[⟨q.ptr.block, q.ptr.off + k, 1, q.ptr.tag⟩], []⟩

theorem lease_covers {q : Buffers.Part} {k b o : Nat} : (eachLease q k).own.holds b o ↔ b = q.ptr.block ∧ o = q.ptr.off + k := by
  simp only [eachLease, Threads.Part.holds, Threads.Region.holds, List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨rfl, h1, h2⟩; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩

theorem lease_has {q : Buffers.Part} {k : Nat} : (eachLease q k).own.has (q.ptr.add k) :=
  ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩

theorem each_bodies {m : Mem} {q : Buffers.Part} (h : Buffers.Full m q) (f : Nat → Nat → Nat) :
    Threads.Bodies m 0 q.len (eachBody q f) (eachLease q) where
  stays := fun k _ hk => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h k hk).2
    exact ⟨.inl lease_has, v, hv, lease_has, trivial⟩
  ready := fun k _ hk r hr b o hh => by
    have : (eachLease q k).own.holds b o := ⟨r, hr, hh⟩
    obtain ⟨rfl, rfl⟩ := lease_covers.mp this
    rw [List.mem_singleton.mp hr]; exact (h k hk).1
  shown := fun _ _ _ r hr => by cases hr
  within := fun _ _ _ => List.pairwise_singleton _ _
  apart := fun j k _ hjk _ r hr s hs b o h1 h2 => by
    obtain ⟨_, e1⟩ := lease_covers.mp ⟨r, hr, h1⟩
    obtain ⟨_, e2⟩ := lease_covers.mp ⟨s, hs, h2⟩
    omega
  aside := fun _ _ _ _ _ _ _ _ s hs => by cases hs

theorem each_frame {m : Mem} {q : Buffers.Part} (h : Buffers.Full m q) {f : Nat → Nat → Nat} (hl : 0 < q.len) {ch workers : Nat}
    (hc : 0 < ch) {s : Threads.PState Threads.Thread Mem}
    (hr : Threads.PSteps 0 q.len ch (eachBody q f) (.start m workers) s) :
    Buffers.Full s.state q ∧ (m.Fresh → s.state.Fresh) ∧
      ∀ b o, ¬ q.covers b o → s.state.slotAt b o = m.slotAt b o := by
  have hb := each_bodies h f
  obtain ⟨ts, h1, _⟩ := Threads.par_for_simulated hl hc hr
  obtain ⟨g1, g2, g3⟩ := turns_frame hb.split h1
  have hst := hb.split.turns h1
  refine ⟨full_is_ready.mpr ⟨fun b o hc => ?_, fun b o hc => g2 b o ((full_is_ready.mp h).2 b o hc)⟩, g1, fun b o hn => ?_⟩
  · obtain ⟨i, hi, rfl, rfl⟩ := Buffers.covers_index hc
    refine hst.stock.ready ⟨q.ptr.block, q.ptr.off + i, 1, q.ptr.tag⟩ ?_ _ _ ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
    exact Threads.mem_owned.mpr ⟨eachLease q i, List.mem_map.mpr ⟨i, Threads.mem_indices.mpr ⟨Nat.zero_le _, hi⟩, rfl⟩,
      List.mem_singleton.mpr rfl⟩
  · refine g3 b o (fun l hl' => ?_)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl'
    have hk' := (Threads.mem_indices.mp hk).2
    refine ⟨fun hh => ?_, fun ⟨_, hr, _⟩ => by cases hr⟩
    obtain ⟨rfl, rfl⟩ := lease_covers.mp hh
    exact hn ⟨rfl, by omega, by omega⟩

theorem each_result {m : Mem} {q : Buffers.Part} (h : Buffers.Full m q) {f : Nat → Nat → Nat} (hl : 0 < q.len) {ch workers : Nat}
    (hc : 0 < ch) (hw : 0 < workers) {s : Threads.PState Threads.Thread Mem}
    (hr : Threads.PSteps 0 q.len ch (eachBody q f) (.start m workers) s) (ho : s.over) {i v : Nat} (hi : i < q.len)
    (hv : m.valAt q.ptr.block (q.ptr.off + i) = some v) : s.state.valAt q.ptr.block (q.ptr.off + i) = some (f i v) := by
  rw [(Threads.par_for_result (each_bodies h f) hl hc hw hr ho).1 i (Nat.zero_le _) hi _ _ (lease_covers.mpr ⟨rfl, rfl⟩)]
  unfold eachBody
  rw [Threads.solo_read (v := v) hv]
  simp [Threads.solo, Threads.put, Ptr.add]

end Joined
