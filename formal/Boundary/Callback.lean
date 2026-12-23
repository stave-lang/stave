import Boundary.Counts

open Model

namespace Boundary

section Callback

def fillWithCalls (a b : Buf) : List (List Op) → Act (Int × Buf)
  | [] => do
    let r ← Act.foreign (spare a) (a.cap - a.len)
    return (r, b)
  | ops :: more => do
    let _ ← Act.foreign (spare a) (a.cap - a.len)
    let b ← script true b ops
    fillWithCalls a b more

def readWithCalls (a b : Buf) (calls : List (List Op)) : Act (Buf × Buf) := do
  let (r, b) ← fillWithCalls a b calls
  if r < 0 then return (a, b)
  Act.guard (r.toNat ≤ a.cap - a.len)
  return ({ a with len := a.len + r.toNat }, b)

theorem Room.other {m m' : Mem} {a : Buf} {blk : Nat} (h : a.Room m) (hu : Untouched blk m m') (hb : a.ptr.block ≠ blk) :
    a.Room m' :=
  Room.shape h hu.shape (fun _ ho => ho.of_slot (hu.other _ _ hb))

theorem Holds.other {m m' : Mem} {a : Buf} {xs : List Nat} {blk : Nat} (h : a.Holds m xs) (hu : Untouched blk m m')
    (hb : a.ptr.block ≠ blk) : a.Holds m' xs :=
  ⟨Room.other h.room hu hb, h.len, fun i hi => (valAt_same (hu.other _ _ hb)).trans (h.elems i hi)⟩

structure Both (a b b' : Buf) (xs : List Nat) (w w' : World) : Prop where
  ask : w'.ask = w.ask
  block : b'.ptr = b.ptr
  cap : b'.cap = b.cap
  lent : a.Holds w'.mem xs
  own : ∃ ys, b'.Holds w'.mem ys

def Stopped (a b : Buf) (w' : World) : Prop := Owned w'.mem a ∧ Owned w'.mem b

theorem fill_with_calls_ok {a : Buf} {xs : List Nat} : ∀ (calls : List (List Op)) {b : Buf} {w : World} {ys : List Nat},
    a.Holds w.mem xs → b.Holds w.mem ys → a.ptr.block ≠ b.ptr.block → Honest w →
    Act.Ensures (fillWithCalls a b calls) w (fun p w' => Both a b p.2 xs w w' ∧
      (p.1.toNat ≤ a.cap - a.len → 0 ≤ p.1 → ∃ zs, Buf.Holds w'.mem { a with len := a.len + p.1.toNat } zs))
      (Stopped a b)
  | [], b, w, ys, ha, hb, hne, hw => by
    unfold fillWithCalls
    refine Act.ensures_bind (R := fun r w' => Both a b b xs w w' ∧ (r.toNat ≤ a.cap - a.len → 0 ≤ r →
      ∃ zs, Buf.Holds w'.mem { a with len := a.len + r.toNat } zs)) ?_ (fun r w' h => Act.ensures_pure h)
    refine ensures_foreign_spare ha (hw.inside _ _ _) (fun m' hh hu hg => ?_)
    have hb' := Holds.other hb hu hne.symm
    refine ⟨⟨⟨rfl, rfl, rfl, hh, ys, hb'⟩, fun hr h0 => ?_⟩, Room.owned hh.room, Room.owned hb'.room⟩
    obtain ⟨zs, hz, _⟩ := hg _ hr (fun i hi => hw.filled _ _ _ i (by omega) (by omega))
    exact ⟨zs, hz⟩
  | ops :: more, b, w, ys, ha, hb, hne, hw => by
    unfold fillWithCalls
    refine Act.ensures_bind (R := fun _ w' => w'.ask = w.ask ∧ a.Holds w'.mem xs ∧ b.Holds w'.mem ys) ?_ ?_
    · refine ensures_foreign_spare ha (hw.inside _ _ _) (fun m' hh hu _ => ?_)
      have hb' := Holds.other hb hu hne.symm
      exact ⟨⟨rfl, hh, hb'⟩, Room.owned hh.room, Room.owned hb'.room⟩
    · rintro _ w₁ ⟨e₁, ha₁, hb₁⟩
      refine Act.ensures_bind (R := fun b' w' => Both a b b' xs w₁ w') ?_ ?_
      · refine Act.ensures_mono (script_kept hb₁ (hw.same e₁).fair ops) ?_ ?_
        · rintro b' w' ⟨e, hp, hc, hu, hy⟩
          exact ⟨e, hp, hc, Holds.other ha₁ hu hne, hy⟩
        · rintro w' ⟨hu, hy⟩
          have ha' := Holds.other ha₁ hu hne
          exact ⟨Room.owned ha'.room, hy⟩
      · rintro b' w₂ ⟨e₂, hp, hc, ha₂, zs, hz⟩
        refine Act.ensures_mono (fill_with_calls_ok more ha₂ hz (by rw [hp]; exact hne) (hw.same (e₂.trans e₁))) ?_ ?_
        · rintro p w₃ ⟨⟨e₃, hp₃, hc₃, ha₃, hy₃⟩, hg⟩
          exact ⟨⟨e₃.trans (e₂.trans e₁), hp₃.trans hp, hc₃.trans hc, ha₃, hy₃⟩, hg⟩
        · rintro w₃ ⟨h₁, h₂⟩
          exact ⟨h₁, h₂.same hp hc⟩

theorem callback_ok {w : World} {a b : Buf} {xs ys : List Nat} (ha : a.Holds w.mem xs) (hb : b.Holds w.mem ys)
    (hne : a.ptr.block ≠ b.ptr.block) (hw : Honest w) (calls : List (List Op)) :
    Act.Ensures (readWithCalls a b calls) w (fun p w' => (∃ zs, p.1.Holds w'.mem zs) ∧ (∃ zs, p.2.Holds w'.mem zs) ∧
      p.1.ptr = a.ptr ∧ p.2.ptr = b.ptr) (Stopped a b) := by
  refine Act.ensures_bind (fill_with_calls_ok calls ha hb hne hw) ?_
  rintro ⟨r, b'⟩ w' ⟨⟨_, hp, hc, ha', zs, hz⟩, hg⟩
  by_cases hr : r < 0
  · simp only [hr, ite_true]
    exact Act.ensures_pure ⟨⟨xs, ha'⟩, ⟨zs, hz⟩, rfl, hp⟩
  · simp only [hr, ite_false]
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w' ∧ r.toNat ≤ a.cap - a.len) ?_ ?_
    · exact Act.ensures_guard (fun h => ⟨rfl, h⟩) (fun _ => ⟨Room.owned ha'.room, (Room.owned hz.room).same hp hc⟩)
    · rintro _ _ ⟨rfl, h⟩
      obtain ⟨us, hu⟩ := hg h (by omega)
      exact Act.ensures_pure ⟨⟨us, hu⟩, ⟨zs, hz⟩, rfl, hp⟩

def replaced (a : Buf) : Act Buf := do
  let p ← Act.onMem (fun m => some (m.alloc a.cap))
  Act.free a.ptr
  return ⟨p, 0, a.cap⟩

def readWhileReplaced (a : Buf) : Act Buf := do
  let _ ← Act.foreign (spare a) (a.cap - a.len)
  let fresh ← replaced a
  let r ← Act.foreign (spare a) (a.cap - a.len)
  if r < 0 then return fresh
  Act.guard (r.toNat ≤ a.cap - a.len)
  return fresh

def filling (xs : List Nat) (k : Nat) : World := { mem := packed xs k, ask := fun _ p n => { ret := n, writes := fill p n } }

theorem filling_honest (xs : List Nat) (k : Nat) : Honest (filling xs k) :=
  ⟨fun _ p n => fill_inside p n rfl, fun _ p n => fill_filled p n rfl⟩

theorem callback_into_lent_fails : ∃ (w : World) (a : Buf) (xs : List Nat),
    a.Holds w.mem xs ∧ Honest w ∧ (∀ t p n, (w.ask t p n).ret ≤ n) ∧ readWhileReplaced a w = .ub :=
  ⟨filling [7] 1, packedBuf [7] 1, [7], packed_holds [7] 1, filling_honest _ _, fun _ _ _ => Int.le_refl _, rfl⟩

end Callback

end Boundary
