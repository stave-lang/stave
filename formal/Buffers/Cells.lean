import Buffers.Parts
import Buffers.Ops

open Model

namespace Buffers

def replace (p : Ptr) (v : Nat) : Act Nat := do
  let old ← Act.take p
  Act.write p v
  return old

def exchange (p q : Ptr) : Act Unit := do
  let t ← Act.take p
  let u ← Act.take q
  Act.write p u
  Act.write q t

def updateWith (p : Ptr) (f : Nat → Act Nat) : Act Unit := do
  let old ← Act.take p
  let new ← f old
  Act.write p new

structure Place (m : Mem) (p : Ptr) (v : Nat) : Prop where
  owns : m.Owns p.block p.off p.tag
  val : m.valAt p.block p.off = some v

theorem place_take {w : World} {p : Ptr} {v : Nat} (h : Place w.mem p v) :
    ∃ m', Act.take p w = .ok v { w with mem := m' } ∧ m'.Owns p.block p.off p.tag ∧ Only w.mem m' p.block p.off := by
  obtain ⟨m', h1, h2, _⟩ := h.owns.take h.val
  exact ⟨m', by simp only [Act.take, Act.onMem]; rw [show w.mem.take p = some (v, m') from h1], h2, only_take h1⟩

theorem place_write {w : World} {p : Ptr} (h : w.mem.Owns p.block p.off p.tag) (v : Nat) :
    ∃ m', Act.write p v w = .ok () { w with mem := m' } ∧ Place m' p v ∧ Only w.mem m' p.block p.off := by
  obtain ⟨m', h1, h2, h3, _⟩ := h.write v
  exact ⟨m', by simp only [Act.write, Act.onMem]; rw [show w.mem.write p v = some m' from h1]; rfl, ⟨h2, h3⟩, only_write h1⟩

theorem place_only {m m' : Mem} {p : Ptr} {v B o : Nat} (h : Place m p v) (hs : Only m m' B o)
    (hne : p.block ≠ B ∨ p.off ≠ o) : Place m' p v :=
  ⟨h.owns.of_slot (hs.other _ _ hne), by rw [hs.val hne]; exact h.val⟩

theorem Only.trans {m m' m'' : Mem} {B o : Nat} (h : Only m m' B o) (h' : Only m' m'' B o) : Only m m'' B o :=
  ⟨h'.size.trans h.size, fun b' o' hne => (h'.other b' o' hne).trans (h.other b' o' hne),
    fun b' => (h'.live b').trans (h.live b'), fun hf => h'.fresh (h.fresh hf)⟩

theorem replace_ok {w : World} {p : Ptr} {old : Nat} (h : Place w.mem p old) (v : Nat) :
    Act.Ensures (replace p v) w (fun r w' => r = old ∧ Place w'.mem p v ∧ Only w.mem w'.mem p.block p.off ∧
      w'.gone = w.gone) (fun _ => False) := by
  unfold replace
  obtain ⟨m₁, e₁, h₁, o₁⟩ := place_take h
  obtain ⟨m₂, e₂, h₂, o₂⟩ := place_write (w := { w with mem := m₁ }) h₁ v
  exact ensures_step e₁ (ensures_step e₂ ⟨rfl, h₂, o₁.trans o₂, rfl⟩)

theorem exchange_ok {w : World} {p q : Ptr} {a b : Nat} (hp : Place w.mem p a) (hq : Place w.mem q b)
    (hne : p.block ≠ q.block ∨ p.off ≠ q.off) :
    Act.Ensures (exchange p q) w (fun _ w' => Place w'.mem p b ∧ Place w'.mem q a ∧ w'.gone = w.gone ∧
      ∀ B o, (B ≠ p.block ∨ o ≠ p.off) → (B ≠ q.block ∨ o ≠ q.off) → w'.mem.slotAt B o = w.mem.slotAt B o)
      (fun _ => False) := by
  have hne' : q.block ≠ p.block ∨ q.off ≠ p.off := hne.imp Ne.symm Ne.symm
  unfold exchange
  obtain ⟨m₁, e₁, h₁, o₁⟩ := place_take hp
  obtain ⟨m₂, e₂, h₂, o₂⟩ := place_take (w := { w with mem := m₁ }) (place_only hq o₁ hne')
  obtain ⟨m₃, e₃, h₃, o₃⟩ := place_write (w := { w with mem := m₂ }) (h₁.of_slot (o₂.other _ _ hne)) b
  obtain ⟨m₄, e₄, h₄, o₄⟩ := place_write (w := { w with mem := m₃ }) (h₂.of_slot (o₃.other _ _ hne')) a
  refine ensures_step e₁ (ensures_step e₂ (ensures_step e₃ (ensures_of_ok e₄ ⟨place_only h₃ o₄ hne, h₄, rfl,
    fun B o h5 h6 => ?_⟩)))
  exact (o₄.other B o h6).trans ((o₃.other B o h5).trans ((o₂.other B o h6).trans (o₁.other B o h5)))

theorem updateWith_ok {w : World} {p : Ptr} {old : Nat} (h : Place w.mem p old) {f : Nat → Act Nat}
    {P : Nat → List Nat → Prop} {S : List Nat → Prop}
    (hf : ∀ v, v.gone = w.gone → Act.Ensures (f old) v (fun x v' => P x v'.gone ∧
      v'.mem.slotAt p.block p.off = v.mem.slotAt p.block p.off) (fun v' => S v'.gone)) :
    Act.Ensures (updateWith p f) w (fun _ w' => ∃ x, P x w'.gone ∧ Place w'.mem p x) (fun w' => S w'.gone) := by
  unfold updateWith
  obtain ⟨m₁, e₁, h₁, _⟩ := place_take h
  refine ensures_step e₁ (Act.ensures_bind (hf _ rfl) ?_)
  rintro x w₂ ⟨hx, hs⟩
  obtain ⟨m₃, e₃, h₃, _⟩ := place_write (w := w₂) (h₁.of_slot hs) x
  exact ensures_of_ok e₃ ⟨x, hx, h₃⟩

theorem updateWith_once {w : World} {p : Ptr} {old : Nat} (h : Place w.mem p old) (g : Nat → Nat) :
    Act.Ensures (updateWith p (fun x => do release p.block x; return g x)) w
      (fun _ w' => Place w'.mem p (g old) ∧ w'.gone = w.gone ++ [old]) (fun w' => w'.gone = w.gone ++ [old]) := by
  refine Act.ensures_mono (updateWith_ok h (P := fun x l => x = g old ∧ l = w.gone ++ [old]) (S := fun l => l = w.gone ++ [old])
    (fun v hv => Act.ensures_bind (Act.ensures_mono (release_ok p.block old v) (fun _ _ h => h)
      (fun v' r => by rw [r.gone, hv])) (fun _ v' r => ⟨⟨rfl, by rw [r.gone, hv]⟩, r.same _⟩)))
    (fun _ _ ⟨x, ⟨hx, hg⟩, hp⟩ => ⟨by rw [← hx]; exact hp, hg⟩) (fun _ h => h)

end Buffers
