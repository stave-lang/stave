import IrText.Texts
set_option autoImplicit false

namespace Ir.Read

def gathered : List (Task (Except Why (Numbers × Module))) → Except Why (List (Numbers × Module))
  | [] => .ok []
  | t :: ts => match t.get with
    | .error w => .error w
    | .ok x => match gathered ts with
      | .ok xs => .ok (x :: xs)
      | .error w => .error w

def begun (S : Shared) : Nat → List (ByteArray × Entry) → List (Task (Except Why (Numbers × Module)))
  | _, [] => []
  | t, (b, e) :: es => Task.spawn (fun _ => one S t b e) :: begun S (t + 1) es

def allFast (S : Shared) (t : Nat) (es : List (ByteArray × Entry)) : Except Why (List (Numbers × Module)) := gathered (begun S t es)

@[csimp] theorem all_fast : @all = @allFast := by
  funext S t es
  unfold allFast
  induction es generalizing t with
  | nil => rfl
  | cons x es ih =>
    obtain ⟨b, e⟩ := x
    simp only [all, begun, gathered, ih]
    rfl

def topsFast (t : Nat) (bs : List ByteArray) : Except Why (List (ByteArray × Top)) :=
  go t (bs.map fun b => (b, Task.spawn fun _ => top b 0))
where
  go : Nat → List (ByteArray × Task (R Top)) → Except Why (List (ByteArray × Top))
    | _, [] => .ok []
    | t, (b, x) :: bs => match x.get with
      | .no i u m => .error (why t b i u m)
      | .ok a _ => match go (t + 1) bs with
        | .ok as => .ok ((b, a) :: as)
        | .error e => .error e

@[csimp] theorem tops_fast : @tops = @topsFast := by
  funext t bs
  unfold topsFast
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [tops, List.map_cons, topsFast.go, ih]
    rfl

def numberedFast (ts : List ByteArray) : Except Why (List (Numbers × Module)) :=
  match topsFast 0 ts with
  | .error w => .error w
  | .ok [] => .ok []
  | .ok ((b, a) :: as) =>
    if as.all fun x => x.2.target == a.target && x.2.release == a.release then
      if rises (((b, a) :: as).map (·.2.level)) then
        match share 0 .empty ((b, a) :: as) with
        | .error w => .error w
        | .ok (p, es) => allFast (Shared.make p a.target a.release) 0 es
      else .error (.text 1 "a text of an earlier level after one of a later level")
    else .error (.text 1 "texts of two targets or modes")

@[csimp] theorem numbered_fast : @numbered = @numberedFast := by
  funext ts
  unfold numbered numberedFast
  rw [tops_fast, all_fast]
  cases topsFast 0 ts with
  | error w => rfl
  | ok l => cases l with
    | nil => rfl
    | cons x as =>
      obtain ⟨b, a⟩ := x
      dsimp only
      split
      · split
        · cases share 0 .empty ((b, a) :: as) with
          | error w => rfl
          | ok p => rfl
        · rfl
      · rfl

def textsFast (ts : List ByteArray) : Except Why (List Module) :=
  match numberedFast ts with
  | .ok xs => .ok (xs.map (·.2))
  | .error w => .error w

@[csimp] theorem texts_fast : @texts = @textsFast := by
  funext ts
  unfold texts textsFast
  rw [numbered_fast]
  rfl

end Ir.Read
