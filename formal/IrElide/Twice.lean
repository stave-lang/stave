import IrElide.Wide
import IrElide.Promised
set_option autoImplicit false

namespace Ir.Elide.Planted

def tyTwo : Types := ⟨#[.int false .w64, .adt 1 [], .ref false 1, .ref true 1, .ptr true 1, .ref false 0, .bool],
  #[none, some (.struct [0, 0]), none, none, none, none, none],
  #[⟨8, 8, []⟩, ⟨16, 8, [[0, 8]]⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩]⟩

def tabTwo (cell : Option Nat) : Tables := ⟨"x86_64-linux-v2", true, tyTwo, [(1, false, "main.Two")], #[], #[], #[], none, none, cell⟩

structure Twice where
  ref : Ty := 2
  cell : Option Nat := none
  p1 : Vid := 0
  p2 : Vid := 0
  k1 : Nat := 0
  k2 : Nat := 0
  getter : Bool := false
  takes : Ty := 2
  gives : Bool := true
  inner : Nat := 0
  loop : Bool := false
  again : Bool := false

def fieldIn (r p : Vid) (k : Nat) (t : Ty) : List Inst :=
  [⟨some (r + 1), .addrField k, some 5, [.val p], [some t], none⟩, ⟨some r, .load, some 0, [.val (r + 1)], [some 5], none⟩]

def within_ (i n : Vid) (s : Nat) : Inst := ⟨none, .checkBounds, none, [.val i, .val n], [some 0, some 0], some s⟩

def Twice.reads (t : Twice) (r p : Vid) (k : Nat) : List Inst :=
  if t.getter then [⟨some r, .call (k + 1), some 0, [.val p], [some t.ref], some 8⟩] else fieldIn r p k t.ref

def ends (o : Opnd) : Block := ⟨[], #[], .ret (some o)⟩

def Twice.get (t : Twice) (k : Nat) : Array Block :=
  if t.gives then #[⟨[(0, t.takes)], (fieldIn 1 0 k t.takes).toArray, .ret (some (.val 1))⟩]
  else #[⟨[(0, t.takes)], (fieldIn 1 0 k t.takes ++ [⟨some 3, .total .eq, some 6, [.val 1, .int 5 (some 0)], [some 0, some 0], none⟩] : List Inst).toArray,
    .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩, ends (.val 1), ends (.int 9 (some 0))]

def Twice.body (t : Twice) (second : Bool) : Array Block :=
  let ps : List (Vid × Ty) := [(0, t.ref), (1, 0), (2, t.ref), (3, 6)]
  let test := if second then [within_ 1 20 8] else []
  let done : Term := .ret (some (.val 1))
  if t.loop then #[⟨ps, (t.reads 10 0 t.k1 ++ [within_ 1 10 7]).toArray, .br ⟨1, [.val 0]⟩⟩,
    ⟨[(4, t.ref)], (t.reads 20 4 t.k2 ++ test).toArray, .cbr (.val 3) ⟨1, [.val 2]⟩ ⟨2, []⟩⟩, ends (.val 1)]
  else if t.again then #[⟨ps, #[], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], (t.reads 10 0 t.k1 ++ [within_ 1 10 7, ⟨some 30, .call 0, some 0, [.val 0, .val 1, .val 2, .val 3], [some t.ref, some 0, some t.ref, some 6], some 9⟩]).toArray, done⟩,
    ⟨[], (t.reads 20 0 t.k2 ++ test).toArray, done⟩]
  else #[⟨ps, (t.reads 10 t.p1 t.k1 ++ [within_ 1 10 7] ++ t.reads 20 t.p2 t.k2 ++ test).toArray, done⟩]

def Twice.pair (t : Twice) : Module × Module :=
  let m (l : Level) (c : Bool) : Module := ⟨tabTwo t.cell, l, #[
    some ⟨headFind 0 "main.user" [t.ref, 0, t.ref, 6] 0, [], some (t.body c)⟩,
    some ⟨headFind 1 "main.left" [t.takes] 0, [], some (t.get t.inner)⟩,
    some ⟨headFind 2 "main.right" [t.takes] 0, [], some (t.get 1)⟩]⟩
  (m .lowered true, m .checked false)

def Twice.says (t : Twice) : String := said (wider t.pair.1 t.pair.2 0)
def Twice.plain (t : Twice) : String := said (check t.pair.1 t.pair.2 0)

#guard ({} : Twice).says == "accepted"
#guard ({} : Twice).plain == "unsupported: a field behind a shared reference that has to stay the same"
#guard ({ k1 := 1, k2 := 1 } : Twice).says == "accepted"
#guard ({ ref := 3 } : Twice).says == "no reason 0.5"
#guard ({ ref := 4 } : Twice).says == "no reason 0.5"
#guard ({ cell := some 1 } : Twice).says == "no reason 0.5"
#guard ({ cell := some 2 } : Twice).says == "accepted"
#guard ({ k2 := 1 } : Twice).says == "no reason 0.5"
#guard ({ p2 := 2 } : Twice).says == "no reason 0.5"
#guard ({ p1 := 2, p2 := 2 } : Twice).says == "accepted"
#guard ({ loop := true } : Twice).says == "no reason 1.2"
#guard ({ again := true } : Twice).says == "no reason 2.2"
#guard ({ getter := true } : Twice).says == "accepted"
#guard ({ getter := true } : Twice).plain == "unsupported: a field behind a shared reference that has to stay the same"
#guard ({ getter := true, k2 := 1 } : Twice).says == "no reason 0.3"
#guard ({ getter := true, k2 := 1, inner := 1 } : Twice).says == "accepted"
#guard ({ getter := true, p2 := 2 } : Twice).says == "no reason 0.3"
#guard ({ getter := true, gives := false } : Twice).says == "no reason 0.3"
#guard ({ getter := true, takes := 3 } : Twice).says == "no reason 0.3"
#guard ({ getter := true, ref := 3 } : Twice).says == "no reason 0.3"
#guard ({ getter := true, cell := some 1 } : Twice).says == "no reason 0.3"
#guard ({ getter := true, again := true } : Twice).says == "no reason 2.1"
#guard ({ getter := true, loop := true } : Twice).says == "no reason 1.1"

def Twice.forged (t v : Twice) (f : Cert → Cert) : Bool :=
  match find false t.pair.1 t.pair.2 0 0 true with
  | .ok c => verify false v.pair.1 v.pair.2 0 0 (f c)
  | .error _ => true

#guard Twice.forged {} {} id
#guard !Twice.forged {} { ref := 3 } id
#guard !Twice.forged {} { cell := some 1 } id
#guard !Twice.forged {} { k2 := 1 } id
#guard !Twice.forged {} { k2 := 1 } fun c => { c with places := [⟨0, 8, 0⟩] }
#guard !Twice.forged {} { p2 := 2 } id
#guard !Twice.forged {} {} fun c => { c with roots := [] }
#guard !Twice.forged {} {} fun c => { c with places := [⟨0, 0, 6⟩] }
#guard !Twice.forged {} {} fun c => { c with places := [⟨2, 0, 0⟩] }
#guard !Twice.forged {} {} fun c => { c with places := [⟨1, 0, 0⟩] }
#guard !Twice.forged {} { again := true } id
#guard Twice.forged { getter := true } { getter := true } id
#guard !Twice.forged { getter := true } { getter := true, k2 := 1 } id
#guard !Twice.forged { getter := true } { getter := true, gives := false } id
#guard !Twice.forged { getter := true } { getter := true } fun c => { c with oaths := [] }

def lengths (again : Vid) : String :=
  let last := bound (.val 2) (.val 9)
  let m (l : Level) (is : List Inst) : Module := { modFind l #[] with fns := #[
    some ⟨headFind 0 "main.lengths" [4, 4, 1] 1, [], some #[⟨[(0, 4), (1, 4), (2, 1)], is.toArray, .ret (some (.int 0 (some 1)))⟩]⟩] }
  let inner := [lenIn 8 0, bound (.val 2) (.val 8), lenIn 9 again]
  said (wider (m .lowered (inner ++ [last])) (m .checked inner) 0)

#guard lengths 0 == "accepted"
#guard lengths 1 == "no reason 0.3"

end Ir.Elide.Planted
