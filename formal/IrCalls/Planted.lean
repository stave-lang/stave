import IrCalls.Real
import IrCalls.Faults
set_option autoImplicit false

namespace Ir.Calls

def passes (A B : Module) (f : FnId) : Bool := (check A B f).toOption.isSome

def said (A B : Module) (f : FnId) : String :=
  match check A B f with
  | .ok _ => "ok"
  | .error (.search b m) => s!"{b}: {m}"
  | .error e => reprStr e

def through (A B : Module) (f : FnId) : List (String × String) :=
  ((faults A f B.tab.types ((B.body? f).getD #[])).filter fun m => passes A (Spoil.withBody B f m.bs) f).map fun m => (m.kind, m.place)

#guard passes listIn listOut 0
#guard (faults listIn 0 listTypes nameListOut).length == 92
#guard through listIn listOut 0 == [("result", "10.end"), ("swap next", "4.0"), ("op", "2.0"), ("swap next", "2.0"), ("drop inst result", "2.0")]

def fatIn : Array Block := #[⟨[(0, 0)], #[⟨some 1, .total .addWrap, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩,
  ⟨some 2, .total .addWrap, some 0, [.val 0, .int 7 (some 0)], [some 0, some 0], none⟩,
  ⟨some 3, .total .addWrap, some 0, [.val 1, .int 2 (some 0)], [some 0, some 0], none⟩,
  ⟨some 4, .total .xor, some 0, [.val 0, .int 5 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 3))⟩]
def fatOut (k : Int) : Array Block := #[⟨[(0, 0)], #[⟨some 1, .total .addWrap, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩,
  ⟨some 2, .total .addWrap, some 0, [.val 1, .int k (some 0)], [some 0, some 0], none⟩], .ret (some (.val 2))⟩]
def fatMain (body : Option (Array Block)) : Module :=
  let types : Types := ⟨#[.int false .w64], #[none], #[⟨8, 8, []⟩]⟩
  let head := fun (n : Nat) (ps : List Ty) => (⟨⟨[n], false⟩, "f", [], ps, some 0, [], none, none, false, false, false, false, none, true⟩ : Head)
  let call : Array Block := #[⟨[], #[⟨some 0, .call 0, some 0, [.int 9 (some 0)], [some 0], none⟩], .ret (some (.val 0))⟩]
  ⟨{ listTables with types := types, init := none, main := none }, .checked, #[some ⟨head 0 [0], [], some (if body.isSome then fatOut 2 else fatIn)⟩,
    some ⟨head 1 [], [], some (body.getD call)⟩]⟩
def opened (k : Int) : Array Block := #[⟨[], #[⟨some 0, .total .addWrap, some 0, [.int 9 (some 0), .int 1 (some 0)], [some 0, some 0], none⟩,
  ⟨some 1, .total .addWrap, some 0, [.val 0, .int k (some 0)], [some 0, some 0], none⟩], .br ⟨1, [.val 1]⟩⟩, ⟨[(2, 0)], #[], .ret (some (.val 2))⟩]

#guard passes (fatMain none) (fatMain (some (opened 2))) 0
#guard passes (fatMain none) (fatMain (some (opened 2))) 1
#guard !passes (fatMain none) (fatMain (some (opened 3))) 1

def v (n : Vid) : Opnd := .val n
def n (z : Int) : Opnd := .int z (some 8)
def ins (r : Option Vid) (op : Op) (ty : Option Ty) (as : List (Opnd × Ty)) (site : Option Nat := none) : Inst :=
  ⟨r, op, ty, as.map (·.1), as.map fun a => some a.2, site⟩
def slotI (r : Vid) : Inst := ins (some r) .slot (some 7) []
def keep (p : Vid) (x : Vid) : Inst := ins none .store none [(v p, 7), (v x, 5)]
def seenAs (r p : Vid) : Inst := ins (some r) (.cast .exact) (some 10) [(v p, 7)]
def readI (r p : Vid) : Inst := ins (some r) .load (some 5) [(v p, 10)]
def callI (r : Vid) (f : FnId) (ty : Ty) (as : List (Opnd × Ty)) : Inst := ins (some r) (.call f) (some ty) as (some 7)

def fnOf (i : Nat) (params : List Ty) (ret : Option Ty) (body : Array Block) (needs : List Nat := []) (alt : Bool := false) : Option Fn :=
  some ⟨{ headOf i s!"f{i}" params ret false i with needs := needs, altstack := alt }, [], some body⟩

def modOf (fs : List (Option Fn)) (target : String := "x86_64-linux-v2") : Module := ⟨{ listTables with target := target }, .checked, fs.toArray⟩

def inner : Option Fn := fnOf 2 [5] (some 5) #[⟨[(0, 5)], #[slotI 1, keep 1 0, seenAs 2 1, readI 3 2], .ret (some (v 3))⟩]
def outer : Option Fn := fnOf 1 [5, 5] (some 5) #[⟨[(0, 5), (1, 5)],
  #[slotI 2, keep 2 0, seenAs 3 2, callI 4 2 5 [(v 1, 5)], readI 5 3], .ret (some (v 5))⟩]
def nested : Module := modOf [fnOf 0 [5, 5] (some 5) #[⟨[(0, 5), (1, 5)], #[callI 2 1 5 [(v 0, 5), (v 1, 5)]], .ret (some (v 2))⟩], outer, inner]

def nestedOut (second : Vid) : Array Block := #[
  ⟨[(0, 5), (1, 5)], #[slotI 2, slotI 3, keep 2 0, seenAs 4 2, keep second 1, seenAs 5 second, readI 6 5], .br ⟨1, [v 6]⟩⟩,
  ⟨[(7, 5)], #[readI 8 4], .br ⟨2, [v 8]⟩⟩,
  ⟨[(9, 5)], #[], .ret (some (v 9))⟩]

def nestedCert (first second : Nat) : Cert := ⟨[1, 2], [], #[
  (⟨#[.name 0, .name 1], [], [], ⟨0, 0, 0, [(0, .name 0), (1, .name 1)], [], .none⟩, [], ⟨0, 0, 0, [(0, .name 0), (1, .name 1)], [], .none⟩, [],
      [⟨16, 8, []⟩, ⟨16, 8, []⟩]⟩,
    .out <| .out <| .enter [first] <| .top <| .both <| .both <| .enter [second] <| .top <| .both <| .both <| .both <| .leave <| .out <|
      .both <| .leave <| .out .ret)]⟩

#guard passes nested (Spoil.withBody nested 0 (nestedOut 3)) 0
#guard !passes nested (Spoil.withBody nested 0 (nestedOut 2)) 0
#guard verify kit nested (Spoil.withBody nested 0 (nestedOut 3)) 0 0 (nestedCert 0 1)
#guard !verify kit nested (Spoil.withBody nested 0 (nestedOut 3)) 0 0 (nestedCert 1 0)
#guard !verify kit nested (Spoil.withBody nested 0 (nestedOut 2)) 0 0 (nestedCert 0 1)
#guard !verify kit nested (Spoil.withBody nested 0 (nestedOut 2)) 0 0 (nestedCert 0 0)

def lostStore : Array Block := (nestedOut 3).modify 0 fun b => { b with insts := b.insts.eraseIdx! 2 }

#guard said nested (Spoil.withBody nested 0 lostStore) 0 == "0: no step fits: input f1 b0.1 store, output f0 b0.2 cast.Cast.exact"

def twice : Module := modOf [fnOf 0 [5, 5] (some 5) #[⟨[(0, 5), (1, 5)],
  #[callI 2 2 5 [(v 0, 5)], callI 3 2 5 [(v 1, 5)]], .ret (some (v 2))⟩], none, inner]

def twiceOut (second last : Vid) : Array Block := #[
  ⟨[(0, 5), (1, 5)], #[slotI 2, slotI 3, keep 2 0, seenAs 4 2, readI 5 4], .br ⟨1, [v 5]⟩⟩,
  ⟨[(6, 5)], #[keep second 1, seenAs 7 second, readI 8 7], .br ⟨2, [v 8]⟩⟩,
  ⟨[(9, 5)], #[], .ret (some (v last))⟩]

def twiceCert (first second : Nat) : Cert := ⟨[2], [], #[
  (⟨#[.name 0, .name 1], [], [], ⟨0, 0, 0, [(0, .name 0), (1, .name 1)], [], .none⟩, [], ⟨0, 0, 0, [(0, .name 0), (1, .name 1)], [], .none⟩, [],
      [⟨16, 8, []⟩, ⟨16, 8, []⟩]⟩,
    .out <| .out <| .enter [first] <| .top <| .both <| .both <| .both <| .leave <| .out <|
      .enter [second] <| .top <| .both <| .both <| .both <| .leave <| .out .ret)]⟩

#guard passes twice (Spoil.withBody twice 0 (twiceOut 3 6)) 0
#guard !passes twice (Spoil.withBody twice 0 (twiceOut 3 9)) 0
#guard verify kit twice (Spoil.withBody twice 0 (twiceOut 3 6)) 0 0 (twiceCert 0 1)
#guard verify kit twice (Spoil.withBody twice 0 (twiceOut 2 6)) 0 0 (twiceCert 0 0)
#guard !verify kit twice (Spoil.withBody twice 0 (twiceOut 2 6)) 0 0 (twiceCert 0 1)

def twiceFlat (second last : Vid) : Array Block := #[
  ⟨[(0, 5), (1, 5)], #[slotI 2, slotI 3, keep 2 0, seenAs 4 2, readI 5 4, keep second 1, seenAs 7 second, readI 8 7], .ret (some (v last))⟩]

#guard passes twice (Spoil.withBody twice 0 (twiceFlat 3 5)) 0
#guard !passes twice (Spoil.withBody twice 0 (twiceFlat 3 8)) 0

def ownSlot : Module := modOf [fnOf 0 [5, 5] (some 5) #[⟨[(0, 5), (1, 5)],
  #[slotI 2, keep 2 0, seenAs 3 2, callI 4 2 5 [(v 1, 5)], readI 5 3], .ret (some (v 5))⟩], none, inner]

def ownSlotOut (s : Vid) : Array Block := #[
  ⟨[(0, 5), (1, 5)], #[slotI 2, slotI 3, keep 2 0, seenAs 4 2, keep s 1, seenAs 5 s, readI 6 5], .br ⟨1, [v 6]⟩⟩,
  ⟨[(7, 5)], #[readI 8 4], .ret (some (v 8))⟩]

def ownSlotCert (s : Nat) : Cert := ⟨[2], [0], #[
  (⟨#[.name 0, .name 1], [], [], ⟨0, 0, 0, [(0, .name 0), (1, .name 1)], [0], .none⟩, [], ⟨0, 0, 0, [(0, .name 0), (1, .name 1)], [], .none⟩, [],
      [⟨16, 8, []⟩, ⟨16, 8, []⟩]⟩,
    .out <| .out <| .top <| .both <| .both <| .enter [s] <| .top <| .both <| .both <| .both <| .leave <| .out <| .both .ret)]⟩

#guard passes ownSlot (Spoil.withBody ownSlot 0 (ownSlotOut 3)) 0
#guard !passes ownSlot (Spoil.withBody ownSlot 0 (ownSlotOut 2)) 0
#guard verify kit ownSlot (Spoil.withBody ownSlot 0 (ownSlotOut 3)) 0 0 (ownSlotCert 1)
#guard !verify kit ownSlot (Spoil.withBody ownSlot 0 (ownSlotOut 2)) 0 0 (ownSlotCert 0)

def isZero (r x : Vid) : Inst := ins (some r) (.total .eq) (some 9) [(v x, 8), (n 0, 8)]
def lessOne (r x : Vid) : Inst := ins (some r) (.total .subWrap) (some 8) [(v x, 8), (n 1, 8)]

def countDown : Array Block := #[
  ⟨[(0, 8)], #[isZero 1 0], .cbr (v 1) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[], .ret (some (v 0))⟩,
  ⟨[], #[lessOne 2 0, callI 3 0 8 [(v 2, 8)]], .ret (some (v 3))⟩]

def countOut (again : Vid) : Array Block := #[
  ⟨[(0, 8)], #[isZero 1 0], .cbr (v 1) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[], .ret (some (v 0))⟩,
  ⟨[], #[lessOne 2 0, isZero 4 2], .cbr (v 4) ⟨3, []⟩ ⟨4, []⟩⟩,
  ⟨[], #[], .br ⟨5, [v 2]⟩⟩,
  ⟨[], #[lessOne 5 again, callI 6 0 8 [(v 5, 8)]], .br ⟨5, [v 6]⟩⟩,
  ⟨[(7, 8)], #[], .ret (some (v 7))⟩]

def recursive : Module := modOf [fnOf 0 [8] (some 8) countDown]

#guard passes recursive (Spoil.withBody recursive 0 (countOut 2)) 0
#guard !passes recursive (Spoil.withBody recursive 0 (countOut 0)) 0

def noReturn (body : Array Block) : Module := modOf [fnOf 0 [] (some 8) #[⟨[], #[ins none (.call 1) none [] (some 7)], .ret (some (n 5))⟩],
  fnOf 1 [] none body]

def spin : Array Block := #[⟨[], #[], .br ⟨1, []⟩⟩, ⟨[], #[], .br ⟨1, []⟩⟩]
def stop (site : Nat) : Array Block := #[⟨[], #[ins none (.panic .bounds) none [] (some site)], .unreachable⟩]

#guard passes (noReturn spin) (Spoil.withBody (noReturn spin) 0 spin) 0
#guard !passes (noReturn spin) (Spoil.withBody (noReturn spin) 0 #[⟨[], #[], .ret (some (n 5))⟩]) 0
#guard passes (noReturn (stop 9)) (Spoil.withBody (noReturn (stop 9)) 0 (stop 9)) 0
#guard !passes (noReturn (stop 9)) (Spoil.withBody (noReturn (stop 9)) 0 (stop 7)) 0
#guard !passes (noReturn (stop 9)) (Spoil.withBody (noReturn (stop 9)) 0 spin) 0

def needing (target : String) (outer inner : List Nat) (alt : Bool := false) : Module := modOf [
  fnOf 0 [8] (some 8) #[⟨[(0, 8)], #[callI 1 1 8 [(v 0, 8)]], .ret (some (v 1))⟩] outer,
  fnOf 1 [8] (some 8) #[⟨[(0, 8)], #[lessOne 1 0], .ret (some (v 1))⟩] inner alt] target

def expanded : Array Block := #[⟨[(0, 8)], #[lessOne 1 0], .br ⟨1, [v 1]⟩⟩, ⟨[(2, 8)], #[], .ret (some (v 2))⟩]

def fitsNeeds (M : Module) : Bool := passes M (Spoil.withBody M 0 expanded) 0

#guard fitsNeeds (needing "x86_64-linux-v2" [] [])
#guard fitsNeeds (needing "x86_64-linux-v2" [] [0])
#guard !fitsNeeds (needing "x86_64-linux-v2" [] [2])
#guard fitsNeeds (needing "x86_64-linux-v3" [] [2])
#guard fitsNeeds (needing "x86_64-linux-v2" [6] [2])
#guard !fitsNeeds (needing "x86_64-linux-v2" [2] [6])
#guard !fitsNeeds (needing "x86_64-linux-v2" [] [] true)
#guard said (needing "x86_64-linux-v2" [] [2]) (Spoil.withBody (needing "x86_64-linux-v2" [] [2]) 0 expanded) 0 ==
  "0: an expanded function needs CPU features that the caller does not have"

end Ir.Calls
