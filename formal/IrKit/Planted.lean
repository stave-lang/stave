import IrKit.Real
import IrKit.Spoil
set_option autoImplicit false

namespace Ir.Spoil

def finds (k : Kit) (o : Seek.Options) (A B : Module) : Except Why Bool := (seek k o A B 0 0).map (verify k A B 0 0)

def goes (k : Kit) (o : Seek.Options) (A B : Module) : Bool := (finds k o A B).toOption.getD false

def said (r : Except Why Bool) : String :=
  match r with
  | .ok b => s!"{b}"
  | .error (.search b m) => s!"{b}: {m}"
  | .error .limit => "limit"
  | .error _ => "other"

def through (k : Kit) (A B : Module) (c : Cert) : List (String × String) :=
  ((muts B.tab.types ((B.body? 0).getD #[])).filter fun m =>
    let N := withBody B 0 m.bs
    goes k {} A N || verify k A N 0 0 c).map fun m => (m.kind, m.place)

#guard goes {} {} (modRow rowClean) (modRow rowOpt)
#guard goes plain {} (modMoved wAddRaw) (modMoved moved)
#guard (muts tyRow rowOpt).length == 47
#guard (muts tabW.types moved).length == 80
#guard through {} (modRow rowClean) (modRow rowOpt) rowCert ==
  [("swap next", "0.6"), ("double", "0.6"), ("swap next", "0.4"), ("swap next", "0.1"), ("double", "0.1")]
#guard through plain (modMoved wAddRaw) (modMoved moved) movedCert ==
  [("operand", "0.7"), ("swap next", "0.5"), ("swap next", "0.3"), ("swap next", "0.2"), ("swap next", "0.0")]

def headNeeds (n : Nat) (needs : List Nat) : Head :=
  ⟨⟨[n], false⟩, "f", [], [0], some 0, needs, none, none, false, false, false, false, none, true⟩

def doubled : Array Block := #[⟨[(0, 0)], #[op2 1 (.total .addWrap) 0 0 (.val 0) (.int 1 (some 0))], .ret (some (.val 1))⟩]

def callsNext : Array Block := #[⟨[(0, 0)], #[⟨some 1, .call 1, some 0, [.val 0], [some 0], none⟩], .ret (some (.val 1))⟩]

def modNeeds (target : String) (outer inner : List Nat) (b : Array Block) : Module :=
  ⟨{ tabRow with target := target }, .opt, #[some ⟨headNeeds 0 outer, [], some b⟩, some ⟨headNeeds 1 inner, [], some doubled⟩]⟩

def opened (target : String) (outer inner : List Nat) : Bool :=
  goes {} { expand := true, homes := fun A _ a => A.below a } (modNeeds target outer inner callsNext) (modNeeds target outer inner doubled)

#guard opened "x86_64-linux-v2" [] []
#guard opened "x86_64-linux-v2" [] [0]
#guard !opened "x86_64-linux-v2" [] [2]
#guard opened "x86_64-linux-v3" [] [2]
#guard opened "x86_64-linux-v2" [6] [2]
#guard !opened "x86_64-linux-v2" [2] [6]
#guard !opened "somewhere" [] [0]

def calledAt (n : Option Nat) : Module :=
  modNeeds "x86_64-linux-v2" [] [] (callsNext.map fun b => { b with insts := b.insts.map fun i => { i with site := n } })

#guard goes {} {} (calledAt (some 3)) (calledAt (some 3))
#guard said (finds {} {} (calledAt (some 3)) (calledAt (some 4))) ==
  "0: no step fits: input f0 b0.0 call 1, output f0 b0.0 call 1"

def spins : Array Block := #[
  ⟨[(0, 4), (1, 4), (2, 1)], #[], .br ⟨1, [.val 2]⟩⟩,
  ⟨[(3, 1)], #[⟨some 4, .total .addWrap, some 1, [.val 3, .int 1 (some 1)], [some 1, some 1], none⟩,
    ⟨some 5, .total .lt, some 1, [.val 4, .int 9 (some 1)], [some 1, some 1], none⟩], .cbr (.val 5) ⟨1, [.val 4]⟩ ⟨2, []⟩⟩,
  ⟨[], (rowClean[0]?.map (·.insts)).getD #[], .ret (some (.val 9))⟩]

#guard said (finds {} {} (modRow spins) (modRow spins)) == "true"
#guard said (finds {} {} (modRow spins) (modRow rowOpt)) ==
  "0: a loop of the input that the other side does not walk: input f0 b1.0 total.addWrap, output f0 b0.1 checkBounds"
#guard said (finds {} {} (modRow rowClean) (modRow spins)) ==
  "1: a loop of the output that the other side does not walk: input f0 b0.1 checkBounds, output f0 b1.0 total.addWrap"
#guard said (finds {} {} (modRow rowClean) (modRow (rowOpt.modify 0 fun b => { b with insts := b.insts.eraseIdx! 8 }))) ==
  "0: no step fits: input f0 b0.9 ret, output f0 b0.8 load"
#guard said (finds {} { steps := 3 } (modRow rowClean) (modRow rowOpt)) == "limit"

end Ir.Spoil
