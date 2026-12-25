import IrElide.Wide
import IrElide.Promised
set_option autoImplicit false

namespace Ir.Elide.Planted

def Copy.widely (p : Copy) (mark : Head → Head := id) (extra : List Inst := []) (again : List Inst := []) : String :=
  let body (c : Bool) : Array Block := (p.get c).modify 2 fun b => { b with insts := again.toArray ++ b.insts }
  let get (cs : List Claim) (b : Array Block) : Option Fn := some ⟨mark (headFind 1 "main.get" [4, 1] 1), cs, some b⟩
  let user : Option Fn := some ⟨headFind 0 "main.user" [4, 1, 4, 1] 1, [], some ((p.user 1).modify 1 fun b => { b with insts := b.insts ++ extra.toArray })⟩
  let tab := { tabFind with main := p.boot }
  said (wider ⟨tab, .lowered, #[user, get [] (body false)]⟩ ⟨tab, .checked, #[user, get [p.claim] (body true)]⟩ 1)

#guard Copy.widely {} == "accepted"
#guard Copy.widely { boot := some 0 } == "accepted"
#guard Copy.widely { passIndex := 6 } != "accepted"
#guard Copy.widely { passSlice := 2 } != "accepted"
#guard Copy.widely { guard_ := .le } != "accepted"
#guard Copy.widely { otherwise := true } != "accepted"
#guard Copy.widely { boot := some 1 } != "accepted"
#guard Copy.widely { claim := ⟨false, true, .par 1, .lenPar 0, 0⟩ } != "accepted"
#guard Copy.widely {} (fun h => { h with symbol := some "get" }) != "accepted"
#guard Copy.widely {} (fun h => { h with known := true }) != "accepted"
#guard Copy.widely {} (fun h => { h with path := "runtime.start.entry" }) != "accepted"
#guard Copy.widely {} (fun h => { h with path := "runtime.start.entry_" }) == "accepted"
#guard Copy.widely {} id [⟨some 9, .fnMake 1, some 1, [], [], none⟩] != "accepted"
#guard Copy.widely {} id [callIn 9 1 1 [.val 0, .val 1] [some 4, some 1] 8] == "accepted"
#guard Copy.widely {} id [callIn 9 1 1 [.val 2, .val 1] [some 4, some 1] 8] != "accepted"
#guard Copy.widely {} id [callIn 9 1 1 [.val 0, .int 0 (some 1)] [some 4, some 1] 8] == "accepted"

#guard Copy.widely {} id [] [callIn 9 1 1 [.val 0, .val 1] [some 4, some 1] 8] == "accepted"
#guard Copy.widely {} id [] [⟨some 8, .total .addWrap, some 1, [.val 1, .int 1 (some 1)], [some 1, some 1], none⟩, callIn 9 1 1 [.val 0, .val 8] [some 4, some 1] 8] != "accepted"

def tightly (p : Copy) (f : List Guard → List Guard) : Bool :=
  let get (cs : List Claim) (b : Array Block) : Option Fn := some ⟨headFind 1 "main.get" [4, 1] 1, cs, some b⟩
  let user : Option Fn := some ⟨headFind 0 "main.user" [4, 1, 4, 1] 1, [], some (p.user 1)⟩
  let A : Module := ⟨tabFind, .lowered, #[user, get [] (p.get false)]⟩
  let B : Module := ⟨tabFind, .checked, #[user, get [p.claim] (p.get true)]⟩
  match guardsOf A B 1 with
  | some gs => tight A B 1 (f gs)
  | none => true

#guard tightly {} id
#guard !tightly {} fun _ => []
#guard !tightly {} fun gs => gs.map fun g => { g with fn := 1 }
#guard !tightly {} fun gs => gs.map fun g => { g with sites := [] }
#guard !tightly {} fun gs => gs.map fun g => { g with sites := g.sites.map fun s => { s with why := [] } }
#guard !tightly {} fun gs => gs.map fun g => { g with sites := g.sites.map fun s => { s with pos := s.pos + 1 } }

end Ir.Elide.Planted
