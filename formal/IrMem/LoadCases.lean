import IrMem.LoadPlanted
set_option autoImplicit false

namespace Ir.Opt.Load.Cases

open Ir.Opt.Cases (head mod ins num tab)

def put (a v : Opnd) : Inst := ⟨none, .store, none, [a, v], [some 6, some 2], none⟩
def grab (r a : Vid) : Inst := ins r .load 2 [.val a] [6]
def room (r : Vid) : Inst := ⟨some r, .slot, some 6, [], [], none⟩
def ask (r : Vid) (a : Opnd) (t : Ty) : Inst := ins r (.call 1) 2 [a] [t]

def takes (p : Module × Module) (names : List String) : Bool :=
  (match check p.1 p.2 0 with | .ok _ => true | .error _ => false) && (given p.1 p.2 0).map (·.name) == names

def refuses (p : Module × Module) : Bool := match check p.1 p.2 0 with | .ok _ => false | .error _ => true

def joined (one two last : Array Inst) (r : Vid) : Module := mod (head "main.joined" [6, 1] 2) .opt
  #[⟨[(0, 6), (1, 1)], #[grab 2 0], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩, ⟨[], one, .br ⟨3, []⟩⟩, ⟨[], two, .br ⟨3, []⟩⟩, ⟨[], last, .ret (some (.val r))⟩]

def poured (one two : Array Inst) (a b : Opnd) (ps : List (Vid × Ty)) (last : Array Inst) : Module := mod (head "main.joined" [6, 1] 2) .opt
  #[⟨[(0, 6), (1, 1)], #[], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩, ⟨[], one, .br ⟨3, if ps.isEmpty then [] else [a]⟩⟩,
    ⟨[], two, .br ⟨3, if ps.isEmpty then [] else [b]⟩⟩, ⟨ps, last, .ret (some (.val 3))⟩]

def pouredIn : Module := poured #[put (.val 0) (num 7 2)] #[put (.val 0) (num 9 2)] (num 0 2) (num 0 2) [] #[grab 3 0]
def pouredOut (a b : Int) : Module := poured #[put (.val 0) (num 7 2)] #[put (.val 0) (num 9 2)] (num a 2) (num b 2) [(3, 2)] #[]

#guard takes (joined #[] #[] #[grab 3 0] 3, joined #[] #[] #[] 2) []
#guard refuses (joined #[put (.val 0) (num 7 2)] #[] #[grab 3 0] 3, joined #[put (.val 0) (num 7 2)] #[] #[] 2)
#guard takes (pouredIn, pouredOut 7 9) []
#guard refuses (pouredIn, pouredOut 9 7)
#guard refuses (pouredIn, pouredOut 7 7)

def looped (at_ : Vid) (last : Array Inst) (r : Opnd) : Module := mod (head "main.looped" [0] 2) .opt
  #[⟨[(0, 0)], #[room 1, room 2, put (.val 1) (num 5 2), put (.val 2) (num 6 2)], .br ⟨1, [num 0 0]⟩⟩,
    ⟨[(3, 0)], #[ins 4 (.total .lt) 1 [.val 3, .val 0] [0, 0]], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], #[put (.val at_) (num 8 2), ins 5 (.total .addWrap) 0 [.val 3, num 1 0] [0, 0]], .br ⟨1, [.val 5]⟩⟩, ⟨[], last, .ret (some r)⟩]

#guard takes (looped 2 #[grab 6 1] (.val 6), looped 2 #[] (num 5 2)) ["Unseen"]
#guard refuses (looped 1 #[grab 6 1] (.val 6), looped 1 #[] (num 5 2))
#guard refuses (looped 2 #[grab 6 2] (.val 6), looped 2 #[] (num 6 2))

def asked (t : Ty) (other : List Inst) (body : Option (Array Block)) (is : Array Inst) (r : Opnd) : Module := ⟨tab, .opt, #[some ⟨head "main.asked" [2] 2, [],
    some #[⟨[(0, 2)], #[room 1, room 2] ++ is, .ret (some r)⟩]⟩,
  some ⟨{ head "main.other" [t] 2 with name := ⟨[1], false⟩ }, [], body.map fun b => b ++ #[⟨[], other.toArray, .unreachable⟩]⟩]⟩

def plain : Option (Array Block) := some #[⟨[(0, 2)], #[], .ret (some (.val 0))⟩]
def pokes : Option (Array Block) := some #[⟨[(0, 6)], #[put (.val 0) (num 9 2)], .ret (some (num 0 2))⟩]

def overCall (last : Array Inst) (r : Opnd) (body : Option (Array Block)) : Module := asked 2 [] body (#[put (.val 1) (.val 0), ask 3 (.val 0) 2] ++ last) r
def overPoke (at_ : Vid) (last : Array Inst) (r : Opnd) : Module :=
  asked 6 [] pokes (#[put (.val 1) (.val 0), put (.val 2) (num 4 2), ask 3 (.val at_) 6] ++ last) r

#guard takes (overCall #[grab 4 1] (.val 4) plain, overCall #[] (.val 0) plain) ["Unseen"]
#guard takes (overPoke 2 #[grab 4 1] (.val 4), overPoke 2 #[] (.val 0)) ["Unseen"]
#guard refuses (overPoke 1 #[grab 4 1] (.val 4), overPoke 1 #[] (.val 0))
#guard refuses (overPoke 2 #[grab 4 2] (.val 4), overPoke 2 #[] (num 4 2))
#guard refuses (overCall #[grab 4 1] (.val 4) plain, overCall #[] (.val 3) plain)
#guard takes (overCall #[grab 4 1] (.val 4) none, overCall #[] (.val 0) none) ["Unseen"]
#guard refuses (overCall #[grab 4 1] (.val 4) none, overCall #[] (.val 3) none)

def overAsk (at_ : Vid) (last : Array Inst) (r : Opnd) : Module := asked 6 [] none (#[put (.val 1) (.val 0), put (.val 2) (num 4 2), ask 3 (.val at_) 6] ++ last) r

#guard takes (overAsk 2 #[grab 4 1] (.val 4), overAsk 2 #[] (.val 0)) ["Unseen"]
#guard refuses (overAsk 1 #[grab 4 1] (.val 4), overAsk 1 #[] (.val 0))

def early (path : String) (t : Ty) (first one : Array Inst) (r : Vid) : Module := mod (head path [t, 1] 2) .opt
  #[⟨[(0, t), (1, 1)], first, .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩, ⟨[], one, .ret (some (.val r))⟩, ⟨[], #[], .ret (some (num 0 2))⟩]

#guard takes (early "main.early" 6 #[] #[grab 2 0] 2, early "main.early" 6 #[grab 2 0] #[] 2) ["Present"]
#guard refuses (early "main.early" 0 #[] #[ins 2 .load 2 [.val 0] [0]] 2, early "main.early" 0 #[ins 2 .load 2 [.val 0] [0]] #[] 2)
#guard refuses (early "main.S.drop_glue" 6 #[] #[grab 2 0] 2, early "main.S.drop_glue" 6 #[grab 2 0] #[] 2)

def part (r v : Vid) (i : Int) : Inst := ins r .get 0 [.val v, .int i none] [4]
def minus (r a b : Vid) : Inst := ins r (.total .subWrap) 0 [.val a, .val b] [0, 0]
def split (is : Array Inst) (r : Vid) : Module := mod (head "main.split" [5] 0) .opt #[⟨[(0, 5)], is, .ret (some (.val r))⟩]
def splitIn : Module := split #[ins 1 .load 4 [.val 0] [5], part 2 1 1, part 3 1 2, minus 4 2 3] 4
def splitOut (i j : Nat) : Module := split #[Ir.Opt.Cases.field 1 0 3 5 i, Ir.Opt.Cases.loadAt 2 1 0 3, Ir.Opt.Cases.field 3 0 3 5 j, Ir.Opt.Cases.loadAt 4 3 0 3, minus 5 2 4] 5
def againIn : Module := split #[ins 1 .load 4 [.val 0] [5], part 2 1 1, part 3 1 1, minus 4 2 3] 4

#guard takes (splitIn, splitOut 1 2) ["Present"]
#guard refuses (splitIn, splitOut 2 1)
#guard refuses (splitIn, splitOut 1 1)
#guard refuses (againIn, splitOut 1 1)

end Ir.Opt.Load.Cases
