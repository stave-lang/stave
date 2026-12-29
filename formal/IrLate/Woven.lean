import IrLate.Passed
set_option autoImplicit false

namespace Ir.Late.Planted

open Elide Elide.Planted

def tests (r : Vid) (o : Total) (a b : Opnd) : Inst := ⟨some r, .total o, some 2, [a, b], [some 1, some 1], none⟩
def places (a : Opnd) (b : Opnd) : Inst := ⟨none, .checkBounds, none, [a, b], [some 1, some 1], some 7⟩

def afar (o : Total) (between : List Inst) (js ks : List Inst) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[tests 2 o (.val 0) (.val 1)], .br ⟨1, []⟩⟩,
    ⟨[], between.toArray, .cbr (.val 2) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], js.toArray, .ret none⟩, ⟨[], ks.toArray, .ret none⟩]
def onYes (o : Total) (a b : Vid) : String := asked (afar o [] [places (.val a) (.val b)] []) (afar o [] [] [])
def onNo (o : Total) (a b : Vid) : String := asked (afar o [] [] [places (.val a) (.val b)]) (afar o [] [] [])

#guard onYes .lt 0 1 == "accepted"
#guard onYes .lt 1 0 == "no reason 2.0"
#guard onYes .le 0 1 == "no reason 2.0"
#guard onYes .gt 1 0 == "accepted"
#guard onNo .lt 0 1 == "no reason 3.0"
#guard onNo .ge 0 1 == "accepted"
#guard onNo .le 1 0 == "accepted"
#guard onNo .gt 0 1 == "no reason 3.0"

def nonzero (o : Total) (n less : Int) : String :=
  let js := [make (.arith .sub) 4 (.val 0) (num less)]
  let go := fun (js : List Inst) => (#[⟨[(0, 1), (1, 1)], #[tests 2 o (.val 0) (num n)], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩, ⟨[], js.toArray, .ret none⟩, ⟨[], #[], .ret none⟩] : Array Block)
  asked (go js) (go (turned js))

#guard nonzero .ne 0 1 == "accepted"
#guard nonzero .ne 0 2 == "no reason 1.0"
#guard nonzero .ne 1 1 == "no reason 1.0"
#guard nonzero .eq 0 1 == "no reason 1.0"

def packs (i j : Int) (ahead : List Inst) (held : List Inst) (next : Opnd) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[], .br ⟨1, [num i, num j]⟩⟩,
    ⟨[(4, 1), (5, 1)], #[tests 6 .lt (.val 5) (.val 0)], .cbr (.val 6) ⟨2, []⟩ ⟨5, []⟩⟩,
    ⟨[], (ahead ++ [make (.total .addWrap) 7 (.val 5) (num 1), tests 8 .eq (.val 5) (.val 1)]).toArray, .cbr (.val 8) ⟨3, []⟩ ⟨4, [.val 4]⟩⟩,
    ⟨[], (held ++ [make (.total .addWrap) 9 (.val 4) (num 1)]).toArray, .br ⟨4, [next]⟩⟩,
    ⟨[(10, 1)], #[], .br ⟨1, [.val 10, .val 7]⟩⟩,
    ⟨[], #[], .ret none⟩]
def packed (i j : Int) (next : Opnd := .val 9) : String := asked (packs i j [] [places (.val 4) (.val 0)] next) (packs i j [] [] next)

#guard packed 0 0 == "accepted"
#guard packed 0 3 == "accepted"
#guard packed 1 0 == "no reason 3.0"
#guard packed 0 0 (.val 1) == "accepted"
#guard packed 0 0 (.val 0) == "no reason 3.0"
#guard packed 0 0 (.val 7) == "accepted"

def ends (o : Total) (less : Int) (held : Int) (js : List Inst) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[tests 2 o (.val 0) (num 0)], .cbr (.val 2) ⟨1, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[tests 3 .lt (.val 1) (num 9)], .cbr (.val 3) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], #[make (.total .subWrap) 6 (.val 0) (num less)], .br ⟨4, [.val 6]⟩⟩,
    ⟨[], #[], .br ⟨4, [num held]⟩⟩,
    ⟨[(7, 1)], js.toArray, .ret none⟩, ⟨[], #[], .ret none⟩]
def ended (o : Total) (less : Int) (held : Int := 0) : String := asked (ends o less held [places (.val 7) (.val 0)]) (ends o less held [])

#guard ended .ne 1 == "accepted"
#guard ended .ne 0 == "no reason 4.0"
#guard ended .ne 2 == "no reason 4.0"
#guard ended .ne 1 1 == "no reason 4.0"
#guard ended .eq 1 == "no reason 4.0"

def spare (o : Total) (js : List Inst) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[tests 2 .le (.val 0) (.val 1)], .cbr (.val 2) ⟨1, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[make (.arith .sub) 3 (.val 1) (.val 0), tests 4 o (.val 3) (num 0)], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], js.toArray, .ret none⟩, ⟨[], #[], .ret none⟩, ⟨[], #[], .ret none⟩]
def spared (o : Total) (a b : Vid) : String := asked (spare o [places (.val a) (.val b)]) (spare o [])

#guard spared .ne 0 1 == "accepted"
#guard spared .gt 0 1 == "accepted"
#guard spared .ne 1 0 == "no reason 2.0"
#guard spared .ge 0 1 == "no reason 2.0"
#guard spared .eq 0 1 == "no reason 2.0"

def never (o : Total) : String :=
  let go := fun (js : List Inst) => (#[⟨[(0, 1), (1, 1)], #[tests 2 .lt (.val 0) (.val 1)], .cbr (.val 2) ⟨1, []⟩ ⟨3, []⟩⟩, ⟨[], #[tests 3 o (.val 1) (.val 0)], .cbr (.val 3) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], js.toArray, .ret none⟩, ⟨[], #[], .ret none⟩] : Array Block)
  asked (go [places (.val 0) (num 4)]) (go [])

#guard never .lt == "accepted"
#guard never .eq == "accepted"
#guard never .gt == "no reason 2.0"
#guard never .ne == "no reason 2.0"

def packsIn : Array Block := packs 0 0 [] [places (.val 4) (.val 0)] (.val 9)
def packsTab : Elide.Tab := Seek.bareTab (modOf packsIn)
def packsHulls : Hulls := Seek.hullsOf packsTab packsIn
def packsFlows : Flows := Seek.flowsOf packsTab packsHulls packsIn
def packsWeb : Web := (Weave.weave (Weave.loomOf packsTab packsHulls packsFlows packsIn) 12 (3, 0, places (.val 4) (.val 0))).getD {}
def stands (w : Web) (a : Opnd := .val 4) (b : Opnd := .val 0) : Bool :=
  w.holds packsTab packsHulls (kinds packsIn) packsFlows packsIn && w.serves packsTab packsHulls (kinds packsIn) packsFlows packsIn 3 0 (places a b)
def tighter : Link → Link | .le a b k => .le a b (k + 1) | .gap r x y c => .gap r x y (c + 1) | .ne a b k => .ne a b (k + 1) | l => l
def swapped : Link → Link | .le a b k => .le b a k | l => l
def bentAt (b : Bid) (change : List Link → List Link) : Web :=
  { packsWeb with heads := packsWeb.heads.insert b { packsWeb.head b with links := change (packsWeb.head b).links } }

#guard packsWeb.heads.isEmpty == false
#guard stands packsWeb
#guard !stands packsWeb (.val 0) (.val 4)
#guard !stands packsWeb (.val 4) (.val 5)
#guard !stands packsWeb (.val 4) (.val 1)
#guard packsWeb.heads.toList.all fun h => h.2.links.isEmpty || !stands (bentAt h.1 (·.map tighter))
#guard !stands (bentAt 1 (·.map swapped))
#guard !stands (bentAt 1 fun _ => [])
#guard !stands (bentAt 0 fun l => .le 0 (spot 0) 1 :: l)
#guard !stands { packsWeb with heads := ∅ }
#guard !stands { packsWeb with spots := [] }

def older (A B : Array Block) : Bool :=
  let ρ := changes (modOf A) (modOf B) 0
  (search (modOf A) (one (modOf B) 0 ρ) 0 ρ [] false false).toOption.isSome

#guard older packsIn (packs 0 0 [] [] (.val 9))
#guard !older (ends .ne 1 0 [places (.val 7) (.val 0)]) (ends .ne 1 0 [])
#guard !older (spare .ne [places (.val 0) (.val 1)]) (spare .ne [])

end Ir.Late.Planted
