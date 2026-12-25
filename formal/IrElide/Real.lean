import IrElide.Lift
set_option autoImplicit false

namespace Ir.Elide

def tyFind : Types := ⟨#[.int false .w32, .int false .size, .bool, .slice 0 none, .ref false 3, .ref false 0],
  #[none, none, none, none, none, none],
  #[⟨4, 4, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨0, 4, []⟩, ⟨16, 8, []⟩, ⟨8, 8, []⟩]⟩

def tabFind : Tables := ⟨"x86_64-linux-v2", true, tyFind, [], #[], #[], #[], none, none, none⟩

def headFind (n : Nat) (s : String) (ps : List Ty) (r : Ty) : Head := ⟨⟨[n], false⟩, s, [], ps, some r, [], none, none, false, false, false, false, none, true⟩

def lenIn (r a : Vid) : Inst := ⟨some r, .sliceLen, some 1, [.val a], [some 4], none⟩
def ltIn (r a b : Vid) : Inst := ⟨some r, .total .lt, some 2, [.val a, .val b], [some 1, some 1], none⟩
def checkIn (i n : Vid) (s : Nat) : Inst := ⟨none, .checkBounds, none, [.val i, .val n], [some 1, some 1], some s⟩

def callIn (r : Vid) (f : FnId) (t : Ty) (as : List Opnd) (tys : List (Option Ty)) (s : Nat) : Inst := ⟨some r, .call f, some t, as, tys, some s⟩
def elemIn (r a i : Vid) : Inst := ⟨some r, .addrElem, some 5, [.val a, .val i], [some 4, some 1], none⟩
def loadIn (r a : Vid) : Inst := ⟨some r, .load, some 0, [.val a], [some 5], none⟩

def findWith (checks : List Inst) : Array Block := #[
  ⟨[(0, 4), (1, 0)], #[callIn 2 1 1 [.val 0, .val 1] [some 4, some 0] 153551, lenIn 3 0, ltIn 4 2 3],
    .cbr (.val 4) ⟨1, []⟩ ⟨2, [.int 0 (some 2)]⟩⟩,
  ⟨[], (lenIn 5 0 :: checks ++ [elemIn 6 0 2, loadIn 7 6, callIn 8 2 2 [.val 7, .val 1] [some 0, some 0] 153553]).toArray, .br ⟨2, [.val 8]⟩⟩,
  ⟨[(9, 2)], #[], .ret (some (.val 9))⟩]

def modFind (l : Level) (b : Array Block) : Module := ⟨tabFind, l, #[
  some ⟨headFind 0 "prims.search.contains" [4, 0] 2, [], some b⟩,
  some ⟨headFind 1 "prims.search.lower_bound" [4, 0] 1, [], none⟩,
  some ⟨headFind 2 "prims.search.same" [0, 0] 2, [], none⟩]⟩

def findClean : Module := modFind .lowered (findWith [checkIn 2 5 153552])
def findOpt : Module := modFind .checked (findWith [])

def edge (a b : Checked.Node) (w : Checked.W128) (kind src : Nat) : Checked.WEdge := ⟨a.k, a.a, a.b, b.k, b.a, b.b, w, kind, src, 0, 1⟩

def findWhy : List Checked.WEdge := [
  edge (Checked.nodeVal 2) (Checked.nodeVal 3) Checked.W128.neg1 Checked.SRC_BRANCH 1,
  edge (Checked.nodeVal 3) (Checked.nodeLen 0) Checked.W128.zero Checked.SRC_SLICE_LEN 1,
  edge (Checked.nodeLen 0) (Checked.nodeVal 5) Checked.W128.zero Checked.SRC_SLICE_LEN 3]

def findCert : Cert where
  vt := #[9, 2, 3, 3, 8, 3, 10, 2, 8, 8]
  cs := [0]
  hints := ⟨#[0, 0, 0], #[true, true, true], #[some (.param 0 0), some (.param 0 1), some (.inst 0 0), some (.inst 0 1), some (.inst 0 2),
    some (.inst 1 0), some (.inst 1 2), some (.inst 1 3), some (.inst 1 4), some (.param 2 0)]⟩
  roots := [0, 1]
  gaps := [⟨1, 1, findWhy⟩]

theorem find_verified : verify false findClean findOpt 0 0 findCert = true := by decide +kernel

theorem find_settled {Z : Starts} {W : World} (f : FnId) : Settled (fun _ => false) Z W findClean findOpt f := by
  cases f with
  | zero =>
    obtain ⟨x, y, bs, S⟩ := verify_shown (I := fun _ => false) (fun _ => rfl) find_verified (.inl (by rfl))
    exact .shown rfl S
  | succ f => exact .same rfl (by simp [findClean, findOpt, modFind, Module.head?, Module.fn?]) (by simp [findClean, findOpt, modFind, Module.body?, Module.fn?])

theorem find_same (f : FnId) (h : (findOpt.fn? f).isSome = true) : (findClean.fn? f).isSome = true := by
  match f with
  | 0 | 1 | 2 => rfl
  | f + 3 => simp [findOpt, modFind, Module.fn?] at h

theorem find_refines {W : World} (h : Fine W findClean) (k : Fine W findOpt) :
    Refines W findClean findOpt ∧ Refines W findOpt findClean :=
  ⟨refines_of h k rfl find_settled, refined_by find_same h k rfl find_settled⟩

end Ir.Elide
