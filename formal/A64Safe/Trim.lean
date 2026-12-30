import A64Safe.Find
import A64Safe.Final

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Trim

open A64 A64Run A64Safe Find

def relQ (A : Abs) (q : Quick) (w : Width) (s D : Lin) : Option Bool :=
  let a := q.bnd w s
  let c := (s.c + (2 ^ w.bits - D.c % 2 ^ w.bits)) % 2 ^ w.bits
  if A.lt.any (fun p => p.1 == w && p.2.1 == D.norm w && p.2.2 == s.norm w) then some (decide (1 ≤ a.1))
  else if 1 ≤ a.1 && A.lt.any (fun p => p.1 == w && p.2.2 == s.norm w && ((s.sub p.2.1).add (.num (2 ^ w.bits - 1))).norm w == D.norm w) then some true
  else if D.l = s.l ∧ c = 0 then some false
  else if D.l = s.l ∧ c ≤ a.1 then some true
  else
    let b := q.bnd w D
    if b.2 < a.1 then some true else if b.2 ≤ a.1 then some false else none

def lexQ (A : Abs) (q : Quick) (av : List Arg) : Rank → Rank → Bool
  | (w, s) :: ss, (w', d) :: ds => w == w' && match d.sub? w av with
    | none => false
    | some D => match relQ A q w (s.norm w) D with
      | some true => true
      | some false => lexQ A q av ss ds
      | none => false
  | _, _ => false

def jumpQ (c : Cfg) (src : Rank) (A : Abs) (h : Nat) (as : List (Width × E)) : Bool :=
  match c.invs[h]? with
  | none => false
  | some I =>
    let q := Quick.of c.M A
    let av := as.map (argOf c.M A)
    let inside (r b : Rng) := decide (b.1 ≤ r.1) && decide (r.2 ≤ b.2)
    (av.zipIdx.all fun (a, k) => inside (argR q a) (I.bs.getD k (full a.w))) &&
      (I.fs.all fun f => match f.l.sub? f.w av with
        | none => false
        | some L => inside (q.bnd f.w L) (f.lo, f.hi)) &&
      (I.z &&& A.sure c.M == I.z) && I.up.all (upOk c.M A av) && (!c.term || lexQ A q av src I.rank)

def goQ (c : Cfg) (src : Rank) : Abs → Nat → Q → Bool
  | _, _, .ret _ => true
  | A, n, .bind w r k => goQ c src (A.bind c.M n w r) (n + 1) k
  | A, n, .ite g t f =>
    (match grasp c.M A g true with | some A => goQ c src A n t | none => true) &&
      (match grasp c.M A g false with | some A => goQ c src A n f | none => true)
  | A, _, .jump h as => jumpQ c src A h as
  | A, n, .callT w g as k => goQ c src (A.push n w (callE c.M A w g as)) (n + 1) k
  | A, n, .callP _ w _ _ k => goQ c src (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .load pc w size o k =>
    let r := landing c.M A o w size
    (has c .wild pc || decide (r.2 + widthBytes w ≤ size)) &&
      (has c .raw pc || decide (size < r.1 + widthBytes w) || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - widthBytes w)) (widthBytes w)) || reach c.M A o r (widthBytes w)) &&
      goQ c src (A.push n w ⟨none, full w⟩) (n + 1) k
  | A, n, .store pc w size o _ k => (has c .wild pc || decide ((landing c.M A o w size).2 + widthBytes w ≤ size)) && goQ c src (A.write c.M w size o) n k
  | A, n, .loadN pc h size o k =>
    let r := landingN c.M A o h size
    (has c .wild pc || decide (r.2 + nBytes h ≤ size)) &&
      (has c .raw pc || decide (size < r.1 + nBytes h) || (decide (size < 2 ^ 20) && filled c.M A (r.1, min r.2 (size - nBytes h)) (nBytes h))) &&
      goQ c src (A.push n .w (smallE h)) (n + 1) k
  | A, n, .storeN pc h size o _ k => (has c .wild pc || decide ((landingN c.M A o h size).2 + nBytes h ≤ size)) && goQ c src (A.writeB c.M (nBytes h) size o) n k
  | A, n, .note pc t k => (has c t.why pc || noteOk c.M A t) && goQ c src A n k

def headQ (c : Cfg) (qs : List Q) (h : Nat) : Bool :=
  match c.ps[h]?, c.invs[h]? with
  | some ws, some I => goQ c I.rank (open_ ws I) ws.length (body qs h)
  | _, _ => false

def without {α : Type} (ok : List α → Bool) (k : Nat) : Nat → List α → List α → List α
  | 0, kept, rest => kept ++ rest
  | f + 1, kept, rest =>
    if rest.isEmpty then kept
    else if ok (kept ++ rest.drop k) then without ok k f kept (rest.drop k)
    else without ok k f (kept ++ rest.take k) (rest.drop k)

def fewest {α : Type} (ok : List α → Bool) : Nat → Nat → List α → List α
  | 0, _, l => l
  | f + 1, k, l =>
    let l := without ok k (l.length + 1) [] l
    if k ≤ 1 then l else fewest ok f ((k + 1) / 2) l

def least {α : Type} (ok : List α → Bool) (l : List α) : List α := fewest ok 64 (max 1 l.length) l

def withFacts (c : Cfg) (fs : List (List Fact)) : Cfg := { c with invs := (c.invs.zip fs).map fun (I, l) => { I with fs := l } }

def grown (c : Cfg) (qs : List Q) (all : List (List Fact)) : Nat → List (List Fact) → Option (List (List Fact))
  | 0, _ => none
  | f + 1, fs =>
    let step (acc : Option (List (List Fact) × Bool)) (h : Nat) := acc.bind fun (fs, moved) =>
      if headQ (withFacts c fs) qs h then some (fs, moved)
      else
        let mine := fs.getD h []
        let ok (l : List Fact) := headQ (withFacts c (fs.set h (mine ++ l))) qs h
        let more := (all.getD h []).filter (!mine.contains ·)
        if ok more then some (fs.set h (mine ++ least ok more), true) else none
    match (List.range fs.length).reverse.foldl step (some (fs, false)) with
    | none => none
    | some (fs, true) => grown c qs all f fs
    | some (fs, false) => some fs

def fewer (c : Cfg) (qs : List Q) : Cfg :=
  let hs := List.range c.ps.length
  if !hs.all (headQ c qs) then c else
  let c := { c with M := least (fun M => hs.all (headQ { c with M := M } qs)) c.M }
  let all := c.invs.map (·.fs)
  let start := all.map fun l => l.filter fun f => decide (f.hi < f.lo)
  match grown c qs all 200 start with
  | some fs => withFacts c fs
  | none => c

def found (u : Fn) (ps : List Prog) (f : Found) (pre : Ask := {}) : Found :=
  let c := fewer f.cfg (((raised f.cfg (quests u ps f.asm)).getD []).map (split f.cfg))
  if certified u ps c f.asm pre then { f with cfg := c } else f

end A64Safe.Trim
