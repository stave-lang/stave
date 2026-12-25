import Checked.Facts
set_option autoImplicit false

namespace Checked.Fast

deriving instance Repr for Site

structure Hints where
  dom : Array Nat
  reach : Array Bool
  site : Array (Option Site)
deriving Repr

namespace Hints

variable (h : Hints)

def par (v : Nat) : Nat := h.dom.getD v 0
def live (v : Nat) : Bool := h.reach.getD v false
def at_ (v : Nat) : Option Site := h.site.getD v none

def kids : Array (List Nat) :=
  (List.range h.dom.size).foldr (fun v a => if 1 ≤ v && h.live v then a.modify (h.par v) (v :: ·) else a)
    (Array.replicate h.dom.size [])

def below (kids : Array (List Nat)) (nb c : Nat) : List Nat :=
  (kids.getD c []).filter fun v => decide (1 ≤ v) && h.live v && decide (v < nb) && h.par v == c

end Hints

structure Span where
  pre : Array Nat
  post : Array Nat

namespace Span

variable (s : Span)

def lo (v : Nat) : Nat := s.pre.getD v 0
def hi (v : Nat) : Nat := s.post.getD v 0
def holds (h : Hints) (nb a b : Nat) : Bool :=
  decide (a < nb) && decide (b < nb) && h.live a && h.live b && decide (s.lo a ≤ s.lo b) && decide (s.hi b ≤ s.hi a)

end Span

def tabulate {α : Type} (n : Nat) (f : Nat → α) : Array α := ((List.range n).map f).toArray

def arcs (bs : List Block) (live : Nat → Bool) : List (Nat × Nat × Bool) :=
  bs.zipIdx.flatMap fun p => if live p.2 then p.1.term.succsThen.map (fun s => (p.2, s.1, s.2)) else []

def into (nb : Nat) (es : List (Nat × Nat × Bool)) : Array (List (Nat × Bool)) :=
  es.foldr (fun e a => a.modify e.2.1 ((e.1, e.2.2) :: ·)) (Array.replicate nb [])

def spanOf (h : Hints) (bs : List Block) : Option Span :=
  let nb := bs.length
  let kids := h.kids
  if 0 < nb && h.live 0 && h.par 0 == 0 then
    match dfsVisit (h.below kids nb) (nb + 1) 0 ⟨0, fun _ => 0, fun _ => 0, []⟩ with
    | .error _ => none
    | .ok d =>
      let s : Span := ⟨tabulate nb d.pre, tabulate nb d.post⟩
      if d.seen.length == ((List.range nb).filter h.live).length &&
          bs.zipIdx.all fun p => !p.1.term.succs.contains 0 && (!h.live p.2 || p.1.term.succs.all fun t =>
            decide (t < nb) && h.live t && decide (h.par t < nb) && h.live (h.par t) &&
              decide (s.lo (h.par t) ≤ s.lo p.2) && decide (s.hi p.2 ≤ s.hi (h.par t)))
      then some s else none
  else none

def siteOk (bs : Array Block) (v : Nat) : Site → Bool
  | .param b j => match bs[b]? with | some B => B.params[j]? == some v | none => false
  | .inst b i => match bs[b]? with | some B => (B.insts[i]?.bind (·.res)) == some v | none => false

def useOk (h : Hints) (s : Span) (nb b i : Nat) : Opnd → Bool
  | .val v => match h.at_ v with
    | some (.param d _) => s.holds h nb d b
    | some (.inst d j) => if d == b then decide (j < i) else s.holds h nb d b
    | none => false
  | _ => true

def defsOk (h : Hints) (bs : List Block) : Bool :=
  let A := bs.toArray
  h.site.toList.zipIdx.all (fun p => match p.1 with | some s => siteOk A p.2 s | none => true) &&
  bs.zipIdx.all fun p =>
    p.1.params.zipIdx.all (fun q => h.at_ q.1 == some (.param p.2 q.2)) &&
      p.1.insts.zipIdx.all fun q => match q.1.res with | some v => h.at_ v == some (.inst p.2 q.2) | none => true

def usesOk (h : Hints) (s : Span) (bs : List Block) : Bool :=
  let nb := bs.length
  bs.zipIdx.all fun p => !h.live p.2 ||
    (p.1.insts.zipIdx.all (fun q => q.1.args.all (useOk h s nb p.2 q.2)) &&
      p.1.term.opnds.all (useOk h s nb p.2 p.1.insts.length))

def test (h : Hints) (bs : List Block) : Bool :=
  match spanOf h bs with
  | some s => defsOk h bs && usesOk h s bs
  | none => false

def starts (bs : List Block) : Array Nat :=
  (bs.foldl (fun (a : Array Nat × Nat) B => (a.1.push a.2, a.2 + B.insts.length)) (#[], 0)).1

def context (M : Module) (f : Nat) (h : Hints) : Option Cx :=
  match M.fns[f]? with
  | none => none
  | some fn => match fn.body with
    | none => none
    | some bs => match spanOf h bs with
      | none => none
      | some s =>
        if defsOk h bs && usesOk h s bs then
          let nb := bs.length
          let nv := fn.valTy.length
          let fl := flat bs
          let flA := fl.toArray
          let lo := starts bs
          let tab := into nb (arcs bs h.live)
          let into := fun v => if v < nb then tab.getD v [] else inEdges bs h.live v
          let r := match fn.ret with | some t => intOfTy M t | none => (false, false, 0)
          some {
            M := M, f := f, fn := fn, bs := bs, nb := nb, nv := nv, fl := fl
            defInst := fun v => match h.at_ v with
              | some (.inst b i) =>
                let q := lo.getD b 0 + i
                match flA[q]? with
                | some x => if x.2.2.res == some v then some q else none
                | none => none
              | _ => none
            defBlk := fun v => match h.at_ v with
              | some (.param b _) => if decide (b < nb) && (blockAt bs b).params.contains v then some b else none
              | _ => none
            reach := h.live
            inCount := fun v => (into v).length
            inFrom := fun v => ((into v).head?).map (·.1)
            inThen := fun v => (((into v).head?).map (·.2)).getD false
            pre := s.lo, post := s.hi, retOk := r.1, retSigned := r.2.1, retBits := r.2.2, assume := false }
        else none

end Checked.Fast
