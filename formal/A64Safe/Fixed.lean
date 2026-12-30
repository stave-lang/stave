import A64Run.OutPlan

set_option autoImplicit false

namespace A64Safe.Fixed

open A64 A64Run A64Run.OutPlan

def names : E → List Nat
  | .lit _ => []
  | .var _ i => [i]
  | .bin _ a b | .mulh _ a b => names a ++ names b
  | .shi _ a _ | .not a | .low a | .sx a | .bit _ a => names a

def from_ (ts : List Nat) (e : E) : Bool := (names e).any ts.contains

def fromR (ts : List Nat) : Rhs → Bool
  | .val e => from_ ts e
  | .sel _ a b => from_ ts a || from_ ts b

def fromG (ts : List Nat) : Given → Bool
  | .val _ e => from_ ts e
  | .own _ _ => false

structure Now where
  n : Nat
  ts : List Nat
  leak : Bool
  hits : List Nat := []

def Now.add (q : Now) (b : Bool) : Now := { q with n := q.n + 1, ts := if b then q.n :: q.ts else q.ts }

def step (q : Now) : Move → Now
  | .bind _ r => q.add (fromR q.ts r)
  | .load _ l _ => q.add (q.leak && l.wd == .x)
  | .store pc _ a _ v => { q with leak := q.leak || from_ q.ts v, hits := if from_ q.ts a then pc :: q.hits else q.hits }
  | .ask _ _ => (({ q with leak := q.leak || !q.ts.isEmpty } : Now).add (!q.ts.isEmpty || q.leak)).add false
  | .deal pc _ D _ as =>
    let given := as.map (fromG q.ts)
    let hit := D.spans.any fun s => s.wr && given.getD s.at_ false
    (({ q with hits := if hit then pc :: q.hits else q.hits } : Now).add (given.any id || q.leak)).add false
  | .live _ _ => q
  | .fop .. => q.add false
  | .free => q.add false

def jumps (q : Now) : Prog → List (Nat × List Bool) × Bool
  | .ret _ => ([], q.leak)
  | .bind _ r k => jumps (q.add (fromR q.ts r)) k
  | .ite _ t f => let a := jumps q t; let b := jumps q f; (a.1 ++ b.1, a.2 || b.2)
  | .jump h as => ([(h, as.map fun p => from_ q.ts p.2)], q.leak)
  | .callT _ _ _ k | .callP _ _ _ k => jumps (q.add false) k
  | .load w _ k => jumps (q.add (q.leak && w == .x)) k
  | .store _ _ _ v k => jumps { q with leak := q.leak || from_ q.ts v } k
  | .loadN _ _ k => jumps (q.add false) k
  | .storeN _ _ _ _ k => jumps q k

structure Marks where
  heads : List (List Nat)
  leak : Bool
  hits : List Nat
  deriving BEq

def round (counts : List Nat) (bs : List Blk) (m : Marks) : Marks :=
  (List.range bs.length).foldl (fun m h => match bs[h]? with
    | none => m
    | some b =>
      let q := b.moves.foldl step ⟨counts.getD h 0, m.heads.getD h [], m.leak, []⟩
      let (js, leak) := jumps q b.body
      let heads := js.foldl (fun hs (t, l) => hs.modify t fun old => (old ++ (l.zipIdx.filter (·.1)).map (·.2)).eraseDups.mergeSort) m.heads
      ⟨heads, m.leak || leak, (m.hits ++ q.hits).eraseDups⟩) m

def fix (counts : List Nat) (bs : List Blk) : Nat → Marks → Marks
  | 0, m => { m with hits := bs.flatMap fun b => b.moves.filterMap fun
      | .store pc .. | .deal pc .. => some pc
      | _ => none }
  | k + 1, m => let m' := round counts bs m; if m' == m then m else fix counts bs k m'

def writes (l : OLifted) (args : Nat) (globs : Nat) (tables : List Nat) : List Nat :=
  if tables.isEmpty then [] else
  let counts := l.o.u.heads.zipIdx.map fun (h, k) => if k == 0 then h.st.n + globs else h.st.n
  (fix counts l.blocks 40 ⟨(List.range l.blocks.length).map fun k => if k == 0 then tables.map (args + ·) else [], false, []⟩).hits

end A64Safe.Fixed
