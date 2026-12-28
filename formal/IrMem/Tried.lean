import IrMem.Goals
import Ir.Real
set_option autoImplicit false

namespace Ir.Opt.Cases

def calm : Choice := ⟨false, [], fun _ => 0⟩

def entries (F : Fixed) (M : Module) : Nat → State → List State
  | 0, _ => []
  | n + 1, s => (if s.frames.head?.any (·.pos == 0) then [s] else []) ++
      match step F M calm s with | .next s' => entries F M n s' | _ => []

def result (F : Fixed) (M : Module) : Nat → State → Option Val
  | 0, _ => none
  | n + 1, s => match step F M calm s with | .next s' => result F M n s' | .fin (.ret v _) => v | _ => none

def Fact.tried (F : Fixed) (T : Tables) (e : Env) (n : Mem) (k : Fact) : Bool :=
  match Ir.loadAt T.types n (fun _ => 0) (k.place.at F T e) k.ty with
  | .val (some v) _ => v.same (opnd F T e k.val)
  | _ => false

def Told.tried (F : Fixed) (T : Tables) (e : Env) (k : Told) : Bool :=
  match got F T k.op (some k.ty) k.tys (k.args.map (opnd F T e)) with
  | .val (some v) => v.same (e.val k.res)
  | _ => false

def Meet.tried (F : Fixed) (T : Tables) (x : Meet) (s t : State) : Bool :=
  match s.frames, t.frames with
  | f :: _, g :: _ => f.blk == x.a && g.blk == x.b && x.names.all (fun p => (f.env.val p.1).same (opnd F T g.env p.2)) &&
      x.facts.all (Fact.tried F T g.env s.mem) && x.told.all (Told.tried F T g.env)
  | _, _ => false

def paired (F : Fixed) (T : Tables) (xs : List Meet) : List State → List State → Bool
  | _, [] => true
  | [], _ :: _ => false
  | s :: ss, t :: ts => if xs.any (Meet.tried F T · s t) then paired F T xs (s :: ss) ts else paired F T xs ss (t :: ts)

def tried (F : Fixed) (A B : Module) (xs : List Meet) (as : List Val) (m : Mem) (blocks : Nat) : Bool :=
  match start A calm 0 as m, start B calm 0 as m with
  | some s, some t => (entries F B 5000 t).length == blocks && paired F A.tab xs (entries F A 5000 s) (entries F B 5000 t) &&
      match result F A 5000 s, result F B 5000 t with | some v, some w => reprStr v == reprStr w | _, _ => false
  | _, _ => false

def memory (rs : List (Region × List UInt8)) : Mem :=
  rs.foldl (fun m r => { m with live := r.1 :: m.live }.write r.1.base (cells r.2)) ⟨∅, [], 0⟩

def closeMeets : List Meet :=
  let up : Told := { res := 1, op := .staticAddr 0, ty := 14, args := [] }
  let ns : List (Vid × Opnd) := [(0, .val 0), (1, .val 2), (2, .val 3)]
  [{ a := 0, b := 0, names := [(0, .val 0)] }, { a := 1, b := 1, names := ns, told := [up] }, { a := 2, b := 2, names := ns, told := [up] },
    { a := 3, b := 3, names := ns }, { a := 4, b := 4, names := ns, told := [up] }, { a := 5, b := 5, names := ns ++ [(12, .val 12)], told := [up] }]

def closing (F : Fixed) : Mem :=
  memory [(⟨F.staticAddr 0, 216, .static⟩, (List.range 27).flatMap fun i => bytes 8 (2 ^ (i / 2)))]

#guard tried fixU closeIn closeOut closeMeets [.int 5] (closing fixU) 88
#guard !tried fixU closeIn closeOut (closeMeets.map fun x => { x with told := x.told.map ({ · with res := 2 }) }) [.int 5] (closing fixU) 88
#guard !tried fixU closeIn closeOut (closeMeets.drop 1) [.int 5] (closing fixU) 88

def capMeets : List Meet :=
  let once : List Told := [{ res := 1, op := .arith .mul, ty := 0, args := [.val 0, num 2 0], tys := [some 0, some 0] },
    { res := 2, op := .arith .add, ty := 0, args := [.val 1, num 2 0], tys := [some 0, some 0] }]
  [{ a := 0, b := 0, names := [(0, .val 0)] }, { a := 1, b := 4, names := [(0, .val 0), (1, num 16 0)], told := once },
    { a := 1, b := 1, names := [(0, .val 0), (1, .val 4)], told := once }, { a := 2, b := 2, names := [(0, .val 0), (1, .val 4)], told := once },
    { a := 3, b := 3, names := [(1, .val 7)] }]

#guard tried fixU capIn capOut capMeets [.int 5] ⟨∅, [], 0⟩ 2
#guard tried fixU capIn capOut capMeets [.int 100] ⟨∅, [], 0⟩ 12
#guard !tried fixU capIn capOut (capMeets.map fun x => { x with told := x.told.map ({ · with res := 4 }) }) [.int 100] ⟨∅, [], 0⟩ 12

def nextMeets : List Meet :=
  let held : Fact := ⟨⟨.val 0, [], 0⟩, 2, .val 2⟩
  let ns : List (Vid × Opnd) := [(0, .val 0), (1, .val 1), (2, .val 2)]
  [{ a := 0, b := 0, names := [(0, .val 0)] }, { a := 1, b := 1, names := (3, num 1 1) :: ns, facts := [held] },
    { a := 2, b := 2, names := (3, num 0 1) :: ns, facts := [held] }]

def counter (k : UInt8) : Mem := memory [(⟨4096, 4, .heap⟩, [k, 0, 0, 0])]

#guard (List.range 6).all fun k => tried fixU nextIn nextOut nextMeets [.addr 4096] (counter (UInt8.ofNat k)) 2
#guard !tried fixU nextIn nextOut (nextMeets.map fun x => { x with facts := x.facts.map fun k => { k with val := .val 0 } }) [.addr 4096] (counter 1) 2

def ground : Region := ⟨4096, 64, .heap⟩

def asked (F : Fixed) (M : Module) (c : Choice) (m : Mem) : Option (List Int × Mem) :=
  match start M c 0 [.int 7] m with
  | some s => (List.range 4).findSome? fun k =>
      let go := (List.range k).foldl (fun s _ => match s with
        | some s => match step F M calm s with | .next s' => some s' | _ => none
        | none => none) (some s)
      match go with | some s => (match step F M calm s with | .ask _ as _ => some (as.map Val.toInt, s.mem) | _ => none) | none => none
  | none => none

#guard match asked fixU pointerIn ⟨false, [4104], fun _ => 0⟩ (Mem.without (memory [(ground, [])]) [ground]), asked fixU pointerOut calm (memory [(ground, [])]) with
  | some (as, n), some (bs, m) => as == bs && n.live == [⟨4104, 8, .slot⟩] && m.live == [ground] && within ⟨4104, 8, .slot⟩ ground
  | _, _ => false

end Ir.Opt.Cases
