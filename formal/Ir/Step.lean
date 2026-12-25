import Ir.Act
set_option autoImplicit false

namespace Ir

abbrev Env := Std.TreeMap Vid Val

inductive Dest | none | reg (v : Vid) | status (v : Vid) deriving DecidableEq, Repr

structure Frame where
  fn : FnId
  blk : Bid
  pos : Nat
  env : Env
  slots : List Region
  dest : Dest

structure State where
  frames : List Frame
  mem : Mem

inductive End
  | ret (v : Option Val) (m : Mem)
  | trap (k : TrapKind) (site : Option Nat) (m : Mem)
  | wrong (w : Wrong)

structure Choice where
  overflow : Bool
  slots : List Word
  fill : Raw

inductive Out
  | next (s : State)
  | ask (o : Ask) (args : List Val) (resume : List UInt8 → Mem → State)
  | fin (e : End)
  | noChoice

def Env.val (e : Env) (v : Vid) : Val := e.getD v (.int 0)

def bytesF (w : FltW) (n : Nat) : Val := .bits (bytes w.bytes n)

def opnd (F : Fixed) (B : Tables) (e : Env) : Opnd → Val
  | .val v => e.val v
  | .int z t => match t with | some t => (B.types.key t).val z | none => .int z
  | .float w n => bytesF w n
  | .str s => .fat (F.strAddr s) (BitVec.ofNat 64 (B.strs.getD s []).length)
  | .fn f => .code (F.fnAddr f) 0
  | .ty _ => .int 0

def bind (ps : List (Vid × Ty)) (vs : List Val) (e : Env) : Env :=
  (ps.zip vs).foldl (fun e p => e.insert p.1.1 p.2) e

def Env.set (e : Env) (d : Option Vid) (v : Option Val) : Env :=
  match d, v with | some r, some v => e.insert r v | _, _ => e

def give (e : Env) (d : Dest) (v : Option Val) : Env :=
  match d with
  | .none => e
  | .reg r => e.insert r (v.getD (.int 0))
  | .status r => e.insert r (match v with | some v => .int ((IT.mk false 64).wrap v.toInt) | none => .int 0)

def slotLays (T : Types) (b : Block) : List Lay :=
  (b.insts.toList.takeWhile (·.op == .slot)).map fun i => T.lay (T.pointee (i.ty.getD 0))

inductive Entry | go (fr : Frame) (m : Mem) | noRoom | bad

def enter (M : Module) (c : Choice) (f : FnId) (as : List Val) (d : Dest) (m : Mem) : Entry :=
  match M.block? f 0 with
  | none => .bad
  | some b =>
    if as.length < b.params.length then .bad
    else match place (slotLays M.tab.types b) c.slots m.live with
      | none => .noRoom
      | some rs => .go ⟨f, 0, 0, bind b.params as ∅, rs, d⟩ (m.open rs)

def jump (F : Fixed) (M : Module) (fr : Frame) (rest : List Frame) (m : Mem) (t : Target) : Out :=
  match M.block? fr.fn t.blk with
  | none => .fin (.wrong .stuck)
  | some b =>
    let env := bind b.params (t.args.map (opnd F M.tab fr.env)) fr.env
    .next ⟨{ fr with blk := t.blk, pos := 0, env := env } :: rest, m⟩

def answer (T : Types) (ty : Option Ty) (r : List UInt8) : Option Val := ty.map fun t => T.load t fun i => r.getD i 0

def Frame.after (fr : Frame) (d : Option Vid) (v : Option Val) : Frame :=
  { fr with pos := fr.pos + 1, env := fr.env.set d v }

def dest (d : Option Vid) (status : Bool) : Dest :=
  match d with | none => .none | some r => if status then .status r else .reg r

def wants (i : Inst) (status : Bool) : Option Ty := if status then none else i.ty

def stepAct (M : Module) (c : Choice) (fr : Frame) (rest : List Frame) (m : Mem) (i : Inst) : Act → Out
  | .val v m' => .next ⟨fr.after i.res v :: rest, m'⟩
  | .trap k => .fin (.trap k i.site m)
  | .wrong w => .fin (.wrong w)
  | .ask o as => .ask o as fun r m' => ⟨fr.after i.res (answer M.tab.types i.ty r) :: rest, m'⟩
  | .call f as st =>
    if c.overflow then .fin (.trap .stackOverflow none m)
    else match M.fn? f with
      | none => .fin (.wrong .badFn)
      | some g => match g.body with
        | none => .ask (.extern f) as fun r m' => ⟨fr.after i.res (answer M.tab.types i.ty r) :: rest, m'⟩
        | some _ =>
          if g.head.fits M.tab.types as (wants i st) then match enter M c f as (dest i.res st) m with
            | .go fr' m' => .next ⟨fr' :: fr.after none none :: rest, m'⟩
            | .noRoom => .noChoice
            | .bad => .fin (.wrong .badFn)
          else .fin (.wrong .badFn)

def stepInst (F : Fixed) (M : Module) (c : Choice) (fr : Frame) (rest : List Frame) (m : Mem) (i : Inst) : Out :=
  if i.op = .slot then
    match fr.slots[fr.pos]? with
    | some r => .next ⟨fr.after i.res (some (.addr r.base)) :: rest, m⟩
    | none => .fin (.wrong .stuck)
  else stepAct M c fr rest m i (act F M.tab m c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr.env)))

def stepTerm (F : Fixed) (M : Module) (fr : Frame) (rest : List Frame) (m : Mem) : Term → Out
  | .br t => jump F M fr rest m t
  | .cbr c t f => jump F M fr rest m (if (opnd F M.tab fr.env c).isTrue then t else f)
  | .switch c cs d => jump F M fr rest m (((cs.find? (·.1 == (opnd F M.tab fr.env c).toInt)).map (·.2)).getD d)
  | .ret o =>
    let v := o.map (opnd F M.tab fr.env)
    let m := m.close fr.slots
    match rest with
    | [] => .fin (.ret v m)
    | g :: tl => .next ⟨{ g with env := give g.env fr.dest v } :: tl, m⟩
  | .unreachable => .fin (.wrong .unreachable)

def step (F : Fixed) (M : Module) (c : Choice) (s : State) : Out :=
  match s.frames with
  | [] => .fin (.wrong .stuck)
  | fr :: rest =>
    match M.block? fr.fn fr.blk with
    | none => .fin (.wrong .stuck)
    | some b => match b.insts[fr.pos]? with
      | some i => stepInst F M c fr rest s.mem i
      | none => stepTerm F M fr rest s.mem b.term

def start (M : Module) (c : Choice) (f : FnId) (as : List Val) (m : Mem) : Option State :=
  match enter M c f as .none m with
  | .go fr m' => some ⟨[fr], m'⟩
  | _ => none

theorem step_has_choice (F : Fixed) (M : Module) (s : State) : ∃ c, step F M c s ≠ .noChoice := by
  refine ⟨⟨true, [], fun _ => 0⟩, ?_⟩
  have hj : ∀ fr rest m t, jump F M fr rest m t ≠ .noChoice := by
    intro fr rest m t; unfold jump; split <;> simp
  unfold step
  split
  · simp
  · split
    · simp
    · split
      · unfold stepInst
        split
        · split <;> simp
        · unfold stepAct
          split <;> simp
      · unfold stepTerm
        split <;> first | exact hj _ _ _ _ | simp
        split <;> simp

end Ir
