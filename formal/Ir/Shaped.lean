import Ir.Run
set_option autoImplicit false

namespace Ir

def Types.sized (T : Types) (t : Ty) : Bool := (T.lay t).align != 0

def Types.members (T : Types) (t : Ty) : List Ty :=
  match T.key t with
  | .tuple ts => ts
  | .adt _ _ => match T.shape t with | .struct ts => ts | .enum _ => []
  | _ => []

def Types.variant (T : Types) (t : Ty) (v : Nat) : Option (List Ty) :=
  match T.key t with
  | .adt _ _ => match T.shape t with | .enum vs => vs[v]? | .struct _ => none
  | _ => none

def Types.stride (T : Types) (t : Ty) : Bool :=
  let u := T.pointee t
  match T.key u with
  | .array e _ | .slice e _ => T.sized e
  | .str => true
  | _ => T.sized u

def Types.holds (T : Types) (t : Ty) (z : Int) : Bool :=
  match T.key t with
  | .char => isChar z
  | k => k.isInt && k.it.fits z

def Key.unsigned : Key → Bool | .int s _ => !s | _ => false

def Opnd.good (M : Module) : Opnd → Bool
  | .int z (some t) => M.tab.types.holds t z
  | .int _ none => false
  | .fn f => (M.fn? f).isSome
  | .str s => decide (s < M.tab.strs.size)
  | _ => true

def Inst.fits (M : Module) (i : Inst) : Bool :=
  let T := M.tab.types
  let t := i.ty.getD 0
  let ta := (i.tys.getD 0 none).getD 0
  let tb := (i.tys.getD 1 none).getD 0
  match i.op with
  | .slot => T.sized (T.pointee t)
  | .store | .storeStream => T.sized (T.pointee ta)
  | .addrField f => decide (f < (T.members (T.pointee ta)).length)
  | .addrEnumField v f => (T.variant (T.pointee ta) v).any fun ts => decide (f < ts.length)
  | .addrElem => T.stride ta
  | .enumMake v => (T.variant t v).any fun ts => ts.length == i.args.length
  | .enumGet v f => (T.variant ta v).any fun ts => decide (f < ts.length)
  | .enumTag => T.key t == .int false .w32
  | .checkBounds => (T.key ta).unsigned && (T.key tb).unsigned
  | .call f | .fnMake f => (M.fn? f).isSome
  | .staticAddr k => decide (k < M.tab.statics.size)
  | _ => true

def Term.opnds : Term → List Opnd
  | .br t => t.args
  | .cbr c t f => c :: t.args ++ f.args
  | .switch c cs d => c :: cs.flatMap (·.2.args) ++ d.args
  | .ret o => o.toList
  | .unreachable => []

structure Inst.Good (M : Module) (i : Inst) : Prop where
  args : i.args.all (Opnd.good M) = true
  sized : i.ty.all M.tab.types.sized = true
  fits : i.fits M = true

structure Flaw where
  fn : FnId
  blk : Bid
  pos : Nat
  what : String
deriving Repr

def Inst.flaw (M : Module) (i : Inst) : Option String :=
  if i.args.all (Opnd.good M) then
    if i.ty.all M.tab.types.sized then
      if i.fits M then none else some "an operation on a type or field that does not take it"
    else some "a value of a type without a size"
  else some "a constant that its type does not hold, or a function or string that is not there"

def Block.flaw (M : Module) (b : Block) : Option (Nat × String) :=
  if b.params.all fun p => M.tab.types.sized p.2 then
    match (List.range b.insts.size).findSome? fun k => (b.insts[k]?.bind (Inst.flaw M)).map (k, ·) with
    | some x => some x
    | none =>
      if b.term.opnds.all (Opnd.good M) then none
      else some (b.insts.size, "a constant that its type does not hold, or a function or string that is not there")
  else some (0, "a parameter of a type without a size")

def Fn.flaw (M : Module) (x : Fn) : Option (Bid × Nat × String) :=
  match x.body with
  | none => none
  | some bs =>
    if (bs[0]?.map fun b => b.params.map (·.2)) = some x.head.params then
      (List.range bs.size).findSome? fun k => (bs[k]?.bind (Block.flaw M)).map (k, ·)
    else some (0, 0, "a first block with other parameters than the function")

def Module.flaw (M : Module) : Option Flaw :=
  (List.range M.fns.size).findSome? fun f => ((M.fn? f).bind (Fn.flaw M)).map fun x => ⟨f, x.1, x.2.1, x.2.2⟩

theorem Inst.flaw_none {M : Module} {i : Inst} (h : i.flaw M = none) : i.Good M := by
  unfold Inst.flaw at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      split at h
      · rename_i h3; exact ⟨h1, h2, h3⟩
      · cases h
    · cases h
  · cases h

theorem range_none {α β : Type} {n : Nat} {g : Nat → Option α} {f : Nat → α → β}
    (h : ((List.range n).findSome? fun k => (g k).map (f k)) = none) {k : Nat} (hk : k < n) : g k = none := by
  have := List.findSome?_eq_none_iff.mp h k (List.mem_range.mpr hk)
  simpa using this

namespace Module

variable {M : Module} {f : FnId} {b p : Nat} {x : Fn} {k : Block} {i : Inst} {bs : Array Block}

theorem flaw_fn (h : M.flaw = none) (hx : M.fn? f = some x) : x.flaw M = none := by
  have hf : f < M.fns.size := by
    unfold Module.fn? at hx
    cases e : M.fns[f]? with
    | none => rw [e] at hx; cases hx
    | some y => exact (Array.getElem?_eq_some_iff.mp e).1
  have := range_none (g := fun f => (M.fn? f).bind (Fn.flaw M)) (f := fun f x => (⟨f, x.1, x.2.1, x.2.2⟩ : Flaw)) h hf
  simpa [hx] using this

theorem flaw_params (h : M.flaw = none) (hx : M.fn? f = some x) (hb : M.block? f 0 = some k) :
    k.params.map (·.2) = x.head.params := by
  have := flaw_fn h hx
  simp only [Module.block?, Module.body?, hx, Option.bind_some] at hb
  unfold Fn.flaw at this
  cases e : x.body with
  | none => rw [e] at hb; cases hb
  | some bs =>
    rw [e] at hb this
    simp only [Option.bind_some] at hb
    simp only [hb, Option.map_some] at this
    split at this
    · rename_i h; exact Option.some.inj h
    · cases this

theorem flaw_block (h : M.flaw = none) (hb : M.block? f b = some k) : k.flaw M = none := by
  unfold Module.block? Module.body? at hb
  cases hx : M.fn? f with
  | none => rw [hx] at hb; cases hb
  | some x =>
    have := flaw_fn h hx
    rw [hx] at hb
    simp only [Option.bind_some] at hb
    unfold Fn.flaw at this
    cases e : x.body with
    | none => rw [e] at hb; cases hb
    | some bs =>
      rw [e] at hb this
      simp only [Option.bind_some] at hb
      dsimp only at this
      split at this
      · have := range_none (g := fun k => bs[k]?.bind (Block.flaw M)) (f := fun k x => (k, x)) this
          (Array.getElem?_eq_some_iff.mp hb).1
        simpa [hb] using this
      · cases this

theorem flaw_inst (h : M.flaw = none) (hb : M.block? f b = some k) (hi : k.insts[p]? = some i) : i.Good M := by
  have := flaw_block h hb
  unfold Block.flaw at this
  split at this
  · split at this
    · cases this
    · rename_i h1
      have := range_none (g := fun p => k.insts[p]?.bind (Inst.flaw M)) (f := fun p x => (p, x)) h1
        (Array.getElem?_eq_some_iff.mp hi).1
      exact Inst.flaw_none (by simpa [hi] using this)
  · cases this

theorem flaw_block_params (h : M.flaw = none) (hb : M.block? f b = some k) :
    k.params.all (fun p => M.tab.types.sized p.2) = true := by
  have := flaw_block h hb
  unfold Block.flaw at this
  split at this
  · rename_i h; exact h
  · cases this

theorem flaw_term (h : M.flaw = none) (hb : M.block? f b = some k) : k.term.opnds.all (Opnd.good M) = true := by
  have := flaw_block h hb
  unfold Block.flaw at this
  split at this
  · split at this
    · cases this
    · split at this
      · rename_i h; exact h
      · cases this
  · cases this

theorem starts_of_flaw (h : M.flaw = none) {as : List Val} {m : Mem} {ws : List Word} (ha : ArgsOk M f as)
    (hb : M.block? f 0 = some k) (hp : (place (slotLays M.tab.types k) ws m.live).isSome) (fill : Raw) :
    ∃ t, start M ⟨false, ws, fill⟩ f as m = some t := by
  refine start_iff.mpr ⟨k, hb, ?_, hp⟩
  obtain ⟨hd, h1, h2, _⟩ := ha
  unfold Module.head? at h1
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h1
  have := congrArg List.length (flaw_params h hx hb)
  simp only [List.length_map] at this
  omega

end Module
end Ir
