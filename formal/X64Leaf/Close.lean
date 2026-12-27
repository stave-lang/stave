import X64Leaf.Shared

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (IrEndsInit IrRunsInit IrStepInit AllLoadedBytesInit initLeafIrState)

abbrev Extra := Array (List (Ir.Vid × Ir.Ty))

def Extra.at (xs : Extra) (b : Ir.Bid) : List (Ir.Vid × Ir.Ty) := xs.getD b []

def closeTarget (xs : Extra) (t : Ir.Target) : Ir.Target :=
  { t with args := t.args ++ (xs.at t.blk).map (fun p => .val p.1) }

def closeTerm (xs : Extra) : Ir.Term → Ir.Term
  | .br t => .br (closeTarget xs t)
  | .cbr c t f => .cbr c (closeTarget xs t) (closeTarget xs f)
  | .switch c cs d => .switch c (cs.map (fun p => (p.1, closeTarget xs p.2))) (closeTarget xs d)
  | .ret o => .ret o
  | .unreachable => .unreachable

def closeBlock (xs : Extra) (i : Nat) (b : Ir.Block) : Ir.Block :=
  { params := b.params ++ xs.at i, insts := b.insts, term := closeTerm xs b.term }

def closeBody (xs : Extra) (bs : Array Ir.Block) : Array Ir.Block := bs.mapIdx (closeBlock xs)

def termTargets : Ir.Term → List Ir.Target
  | .br t => [t]
  | .cbr _ t f => [t, f]
  | .switch _ cs d => d :: cs.map Prod.snd
  | .ret _ => []
  | .unreachable => []

def termOpnds : Ir.Term → List Ir.Opnd
  | .cbr c _ _ => [c]
  | .switch c _ _ => [c]
  | .ret (some o) => [o]
  | _ => []

def targetOk (bs : Array Ir.Block) (t : Ir.Target) : Bool :=
  match bs[t.blk]? with
  | none => true
  | some b => t.args.length == b.params.length

def extraOk (xs : Extra) (bs : Array Ir.Block) : Bool :=
  (xs.at 0).isEmpty &&
  bs.toList.all (fun b => (termTargets b.term).all (targetOk bs)) &&
  (List.range bs.size).all (fun i =>
    (xs.at i).all (fun p => !((bs[i]?.getD ⟨[], #[], .unreachable⟩).params.map Prod.fst).contains p.1))

def addVid (acc : List Ir.Vid) (v : Ir.Vid) : List Ir.Vid := if acc.contains v then acc else v :: acc

def addOpnd (acc : List Ir.Vid) : Ir.Opnd → List Ir.Vid
  | .val v => addVid acc v
  | _ => acc

structure Flow where
  defs : List Ir.Vid
  uses : List Ir.Vid
  succs : List Ir.Bid

def blockFlow (b : Ir.Block) : Flow :=
  let defs := b.params.map Prod.fst ++ b.insts.toList.filterMap (·.res)
  let ops := b.insts.toList.flatMap (·.args) ++ termOpnds b.term ++ (termTargets b.term).flatMap (·.args)
  { defs := defs
    uses := (ops.foldl addOpnd []).filter (fun v => !defs.contains v)
    succs := (termTargets b.term).map (·.blk) }

def liveStep (fl : Array Flow) (live : Array (List Ir.Vid)) (i : Nat) : Array (List Ir.Vid) :=
  match fl[i]? with
  | none => live
  | some x =>
    let out := x.succs.foldl (fun acc s =>
      (live.getD s []).foldl (fun acc v => if x.defs.contains v then acc else addVid acc v) acc) (live.getD i [])
    live.setIfInBounds i out

def liveSize (live : Array (List Ir.Vid)) : Nat := live.toList.foldl (fun n l => n + l.length) 0

def liveLoop (fl : Array Flow) (order : List Nat) : Nat → Array (List Ir.Vid) → Array (List Ir.Vid)
  | 0, live => live
  | n + 1, live =>
    let live' := order.foldl (liveStep fl) live
    if liveSize live' == liveSize live then live' else liveLoop fl order n live'

def valTypes (bs : Array Ir.Block) : Std.TreeMap Ir.Vid Ir.Ty :=
  bs.toList.foldl (fun m b =>
    b.insts.toList.foldl (fun m i =>
      match i.res, i.ty with
      | some v, some t => m.insert v t
      | _, _ => m) (b.params.foldl (fun m p => m.insert p.1 p.2) m)) ∅

def typed (ts : Std.TreeMap Ir.Vid Ir.Ty) : List Ir.Vid → Except Ir.Vid (List (Ir.Vid × Ir.Ty))
  | [] => .ok []
  | v :: vs =>
    match ts[v]? with
    | none => .error v
    | some t => (typed ts vs).map ((v, t) :: ·)

def extraAll (ts : Std.TreeMap Ir.Vid Ir.Ty) : Nat → List (List Ir.Vid) → Except Refusal (List (List (Ir.Vid × Ir.Ty)))
  | _, [] => .ok []
  | i, vs :: rest =>
    match typed ts vs with
    | .error v => .error (.block i "live" ("value without a type: " ++ toString v))
    | .ok ps => (extraAll ts (i + 1) rest).map (ps :: ·)

def liveIn (bs : Array Ir.Block) : Except Refusal Extra :=
  let fl := bs.map blockFlow
  let live := liveLoop fl (List.range bs.size).reverse (bs.size + 1) (fl.map (·.uses))
  (extraAll (valTypes bs) 0 live.toList).map List.toArray

def withBody (M : Ir.Module) (f : Ir.FnId) (g : Ir.Fn) (bs : Array Ir.Block) : Ir.Module :=
  { M with fns := M.fns.setIfInBounds f (some { g with body := some bs }) }

def closeFn (M : Ir.Module) (f : Ir.FnId) : Except Refusal Ir.Module :=
  match M.fn? f with
  | none => .error (.ir (.missingBody f))
  | some g =>
    match g.body with
    | none => .error (.ir (.missingBody f))
    | some bs =>
      match liveIn bs with
      | .error e => .error e
      | .ok xs =>
        if extraOk xs bs then .ok (withBody M f g (closeBody xs bs))
        else .error (.fn "live" "values live into the first block or arguments that do not fit")

structure Closed (W : Ir.World) (M M' : Ir.Module) (f : Ir.FnId) : Prop where
  tab : M'.tab = M.tab
  head : M'.head? f = M.head? f
  first : ∀ b, M.block? f 0 = some b → ∃ b', M'.block? f 0 = some b' ∧ b'.params = b.params ∧
    Ir.slotLays M.tab.types b' = Ir.slotLays M.tab.types b
  ends : ∀ (args : List Ir.Val) (a0 : X64.State) (h : Ir.Head) (b : Ir.Block) (m0 : Ir.Mem) (out : Ir.End),
    EntryHead M f args a0 h b → (∀ w, out ≠ .wrong w) →
    IrEndsInit W M (initLeafIrState M f args m0) out → IrEndsInit W M' (initLeafIrState M' f args m0) out
  forever : ∀ (args : List Ir.Val) (a0 : X64.State) (h : Ir.Head) (b : Ir.Block) (m0 : Ir.Mem),
    EntryHead M f args a0 h b →
    IrForeverInit W M (initLeafIrState M f args m0) → IrForeverInit W M' (initLeafIrState M' f args m0)
  back : ∀ (args : List Ir.Val) (m0 : Ir.Mem) (out : Ir.End),
    Ir.Ends W M' (initLeafIrState M' f args m0) [] out → Ir.Ends W M (initLeafIrState M f args m0) [] out
  backForever : ∀ (args : List Ir.Val) (m0 : Ir.Mem),
    Ir.Forever W M' (initLeafIrState M' f args m0) → Ir.Forever W M (initLeafIrState M f args m0)

def CloseGoal : Prop :=
  ∀ (W : Ir.World) (M M' : Ir.Module) (f : Ir.FnId), closeFn M f = .ok M' → Closed W M M' f

def EnvEq (e e' : Ir.Env) : Prop := ∀ v, e.val v = e'.val v

theorem EnvEq.refl (e : Ir.Env) : EnvEq e e := fun _ => rfl

theorem EnvEq.trans {a b c : Ir.Env} (h : EnvEq a b) (k : EnvEq b c) : EnvEq a c := fun v => (h v).trans (k v)

theorem EnvEq.symm {a b : Ir.Env} (h : EnvEq a b) : EnvEq b a := fun v => (h v).symm

theorem val_insert (e : Ir.Env) (r v : Ir.Vid) (x : Ir.Val) :
    Ir.Env.val (e.insert r x) v = if r = v then x else e.val v := by
  unfold Ir.Env.val
  rw [Std.TreeMap.getD_insert]
  simp only [Std.LawfulEqCmp.compare_eq_iff_eq]

theorem EnvEq.insert {e e' : Ir.Env} (h : EnvEq e e') (r : Ir.Vid) (x : Ir.Val) :
    EnvEq (e.insert r x) (e'.insert r x) := by
  intro v
  rw [val_insert, val_insert, h v]

theorem EnvEq.set {e e' : Ir.Env} (h : EnvEq e e') (d : Option Ir.Vid) (v : Option Ir.Val) :
    EnvEq (e.set d v) (e'.set d v) := by
  cases d <;> cases v <;> first | exact h | exact h.insert _ _

theorem EnvEq.give {e e' : Ir.Env} (h : EnvEq e e') (d : Ir.Dest) (v : Option Ir.Val) :
    EnvEq (Ir.give e d v) (Ir.give e' d v) := by
  cases d <;> first | exact h | exact h.insert _ _

theorem EnvEq.opnd {e e' : Ir.Env} (h : EnvEq e e') (F : Ir.Fixed) (B : Ir.Tables) (o : Ir.Opnd) :
    Ir.opnd F B e o = Ir.opnd F B e' o := by
  cases o <;> first | rfl | exact h _

theorem EnvEq.opnds {e e' : Ir.Env} (h : EnvEq e e') (F : Ir.Fixed) (B : Ir.Tables) (os : List Ir.Opnd) :
    os.map (Ir.opnd F B e) = os.map (Ir.opnd F B e') :=
  List.map_congr_left fun o _ => h.opnd F B o

theorem bind_cons (p : Ir.Vid × Ir.Ty) (ps : List (Ir.Vid × Ir.Ty)) (v : Ir.Val) (vs : List Ir.Val) (e : Ir.Env) :
    Ir.bind (p :: ps) (v :: vs) e = Ir.bind ps vs (e.insert p.1 v) := rfl

theorem EnvEq.bind {e e' : Ir.Env} (h : EnvEq e e') (ps : List (Ir.Vid × Ir.Ty)) (vs : List Ir.Val) :
    EnvEq (Ir.bind ps vs e) (Ir.bind ps vs e') := by
  induction ps generalizing vs e e' with
  | nil => exact h
  | cons p ps ih =>
    cases vs with
    | nil => exact h
    | cons v vs => rw [bind_cons, bind_cons]; exact ih (h.insert _ _) vs

theorem bind_append (ps qs : List (Ir.Vid × Ir.Ty)) (vs ws : List Ir.Val) (e : Ir.Env) (h : vs.length = ps.length) :
    Ir.bind (ps ++ qs) (vs ++ ws) e = Ir.bind qs ws (Ir.bind ps vs e) := by
  unfold Ir.bind
  rw [List.zip_append h.symm, List.foldl_append]

theorem bind_other (ps : List (Ir.Vid × Ir.Ty)) (vs : List Ir.Val) (e : Ir.Env) (v : Ir.Vid)
    (h : v ∉ ps.map Prod.fst) : (Ir.bind ps vs e).val v = e.val v := by
  induction ps generalizing vs e with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons w vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [bind_cons, ih vs _ h.2, val_insert, ite_eq_right (fun hx => h.1 hx.symm)]

theorem bind_same (qs : List (Ir.Vid × Ir.Ty)) (e0 e : Ir.Env) (h : ∀ p ∈ qs, e.val p.1 = e0.val p.1) :
    EnvEq (Ir.bind qs (qs.map fun p => e0.val p.1) e) e := by
  induction qs generalizing e with
  | nil => exact .refl _
  | cons q qs ih =>
    rw [List.map_cons, bind_cons]
    have hq : EnvEq (e.insert q.1 (e0.val q.1)) e := by
      intro v
      rw [val_insert]
      split
      · rename_i hv; subst hv; exact (h q List.mem_cons_self).symm
      · rfl
    exact (ih _ fun p hp => (hq p.1).trans (h p (List.mem_cons_of_mem _ hp))).trans hq

structure FrEq (a b : Ir.Frame) : Prop where
  fn : b.fn = a.fn
  blk : b.blk = a.blk
  pos : b.pos = a.pos
  slots : b.slots = a.slots
  dest : b.dest = a.dest
  env : EnvEq a.env b.env

theorem FrEq.refl (a : Ir.Frame) : FrEq a a := ⟨rfl, rfl, rfl, rfl, rfl, .refl _⟩

inductive FrsEq : List Ir.Frame → List Ir.Frame → Prop where
  | nil : FrsEq [] []
  | cons {a b : Ir.Frame} {as bs : List Ir.Frame} : FrEq a b → FrsEq as bs → FrsEq (a :: as) (b :: bs)

structure StEq (s s' : Ir.State) : Prop where
  frames : FrsEq s.frames s'.frames
  mem : s'.mem = s.mem

theorem FrEq.after {a b : Ir.Frame} (h : FrEq a b) (d : Option Ir.Vid) (v : Option Ir.Val) :
    FrEq (a.after d v) (b.after d v) :=
  ⟨h.fn, h.blk, congrArg (· + 1) h.pos, h.slots, h.dest, h.env.set d v⟩

def OutEq : Ir.Out → Ir.Out → Prop
  | .next s, .next s' => StEq s s'
  | .fin e, .fin e' => e' = e
  | .ask _ _ _, .ask _ _ _ => True
  | .noChoice, .noChoice => True
  | _, _ => False

structure Mapped (xs : Extra) (bs : Array Ir.Block) (M M' : Ir.Module) (f : Ir.FnId) (g : Ir.Fn) : Prop where
  tab : M'.tab = M.tab
  old : M.fn? f = some g
  body : g.body = some bs
  new : M'.fn? f = some { g with body := some (closeBody xs bs) }
  other : ∀ h, h ≠ f → M'.fn? h = M.fn? h
  first : xs.at 0 = []
  fits : ∀ b ∈ bs.toList, ∀ t ∈ termTargets b.term, targetOk bs t = true
  fresh : ∀ (i : Nat) (b : Ir.Block), bs[i]? = some b → ∀ p ∈ xs.at i, p.1 ∉ b.params.map Prod.fst

theorem mapped_of_close {M M' : Ir.Module} {f : Ir.FnId} (h : closeFn M f = .ok M') :
    ∃ xs bs g, Mapped xs bs M M' f g := by
  unfold closeFn at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i bs hbs
      split at h
      · cases h
      · rename_i xs _
        split at h
        · rename_i hok
          cases h
          simp only [extraOk, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hok
          obtain ⟨⟨h0, hfit⟩, hfr⟩ := hok
          have hlt : f < M.fns.size := by
            unfold Ir.Module.fn? at hg
            by_cases hl : f < M.fns.size
            · exact hl
            · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at hg; cases hg
          refine ⟨xs, bs, g, rfl, hg, hbs, ?_, ?_, h0, hfit, ?_⟩
          · unfold withBody Ir.Module.fn?
            simp [hlt]
          · intro k hk
            unfold withBody Ir.Module.fn?
            simp [Array.getElem?_setIfInBounds, Ne.symm hk]
          · intro i b hb p hp
            have hi : i < bs.size := by
              by_cases hl : i < bs.size
              · exact hl
              · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at hb; cases hb
            have := hfr i (List.mem_range.mpr hi) p hp
            rw [hb] at this
            simpa using this
        · cases h

namespace Mapped

variable {xs : Extra} {bs : Array Ir.Block} {M M' : Ir.Module} {f : Ir.FnId} {g : Ir.Fn}

theorem block (H : Mapped xs bs M M' f g) (i : Nat) : M.block? f i = bs[i]? := by
  unfold Ir.Module.block? Ir.Module.body?
  rw [H.old]
  simp [H.body]

theorem block' (H : Mapped xs bs M M' f g) (i : Nat) : M'.block? f i = bs[i]?.map (closeBlock xs i) := by
  unfold Ir.Module.block? Ir.Module.body?
  rw [H.new]
  simp [closeBody]

theorem blockOther (H : Mapped xs bs M M' f g) {k : Ir.FnId} (hk : k ≠ f) (i : Nat) :
    M'.block? k i = M.block? k i := by
  unfold Ir.Module.block? Ir.Module.body?
  rw [H.other k hk]

theorem insts (H : Mapped xs bs M M' f g) (k : Ir.FnId) (i : Nat) :
    (M'.block? k i).map Ir.Block.insts = (M.block? k i).map Ir.Block.insts := by
  by_cases hk : k = f
  · subst hk
    rw [H.block, H.block']
    cases bs[i]? <;> rfl
  · rw [H.blockOther hk]

theorem fnHead (H : Mapped xs bs M M' f g) (k : Ir.FnId) :
    (M.fn? k = none ∧ M'.fn? k = none) ∨
    ∃ x x', M.fn? k = some x ∧ M'.fn? k = some x' ∧ x'.head = x.head ∧ (x'.body.isSome = x.body.isSome) := by
  by_cases hk : k = f
  · subst hk
    exact .inr ⟨g, _, H.old, H.new, rfl, by rw [H.body]; rfl⟩
  · rw [H.other k hk]
    cases M.fn? k with
    | none => exact .inl ⟨rfl, rfl⟩
    | some x => exact .inr ⟨x, x, rfl, rfl, rfl, rfl⟩

theorem entry (H : Mapped xs bs M M' f g) (k : Ir.FnId) :
    (M.block? k 0 = none ∧ M'.block? k 0 = none) ∨
    ∃ b b', M.block? k 0 = some b ∧ M'.block? k 0 = some b' ∧ b'.params = b.params ∧ b'.insts = b.insts := by
  by_cases hk : k = f
  · subst hk
    rw [H.block, H.block']
    cases bs[0]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some b => exact .inr ⟨b, _, rfl, rfl, by simp [closeBlock, H.first], rfl⟩
  · rw [H.blockOther hk]
    cases M.block? k 0 with
    | none => exact .inl ⟨rfl, rfl⟩
    | some b => exact .inr ⟨b, b, rfl, rfl, rfl, rfl⟩

theorem enter (H : Mapped xs bs M M' f g) (c : Ir.Choice) (k : Ir.FnId) (as : List Ir.Val) (d : Ir.Dest) (m : Ir.Mem) :
    Ir.enter M' c k as d m = Ir.enter M c k as d m := by
  unfold Ir.enter
  rcases H.entry k with ⟨h1, h2⟩ | ⟨b, b', h1, h2, hp, hi⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [hp, H.tab, Ir.slotLays, hi]

theorem jump (H : Mapped xs bs M M' f g) (F : Ir.Fixed) {fr fr' : Ir.Frame} {rest rest' : List Ir.Frame} (m : Ir.Mem)
    (hf : FrEq fr fr') (hr : FrsEq rest rest') (hfn : fr.fn = f) (t : Ir.Target) (ht : targetOk bs t = true) :
    OutEq (Ir.jump F M fr rest m t) (Ir.jump F M' fr' rest' m (closeTarget xs t)) := by
  unfold Ir.jump
  rw [hf.fn, hfn, H.block, H.block']
  show OutEq _ (match (bs[t.blk]?).map (closeBlock xs t.blk) with | none => _ | some b => _)
  cases hb : bs[t.blk]? with
  | none => exact rfl
  | some b =>
    refine ⟨.cons ⟨rfl, rfl, rfl, hf.slots, hf.dest, ?_⟩ hr, rfl⟩
    simp only [closeBlock, closeTarget, H.tab, List.map_append]
    have hl : t.args.length = b.params.length := by
      unfold targetOk at ht
      rw [hb] at ht
      simpa using ht
    rw [bind_append _ _ _ _ _ (by simp [hl]), (hf.env.opnds F M.tab t.args).symm]
    have hext : ((xs.at t.blk).map (fun p => Ir.Opnd.val p.1)).map (Ir.opnd F M.tab fr'.env) =
        (xs.at t.blk).map (fun p => fr'.env.val p.1) := by
      rw [List.map_map]; rfl
    rw [hext]
    refine (hf.env.bind _ _).trans (bind_same _ _ _ fun p hp => ?_).symm
    exact bind_other _ _ _ _ (H.fresh t.blk b hb p hp)

theorem jumpOther (H : Mapped xs bs M M' f g) (F : Ir.Fixed) {fr fr' : Ir.Frame} {rest rest' : List Ir.Frame} (m : Ir.Mem)
    (hf : FrEq fr fr') (hr : FrsEq rest rest') (hfn : fr.fn ≠ f) (t : Ir.Target) :
    OutEq (Ir.jump F M fr rest m t) (Ir.jump F M' fr' rest' m t) := by
  unfold Ir.jump
  rw [hf.fn, H.blockOther hfn]
  cases M.block? fr.fn t.blk with
  | none => exact rfl
  | some b =>
    refine ⟨.cons ⟨rfl, rfl, rfl, hf.slots, hf.dest, ?_⟩ hr, rfl⟩
    simp only [H.tab, ← hf.env.opnds]
    exact hf.env.bind _ _

theorem ret (H : Mapped xs bs M M' f g) (F : Ir.Fixed) {fr fr' : Ir.Frame} {rest rest' : List Ir.Frame} (m : Ir.Mem)
    (hf : FrEq fr fr') (hr : FrsEq rest rest') (o : Option Ir.Opnd) :
    OutEq (Ir.stepTerm F M fr rest m (.ret o)) (Ir.stepTerm F M' fr' rest' m (.ret o)) := by
  have hv : o.map (Ir.opnd F M'.tab fr'.env) = o.map (Ir.opnd F M.tab fr.env) := by
    cases o with
    | none => rfl
    | some o => rw [H.tab]; exact congrArg some (hf.env.opnd F M.tab o).symm
  unfold Ir.stepTerm
  simp only [hv, hf.slots, hf.dest]
  cases hr with
  | nil => exact rfl
  | cons ha hs => exact ⟨.cons ⟨ha.fn, ha.blk, ha.pos, ha.slots, ha.dest, ha.env.give _ _⟩ hs, rfl⟩

theorem find_close (cs : List (Int × Ir.Target)) (z : Int) (d : Ir.Target) :
    ((((cs.map (fun p => (p.1, closeTarget xs p.2))).find? (·.1 == z)).map (·.2)).getD (closeTarget xs d)) =
    closeTarget xs (((cs.find? (·.1 == z)).map (·.2)).getD d) := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p.1 == z with
    | true => rfl
    | false => exact ih

theorem find_mem (cs : List (Int × Ir.Target)) (z : Int) (d : Ir.Target) :
    ((cs.find? (·.1 == z)).map (·.2)).getD d ∈ d :: cs.map Prod.snd := by
  cases h : cs.find? (·.1 == z) with
  | none => exact List.mem_cons_self
  | some p => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some h, rfl⟩)

theorem term (H : Mapped xs bs M M' f g) (F : Ir.Fixed) {fr fr' : Ir.Frame} {rest rest' : List Ir.Frame} (m : Ir.Mem)
    (hf : FrEq fr fr') (hr : FrsEq rest rest') (hfn : fr.fn = f) (t : Ir.Term)
    (ht : ∀ x ∈ termTargets t, targetOk bs x = true) :
    OutEq (Ir.stepTerm F M fr rest m t) (Ir.stepTerm F M' fr' rest' m (closeTerm xs t)) := by
  cases t with
  | br t => exact H.jump F m hf hr hfn t (ht t List.mem_cons_self)
  | cbr c t e =>
    simp only [Ir.stepTerm, closeTerm, H.tab, ← hf.env.opnd]
    split
    · exact H.jump F m hf hr hfn t (ht t List.mem_cons_self)
    · exact H.jump F m hf hr hfn e (ht e (List.mem_cons_of_mem _ List.mem_cons_self))
  | switch c cs d =>
    simp only [Ir.stepTerm, closeTerm, H.tab, ← hf.env.opnd]
    rw [find_close]
    exact H.jump F m hf hr hfn _ (ht _ (find_mem cs _ d))
  | ret o => exact H.ret F m hf hr o
  | unreachable => exact rfl

theorem termOther (H : Mapped xs bs M M' f g) (F : Ir.Fixed) {fr fr' : Ir.Frame} {rest rest' : List Ir.Frame} (m : Ir.Mem)
    (hf : FrEq fr fr') (hr : FrsEq rest rest') (hfn : fr.fn ≠ f) (t : Ir.Term) :
    OutEq (Ir.stepTerm F M fr rest m t) (Ir.stepTerm F M' fr' rest' m t) := by
  cases t with
  | br t => exact H.jumpOther F m hf hr hfn t
  | cbr c t e =>
    simp only [Ir.stepTerm, H.tab, ← hf.env.opnd]
    exact H.jumpOther F m hf hr hfn _
  | switch c cs d =>
    simp only [Ir.stepTerm, H.tab, ← hf.env.opnd]
    exact H.jumpOther F m hf hr hfn _
  | ret o => exact H.ret F m hf hr o
  | unreachable => exact rfl

theorem inst (H : Mapped xs bs M M' f g) (F : Ir.Fixed) (c : Ir.Choice) {fr fr' : Ir.Frame} {rest rest' : List Ir.Frame}
    (m : Ir.Mem) (hf : FrEq fr fr') (hr : FrsEq rest rest') (i : Ir.Inst) :
    OutEq (Ir.stepInst F M c fr rest m i) (Ir.stepInst F M' c fr' rest' m i) := by
  unfold Ir.stepInst
  split
  · rw [hf.slots, hf.pos]
    cases fr.slots[fr.pos]? with
    | none => exact rfl
    | some r => exact ⟨.cons (hf.after _ _) hr, rfl⟩
  · rw [H.tab, ← hf.env.opnds]
    generalize Ir.act F M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)) = a
    unfold Ir.stepAct
    cases a with
    | val v m' => exact ⟨.cons (hf.after _ _) hr, rfl⟩
    | trap k => exact rfl
    | wrong w => exact rfl
    | ask o as => exact trivial
    | call k as st =>
      dsimp only
      split
      · exact rfl
      · rcases H.fnHead k with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hh, hb⟩
        · rw [h1, h2]; exact rfl
        · rw [h1, h2]
          dsimp only
          cases hx : x.body with
          | none =>
            rw [hx] at hb
            cases hx' : x'.body with
            | none => exact trivial
            | some y => rw [hx'] at hb; cases hb
          | some y =>
            rw [hx] at hb
            cases hx' : x'.body with
            | none => rw [hx'] at hb; cases hb
            | some y' =>
              dsimp only
              rw [hh, H.tab, H.enter]
              split
              · cases Ir.enter M c k as (Ir.dest i.res st) m with
                | go fr1 m1 => exact ⟨.cons (.refl _) (.cons (hf.after _ _) hr), rfl⟩
                | noRoom => exact trivial
                | bad => exact rfl
              · exact rfl

theorem step (H : Mapped xs bs M M' f g) (F : Ir.Fixed) (c : Ir.Choice) {s s' : Ir.State} (hs : StEq s s') :
    OutEq (Ir.step F M c s) (Ir.step F M' c s') := by
  obtain ⟨frames, m⟩ := s
  obtain ⟨frames', m'⟩ := s'
  obtain ⟨hfs, hm⟩ := hs
  cases hm
  cases hfs with
  | nil => exact rfl
  | @cons fr fr' rest rest' hf hr =>
    unfold Ir.step
    dsimp only
    rw [hf.fn, hf.blk, hf.pos]
    by_cases hk : fr.fn = f
    · rw [hk, H.block, H.block']
      cases hb : bs[fr.blk]? with
      | none => exact rfl
      | some b =>
        simp only [Option.map_some, closeBlock]
        cases b.insts[fr.pos]? with
        | some i => exact H.inst F c m hf hr i
        | none =>
          have hmem : b ∈ bs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
          exact H.term F m hf hr hk b.term (H.fits b hmem)
    · rw [H.blockOther hk]
      cases M.block? fr.fn fr.blk with
      | none => exact rfl
      | some b =>
        dsimp only
        cases b.insts[fr.pos]? with
        | some i => exact H.inst F c m hf hr i
        | none => exact H.termOther F m hf hr hk b.term

theorem loaded (H : Mapped xs bs M M' f g) {s s' : Ir.State} (hs : StEq s s') (h : AllLoadedBytesInit M s) :
    AllLoadedBytesInit M' s' := by
  obtain ⟨frames, m⟩ := s
  obtain ⟨frames', m'⟩ := s'
  obtain ⟨hfs, hm⟩ := hs
  cases hm
  cases hfs with
  | nil => trivial
  | @cons fr fr' rest rest' hf hr =>
    unfold AllLoadedBytesInit at h ⊢
    dsimp only at h ⊢
    rw [hf.fn, hf.blk, hf.pos, H.tab]
    have hi := H.insts fr.fn fr.blk
    cases hb : M.block? fr.fn fr.blk with
    | none => rw [hb] at hi; cases hb' : M'.block? fr.fn fr.blk with
      | none => trivial
      | some b' => rw [hb'] at hi; cases hi
    | some b => rw [hb] at hi h; cases hb' : M'.block? fr.fn fr.blk with
      | none => trivial
      | some b' =>
        rw [hb'] at hi
        have hi : b'.insts = b.insts := Option.some.inj hi
        dsimp only at h ⊢
        rw [hi]
        cases hp : b.insts[fr.pos]? with
        | none => trivial
        | some i =>
          rw [hp] at h
          dsimp only at h ⊢
          rw [← hf.env.opnd]
          exact h

theorem next (H : Mapped xs bs M M' f g) {W : Ir.World} {s t s' : Ir.State} (hs : StEq s s')
    (h : IrStepInit W M s t) : ∃ t', IrStepInit W M' s' t' ∧ StEq t t' := by
  obtain ⟨hl, c, hst⟩ := h
  have := H.step W.toFixed c hs
  rw [hst] at this
  cases hq : Ir.step W.toFixed M' c s' with
  | next t' => rw [hq] at this; exact ⟨t', ⟨H.loaded hs hl, c, hq⟩, this⟩
  | ask _ _ _ => rw [hq] at this; exact this.elim
  | fin _ => rw [hq] at this; exact this.elim
  | noChoice => rw [hq] at this; exact this.elim

theorem endsAt (H : Mapped xs bs M M' f g) {W : Ir.World} {s s' : Ir.State} (hs : StEq s s') {e : Ir.End}
    (h : IrEndsInit W M s e) : IrEndsInit W M' s' e := by
  obtain ⟨t, c, hr, hl, hst⟩ := h
  induction hr generalizing s' with
  | here s =>
    have := H.step W.toFixed c hs
    rw [hst] at this
    cases hq : Ir.step W.toFixed M' c s' with
    | next _ => rw [hq] at this; exact this.elim
    | ask _ _ _ => rw [hq] at this; exact this.elim
    | fin e' => rw [hq] at this; cases this; exact ⟨s', c, .here _, H.loaded hs hl, hq⟩
    | noChoice => rw [hq] at this; exact this.elim
  | more hs1 _ ih =>
    obtain ⟨t', h1, h2⟩ := H.next hs hs1
    obtain ⟨u, c', hr', hl', hst'⟩ := ih h2 hl hst
    exact ⟨u, c', .more h1 hr', hl', hst'⟩

theorem foreverAt (H : Mapped xs bs M M' f g) {W : Ir.World} {s s' : Ir.State} (hs : StEq s s')
    (h : IrForeverInit W M s) : IrForeverInit W M' s' := by
  obtain ⟨r, h0, hr⟩ := h
  let P : Nat → Type := fun n => {t : Ir.State // StEq (r n) t}
  let next : ∀ n, P n → P (n + 1) := fun n t =>
    ⟨Classical.choose (H.next t.2 (hr n)), (Classical.choose_spec (H.next t.2 (hr n))).2⟩
  let q : ∀ n, P n := fun n => Nat.rec ⟨s', by rw [h0]; exact hs⟩ next n
  exact ⟨fun n => (q n).1, rfl, fun n => (Classical.choose_spec (H.next (q n).2 (hr n))).1⟩

theorem prev (H : Mapped xs bs M M' f g) {W : Ir.World} {s s' t' : Ir.State} {tr : List Ir.Event} (hs : StEq s s')
    (h : Ir.Step W M' s' tr t') (htr : tr = []) : ∃ t, Ir.Step W M s [] t ∧ StEq t t' := by
  cases h with
  | outside _ _ => cases htr
  | @silent c _ _ hst =>
    have := H.step W.toFixed c hs
    rw [hst] at this
    cases hq : Ir.step W.toFixed M c s with
    | next t => rw [hq] at this; exact ⟨t, .silent hq, this⟩
    | ask _ _ _ => rw [hq] at this; exact this.elim
    | fin _ => rw [hq] at this; exact this.elim
    | noChoice => rw [hq] at this; exact this.elim

theorem endsBack (H : Mapped xs bs M M' f g) {W : Ir.World} {s s' : Ir.State} (hs : StEq s s') {e : Ir.End}
    (h : Ir.Ends W M' s' [] e) : Ir.Ends W M s [] e := by
  obtain ⟨t, c, hr, hst⟩ := h
  generalize htr : ([] : List Ir.Event) = tr at hr
  induction hr generalizing s with
  | here s' =>
    have := H.step W.toFixed c hs
    rw [hst] at this
    cases hq : Ir.step W.toFixed M c s with
    | next _ => rw [hq] at this; exact this.elim
    | ask _ _ _ => rw [hq] at this; exact this.elim
    | fin e' => rw [hq] at this; cases this; exact ⟨s, c, .here _, hq⟩
    | noChoice => rw [hq] at this; exact this.elim
  | more hs1 _ ih =>
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp htr.symm
    subst h1; subst h2
    obtain ⟨t', h3, h4⟩ := H.prev hs hs1 rfl
    obtain ⟨u, c', hr', hst'⟩ := ih h4 hst rfl
    exact ⟨u, c', .more h3 hr', hst'⟩

theorem foreverBack (H : Mapped xs bs M M' f g) {W : Ir.World} {s s' : Ir.State} (hs : StEq s s')
    (h : Ir.Forever W M' s') : Ir.Forever W M s := by
  obtain ⟨r, h0, hr⟩ := h
  let P : Nat → Type := fun n => {t : Ir.State // StEq t (r n)}
  let next : ∀ n, P n → P (n + 1) := fun n t =>
    ⟨Classical.choose (H.prev t.2 (hr n) rfl), (Classical.choose_spec (H.prev t.2 (hr n) rfl)).2⟩
  let q : ∀ n, P n := fun n => Nat.rec ⟨s, by rw [h0]; exact hs⟩ next n
  exact ⟨fun n => (q n).1, rfl, fun n => (Classical.choose_spec (H.prev (q n).2 (hr n) rfl)).1⟩

theorem init (H : Mapped xs bs M M' f g) (args : List Ir.Val) (m : Ir.Mem) :
    initLeafIrState M' f args m = initLeafIrState M f args m := by
  unfold initLeafIrState
  rcases H.entry f with ⟨h1, h2⟩ | ⟨b, b', h1, h2, hp, _⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [hp]

end Mapped

theorem StEq.refl (s : Ir.State) : StEq s s := by
  refine ⟨?_, rfl⟩
  generalize s.frames = fs
  induction fs with
  | nil => exact .nil
  | cons a as ih => exact .cons (.refl a) ih

theorem close_goal : CloseGoal := by
  intro W M M' f h
  obtain ⟨xs, bs, g, H⟩ := mapped_of_close h
  refine ⟨H.tab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Ir.Module.head?
    rw [H.old, H.new]; rfl
  · intro b hb
    rcases H.entry f with ⟨h1, _⟩ | ⟨b1, b', h1, h2, hp, hi⟩
    · rw [h1] at hb; cases hb
    · rw [h1] at hb; cases hb
      exact ⟨b', h2, hp, by unfold Ir.slotLays; rw [hi]⟩
  · intro args _ _ _ m0 out _ _ he
    exact H.endsAt (by rw [H.init]; exact .refl _) he
  · intro args _ _ _ m0 _ he
    exact H.foreverAt (by rw [H.init]; exact .refl _) he
  · intro args m0 out he
    exact H.endsBack (by rw [H.init]; exact .refl _) he
  · intro args m0 he
    exact H.foreverBack (by rw [H.init]; exact .refl _) he

theorem Closed.entry {W : Ir.World} {M M' : Ir.Module} {f : Ir.FnId} (C : Closed W M M' f) {L : Layout}
    {c : A64Leaf.Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hE : EntryRelX64 M f L c args m0 a0) : EntryRelX64 M' f L c args m0 a0 := by
  obtain ⟨h, b, H⟩ := hE.head
  obtain ⟨b', hb', hp, hs⟩ := C.first b H.block
  refine ⟨⟨h, b', ?_⟩, hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut⟩
  exact ⟨C.head.trans H.head, hb', H.variadic, H.altstack, H.hasBody, by rw [hp]; exact H.params,
    by rw [C.tab, hs]; exact H.slots, H.count, H.few, by rw [C.tab]; exact H.scalar,
    by rw [C.tab]; exact H.scalarRet, by rw [C.tab]; exact H.args⟩

theorem Closed.exit {W : Ir.World} {M M' : Ir.Module} {f : Ir.FnId} (C : Closed W M M' f) {L : Layout}
    {c : A64Leaf.Code} {a0 a : X64.State} {v : Option Ir.Val} {m : Ir.Mem}
    (h : ExitRelX64 M' f L c a0 v m a) : ExitRelX64 M f L c a0 v m a := by
  refine ⟨h.pc, h.sp, h.regs, h.mem, ?_⟩
  have hv := h.value
  rw [C.head, C.tab] at hv
  exact hv

end X64Leaf
