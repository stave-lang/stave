import IrMem.WordSpot
set_option autoImplicit false

namespace Ir.Opt.Word

structure Fact where
  e : Bool
  v : Option Opnd
  o : Option Opnd
deriving DecidableEq, Repr

structure Plan where
  site : FnId
  shape : Shape
  quiet : Array Bool
  still : Array Bool
  free : Array Bool
  entry : Array Bool
  exit : Array Bool
  exitLoose : Array Bool
  all : Bool
  opens : Array Bool
  names : Array (List Vid)
  facts : Array (Array Fact)
  factsLoose : Array (Array Fact)
  get : Option (FnId × Getter)
  subs : Array (Array Opnd)
  backs : Array (Array Vid)
  spots : Array (Option (Std.TreeMap Vid Word))
  echoes : Array (Option (Std.TreeMap Vid Vid))
  halls : Array (Array (List Vid))

namespace Plan

variable (P : Plan)

def isQuiet (q : FnId) : Bool := P.quiet.getD q false
def isStill (q : FnId) : Bool := P.still.getD q false
def isFree (q : FnId) : Bool := P.free.getD q true
def needs (q : FnId) : Bool := P.entry.getD q true
def gives (b : Bool) (q : FnId) : Bool := if b then P.exit.getD q false else P.exitLoose.getD q false
def isOpen (q : FnId) : Bool := P.opens.getD q false
def named (q : FnId) : List Vid := P.names.getD q []
def fact (b : Bool) (q : FnId) (k : Bid) : Fact := ((if b then P.facts else P.factsLoose).getD q #[]).getD k ⟨true, none, none⟩
def spot (q : FnId) (v : Vid) : Option Word := (P.spots.getD q none).bind (·[v]?)
def sub (q : FnId) : Sub := fun v => if P.isQuiet q then .val v else (P.subs.getD q #[]).getD v (.val v)
def echo (q : FnId) (v : Vid) : Option Vid := (P.echoes.getD q none).bind (·[v]?)
def near (q : FnId) (k : Bid) : List Vid := (P.halls.getD q #[]).getD k []
def hear (q : FnId) : Sub := fun v => if P.isQuiet q then .val v else .val ((P.echo q v).getD v)
def outs (A : Module) (q : FnId) (e : Term) : Term := outTerm A q (P.sub q) (reTerm (P.hear q) e)

end Plan

def fixed : Option Opnd → Option Opnd
  | some (.int z t) => some (.int z t)
  | _ => none

def Fact.out (φ : Fact) : Option Opnd := if φ.e then fixed φ.v else φ.o

def Fact.le (a b : Fact) : Bool := (!a.e || b.e) && (a.v == none || a.v == b.v) && (a.e || a.o == none || a.o == b.out)

def Fact.past (φ : Fact) (word : Bool) : Fact := ⟨φ.e, if word then fixed φ.v else none, if word then φ.o else none⟩

def Fact.put (φ : Fact) (k : Opnd) : Fact := ⟨if φ.e then φ.v == some k else (fixed (some k)).isSome && φ.o == some k, some k, φ.out⟩

def Plan.call? (P : Plan) (i : Inst) : Option Opnd :=
  match i.args with
  | [k] => if i.op = .call P.site ∧ i.res = none ∧ i.ty = none then some k else none
  | _ => none

theorem call_spec {P : Plan} {i : Inst} {k : Opnd} (h : P.call? i = some k) : SiteCall P.site i k := by
  unfold Plan.call? at h
  split at h
  · rename_i e
    split at h
    · rename_i c; cases h; exact ⟨c.1, c.2.1, c.2.2, e⟩
    · cases h
  · cases h

def Plan.gets (P : Plan) (T : Types) (q : FnId) (i : Inst) (φ : Fact) : Bool :=
  match P.get, i.args, i.res, φ.v with
  | some (g, gt), [], some r, some (.int z t) => i.op == .call g && P.sub q r == .int z t && keeps T gt.ty (writes P.shape T (litOf T z t)) (litOf T z t)
  | _, _, _, _ => false

def wordly (T : Types) (t : Ty) : Bool := match T.key t with | .int _ .w32 => decide ((T.lay t).size = 4) | _ => false

def Plan.peeks (P : Plan) (T : Types) (q : FnId) (i : Inst) (φ : Fact) : Bool :=
  i.op == .load && match i.args, i.res, φ.v with
  | [.val a], some r, some (.int z t) => P.sub q r == .int z t && (match P.spot q a with | some o => P.shape.off T == some o | none => false) &&
      wordly T (i.ty.getD 0) && keeps T (i.ty.getD 0) (writes P.shape T (litOf T z t)) (litOf T z t)
  | _, _, _ => false

def Plan.fades (P : Plan) (q : FnId) (i : Inst) : Bool := fading i.op && match i.res with | some r => lost (P.sub q r) | none => false

def Plan.solo (P : Plan) (T : Types) (q : FnId) (i : Inst) (φ : Fact) : Option Fact :=
  if P.gets T q i φ || P.peeks T q i φ then some φ else if P.fades q i then some (φ.past true) else none

def Plan.isGet (P : Plan) (i : Inst) : Bool := match P.get with | some (g, _) => i.op == .call g | none => false

def plainOp : Op → Bool | .cast _ | .addrField _ | .total _ => true | _ => false

def Plan.strong (P : Plan) (q : FnId) (i : Inst) : Bool :=
  P.isFree q || (!plainOp i.op && i.args.any fun a => match a with | .val v => (P.named q).contains v | _ => false)

def Plan.keeps (P : Plan) (q : FnId) (i : Inst) : Bool := !P.strong q i || decide (i.op = .load)

def Plan.into (P : Plan) (A : Module) (g : FnId) (φ : Fact) : Option Fact :=
  if P.isQuiet g then some (φ.past true) else
    if (A.body? g).isNone then (if φ.e then some ⟨true, none, none⟩ else none) else if P.needs g && !φ.e then none else some ⟨P.gives φ.e g, if P.isStill g then fixed φ.v else none, if P.isStill g then φ.out else none⟩

def Plan.hook (P : Plan) (A : Module) (φ : Fact) : Option Fact :=
  match A.tab.init with
  | some g => (P.into A g φ).map fun ψ => if P.isQuiet g then ⟨ψ.e && φ.e, ψ.v, ψ.o⟩ else ⟨ψ.e && φ.e, none, none⟩
  | none => some (φ.past true)

def Plan.rule (P : Plan) (A : Module) (q : FnId) (i : Inst) (φ : Fact) : Option Fact :=
  if P.strong q i then
    if φ.e then match i.op with
      | .call g => if g = P.site then none else some ⟨P.isQuiet g || P.gives true g, none, none⟩
      | .callInd | .callOnStack => some ⟨P.all, none, none⟩
      | .cpuInit => none
      | _ => some ⟨true, none, none⟩
    else none
  else match i.op with
    | .call g => if g = P.site then none else P.into A g φ
    | .cpuInit => P.hook A φ
    | .callInd | .callOnStack => if φ.e then some ⟨P.all, none, none⟩ else none
    | _ => some (φ.past true)

def Plan.ready (P : Plan) (q : FnId) (lb : List Inst) (φ : Fact) : Option (List Inst) :=
  match lb with
  | j :: lb => match P.call? j with
    | some k => if φ.v.map (reOp (P.sub q)) = some k ∧ lost k = false then some lb else none
    | none => none
  | [] => none

theorem ready_spec {P : Plan} {q : FnId} {lb l : List Inst} {φ : Fact} (h : P.ready q lb φ = some l) :
    ∃ j k k0, lb = j :: l ∧ P.call? j = some k ∧ φ.v = some k0 ∧ reOp (P.sub q) k0 = k ∧ lost k = false := by
  cases lb with
  | nil => cases h
  | cons j lb =>
    unfold Plan.ready at h
    dsimp only at h
    split at h
    · rename_i k hk
      split at h
      · rename_i e; cases h; obtain ⟨k0, e1, e2⟩ := Option.map_eq_some_iff.mp e.1; exact ⟨j, k, k0, rfl, hk, e1, e2, e.2⟩
      · cases h
    · cases h

def Plan.flow (P : Plan) (A : Module) (q : FnId) : Nat → Bool → List Inst → List Inst → Fact → Option Fact
  | 0, _, _, _, _ => none
  | n + 1, o, la, lb, φ => match P.ready q lb φ with
    | some lb => P.flow A q n false la lb ⟨true, φ.v, none⟩
    | none => match la with
      | i :: la => match P.call? i with
        | some k => P.flow A q n false la lb (φ.put k)
        | none => match P.solo A.tab.types q i φ with
          | some ψ => P.flow A q n false la lb ψ
          | none => match lb with
            | [] => none
            | j :: lb => if (P.call? j = none ∧ reInst (P.sub q) (heard (P.hear q) i) j = true) ∧ (i.op = .slot → o = true) then match P.rule A q i φ with
                | some ψ => P.flow A q n o la lb ψ
                | none => none
              else none
      | [] => if lb.isEmpty then some φ else none

def Plan.leaves (P : Plan) (c : Bool) (q : FnId) (e : Term) (φ : Fact) : Bool :=
  (!P.isFree q || φ.e) && (goals e).all (fun t => (P.fact c q t.blk).le (φ.past (!P.isFree q))) &&
    (match e with | .ret _ => !P.gives c q || φ.e | _ => true)

def Plan.blockOk (P : Plan) (A B : Module) (c : Bool) (q : FnId) (k : Bid) (a b : Block) : Bool :=
  reParams (P.sub q) a.params b.params && reaches B q (P.outs A q a.term) b.term && (reTerm (P.hear q) a.term).uses.all (fun v => !lost (P.sub q v)) && decide (slotLays A.tab.types a = slotLays A.tab.types b) &&
    (k != 0 || a.params.all fun p => !lost (P.sub q p.1)) &&
    match P.flow A q (a.insts.size + b.insts.size + 1) true a.insts.toList b.insts.toList (P.fact c q k) with
    | some ψ => P.leaves c q (reTerm (P.hear q) a.term) ψ
    | none => false

def sited (P : Plan) (M : Module) (q : FnId) : Bool :=
  ((M.body? q).getD #[]).toList.any fun b => b.insts.toList.any fun i => (P.call? i).isSome || P.isGet i

def Plan.placed (P : Plan) (T : Types) (q : FnId) (i : Inst) : Bool :=
  match i.res with
  | none => true
  | some r => match P.spot q r with
    | none => true
    | some o => (i.op == .threadBlock && i.args == [] && i.ty == P.shape.first.ty && i.tys == P.shape.first.tys && o == 0) ||
      match i.args with
      | .val a :: _ => (match P.spot q a, hop T i with | some b, some d => o == b + d | _, _ => false)
      | _ => false

def spanOf (T : Types) (i : Inst) : Nat :=
  match i.op with
  | .load => (T.lay (i.ty.getD 0)).size
  | .store | .storeStream => (T.lay (T.pointee ((i.tys.getD 0 none).getD 0))).size
  | .copyBytes | .fillBytes => 1000000
  | _ => 0

def laps (w a : Word) (n : Nat) : Bool := decide ((w - a).toNat < n) || decide ((a - w).toNat < 4)

def Plan.owned (P : Plan) (T : Types) (q : FnId) (i : Inst) : Bool :=
  spanOf T i == 0 || P.strong q i || i.args.all fun a => match a with
    | .val v => match P.spot q v, P.shape.off T with
      | some o, some w => !laps w o (spanOf T i)
      | _, _ => true
    | _ => true

def Plan.spotsOk (P : Plan) (A : Module) (q : FnId) : Bool :=
  match P.spots.getD q none with
  | none => true
  | some _ => sited P A q && ((A.body? q).getD #[]).all fun b => b.params.all (fun p => (P.spot q p.1).isNone) && b.insts.all fun i => P.placed A.tab.types q i && P.owned A.tab.types q i

def Plan.echoGoal (P : Plan) (A : Module) (q : FnId) (k : Bid) (t : Target) : Bool :=
  match A.block? q t.blk with
  | none => true
  | some e => (P.near q t.blk).all fun p => match P.echo q p with
    | none => true
    | some r => (e.params.zip t.args).all (fun z => z.1.1 != r && (z.1.1 != p || z.2 == .val r)) && (decide (p ∈ P.near q k) || (e.params.zip t.args).any fun z => z.1.1 == p)

def Plan.apartFrom (P : Plan) (q : FnId) (k : Bid) (d : Option Vid) : Bool :=
  match d with
  | none => true
  | some s => (P.near q k).all fun p => match P.echo q p with | none => true | some r => p != s && r != s

def Plan.heardIn (P : Plan) (q : FnId) (k : Bid) (v : Vid) : Bool := (P.echo q v).isNone || decide (v ∈ P.near q k)

def Plan.echoBlock (P : Plan) (A : Module) (q : FnId) (k : Bid) (b : Block) : Bool :=
  b.insts.all (fun i => P.apartFrom q k i.res && i.args.all fun a => match a with | .val v => P.heardIn q k v | _ => true) &&
    b.term.uses.all (P.heardIn q k) && (goals b.term).all (P.echoGoal A q k)

def Plan.echoesOk (P : Plan) (A : Module) (q : FnId) : Bool :=
  match P.echoes.getD q none with
  | none => true
  | some _ => (P.near q 0).isEmpty && (List.range ((A.body? q).getD #[]).size).all fun k => match A.block? q k with | some b => P.echoBlock A q k b | none => true

def Plan.calm (P : Plan) (i : Inst) : Bool :=
  match i.op with
  | .call g => P.isQuiet g && g != P.site
  | .callInd | .callOnStack | .cpuInit => false
  | _ => true

def Plan.mild (P : Plan) (q : FnId) (i : Inst) : Bool :=
  P.keeps q i && (P.call? i).isNone && match i.op with
  | .call g => P.isQuiet g || P.isStill g
  | .callInd | .callOnStack | .cpuInit => false
  | _ => true

def Plan.stillOk (P : Plan) (q : FnId) (x y : Array Block) : Bool :=
  !P.isFree q && (x.all fun b => b.insts.all (P.mild q)) && y.all fun b => b.insts.all fun i => (P.call? i).isNone

def Plan.injOk (P : Plan) (q : FnId) : Bool :=
  let ss := P.subs.getD q #[]
  let bs := P.backs.getD q #[]
  (List.range ss.size).all fun v => match ss.getD v (.val v) with | .val r => decide (r < ss.size) && bs[r]? == some v | _ => true

def Plan.modeOk (P : Plan) (A B : Module) (c : Bool) (q : FnId) (x y : Array Block) : Bool :=
  (P.fact c q 0).le ⟨c, none, none⟩ && (List.range x.size).all fun k => match x[k]?, y[k]? with | some a, some b => P.blockOk A B c q k a b | _, _ => false

def Plan.fnOk (P : Plan) (A B : Module) (q : FnId) : Bool :=
  decide (A.head? q = B.head? q) &&
  match A.body? q, B.body? q with
  | none, none => !P.isQuiet q && !P.isStill q
  | some x, some y =>
    if P.isQuiet q then decide (x = y) && !P.isFree q && decide (P.named q = []) && x.all fun b => b.insts.all P.calm
    else decide (x.size ≤ y.size ∧ (x.size = 0 → y.size = 0)) && P.injOk q && (sited P A q || !sited P B q) && (!P.all || !P.isOpen q || P.gives true q) && (!P.isStill q || P.stillOk q x y) &&
      P.modeOk A B true q x y && (P.needs q || P.modeOk A B false q x y)
  | _, _ => false

structure Plan.Ok (P : Plan) (A B : Module) : Prop where
  tab : A.tab = B.tab
  siteA : P.shape.Good A P.site
  siteB : P.shape.Good B P.site
  get : ∀ g gt, P.get = some (g, gt) → gt.Good A g
  main : ∀ q, A.tab.main = some q → P.isOpen q = true
  fns : ∀ q, P.fnOk A B q = true
  spots : ∀ q, P.spotsOk A q = true
  echoes : ∀ q, P.echoesOk A q = true

variable {P : Plan} {A B : Module}

theorem Plan.Ok.head (H : P.Ok A B) (q : FnId) : A.head? q = B.head? q := by
  have := H.fns q
  simp only [Plan.fnOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

structure Pairs (P : Plan) (A B : Module) (q : FnId) (x y : Array Block) : Prop where
  size : x.size ≤ y.size ∧ (x.size = 0 → y.size = 0)
  inj : P.injOk q = true
  sites : sited P B q = true → sited P A q = true
  all : P.all = true → P.isOpen q = true → P.gives true q = true
  still : P.isStill q = true → P.stillOk q x y = true
  door : ∀ c, (P.needs q = true → c = true) → (P.fact c q 0).le ⟨c, none, none⟩ = true
  block : ∀ k a, x[k]? = some a → ∃ b, y[k]? = some b ∧ ∀ c, (P.needs q = true → c = true) → P.blockOk A B c q k a b = true

theorem modeOk_spec {c : Bool} {q : FnId} {x y : Array Block} (h : P.modeOk A B c q x y = true) : (P.fact c q 0).le ⟨c, none, none⟩ = true ∧
    ∀ k a, x[k]? = some a → ∃ b, y[k]? = some b ∧ P.blockOk A B c q k a b = true := by
  simp only [Plan.modeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun k a ha => ?_⟩
  have := h.2 k (Array.getElem?_eq_some_iff.mp ha).1
  rw [ha] at this
  split at this
  · rename_i a' b e1 e2; cases e1; exact ⟨b, e2, this⟩
  · cases this

theorem Plan.Ok.cases (H : P.Ok A B) (q : FnId) : (A.body? q = none ∧ B.body? q = none ∧ P.isQuiet q = false ∧ P.isStill q = false) ∨ ∃ x y, A.body? q = some x ∧ B.body? q = some y ∧
    ((P.isQuiet q = true ∧ x = y ∧ P.isFree q = false ∧ P.named q = [] ∧ ∀ (k : Nat) (b : Block), x[k]? = some b → ∀ i ∈ b.insts, P.calm i = true) ∨
      (P.isQuiet q = false ∧ Pairs P A B q x y)) := by
  have := H.fns q
  simp only [Plan.fnOk, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨_, h⟩ := this
  split at h
  · rename_i h1 h2; exact .inl ⟨h1, h2, by simpa using h⟩
  · rename_i x y h1 h2
    refine .inr ⟨x, y, h1, h2, ?_⟩
    split at h
    · rename_i hq
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.all_eq_true_iff_forall_mem] at h
      exact .inl ⟨hq, h.1.1.1, h.1.1.2, h.1.2, fun k b hb i hi => h.2 b (Array.mem_of_getElem? hb) i hi⟩
    · rename_i hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h9⟩, h7⟩, h8⟩ := h
      have modes : ∀ c, (P.needs q = true → c = true) → P.modeOk A B c q x y = true := fun c hc => by
        cases c with
        | true => exact h7
        | false =>
          cases hn : P.needs q with
          | true => cases hc hn
          | false => simpa [hn] using h8
      refine .inr ⟨by simpa using hq, h3, h4, fun e => by simpa [e] using h5, fun e e' => by simpa [e, e'] using h6, fun e => by simpa [e] using h9, fun c hc => (modeOk_spec (modes c hc)).1, fun k a ha => ?_⟩
      obtain ⟨b, hb, _⟩ := (modeOk_spec h7).2 k a ha
      refine ⟨b, hb, fun c hc => ?_⟩
      obtain ⟨b', hb', ok⟩ := (modeOk_spec (modes c hc)).2 k a ha
      rw [hb] at hb'; cases hb'; exact ok
  · cases h

theorem blockOk_spec {c : Bool} {q : FnId} {k : Bid} {a b : Block} (h : P.blockOk A B c q k a b = true) : reParams (P.sub q) a.params b.params = true ∧ reaches B q (P.outs A q a.term) b.term = true ∧
    slotLays A.tab.types a = slotLays A.tab.types b ∧ (∀ v ∈ (reTerm (P.hear q) a.term).uses, lost (P.sub q v) = false) ∧ (k = 0 → ∀ p ∈ a.params, lost (P.sub q p.1) = false) ∧ ∃ N ψ, P.flow A q N true a.insts.toList b.insts.toList (P.fact c q k) = some ψ ∧ P.leaves c q (reTerm (P.hear q) a.term) ψ = true := by
  simp only [Plan.blockOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, h3⟩, h6⟩, h4⟩ := h
  split at h4
  · rename_i ψ e
    exact ⟨h1, h2, h3, fun v hv => by simpa using List.all_eq_true.mp h5 v hv, fun hk p hp => by subst hk; simp at h6; exact h6 p.1 p.2 hp, _, ψ, e, h4⟩
  · cases h4

theorem sub_quiet {q : FnId} (h : P.isQuiet q = true) : P.sub q = .val := by funext v; unfold Plan.sub; rw [h]; rfl

theorem reOp_id (o : Opnd) : reOp .val o = o := by cases o <;> rfl

theorem reOps_id (l : List Opnd) : l.map (reOp .val) = l := by
  have : reOp .val = id := funext reOp_id
  rw [this, List.map_id]

theorem reTarget_id (t : Target) : reTarget .val t = t := by unfold reTarget; rw [reOps_id]

theorem reTerm_id (e : Term) : reTerm .val e = e := by
  cases e with
  | br t => simp only [reTerm, reTarget_id]
  | cbr c t f => simp only [reTerm, reTarget_id, reOp_id]
  | switch c cs d =>
    simp only [reTerm, reTarget_id, reOp_id, Term.switch.injEq, true_and, and_true]
    have : (fun p : Int × Target => (p.1, p.2)) = id := rfl
    rw [this, List.map_id]
  | ret o => cases o <;> simp [reTerm, reOp_id]
  | unreachable => rfl

theorem reParams_id : ∀ ps : List (Vid × Ty), reParams .val ps ps = true
  | [] => rfl
  | p :: ps => by simp [reParams, reParams_id ps, lost]

theorem hear_quiet {q : FnId} (h : P.isQuiet q = true) : P.hear q = .val := by funext v; unfold Plan.hear; rw [h]; rfl

theorem outTarget_id {M : Module} {q : FnId} (t : Target) : outTarget M q .val t = t := by
  unfold outTarget
  split
  · rw [drops_all fun _ _ => rfl, reOps_id]
  · exact reTarget_id t

theorem outTerm_id {M : Module} {q : FnId} (e : Term) : outTerm M q .val e = e := by
  cases e with
  | br t => simp only [outTerm, outTarget_id]
  | cbr c t f => simp only [outTerm, outTarget_id, reOp_id]
  | switch c cs d =>
    simp only [outTerm, outTarget_id, reOp_id, Term.switch.injEq, true_and, and_true]
    exact List.map_id' cs
  | ret o => cases o <;> simp [outTerm, reOp_id]
  | unreachable => rfl

theorem heard_id (i : Inst) : heard .val i = i := by unfold heard; rw [reOps_id]

theorem outs_quiet {q : FnId} (h : P.isQuiet q = true) (e : Term) : P.outs A q e = e := by unfold Plan.outs; rw [sub_quiet h, hear_quiet h, reTerm_id, outTerm_id]

theorem ReInst.id (i : Inst) : ReInst .val i i := by
  refine ⟨rfl, rfl, rfl, rfl, (reOps_id _).symm, ?_, fun _ _ => rfl⟩
  cases i.res with
  | none => exact .none
  | some r => exact .some rfl

theorem sub_inj {q : FnId} (h : P.injOk q = true) : Inj (P.sub q) := by
  intro u r v hu hr
  unfold Plan.sub at hu hr
  cases hq : P.isQuiet q with
  | true => rw [hq] at hu hr; cases hu; cases hr; rfl
  | false =>
    rw [hq] at hu hr
    simp only [Bool.false_eq_true, ite_false] at hu hr
    simp only [Plan.injOk, List.all_eq_true, List.mem_range] at h
    have one : ∀ {u v}, (P.subs.getD q #[]).getD u (.val u) = .val v → (u < (P.subs.getD q #[]).size ∧ v < (P.subs.getD q #[]).size ∧ (P.backs.getD q #[])[v]? = some u) ∨
        ((P.subs.getD q #[]).size ≤ u ∧ u = v) := by
      intro u v hu
      by_cases hs : u < (P.subs.getD q #[]).size
      · have := h u hs
        rw [hu] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        exact .inl ⟨hs, this⟩
      · refine .inr ⟨by omega, ?_⟩
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hu
        cases hu; rfl
    rcases one hu with ⟨a, b, c⟩ | ⟨a, b⟩ <;> rcases one hr with ⟨d, e, f⟩ | ⟨d, e⟩
    · exact Option.some.inj (c.symm.trans f)
    · subst e; exact absurd d (Nat.not_le_of_lt b)
    · subst b; exact absurd a (Nat.not_le_of_lt e)
    · exact b.trans e.symm

theorem inj_val : Inj .val := fun u r v h k => by cases h; cases k; rfl

theorem Plan.Ok.inj (H : P.Ok A B) {q : FnId} (h : (A.body? q).isSome = true) : Inj (P.sub q) := by
  rcases H.cases q with ⟨z, _⟩ | ⟨_, _, _, _, ⟨z, _⟩ | ⟨_, p⟩⟩
  · rw [z] at h; cases h
  · rw [sub_quiet z]; exact inj_val
  · exact sub_inj p.inj

theorem Plan.Ok.peers (H : P.Ok A B) : Peers A B P.sub where
  tab := H.tab
  head := H.head
  body q := by
    rcases H.cases q with ⟨h1, h2, _⟩ | ⟨x, y, h1, h2, _⟩ <;> rw [h1, h2]
    rfl
  inj q h := H.inj h
  block q k a h := by
    unfold Module.block? at h ⊢
    rcases H.cases q with ⟨h1, h2, _⟩ | ⟨x, y, h1, h2, ⟨hq, rfl, _⟩ | ⟨_, p⟩⟩
    · rw [h1] at h; cases h
    · rw [h1] at h; rw [h2]
      exact ⟨a, h, by rw [sub_quiet hq]; exact reParams_id _, fun _ => ⟨rfl, fun _ _ => by rw [sub_quiet hq]; rfl⟩⟩
    · rw [h1] at h; rw [h2]
      obtain ⟨b, hb, ok⟩ := p.block k a h
      obtain ⟨e1, _, e3, _, e5, _⟩ := blockOk_spec (ok true fun _ => rfl)
      exact ⟨b, hb, e1, fun hk => ⟨e3, e5 hk⟩⟩

theorem Plan.Ok.told (H : P.Ok A B) {q : FnId} {k : Bid} {a : Block} (h : A.block? q k = some a) : ∀ v ∈ (reTerm (P.hear q) a.term).uses, lost (P.sub q v) = false := by
  unfold Module.block? at h
  rcases H.cases q with ⟨h1, h2, _⟩ | ⟨x, y, h1, h2, ⟨hq, rfl, _⟩ | ⟨_, p⟩⟩
  · rw [h1] at h; cases h
  · intro v _; rw [sub_quiet hq]; rfl
  · rw [h1] at h
    obtain ⟨b, hb, ok⟩ := p.block k a h
    obtain ⟨_, _, _, e4, _⟩ := blockOk_spec (ok true fun _ => rfl)
    exact e4

structure Lined (P : Plan) (A B : Module) (F : Fixed) (c : Bool) (N : Nat) (f g : Frame) (φ : Fact) (la lb : List Inst) : Prop where
  loud : P.isQuiet f.fn = false
  same : Same F A.tab (P.sub f.fn) f g
  lines : ∃ a b o ψ, A.block? f.fn f.blk = some a ∧ B.block? f.fn f.blk = some b ∧ a.insts.toList.drop f.pos = la ∧ b.insts.toList.drop g.pos = lb ∧
    (o = true → f.pos = g.pos) ∧ reaches B f.fn (P.outs A f.fn a.term) b.term = true ∧ P.flow A f.fn N o la lb φ = some ψ ∧ P.leaves c f.fn (reTerm (P.hear f.fn) a.term) ψ = true

def Within (cs ds : Cells) : Prop := ∀ i < 4, ∀ b, cs[i]? = some (some b) → ds[i]? = some (some b)

theorem held_less {w : Word} {n m : Mem} (h : n.Less m) : Within (held w n) (held w m) := by
  intro i hi b e
  rw [held_at hi] at e ⊢
  rw [h.1 _ _ (Option.some.inj e)]

def seen (w : Word) (n m : Mem) : Cells × Cells := (held w n, held w m)

def Ext (κ κ' : Cells × Cells) : Prop := κ'.1 = κ.1 ∧ Within κ.2 κ'.2

theorem Ext.refl (κ : Cells × Cells) : Ext κ κ := ⟨rfl, fun _ _ _ => id⟩

theorem Ext.trans {a b c : Cells × Cells} (h : Ext a b) (k : Ext b c) : Ext a c := ⟨k.1.trans h.1, fun i hi x e => k.2 i hi x (h.2 i hi x e)⟩

def Tells (P : Plan) (A : Module) (hd : Head) (r : Fact) (κ : Cells × Cells) : Prop :=
  (∀ z t, r.v = some (.int z t) → κ.1 = writes P.shape A.tab.types (litOf A.tab.types z t) ∧ hd.fits A.tab.types [litOf A.tab.types z t] none = true) ∧
    (r.e = false → ∀ z t, r.o = some (.int z t) → Within (writes P.shape A.tab.types (litOf A.tab.types z t)) κ.2)

def Toward (P : Plan) : List Frame → Dest → Dest → Prop
  | [], _, _ => True
  | f :: _, d, d' => Dests (P.sub f.fn) d d'

inductive Under (P : Plan) (A B : Module) (hd : Head) (F : Fixed) : Fact → Cells × Cells → List Frame → List Frame → Prop
  | nil {φ : Fact} {κ : Cells × Cells} : Under P A B hd F φ κ [] []
  | loud {φ0 φ r : Fact} {κ : Cells × Cells} {f g : Frame} {fs gs : List Frame} {c : Bool} {N : Nat} {la lb : List Inst} : φ0.le φ = true → (P.needs f.fn = true → c = true) →
      Lined P A B F c N f g φ0 la lb → Toward P fs f.dest g.dest → (r.e = true → P.gives c f.fn = true) → fixed r.v = r.v →
      (∀ κ', (P.isStill f.fn = true → Ext κ κ') → Tells P A hd r κ') → (∀ κ', (P.isStill f.fn = true → Ext κ κ') → Under P A B hd F r κ' fs gs) →
      Under P A B hd F φ κ (f :: fs) (g :: gs)
  | quiet {φ : Fact} {κ : Cells × Cells} {f g : Frame} {fs gs : List Frame} : P.isQuiet f.fn = true → Same F A.tab .val f g → f.pos = g.pos → fixed φ.v = φ.v →
      Toward P fs f.dest g.dest → Under P A B hd F φ κ fs gs → Under P A B hd F φ κ (f :: fs) (g :: gs)

theorem Under.empty {F : Fixed} {φ : Fact} {κ : Cells × Cells} {hd : Head} {fs gs : List Frame} (h : Under P A B hd F φ κ fs gs) : fs = [] ↔ gs = [] := by cases h <;> simp

theorem Under.ext {F : Fixed} {hd : Head} {φ : Fact} {κ : Cells × Cells} {fs gs : List Frame} (h : Under P A B hd F φ κ fs gs) : ∀ {κ' : Cells × Cells}, Ext κ κ' → Under P A B hd F φ κ' fs gs := by
  induction h with
  | nil => exact fun _ => .nil
  | loud h1 h2 h3 h4 h5 h6 h7 h8 => exact fun x => .loud h1 h2 h3 h4 h5 h6 (fun κ' e => h7 κ' fun s => x.trans (e s)) (fun κ' e => h8 κ' fun s => x.trans (e s))
  | quiet h1 h2 h3 h4 h5 _ ih => exact fun x => .quiet h1 h2 h3 h4 h5 (ih x)

theorem fixed_spec {v : Option Opnd} {k : Opnd} (h : fixed v = some k) : v = some k ∧ ∃ z t, k = .int z t := by
  unfold fixed at h
  split at h
  · cases h; exact ⟨rfl, _, _, rfl⟩
  · cases h

theorem Fact.le_iff {a b : Fact} : a.le b = true ↔ (a.e = true → b.e = true) ∧ (∀ k, a.v = some k → b.v = some k) ∧ (a.e = false → ∀ k, a.o = some k → b.out = some k) := by
  obtain ⟨ae, av, ao⟩ := a
  simp only [Fact.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun e => h1.resolve_left (by simp [e]), fun k e => ?_, fun e k e' => ?_⟩
    · rcases h2 with h2 | h2
      · rw [h2] at e; cases e
      · exact h2.symm.trans e
    · rcases h3 with (h3 | h3) | h3
      · rw [h3] at e; cases e
      · rw [h3] at e'; cases e'
      · exact h3.symm.trans e'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases ae
      · exact .inl rfl
      · exact .inr (h1 rfl)
    · cases av with
      | none => exact .inl rfl
      | some k => exact .inr (h2 k rfl).symm
    · cases ae
      · cases ao with
        | none => exact .inl (.inr rfl)
        | some k => exact .inr (h3 rfl k rfl).symm
      · exact .inl (.inl rfl)

theorem Fact.le_trans {a b c : Fact} (h : a.le b = true) (k : b.le c = true) : a.le c = true := by
  rw [Fact.le_iff] at *
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := k
  refine ⟨fun e => k1 (h1 e), fun x e => k2 x (h2 x e), fun e x e' => ?_⟩
  have := h3 e x e'
  unfold Fact.out at this
  cases hb : b.e with
  | false => rw [hb] at this; exact k3 hb x this
  | true =>
    rw [hb, ite_eq_left rfl] at this
    obtain ⟨g1, z, t, rfl⟩ := fixed_spec this
    unfold Fact.out
    rw [k1 hb, ite_eq_left rfl, k2 _ g1]; rfl

theorem Fact.le_refl (a : Fact) : a.le a = true := by
  rw [Fact.le_iff]
  exact ⟨id, fun _ => id, fun e k h => by unfold Fact.out; rw [e]; exact h⟩

theorem drop_cons {l : List Inst} {p : Nat} {x : Inst} {xs : List Inst} (h : l.drop p = x :: xs) : l[p]? = some x ∧ l.drop (p + 1) = xs := by
  have h1 : (l.drop p)[0]? = some x := by rw [h]; rfl
  rw [List.getElem?_drop, Nat.add_zero] at h1
  refine ⟨h1, ?_⟩
  rw [← List.drop_drop, h]; rfl

theorem drop_nil {l : List Inst} {p : Nat} (h : l.drop p = []) : l[p]? = none := by
  rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.mp h

theorem code_of {M : Module} {f : Frame} {a : Block} (h : M.block? f.fn f.blk = some a) : M.code f = some (match a.insts.toList[f.pos]? with | some i => .inl i | none => .inr a.term) := by
  unfold Module.code
  rw [h, Array.getElem?_toList]; rfl

structure Holds (P : Plan) (A : Module) (hd : Head) (w : Word) (F : Fixed) (φ : Fact) (env : Env) (n m : Mem) : Prop where
  off : Off w n m
  less : φ.e = true → n.Less m
  word : ∀ k, φ.v = some k → held w n = writes P.shape A.tab.types (opnd F A.tab env k) ∧ hd.fits A.tab.types [opnd F A.tab env k] none = true ∧
    ∀ v, k = .val v → (env[v]?).isSome = true
  out : φ.e = false → ∀ z t, φ.o = some (.int z t) → Within (writes P.shape A.tab.types (litOf A.tab.types z t)) (held w m)

variable {hd : Head} {w : Word} {F : Fixed} {n m : Mem} {φ ψ : Fact} {e e' : Env}

theorem Tells.holds {r : Fact} (h : Tells P A hd r (seen w n m)) (off : Off w n m) (less : r.e = true → n.Less m) (hv : fixed r.v = r.v) : Holds P A hd w F r e n m := by
  refine ⟨off, less, fun k hk => ?_, h.2⟩
  obtain ⟨_, z, t, rfl⟩ := fixed_spec (hv.trans hk)
  obtain ⟨h1, h2⟩ := h.1 z t hk
  exact ⟨by rw [opnd_int]; exact h1, by rw [opnd_int]; exact h2, fun v e => by cases e⟩

theorem Holds.outs (h : Holds P A hd w F φ e n m) {z : Int} {t : Option Ty} (k : φ.out = some (.int z t)) :
    Within (writes P.shape A.tab.types (litOf A.tab.types z t)) (held w m) := by
  unfold Fact.out at k
  cases he : φ.e with
  | false => rw [he] at k; exact h.out he z t k
  | true =>
    rw [he, ite_eq_left rfl] at k
    have := (h.word _ (fixed_spec k).1).1
    rw [opnd_int] at this
    rw [← this]; exact held_less (h.less he)

theorem Holds.weak (h : Holds P A hd w F φ e n m) (k : ψ.le φ = true) : Holds P A hd w F ψ e n m := by
  obtain ⟨k1, k2, k3⟩ := Fact.le_iff.mp k
  exact ⟨h.off, fun he => h.less (k1 he), fun x hx => h.word x (k2 x hx), fun he z t hx => h.outs (k3 he _ hx)⟩

theorem Holds.env (h : Holds P A hd w F φ e n m) (k : fixed φ.v = φ.v) : Holds P A hd w F φ e' n m := by
  refine ⟨h.off, h.less, fun x hx => ?_, h.out⟩
  obtain ⟨_, z, t, rfl⟩ := fixed_spec (k.trans hx)
  obtain ⟨h1, h2, _⟩ := h.word _ hx
  exact ⟨h1, h2, fun v e => by cases e⟩

theorem fixed_fixed (v : Option Opnd) : fixed (fixed v) = fixed v := by
  cases v with
  | none => rfl
  | some k => cases k <;> rfl

theorem Plan.Ok.still (H : P.Ok A B) {q : FnId} (h : P.isStill q = true) (hq : P.isQuiet q = false) : ∃ x y, A.body? q = some x ∧ B.body? q = some y ∧ P.isFree q = false ∧
    (∀ (k : Nat) (b : Block), x[k]? = some b → ∀ i ∈ b.insts, P.mild q i = true) ∧ ∀ (k : Nat) (b : Block), y[k]? = some b → ∀ i ∈ b.insts, P.call? i = none := by
  rcases H.cases q with ⟨_, _, _, z⟩ | ⟨x, y, h1, h2, ⟨z, _⟩ | ⟨_, p⟩⟩
  · rw [h] at z; cases z
  · rw [hq] at z; cases z
  · have := p.still h
    simp only [Plan.stillOk, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true_iff_forall_mem, Option.isNone_iff_eq_none] at this
    exact ⟨x, y, h1, h2, this.1.1, fun k b hb => this.1.2 b (Array.mem_of_getElem? hb), fun k b hb => this.2 b (Array.mem_of_getElem? hb)⟩

def Plan.isSoft (P : Plan) (q : FnId) : Bool := P.isQuiet q || P.isStill q

theorem mild_calls {F : Fixed} {T : Tables} {q g : FnId} {i : Inst} (h : P.mild q i = true) (hc : Calls F T i g) : P.isSoft g = true := by
  unfold Plan.mild at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  cases hc with
  | named e => rw [e] at h; exact h
  | init e _ => rw [e] at h; cases h
  | other e _ => rcases e with e | e <;> rw [e] at h <;> cases h

theorem mild_keeps {q : FnId} {i : Inst} (h : P.mild q i = true) : P.keeps q i = true ∧ P.call? i = none := by
  unfold Plan.mild at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1

theorem Plan.Ok.soft (H : P.Ok A B) {q : FnId} (h : P.isSoft q = true) : (A.body? q).isSome = true := by
  rcases H.cases q with ⟨_, _, z, k⟩ | ⟨_, _, z, _⟩
  · unfold Plan.isSoft at h; rw [z, k] at h; cases h
  · rw [z]; rfl

end Ir.Opt.Word
