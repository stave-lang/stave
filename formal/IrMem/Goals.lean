import IrMem.Room
import IrMem.Cases
import IrWf.Pair
set_option autoImplicit false

namespace Ir.Opt

def Present (q : FnId) (k : Nat) (Z : Starts) (W : World) (A : Module) : Prop :=
  ∀ s, Elide.From (Elide.atDoor Z A) W A s → ∀ f ∈ s.frames, f.fn = q → ∀ b, A.block? q 0 = some b → ∀ p, b.params[k]? = some p → ∀ w u,
    A.tab.types.key p.2 = .ref w u → A.tab.types.wide u = false → s.mem.reach (f.env.val p.1).word (A.tab.types.lay u).size false = none

def present (q : FnId) (k : Nat) : Assumption := ⟨"Present", Present q k⟩

def lastName (h : Head) : String := (h.path.splitOn ".").getLast?.getD ""

def guarded (A : Module) (q : FnId) (k : Nat) : Bool :=
  match A.fn? q, A.block? q 0 with
  | some x, some b => match b.params[k]? with
    | some p => (match A.tab.types.key p.2 with | .ref _ _ => true | _ => false) && lastName x.head != "drop_glue" &&
        !"runtime.alloc.".isPrefixOf x.head.path && !x.head.gargs.contains (.ty p.2) &&
        !(k + 1 == b.params.length && ((lastName x.head).isNat || Elide.taken q A))
    | none => false
  | _, _ => false

def Op.moves : Op → Bool
  | .addrField _ | .addrEnumField _ _ | .cast .exact => true
  | _ => false

def names (o : Opnd) (l : List Vid) : Bool := match o with | .val v => l.contains v | _ => false

def derived (bs : Array Block) : Nat → List Vid → List Vid
  | 0, l => l
  | n + 1, l => derived bs n (l ++ (bs.toList.flatMap fun b => b.insts.toList).filterMap fun i =>
      match i.args, i.res with
      | [a], some r => if Op.moves i.op && names a l && !l.contains r then some r else none
      | _, _ => none)

def only (l : List Vid) (i : Inst) : Bool :=
  match i.args with
  | [] => true
  | a :: as => as.all (!names · l) &&
      (!names a l || i.op == .load || i.op == .store || Op.moves i.op && i.res.any l.contains)

def reach (bs : Array Block) (r : Vid) : List Vid := derived bs 8 [r]

def isPrivate (bs : Array Block) (r : Vid) : Bool :=
  let l := reach bs r
  bs.all fun b => b.insts.all (only l) && b.term.opnds.all (!names · l)

def privates (A : Module) (q : FnId) : List Nat :=
  match A.body? q with
  | some bs => match bs[0]? with
    | some b => (List.range b.insts.size).filter fun k => match b.insts[k]? with
        | some i => i.op == .slot && i.res.any (isPrivate bs)
        | none => false
    | none => []
  | none => []

def hidden (A : Module) (f : Frame) : List Region := (privates A f.fn).filterMap (f.slots[·]?)

def leaves (A : Module) (q : FnId) (i : Inst) (k : Nat) : Bool :=
  match A.body? q with
  | some bs => match bs[0]? with
    | some b => (b.insts[k]?).all fun s => s.res.all fun r => i.args.all (!names · (reach bs r))
    | none => true
  | none => true

def mine (A : Module) (f : Frame) (i : Inst) : List Region :=
  (privates A f.fn).filterMap fun k => if leaves A f.fn i k then f.slots[k]? else none

def beneath (A : Module) (f : Frame) (fs : List Frame) (i : Inst) : List Region := fs.flatMap (hidden A) ++ mine A f i

def Asks (W : World) (A : Module) (m : Mem) (fill : Raw) (i : Inst) (as : List Val) (o : Ask) (bs : List Val) : Prop :=
  act W.toFixed A.tab m fill i.op i.ty i.tys as = .ask o bs ∨
    ∃ q st x, act W.toFixed A.tab m fill i.op i.ty i.tys as = .call q bs st ∧ A.fn? q = some x ∧ x.body = none ∧ o = .extern q

structure Blind (W : World) (A : Module) (m : Mem) (i : Inst) (as : List Val) (ps : List Region) : Prop where
  own : ∀ fill w, act W.toFixed A.tab (m.close ps) fill i.op i.ty i.tys as = .wrong w →
    ∃ v, act W.toFixed A.tab m fill i.op i.ty i.tys as = .wrong v
  outside : ∀ fill o bs, Asks W A m fill i as o bs → ∀ r seen n, W.outside o bs m r seen n →
    ∀ p ∈ ps, ∀ x, p.has x 1 = true → n.byte x = m.byte x

def Unseen (Z : Starts) (W : World) (A : Module) : Prop :=
  ∀ s, Elide.From (Elide.atDoor Z A) W A s → ∀ f fs, s.frames = f :: fs → ∀ i, A.code f = some (.inl i) → i.op ≠ .slot →
    ∀ qs, (∀ q ∈ qs, q ∈ beneath A f fs i) → Blind W A s.mem i (Duo.inputs W.toFixed A f i) qs

def unseen : Assumption := ⟨"Unseen", Unseen⟩

def Aside (W : World) (o : Ask) (bs : List Val) (m : Mem) (ps : List Region) : Prop :=
  ∀ (As : List Region) (u : Mem), (m.close ps).Less u → (∀ p ∈ ps, ∃ a ∈ As, within p a = true) → u.Ok → (∀ a ∈ As, Room 0 a u ∧ a ∉ m.live) →
    ∀ r seen u', W.outside o bs u r seen u' → ∃ n, W.outside o bs m r seen n ∧ (n.close ps).Less u' ∧ (∀ a ∈ As, Room 0 a u' ∧ a ∉ n.live) ∧
      ∀ p ∈ ps, p ∈ n.live

def Spared (Z : Starts) (W : World) (A : Module) : Prop :=
  ∀ s, Elide.From (Elide.atDoor Z A) W A s → ∀ f fs, s.frames = f :: fs → ∀ i, A.code f = some (.inl i) → ∀ c o bs k,
    step W.toFixed A c s = .ask o bs k → ∀ qs, (∀ q ∈ qs, q ∈ beneath A f fs i) → Aside W o bs s.mem qs

def spared : Assumption := ⟨"Spared", Spared⟩

structure RoomStage where
  name : String
  check : Check
  given : Module → Module → FnId → List Assumption
  inner : Module → Module → FnId → Bool
  sound : ∀ {Z : Starts} {W : World} {A B : Module}, (∀ f, ∀ a ∈ given A B f, a.says Z W A) → Fine W A → Fine W B → Pairwise check A B →
    ∀ d, RefinesIn (fun f as m => Z f as m ∧ inner A B f = false) W d [A] [most A] A B

inductive Hop | plain (s : Stage) | room (s : RoomStage)

def Hop.check : Hop → Check | .plain s => s.check | .room s => s.check
def Hop.given : Hop → Module → Module → FnId → List Assumption | .plain s => s.given | .room s => s.given
def Hop.inner : Hop → Module → Module → FnId → Bool | .plain s => s.inner | .room s => s.inner

def Linked : List Hop → List Module → Prop
  | [], [_] => True
  | s :: ss, A :: B :: Ms => Pairwise s.check A B ∧ Linked ss (B :: Ms)
  | _, _ => False

def Granted (Z : Starts) (W : World) : List Hop → List Module → Prop
  | s :: ss, A :: B :: Ms => (∀ f, ∀ a ∈ s.given A B f, a.says Z W A) ∧ Granted Z W ss (B :: Ms)
  | _, _ => True

def Within : List Hop → List Module → FnId → Prop
  | s :: ss, A :: B :: Ms, f => s.inner A B f = true ∨ Within ss (B :: Ms) f
  | _, _, _ => False

def never : Check := fun _ _ _ => .error .limit

def untouched (A B : Module) : Bool := Pair.every never A B

theorem untouched_refines {W : World} {A B : Module} (tab : A.tab = B.tab ∧ A.fns.size = B.fns.size) (h : untouched A B = true) (hA : Fine W A)
    (hB : Fine W B) : Refines W A B :=
  Arms.sound hA hB ⟨tab.1, tab.2, fun f => .inl (((Pair.every_pairwise tab h).2.2 f).resolve_right fun ⟨_, e⟩ => by cases e)⟩

def housed : List Hop → List Module → List Module
  | .room _ :: ss, A :: B :: Ms => if untouched A B then housed ss (B :: Ms) else A :: housed ss (B :: Ms)
  | .plain _ :: ss, _ :: B :: Ms => housed ss (B :: Ms)
  | _, _ => []

theorem RefinesIn.fewer {Y Z : Starts} {W : World} {d : Nat} {Ms : List Module} {ks : List Nat} {A B : Module} (h : RefinesIn Z W d Ms ks A B)
    (k : ∀ f as m, Y f as m → Z f as m) : RefinesIn Y W d Ms ks A B :=
  ⟨h.tab, fun f as m x y => h.head f as m x (k f as m y), fun f as m y => h.starts f as m (k f as m y),
    fun f as m c t As y => h.run f as m c t As fun Bs hB => k f as _ (y Bs hB)⟩

theorem linked_sound {Z : Starts} {W : World} : ∀ {ss : List Hop} {A : Module} {Ms : List Module}, (∀ M ∈ A :: Ms, Fine W M) →
    Linked ss (A :: Ms) → Granted Z W ss (A :: Ms) → ∀ d, RefinesIn (fun f as m => Z f as m ∧ ¬ Within ss (A :: Ms) f) W d (housed ss (A :: Ms))
      ((housed ss (A :: Ms)).map most) A ((A :: Ms).getLast (by simp))
  | [], A, [], _, _, _, d => .of_from (.refl _ W A) d
  | [], _, _ :: _, _, h, _, _ => h.elim
  | _ :: _, _, [], _, h, _, _ => h.elim
  | s :: ss, A, B :: Ms, hf, ⟨h1, h3⟩, ⟨h2, h4⟩, d => by
    have ih := linked_sound (fun M hM => hf M (List.mem_cons_of_mem _ hM)) h3 h4 d
    have rest := ih.fewer (Y := fun f as m => Z f as m ∧ ¬ Within (s :: ss) (A :: B :: Ms) f) fun f as m y => ⟨y.1, fun w => y.2 (.inr w)⟩
    have off : ∀ f as m, (Z f as m ∧ ¬ Within (s :: ss) (A :: B :: Ms) f) → Z f as m ∧ s.inner A B f = false :=
      fun f as m y => ⟨y.1, by cases e : s.inner A B f with | false => rfl | true => exact absurd (.inl e) y.2⟩
    rw [List.getLast_cons (by simp)]
    cases s with
    | plain s =>
      have one := RefinesIn.of_from (s.sound h2 (hf A (by simp)) (hf B (by simp)) h1) d
      simpa only [List.nil_append, housed] using (one.fewer off).trans rest
    | room s =>
      cases hu : untouched A B with
      | true =>
        have one := RefinesIn.of_from ((untouched_refines ⟨h1.1, h1.2.1⟩ hu (hf A (by simp)) (hf B (by simp))).from_ (Z := Z) fun _ _ _ _ => trivial) d
        simpa only [List.nil_append, housed, hu, ite_true] using (one.fewer fun _ _ _ y => y.1).trans rest
      | false =>
        have one := s.sound h2 (hf A (by simp)) (hf B (by simp)) h1 d
        simpa only [List.cons_append, List.nil_append, housed, hu, Bool.false_eq_true, ite_false, List.map_cons] using (one.fewer off).trans rest

def Takes (chk : Check) (p : Module × Module) : Prop := ∀ f, (Pair.look chk p.1 p.2 f).good = true

def Refuses (chk : Check) (p : Module × Module) : Prop := ∃ f, (Pair.look chk p.1 p.2 f).good = false

structure Sober (gs : Module → Module → FnId → List Assumption) (inn : Module → Module → FnId → Bool) : Prop where
  equal : ∀ A B f, A.head? f = B.head? f → A.body? f = B.body? f → gs A B f = []
  only : ∀ A B f, inn A B f = true → ∃ q, gs A B q ≠ []
  door : ∀ A B f, Elide.begins A f = true → inn A B f = false

def Stage.bare (s : Stage) : Check := fun A B f => match s.given A B f with
  | [] => s.check A B f
  | a :: _ => .error (.unsupported a.name)

theorem Stage.bare_sound {s : Stage} (h : Sober s.given s.inner) {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B)
    (p : Pairwise (Stage.bare s) A B) : Refines W A B := by
  have none : ∀ f, s.given A B f = [] := fun f => by
    rcases p.2.2 f with ⟨h1, h2⟩ | ⟨_, k⟩
    · exact h.equal A B f h1 h2
    · unfold Stage.bare at k
      split at k
      · assumption
      · cases k
  have q : Pairwise s.check A B := ⟨p.1, p.2.1, fun f => (p.2.2 f).imp_right fun ⟨a, k⟩ => ⟨a, by unfold Stage.bare at k; rwa [none f] at k⟩⟩
  refine (s.sound (Z := fun _ _ _ => True) (fun f a ha => by rw [none f] at ha; cases ha) hA hB q).on fun f _ _ _ => ⟨trivial, ?_⟩
  cases e : s.inner A B f with
  | false => rfl
  | true => obtain ⟨g, k⟩ := h.only A B f e; exact absurd (none g) k

def Stage.strict (s : Stage) (h : Sober s.given s.inner) : Stage := .of s.name (Stage.bare s) (Stage.bare_sound h)

def Lane (allowed : Module → Assumption → Prop) (right wrong : List (Module × Module)) (chk : Check) : Prop :=
  ∃ s : Stage, s.check = chk ∧ Sober s.given s.inner ∧ (∀ A B f, ∀ a ∈ s.given A B f, allowed A a) ∧
    (∀ p ∈ right, Takes chk p) ∧ ∀ p ∈ wrong, Refuses chk p

def shows (A : Module) (a : Assumption) : Prop := a = Elide.held ∨ a = unseen ∨ ∃ q k, guarded A q k = true ∧ a = present q k

def LoadGoal : Check → Prop := Lane shows [(Cases.capacityIn, Cases.capacityDead)] Cases.wrongLoad
def ScalarGoal : Check → Prop := Lane (fun _ a => a = Arms.exact) [(Cases.unequalIn, Cases.unequalOut)] Cases.wrongScalar
def LoopsGoal : Check → Prop :=
  Lane (fun A a => shows A a ∨ a = Arms.exact) [(Cases.capIn, Cases.capOut), (Cases.closeIn, Cases.closeOut)] Cases.wrongLoops
def LateGoal : Check → Prop := Lane (fun _ a => a = Elide.held ∨ a = Elide.aimed) [(Cases.nextIn, Cases.nextOut)] Cases.wrongLate
def SlotGoal (chk : Check) : Prop := ∃ s : RoomStage, s.check = chk ∧ Sober s.given s.inner ∧ (∀ A B f, ∀ a ∈ s.given A B f, a = unseen ∨ a = spared) ∧
  Takes chk (Cases.pointerIn, Cases.pointerOut) ∧ ∀ p ∈ Cases.wrongSlot, Refuses chk p

#guard privates Cases.pointerIn 0 == [0]
#guard privates Cases.pointerOut 0 == []
#guard privates Cases.pointerKept 0 == [0]
#guard guarded Cases.capacityIn 0 0 && guarded Cases.nextIn 0 0 && !guarded Cases.capIn 0 0

end Ir.Opt
