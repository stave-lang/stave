import PtxThreads.Act
import PtxThreads.Coop
import PtxThreads.Barrier
import PtxThreads.Write

namespace PtxThreads.Kernel

open Ptx

inductive Spot where
  | glob (a : BitVec 64)
  | shared (block : Nat) (a : BitVec 64)
deriving DecidableEq

abbrev Bytes := Spot → Option (Option (BitVec 8))

def spots (f : BitVec 64 → Option (Option (BitVec 8))) : Mem :=
  { mapped := fun a => (f a).isSome, byte := fun a => (f a).join }

def cell (m : Mem) (a : BitVec 64) : Option (Option (BitVec 8)) := if m.mapped a then some (m.byte a) else none

def sees (b : Nat) (m : Bytes) : Common := ⟨spots fun a => m (.glob a), spots fun a => m (.shared b a)⟩

def leaves (b : Nat) (m : Bytes) (c : Common) : Bytes
  | .glob a => cell c.glob a
  | .shared b' a => if b' = b then cell c.shr a else m (.shared b' a)

theorem cell_same {f : BitVec 64 → Option (Option (BitVec 8))} {m : Mem} {a : BitVec 64}
    (h1 : m.mapped a = (spots f).mapped a) (h2 : m.byte a = (spots f).byte a) : cell m a = f a := by
  unfold cell
  rw [h1, h2]
  show (if (f a).isSome = true then some (f a).join else none) = f a
  cases f a <;> rfl

structure Layout (n : Nat) where
  block : Fin n → Nat
  warp : Fin n → Nat
  lane : Fin n → Nat
  size : Nat
  within : ∀ {i j}, warp i = warp j → block i = block j
  single : ∀ {i j}, warp i = warp j → lane i = lane j → i = j
  low : ∀ i, lane i < 32
  rule : Exits

inductive Key where
  | bar (fn : String) (pc : Nat) (id : BitVec 32)
  | warpBar (mask : BitVec 32)
  | shfl (mask : BitVec 32)
  | ballot (mask : BitVec 32)
  | alike (mask : BitVec 32)
deriving DecidableEq

variable {n : Nat}

namespace Layout

variable (Y : Layout n)

def blockOf (i : Fin n) : Fin n → Bool := fun j => decide (Y.block j = Y.block i)

def named (i : Fin n) (mask : BitVec 32) : Fin n → Bool := fun j =>
  decide (Y.warp j = Y.warp i) && mask.getLsbD (Y.lane j)

def coop (i : Fin n) (t : Thread) (q : Ask) : Option (Req n Key Ask) :=
  match q with
  | .barSync id none => some ⟨Y.blockOf i, true, .bar t.fn.head.name t.pc id, q⟩
  | .barSync id (some k) => if k.toNat = Y.size then some ⟨Y.blockOf i, true, .bar t.fn.head.name t.pc id, q⟩ else none
  | .barWarpSync m => some ⟨Y.named i m, true, .warpBar m, q⟩
  | .shflIdx _ _ _ m _ => some ⟨Y.named i m, false, .shfl m, q⟩
  | .voteBallot _ m _ => some ⟨Y.named i m, false, .ballot m, q⟩
  | .matchAny _ m _ => some ⟨Y.named i m, false, .alike m, q⟩
  | _ => none

def mate (i : Fin n) (l : Nat) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide (Y.warp j = Y.warp i ∧ Y.lane j = l)

theorem mate_eq {i j : Fin n} (h : Y.warp j = Y.warp i) : Y.mate i (Y.lane j) = some j := by
  unfold mate
  cases hf : (List.finRange n).find? fun k => decide (Y.warp k = Y.warp i ∧ Y.lane k = Y.lane j) with
  | none =>
    have := List.find?_eq_none.1 hf j (List.mem_finRange j)
    simp [h] at this
  | some k =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    rw [Y.single (this.1.trans h.symm) this.2]

def said (w : Fin n → Option Ask) (i : Fin n) (l : Nat) : Option Ask := (Y.mate i l).bind w

def word : Ask → Option (BitVec 32)
  | .shflIdx a _ _ _ _ => some a
  | _ => none

def vote : Ask → Option Bool
  | .voteBallot p _ _ => some p
  | _ => none

def pal (v : BitVec 32) : Ask → Option Bool
  | .matchAny u _ _ => some (u == v)
  | _ => none

def votes (w : Fin n → Option Ask) (i : Fin n) : Nat → Option Bool := fun l => (Y.said w i l).bind vote

def answer (k : Key) (w : Fin n → Option Ask) (i : Fin n) : Option Ans :=
  match k with
  | .bar _ _ _ | .warpBar _ => some .ok
  | .shfl _ => (w i).bind fun
    | .shflIdx _ b c _ _ =>
      ((Y.said w i (source .idx (Y.lane i) b.toNat c.toNat).1).bind word).map fun v => .val (v.setWidth 64)
    | _ => none
  | .ballot m =>
    if (List.range 32).all fun l => !m.getLsbD l || (Y.votes w i l).isSome then
      some (.val ((ballot m (Y.votes w i)).setWidth 64))
    else none
  | .alike m => (w i).bind fun
    | .matchAny v _ _ => some (.val ((ballot m fun l => (Y.said w i l).bind (pal v)).setWidth 64))
    | _ => none

def exits : Key → Exits
  | .bar _ _ _ => Y.rule
  | .warpBar _ => .hold
  | _ => .free

def view (e : Env) (l : Fin n × Thread) : View n Key Ask :=
  match step e (on l.2 dummy) with
  | .exit _ | .ret _ => .fin
  | .ask q _ => match Y.coop l.1 l.2 q with
    | some r => .ask r
    | none => .go
  | _ => .go

def take (e : Env) (l : Fin n × Thread) (a : Ans) : Option (Fin n × Thread) :=
  match step e (on l.2 dummy) with
  | .ask q s => (s.answer q a).map fun s' => (l.1, s'.toThread)
  | _ => none

def own (e : Env) (l : Fin n × Thread) (m : Bytes) : Option ((Fin n × Thread) × Bytes) :=
  (act e l.2 (sees (Y.block l.1) m)).map fun p => ((l.1, p.1), leaves (Y.block l.1) m p.2)

def reads (e : Env) (l : Fin n × Thread) : Spot → Prop
  | .glob a => Reads e l.2 .glob a
  | .shared b a => b = Y.block l.1 ∧ Reads e l.2 .shared a

def writes (e : Env) (l : Fin n × Thread) : Spot → Prop
  | .glob a => Writes e l.2 .glob a
  | .shared b a => b = Y.block l.1 ∧ Writes e l.2 .shared a

theorem own_still {e : Env} {l l' : Fin n × Thread} {m m' : Bytes} (h : Y.own e l m = some (l', m')) :
    ∀ x, ¬ Y.writes e l x → m' x = m x := by
  unfold own at h
  obtain ⟨⟨t1, c1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  obtain ⟨⟨⟨k1, k2⟩, k3, k4, _⟩, _⟩ := act_spec h1
  intro x hx
  cases x with
  | glob a => exact cell_same (congrFun k1 a) (k3 a hx)
  | shared b a =>
    show (if b = _ then _ else _) = _
    split
    · rename_i hb
      subst hb
      exact cell_same (f := fun a => m (.shared _ a)) (congrFun k2 a) (k4 a (fun h => hx ⟨rfl, h⟩))
    · rfl

theorem own_sees {e : Env} {l l' : Fin n × Thread} {m m' m1 : Bytes} (h : Y.own e l m = some (l', m1))
    (hs : ∀ x, Y.reads e l x ∨ Y.writes e l x → m' x = m x) :
    ∃ m1', Y.own e l m' = some (l', m1') ∧ ∀ x, Y.writes e l x → m1' x = m1 x := by
  unfold own at h ⊢
  obtain ⟨⟨t1, c1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  obtain ⟨_, k⟩ := act_spec h1
  obtain ⟨c1', e1, a1, a2⟩ := k (sees (Y.block l.1) m') ⟨fun x hx => by
      have := hs (.glob x) hx
      exact ⟨congrArg Option.isSome this, congrArg Option.join this⟩, fun x hx => by
      have := hs (.shared (Y.block l.1) x) (hx.imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩))
      exact ⟨congrArg Option.isSome this, congrArg Option.join this⟩⟩
  refine ⟨_, by rw [e1]; rfl, fun x hx => ?_⟩
  cases x with
  | glob a =>
    obtain ⟨p, q⟩ := a1 a hx
    show cell _ _ = cell _ _
    unfold cell; rw [p, q]
  | shared b a =>
    obtain ⟨hb, hw⟩ := hx
    subst hb
    obtain ⟨p, q⟩ := a2 a hw
    show (if _ = _ then cell _ _ else _) = (if _ = _ then cell _ _ else _)
    rw [ite_eq_left rfl, ite_eq_left rfl]
    unfold cell; rw [p, q]

def core (e : Env) : Core n Spot (Option (BitVec 8)) Key Ask Ans where
  L := Fin n × Thread
  view := Y.view e
  step := Y.own e
  take := take e
  answer := Y.answer
  exits := Y.exits
  reads := Y.reads e
  writes := Y.writes e
  pals _ _ := False
  still := Y.own_still
  sees := Y.own_sees
  palsSymm h := h.elim
  palsComm h := h.elim

theorem view_fin {e : Env} {l : Fin n × Thread} (c : Common) :
    Y.view e l = .fin ↔ ∃ s, step e (on l.2 c) = .exit s ∨ step e (on l.2 c) = .ret s := by
  constructor
  · intro h
    unfold view at h
    split at h
    · rename_i s hs
      exact ⟨_, .inl (by rw [halt_same (c := dummy) (by rw [hs]; rfl) c, hs]; rfl)⟩
    · rename_i s hs
      exact ⟨_, .inr (by rw [halt_same (c := dummy) (by rw [hs]; rfl) c, hs]; rfl)⟩
    · split at h <;> cases h
    · cases h
  · rintro ⟨s, hs | hs⟩
    · unfold view
      rw [halt_same (c := c) (by rw [hs]; rfl) dummy, hs]; rfl
    · unfold view
      rw [halt_same (c := c) (by rw [hs]; rfl) dummy, hs]; rfl

theorem view_ask {e : Env} {l : Fin n × Thread} {r : Req n Key Ask} (c : Common) :
    Y.view e l = .ask r ↔ ∃ q s, step e (on l.2 c) = .ask q s ∧ Y.coop l.1 l.2 q = some r := by
  constructor
  · intro h
    unfold view at h
    split at h
    · cases h
    · cases h
    · rename_i q s hs
      split at h
      · rename_i r' hr
        cases h
        exact ⟨q, _, by rw [halt_same (c := dummy) (by rw [hs]; rfl) c, hs]; rfl, hr⟩
      · cases h
    · cases h
  · rintro ⟨q, s, hs, hr⟩
    unfold view
    rw [halt_same (c := c) (by rw [hs]; rfl) dummy, hs]
    show (match Y.coop l.1 l.2 q with | some r => View.ask r | none => .go) = _
    rw [hr]

theorem kernel_memory (e : Env) {b f c : Block (Y.core e).machine} {ls ks : List (Lab n)}
    (h : Run (Y.core e).machine b ls f) (hf : Final f) (hr : ¬ (Y.core e).Touch b ls)
    (h' : Run (Y.core e).machine b ks c) (hc : Final c) : c.mem = f.mem :=
  (Y.core e).same_memory h hf hr h' hc

end Layout

end PtxThreads.Kernel
