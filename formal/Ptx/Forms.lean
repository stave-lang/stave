import Ptx.Step
import Ptx.Parse

namespace Ptx

def Instr.asks : Instr → Bool
  | .mov _ _ (.sreg r) => r.volatile
  | .call _ _ _ | .barSync _ _ | .barWarpSync _ | .fence _ | .atom _ _ _ _ _ _ _ _ | .shflIdx _ _ _ _ _
  | .voteBallot _ _ _ | .matchAny _ _ _ | .activemask _ | .nanosleep _ | .stacksave _ => true
  | _ => false

def Instr.known : Instr → Bool
  | .other _ => false
  | _ => true

def Why.fine : Why → Bool
  | .unmodeled _ => false
  | _ => true

def Out.settled : Out → Bool
  | .ask _ _ => false
  | .stuck w => w.fine
  | _ => true

theorem settled_with {e : Env} {s : State} {t : Ty} {a : Opnd} {k : BitVec 64 → Out} (h : ∀ v, (k v).settled = true) :
    (withOpnd e s t a k).settled = true := by
  unfold withOpnd
  split
  · exact h _
  · cases a <;> rfl

theorem settled_pred {s : State} {p : Reg} {k : Bool → Out} (h : ∀ v, (k v).settled = true) :
    (withPred s p k).settled = true := by
  unfold withPred
  split
  · exact h _
  · rfl

theorem settled_put (s : State) (d : Reg) (x : String) (v : Option (BitVec 64)) :
    (s.put d (.undefined x) v).settled = true := by
  cases v <;> rfl

theorem place_fine {e : Env} {s : State} {sp : Space} {a : Addr} {n : Nat} {w : Why} (h : place e s sp a n = .error w) :
    w.fine = true := by
  unfold place at h
  split at h
  · cases h; rfl
  · split at h
    · split at h <;> cases h; rfl
    · cases h; rfl
    · split at h
      · cases h; cases a.base <;> rfl
      · simp only at h; split at h <;> cases h; rfl

theorem why_fine (p : Place) (sp : Space) : (p.why sp).fine = true := by cases p <;> rfl

theorem settled_ld (e : Env) (s : State) (sp : Space) (t : Ty) (ds : List Reg) (a : Addr) :
    (execLd e s sp t ds a).settled = true := by
  unfold execLd
  split
  · rename_i h; exact place_fine h
  · split
    · exact why_fine _ _
    · split
      · exact why_fine _ _
      · rfl

theorem settled_st (e : Env) (s : State) (sp : Space) (t : Ty) (a : Addr) (vs : List Opnd) :
    (execSt e s sp t a vs).settled = true := by
  unfold execSt
  split
  · rfl
  · split
    · rename_i h; exact place_fine h
    · split
      · exact why_fine _ _
      · split
        · exact why_fine _ _
        · split
          · exact why_fine _ _
          · rfl

theorem run_settled (e : Env) (s : State) (i : Instr) (h : i.asks = false) (hk : i.known = true)
    (hr : i = .ret → s.callers.isEmpty = true) : (run e s i).settled = true := by
  cases i with
  | mov t d a =>
    cases a with
    | sreg r =>
      have : r.volatile = false := h
      simp only [run, this]
      exact settled_with fun _ => rfl
    | reg r => exact settled_with fun _ => rfl
    | imm i => exact settled_with fun _ => rfl
    | sym n => exact settled_with fun _ => rfl
  | pack d lo hi => exact settled_with fun _ => settled_with fun _ => rfl
  | unpack lo hi a => exact settled_with fun _ => rfl
  | un op t d a => exact settled_with fun _ => settled_put _ _ _ _
  | bin op t d a b => exact settled_with fun _ => settled_with fun _ => settled_put _ _ _ _
  | tern op t d a b c => exact settled_with fun _ => settled_with fun _ => settled_with fun _ => settled_put _ _ _ _
  | cvt r dt st d a => exact settled_with fun _ => settled_put _ _ _ _
  | setp c t p a b =>
    refine settled_with fun _ => settled_with fun _ => ?_
    split
    · exact rfl
    · rfl
  | selp t d a b p => exact settled_pred fun _ => settled_with fun _ => rfl
  | ld o sp t ds a => exact settled_ld _ _ _ _ _ _
  | st o sp t a vs => exact settled_st _ _ _ _ _ _
  | cvta sp d a => exact settled_with fun _ => settled_put _ _ _ _
  | cvtaTo sp d a => exact settled_with fun _ => settled_put _ _ _ _
  | isspacep sp p a => exact settled_with fun _ => rfl
  | bra l =>
    simp only [run]
    split
    · exact rfl
    · rfl
  | exit => rfl
  | ret =>
    simp only [run, hr rfl, ite_true]
    rfl
  | other t => cases hk
  | _ => cases h

inductive How where
  | step | ask | typed | unread
deriving DecidableEq, Repr

def how (line : List Char) : How :=
  match readLine line with
  | some (.stmt (.instr _ i)) =>
    if !i.known then .unread else if !i.typed then .typed else if i.asks then .ask else .step
  | _ => .unread

end Ptx
