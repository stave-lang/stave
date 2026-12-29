import A64Safe.Mach

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Mach

open A64 A64Run

variable {s t u : State} {W : List Write} {xs vs : List Nat}

def backs : AddrMode → List Nat
  | .preIdx b _ | .postIdx b _ => [b.toNat]
  | _ => []

def backs2 : PairAddrMode → List Nat
  | .preIdx b _ | .postIdx b _ => [b.toNat]
  | _ => []

theorem evalAddr_back {mw : MemWidth} {addr : AddrMode} {c : Bool} {e : BitVec 64} {wb : Option (Reg × BitVec 64)} (h : evalAddr s mw addr c = .ok (e, wb)) :
    ∀ r v, wb = some (r, v) → r.toNat ∈ backs addr := by
  intro r v hr
  subst hr
  unfold evalAddr at h
  cases addr <;> dsimp only at h <;> split at h <;> cases h <;> exact List.mem_singleton.2 rfl

theorem evalPair_back {wd : Width} {addr : PairAddrMode} {e : BitVec 64} {wb : Option (Reg × BitVec 64)} (h : evalPairAddr s wd addr = .ok (e, wb)) :
    ∀ r v, wb = some (r, v) → r.toNat ∈ backs2 addr := by
  intro r v hr
  subst hr
  unfold evalPairAddr at h
  cases addr <;> dsimp only at h <;> split at h <;> cases h <;> exact List.mem_singleton.2 rfl

def pairMw : Width → MemWidth
  | .w => .w
  | .x => .x

def pairOff : Width → BitVec 64
  | .w => 4#64
  | .x => 8#64

def writesI (s : State) : Instr → List Write
  | .str mw rt addr => match evalAddr s mw addr with
    | .ok (e, _) => [(e, mw.bytes, s.readGpr rt mw.toWidth)]
    | .error _ => []
  | .stp wd r1 r2 addr => match evalPairAddr s wd addr with
    | .ok (e, _) => [(e, (pairMw wd).bytes, s.readGpr r1 wd), (e + pairOff wd, (pairMw wd).bytes, s.readGpr r2 wd)]
    | .error _ => []
  | _ => []

def dstI : Instr → List Nat
  | .movWide _ _ rd _ _ | .addSubImm _ _ rd _ _ _ | .addSubReg _ _ rd _ _ _ _ | .addSubExt _ _ rd _ _ _ _ | .logicImm _ _ rd _ _ _ _
  | .logicReg _ _ rd _ _ _ _ | .bitfield _ _ rd _ _ _ _ | .extr _ rd _ _ _ _ | .shiftReg _ _ rd _ _ | .madd _ rd _ _ _ | .msub _ rd _ _ _
  | .smaddl rd _ _ _ | .smsubl rd _ _ _ | .umaddl rd _ _ _ | .umsubl rd _ _ _ | .smulh rd _ _ | .umulh rd _ _ | .udiv _ rd _ _ | .sdiv _ rd _ _
  | .bitOp _ _ rd _ | .condSel _ _ rd _ _ _ | .adr rd _ | .adrp rd _ | .ldrLit _ rd _ | .ldrswLit rd _ | .mrs rd _ => [rd.toNat]
  | .bl _ | .blr _ => [30]
  | .ldr _ rt a | .ldrs _ _ rt a => rt.toNat :: backs a
  | .str _ _ a => backs a
  | .ldp _ r1 r2 a => r1.toNat :: r2.toNat :: backs2 a
  | .stp _ _ _ a => backs2 a
  | _ => []

theorem setNzcv_opt (h : Frame s t W xs vs) (o : Option Nzcv) : Frame s (match o with | some f => t.setNzcv f | none => t) W xs vs := by
  cases o with
  | none => exact h
  | some f => exact h.flags f

theorem either (b : Bool) (h1 : Frame s t W xs vs) (h2 : Frame s u W xs vs) : Frame s (if b then t else u) W xs vs := by
  cases b
  · exact h2
  · exact h1

macro "frame_go" : tactic => `(tactic| (repeat with_reducible first
  | apply Frame.adv
  | apply Frame.setPc
  | apply setNzcv_opt
  | apply either
  | apply Frame.gpr
  | apply Frame.gprSp
  | apply Frame.flags
  | exact List.mem_cons_self
  | exact Frame.refl _ _ _))

theorem next_eq {a b : State} (h : StepOut.next a = .next b) : a = b := StepOut.next.inj h

macro "next_in " h:ident : tactic => `(tactic| (have e := next_eq $h; clear $h; subst e; dsimp only [dstI, writesI]))

set_option maxHeartbeats 1000000 in
theorem execI_frame {w : BitVec 32} {i : Instr} (h : execInstr s w i = .next t) : Frame s t (writesI s i) (dstI i) [] := by
  cases i with
  | mrs rt sr =>
    by_cases h1 : sr = .nzcv
    · subst h1; simp only [execInstr] at h; next_in h; frame_go
    · by_cases h2 : sr = .tpidr_el0
      · subst h2; simp only [execInstr] at h; next_in h; frame_go
      · simp only [execInstr] at h; cases h
  | msr sr rt =>
    by_cases h1 : sr = .nzcv
    · subst h1; simp only [execInstr] at h; next_in h; exact ((Frame.refl s _ _).flags _).adv
    · simp only [execInstr, h1] at h; cases h
  | hint k =>
    cases k <;> first
      | (cases h; done)
      | (next_in h; frame_go)
  | str mw rt addr =>
    simp only [execInstr] at h
    unfold writesI dstI
    dsimp only
    split at h
    · cases h
    · rename_i e wb he
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          simp only [he]
          exact (((Frame.refl s _ _).wb wb (evalAddr_back he)).write mw e _).adv
  | stp wd r1 r2 addr =>
    simp only [execInstr] at h
    unfold writesI dstI
    dsimp only
    split at h
    · cases h
    · rename_i e wb he
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
        · cases h
          simp only [he]
          cases wd
          · exact ((((Frame.refl s _ _).wb wb (evalPair_back he)).write .w e _).write .w _ _).adv
          · exact ((((Frame.refl s _ _).wb wb (evalPair_back he)).write .x e _).write .x _ _).adv
  | ldr mw rt addr =>
    simp only [execInstr] at h
    unfold writesI dstI
    dsimp only
    split at h
    · cases h
    · rename_i e wb he
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact (((Frame.refl s _ _).wb wb fun r v hr => List.mem_cons_of_mem _ (evalAddr_back he r v hr)).gpr rt _ _ List.mem_cons_self).adv
  | ldrs mw wd rt addr =>
    simp only [execInstr] at h
    unfold writesI dstI
    dsimp only
    split at h
    · cases h
    · rename_i e wb he
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact (((Frame.refl s _ _).wb wb fun r v hr => List.mem_cons_of_mem _ (evalAddr_back he r v hr)).gpr rt _ _ List.mem_cons_self).adv
  | ldp wd r1 r2 addr =>
    simp only [execInstr] at h
    unfold writesI dstI
    dsimp only
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i e wb he
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              exact ((((Frame.refl s _ _).wb wb fun r v hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (evalPair_back he r v hr))).gpr r1 _ _
                List.mem_cons_self).gpr r2 _ _ (List.mem_cons_of_mem _ List.mem_cons_self)).adv
  | bitOp op wd rd rn =>
    cases op <;> cases wd <;> first
      | (cases h; done)
      | (next_in h; frame_go)
  | bl _ => next_in h; exact ((Frame.refl s _ _).gpr _ _ _ List.mem_cons_self).setPc _
  | blr _ => next_in h; exact ((Frame.refl s _ _).gpr _ _ _ List.mem_cons_self).setPc _
  | _ =>
    simp only [execInstr] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (next_in h; frame_go)

set_option maxHeartbeats 1000000 in
theorem execI_same {w w' : BitVec 32} {i : Instr} (h : execInstr s w i = .unmodeled w' t) : t = s := by
  cases i with
  | mrs rt sr =>
    by_cases h1 : sr = .nzcv
    · subst h1; simp only [execInstr] at h; cases h
    · by_cases h2 : sr = .tpidr_el0
      · subst h2; simp only [execInstr] at h; cases h
      · simp only [execInstr] at h; cases h
  | msr sr rt =>
    by_cases h1 : sr = .nzcv
    · subst h1; simp only [execInstr] at h; cases h
    · simp only [execInstr, h1] at h; cases h
  | hint k => cases k <;> cases h
  | bitOp op wd rd rn => cases op <;> cases wd <;> cases h
  | _ =>
    simp only [execInstr] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)

set_option maxHeartbeats 1000000 in
theorem execI_ask {w : BitVec 32} {i : Instr} {q : OutsideQ} (h : execInstr s w i = .ask q t) : t = s := by
  cases i with
  | mrs rt sr =>
    by_cases h1 : sr = .nzcv
    · subst h1; simp only [execInstr] at h; cases h
    · by_cases h2 : sr = .tpidr_el0
      · subst h2; simp only [execInstr] at h; cases h
      · simp only [execInstr] at h; cases h; rfl
  | msr sr rt =>
    by_cases h1 : sr = .nzcv
    · subst h1; simp only [execInstr] at h; cases h
    · simp only [execInstr, h1] at h; cases h; rfl
  | hint k => cases k <;> first | (cases h; done) | (cases h; rfl)
  | bitOp op wd rd rn => cases op <;> cases wd <;> cases h
  | _ =>
    simp only [execInstr] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rfl)

end A64Safe.Mach
