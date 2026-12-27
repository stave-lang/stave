import X64Leaf.Sim.Source
import X64Leaf.Sim.Exists
import X64Leaf.Sim.Decode
import X64Leaf.Sim.SumRun

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv CheckConfig initLeafIrState noMem)
open Sim (Goals Reaches MachineRun)

theorem goals : Goals :=
  Sim.goals_of Sim.decodeGoal Sim.aluGoal (Sim.shift_goal_of_mem Sim.memGoal) Sim.memGoal Sim.paths_goal Sim.pair_goal
    Sim.Pair.jump_ends (fun _ => Sim.cut_goal)

theorem accept_goal : Sim.AcceptGoal where
  decode := Sim.decode_accept
  alu := Sim.alu_accept
  shift := Sim.shift_accept
  div := Sim.shift_accept_div
  mem := Sim.mem_accept
  prologue := Sim.mem_prologue
  boolRead next ss e c := Sim.mem_boolRead next ss e c

theorem checkLeafX64_sound {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    {out : Ir.End} (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hend : A64Leaf.IrEndsInit W M (initLeafIrState M f args m0) out) :
    Reaches M f L c tenv a0 a0 out :=
  Sim.leaf_sound_of goals cfg W M f c hint tenv L args m0 a0 out hck hL hE hend

theorem leaf_forever {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hrun : IrForeverInit W M (initLeafIrState M f args m0)) :
    ForeverStop (leafStop c tenv (retAddr L a0)) a0 :=
  Sim.leaf_forever_of goals cfg W M f c hint tenv L args m0 a0 hck hL hE hrun

theorem leaf_machine_run {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) : MachineRun W M f L c tenv a0 (initLeafIrState M f args m0) :=
  Sim.machine_run_of goals hck hL hE

theorem checkLeafX64_entry_exists {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint}
    {tenv : TrapEnv} {f : Ir.FnId} (hck : checkLeafX64 cfg M c hint tenv f = .ok ())
    (hfits : c.base.toNat + c.size ≤ 2 ^ 64) {sp : BitVec 64} (hsp : sp.toNat % 16 = 8)
    (hroom : 24 + (frameOfHint hint).locals ≤ sp.toNat) (htop : sp.toNat + 8 < 2 ^ 64)
    (hapart : sp.toNat + 8 ≤ c.base.toNat ∨ c.base.toNat + c.size + 24 + (frameOfHint hint).locals ≤ sp.toNat)
    (hret : c.inBounds (retAddr (Sim.quietLayout c sp (frameOfHint hint)) (Sim.quiet c sp)) 1 = false) :
    ∃ args : List Ir.Val, EntryRelX64 M f (Sim.quietLayout c sp (frameOfHint hint)) c args noMem (Sim.quiet c sp) :=
  Sim.entry_exists_of goals.cut.frame hck hfits hsp hroom htop hapart hret

theorem SumBytes.returns :
    ∃ m' a', ReachStop (leafStop SumBytes.code SumBytes.traps 0x401234#64) SumBytes.start a' ∧
      ExitRelX64 SumBytes.module 0 SumBytes.layout SumBytes.code SumBytes.start (some (.int 6)) m' a' ∧
      a'.gprs X64.Reg.rax = 6#64 :=
  SumBytes.returns_of goals

theorem leaf_statements : Sim.LeafSoundX64 ∧ Sim.LeafForeverX64 ∧ Sim.LeafSoundSourceX64 := Sim.leaf_all_of goals

end X64Leaf
