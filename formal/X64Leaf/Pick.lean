import X64Leaf.Source
import A64Leaf.Source
import A64Leaf.WitnessMem

set_option autoImplicit false

namespace X64Leaf.Source.Pick

open A64Leaf (Code TrapEnv FnHint initLeafIrState)
open A64Leaf.Source (Safe)
open A64Leaf.Source.Pick (head before after cert memory unread goal)
open Sim (Matched Entry)

def tables : Ir.Tables := { A64Leaf.Source.Pick.tables with target := "x86_64-linux" }

def mod (l : Ir.Level) (b : Array Ir.Block) : Ir.Module := ⟨tables, l, #[some ⟨head, [], some b⟩]⟩

def code (n : UInt8) : Code := ⟨0x1000#64, ⟨#[0x55, 0x48, 0x89, 0xe5, 0x48, 0x8b, 0x07, 0xb9, 1, 0, 0, 0, 0x48, 0x85, 0xc0, 0x48, 0x0f, 0x44, 0xc1,
  0x48, 0x83, 0xc0, n, 0x5d, 0xc3]⟩⟩

def hint : FnHint := { FnHint.empty 0 with
  size := 25
  entryOff := 4
  frameless := false
  epilogues := [23]
  frame := { total := 16, locals := 0, below := 0 }
  blocks := [.atPc 0 4]
  locs := [{ val := 0, place := .regX 7, lo := 4, hi := 7 }] }

theorem verified : Ir.Arms.verify Ir.Arms.kit (mod .opt before) (mod .opt after) 0 cert = true := by decide +kernel
theorem before_well : Ir.Wf.check (mod .opt before) = .ok () := Ir.Wf.good_ok (by decide +kernel)
theorem after_well : Ir.Wf.check (mod .opt after) = .ok () := Ir.Wf.good_ok (by decide +kernel)

theorem refined (W : Ir.World) : Ir.Refines W (mod .opt before) (mod .opt after) :=
  Ir.Arms.checkWith_sound _ _ (Ir.Wf.fine before_well W) (Ir.Wf.fine after_well W) (Ir.Arms.Real.alone verified)

theorem accepted : checkLeafX64 {} (mod .opt after) (code 1) hint TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeafX64 {} (mod .opt after) (code 1) hint TrapEnv.bytesOnly 0).isOk = true := by decide +kernel
  cases hc : checkLeafX64 {} (mod .opt after) (code 1) hint TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem spoilt : (checkLeafX64 {} (mod .opt after) (code 2) hint TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

def layout : Layout where
  codeSpan := ⟨0x1000#64, 25, []⟩
  frameSpan := ⟨0x3fe0#64, 32, []⟩
  guardSpan := ⟨0x3000#64, 256, []⟩
  entrySp := 0x3ff8#64
  frame := frameOfHint hint

def state : X64.State where
  gprs := fun r => if r = X64.Reg.rdi then 0x6000#64 else if r = X64.Reg.rsp then 0x3ff8#64 else 0#64
  xmm := fun _ => 0#128
  rip := 0x1000#64
  flags := ⟨none, none, none, none, none, none⟩
  mem := fun a => if 0x6000 ≤ a.toNat ∧ a.toNat < 0x6008 then some 7#8
    else if a = 0x3ff9#64 then some 0x50#8
    else if 0x3fe0 ≤ a.toNat ∧ a.toNat < 0x4000 then some 0#8
    else (code 1).readU8 a

theorem ready : Entry (mod .opt before) 0 layout (code 1) [.addr 0x6000#64] memory state where
  args := ⟨head, rfl, rfl, fun k t v r ht hv hr => by
    cases k with
    | zero => cases ht; cases hv; cases hr; exact ⟨rfl, by decide +kernel⟩
    | succ k => cases ht⟩
  layout := by constructor <;> decide +kernel
  mem := {
    ok := ⟨List.pairwise_singleton _ _, by decide, fun a b h => by rw [unread] at h; cases h⟩
    disjoint := by
      intro r hr
      cases List.mem_singleton.mp hr
      exact ⟨by decide +kernel, by decide +kernel, fun _ => by decide +kernel⟩
    code := by
      have h : ∀ i < 25, state.mem ((code 1).base + BitVec.ofNat 64 i) = (code 1).readU8 ((code 1).base + BitVec.ofNat 64 i) := by
        decide +kernel
      exact h
    text := by
      intro r hr ht
      cases List.mem_singleton.mp hr
      cases ht
    frame := by
      have h : ∀ i < 32, (state.mem (0x3fe0#64 + BitVec.ofNat 64 i)).isSome = true := by decide +kernel
      exact fun i hi => Option.isSome_iff_exists.mp (h i hi)
    agree := by
      have h : ∀ i < 8, state.mem (0x6000#64 + BitVec.ofNat 64 i) = some 7#8 := by decide +kernel
      intro r hr i hi
      cases List.mem_singleton.mp hr
      exact ⟨⟨_, h i hi⟩, fun b hb => by rw [unread] at hb; cases hb⟩
    thread := rfl }
  pc := rfl
  sp := rfl
  retOut := by decide +kernel
  fs := rfl

theorem holds (W : Ir.World) : ∃ ch s, Ir.start (mod .opt before) ch 0 [.addr 0x6000#64] memory = some s ∧
    Matched W (mod .opt before) 0 layout (code 1) TrapEnv.bytesOnly state s :=
  Sim.matched goals (refined W) accepted rfl ready

theorem started {ch : Ir.Choice} {s : Ir.State}
    (h : Ir.start (mod .opt before) ch 0 [.addr 0x6000#64] memory = some s) :
    s = initLeafIrState (mod .opt before) 0 [.addr 0x6000#64] memory := by
  obtain ⟨o, ws, fill⟩ := ch
  cases ws with
  | nil => cases h; rfl
  | cons w ws => cases h

def goal (v : Option Ir.Val) (m : Ir.Mem) : Prop := ∃ z, v = some (.int z) ∧ m = memory

theorem safe_end (W : Ir.World) (e : Ir.Env) (z : Int) :
    Safe W (mod .opt before) goal ⟨[⟨0, 3, 1, e.insert 4 (.int z), [], .none⟩], memory⟩ :=
  .ret fun _ => ⟨some (Ir.Env.val (e.insert 4 (.int z)) 4), memory.close [], rfl, z,
    congrArg some Std.TreeMap.getD_insert_self, rfl⟩

theorem safe_join (W : Ir.World) (e : Ir.Env) :
    Safe W (mod .opt before) goal ⟨[⟨0, 3, 0, e, [], .none⟩], memory⟩ := by
  refine .next (fun c => ⟨_, rfl⟩) fun c s h => ?_
  cases h
  exact safe_end W e _

theorem safe_arm (W : Ir.World) (e : Ir.Env) (b : Ir.Bid) (hb : b = 1 ∨ b = 2) :
    Safe W (mod .opt before) goal ⟨[⟨0, b, 0, e, [], .none⟩], memory⟩ := by
  rcases hb with rfl | rfl <;>
  · refine .next (fun c => ⟨_, rfl⟩) fun c s h => ?_
    cases h
    exact safe_join W _

theorem safe_test (W : Ir.World) (e : Ir.Env) :
    Safe W (mod .opt before) goal ⟨[⟨0, 0, 2, e, [], .none⟩], memory⟩ := by
  have k : ∀ c, Ir.step W.toFixed (mod .opt before) c ⟨[⟨0, 0, 2, e, [], .none⟩], memory⟩ =
      .next ⟨[⟨0, if (e.val 2).isTrue then 1 else 2, 0, e, [], .none⟩], memory⟩ := by
    intro c
    show Ir.jump _ _ _ _ _ (if (e.val 2).isTrue then _ else _) = _
    cases (e.val 2).isTrue <;> rfl
  refine .next (fun c => ⟨_, k c⟩) fun c s h => ?_
  rw [k c] at h
  cases h
  exact safe_arm W e _ (by split <;> simp)

theorem safe (W : Ir.World) :
    Safe W (mod .opt before) goal (initLeafIrState (mod .opt before) 0 [.addr 0x6000#64] memory) := by
  refine .next (fun c => ⟨_, rfl⟩) fun c s h => ?_
  cases h
  refine .next (fun c => ⟨_, rfl⟩) fun c s h => ?_
  cases h
  exact safe_test W _

theorem returns : ∃ (z : Int) (n m : Ir.Mem) (a' : X64.State), n = memory ∧ n.Less m ∧ MemAgree n a'.mem ∧
    ReachStop (leafStop (code 1) TrapEnv.bytesOnly 0x5000#64) state a' ∧
    ExitRelX64 (mod .opt before) 0 layout (code 1) state (some (.int z)) m a' := by
  obtain ⟨ch, s, hs, hm⟩ := holds A64Leaf.WitnessMem.world
  rw [started hs] at hm
  have hret : retAddr layout state = 0x5000#64 := by decide +kernel
  have p := (safe A64Leaf.WitnessMem.world).promise
  obtain ⟨v, n, m, a', ⟨z, rfl, hn⟩, h⟩ := Sim.promise_kept hm ⟨p.right, p.ends, p.calm, p.holds⟩
  rw [hret] at h
  exact ⟨z, n, m, a', hn, h⟩

end X64Leaf.Source.Pick
