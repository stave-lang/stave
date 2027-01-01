import A64Safe.Session

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.Ub.SessionTest

open A64 A64Run A64Safe.Ub A64Safe.Ub.Witness A64Safe.Ub.Session

private def hReq : HandlerSpec :=
  { name := "req_handler", arenaFree := true, bailAtomic := false }

private def hBail : HandlerSpec :=
  { name := "bail_handler", arenaFree := false, bailAtomic := true }

private def sampleHandlers : List HandlerSpec := [hReq, hBail]

private def emptyMem : Mem := fun _ => none

private def blk1 : Nat × Nat × Nat := (0x400000, 64, 1)
private def blk2 : Nat × Nat × Nat := (0x500000, 64, 2)

private def sInit : SysState :=
  { phase := .init, mem := emptyMem, arenas := [], globVals := [], halfBuilt := false }

private def sReq0 : SysState :=
  { phase := .req, mem := emptyMem, arenas := [], globVals := [(0x200000, 0#64)], halfBuilt := false }

private def sReq1 : SysState :=
  { phase := .req, mem := emptyMem, arenas := [blk1], globVals := [(0x200000, 0x300000#64)], halfBuilt := false }

private def sReset1 : SysState :=
  { phase := .req
    mem := (([blk1].filter (fun b => b.2.2 == 1)).map (fun b => (b.1, b.2.1))).foldl
      (fun m r => unmapRange r.1 r.2 m) emptyMem
    arenas := [blk1].filter (fun b => b.2.2 != 1)
    globVals := [(0x200000, 0x300000#64)]
    halfBuilt := false }

private def sReq2 : SysState :=
  { phase := .req, mem := sReset1.mem, arenas := [blk2], globVals := [(0x200000, 0x300008#64)], halfBuilt := false }

private def sShutdown : SysState :=
  { phase := .shutdown, mem := sReset1.mem, arenas := [blk2], globVals := [(0x200000, 0x300008#64)], halfBuilt := false }

private theorem not_in_single {b : Nat × Nat × Nat} {v : BitVec 64}
    (hlt : v.toNat < b.1) : ¬ inArena [b] v := by
  intro ⟨b', hb', hlo, _⟩
  have hb := List.mem_singleton.mp hb'
  subst hb
  omega

private theorem sample_sReq1_clean : GlobalClean sReq1 :=
  ⟨fun gv hgv => by
    have hg := List.mem_singleton.mp hgv
    subst hg
    exact not_in_single (by show 0x300000 < 0x400000; decide),
   rfl⟩

theorem sample_reset_preserves :
    GlobalClean sReset1 ∧
      (∀ gv ∈ sReset1.globVals, ∀ b ∈ sReq1.arenas.filter (fun b => b.2.2 == 1),
        ¬ (b.1 ≤ gv.2.toNat ∧ gv.2.toNat < b.1 + b.2.1)) ∧
      (∀ gv ∈ sReset1.globVals, sReset1.mem gv.2 = sReq1.mem gv.2) :=
  session_reset_preserves_globals sample_sReq1_clean rfl rfl rfl rfl

theorem sample_trace_reach : SessionReach sampleHandlers sInit sShutdown := by
  have hClean0 : GlobalClean sReq0 := ⟨fun _ _ ⟨_, hb, _⟩ => by cases hb, rfl⟩
  have hStep1 : SessionStep sampleHandlers sInit sReq0 :=
    .initOk rfl rfl hClean0
  have hStep2 : SessionStep sampleHandlers sReq0 sReq1 :=
    .reqCall hReq rfl (List.mem_cons.mpr (Or.inl rfl)) rfl rfl
      (fun _ hb => by cases hb) rfl
      sample_sReq1_clean.1
  have hStep3 : SessionStep sampleHandlers sReq1 sReset1 :=
    .arenaReset 1 rfl rfl rfl rfl rfl rfl
  have hStep4 : SessionStep sampleHandlers sReset1 sReq2 :=
    .reqCall hReq rfl (List.mem_cons.mpr (Or.inl rfl)) rfl rfl
      (fun _ hb => by
        have hemp : sReset1.arenas = [] := rfl
        rw [hemp] at hb
        cases hb) rfl
      (fun gv hgv => by
        have hg := List.mem_singleton.mp hgv
        subst hg
        exact not_in_single (by show 0x300008 < 0x500000; decide))
  have hStep5 : SessionStep sampleHandlers sReq2 sShutdown :=
    .bailoutToShutdown hBail rfl
      (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
      rfl rfl rfl rfl rfl
  exact .step (.step (.step (.step (.step .refl hStep1) hStep2) hStep3) hStep4) hStep5

theorem sample_trace_safe : GlobalClean sShutdown :=
  session_safe ⟨fun _ _ ⟨_, hb, _⟩ => by cases hb, rfl⟩ sample_trace_reach

private def ret : BitVec 32 := 0xd65f03c0#32
private def bl0 : BitVec 32 := 0x94000000#32
private def adrpX8_100k : BitVec 32 := 0x90000808#32
private def adrpX8_101k : BitVec 32 := 0xf00007e8#32

private def storeBadWords : List (BitVec 32) :=
  [bl0, adrpX8_100k, 0xf9000100#32, ret]

private def readCacheWords : List (BitVec 32) :=
  [adrpX8_101k, 0xf9400100#32, 0xb4000040#32, 0xb9400000#32, ret]

theorem arena_uaf_multi_witness :
    multiPhaseChk
      (mkState 0x100000#64 [(0x100000, storeBadWords), (0x101000, readCacheWords)] [] [(0x200000, 16), (0x400000, 64)])
      [ .run 0x100000#64 [] [.arenaAlloc 0 0x100000#64 bl0 0x100004#64 0x400000#64 64 1] 2 0x10000c#64,
        .resetArena 1 ]
      0x101000#64 [] [] 3 0x10100c#64 = true := by
  kernel_rfl

private def initBadWords : List (BitVec 32) :=
  [adrpX8_100k, 0xaa0803f4#32, 0xd2800029#32, 0xf9000289#32, bl0, 0xf9000680#32, ret]

private def modShutdownWords : List (BitVec 32) :=
  [adrpX8_101k, 0xf9400109#32, 0xb4000069#32, 0xf9400500#32, 0xb9400000#32, ret]

theorem bailout_init_multi_witness :
    multiPhaseChk
      (mkState 0x100000#64 [(0x100000, initBadWords), (0x101000, modShutdownWords)] [] [(0x200000, 16)])
      [ .bail 0x100000#64 [] [.bailout 4 0x100010#64 bl0] ]
      0x101000#64 [] [] 4 0x101010#64 = true := by
  kernel_rfl

end A64Safe.Ub.SessionTest

#print axioms A64Safe.Ub.SessionTest.sample_reset_preserves
#print axioms A64Safe.Ub.SessionTest.sample_trace_reach
#print axioms A64Safe.Ub.SessionTest.sample_trace_safe
#print axioms A64Safe.Ub.SessionTest.arena_uaf_multi_witness
#print axioms A64Safe.Ub.SessionTest.bailout_init_multi_witness
