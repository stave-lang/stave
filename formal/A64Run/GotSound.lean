import A64Run.TableSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

variable {img : Mem} {base : BitVec 64} {callee data : Nat → BitVec 64} {u : Fn} {s0 : State}

theorem dword_loaded {s : State} {a v : BitVec 64} (h : dwordAt img a = some v) (hm : ∀ x b, img x = some b → s.mem x = some b) :
    readMem s .x a = some v := by
  have h5 := ld64_shift img s 0#64 a v h (fun x b hx => by rw [BitVec.zero_add]; exact hm x b hx)
  rwa [BitVec.zero_add] at h5

theorem page_spot (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b) (hpl : Placed img base u.code callee data)
    {pc k : Nat} {rd : Reg} {w : BitVec 32} {imm : BitVec 21} (hslot : u.code[pc]? = some (.page rd k)) (hw : wordAt img (pcOf base pc) = some w)
    (hd : decode w = some (.adrp rd imm)) : pageOf (pcOf base pc) + (imm.signExtend 64 <<< 12) = spotV s0 (.pg pc) := by
  show _ = pageAt s0 pc
  unfold pageAt
  rw [hentry, word_loaded hw hcode, Option.bind_some, hd]

theorem gotLo_step (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b) (hpl : Placed img base u.code callee data)
    {pc i g k : Nat} {rt rn : Reg} {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b) (hal : s.pc.toNat % 4 = 0) (hpc : s.pc = pcOf base pc)
    (hslot : u.code[pc]? = some (.gotLo rt rn g k)) (hkey : pageKey u i = some g) (hrn : rn ≠ 31#5) (hv : gpr s rn.toNat = spotV s0 (.pg i)) :
    step s = .next (advance (s.writeGpr rt .x (data k))) := by
  obtain ⟨w, imm, g1, g2, g3, g4⟩ := hpl pc _ hslot
  have hload := word_loaded g1 hs
  rw [← hpc] at hload
  have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
  have hbase : s.readGprSp rn .x = pageOf (data g) := by
    rw [readGprSp_eq _ _ _ hrn, readGpr_eq, ← pageAt_key hentry hcode hpl hkey]
    exact hv
  have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (data g, none) := by
    simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
    rw [show imm.setWidth 64 <<< MemWidth.scale .x = data g &&& 0xfff#64 from g3, page_low']
  exact (next1_word hal hload g2).trans (ldr_exec haddr rfl (dword_loaded g4 hs) w)

end A64Run
