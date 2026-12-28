import Leaf.CallStep

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Dest)
open A64Leaf (Code)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)

def sent (a : X64.State) : Loc X64.Reg → Option (BitVec 64)
  | .reg r => some (a.gprs r)
  | .mem off => X64.load64 a.mem (sp a + BitVec.ofNat 64 off)

structure Places (abi : Abi X64.Reg) : Prop where
  regs : ∀ q ∈ abi.args, Loc.reg X64.Reg.rsp ∉ q
  mems : ∀ q ∈ abi.args, ∀ off, Loc.mem off ∈ q → off + 8 ≤ abi.stack

structure Takes (M : Module) (abi : Abi X64.Reg) (g : FnId) (as : List Val) (a : X64.State) : Prop where
  head : ∃ h b, M.head? g = some h ∧ M.block? g 0 = some b ∧ h.hasBody = true ∧ h.variadic = false ∧
    b.params.map Prod.snd = h.params ∧ ArgsHeld (sent a) M.tab.types h.params as abi.args
  typed : Ir.ArgsOk M g as

structure Back (P : Prog X64.Reg) (M : Module) (f g : FnId) (sv : List (X64.Reg × Nat)) (m0 : Mem) (a0 a : X64.State)
    (ret : BitVec 64) (v : Option Val) (m : Mem) (b : X64.State) : Prop where
  pc : b.rip = ret
  sp : Leaf.X.sp b = Leaf.X.sp a
  regs : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r
  frame : InFrame P M f sv m0 a0 m b
  words : ∀ x : BitVec 64, (Leaf.X.sp a).toNat + (P.abi g).stack ≤ x.toNat → x.toNat + 8 ≤ P.top f (Leaf.X.sp a0).toNat →
    X64.load64 b.mem x = X64.load64 a.mem x
  value : ∃ h, M.head? g = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => Held (fun r => some (b.gprs r)) M.tab.types t v (P.abi g).ret
    | _, _ => False

structure Site (P : Prog X64.Reg) (f g : FnId) (sv : List (X64.Reg × Nat)) (a0 a : X64.State) (n : Nat) : Prop where
  code : ∃ rel, decodeAt P.code a.rip = some (.flow (.call rel), n) ∧ a.rip + BitVec.ofNat 64 n + rel = (P.body g).base
  align : (sp a).toNat % 16 = 0
  down : (sp a).toNat + (P.abi g).stack + 8 ≤ (sp a0).toNat
  saved : ∀ p ∈ sv, (sp a).toNat + (P.abi g).stack + 8 + p.2 ≤ (sp a0).toNat
  size : (sp a0).toNat + 8 ≤ (sp a).toNat + P.size f
  near : P.lo + 8 ≤ (sp a).toNat + P.guard
  back : P.loops g = false → (P.body g).inBounds (a.rip + BitVec.ofNat 64 n) 1 = false

section Turns

variable {P : Prog X64.Reg} {M : Module} {f g : FnId} {args as : List Val} {sv : List (X64.Reg × Nat)} {m0 m : Mem}
  {a0 a : X64.State} {n : Nat}

theorem call_here (hP : P.Ok) (E : Enter P M f args m0 a0) (F : InFrame P M f sv m0 a0 m a) (S : Site P f g sv a0 a n)
    (hq : Places (P.abi g)) (ho : (P.abi g).out = none) (A : Takes M (P.abi g) g as a) :
    ((sp a0).toNat - P.lo < P.size f + P.own g ∧ Fault P a) ∨
      ∃ b, X64.step a = .next b ∧ Enter P M g as m b ∧ (sp b).toNat - P.lo < (sp a0).toNat - P.lo ∧
        (sp a0).toNat - P.lo ≤ (sp b).toNat - P.lo + P.size f ∧
        ∀ v m' b', Leave P M g m b v m' b' → Back P M f g sv m0 a0 a (a.rip + BitVec.ofNat 64 n) v m' b' := by
  obtain ⟨rel, hd, htgt⟩ := S.code
  have hh := hP.hi
  have hgl := hP.low
  have hhi := E.high
  have hlo := E.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have s1 := S.down
  have s2 := S.size
  have s3 := S.near
  have h8 : (sp a - 8#64).toNat = (sp a).toNat - 8 := sub_toNat (k := 8) (by omega)
  by_cases hs : P.lo + 8 ≤ (sp a).toNat
  case neg =>
    have hx : P.InGuard (sp a - 8#64) := by unfold Prog.InGuard; omega
    exact .inl ⟨by omega, Fault.of (no_call F.mem.code rfl hd (F.mem.unmapped hx.1 hx.2)) hx⟩
  refine .inr ?_
  obtain ⟨b, D⟩ := do_call F.mem.code rfl hd (X64Leaf.mapped_iff.mpr (F.mem.mapped (by omega) (by omega) hh))
  have sb : sp b = sp a - 8#64 := by show b.gprs X64.Reg.rsp = _; rw [D.gprs, upd_same]
  have hregs : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r := by rw [D.gprs]; exact upd_saved (by decide)
  have Fb : InFrame P M f sv m0 a0 m b :=
    F.store hP hhi (by omega) (by omega) (fun p hp => by have := S.saved p hp; omega) D.mem hregs D.fs
  have hl : X64.load64 b.mem (sp b) = some (a.rip + BitVec.ofNat 64 n) := by rw [sb, D.mem]; exact load64_same _ _ _
  have htg : P.top g (sp b).toNat = (sp a).toNat + (P.abi g).stack := by unfold Prog.top; rw [sb]; omega
  have hsent : ∀ q ∈ (P.abi g).args, ∀ p ∈ q, sent a p = place b p := by
    intro q hq1 p hp
    cases p with
    | reg r =>
      show some (a.gprs r) = some (b.gprs r)
      rw [D.gprs, upd_other]
      rintro rfl
      exact hq.regs q hq1 hp
    | mem off =>
      have h1 := hq.mems q hq1 off hp
      have e1 : sp b + BitVec.ofNat 64 (8 + off) = sp a + BitVec.ofNat 64 off := by
        rw [sb]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have e2 : (sp a + BitVec.ofNat 64 off).toNat = (sp a).toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      show X64.load64 a.mem _ = X64.load64 b.mem _
      rw [e1, D.mem, load64_other (.inr (by omega)) (by omega) (by omega)]
  refine ⟨b, D.step, ?_, by rw [sb]; omega, by rw [sb]; omega, fun v m' b' L => ?_⟩
  · obtain ⟨h, b0, h1, h2, h3, h4, h6, h7⟩ := A.head
    refine ⟨⟨h, b0, h1, h2, h3, h4, h6, args_congr h7 hsent⟩, A.typed, D.rip.trans htgt, by rw [sb]; have := S.align; omega,
      by rw [sb]; omega, by rw [htg]; omega, Fb.mem.less (by rw [htg]; omega), fun hq1 r hr => ?_, ⟨fun r hr => (by rw [ho] at hr; cases hr), fun x hx => ?_⟩, Fb.block E.block⟩
    · rw [hl] at hr
      cases hr
      exact S.back hq1
    · obtain ⟨r, hr, _⟩ := hx
      rw [ho] at hr
      cases hr
  · have hs' : P.lo ≤ (sp b).toNat := by rw [sb]; omega
    refine ⟨?_, ?_, fun r hr => (L.regs r hr).trans (hregs r hr), Fb.call hP hhi L ho hs' (by omega)
      (fun p hp => by have := S.saved p hp; omega), fun x hx1 hx2 => ?_, ?_⟩
    · have h1 := L.pc
      rw [hl] at h1
      exact (Option.some.inj h1).symm
    · rw [L.sp, sb, BitVec.sub_add_cancel]
    · rw [L.word hP Fb.mem hhi ho hs' (by omega) hx2, D.mem, load64_other (.inr (by omega)) (by omega) (by omega)]
    · obtain ⟨h, h1, h2⟩ := L.value
      refine ⟨h, h1, ?_⟩
      rw [ho] at h2
      exact h2

theorem turn_call {W : World} {calls : FnId → List FnId} {R : Ir.State → X64.State → Prop} {s t : Ir.State}
    {a1 : X64.State} {d : Dest} {fr : Ir.Frame} (hP : P.Ok) (E : Enter P M f args m0 a0) (hr : Ir.Runs W M s [] t)
    (hc : AtCall W.toFixed M t g as d [fr]) (hf : fr.fn = f) (hg : g ∈ calls f) (hm : Reach (contract P M) a1 a)
    (F : InFrame P M f sv m0 a0 t.mem a) (S : Site P f g sv a0 a n) (hq : Places (P.abi g)) (ho : (P.abi g).out = none)
    (A : Takes M (P.abi g) g as a)
    (hR : ∀ v m' b, Back P M f g sv m0 a0 a (a.rip + BitVec.ofNat 64 n) v m' b →
      R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b) : Turn (contract P M) W M calls f args m0 a0 R s a1 := by
  rcases call_here hP E F S hq ho A with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
  · exact .full t g as d fr a hr hc hf h1 hm h2
  · exact .call t g as d fr b hr hc hf hg (Moves.of_goes hm h1) ⟨h2, h3, h4, fun _ _ _ v m' b' _ _ L => hR v m' b' (h5 v m' b' L)⟩

end Turns

end Leaf.X
