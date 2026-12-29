import CveLogic.Base
import CveLogic.Lane1Spec
import Invariants
import Core.Once

set_option autoImplicit false

namespace CveLogic.Lane1

theorem cve_2026_67277_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_67277_vuln_model, cve_2026_67277_fixed_model⟩
      cve_2026_67277_pre
      cve_2026_67277_spec := by
  refine CveLogic.exhibits_of_witness (false, true, 128, 64) trivial ?_ ?_
  · intro h
    have hv : cve_2026_67277_vuln_model (false, true, 128, 64) = true := by rfl
    exact Bool.false_ne_true (h.mp hv).1
  · intro y _
    rcases y with ⟨primaryAuthed, relatedReq, minPkt, maxPkt⟩
    unfold cve_2026_67277_fixed_model cve_2026_67277_spec
    simp only [Bool.and_eq_true, CveLogic.authTransitionOk_iff, decide_eq_true_eq]
    cases relatedReq <;> simp

theorem cve_2022_0492_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2022_0492_vuln_model, cve_2022_0492_fixed_model⟩
      cve_2022_0492_pre
      cve_2022_0492_spec := by
  refine CveLogic.exhibits_of_witness (1, 3, false) trivial ?_ ?_
  · intro h
    have hv : cve_2022_0492_vuln_model (1, 3, false) = true := by decide
    exact Bool.false_ne_true (h.mp hv).2
  · intro y _
    rcases y with ⟨flags, requiredMask, inInitNs⟩
    unfold cve_2022_0492_fixed_model cve_2022_0492_spec
    simp only [Bool.and_eq_true]

theorem cve_2023_38035_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2023_38035_vuln_model, cve_2023_38035_fixed_model⟩
      cve_2023_38035_pre
      cve_2023_38035_spec := by
  refine CveLogic.exhibits_of_witness (false, 1, 3, true) trivial ?_ ?_
  · intro h
    have hv : cve_2023_38035_vuln_model (false, 1, 3, true) = true := by decide
    exact Bool.false_ne_true (h.mp hv).1
  · intro y _
    rcases y with ⟨authed, roleBits, requiredRoleMask, routeIsAdmin⟩
    unfold cve_2023_38035_fixed_model cve_2023_38035_spec
    cases routeIsAdmin
    · simp
    · simp only [ite_true, CveLogic.authTransitionOk_iff]
      cases CveLogic.AllBitsSet roleBits requiredRoleMask <;> simp

theorem cve_2023_50224_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2023_50224_vuln_model, cve_2023_50224_fixed_model⟩
      cve_2023_50224_pre
      cve_2023_50224_spec := by
  refine CveLogic.exhibits_of_witness (false, true, 1) trivial ?_ ?_
  · intro h
    have hv : cve_2023_50224_vuln_model (false, true, 1) = true := by decide
    rcases h.mp hv with hpriv | htok
    · exact absurd hpriv (by decide)
    · exact Bool.false_ne_true htok
  · intro y _
    rcases y with ⟨hasVerifiedToken, _, endpointPriv⟩
    unfold cve_2023_50224_fixed_model cve_2023_50224_spec
    by_cases hp : endpointPriv = 0
    · simp [hp]
    · simp [hp, CveLogic.authTransitionOk_iff]

theorem cve_2023_50224_spoof_invariant (hasVerifiedToken h1 h2 : Bool) (endpointPriv : UInt32) :
    cve_2023_50224_fixed_model (hasVerifiedToken, h1, endpointPriv) =
      cve_2023_50224_fixed_model (hasVerifiedToken, h2, endpointPriv) := by
  rfl

theorem cve_2026_67277_once_ready_bridge {T : Type}
    {ts ts' : List (Core.Once.Call T)} {d : Core.Once.Desk T}
    (h : Core.Once.Calls ts) (ht : Threads.Turns Core.Once.new ts d ts')
    {i : Nat} (hr : ts'[i]? = some .read) (minPkt maxPkt : UInt32) :
    cve_2026_67277_fixed_model (decide (d.word = 3), true, minPkt, maxPkt) =
      decide (minPkt ≤ maxPkt) ∧
    ∃ v, d.slot = some v := by
  obtain ⟨hword, hslot⟩ := Core.Once.read_only_when_ready h ht hr
  refine ⟨?_, hslot⟩
  simp [cve_2026_67277_fixed_model, CveLogic.AuthTransitionOk, hword]

theorem cve_2026_67277_once_panic_denied_bridge {T : Type}
    {ts ts' : List (Core.Once.Call T)} {d : Core.Once.Desk T}
    (h : Core.Once.Calls ts) (ht : Threads.Turns Core.Once.new ts d ts')
    (hp : d.word = 4) (minPkt maxPkt : UInt32) {i : Nat} :
    cve_2026_67277_fixed_model (decide (d.word = 3), true, minPkt, maxPkt) = false ∧
    ts'[i]? ≠ some .read ∧ ∀ v, ts'[i]? ≠ some (.gave v) := by
  refine ⟨?_, Core.Once.a_panic_leaves_no_value h ht hp⟩
  simp [cve_2026_67277_fixed_model, CveLogic.AuthTransitionOk, hp]

theorem cve_2023_50224_invariants_token_reload_bridge
    {m0 m1 m2 m3 : Model.Mem} {p q : Model.Ptr} {t : Model.Tag} {v w : Nat}
    {es : List Invariants.Event}
    (h1 : m0.read p = some (v, m1)) (hd : Invariants.events m1 es = some m2)
    (h2 : m2.read q = some (w, m3)) (hq : Model.Above t q.tag)
    (hb : q.block = p.block) (ho : q.off = p.off)
    (ht : m0.permAt p.block p.off t = some .frozen)
    (spoofedLocalHdr : Bool) (endpointPriv : UInt32) :
    cve_2023_50224_fixed_model (decide (w = 1), spoofedLocalHdr, endpointPriv) =
      cve_2023_50224_fixed_model (decide (v = 1), spoofedLocalHdr, endpointPriv) := by
  have heq : w = v := Invariants.reload_shared h1 hd h2 hq hb ho ht
  rw [heq]

theorem cve_2023_38035_invariants_role_reload_bridge
    {m0 m1 m2 m3 : Model.Mem} {p q : Model.Ptr} {t : Model.Tag} {v w : Nat}
    {es : List Invariants.Event}
    (h1 : m0.read p = some (v, m1)) (hd : Invariants.events m1 es = some m2)
    (h2 : m2.read q = some (w, m3)) (hq : Model.Above t q.tag)
    (hb : q.block = p.block) (ho : q.off = p.off)
    (ht : m0.permAt p.block p.off t = some .frozen)
    (authed : Bool) (requiredRoleMask : UInt32) (routeIsAdmin : Bool) :
    cve_2023_38035_fixed_model (authed, UInt32.ofNat w, requiredRoleMask, routeIsAdmin) =
      cve_2023_38035_fixed_model (authed, UInt32.ofNat v, requiredRoleMask, routeIsAdmin) := by
  have heq : w = v := Invariants.reload_shared h1 hd h2 hq hb ho ht
  rw [heq]

theorem cve_2022_0492_invariants_sealed_persists
    {m m' : Model.Mem} {es : List Invariants.Event} {b o : Nat} {u : Model.Tag}
    (hd : Invariants.events m es = some m') (hs : Invariants.Sealed m b o u) :
    Invariants.Sealed m' b o u :=
  Invariants.sealed_events hd hs

end CveLogic.Lane1
