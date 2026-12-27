import X64Leaf.Sound
import X64Leaf.Sim.Gate

set_option autoImplicit false

namespace X64Leaf.Source

open A64Leaf (Code TrapEnv CheckConfig)
open Sim (Matched Entry Promise)

theorem source_sound {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck Ir.Gate.stages ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (cfg : CheckConfig) (W : Ir.World) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
        (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State),
        checkLeafX64 cfg (r.last I Ms) c hint tenv f = .ok () → L.frame = frameOfHint hint →
        Entry I f L c args m0 a0 →
        ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s :=
  Sim.source_sound goals h

theorem source_sound_mixed {on : List Nat} {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck (Ir.Gate.mixed on 0 Ir.Gate.stages Ir.Gate.wide) ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (Z : Ir.Starts) (W : Ir.World), Ir.Gate.Assumed on Ir.Gate.wide (r.texts 0 I Ms) Z W →
      ∀ (cfg : CheckConfig) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (L : Layout)
        (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State),
        checkLeafX64 cfg (r.last I Ms) c hint tenv f = .ok () → L.frame = frameOfHint hint →
        Entry I f L c args m0 a0 → Ir.Gate.Promised on Ir.Gate.wide (r.texts 0 I Ms) f → Z f args m0 →
        ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s :=
  Sim.source_sound_mixed goals h

theorem source_promise {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck Ir.Gate.stages ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (cfg : CheckConfig) (W : Ir.World) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
        (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State) (P : Option Ir.Val → Ir.Mem → Prop),
        checkLeafX64 cfg (r.last I Ms) c hint tenv f = .ok () → L.frame = frameOfHint hint →
        Entry I f L c args m0 a0 →
        (∀ ch s, Ir.start I ch f args m0 = some s → Promise W I s P) →
        ∃ v n m a', P v n ∧ n.Less m ∧ MemAgree n a'.mem ∧
          ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ ExitRelX64 I f L c a0 v m a' :=
  Sim.source_promise goals h

end X64Leaf.Source
