import X64Leaf.Sim.Source
import IrGate.Stages
import IrArms.Real
import IrWf.Real

set_option autoImplicit false

namespace X64Leaf.Sim

open A64Leaf (Code TrapEnv CheckConfig initLeafIrState ValRep)

structure Entry (I : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem)
    (a0 : X64.State) : Prop where
  args : ∃ h, I.head? f = some h ∧ h.params.length = args.length ∧
    ∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64), h.params[k]? = some t → args[k]? = some v →
      L.argWord a0 h.params.length k = some w → ValRep I.tab.types t v w
  layout : L.Ok c
  mem : MemRel L c m0 a0.mem
  pc : a0.rip = c.base
  sp : a0.gprs X64.Reg.rsp = L.entrySp
  retOut : c.inBounds (retAddr L a0) 1 = false
  fs : a0.fs = L.thread

theorem Entry.of_rel {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem}
    {a0 : X64.State} (h : EntryRelX64 M f L c args m0 a0) : Entry M f L c args m0 a0 := by
  obtain ⟨hd, b, H⟩ := h.head
  exact ⟨⟨hd, H.head, H.count, H.args⟩, h.layout, h.mem, h.pc, h.sp, h.retOut, h.fs⟩

def Returns (W : Ir.World) (I : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 : X64.State) (s : Ir.State) : Prop :=
  ∃ v n m a', Ir.Ends W I s [] (.ret v n) ∧ n.Less m ∧ MemAgree n a'.mem ∧
    ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ ExitRelX64 I f L c a0 v m a'

def Traps (W : Ir.World) (I : Ir.Module) (L : Layout) (c : Code) (tenv : TrapEnv) (a0 : X64.State)
    (s : Ir.State) : Prop :=
  ∃ kind site n m a' t, Ir.Ends W I s [] (.trap kind site n) ∧ n.Less m ∧
    ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ runTrapStub c tenv a' = some t ∧
    TrapRelX64 tenv L c a0 kind site m t

inductive Matched (W : Ir.World) (I : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 : X64.State) (s : Ir.State) : Prop where
  | wrong : GoesWrong W I s → Matched W I f L c tenv a0 s
  | returns : Returns W I f L c tenv a0 s → Matched W I f L c tenv a0 s
  | traps : Traps W I L c tenv a0 s → Matched W I f L c tenv a0 s
  | forever : Ir.Forever W I s → ForeverStop (leafStop c tenv (retAddr L a0)) a0 → Matched W I f L c tenv a0 s

theorem memAgree_less {n m : Ir.Mem} {g : X64.MemFn} (h : n.Less m) (k : MemAgree m g) : MemAgree n g := by
  intro r hr i hi
  obtain ⟨h1, h2⟩ := k r (h.2.1 r hr) i hi
  exact ⟨h1, fun b hb => h2 b (h.1 _ _ hb)⟩

theorem Entry.ok {I : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem}
    {a0 : X64.State} (h : Entry I f L c args m0 a0)
    (few : ∀ hd, I.head? f = some hd → hd.params.length ≤ argRegs.length + L.frame.holes.length) : Ir.ArgsOk I f args := by
  obtain ⟨hd, h1, h2, h3⟩ := h.args
  refine ⟨hd, h1, h2, fun i t v ht hv => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp ht).1
  obtain ⟨w, hw⟩ := argWord_some (a0 := a0) hi (few hd h1)
  have := h3 i t v w ht hv hw
  unfold ValRep at this
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has
  split at this <;> simp_all

theorem exit_back {I M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {a0 a' : X64.State} {v : Option Ir.Val}
    {m : Ir.Mem} (tab : I.tab = M.tab) (hh : I.head? f = M.head? f)
    (k : ExitRelX64 M f L c a0 v m a') : ExitRelX64 I f L c a0 v m a' := by
  refine ⟨k.pc, k.sp, k.regs, k.mem, ?_, k.fs⟩
  rw [hh, tab]
  exact k.value

theorem matched_from (G : Goals) {Z : Ir.Starts} {cfg : CheckConfig} {W : Ir.World} {I M : Ir.Module} {f : Ir.FnId}
    {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (ref : Ir.RefinesFrom Z W I M) (z : Z f args m0) (hck : checkLeafX64 cfg M c hint tenv f = .ok ())
    (hL : L.frame = frameOfHint hint) (hE : Entry I f L c args m0 a0) :
    ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s := by
  obtain ⟨⟨hd, b0, S⟩, _⟩ := accepted_parts hck
  have S : Shape M f L.frame.holes.length hd b0 := by rw [hL]; exact S
  obtain ⟨hd', h1, h2, h3⟩ := hE.args
  cases S.head.symm.trans (ref.head f args m0 hd' z h1)
  have hR : EntryRelX64 M f L c args m0 a0 :=
    ⟨⟨hd, b0, S.entry h2 (ref.tab ▸ h3)⟩, hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut, hE.fs⟩
  have hOk : Ir.ArgsOk I f args := hE.ok fun x hx => by cases h1.symm.trans hx; exact S.few
  obtain ⟨ch, s, hs, F⟩ := ref.run f args m0 ⟨false, [], fun _ => 0⟩ _ z hOk hE.mem.ok (entry_start hR _ rfl)
  refine ⟨ch, s, hs, ?_⟩
  cases machine_run_of G (W := W) hck hL hR with
  | wrong h =>
    obtain ⟨w, h⟩ := h
    rcases F.ends _ _ h with ⟨e, he, hless⟩ | hw
    · obtain ⟨w', rfl⟩ := Ir.End.Less.of_wrong hless
      exact .wrong ⟨w', he⟩
    · exact .wrong (wrong_nil hw)
  | ends e h hnw hr =>
    rcases F.ends _ _ h with ⟨e', he, hless⟩ | hw
    · cases e with
      | wrong w => exact absurd rfl (hnw w)
      | ret v m =>
        obtain ⟨a', h4, h5⟩ := hr
        have h5 := exit_back ref.tab (h1.trans S.head.symm) h5
        cases e' with
        | wrong w => exact .wrong ⟨w, he⟩
        | trap => cases hless
        | ret v' n =>
          obtain ⟨rfl, hless⟩ := hless
          exact .returns ⟨_, n, m, a', he, hless, memAgree_less hless h5.mem.agree, h4, h5⟩
      | trap kind site m =>
        obtain ⟨a', t, h4, h5, h6⟩ := hr
        cases e' with
        | wrong w => exact .wrong ⟨w, he⟩
        | ret => cases hless
        | trap kind' site' n =>
          obtain ⟨rfl, rfl, hless⟩ := hless
          exact .traps ⟨_, _, n, m, a', t, he, hless, h4, h5, h6⟩
    · exact .wrong (wrong_nil hw)
  | forever h hm =>
    rcases F.loops _ _ (.here _) h with ⟨s', hs', hv⟩ | hw
    · exact .forever (forever_back hs' rfl hv) hm
    · exact .wrong (wrong_nil hw)

theorem matched (G : Goals) {cfg : CheckConfig} {W : Ir.World} {I M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (ref : Ir.Refines W I M) (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : Entry I f L c args m0 a0) :
    ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s :=
  matched_from G (Ir.RefinesOn.from_ (Z := fun _ _ _ => True) ref fun _ _ _ _ => trivial) trivial hck hL hE

theorem source_sound (G : Goals) {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck Ir.Gate.stages ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (cfg : CheckConfig) (W : Ir.World) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
        (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State),
        checkLeafX64 cfg (r.last I Ms) c hint tenv f = .ok () → L.frame = frameOfHint hint →
        Entry I f L c args m0 a0 →
        ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s := by
  obtain ⟨I, Ms, h1, _⟩ := Ir.Gate.checked h
  refine ⟨I, Ms, h1, fun cfg W f c hint tenv L args m0 a0 hck hL hE => ?_⟩
  obtain ⟨I', Ms', h1', ref⟩ := Ir.Gate.irproof_sound h W
  cases h1.symm.trans h1'
  exact matched G ref hck hL hE

theorem source_sound_mixed (G : Goals) {on : List Nat} {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck (Ir.Gate.mixed on 0 Ir.Gate.stages Ir.Gate.wide) ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (Z : Ir.Starts) (W : Ir.World), Ir.Gate.Assumed on Ir.Gate.wide (r.texts 0 I Ms) Z W →
      ∀ (cfg : CheckConfig) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (L : Layout)
        (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State),
        checkLeafX64 cfg (r.last I Ms) c hint tenv f = .ok () → L.frame = frameOfHint hint →
        Entry I f L c args m0 a0 → Ir.Gate.Promised on Ir.Gate.wide (r.texts 0 I Ms) f → Z f args m0 →
        ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s := by
  obtain ⟨I, Ms, h1, h2⟩ := Ir.Gate.irproof_mixed_all h
  exact ⟨I, Ms, h1, fun Z W hA cfg f c hint tenv L args m0 a0 hck hL hE hf hZ =>
    matched_from G (h2 Z W hA) ⟨hZ, hf⟩ hck hL hE⟩

structure Promise (W : Ir.World) (I : Ir.Module) (s : Ir.State) (P : Option Ir.Val → Ir.Mem → Prop) : Prop where
  right : ¬ GoesWrong W I s
  ends : ¬ Ir.Forever W I s
  calm : ∀ kind site n, ¬ Ir.Ends W I s [] (.trap kind site n)
  holds : ∀ v n, Ir.Ends W I s [] (.ret v n) → P v n

theorem promise_kept {W : Ir.World} {I : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {tenv : TrapEnv}
    {a0 : X64.State} {s : Ir.State} {P : Option Ir.Val → Ir.Mem → Prop}
    (h : Matched W I f L c tenv a0 s) (p : Promise W I s P) :
    ∃ v n m a', P v n ∧ n.Less m ∧ MemAgree n a'.mem ∧
      ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ ExitRelX64 I f L c a0 v m a' := by
  cases h with
  | wrong h => exact (p.right h).elim
  | returns h => obtain ⟨v, n, m, a', h1, h2, h3, h4, h5⟩ := h; exact ⟨v, n, m, a', p.holds v n h1, h2, h3, h4, h5⟩
  | traps h => obtain ⟨kind, site, n, _, _, _, h, _⟩ := h; exact (p.calm kind site n h).elim
  | forever h _ => exact (p.ends h).elim

theorem source_promise (G : Goals) {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck Ir.Gate.stages ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (cfg : CheckConfig) (W : Ir.World) (f : Ir.FnId) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
        (L : Layout) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State) (P : Option Ir.Val → Ir.Mem → Prop),
        checkLeafX64 cfg (r.last I Ms) c hint tenv f = .ok () → L.frame = frameOfHint hint →
        Entry I f L c args m0 a0 →
        (∀ ch s, Ir.start I ch f args m0 = some s → Promise W I s P) →
        ∃ v n m a', P v n ∧ n.Less m ∧ MemAgree n a'.mem ∧
          ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ ExitRelX64 I f L c a0 v m a' := by
  obtain ⟨I, Ms, h1, h2⟩ := source_sound G h
  refine ⟨I, Ms, h1, fun cfg W f c hint tenv L args m0 a0 P hck hL hE hP => ?_⟩
  obtain ⟨ch, s, hs, hm⟩ := h2 cfg W f c hint tenv L args m0 a0 hck hL hE
  exact promise_kept hm (hP ch s hs)

end X64Leaf.Sim
