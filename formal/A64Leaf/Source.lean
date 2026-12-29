import A64Leaf.Forever
import IrGate.Stages
import IrArms.Real
import IrWf.Real

set_option autoImplicit false

namespace A64Leaf.Source

theorem forever_back {W : Ir.World} {M : Ir.Module} {s s' : Ir.State} {tr : List Ir.Event}
    (h : Ir.Runs W M s tr s') (ht : tr = []) (k : Ir.Forever W M s') : Ir.Forever W M s := by
  induction h with
  | here => exact k
  | @more a t1 b t2 c hab _ ih =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ht
    obtain ⟨g, h0, hg⟩ := ih rfl k
    refine ⟨fun i => match i with | 0 => a | i + 1 => g i, rfl, fun i => ?_⟩
    cases i with
    | zero => show Ir.Step W M a [] (g 0); rw [h0]; exact hab
    | succ i => exact hg i

section Accepted

structure Shape (M : Ir.Module) (f : Ir.FnId) (spots : Nat) (h : Ir.Head) (bs : Array Ir.Block) (b0 : Ir.Block) : Prop where
  head : M.head? f = some h
  body : M.body? f = some bs
  first : bs[0]? = some b0
  variadic : h.variadic = false
  altstack : h.altstack = false
  hasBody : h.hasBody = true
  params : b0.params.map Prod.snd = h.params
  slots : Ir.slotLays M.tab.types b0 = []
  few : h.params.length ≤ 9 + spots
  scalar : ∀ t ∈ h.params, isScalarTy M.tab.types t = true
  ret : ∀ t, h.ret = some t → isScalarTy M.tab.types t = true

theorem unless_ok {α : Type} {p : Bool} {e : Refusal} {k : Except Refusal α} {v : α}
    (h : (if p = true then Except.error e else k) = .ok v) : p = false ∧ k = .ok v := by
  cases p
  · exact ⟨rfl, by simpa using h⟩
  · simp at h

theorem not_false {b : Bool} (h : (!b) = false) : b = true := by cases b <;> simp_all

theorem resolveCuts_shape {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {p : FrameMode × List CutSpec} (hres : resolveCuts M c hint tenv f = .ok p) :
    ∃ h bs b0, Shape M f hint.frameMode.holes.length h bs b0 := by
  unfold resolveCuts at hres
  dsimp (config := { zeta := true, zetaHave := true }) only at hres
  cases hhd : M.head? f with
  | none => rw [hhd] at hres; cases hres
  | some hd =>
  cases hbd : M.body? f with
  | none => rw [hhd, hbd] at hres; cases hres
  | some bs =>
  rw [hhd, hbd] at hres
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hres
  have hres := (unless_ok hres).2
  obtain ⟨hv, hres⟩ := unless_ok hres
  obtain ⟨ha, hres⟩ := unless_ok hres
  obtain ⟨hb, hres⟩ := unless_ok hres
  have hlim := argLimit_le hint
  by_cases h5 : hd.params.length > argLimit hint
  · rw [ite_eq_left h5] at hres; cases hres
  rw [ite_eq_right h5] at hres
  obtain ⟨hp, hres⟩ := unless_ok hres
  have rest : ∀ {k : Except Refusal (FrameMode × List CutSpec)},
      (match hd.ret with
        | some rt => if (!isScalarTy M.tab.types rt) = true then
            Except.error (Refusal.unsupportedAbi "non-scalar return") else k
        | none => k) = .ok p →
      (∀ t, hd.ret = some t → isScalarTy M.tab.types t = true) ∧ k = .ok p := by
    intro k h
    cases hr : hd.ret with
    | none => rw [hr] at h; exact ⟨fun _ h => (nomatch h), h⟩
    | some rt =>
      rw [hr] at h
      obtain ⟨h1, h2⟩ := unless_ok h
      exact ⟨fun t ht => by cases ht; exact not_false h1, h2⟩
  obtain ⟨hr, hres⟩ := rest hres
  cases h0 : bs[0]? with
  | none => rw [h0] at hres; cases hres
  | some b0 =>
  rw [h0] at hres
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hres
  obtain ⟨hq, hres⟩ := unless_ok hres
  obtain ⟨hs, _⟩ := unless_ok hres
  exact ⟨hd, bs, b0, {
    head := hhd
    body := hbd
    first := h0
    variadic := hv
    altstack := ha
    hasBody := not_false hb
    params := by
      cases h : (b0.params.map Prod.snd == hd.params)
      · simp only [bne, h, Bool.not_false] at hq; cases hq
      · exact eq_of_beq h
    slots := List.isEmpty_iff.mp (not_false hs)
    few := by omega
    scalar := List.all_eq_true.mp (not_false hp)
    ret := hr }⟩

theorem accepted_shape {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkLeaf cfg M c hint tenv f = .ok ()) : ∃ hd bs b0, Shape M f hint.frameMode.holes.length hd bs b0 := by
  obtain ⟨M', hM, h⟩ := accepted_closed h
  have C := close_same hM
  unfold checkClosed checkClosedAt at h
  obtain ⟨⟨fm, cuts⟩, h1, _⟩ := except_bind_ok h
  obtain ⟨hd, bs', b', S⟩ := resolveCuts_shape h1
  have hb' : M'.block? f 0 = some b' := by
    unfold Ir.Module.block?
    rw [S.body]
    exact S.first
  obtain ⟨b, hb, hp, hi⟩ := C.first b' hb'
  unfold Ir.Module.block? at hb
  cases hbs : M.body? f with
  | none => rw [hbs] at hb; cases hb
  | some bs =>
    rw [hbs] at hb
    have hs := S.slots
    have hsc := S.scalar
    have hr := S.ret
    rw [C.tab] at hs hsc hr
    refine ⟨hd, bs, b, C.head.symm.trans S.head, hbs, hb, S.variadic, S.altstack, S.hasBody, by rw [← hp]; exact S.params,
      ?_, S.few, hsc, hr⟩
    unfold Ir.slotLays at hs ⊢
    rw [← hi]
    exact hs

end Accepted

structure Entry (I : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem)
    (a0 : A64.State) : Prop where
  args : ∃ h, I.head? f = some h ∧ h.params.length = args.length ∧
    ∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val), h.params[k]? = some t → args[k]? = some v →
      ValRep I.tab.types t v (L.argWord a0 h.params.length k)
  lr : c.inBounds (readReg a0 A64.Reg.lr) 1 = false
  memOk : m0.Ok
  layout : L.Ok c
  apart : DisjointMem L m0
  code : CodeLoaded c a0
  text : CodeMatchesText c m0
  frame : Homed I.tab.target L a0
  mem : MemAgree m0 a0
  pc : a0.pc = c.base
  sp : a0.sp = L.entrySp

def Returns (W : Ir.World) (I : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 : A64.State) (s : Ir.State) : Prop :=
  ∃ v n m k a', Ir.Ends W I s [] (.ret v n) ∧ n.Less m ∧ MemAgree n a' ∧
    A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ ExitRel I f L c a0 v m a'

def Traps (W : Ir.World) (I : Ir.Module) (L : Layout) (c : Code) (tenv : TrapEnv) (a0 : A64.State)
    (s : Ir.State) : Prop :=
  ∃ kind site n m k t, Ir.Ends W I s [] (.trap kind site n) ∧ n.Less m ∧
    A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t ∧ TrapRel tenv L c a0 kind site m t

def Matched (W : Ir.World) (I : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv)
    (a0 : A64.State) (s : Ir.State) : Prop :=
  GoesWrong W I s ∨ Returns W I f L c tenv a0 s ∨ Traps W I L c tenv a0 s ∨
    (Ir.Forever W I s ∧ RunsForever c tenv a0 a0)

theorem memAgree_less {n m : Ir.Mem} {a : A64.State} (h : n.Less m) (k : MemAgree m a) : MemAgree n a := by
  intro r hr i hi
  obtain ⟨h1, h2⟩ := k r (h.2.1 r hr) i hi
  exact ⟨h1, fun b hb => h2 b (h.1 _ _ hb)⟩

theorem exit_back {I M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {a0 a' : A64.State} {v : Option Ir.Val}
    {m : Ir.Mem} {h : Ir.Head} (tab : I.tab = M.tab) (hI : I.head? f = some h) (hM : M.head? f = some h)
    (k : ExitRel M f L c a0 v m a') : ExitRel I f L c a0 v m a' := by
  obtain ⟨h', h1, h2⟩ := k
  cases hM.symm.trans h1
  exact ⟨h, hI, by rw [tab]; exact h2⟩

theorem exit_agree {I : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {a0 a' : A64.State} {v : Option Ir.Val}
    {m : Ir.Mem} (k : ExitRel I f L c a0 v m a') : MemAgree m a' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := k
  exact h

theorem Entry.ok {I : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem}
    {a0 : A64.State} (h : Entry I f L c args m0 a0) : Ir.ArgsOk I f args := by
  obtain ⟨hd, h1, h2, h3⟩ := h.args
  refine ⟨hd, h1, h2, fun i t v ht hv => ?_⟩
  have := h3 i t v ht hv
  unfold ValRep at this
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has
  split at this <;> simp_all

theorem Entry.rel {Z : Ir.Starts} {W : Ir.World} {I M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code}
    {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} (h : Entry I f L c args m0 a0) (ref : Ir.RefinesFrom Z W I M)
    (z : Z f args m0) {hd : Ir.Head} {bs : Array Ir.Block} {b0 : Ir.Block} (S : Shape M f L.frameMode.holes.length hd bs b0) :
    I.head? f = some hd ∧ EntryRel M f L c args m0 a0 := by
  obtain ⟨hd', h1, h2, h3⟩ := h.args
  cases S.head.symm.trans (ref.head f args m0 hd' z h1)
  refine ⟨h1, hd, b0, S.head, ?_, S.variadic, S.altstack, S.hasBody, S.params, S.slots, h2, S.few, S.scalar, S.ret,
    h.lr, h.memOk, h.layout, h.apart, h.code, h.text, ref.tab ▸ h.frame, h.mem, h.pc, h.sp, ref.tab ▸ h3⟩
  unfold Ir.Module.block?
  rw [S.body]
  exact S.first

theorem Entry.of_rel {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem}
    {a0 : A64.State} (h : EntryRel M f L c args m0 a0) : Entry M f L c args m0 a0 := by
  obtain ⟨hd, _, h1, _, _, _, _, _, _, h2, _, _, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨⟨hd, h1, h2, h13⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem matched_from {Z : Ir.Starts} {cfg : CheckConfig} {W : Ir.World} {I M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (ref : Ir.RefinesFrom Z W I M) (z : Z f args m0) (hck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hE : Entry I f L c args m0 a0) :
    ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s := by
  obtain ⟨hd, bs, b0, S⟩ := accepted_shape hck
  obtain ⟨hI, hR⟩ := hE.rel ref z (hfm.symm ▸ S)
  obtain ⟨ch, s, hs, F⟩ := ref.run f args m0 ⟨false, [], fun _ => 0⟩ _ z hE.ok hE.memOk (initLeafIrState_eq_start hR _ rfl)
  refine ⟨ch, s, hs, ?_⟩
  have wrong : Ir.WrongBy W I s [] → GoesWrong W I s := by
    rintro ⟨tr, w, hpre, he⟩
    cases List.prefix_nil.mp hpre
    exact ⟨w, he⟩
  rcases leaf_machine_run (W := W) hck hfm hR with ⟨w, h⟩ | ⟨e, h, hm⟩ | ⟨h, hm⟩
  · rcases F.ends _ _ h with ⟨e, he, hless⟩ | hw
    · obtain ⟨w', rfl⟩ := Ir.End.Less.of_wrong hless
      exact .inl ⟨w', he⟩
    · exact .inl (wrong hw)
  · rcases F.ends _ _ h with ⟨e', he, hless⟩ | hw
    · cases e with
      | wrong w => exact hm.elim
      | ret v m =>
        obtain ⟨k, a', h1, h2⟩ := hm
        have h2 := exit_back ref.tab hI S.head h2
        cases e' with
        | wrong w => exact .inl ⟨w, he⟩
        | trap => cases hless
        | ret v' n =>
          obtain ⟨rfl, hless⟩ := hless
          exact .inr (.inl ⟨_, n, m, k, a', he, hless, memAgree_less hless (exit_agree h2), h1, h2⟩)
      | trap kind site m =>
        obtain ⟨k, t, h1, h2⟩ := hm
        cases e' with
        | wrong w => exact .inl ⟨w, he⟩
        | ret => cases hless
        | trap kind' site' n =>
          obtain ⟨rfl, rfl, hless⟩ := hless
          exact .inr (.inr (.inl ⟨_, _, n, m, k, t, he, hless, h1, h2⟩))
    · exact .inl (wrong hw)
  · rcases F.loops _ _ (.here _) h with ⟨s', hs', hv⟩ | hw
    · exact .inr (.inr (.inr ⟨forever_back hs' rfl hv, hm⟩))
    · exact .inl (wrong hw)

theorem matched {cfg : CheckConfig} {W : Ir.World} {I M : Ir.Module} {f : Ir.FnId} {c : Code} {hint : FnHint}
    {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (ref : Ir.Refines W I M) (hck : checkLeaf cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : Entry I f L c args m0 a0) :
    ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s :=
  matched_from (Ir.RefinesOn.from_ (Z := fun _ _ _ => True) ref fun _ _ _ _ => trivial) trivial hck hfm hE

theorem source_sound {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck Ir.Gate.stages ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (cfg : CheckConfig) (W : Ir.World) (f : Ir.FnId) (c : Code) (hint : FnHint) (tenv : TrapEnv) (L : Layout)
        (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State),
        checkLeaf cfg (r.last I Ms) c hint tenv f = .ok () → L.frameMode = hint.frameMode →
        Entry I f L c args m0 a0 →
        ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s := by
  obtain ⟨I, Ms, h1, _⟩ := Ir.Gate.checked h
  refine ⟨I, Ms, h1, fun cfg W f c hint tenv L args m0 a0 hck hfm hE => ?_⟩
  obtain ⟨I', Ms', h1', ref⟩ := Ir.Gate.irproof_sound h W
  cases h1.symm.trans h1'
  exact matched ref hck hfm hE

theorem source_sound_mixed {on : List Nat} {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck (Ir.Gate.mixed on 0 Ir.Gate.stages Ir.Gate.wide) ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (Z : Ir.Starts) (W : Ir.World), Ir.Gate.Assumed on Ir.Gate.wide (r.texts 0 I Ms) Z W →
      ∀ (cfg : CheckConfig) (f : Ir.FnId) (c : Code) (hint : FnHint) (tenv : TrapEnv) (L : Layout)
        (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State),
        checkLeaf cfg (r.last I Ms) c hint tenv f = .ok () → L.frameMode = hint.frameMode →
        Entry I f L c args m0 a0 → Ir.Gate.Promised on Ir.Gate.wide (r.texts 0 I Ms) f → Z f args m0 →
        ∃ ch s, Ir.start I ch f args m0 = some s ∧ Matched W I f L c tenv a0 s := by
  obtain ⟨I, Ms, h1, h2⟩ := Ir.Gate.irproof_mixed_all h
  exact ⟨I, Ms, h1, fun Z W hA cfg f c hint tenv L args m0 a0 hck hfm hE hf hZ =>
    matched_from (h2 Z W hA) ⟨hZ, hf⟩ hck hfm hE⟩

structure Promise (W : Ir.World) (I : Ir.Module) (s : Ir.State) (P : Option Ir.Val → Ir.Mem → Prop) : Prop where
  right : ¬ GoesWrong W I s
  ends : ¬ Ir.Forever W I s
  calm : ∀ kind site n, ¬ Ir.Ends W I s [] (.trap kind site n)
  holds : ∀ v n, Ir.Ends W I s [] (.ret v n) → P v n

theorem promise_kept {W : Ir.World} {I : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {tenv : TrapEnv}
    {a0 : A64.State} {s : Ir.State} {P : Option Ir.Val → Ir.Mem → Prop}
    (h : Matched W I f L c tenv a0 s) (p : Promise W I s P) :
    ∃ v n m k a', P v n ∧ n.Less m ∧ MemAgree n a' ∧
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ ExitRel I f L c a0 v m a' := by
  rcases h with h | ⟨v, n, m, k, a', h1, h2, h3, h4, h5⟩ | ⟨kind, site, n, _, _, _, h, _⟩ | ⟨h, _⟩
  · exact (p.right h).elim
  · exact ⟨v, n, m, k, a', p.holds v n h1, h2, h3, h4, h5⟩
  · exact (p.calm kind site n h).elim
  · exact (p.ends h).elim

theorem source_promise {ts : List ByteArray} {r : Ir.Report}
    (h : Ir.Gate.run Ir.Gate.wellCheck Ir.Gate.stages ts = .ok r) :
    ∃ I Ms, Ir.Read.texts ts = .ok (I :: Ms) ∧
      ∀ (cfg : CheckConfig) (W : Ir.World) (f : Ir.FnId) (c : Code) (hint : FnHint) (tenv : TrapEnv) (L : Layout)
        (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) (P : Option Ir.Val → Ir.Mem → Prop),
        checkLeaf cfg (r.last I Ms) c hint tenv f = .ok () → L.frameMode = hint.frameMode →
        Entry I f L c args m0 a0 →
        (∀ ch s, Ir.start I ch f args m0 = some s → Promise W I s P) →
        ∃ v n m k a', P v n ∧ n.Less m ∧ MemAgree n a' ∧
          A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ ExitRel I f L c a0 v m a' := by
  obtain ⟨I, Ms, h1, h2⟩ := source_sound h
  refine ⟨I, Ms, h1, fun cfg W f c hint tenv L args m0 a0 P hck hfm hE hP => ?_⟩
  obtain ⟨ch, s, hs, hm⟩ := h2 cfg W f c hint tenv L args m0 a0 hck hfm hE
  exact promise_kept hm (hP ch s hs)

inductive Safe (W : Ir.World) (I : Ir.Module) (P : Option Ir.Val → Ir.Mem → Prop) : Ir.State → Prop where
  | ret {s : Ir.State} : (∀ c, ∃ v m, Ir.step W.toFixed I c s = .fin (.ret v m) ∧ P v m) → Safe W I P s
  | next {s : Ir.State} : (∀ c, ∃ s', Ir.step W.toFixed I c s = .next s') →
      (∀ c s', Ir.step W.toFixed I c s = .next s' → Safe W I P s') → Safe W I P s

theorem Safe.after {W : Ir.World} {I : Ir.Module} {P : Option Ir.Val → Ir.Mem → Prop} {s s' : Ir.State}
    {tr : List Ir.Event} (h : Safe W I P s) (k : Ir.Step W I s tr s') : Safe W I P s' := by
  cases k with
  | silent k =>
    cases h with
    | ret h => obtain ⟨_, _, h, _⟩ := h _; rw [h] at k; cases k
    | next _ hn => exact hn _ _ k
  | outside k _ =>
    cases h with
    | ret h => obtain ⟨_, _, h, _⟩ := h _; rw [h] at k; cases k
    | next h _ => obtain ⟨_, h⟩ := h _; rw [h] at k; cases k

theorem Safe.ends {W : Ir.World} {I : Ir.Module} {P : Option Ir.Val → Ir.Mem → Prop} {s : Ir.State}
    (h : Safe W I P s) {tr : List Ir.Event} {e : Ir.End} (k : Ir.Ends W I s tr e) : ∃ v m, e = .ret v m ∧ P v m := by
  obtain ⟨t, c, hr, he⟩ := k
  have ht : Safe W I P t := by
    clear he
    induction hr with
    | here => exact h
    | more hs _ ih => exact ih (h.after hs)
  cases ht with
  | ret h => obtain ⟨v, m, h, hp⟩ := h c; rw [h] at he; cases he; exact ⟨v, m, rfl, hp⟩
  | next h _ => obtain ⟨_, h⟩ := h c; rw [h] at he; cases he

theorem Safe.stops {W : Ir.World} {I : Ir.Module} {P : Option Ir.Val → Ir.Mem → Prop} {s : Ir.State}
    (h : Safe W I P s) : ¬ Ir.Forever W I s := by
  induction h with
  | ret h =>
    rintro ⟨g, h0, hg⟩
    have h1 := hg 0
    rw [h0] at h1
    cases h1 with
    | silent hs => obtain ⟨_, _, h, _⟩ := h _; rw [h] at hs; cases hs
  | next h _ ih =>
    rintro ⟨g, h0, hg⟩
    have h1 := hg 0
    rw [h0] at h1
    cases h1 with
    | silent hs => exact ih _ _ hs ⟨fun i => g (i + 1), rfl, fun i => hg (i + 1)⟩

theorem Safe.promise {W : Ir.World} {I : Ir.Module} {P : Option Ir.Val → Ir.Mem → Prop} {s : Ir.State}
    (h : Safe W I P s) : Promise W I s P where
  right := fun ⟨_, k⟩ => by obtain ⟨_, _, h, _⟩ := h.ends k; cases h
  ends := h.stops
  calm := fun _ _ _ k => by obtain ⟨_, _, h, _⟩ := h.ends k; cases h
  holds := fun _ _ k => by obtain ⟨_, _, h, hp⟩ := h.ends k; cases h; exact hp

namespace Pick

def types : Ir.Types := ⟨#[.int false .w64, .bool, .ref false 0], #[none, none, none], #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩]⟩

def tables : Ir.Tables := ⟨"aarch64-none", true, types, [], #[], #[], #[], none, none, none⟩

def head : Ir.Head := ⟨⟨[0], false⟩, "pick", [], [2], some 0, [], none, none, false, false, false, false, none, true⟩

def lit (n : Int) : Ir.Opnd := .int n (some 0)

def before : Array Ir.Block := #[
  ⟨[(0, 2)], #[⟨some 1, .load, some 0, [.val 0], [some 2], none⟩,
    ⟨some 2, .total .eq, some 1, [.val 1, lit 0], [some 0, some 0], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[], .br ⟨3, [lit 1]⟩⟩,
  ⟨[], #[], .br ⟨3, [.val 1]⟩⟩,
  ⟨[(3, 0)], #[⟨some 4, .total .addWrap, some 0, [.val 3, lit 1], [some 0, some 0], none⟩], .ret (some (.val 4))⟩]

def after : Array Ir.Block := #[
  ⟨[(0, 2)], #[⟨some 1, .load, some 0, [.val 0], [some 2], none⟩,
    ⟨some 2, .total .eq, some 1, [.val 1, lit 0], [some 0, some 0], none⟩,
    ⟨some 3, .select, some 0, [.val 2, lit 1, .val 1], [some 1, some 0, some 0], none⟩,
    ⟨some 4, .total .addWrap, some 0, [.val 3, lit 1], [some 0, some 0], none⟩], .ret (some (.val 4))⟩]

def mod (l : Ir.Level) (b : Array Ir.Block) : Ir.Module := ⟨tables, l, #[some ⟨head, [], some b⟩]⟩

open Ir (Script Cert) in
def cert : Cert where
  places := #[({
    nodes := #[.name 0]
    top := { fn := 0, env := [(0, .name 0)] }
    out := { fn := 0, env := [(0, .name 0)] } },
    .both <| .top <| .out <| .split 2 (.top <| .top <| .out <| .cut 1) (.top <| .top <| .out <| .cut 1)), ({
    nodes := #[.name 0]
    top := { fn := 0, blk := 3, env := [(3, .name 0)] }
    out := { fn := 0, pos := 3, env := [(3, .name 0)] } },
    .top <| .out .ret)]

def bytes (words : List (BitVec 32)) : ByteArray :=
  ByteArray.mk (words.flatMap fun w => (List.range 4).map fun i => UInt8.ofNat (w.toNat / 256 ^ i % 256)).toArray

def code (n : BitVec 32) : Code := ⟨0x1000#64, bytes [0xf940_0000#32, 0xd280_0021#32, 0xf100_001f#32, 0x9a80_0020#32, 0x9100_0000#32 ||| (n <<< 10), 0xd65f_03c0#32]⟩

theorem verified : Ir.Arms.verify Ir.Arms.kit (mod .opt before) (mod .opt after) 0 cert = true := by decide +kernel
theorem before_well : Ir.Wf.check (mod .opt before) = .ok () := Ir.Wf.good_ok (by decide +kernel)
theorem after_well : Ir.Wf.check (mod .opt after) = .ok () := Ir.Wf.good_ok (by decide +kernel)

theorem refined (W : Ir.World) : Ir.Refines W (mod .opt before) (mod .opt after) :=
  Ir.Arms.checkWith_sound _ _ (Ir.Wf.fine before_well W) (Ir.Wf.fine after_well W) (Ir.Arms.Real.alone verified)

theorem accepted : checkLeaf {} (mod .opt after) (code 1) (FnHint.empty 0) TrapEnv.bytesOnly 0 = .ok () := by
  have h : (checkLeaf {} (mod .opt after) (code 1) (FnHint.empty 0) TrapEnv.bytesOnly 0).isOk = true := by decide +kernel
  cases hc : checkLeaf {} (mod .opt after) (code 1) (FnHint.empty 0) TrapEnv.bytesOnly 0 with
  | error e => rw [hc] at h; cases h
  | ok u => cases u; rfl

theorem spoilt : (checkLeaf {} (mod .opt after) (code 2) (FnHint.empty 0) TrapEnv.bytesOnly 0).isOk = false := by
  decide +kernel

def layout : Layout where
  codeSpan := ⟨0x1000#64, 24, []⟩
  frameSpan := ⟨0x2000#64, 0, []⟩
  guardSpan := ⟨0x3000#64, 4096, []⟩
  entrySp := 0x4000#64
  frameMode := .frameless

def memory : Ir.Mem := ⟨∅, [⟨0x6000#64, 8, .heap⟩], 0⟩

def state : A64.State where
  gprs := fun i => if i.val = 0 then 0x6000#64 else if i.val = 30 then 0x5000#64 else 0#64
  sp := 0x4000#64
  pc := 0x1000#64
  nzcv := A64.Nzcv.zero
  mem := fun a => if 0x6000 ≤ a.toNat ∧ a.toNat < 0x6008 then some 7#8 else (code 1).readU8 a
  sysregs := fun _ => 0#64

theorem unread (a : Ir.Word) : memory.byte a = none := by simp [memory, Ir.Mem.byte]

theorem ready : Entry (mod .opt before) 0 layout (code 1) [.addr 0x6000#64] memory state where
  args := ⟨head, rfl, rfl, fun k t v ht hv => by
    cases k with
    | zero => cases ht; cases hv; exact ⟨rfl, rfl⟩
    | succ k => cases ht⟩
  lr := by decide +kernel
  memOk := ⟨List.pairwise_singleton _ _, by decide, fun a b h => by rw [unread] at h; cases h⟩
  layout := ⟨by decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  apart := by
    refine ⟨rfl, fun r hr => ?_⟩
    cases List.mem_singleton.mp hr
    exact ⟨by decide, by decide, fun _ => by decide⟩
  code := by
    have h : ∀ i < 24, state.mem ((code 1).base + BitVec.ofNat 64 i) = (code 1).readU8 ((code 1).base + BitVec.ofNat 64 i) := by
      decide +kernel
    exact h
  text := by
    intro r hr ht
    cases List.mem_singleton.mp hr
    cases ht
  frame := .plain ⟨(fun _ h => nomatch h), fun _ => rfl⟩ rfl (by decide +kernel)
  mem := by
    have h : ∀ i < 8, state.mem (0x6000#64 + BitVec.ofNat 64 i) = some 7#8 := by decide +kernel
    intro r hr i hi
    cases List.mem_singleton.mp hr
    exact ⟨⟨_, h i hi⟩, fun b hb => by rw [unread] at hb; cases hb⟩
  pc := rfl
  sp := rfl

theorem holds (W : Ir.World) : ∃ ch s, Ir.start (mod .opt before) ch 0 [.addr 0x6000#64] memory = some s ∧
    Matched W (mod .opt before) 0 layout (code 1) TrapEnv.bytesOnly state s :=
  matched (refined W) accepted rfl ready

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

theorem returns : ∃ (z : Int) (n m : Ir.Mem) (k : Nat) (a' : A64.State), n = memory ∧ n.Less m ∧ MemAgree n a' ∧
    A64StepsToTerm (code 1) TrapEnv.bytesOnly (readReg state A64.Reg.lr) k state (.ret a') ∧
    ExitRel (mod .opt before) 0 layout (code 1) state (some (.int z)) m a' := by
  let W : Ir.World := {
    fnAddr := fun _ => 0#64
    fnAt := fun _ => none
    strAddr := fun _ => 0#64
    staticAddr := fun _ => 0#64
    table := fun _ => 0#64
    pure := fun _ _ _ _ => 0
    trap := fun _ _ _ => none
    other := fun _ _ _ _ => 0
    outside := fun _ _ _ _ _ _ => False
    less := fun h => False.elim h
    slots := fun h => False.elim h
    ok := fun h => False.elim h }
  obtain ⟨ch, s, hs, hm⟩ := holds W
  rw [started hs] at hm
  obtain ⟨v, n, m, k, a', ⟨z, rfl, hn⟩, h⟩ := promise_kept hm (safe W).promise
  exact ⟨z, n, m, k, a', hn, h⟩

end Pick

end A64Leaf.Source
