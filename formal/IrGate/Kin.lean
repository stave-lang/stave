import IrGate.Climb
import IrWf
import IrElide
import IrCalls
import IrArms
import IrBase
set_option autoImplicit false

namespace Ir

def Judge.out (J : Judge) (C : Module) : Judge := { J with B := C }

theorem run_out (J : Judge) (C : Module) (ps : Array Place) : ∀ (s : Script) (x : Cfg) (i o : Bool), s.run (J.out C) ps x i o = s.run J ps x i o
  | .top s, x, i, o => by
    simp only [Script.run, run_out J C ps s]; rfl
  | .out s, x, i, o => by
    simp only [Script.run, run_out J C ps s]; rfl
  | .both s, x, i, o => by
    simp only [Script.run, run_out J C ps s]; rfl
  | .drop s, x, i, o => by
    simp only [Script.run, run_out J C ps s]
  | .enter qs s, x, i, o => by
    simp only [Script.run, run_out J C ps s]; rfl
  | .leave s, x, i, o => by
    simp only [Script.run, run_out J C ps s]; rfl
  | .forkTop s t, x, i, o => by
    simp only [Script.run, run_out J C ps s, run_out J C ps t]; rfl
  | .forkOut s t, x, i, o => by
    simp only [Script.run, run_out J C ps s, run_out J C ps t]; rfl
  | .split j s t, x, i, o => by
    simp only [Script.run, run_out J C ps s, run_out J C ps t]
  | .case j z s t, x, i, o => by
    simp only [Script.run, run_out J C ps s, run_out J C ps t]
  | .call k, x, i, o => by
    simp only [Script.run]; rfl
  | .cut k, x, i, o => by
    simp only [Script.run]
  | .ret, x, i, o => by
    simp only [Script.run]; rfl
  | .dead, x, i, o => by
    simp only [Script.run]

section
variable {B C : Module} {f : FnId}

theorem bodies_near (h : B.fn? f = C.fn? f) : bodiesOf B [f] = bodiesOf C [f] := by
  simp only [bodiesOf, List.filterMap_cons, List.filterMap_nil, (Gate.mix_body h).2]

theorem sig_near (h : B.fn? f = C.fn? f) : B.sig f = C.sig f := by
  simp only [Module.sig, (Gate.mix_body h).1]

theorem verify_near (kit : Kit) (A : Module) (c : Cert) (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) :
    verify kit A B f f c = verify kit A C f f c := by
  have e : ∀ (hs : Std.TreeMap Nat Home) (ps : Array Place) (s : Script) (x : Cfg), s.run ⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩ ps x false false =
      s.run ⟨A, C, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩ ps x false false := fun hs ps s x =>
    run_out ⟨A, C, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩ B ps s x false false
  unfold verify
  simp only [(Gate.mix_body h).2, bodies_near h, sig_near h, t, e]

theorem kit_near (kit : Kit) (search : Search) (s : ∀ A B C f, B.tab = C.tab → B.fn? f = C.fn? f → search A B f = search A C f) :
    Gate.Near (kit.check search) := by
  intro A B C f t h
  unfold Kit.check onlyOut
  simp only [s A B C f t h, h, verify_near kit A _ t h]

end

namespace Seek

def Setup.out (s : Setup) (C : Module) : Setup := { s with J := s.J.out C }

theorem next_out (s : Setup) (C : Module) (x : Cfg) (i o : Bool) : next (s.out C) x i o = next s x i o := rfl

theorem trail_out (s : Setup) (C : Module) : ∀ (n : Nat) (m : Memo) (w : Alone) (x : Cfg) (i o : Bool), trail (s.out C) n m w x i o = trail s n m w x i o
  | 0, _, _, _, _, _ => rfl
  | n + 1, m, w, x, i, o => by
    simp only [trail, next_out, trail_out s C n]
    rfl

theorem settleAll_out (s : Setup) (C : Module) : ∀ (n : Nat) (m : Memo), settleAll (s.out C) n m = settleAll s n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [settleAll, trail_out, settleAll_out s C n]
    rfl

end Seek

theorem seek_near (kit : Kit) (opts : Seek.Options) (ho : ∀ A B C f, opts.homes A B f = opts.homes A C f) (A B C : Module) (f : FnId)
    (_ : B.tab = C.tab) (h : B.fn? f = C.fn? f) : seek kit opts A B f f = seek kit opts A C f f := by
  unfold seek
  simp only [(Gate.mix_body h).2, bodies_near h, ho A B C f]
  split
  · split
    · split
      · rename_i hx hy _ _
        have e := Seek.settleAll_out ⟨⟨A, C, kit.rules, kit.forms, kit.sures, kit.depth, bodiesOf A (f :: (opts.homes A C f).filter (A.opens f)), kit.pairs⟩,
          bodiesOf C [f], Seek.shapes (bodiesOf A (f :: (opts.homes A C f).filter (A.opens f))), Seek.shapes (bodiesOf C [f]), opts⟩ B opts.rounds
        simp only [Seek.Setup.out, Judge.out] at e
        rw [e]
        rfl
      · rfl
    · rfl
  · rfl

namespace Base

theorem next_out (s : Seek.Setup) (C : Module) (x : Cfg) (i o : Bool) : next (s.out C) x i o = next s x i o := rfl

theorem land_out (s : Seek.Setup) (C : Module) (m : Book) (x : Cfg) : land (s.out C) m x = land s m x := rfl

theorem trail_out (s : Seek.Setup) (C : Module) : ∀ (n : Nat) (m : Book) (w : Seek.Alone) (x : Cfg) (i o : Bool),
    trail (s.out C) n m w x i o = trail s n m w x i o
  | 0, _, _, _, _, _ => rfl
  | n + 1, m, w, x, i, o => by
    simp only [trail, next_out, land_out, trail_out s C n]
    rfl

theorem settleAll_out (s : Seek.Setup) (C : Module) : ∀ (n : Nat) (m : Book) (t : Std.TreeMap Nat Unit),
    settleAll (s.out C) n m t = settleAll s n m t
  | 0, _, _ => rfl
  | n + 1, m, t => by
    simp only [settleAll, trail_out, settleAll_out s C n]
    rfl

theorem seek_near (kit : Kit) (opts : Seek.Options) (ho : ∀ A B C f, opts.homes A B f = opts.homes A C f) (A B C : Module) (f : FnId)
    (_ : B.tab = C.tab) (h : B.fn? f = C.fn? f) : seek kit opts A B f f = seek kit opts A C f f := by
  unfold seek
  simp only [(Gate.mix_body h).2, bodies_near h, ho A B C f]
  split
  · split
    · split
      · rename_i hx hy _ _
        have e := settleAll_out ⟨⟨A, C, kit.rules, kit.forms, kit.sures, kit.depth, bodiesOf A (f :: (opts.homes A C f).filter (A.opens f)), kit.pairs⟩,
          bodiesOf C [f], Seek.shapes (bodiesOf A (f :: (opts.homes A C f).filter (A.opens f))), Seek.shapes (bodiesOf C [f]), opts⟩ B opts.rounds
        simp only [Seek.Setup.out, Judge.out] at e
        rw [e]
        rfl
      · rfl
    · rfl
  · rfl

theorem check_near : Gate.Near check :=
  kit_near kit _ fun A B C f t h => seek_near kit opts (fun _ _ _ _ => rfl) A B C f t h

end Base

namespace Calls

def Setup.out (s : Setup) (C : Module) : Setup := { s with seek := s.seek.out C }

theorem next_out (s : Setup) (C : Module) (x : Cfg) (i o : Bool) : next (s.out C) x i o = next s x i o := rfl

theorem trail_out (s : Setup) (C : Module) : ∀ (n : Nat) (m : Seek.Memo) (x : Cfg) (i o : Bool), trail (s.out C) n m x i o = trail s n m x i o
  | 0, _, _, _, _ => rfl
  | n + 1, m, x, i, o => by
    simp only [trail, next_out, trail_out s C n]
    rfl

theorem settleAll_out (s : Setup) (C : Module) : ∀ (n : Nat) (m : Seek.Memo), settleAll (s.out C) n m = settleAll s n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [settleAll, trail_out, settleAll_out s C n]
    rfl

theorem follow_near (A B C : Module) (f : FnId) (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) : follow A B f = follow A C f := by
  have e : ∀ hs hb sa sb p n m, settleAll ⟨⟨⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩, hb, sa, sb, opts⟩, p⟩ n m =
      settleAll ⟨⟨⟨A, C, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩, hb, sa, sb, opts⟩, p⟩ n m := fun hs hb sa sb p n m =>
    settleAll_out ⟨⟨⟨A, C, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩, hb, sa, sb, opts⟩, p⟩ B n m
  have l : ∀ hs hb sa sb m x, Seek.land ⟨⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩, hb, sa, sb, opts⟩ m x =
      Seek.land ⟨⟨A, C, kit.rules, kit.forms, kit.sures, kit.depth, hs, kit.pairs⟩, hb, sa, sb, opts⟩ m x := fun _ _ _ _ _ _ => rfl
  unfold follow
  simp only [(Gate.mix_body h).2, bodies_near h, t, e, l]

theorem check_near : Gate.Near check := kit_near kit _ fun A B C f t h => by
  unfold search
  simp only [follow_near A B C f t h, Ir.seek_near kit freely (fun _ _ _ _ => rfl) A B C f t h]

end Calls

namespace Arms

def Court.out (J : Court) (C : Module) : Court := { J with toJudge := J.toJudge.out C }

theorem run_out (J : Court) (C : Module) (ps : Array Place) : ∀ (s : Script) (x : Cfg) (i o : Bool), run (J.out C) ps s x i o = run J ps s x i o
  | .top s, x, i, o => by
    simp only [run, run_out J C ps s]; rfl
  | .out s, x, i, o => by
    simp only [run, run_out J C ps s]; rfl
  | .both s, x, i, o => by
    simp only [run, run_out J C ps s]; rfl
  | .drop s, x, i, o => by
    simp only [run, run_out J C ps s]
  | .enter qs s, x, i, o => by
    simp only [run, run_out J C ps s]; rfl
  | .leave s, x, i, o => by
    simp only [run, run_out J C ps s]; rfl
  | .forkTop s t, x, i, o => by
    simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .forkOut s t, x, i, o => by
    simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .split j s t, x, i, o => by
    simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .case j z s t, x, i, o => by
    simp only [run, run_out J C ps s, run_out J C ps t]
  | .call k, x, i, o => by
    simp only [run]; rfl
  | .cut k, x, i, o => by
    simp only [run]; rfl
  | .ret, x, i, o => by
    simp only [run]; rfl
  | .dead, x, i, o => by
    simp only [run]

theorem verify_near {B C : Module} {f : FnId} (kit : Kit) (A : Module) (c : Cert) (soft : Bool) (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) :
    verify kit A B f c soft = verify kit A C f c soft := by
  have e : ∀ (hs : List FnId) (ps : Array Place) (s : Script) (x : Cfg), run (judge kit A B f hs soft) ps s x false false =
      run (judge kit A C f hs soft) ps s x false false := fun hs ps s x => run_out (judge kit A C f hs soft) B ps s x false false
  unfold verify
  simp only [(Gate.mix_body h).2, bodies_near h, sig_near h, t, e]

theorem with_near (kit : Kit) (search : Search) (soft : Bool)
    (s : ∀ A B C f, B.tab = C.tab → B.fn? f = C.fn? f → search A B f = search A C f) : Gate.Near (checkWith kit search soft) := by
  intro A B C f t h
  unfold checkWith onlyOut
  simp only [s A B C f t h, h, verify_near kit A _ soft t h]

def Plan.out (s : Plan) (C : Module) : Plan := { s with toSetup := s.toSetup.out C }

theorem leads_out (s : Plan) (C : Module) : ∀ (n : Nat) (x : Cfg), leads (s.out C) n x = leads s n x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [leads, leads_out s C n]
    rfl

theorem next_out (s : Plan) (C : Module) (x : Cfg) (mid i o : Bool) : next (s.out C) x mid i o = next s x mid i o := by
  unfold next
  simp only [leads_out]
  rfl

theorem trail_out (s : Plan) (C : Module) : ∀ (n : Nat) (m : Seek.Memo) (w : Seek.Alone) (x : Cfg) (mid i o : Bool),
    trail (s.out C) n m w x mid i o = trail s n m w x mid i o
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, m, w, x, mid, i, o => by
    simp only [trail, next_out, trail_out s C n]
    rfl

theorem settle_out (s : Plan) (C : Module) : ∀ (n : Nat) (m : Seek.Memo), settle (s.out C) n m = settle s n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [settle, trail_out, settle_out s C n]
    rfl

theorem missing_near {A B C : Module} {f : FnId} (h : B.fn? f = C.fn? f) : missing A B f = missing A C f := by
  have e : B.calls f = C.calls f := by unfold Module.calls; rw [(Gate.mix_body h).2]
  unfold missing
  rw [e]

theorem ready_near (kit : Kit) (opts : Seek.Options) (m : Manner) (soft : Bool) (A : Module) {B C : Module} {f : FnId} (h : B.fn? f = C.fn? f) :
    ready kit opts m soft A B f = (ready kit opts m soft A C f).map fun p => (p.1.out B, p.2) := by
  unfold ready
  simp only [(Gate.mix_body h).2, bodies_near h, missing_near (A := A) h]
  split
  · split
    · show (match (bodiesOf A _)[f]?, (bodiesOf C [f])[f]? with | some hx, some hy => _ | _, _ => _) = _
      split
      · rename_i e1 e2; simp only [judge, e1, e2]; rfl
      · rename_i no
        simp only [judge]
        first
          | rfl
          | split
            · rename_i e1 e2; exact absurd e2 (no _ _ e1)
            · rfl
    · rfl
  · rfl

theorem seekIn_near (kit : Kit) (opts : Seek.Options) (m : Manner) (soft : Bool) (A : Module) {B C : Module} {f : FnId} (h : B.fn? f = C.fn? f) :
    seekIn kit opts m soft A B f = seekIn kit opts m soft A C f := by
  unfold seekIn
  rw [ready_near kit opts m soft A h, missing_near (A := A) h]
  cases ready kit opts m soft A C f with
  | error w => rfl
  | ok p =>
    simp only [Except.map, Except.bind, settle_out]
    rfl

theorem tries_near (kit : Kit) (opts : Seek.Options) (soft : Bool) (A : Module) {B C : Module} {f : FnId} (h : B.fn? f = C.fn? f) (w : Why) :
    ∀ ms, tries kit opts soft A B f w ms = tries kit opts soft A C f w ms
  | [] => rfl
  | m :: ms => by simp only [tries, seekIn_near kit opts m soft A h, tries_near kit opts soft A h w ms]

theorem seek_near (kit : Kit) (opts : Seek.Options) (soft : Bool) (A B C : Module) (f : FnId) (_ : B.tab = C.tab) (h : B.fn? f = C.fn? f) :
    seek kit opts soft A B f = seek kit opts soft A C f := by
  have e : excuse soft A B f = excuse soft A C f := by funext w; simp only [excuse, (Gate.mix_body h).2]
  simp only [seek, seekIn_near kit opts {} soft A h, tries_near kit opts soft A h, e]

theorem check_near : Gate.Near check := with_near kit search false (seek_near kit opts false)

theorem wideCheck_near : Gate.Near wideCheck := by
  intro A B C f t h
  unfold wideCheck eitherWith
  rw [with_near kit search false (seek_near kit opts false) A B C f t h, with_near kit softSearch true (seek_near kit opts true) A B C f t h]

theorem check_over (A B : Module) (f : FnId) (h : check A B f = .ok ()) : wideCheck A B f = .ok () := by
  unfold wideCheck eitherWith
  rw [show checkWith kit search false A B f = .ok () from h]

theorem check_bare (A B : Module) (f : FnId) (h : check A B f = .ok ()) : given A B f = [] := by
  simp [given, unfit, h, Except.toBool]

theorem kin : Gate.Kin stage wide := ⟨check_near, wideCheck_near, check_over, check_bare⟩

end Arms

namespace Gate

theorem Kin.same {s : Stage} (p : s.Plain) (h : Near s.check) : Kin s s := ⟨h, h, fun _ _ _ k => k, fun A B f _ => p.given A B f⟩

end Gate

end Ir
