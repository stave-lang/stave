import IrKit.Verify
import IrKit.Follow
set_option autoImplicit false

namespace Ir

open Tab Duo

structure Scheme where
  kit : Kit
  A : Module
  B : Module
  cert : FnId → FnId → Option Cert

inductive Scheme.Settled (P : Scheme) (a b : FnId) : Prop
  | gone : P.A.fn? a = none → P.Settled a b
  | same : a = b → P.A.head? a = P.B.head? b → P.A.body? a = P.B.body? b →
      (∀ (bs : Array Block) (i : Bid) (k : Block) (p : Nat) (c : Inst) (f : FnId), P.A.body? a = some bs → bs[i]? = some k →
        k.insts[p]? = some c → c.op = .call f → P.kit.pairs f f = true) → P.Settled a b
  | shown {c : Cert} : P.cert a b = some c → verify P.kit P.A P.B a b c = true → P.Settled a b

def bare (W : World) (A B : Module) : Duo := ⟨W, A, B, fun _ _ _ _ => False⟩

theorem Shows.other {K L : Duo} (hw : K.W = L.W) (ha : K.A = L.A) (hb : K.B = L.B) {x : Cfg} {φ : Nat → Val} {f g : Frame}
    {fs : List Frame} (s : Shows K x φ f fs g) : Shows L x φ f fs g := by
  obtain ⟨W, A, B, r⟩ := K
  obtain ⟨W', A', B', r'⟩ := L
  cases hw; cases ha; cases hb
  exact ⟨s.fit, s.top, s.topSlots, s.topDest, s.low, s.out, s.slots, s.lays, s.once, s.within⟩

theorem Place.Shows.other {K L : Duo} (hw : K.W = L.W) (ha : K.A = L.A) (hb : K.B = L.B) {d : Place} {φ : Nat → Val} {f g : Frame}
    {fs : List Frame} (s : d.Shows K φ f fs g) : d.Shows L φ f fs g := by
  obtain ⟨x, h1, h2⟩ := s
  exact ⟨x, h1, h2.other hw ha hb⟩

namespace Scheme

variable (P : Scheme)

def rel (W : World) (fs : List Frame) (g : Frame) (_ _ : Mem) : Prop :=
  ∃ a b c, P.kit.pairs a b = true ∧ P.cert a b = some c ∧ verify P.kit P.A P.B a b c = true ∧
    ∃ d ∈ c.places.map (·.1), ∃ φ f fs', fs = f :: fs' ∧ d.Shows (bare W P.A P.B) φ f fs' g

def pass (W : World) : Pass := ⟨W, P.A, P.B, fun a b => P.kit.pairs a b = true, P.rel W⟩

variable {P}

structure Shown (P : Scheme) (a b : FnId) (c : Cert) (J : Judge) (homeB : Std.TreeMap Nat Home) : Prop where
  left : J.A = P.A
  right : J.B = P.B
  pairs : J.pairs = P.kit.pairs
  home : HomesOf P.A J.home
  outs : HomesOf P.B homeB
  run : ∀ p ∈ c.places, ∃ x, p.1.open_ J.home homeB = some x ∧ p.2.run J (c.places.map (·.1)) x false false = true
  start : ∃ x y x0 y0 hx hy d, P.A.body? a = some x ∧ P.B.body? b = some y ∧ P.A.sig a = P.B.sig b ∧ x[0]? = some x0 ∧ y[0]? = some y0 ∧
    hx.Of P.A a ∧ hy.Of P.B b ∧ (c.places.map (·.1))[0]? = some d ∧ x0.params.length = y0.params.length ∧
    roomy (slotLays P.B.tab.types y0) = true ∧ sameLays c.pick (slotLays P.A.tab.types x0) (slotLays P.A.tab.types y0) = true ∧
    d.fits (entryCfg P.A.tab a b hx hy x0 y0 c.pick) = true

theorem verify_opens {kit : Kit} {A B : Module} {a b : FnId} {c : Cert} (h : verify kit A B a b c = true) :
    ∀ q ∈ c.homes, A.opens a q = true := by
  unfold verify at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨ho, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
        exact fun q hq => List.all_eq_true.mp ho q hq
      · cases h
    · cases h
  · cases h

theorem shown {a b : FnId} {c : Cert} (h : verify P.kit P.A P.B a b c = true) : ∃ J homeB, Shown P a b c J homeB := by
  unfold verify at h
  split at h
  · rename_i x y hx hy
    split at h
    · rename_i x0 y0 hx0 hy0
      dsimp only at h
      split at h
      · rename_i u v d hu hv hd
        simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
        obtain ⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, room⟩, h2⟩, h3⟩, h4⟩ := h
        refine ⟨⟨P.A, P.B, P.kit.rules, P.kit.forms, P.kit.sures, P.kit.depth, bodiesOf P.A (a :: c.homes), P.kit.pairs⟩, bodiesOf P.B [b], rfl, rfl, rfl,
          bodiesOf_ok _ _, bodiesOf_ok _ _, fun p hp => ?_, x, y, x0, y0, u, v, d, hx, hy, h0, hx0, hy0, bodiesOf_ok _ _ _ _ hu, bodiesOf_ok _ _ _ _ hv,
          hd, h1, room, h2, h3⟩
        have := h4 p hp
        split at this
        · rename_i x hx; exact ⟨x, hx, this⟩
        · cases this
      · cases h
    · cases h
  · cases h

structure Whole (P : Scheme) (W : World) : Prop where
  fineA : Fine W P.A
  fineB : Fine W P.B
  tab : P.A.tab = P.B.tab
  settled : ∀ a b, P.kit.pairs a b = true → P.Settled a b
  dyn : ∀ w f, W.fnAt w = some f → P.kit.pairs f f = true
  boot : ∀ f, P.A.tab.init = some f ∨ P.A.tab.main = some f → P.kit.pairs f f = true
  bound : ∃ N, ∀ a b c, P.cert a b = some c → c.cost ≤ N

variable {W : World}

theorem sane (H : P.Whole W) : (P.pass W).duo.Sane := ⟨H.fineA, H.fineB, H.tab⟩

theorem body_none {M : Module} {f : FnId} {y : Fn} (h : M.fn? f = some y) : M.body? f = y.body := by
  simp only [Module.body?, h, Option.bind_some]

theorem pairOf (H : P.Whole W) {a b : FnId} (h : P.kit.pairs a b = true) : (P.pass W).Pair a b := by
  cases H.settled a b h with
  | gone h => exact .gone h
  | same h1 h2 h3 h4 =>
    subst h1
    cases ha : P.A.fn? a with
    | none => exact .gone ha
    | some x =>
      cases hb : P.B.fn? a with
      | none => simp only [Module.head?, ha, hb] at h2; cases h2
      | some y =>
        rw [body_none ha, body_none hb] at h3
        cases hx : x.body with
        | none => exact .outside rfl ha hx hb (h3 ▸ hx)
        | some bs =>
          have e1 : P.A.body? a = some bs := (body_none ha).trans hx
          exact .same rfl e1 ((body_none hb).trans (h3 ▸ hx)) (fun i k p c f g1 g2 g3 => h4 bs i k p c f e1 g1 g2 g3) (by
            show Option.map _ (P.A.head? a) = Option.map _ (P.B.head? a); rw [h2])
  | shown h1 h2 =>
    rename_i c
    obtain ⟨J, homeB, s⟩ := Scheme.shown h2
    obtain ⟨x, y, x0, y0, hx, hy, d, s1, s2, sig, s3, s4, s5, s6, s7, s8, _, s9, s10⟩ := s.start
    refine .changed s1 s2 sig (Enters.of_pick (x := x0) (y := y0) (ps := c.pick) ?_ ?_ s8 ?_ fun as d1 d2 rs n m r1 r2 _ => ?_)
    · show P.A.block? a 0 = _
      simp only [Module.block?, s1, Option.bind_some, s3]
    · show P.B.block? b 0 = _
      simp only [Module.block?, s2, Option.bind_some, s4]
    · show sameLays c.pick (slotLays P.A.tab.types x0) (slotLays P.B.tab.types y0) = true
      rw [← H.tab]; exact s9
    · refine .inr ⟨a, b, c, h, h1, h2, d, Array.mem_of_getElem? s7, ?_⟩
      have r1 : Placeds (slotLays P.A.tab.types y0) rs := by rw [H.tab]; exact r1
      have e := entryCfg_shows (K := bare W P.A P.B) (d := d1) (e := d2) s5 s6 s8 s9 r1 r2
      obtain ⟨ψ, q⟩ := Place.fits_shows s10 e
      exact ⟨ψ, _, _, rfl, q⟩

theorem cost_le {c : Cert} {p : Place × Script} (h : p ∈ c.places) : p.2.cost ≤ c.cost := by
  have key : ∀ (l : List Nat) (n : Nat), n ∈ l → n ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro n h; cases h
    | cons a l ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih n h) (Nat.le_max_right _ _)
  exact key _ _ (List.mem_map.mpr ⟨p, by simpa using h, rfl⟩)

theorem passOk (H : P.Whole W) : (P.pass W).Ok where
  sane := sane H
  dyn := H.dyn
  boot := H.boot
  pair a b h := pairOf H h
  walk := by
    obtain ⟨N, hN⟩ := H.bound
    refine ⟨N, fun fs g n m h => ?_⟩
    obtain ⟨a, b, c, h1, h2, h3, d, hd, φ, f, fs', rfl, h4⟩ := h
    obtain ⟨J, homeB, s⟩ := shown h3
    obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp hd
    obtain ⟨x, hx, run⟩ := s.run p hp
    have link : ∀ q r, P.kit.pairs q r = true → (P.pass W).duo.Link q r := fun q r h => Pass.link H.tab (pairOf H h)
    have holds : Holds J (P.pass W).duo :=
      ⟨⟨s.left.symm, s.right.symm, sane H, by rw [s.left]; exact s.home⟩, fun q r h => link q r (by rw [← s.pairs]; exact h),
        fun w q h => link q q (H.dyn w q h), fun q h => link q q (H.boot q h)⟩
    have good := run_good holds (ps := c.places.map (·.1)) (fun d hd φ f fs g n m sh =>
      .inr ⟨a, b, c, h1, h2, h3, d, hd, φ, f, fs, rfl, Place.Shows.other (K := (P.pass W).duo) (L := bare W P.A P.B) rfl rfl rfl sh⟩) p.2 x false false run
    have sh := Place.open_shows (K := (P.pass W).duo) s.home s.outs (Place.Shows.other (K := bare W P.A P.B) (L := (P.pass W).duo) rfl rfl rfl h4) hx
    exact (good φ f fs' g n m sh).at_least (Nat.le_trans (cost_le hp) (hN a b c h2))

theorem starts (H : P.Whole W) {f : FnId} (h : P.kit.pairs f f = true) {as : List Val} (ha : ArgsOk P.A f as)
    (hs : P.A.Starts f as) : P.B.Starts f as := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨b, h1, h2, h3⟩ := start_iff.mp hc
  cases H.settled f f h with
  | gone h =>
    obtain ⟨_, e, _⟩ := ha
    simp only [Module.head?, h, Option.map_none] at e
    cases e
  | same _ _ e _ =>
    refine ⟨c, start_iff.mpr ⟨b, ?_, h2, H.tab ▸ h3⟩⟩
    simpa only [Module.block?, e] using h1
  | shown _ h5 =>
    obtain ⟨J, homeB, s⟩ := Scheme.shown h5
    obtain ⟨x, y, x0, y0, _, _, _, s1, s2, _, s3, s4, _, _, _, s8, room, _⟩ := s.start
    simp only [Module.block?, s1, Option.bind_some, s3] at h1
    cases h1
    exact Starts.of_roomy (b := y0) (by simp only [Module.block?, s2, Option.bind_some, s4]) (by omega) room

theorem refinesOn (H : P.Whole W) {Q : FnId → Prop} (hq : ∀ f, Q f → P.kit.pairs f f = true)
    (head : ∀ f h, Q f → P.A.head? f = some h → P.B.head? f = some h) : RefinesOn Q W P.A P.B :=
  Pass.refinesOn (passOk H) hq head fun f _ hf ha hs => starts H (hq f hf) ha hs

theorem refines (H : P.Whole W) (hq : ∀ f, P.kit.pairs f f = true)
    (head : ∀ f h, P.A.head? f = some h → P.B.head? f = some h) : Refines W P.A P.B :=
  refinesOn H (fun f _ => hq f) fun f h _ => head f h

end Scheme

def onlyOut (B : Module) (f : FnId) : Except Why Unit :=
  if (B.fn? f).isNone then .ok () else .error (.differs 0 0 "a function that the input lacks")

abbrev Search := Module → Module → FnId → Except Why Cert

def Kit.check (kit : Kit) (search : Search) : Check := fun A B f =>
  if (A.fn? f).isNone then onlyOut B f else
    match search A B f with
    | .ok c => if verify kit A B f f c then .ok () else .error (.search 0 "the certificate that was found does not pass")
    | .error e => .error e

theorem fn_small {M : Module} {f : FnId} {x : Fn} (h : M.fn? f = some x) : f < M.fns.size := by
  unfold Module.fn? at h
  cases e : M.fns[f]? with
  | none => rw [e] at h; cases h
  | some y => exact (Array.getElem?_eq_some_iff.mp e).1

theorem bounded (g : Nat → Option Cert) (n : Nat) (h : ∀ f c, g f = some c → f < n) : ∃ N, ∀ f c, g f = some c → c.cost ≤ N := by
  induction n generalizing g with
  | zero => exact ⟨0, fun f c e => absurd (h f c e) (by omega)⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih (fun f => if f < n then g f else none) (fun f c e => by
      split at e
      · assumption
      · cases e)
    refine ⟨max N ((g n).elim 0 Cert.cost), fun f c e => ?_⟩
    by_cases hf : f < n
    · exact Nat.le_trans (hN f c (by simp [hf, e])) (Nat.le_max_left _ _)
    · have : f = n := by have := h f c e; omega
      subst this
      rw [e]
      exact Nat.le_max_right _ _

theorem Kit.sound (kit : Kit) (hk : kit.pairs = (· == ·)) (search : Search) {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise (kit.check search) A B) : Refines W A B := by
  obtain ⟨tab, _, all⟩ := h
  have refl : ∀ f, kit.pairs f f = true := fun f => by rw [hk]; exact beq_self_eq_true f
  let P : Scheme := ⟨kit, A, B, fun a b => if (A.fn? a).isSome ∧ a = b then (search A B a).toOption else none⟩
  have H : P.Whole W := by
    refine ⟨hA, hB, tab, fun a b hab => ?_, fun _ f _ => refl f, fun f _ => refl f, ?_⟩
    · have hab : a = b := by
        have : kit.pairs a b = true := hab
        rw [hk] at this; exact eq_of_beq this
      subst hab
      rcases all a with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact .same rfl h1 h2 fun _ _ _ _ _ f _ _ _ _ => refl f
      · unfold Kit.check at h2
        split at h2
        · rename_i hn; exact .gone (by simpa using hn)
        · rename_i hn
          split at h2
          · rename_i c hc
            split at h2
            · rename_i hv
              refine .shown (c := c) ?_ hv
              have : (A.fn? a).isSome := by cases e : A.fn? a <;> simp_all
              show (if (A.fn? a).isSome ∧ a = a then (search A B a).toOption else none) = _
              rw [ite_eq_left ⟨this, rfl⟩, hc]; rfl
            · cases h2
          · cases h2
    · obtain ⟨N, hN⟩ := bounded (fun f => P.cert f f) A.fns.size fun f c e => by
        change (if (A.fn? f).isSome ∧ f = f then (search A B f).toOption else none) = some c at e
        split at e
        · rename_i h; obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.1; exact fn_small hx
        · cases e
      refine ⟨N, fun a b c e => ?_⟩
      have : a = b := by
        change (if (A.fn? a).isSome ∧ a = b then (search A B a).toOption else none) = some c at e
        split at e
        · rename_i h; exact h.2
        · cases e
      subst this
      exact hN a c e
  refine Scheme.refines H refl fun f h hh => ?_
  rcases all f with ⟨h1, _⟩ | ⟨h1 | h1, _⟩
  · exact h1 ▸ hh
  · change A.head? f = some h at hh; rw [h1] at hh; cases hh
  · exact h1 ▸ hh

def Kit.stage (name : String) (kit : Kit) (search : Search) (hk : kit.pairs = (· == ·) := by rfl) : Stage :=
  .of name (kit.check search) (Kit.sound kit hk search)

theorem Kit.stage_plain {name : String} {kit : Kit} {search : Search} {hk : kit.pairs = (· == ·)} :
    (Kit.stage name kit search hk).Plain := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Ir
