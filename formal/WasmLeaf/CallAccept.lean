import WasmLeaf.CallHead
import WasmLeaf.CallArea
import WasmLeaf.CallBack
import WasmLeaf.CallHand
import WasmLeaf.CallPick
import WasmLeaf.CallBig
import WasmLeaf.CallFill
import WasmLeaf.CallLoad

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)
open Leaf (Turn Goes FnSim)

section Go

variable {C : Ctx} {W : World} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame}

def Reaches (C : Ctx) (own : List Region) (m0 : Mem) (a0 : Wasm.State) (rest : List Wasm.Frame) (s : Ir.State) (a : Wasm.State) : Prop :=
  ∃ n θ k p w, go C n k p w = true ∧ Rel C own m0 a0 rest θ k p w s a

theorem goes_same {P : Prog} {M : Ir.Module} {n l : Nat} {a b : Wasm.State} {tr : List Ir.Event} (h : Goes (sized P M n) a tr b) :
    Goes (sized P M l) a tr b := goes_resized h

theorem turn_calls {K : Leaf.Contract} {M : Ir.Module} {f : FnId} {args : List Val} {cs ds : FnId → List FnId} {R : Ir.State → K.State → Prop} {m0 : Mem} {a0 : K.State}
    (h : ∀ g ∈ cs f, g ∈ ds f) {s : Ir.State} {a : K.State} (T : Turn K W M cs f args m0 a0 R s a) : Turn K W M ds f args m0 a0 R s a := match T with
  | .wrong w b h1 h2 => .wrong w b h1 h2
  | .go s' b h1 h2 h3 => .go s' b h1 h2 h3
  | .ret v m b h1 h2 h3 => .ret v m b h1 h2 h3
  | .trap q st m b h1 h2 h3 h4 => .trap q st m b h1 h2 h3 h4
  | .tight b h1 h2 h3 => .tight b h1 h2 h3
  | .halt o as m b h1 h2 h3 => .halt o as m b h1 h2 h3
  | .full t g as d fr b h1 h2 hf h3 h4 h5 => .full t g as d fr b h1 h2 hf h3 h4 h5
  | .call t g as d fr b h1 h2 hf hg h3 c => .call t g as d fr b h1 h2 hf (h _ hg) h3 c

def callsV (P : Prog) (M : Ir.Module) (f : FnId) : List FnId := callsOf M f ++ if hasInd M f = true then takenBy P M else []

theorem go_ok {l : Nat} (hl2 : 2 ≤ l) {calls : FnId → List FnId} (hof : ∀ g ∈ callsOf C.M C.f, g ∈ calls C.f)
    (hind : hasInd C.M C.f = true → ∀ g ∈ takenBy C.P C.M, g ∈ calls C.f) {args : List Val} (hL : Placed C.P W) (E : Enter C.P C.M C.f args m0 a0)
    (h0 : ∃ fr, a0.frames = fr :: rest) (H0 : Above C.P C.M C.f) (L : Quiet C.P) (U : Mute W) (hb : C.P.mod.body? C.wf = some C.body)
    (HH : ∀ h ∈ C.heads, ∃ n, go C n h.know { h.pt with big := [] } h.spot = true) {own : List Region} :
    ∀ (n : Nat) (k : Know) (p : Pt) (w : Spot), go C n k p w = true → ∀ (θ : Env) (s : Ir.State) (a : Wasm.State),
      Rel C own m0 a0 rest θ k p w s a → Turn (sized C.P C.M l) W C.M calls C.f args m0 a0 (Late (sized C.P C.M 2) (Reaches C own m0 a0 rest)) s a := by
  have hl : 1 ≤ l := Nat.le_of_succ_le hl2
  intro n
  induction n with
  | zero => intro k p w h; cases h
  | succ n ih =>
    intro k p w h θ s a R
    have both : ∀ t, (go C n (k.learn t true) p w && go C n (k.learn t false) p w) = true →
        Turn (sized C.P C.M l) W C.M calls C.f args m0 a0 (Late (sized C.P C.M 2) (Reaches C own m0 a0 rest)) s a := by
      intro t h1
      rw [Bool.and_eq_true] at h1
      rcases R.learn t with h2 | h2
      · exact ih _ _ _ h1.1 θ s a h2
      · exact ih _ _ _ h1.2 θ s a h2
    obtain ⟨fi, hf, H⟩ := R.ir
    have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hf; rfl
    have hi := inext_ok (M := C.M) hL H (cuts := C.cuts) R.knows R.keeps.mem.agree R.keeps.mem.ok R.mine (R.clear E H0)
    rw [← hs] at hi
    unfold go at h
    split at h
    · rename_i y hy
      obtain ⟨a', h1, h2⟩ := bulk_ok E hb R hy
      exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
    rcases hi with ⟨q, hw⟩ | hi
    · exact .wrong (C := sized C.P C.M l) q a hw (.here _)
    · split at h
      · rename_i e
        rw [e] at hi
        obtain ⟨q, hw⟩ := hi
        rw [← hs] at hw
        exact .wrong (C := sized C.P C.M l) q a hw (.here _)
      · split at h
        · split at h
          · split at h
            · rename_i p' hp
              obtain ⟨fi', h1, h2⟩ := bigStep_ok (m := s.mem) hL H hp
              rw [← hs] at h1
              exact turn_before (C := sized C.P C.M l) h1 (.here _) (ih _ _ _ h θ _ a
                ⟨⟨fi', rfl, h2⟩, R.frames, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, R.keeps, R.knows⟩)
            split at h
            · rename_i y hy
              rcases bigLoad_ok hL H R.knows R.keeps.mem.agree R.keeps.mem.ok (R.clear E H0) hy with ⟨q, hw⟩ | ⟨fi', h1, h2, h3⟩
              · rw [← hs] at hw
                exact .wrong (C := sized C.P C.M l) q a hw (.here _)
              · rw [← hs] at h1
                have h4 := bigLoad_same hy
                exact turn_before (C := sized C.P C.M l) h1 (.here _) (ih _ _ _ h θ _ a
                  ⟨⟨fi', rfl, h2⟩, R.frames, R.left, R.top, by rw [h4]; exact R.area, by rw [h4]; exact R.globals, by rw [h4]; exact R.mine, by rw [h4]; exact R.offs, by rw [h4]; exact R.cap, R.keeps, h3⟩)
            rw [Bool.and_eq_true, Bool.and_eq_true] at h
            obtain ⟨⟨_, hq⟩, h⟩ := h
            split at h
            · rename_i y hy
              exact pick_ok hl2 hL E H0 hb hq R hf H hy hind fun θ' s' a' h1 => ⟨n, θ', _, _, _, h, h1⟩
            · split at h
              · rename_i w' hw
                obtain ⟨a', h1, h2⟩ := R.step hb hq hw
                exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
              · rename_i w' i op v hw
                obtain ⟨a', h1, h2⟩ := R.put E hb hq hw
                exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
              · exact both _ h
              · cases h
          · rename_i x hx
            rw [Bool.and_eq_true] at h
            obtain ⟨hq, h⟩ := h
            split at h
            · rename_i y hy
              exact turn_calls hof (hand_ok hl hL E H0 hb hq R hf H hx hy fun θ' s' a' h1 => Late.now ⟨n, θ', _, _, _, h, h1⟩)
            · split at h
              · rename_i w' hw
                obtain ⟨a', h1, h2⟩ := R.step hb hq hw
                exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
              · rename_i w' i op v hw
                obtain ⟨a', h1, h2⟩ := R.put E hb hq hw
                exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
              · exact both _ h
              · cases h
        · rename_i x hx
          rw [Bool.and_eq_true] at h
          obtain ⟨hq, h⟩ := h
          split at h
          · rename_i y hy
            rcases make_ok hL E H0 hb hq R hf H hx hy with ⟨q, hw⟩ | ⟨θ', s', a', h1, h2, h3⟩
            · exact .wrong (C := sized C.P C.M l) q a hw (.here _)
            · exact turn_before (C := sized C.P C.M l) h1 (goes_same h2) (ih _ _ _ h θ' s' a' h3)
          · split at h
            · rename_i w' hw
              obtain ⟨a', h1, h2⟩ := R.step hb hq hw
              exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
            · rename_i w' i op v hw
              obtain ⟨a', h1, h2⟩ := R.put E hb hq hw
              exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
            · exact both _ h
            · cases h
      · rename_i k' p' e
        rw [e] at hi
        obtain ⟨⟨fi', h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := hi
        rw [← hs] at h1
        refine turn_before (C := sized C.P C.M l) h1 (.here _) (ih _ _ _ h θ _ a ⟨⟨fi', rfl, h2⟩, R.frames, R.left, R.top, ?_, ?_, ?_, ?_, ?_, R.keeps, h3⟩)
        · intro hb; rw [h8]; exact R.area hb
        · rw [h5]; exact R.globals
        · rw [h5, h6]; exact R.mine
        · rw [h5, h6]; exact R.offs
        · rw [h7]; exact R.cap
      · exact both _ h
      · rename_i e he
        rw [he] at hi
        rw [Bool.and_eq_true] at h
        obtain ⟨hq, h⟩ := h
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · exact fin_ok E h0 H0 L U hb hq R hf hi h
        · cases e with
          | cut blk env =>
            unfold meet at h
            dsimp only at h
            split at h
            · rename_i w' hw
              obtain ⟨hd, hm, h1⟩ := List.any_eq_true.mp h
              obtain ⟨fi', h2, h3⟩ := hi
              rw [H.fn] at h3
              rw [← hs] at h2
              obtain ⟨a', h4, h5⟩ := R.step hb hq hw
              obtain ⟨θ', h6⟩ := land_ok h5 h3 h1
              obtain ⟨n', h7⟩ := HH hd hm
              exact .go (C := sized C.P C.M l) _ a' h2 (.inl ⟨a', h4, .here _⟩) (Late.now ⟨n', θ', _, _, _, h7, h6⟩)
            · cases h
          | store _ _ _ => cases h
          | call _ _ _ => cases h
          | ret _ => cases h
          | trap _ _ => cases h
          | halt => cases h
        · exact area_ok E h0 H0 hb hq R hf hi h
        · split at h
          · rename_i x hx
            cases e with
            | store t ty v =>
              rcases store_ok E H0 hb hq R hf H hi hx with ⟨q, hw⟩ | ⟨θ', s', a', h1, h2, h3⟩
              · exact .wrong (C := sized C.P C.M l) q a hw (.here _)
              · exact turn_before (C := sized C.P C.M l) h1 (goes_same h2) (ih _ _ _ h θ' s' a' h3)
            | call g res as =>
              exact turn_calls hof (call_ok hl E H0 hb hq R hf H hi hx fun θ' s' a' h1 => Late.now ⟨n, θ', _, _, _, h, h1⟩)
            | ret _ => cases hx
            | trap _ _ => cases hx
            | cut _ _ => cases hx
            | halt => cases hx
          · split at h
            · rename_i x hx
              cases e with
              | call g res as => exact turn_calls hof (callB_ok hl E H0 hb hq R hf H hi hx fun θ' s' a' h1 => Late.now ⟨n, θ', _, _, _, h, h1⟩)
              | store _ _ _ => cases hx
              | ret _ => cases hx
              | trap _ _ => cases hx
              | cut _ _ => cases hx
              | halt => cases hx
            split at h
            · rename_i w' hw
              obtain ⟨a', h1, h2⟩ := R.step hb hq hw
              exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
            · rename_i w' i op v hw
              obtain ⟨a', h1, h2⟩ := R.put E hb hq hw
              exact turn_before (C := sized C.P C.M l) (.here _) (.more (C := sized C.P C.M l) h1 (.here _)) (ih _ _ _ h θ s a' h2)
            · exact both _ h
            · cases h

end Go

def paramsS (T : Types) : Nat → List Ty → Option (List Arg)
  | _, [] => some []
  | n, t :: ts => match kind T t with
    | some sh => (paramsS T (n + sh.tys.length) ts).map fun as => (sh, canonS sh (paramSV n sh.tys)) :: as
    | none => none

theorem paramSV_length : ∀ (n : Nat) (ts : List ValTy), (paramSV n ts).length = ts.length
  | _, [] => rfl
  | n, _ :: ts => by show (paramSV (n + 1) ts).length + 1 = _; rw [paramSV_length]; rfl

theorem atoms_split {θ : Env} : ∀ {p q : List Value} {n : Nat}, Atoms θ n (p ++ q) → Atoms θ n p ∧ Atoms θ (n + p.length) q
  | [], _, _, h => ⟨trivial, h⟩
  | v :: p, q, n, h => by
    obtain ⟨h1, h2⟩ := atoms_split (p := p) h.2
    refine ⟨⟨h.1, h1⟩, ?_⟩
    rw [List.length_cons, show n + (p.length + 1) = n + 1 + p.length by omega]
    exact h2

theorem paramsS_ok {P : Prog} {T : Types} {g : Memory} {top : Nat} {θ : Env} : ∀ {ts : List Ty} {n : Nat} {xs : List Val} {vs : List Value}
    {as : List Arg}, Args P T g top ts xs vs → Atoms θ n vs → paramsS T n ts = some as → Ars θ as xs ∧ (flat as).map (val θ) = vs
  | [], n, [], vs, as, h, _, hp => by
    cases hp
    have h : vs = [] := h
    subst h
    exact ⟨trivial, rfl⟩
  | [], _, _ :: _, _, _, h, _, _ => (h : False).elim
  | _ :: _, _, [], _, _, h, _, _ => (h : False).elim
  | t :: ts, n, x :: xs, vs, as, h, ha, hp => by
    obtain ⟨p, q, rfl, h1, _, h2⟩ := h
    obtain ⟨h3, h4⟩ := atoms_split ha
    unfold paramsS at hp
    split at hp
    · rename_i sh hk
      obtain ⟨as', h5, h6⟩ := Option.map_eq_some_iff.mp hp
      cases h6
      obtain ⟨h7, h8⟩ := rep_is hk h1 h3
      have h9 : p.length = sh.tys.length := by rw [← h8, List.length_map, paramSV_length]
      rw [h9] at h4
      obtain ⟨h10, h11⟩ := paramsS_ok h2 h4 h5
      obtain ⟨h12, h13⟩ := canonS_ok h7
      refine ⟨⟨h12, h10⟩, ?_⟩
      show (canonS sh (paramSV n sh.tys) ++ flat as').map (val θ) = _
      rw [List.map_append, h13, h8, h11]
    · cases hp

def zerosS (ls : List (Nat × ValTy)) : List SV := ls.flatMap fun p => List.replicate p.1 ⟨p.2, .const 0⟩

theorem zerosS_ok (θ : Env) (ls : List (Nat × ValTy)) : (zerosS ls).map (val θ) = ls.flatMap fun p => List.replicate p.1 p.2.zero := by
  unfold zerosS
  rw [List.map_flatMap]
  congr 1
  funext p
  rw [List.map_replicate]
  congr 1

def tightT (need floor : Nat) : Tm :=
  mkLow (mkBin .i32 .or (mkRel .i32 .ltU (frT 0 0) (.const (BitVec.ofNat 64 need))) (mkRel .i32 .ltU (frT need 0) (.const (BitVec.ofNat 64 floor))))

theorem frT_low {θ : Env} (n : Nat) (h : n < 2 ^ 32) : (lo (eval θ (frT n 0))).toNat = ((θ.atom 0).toNat % 2 ^ 32 + (2 ^ 32 - n)) % 2 ^ 32 := by
  unfold frT
  rw [mkAdd_eval]
  show (lo (up (lo (up (lo (θ.atom 0))) + lo (BitVec.ofNat 64 _)))).toNat = _
  rw [lo_up, lo_up, BitVec.toNat_add, lo_toNat, lo_toNat, BitVec.toNat_ofNat]
  omega

theorem tightT_ok {θ : Env} {need floor : Nat} (hz : (θ.atom 0).toNat < 2 ^ 32) (h1 : need < 2 ^ 32) (h2 : floor < 2 ^ 32) (h3 : need + floor < 2 ^ 32) :
    eval θ (tightT need floor) ≠ 0 ↔ (θ.atom 0).toNat < floor + need := by
  unfold tightT
  rw [mkLow_eval, mkBin_eval, mkRel_eval, mkRel_eval]
  have e1 : relV .i32 .ltU (eval θ (frT 0 0)) (eval θ (.const (BitVec.ofNat 64 need))) = b2 (decide ((θ.atom 0).toNat < need)) := by
    show b2 ((lo (eval θ (frT 0 0))).ult (lo (BitVec.ofNat 64 need))) = _
    unfold BitVec.ult
    rw [frT_low 0 (by decide), lo_toNat, BitVec.toNat_ofNat]
    exact congrArg b2 (decide_eq_decide.mpr (by omega))
  have e2 : relV .i32 .ltU (eval θ (frT need 0)) (eval θ (.const (BitVec.ofNat 64 floor))) =
      b2 (decide (((θ.atom 0).toNat % 2 ^ 32 + (2 ^ 32 - need)) % 2 ^ 32 < floor)) := by
    show b2 ((lo (eval θ (frT need 0))).ult (lo (BitVec.ofNat 64 floor))) = _
    unfold BitVec.ult
    rw [frT_low need h1, lo_toNat, BitVec.toNat_ofNat]
    exact congrArg b2 (decide_eq_decide.mpr (by omega))
  rw [e1, e2]
  by_cases h4 : (θ.atom 0).toNat < need
  · rw [decide_eq_true h4]
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    cases decide (((θ.atom 0).toNat % 2 ^ 32 + (2 ^ 32 - need)) % 2 ^ 32 < floor) <;> decide
  · rw [decide_eq_false h4]
    by_cases h5 : ((θ.atom 0).toNat % 2 ^ 32 + (2 ^ 32 - need)) % 2 ^ 32 < floor
    · rw [decide_eq_true h5]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
    · rw [decide_eq_false h5]
      exact ⟨fun h => absurd (by decide) h, fun h => by omega⟩

theorem Enter.keeps {P : Prog} {M : Ir.Module} {f : FnId} {args : List Val} {m0 : Mem} {a0 : Wasm.State} (E : Enter P M f args m0 a0) :
    Keeps P M f [] m0 a0 m0 a0 where
  globals := by obtain ⟨v, gs, h⟩ := E.stack; exact ⟨v, v, gs, h, h⟩
  align := E.align
  low := E.low
  down := Nat.le_refl _
  mem := E.mem
  mine := fun _ h => (nomatch h)
  live := fun _ h => .inl h
  slots := fun _ h _ => h
  size := Nat.le_refl _
  kept := fun _ _ h _ _ _ => h

def needOf (body : Wasm.Body) : Nat :=
  match body.code[(0 : Nat)]?, body.code[(1 : Nat)]? with
  | some (.globalGet 0), some (.i32Const n) => n.toNat
  | _, _ => 0

theorem needOf_lt (body : Wasm.Body) : needOf body < 2 ^ 32 := by
  unfold needOf
  split
  · exact BitVec.isLt _
  · decide

def know0 (n need cap : Nat) (offs : List (Nat × Nat)) (spans : List (Tm × Nat)) : Know := ⟨[], spans, [], n + 2, 0, need, offs, cap⟩

def spot0 (body : Wasm.Body) (as : List Arg) : Spot := ⟨0, flat as ++ zerosS body.locals, [], []⟩

def slotSpans (need : Nat) (offs : List (Nat × Nat)) : List (Tm × Nat) := (offs.filter fun o => decide (0 < o.2)).map fun o => (frT need o.1, o.2)

theorem exec_const (M : Wasm.Module) (b : Wasm.Body) (a : Wasm.State) (fr : Wasm.Frame) (rest : List Wasm.Frame) (v : BitVec 32) :
    Wasm.exec M b a fr rest (.i32Const v) = .next { a with frames := fr.go (.i32 v :: fr.stack) :: rest } := by
  obtain ⟨f, pc, ar, ls, st, bs⟩ := fr
  cases st <;> rfl

def noRoom (C : Ctx) (y : Spot) : Bool :=
  C.body.code[y.pc]? == some .unreachable || match C.body.code[y.pc]?, C.body.code[y.pc + 1]?, C.body.code[y.pc + 2]?, C.body.code[y.pc + 3]?, y.stack with
    | some (.globalSet 0), some (.i32Const 5), some (.i32Const n), some (.call h), v :: _ =>
      n.toNat == 4294967295 && C.P.handler == some h && v.ty == .i32
    | _, _, _, _, _ => false

theorem noRoom_ok {C : Ctx} {y : Spot} (h : noRoom C y = true) {θ : Env} {a : Wasm.State} {rest : List Wasm.Frame} (hb : C.P.mod.body? C.wf = some C.body)
    (hf : a.frames = frameOf θ C.wf C.ar y :: rest) {v : Value} {gs : List Value} (hg : a.globals = v :: gs) :
    ∃ b, Wasm.Steps C.P.mod a b ∧ ((∃ st, Tells C.P .stackOverflow st b) ∨ Wasm.step C.P.mod b = .trap .unreachable) := by
  unfold noRoom at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · refine ⟨a, .here _, .inr ?_⟩
    rw [Wasm.step_eq hf hb h]
    rfl
  · split at h
    · rename_i n hd x st c1 c2 c3 c4 hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hn : n = BitVec.ofNat 32 (2 ^ 32 - 1) := BitVec.eq_of_toNat_eq h1
      let f0 : Wasm.Frame := frameOf θ C.wf C.ar y
      let s0 := st.map (val θ)
      have e0 : f0 = { f0 with stack := .i32 (lo (eval θ x.tm)) :: s0 } := by
        show frameOf θ C.wf C.ar y = _
        unfold frameOf
        rw [hs, List.map_cons, val32 h3]
        rfl
      let a1 : Wasm.State := { a with frames := { f0 with pc := y.pc + 1, stack := s0 } :: rest, globals := .i32 (lo (eval θ x.tm)) :: gs }
      let a2 : Wasm.State := { a1 with frames := { f0 with pc := y.pc + 2, stack := .i32 5 :: s0 } :: rest }
      let a3 : Wasm.State := { a1 with frames := { f0 with pc := y.pc + 3, stack := .i32 n :: .i32 5 :: s0 } :: rest }
      have t1 : Wasm.step C.P.mod a = .next a1 := by
        rw [Wasm.step_eq hf hb c1]
        show Wasm.exec _ _ _ f0 _ _ = _
        rw [e0]
        unfold Wasm.exec
        dsimp only
        rw [hg]
        rfl
      have t2 : Wasm.step C.P.mod a1 = .next a2 := by
        rw [Wasm.step_eq (fr := { f0 with pc := y.pc + 1, stack := s0 }) rfl hb c2]
        exact exec_const _ _ _ _ _ _
      have t3 : Wasm.step C.P.mod a2 = .next a3 := by
        rw [Wasm.step_eq (fr := { f0 with pc := y.pc + 2, stack := .i32 5 :: s0 }) rfl hb c3]
        rfl
      refine ⟨a3, .more t1 (.more t2 (.more t3 (.here _))), .inl ⟨none, .inr ⟨hd, C.body, _, rest, 2 ^ 32 - 1, s0, h2, rfl, hb, c4, ?_, .inr ⟨rfl, .inl rfl⟩⟩⟩⟩
      show Value.i32 n :: .i32 5 :: s0 = _
      rw [hn]
      rfl
    · cases h

def framed (C : Ctx) (need : Nat) (as : List Arg) : Option Spot :=
  let k := know0 (flat as).length 0 0 [] []
  let t := tightT need (C.P.floor C.wf)
  let y := wsteps C (k.learn t true) 20 (spot0 C.body as)
  let n := wsteps C (k.learn t false) 20 (spot0 C.body as)
  if noRoom C y = true ∧ (C.P.asks C.wf n.pc).isNone = true ∧ C.body.code[n.pc]? = some (.globalSet 0) ∧
    need % 16 = 0 ∧ need + C.P.floor C.wf < 4294967296 ∧ C.P.need C.wf = need ∧ C.P.lo ≤ C.P.floor C.wf ∧ 0 < C.P.floor C.wf
  then match n.stack with
    | v :: st => if v.ty = .i32 ∧ v.tm = frT need 0 then some (n.go st) else none
    | _ => none
  else none

def preOf (T : Types) (ret : Option Ty) : List Arg := if byArea T ret then [(.ptr, [⟨.i64, .atom 1⟩])] else []

def begin' (C : Ctx) (b : Ir.Block) (pre as : List Arg) : Option (Know × Pt × Spot) :=
  let need := needOf C.body
  let offs := layOut (Ir.slotLays C.M.tab.types b) 0
  let p : Pt := ⟨0, 0, bindP b.params as [], []⟩
  if layOk need (Ir.slotLays C.M.tab.types b) offs 0 = true then
    let k := know0 (flat (pre ++ as)).length need C.P.lo offs (slotSpans need offs)
    if need = 0 then some (k, p, spot0 C.body (pre ++ as)) else (framed C need (pre ++ as)).map fun w => (k, p, w)
  else none

def acceptBy (cuts : List Nat) (heads : List Head) (P : Prog) (M : Ir.Module) (fuel : Nat) (f : FnId) : Bool :=
  match M.head? f, M.block? f 0, P.fn f with
  | some h, some b, some wf => match P.mod.body? wf, P.mod.sig? wf, paramsS M.tab.types (1 + (preOf M.tab.types h.ret).length) h.params with
    | some body, some t, some as =>
      let C : Ctx := ⟨P, M, f, wf, t.results.length, body, cuts, heads⟩
      heads.all (fun h => go C fuel h.know { h.pt with big := [] } h.spot) && match begin' C b (preOf M.tab.types h.ret) as with
        | some s => go C fuel s.1 s.2.1 s.2.2
        | none => false
    | _, _, _ => false
  | _, _, _ => false

theorem slotSpans_ok {θ : Env} {g : Memory} {k : Know} {need : Nat} {offs : List (Nat × Nat)} (hn : k.need = need) (ho : k.offs = offs)
    (hb : need ≤ (θ.atom 0).toNat ∧ (θ.atom 0).toNat ≤ g.size ∧ (θ.atom 0).toNat < 2 ^ 32) (hc : k.cap ≤ (θ.atom 0).toNat - need)
    (h : ∀ o ∈ offs, o.1 + max 1 o.2 ≤ need) : ∀ p ∈ slotSpans need offs, SpanOk θ g k p := by
  intro p hp
  obtain ⟨o, h1, rfl⟩ := List.mem_map.mp hp
  obtain ⟨h2, h3⟩ := List.mem_filter.mp h1
  have h3 := of_decide_eq_true h3
  have h4 := h o h2
  have e := frT_ok (j := o.1) hb.1 hb.2.2 (by omega)
  unfold SpanOk
  dsimp only
  rw [e]
  refine ⟨h3, by omega, by omega, fun i hi hs => ?_⟩
  rw [hn, ho] at hs
  exact hs.2.2 o h2 ⟨by omega, by omega⟩

theorem start_some {M : Ir.Module} {f : FnId} {b : Ir.Block} {args : List Val} {m0 : Mem} {rs : List Region} (hb : M.block? f 0 = some b)
    (hl : ¬ args.length < b.params.length) (hp : Ir.Placeds (Ir.slotLays M.tab.types b) rs) (hf : Ir.Free rs m0.live) :
    Ir.start M ⟨false, rs.map (·.base), fun _ => 0⟩ f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ := by
  unfold Ir.start Ir.enter
  rw [hb]
  dsimp only
  rw [ite_eq_right hl, Ir.place_of hp hf]

theorem framed_ok {C : Ctx} {need l : Nat} {as : List Arg} {w : Spot} (h : framed C need as = some w) {θ : Env} {a0 : Wasm.State}
    {rest : List Wasm.Frame} (hb : C.P.mod.body? C.wf = some C.body) (hf : a0.frames = frameOf θ C.wf C.ar (spot0 C.body as) :: rest)
    {v : BitVec 32} {gs : List Value} (hg : a0.globals = .i32 v :: gs) (ht : (θ.atom 0).toNat = sp a0) (hm : θ.mem 0 = a0.mem)
    (hz : a0.mem.size ≤ 2 ^ 32) (hs : sp a0 ≤ a0.mem.size) :
    Fault C.P a0 ∨ need ≤ sp a0 ∧ C.P.lo ≤ sp a0 - need ∧ 0 < sp a0 - need ∧ need % 16 = 0 ∧
      ∃ a, Goes (sized C.P C.M l) a0 [] a ∧ a.frames = frameOf θ C.wf C.ar w :: rest ∧ a.mem = a0.mem ∧ a.left = a0.left ∧
        a.globals = .i32 (lo (eval θ (frT need 0))) :: gs := by
  have hsp : sp a0 < 2 ^ 32 := by rw [sp_of hg]; exact v.isLt
  have K : Knows θ a0.mem (know0 (flat as).length 0 0 [] []) := by
    refine ⟨fun _ h => (nomatch h), ⟨by show (θ.mem 0).size = _; rw [hm], fun x _ => by show (θ.mem 0).get x = _; rw [hm]⟩, fun _ h => (nomatch h), hz,
      ⟨Nat.zero_le _, by omega, by omega⟩, fun _ h => (nomatch h)⟩
  have hg' : ∃ gs, a0.globals = .i32 (lo (eval θ (frT 0 0))) :: gs := by
    refine ⟨gs, hg.trans ?_⟩
    congr 2
    refine BitVec.eq_of_toNat_eq ?_
    rw [frT_low 0 (by decide), ht, sp_of hg]
    have := v.isLt
    omega
  unfold framed at h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
    have T := tightT_ok (θ := θ) (need := need) (floor := C.P.floor C.wf) (by omega) (by omega) (by omega) (by omega)
    split at h
    · rename_i x st hx
      split at h <;> cases h
      rename_i hx2
      by_cases hy : (θ.atom 0).toNat < C.P.floor C.wf + need
      · have K' : Knows θ a0.mem ((know0 (flat as).length 0 0 [] []).learn (tightT need (C.P.floor C.wf)) true) :=
          ⟨learnN_holds 3 K.facts ⟨fun _ => rfl, fun _ => T.mpr hy⟩, ⟨K.view.size, K.view.get⟩, K.spans, K.size, K.base, K.cells⟩
        obtain ⟨b, hb1, hb2, _⟩ := wsteps_ok (n := 20) (l := l) hb K' hf hg'
        obtain ⟨b2, k1, k2⟩ := noRoom_ok c1 (a := b) (rest := rest) (θ := θ) hb (by rw [hb1]) (by rw [hb1]; exact hg)
        exact .inl (.frame (b := b2) (w := C.wf) (by unfold Wasm.State.at?; rw [hf]; rfl) (by rw [c6, ← ht]; exact hy) (hb2.trans k1) k2)
      · have K' : Knows θ a0.mem ((know0 (flat as).length 0 0 [] []).learn (tightT need (C.P.floor C.wf)) false) :=
          ⟨learnN_holds 3 K.facts ⟨fun h => absurd (T.mp h) hy, fun h => (nomatch h)⟩, ⟨K.view.size, K.view.get⟩, K.spans, K.size, K.base, K.cells⟩
        obtain ⟨b, hb1, _, hb2⟩ := wsteps_ok (n := 20) (l := l) hb K' hf hg'
        refine .inr ⟨by omega, by omega, by omega, c4, ?_⟩
        let u0 := wsteps C ((know0 (flat as).length 0 0 [] []).learn (tightT need (C.P.floor C.wf)) false) 20 (spot0 C.body as)
        have hst : Wasm.step C.P.mod b = .next { b with frames := frameOf θ C.wf C.ar (u0.go st) :: rest, globals := .i32 (lo (eval θ (frT need 0))) :: gs } := by
          rw [Wasm.step_eq (by rw [hb1]) hb c3]
          have e1 : ∀ u : Spot, u.stack = x :: st → frameOf θ C.wf C.ar u = { frameOf θ C.wf C.ar u with stack := .i32 (lo (eval θ (frT need 0))) :: st.map (val θ) } := by
            intro u hu
            unfold frameOf; rw [hu, List.map_cons, val32 hx2.1, hx2.2]
          rw [e1 _ hx]
          unfold Wasm.exec
          dsimp only
          rw [show b.globals = .i32 v :: gs by rw [hb1]; exact hg]
          rfl
        have ha : askAt C.P b = none := by
          unfold askAt Wasm.State.at?
          rw [hb1]
          exact Option.isNone_iff_eq_none.mp c2
        exact ⟨_, hb2.trans (.more (C := sized C.P C.M l) (move_of ha hst) (.here _)), rfl, by rw [hb1], by rw [hb1], rfl⟩
    · cases h
  · cases h

theorem acceptBy_ok {cuts : List Nat} {heads : List Head} {P : Prog} {M : Ir.Module} {W : World} {fuel : Nat} {f : FnId} (hL : Placed P W) (L : Quiet P) (H : Above P M f) (U : Mute W)
    (hP : 0 < P.lo) (h : acceptBy cuts heads P M fuel f = true) {l : Nat} (hl : 2 ≤ l) : GoalAt l P W M (callsV P M) f := by
  intro args m0 a0 E
  obtain ⟨hd, b, wf, fr, caller, tl, vs, e1, e2, _, _, e3, e4, e5, e6, e7⟩ := E.head
  obtain ⟨v, gs, hg⟩ := E.stack
  have hsp : sp a0 < 2 ^ 32 := by rw [sp_of hg]; exact v.isLt
  have hh := E.high
  have hz := E.mem.size
  have hlo := E.low
  unfold acceptBy at h
  rw [e1, e2, e4] at h
  dsimp only at h
  split at h
  · rename_i body t as h1 h2 h3
    rw [Bool.and_eq_true] at h
    obtain ⟨h5, h6⟩ := h
    unfold Wasm.Module.activation at e6
    rw [h1, h2] at e6
    cases e6
    let C : Ctx := ⟨P, M, f, wf, t.results.length, body, cuts, heads⟩
    have HH : ∀ h ∈ C.heads, ∃ n, go C n h.know { h.pt with big := [] } h.spot = true := fun x hx => ⟨fuel, List.all_eq_true.mp h5 x hx⟩
    let θ : Env := ⟨fun i => if i = 0 then BitVec.ofNat 64 (sp a0) else bitsV (vs.getD (i - 1) (.i32 0)), fun _ => a0.mem⟩
    have ht : (θ.atom 0).toNat = sp a0 := by show (BitVec.ofNat 64 (sp a0)).toNat = _; rw [BitVec.toNat_ofNat]; omega
    have ha : Atoms θ 1 vs := atoms_ok fun i v hv => by
      show (if 1 + i = 0 then _ else bitsV (vs.getD (1 + i - 1) (.i32 0))) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hv]
      rfl
    have hpre : Ars θ as args ∧ (flat (preOf M.tab.types hd.ret ++ as)).map (val θ) = vs := by
      unfold preOf at h3 ⊢
      by_cases hx : byArea M.tab.types hd.ret = true
      · rw [ite_eq_left hx] at e7 h3 ⊢
        obtain ⟨out, xs, rfl, e8⟩ := e7
        obtain ⟨u1, u2⟩ := paramsS_ok e8 ha.2 h3
        refine ⟨u1, ?_⟩
        show Value.i64 (θ.atom 1) :: (flat as).map (val θ) = _
        rw [u2]
        rfl
      · rw [ite_eq_right hx] at e7 h3 ⊢
        exact paramsS_ok e7 ha h3
    have harea : C.box = true → 1 < (flat (preOf M.tab.types hd.ret ++ as)).length + 2 ∧
        ∀ fr, a0.frames = fr :: caller :: tl → fr.locals[0]? = some (.i64 (θ.atom 1)) := by
      intro hx
      have hx : byArea M.tab.types hd.ret = true := by unfold Ctx.box at hx; rw [show C.M.head? C.f = some hd from e1] at hx; exact hx
      rw [ite_eq_left hx] at e7
      obtain ⟨out, xs, rfl, _⟩ := e7
      refine ⟨by omega, fun fr hf => ?_⟩
      rw [e5] at hf
      cases hf
      rfl
    generalize preOf M.tab.types hd.ret = pre at hpre harea h6
    obtain ⟨h7, h8⟩ := hpre
    have hlen : ¬ args.length < b.params.length := by
      obtain ⟨hd', k1, k2, _⟩ := E.typed
      rw [e1] at k1
      cases k1
      rw [← k2, ← e3, List.length_map]
      exact Nat.lt_irrefl _
    have hf0 : a0.frames = frameOf θ wf t.results.length (spot0 body (pre ++ as)) :: caller :: tl := by
      refine e5.trans ?_
      unfold spot0 frameOf
      dsimp only
      rw [List.map_append, h8, zerosS_ok]
      rfl
    split at h6
    · rename_i s hs
      unfold begin' at hs
      dsimp only at hs
      split at hs
      · rename_i hlay
        have hbd := layOk_bounds hlay
        have knows : ∀ g : Memory, g = a0.mem → needOf body ≤ sp a0 → P.lo ≤ sp a0 - needOf body →
            Knows θ g (know0 (flat (pre ++ as)).length (needOf body) P.lo (layOut (Ir.slotLays M.tab.types b) 0) (slotSpans (needOf body) (layOut (Ir.slotLays M.tab.types b) 0))) := by
          intro g hge u1 u2
          subst hge
          have hbs : needOf body ≤ (θ.atom 0).toNat ∧ (θ.atom 0).toNat ≤ a0.mem.size ∧ (θ.atom 0).toNat < 2 ^ 32 := by rw [ht]; omega
          exact ⟨fun _ h => (nomatch h), ⟨rfl, fun _ _ => rfl⟩, slotSpans_ok rfl rfl hbs (by rw [ht]; exact u2) fun o ho => (hbd o ho).2, hz.2, hbs,
            fun _ h => (nomatch h)⟩
        have body_ : ∀ a : Wasm.State, needOf body ≤ sp a0 → P.lo ≤ sp a0 - needOf body → 0 < sp a0 - needOf body → needOf body % 16 = 0 → a.mem = a0.mem → a.left = a0.left →
            a.globals = .i32 (lo (eval θ (frT (needOf body) 0))) :: gs → ∀ w, a.frames = frameOf θ wf t.results.length w :: caller :: tl →
            Goes (sized P M l) a0 [] a →
            go C fuel (know0 (flat (pre ++ as)).length (needOf body) P.lo (layOut (Ir.slotLays M.tab.types b) 0) (slotSpans (needOf body) (layOut (Ir.slotLays M.tab.types b) 0)))
              ⟨0, 0, bindP b.params as [], []⟩ w = true → ∃ R, Leaf.FnSim (sized P M l) W M (callsV P M) f args m0 a0 R := by
          intro a u1 u2 u3 u4 u5 u6 u7 w u8 u9 u10
          have h16 : (sp a0 - needOf body) % 16 = 0 := by have := E.align; omega
          have hlt : sp a0 - needOf body + needOf body < 2 ^ 64 := by omega
          have p1 := (layOk_placed h16 u3 hlt hlay).1
          have p2 := regs_free h16 u3 hlt hlay (live := m0.live) (fun q hq => .inr (by have := (H args m0 a0 E q hq).1; omega))
            (fun q hq => .inr (by have := (H args m0 a0 E q hq).1; omega))
          have hspa : sp a = sp a0 - needOf body := by
            rw [sp_of u7, frT_low _ (by omega), ht]; omega
          have hK : Keeps P M f (regs (sp a0 - needOf body) (layOut (Ir.slotLays M.tab.types b) 0)) m0 a0
              (m0.open (regs (sp a0 - needOf body) (layOut (Ir.slotLays M.tab.types b) 0))) a := by
            refine E.keeps p1 p2 ⟨v, _, gs, hg, u7⟩ (by rw [hspa]; exact h16) (by rw [hspa]; exact u2) (by rw [hspa]; omega) u5 fun r hr => ?_
            obtain ⟨o, ho, rfl⟩ := regs_mem hr
            have := (hbd o ho).2
            dsimp only
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hspa]
            omega
          have hR : Rel C (regs (sp a0 - needOf body) (layOut (Ir.slotLays M.tab.types b) 0)) m0 a0 (caller :: tl) θ
              (know0 (flat (pre ++ as)).length (needOf body) P.lo (layOut (Ir.slotLays M.tab.types b) 0) (slotSpans (needOf body) (layOut (Ir.slotLays M.tab.types b) 0)))
              ⟨0, 0, bindP b.params as [], []⟩ w ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, regs (sp a0 - needOf body) (layOut (Ir.slotLays M.tab.types b) 0), .none⟩],
                m0.open (regs (sp a0 - needOf body) (layOut (Ir.slotLays M.tab.types b) 0))⟩ a :=
            ⟨⟨_, rfl, rfl, rfl, rfl, rfl, bindP_ok h7 fun v a hv => (nomatch hv), bigNone⟩, u8, u6, ht, harea, ⟨v, gs, hg, u7⟩, by unfold slotsAt regs; rw [ht]; rfl,
              fun o ho => by have := (hbd o ho).2; show o.1 < needOf body; omega, Nat.le_refl _, hK, knows _ u5 u1 u2⟩
          refine ⟨fun s x => (s = _ ∧ x = a0) ∨ Late (sized P M 2) (Reaches C (regs (sp a0 - needOf body) (layOut (Ir.slotLays M.tab.types b) 0)) m0 a0 (caller :: tl)) s x,
            ⟨_, _, start_some e2 hlen p1 p2, .inl ⟨rfl, rfl⟩⟩, ?_⟩
          have hof : ∀ g ∈ callsOf M f, g ∈ callsV P M f := fun g hg => List.mem_append_left _ hg
          have hind : hasInd M f = true → ∀ g ∈ takenBy P M, g ∈ callsV P M f := fun h g hg => List.mem_append_right _ (by rw [ite_eq_left h]; exact hg)
          rintro s x (⟨rfl, rfl⟩ | ⟨d, h8', n, θ', k, p, w', h9, h10⟩)
          · exact turn_mono (fun _ _ h => .inr h) (turn_before (C := sized P M l) (.here _) u9
              (go_ok (C := C) hl hof hind hL E ⟨_, e5⟩ H L U h1 HH _ _ _ _ u10 θ _ _ hR))
          · exact turn_mono (fun _ _ h => .inr h) (turn_before (C := sized P M l) (.here _) (goes_same h8') (go_ok (C := C) hl hof hind hL E ⟨_, e5⟩ H L U h1 HH n k p w' h9 θ' s d h10))
        split at hs
        · rename_i hn
          cases hs
          refine body_ a0 (by omega) (by omega) (by omega) (by omega) rfl rfl ?_ _ hf0 (.here (C := sized P M l) _) h6
          rw [hn, hg]
          congr 2
          refine BitVec.eq_of_toNat_eq ?_
          rw [frT_low 0 (by decide), ht, sp_of hg]
          have := v.isLt
          omega
        · obtain ⟨w, h9, h10⟩ := Option.map_eq_some_iff.mp hs
          cases h10
          rcases framed_ok (C := C) (l := l) h9 h1 hf0 hg ht rfl hz.2 (by omega) with h11 | ⟨u1, u2, u3, u4, a, u5, u6, u7, u8, u9⟩
          · have p1 := (layOk_placed (B := 2 ^ 32 + 16) (need := needOf body) (by decide) (by decide) (by have := needOf_lt body; omega) hlay).1
            have p2 := regs_free (B := 2 ^ 32 + 16) (need := needOf body) (by decide) (by decide) (by have := needOf_lt body; omega) hlay (live := m0.live) (fun q hq => .inl (by have := (H args m0 a0 E q hq).2; omega))
              (fun q hq => .inl (by have := (H args m0 a0 E q hq).2; omega))
            refine ⟨fun _ x => x = a0, ⟨_, _, start_some e2 hlen p1 p2, rfl⟩, ?_⟩
            rintro s x rfl
            exact .tight (C := sized P M l) x (Nat.lt_succ_of_le E.left) (.here (C := sized P M l) _) h11
          · exact body_ a u1 u2 u3 u4 u7 u8 u9 w u6 u5 h6
      · cases hs
    · cases h6
  · cases h

end WasmLeaf.Path
