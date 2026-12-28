import WasmLeaf.Pure
import WasmLeaf.StepI

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label Body)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World)

def noV (v : Nat) : Tm → Bool
  | .atom _ | .const _ => true
  | .bin _ _ a b | .rel _ _ a b => noV v a && noV v b
  | .un _ _ a | .low a | .sext _ a => noV v a
  | .load _ w a => w != v && noV v a
  | .ite c a b => noV v c && noV v a && noV v b

def Env.put (θ : Env) (v : Nat) (g : Memory) : Env := { θ with mem := fun w => if w = v then g else θ.mem w }

theorem noV_eval (θ : Env) (v : Nat) (g : Memory) : ∀ t : Tm, noV v t = true → eval (θ.put v g) t = eval θ t := by
  intro t
  induction t with
  | atom n => intro _; rfl
  | const c => intro _; rfl
  | bin t op a b ha hb => intro h; simp only [noV, Bool.and_eq_true] at h; simp only [eval, ha h.1, hb h.2]
  | rel t op a b ha hb => intro h; simp only [noV, Bool.and_eq_true] at h; simp only [eval, ha h.1, hb h.2]
  | un t op a ha => intro h; simp only [eval, ha h]
  | low a ha => intro h; simp only [eval, ha h]
  | sext n a ha => intro h; simp only [eval, ha h]
  | load op w a ha =>
    intro h
    simp only [noV, Bool.and_eq_true, bne_iff_ne] at h
    have : (θ.put v g).mem w = θ.mem w := ite_eq_right h.1
    simp only [eval, ha h.2, this]
  | ite c a b hc ha hb => intro h; simp only [noV, Bool.and_eq_true] at h; simp only [eval, hc h.1.1, ha h.1.2, hb h.2]

def noVs (v : Nat) (l : List SV) : Bool := l.all fun s => noV v s.tm

theorem noV_val {θ : Env} {v : Nat} {g : Memory} {s : SV} (h : noV v s.tm = true) : val (θ.put v g) s = val θ s := by
  unfold val; rw [noV_eval θ v g s.tm h]

theorem noVs_map {θ : Env} {v : Nat} {g : Memory} {l : List SV} (h : noVs v l = true) : l.map (val (θ.put v g)) = l.map (val θ) := by
  refine List.map_congr_left fun s hs => noV_val ?_
  exact List.all_eq_true.mp h s hs

theorem noVs_is {θ : Env} {v : Nat} {g : Memory} {sh : Sh} {x : Val} {l : List SV} (h : noVs v l = true) (hx : Is θ sh x l) :
    Is (θ.put v g) sh x l := by
  have key : ∀ s ∈ l, eval (θ.put v g) s.tm = eval θ s.tm := fun s hs => noV_eval θ v g _ (List.all_eq_true.mp h s hs)
  cases sh with
  | int it =>
    obtain ⟨z, a, rfl, rfl, hi, hn⟩ := hx
    exact ⟨z, a, rfl, rfl, ⟨hi.fits, (key ⟨vt it.bits, a⟩ (by simp)).trans hi.ev⟩, hn⟩
  | bool => obtain ⟨z, a, rfl, rfl, e⟩ := hx; exact ⟨z, a, rfl, rfl, (key ⟨.i32, a⟩ (by simp)).trans e⟩
  | ptr => obtain ⟨z, a, rfl, rfl, e⟩ := hx; exact ⟨z, a, rfl, rfl, (key ⟨.i64, a⟩ (by simp)).trans e⟩
  | fat => obtain ⟨p, n, a, b, rfl, rfl, e1, e2⟩ := hx; exact ⟨p, n, a, b, rfl, rfl, (key ⟨.i64, a⟩ (by simp)).trans e1, (key ⟨.i64, b⟩ (by simp)).trans e2⟩
  | code => obtain ⟨p, n, a, b, rfl, rfl, e1, e2⟩ := hx; exact ⟨p, n, a, b, rfl, rfl, (key ⟨.i64, a⟩ (by simp)).trans e1, (key ⟨.i64, b⟩ (by simp)).trans e2⟩

def Pt.noV (v : Nat) : Pt → Bool | .ret (some a) => noVs v a.2 | _ => true

def Pend.noV (v : Nat) : Pend → Bool
  | .st _ a x => WasmLeaf.noV v a && WasmLeaf.noV v x.tm
  | .cp a b _ => WasmLeaf.noV v a && WasmLeaf.noV v b
  | .fill a _ => WasmLeaf.noV v a && true

def Sym.clean (S : Sym) (v : Nat) : Bool :=
  noVs v S.locals && noVs v S.stack && S.env.all (fun p => noVs v p.2.2) && WasmLeaf.noV v S.sp && S.slots.all (WasmLeaf.noV v) &&
  S.pend.all (Pend.noV v) && S.facts.all (fun f => WasmLeaf.noV v f.1) &&
  S.mapd.all (fun p => WasmLeaf.noV v p.1) && S.at_.noV v

theorem lookup_mem {e : VEnv} {v : Nat} {a : Arg} (h : e.lookup v = some a) : (v, a) ∈ e := by
  induction e with
  | nil => cases h
  | cons p e ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i hp
      cases h
      have : v = p.1 := by simpa using hp
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

def sameSV (fs : List Fact) (a b : SV) : Bool :=
  a.ty == b.ty && (eqT a.tm b.tm || (a.ty == .i32 && decideT fs (mkRel .i32 .eq a.tm b.tm) == some true) ||
    (a.ty == .i64 && decideT fs (mkRel .i64 .eq a.tm b.tm) == some true))

theorem sameSV_ok {fs : List Fact} {a b : SV} {θ : Env} (h : sameSV fs a b = true) (hf : Holds θ fs) : val θ a = val θ b := by
  unfold sameSV at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, (h2 | h2) | h2⟩ := h
  · unfold val; rw [h1, eqT_eval h2 θ]
  · have h3 := (decideT_eval hf h2.2).mpr rfl
    rw [mkRel_eval, relV_ne] at h3
    simp only [IntRel.eval, beq_iff_eq] at h3
    rw [val_i32 h2.1, val_i32 (h1 ▸ h2.1), h3]
  · have h3 := (decideT_eval hf h2.2).mpr rfl
    rw [mkRel_eval, relV_ne] at h3
    simp only [IntRel.eval, beq_iff_eq] at h3
    rw [val_i64 h2.1, val_i64 (h1 ▸ h2.1), h3]

def sameL (fs : List Fact) : List SV → List SV → Bool
  | [], [] => true
  | a :: as, b :: bs => sameSV fs a b && sameL fs as bs
  | _, _ => false

theorem sameL_ok {fs : List Fact} {θ : Env} (hf : Holds θ fs) : ∀ {l r : List SV}, sameL fs l r = true → l.map (val θ) = r.map (val θ) := by
  intro l
  induction l with
  | nil =>
    intro r h
    cases r with
    | nil => rfl
    | cons b r => cases h
  | cons a l ih =>
    intro r h
    cases r with
    | nil => cases h
    | cons b r =>
      simp only [sameL, Bool.and_eq_true] at h
      rw [List.map_cons, List.map_cons, sameSV_ok h.1 hf, ih h.2]

def retW (T : Types) (hd : Ir.Head) (ar : Nat) (S : Sym) (st : List SV) (fs : List Fact) : Option (List Sym) :=
  if S.pend = [] ∧ S.sp = .low (.atom 0) ∧ ar ≤ st.length then
    match S.at_, hd.ret with
    | .ret none, none => if ar = 0 then some [] else none
    | .done, some t => if byArea T (some t) = true ∧ ar = 0 then some [] else none
    | .ret (some a), some t =>
      if kind T t = some a.1 ∧ byArea T (some t) = false ∧ sameL fs (st.take ar) a.2 = true then some [] else none
    | _, _ => none
  else none

def brW (T : Types) (hd : Ir.Head) (ar : Nat) (S : Sym) (st : List SV) (l : Nat) (fs : List Fact) : Option (List Sym) :=
  if l = S.labels.length then retW T hd ar S st fs
  else match S.labels[l]? with
    | none => none
    | some b => if st.length < b.arity + b.height then none
      else some [{ S with pc := b.cont, stack := st.take b.arity ++ st.drop (st.length - b.height), labels := S.labels.drop (l + 1), facts := fs, wm := true }]

def tabW (T : Types) (hd : Ir.Head) (ar : Nat) (S : Sym) (st : List SV) (c : Tm) (d : Nat) : List Nat → Nat → List Fact → Option (List Sym)
  | [], _, fs => brW T hd ar S st d fs
  | l :: ls, i, fs => if i < 2 ^ 32 then
      branchOn fs (mkRel .i32 .eq c (.const (BitVec.ofNat 64 i))) fun b fs =>
        if b then brW T hd ar S st l fs else tabW T hd ar S st c d ls (i + 1) fs
    else none

def offOk (fs : List Fact) (t : Tm) (off cap : Nat) : Bool := decide (off ≤ cap) || decide (ubF fs (mkLow t) + off < 2 ^ 32)

def addrT (a : Tm) (off : Nat) : Tm := renorm (mkAdd .i32 a (.const (BitVec.ofNat 64 off)))

def inMap (l : List (Tm × Nat)) (t : Tm) (n : Nat) : Bool := l.any fun p => p.1 == t && decide (n ≤ p.2)

def ldTy : LoadOp → ValTy | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | _ => .i32

def stTy : StoreOp → ValTy | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | _ => .i32

def haltW (S : Sym) (i : Instr) : Bool := S.at_ == .halt && S.pend.isEmpty && i == .unreachable

def tellsW (P : Prog) (w : Nat) (S : Sym) (i : Instr) : Bool :=
  match S.at_ with
  | .trap k st => S.pend.isEmpty && (k != .stackOverflow || st != none) &&
    (match i with
     | .unreachable => decide (P.siteAt w S.pc = some (k, st))
     | .call h => decide (P.handler = some h) && (match S.stack with
       | s0 :: s1 :: _ => s0.ty == .i32 && s1.ty == .i32 && s1.tm == .const (BitVec.ofNat 64 (kindCode k)) &&
         ((s0.tm == .const (BitVec.ofNat 64 (2 ^ 32 - 1)) && decide (P.siteAt w S.pc = some (k, st))) || (match st with
          | some n => decide (n < 2 ^ 32 - 1) && s0.tm == .const (BitVec.ofNat 64 n)
          | none => s0.tm == .const (BitVec.ofNat 64 (2 ^ 32 - 1))))
       | _ => false)
     | _ => false)
  | _ => false

def stepW (P : Prog) (T : Types) (hd : Ir.Head) (b : Body) (w ar cap : Nat) (S : Sym) : Option (List Sym) :=
  match b.code[S.pc]? with
  | none => none
  | some i =>
    if tellsW P w S i then some []
    else if haltW S i then some []
    else if P.asks w S.pc ≠ none then none
    else
      let go := fun st => some [{ S with pc := S.pc + 1, stack := st, wm := true }]
      match i, S.stack with
      | .block t, st => (b.span S.pc).map fun e => [{ S with pc := S.pc + 1, labels := ⟨e.stop + 1, t.arity, st.length⟩ :: S.labels, wm := true }]
      | .loop _, st => some [{ S with pc := S.pc + 1, labels := ⟨S.pc, 0, st.length⟩ :: S.labels, wm := true }]
      | .if_ t, c :: st => (b.span S.pc).bind fun e => if c.ty = .i32 then
          branchOn S.facts (mkLow c.tm) fun q fs =>
            if q then some [{ S with pc := S.pc + 1, stack := st, labels := ⟨e.stop + 1, t.arity, st.length⟩ :: S.labels, facts := fs, wm := true }]
            else match e.other with
              | some p => some [{ S with pc := p + 1, stack := st, labels := ⟨e.stop + 1, t.arity, st.length⟩ :: S.labels, facts := fs, wm := true }]
              | none => some [{ S with pc := e.stop + 1, stack := st, facts := fs, wm := true }]
        else none
      | .else_, _ => match S.labels with
        | [] => none
        | l :: ls => some [{ S with pc := l.cont, labels := ls, wm := true }]
      | .end_, st => match S.labels with
        | [] => retW T hd ar S st S.facts
        | _ :: ls => some [{ S with pc := S.pc + 1, labels := ls, wm := true }]
      | .br l, st => brW T hd ar S st l S.facts
      | .brIf l, c :: st => if c.ty = .i32 then
          branchOn S.facts (mkLow c.tm) fun q fs =>
            if q then brW T hd ar S st l fs else some [{ S with pc := S.pc + 1, stack := st, facts := fs, wm := true }]
        else none
      | .brTable ls d, c :: st => if c.ty = .i32 then tabW T hd ar S st c.tm d ls 0 S.facts else none
      | .return_, st => retW T hd ar S st S.facts
      | .localGet x, st => (S.locals[x]?).bind fun v => go (v :: st)
      | .localSet x, v :: st => if x < S.locals.length then some [{ S with pc := S.pc + 1, stack := st, locals := S.locals.set x v, wm := true }] else none
      | .localTee x, v :: st => if x < S.locals.length then some [{ S with pc := S.pc + 1, stack := v :: st, locals := S.locals.set x v, wm := true }] else none
      | .globalGet 0, st => go (⟨.i32, S.sp⟩ :: st)
      | .globalSet 0, v :: st => if v.ty = .i32 then some [{ S with pc := S.pc + 1, stack := st, sp := v.tm, wm := true }] else none
      | .load op x, v :: st =>
        if v.ty = .i32 ∧ offOk S.facts v.tm x.offset cap = true ∧ x.offset < 2 ^ 32 ∧ S.pend = [] ∧ inMap S.mapd (addrT v.tm x.offset) op.bytes = true then
          go (⟨ldTy op, .load op S.ver (addrT v.tm x.offset)⟩ :: st) else none
      | .store op x, v :: a :: st => match S.pend with
        | .st sop to sv :: ps =>
          if a.ty = .i32 ∧ offOk S.facts a.tm x.offset cap = true ∧ x.offset < 2 ^ 32 ∧ sop = op ∧ to = addrT a.tm x.offset ∧ sameSV S.facts sv v = true ∧
              v.ty = stTy op ∧
              inMap S.mapd (addrT a.tm x.offset) op.bytes = true ∧ S.clean (S.ver + 1) = true then
            some [{ S with pc := S.pc + 1, stack := st, pend := ps, ver := S.ver + 1, wm := true }] else none
        | _ => none
      | .memoryFill, n :: f :: d :: st => match S.pend with
        | .fill to k :: ps =>
          if n.ty = .i32 ∧ f.ty = .i32 ∧ d.ty = .i32 ∧ n.tm = .const (BitVec.ofNat 64 k) ∧ k < 2 ^ 32 ∧ f.tm = .const 0 ∧ to = mkLow d.tm ∧
              inMap S.mapd to k = true ∧ S.clean (S.ver + 1) = true then
            some [{ S with pc := S.pc + 1, stack := st, pend := ps, ver := S.ver + 1, wm := true }] else none
        | _ => none
      | .memoryCopy, n :: f :: d :: st => match S.pend with
        | .cp to src k :: ps =>
          if n.ty = .i32 ∧ f.ty = .i32 ∧ d.ty = .i32 ∧ n.tm = .const (BitVec.ofNat 64 k) ∧ k < 2 ^ 32 ∧ src = mkLow f.tm ∧ to = mkLow d.tm ∧
              inMap S.mapd to k = true ∧ inMap S.mapd src k = true ∧ S.clean (S.ver + 1) = true then
            some [{ S with pc := S.pc + 1, stack := st, pend := ps, ver := S.ver + 1, wm := true }] else none
        | _ => none
      | i, st => (pureW S.facts i st).bind go

section Sound

variable {C : Ctx} {θ : Env} {S : Sym} {s : Ir.State} {a : Wasm.State} {body : Body}

def frameAt (C : Ctx) (θ : Env) (S : Sym) (vs : List Value) : Wasm.Frame := ⟨C.w, S.pc, C.ar, S.locals.map (val θ), vs, S.labels⟩

theorem at_eq (h : Rel C θ S s a) : a.at? = some (C.w, S.pc) := by
  unfold Wasm.State.at?; rw [h.frames]; rfl

theorem exec_eq (hb : C.P.mod.body? C.w = some body) (h : Rel C θ S s a) {i : Instr} (hi : body.code[S.pc]? = some i) :
    Wasm.step C.P.mod a = Wasm.exec C.P.mod body a (frameOf C θ S) (C.caller :: C.rest) i :=
  Wasm.step_eq h.frames hb hi

theorem moves (hb : C.P.mod.body? C.w = some body) (h : Rel C θ S s a) {i : Instr} (hi : body.code[S.pc]? = some i)
    (ha : C.P.asks C.w S.pc = none) {b : Wasm.State}
    (he : Wasm.exec C.P.mod body a (frameOf C θ S) (C.caller :: C.rest) i = .next b) : move C.P a = some b := by
  unfold move askAt
  rw [at_eq h, exec_eq hb h hi, he]
  simp only [Option.bind_some, ha]

theorem adv_w (h : Rel C θ S s a) {S' : Sym} {b : Wasm.State} (e1 : S'.at_ = S.at_) (e2 : S'.env = S.env) (e3 : S'.slots = S.slots)
    (e4 : S'.pend = S.pend) (e5 : S'.ver = S.ver) (e6 : S'.mapd = S.mapd) (e7 : S'.im = S.im) (e8 : S'.wm = true)
    (hf : Holds θ S'.facts) (hm : move C.P a = some b) (h1 : b.frames = frameOf C θ S' :: C.caller :: C.rest)
    (h2 : b.globals = .i32 (lo (eval θ S'.sp)) :: C.gs) (h3 : b.left = a.left) (h4 : b.mem = a.mem) (e9 : S'.held = S.held := by rfl) : Adv C S s a [S'] := by
  refine .inr ⟨S', List.mem_singleton.mpr rfl, θ, s, b, ?_, .inl ⟨rfl, e7⟩, .inr ⟨hm, e8⟩⟩
  exact ⟨by rw [e1, e2, e4, h4]; exact h.at_, h1, h2, h3.trans h.left, by rw [e5, h4]; exact h.ver, by rw [e3]; exact h.slots,
    by rw [e4, h4]; exact h.mem, hf, by rw [e6]; exact h.mapd, h.base, by rw [e4, h4, e9]; exact h.held⟩

theorem close_byte (rs : List Region) (m : Mem) (x : W64) :
    (m.close rs).byte x = if ∃ r ∈ rs, r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size then none else m.byte x := by
  have one : ∀ (n b : Nat) (c : Ir.Bytes), ((List.range n).foldl (fun b' i => b'.erase (b + i)) c)[x.toNat]? =
      if b ≤ x.toNat ∧ x.toNat < b + n then none else c[x.toNat]? := by
    intro n b c
    induction n with
    | zero => rw [ite_eq_right (by omega)]; rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      show (Ir.Bytes.erase _ _)[x.toNat]? = _
      rw [Ir.Bytes.getElem?_erase, ih]
      by_cases h1 : b + n = x.toNat
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : b ≤ x.toNat ∧ x.toNat < b + n
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
  have all : ∀ (rs : List Region) (c : Ir.Bytes),
      (rs.foldl (fun b r => (List.range r.size).foldl (fun b i => b.erase (r.base.toNat + i)) b) c)[x.toNat]? =
      if ∃ r ∈ rs, r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size then none else c[x.toNat]? := by
    intro rs
    induction rs with
    | nil => intro c; rw [ite_eq_right (by simp)]; rfl
    | cons r rs ih =>
      intro c
      rw [List.foldl_cons, ih, one]
      by_cases h1 : ∃ r ∈ rs, r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size
      · obtain ⟨q, h2, h3⟩ := h1
        rw [ite_eq_left ⟨q, h2, h3⟩, ite_eq_left ⟨q, List.mem_cons_of_mem _ h2, h3⟩]
      · rw [ite_eq_right h1]
        by_cases h2 : r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size
        · rw [ite_eq_left h2, ite_eq_left ⟨r, List.mem_cons_self .., h2⟩]
        · rw [ite_eq_right h2, ite_eq_right]
          rintro ⟨q, h3, h4⟩
          rcases List.mem_cons.mp h3 with rfl | h3
          · exact h2 h4
          · exact h1 ⟨q, h3, h4⟩
  exact all rs m.bytes

theorem closed (hC : C.Ok) {m : Mem} {g : Memory} (h : MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem m g) :
    MemOk C.P (sp C.a0) (m.close C.sl) g ∧ (m.close C.sl).live = C.m0.live := by
  have hl : (m.close C.sl).live = C.m0.live := by
    show m.live.filter (· ∉ C.sl) = _
    rw [h.live, List.filter_append]
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [hx]), List.nil_append]
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (hC.apart x hx)
  have hsub : ∀ {r : Region}, r ∈ (m.close C.sl).live → r ∈ m.live := by
    intro r hr; rw [hl] at hr; rw [h.live]; exact List.mem_append_right _ hr
  have hby : ∀ {x : W64} {b : UInt8}, (m.close C.sl).byte x = some b → m.byte x = some b ∧
      ¬ ∃ r ∈ C.sl, r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size := by
    intro x b hb
    rw [close_byte] at hb
    split at hb
    · cases hb
    · rename_i hn; exact ⟨hb, hn⟩
  refine ⟨⟨⟨?_, fun r hr => h.ok.fits r (hsub hr), ?_⟩, ?_, ?_, ?_⟩, hl⟩
  · exact h.ok.apart.sublist List.filter_sublist
  · intro x b hb
    obtain ⟨h1, h2⟩ := hby hb
    obtain ⟨r, h3, h4⟩ := h.ok.tidy x b h1
    refine ⟨r, ?_, h4⟩
    rw [hl]
    rw [h.live] at h3
    rcases List.mem_append.mp h3 with h3 | h3
    · exact absurd ⟨r, h3, by rw [has_iff] at h4; omega⟩ h2
    · exact h3
  · intro r hr i hi
    obtain ⟨h1, h2⟩ := h.agree r (hsub hr) i hi
    exact ⟨h1, fun b hb => h2 b (hby hb).1⟩
  · rw [h.size]; exact hC.entry.size
  · rw [hl, h.size]; exact hC.entry.off

theorem retW_ok (hC : C.Ok) (h : Rel C θ S s a) {st : List SV} {fs : List Fact} (hf : Holds θ fs) {l : List Sym}
    (hg : retW C.M.tab.types C.h C.ar S st fs = some l)
    (hm : ∀ b, Wasm.leave a (frameAt C θ S (st.map (val θ))) (C.caller :: C.rest) = .next b → move C.P a = some b) :
    Adv C S s a l := by
  unfold retW at hg
  split at hg
  · rename_i hq
    obtain ⟨q1, q2, q3⟩ := hq
    obtain ⟨fr0, hfr, hfo⟩ := hC.frames
    let b : Wasm.State := { a with
      frames := { C.caller with stack := (st.map (val θ)).take C.ar ++ C.caller.stack } :: C.rest, left := a.left + 1 }
    have hm := hm b (by
      unfold Wasm.leave
      refine (ite_eq_right ?_).trans rfl
      show ¬ (st.map (val θ)).length < C.ar
      rw [List.length_map]; omega)
    have hmem := h.mem
    rw [q1] at hmem
    obtain ⟨hc1, hc2⟩ := closed hC hmem
    have fin : ∀ {c : Ir.Choice} {v : Option Val}, C.step c s = .fin (.ret v (s.mem.close C.sl)) →
        Result C.M.tab.types C.a0 b.mem C.h.ret v ((st.map (val θ)).take C.ar) → Adv C S s a l := by
      intro c v h1 h2
      refine .inl (.ret c v _ b h1 hm ⟨⟨C.h, fr0, C.caller, C.rest, _, hC.head, hfr, rfl, h2⟩, ?_, ?_, hc1, ?_, ?_, ?_, ?_⟩)
      · show a.globals = _
        rw [h.globals, q2, hC.glob]
        simp only [eval, lo_up, h.base.1]
        congr 2
        apply BitVec.eq_of_toNat_eq
        rw [lo_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · show a.left + 1 = _
        rw [h.left]
      · intro r hr; rw [hc2] at hr; exact .inl hr
      · intro r hr _; rw [hc2]; exact hr
      · exact Nat.le_of_eq hmem.size.symm
      · intro x v h1 h2 h3 h4; exact hmem.kept x v h1 h2 h3 h4
    have hA := h.at_
    split at hg
    · rename_i e1 e2
      rw [e1] at hA
      split at hg
      · rename_i e3
        cases hA with
        | void c h1 =>
          refine fin h1 ?_
          rw [e2, e3]
          rfl
      · cases hg
    · rename_i t e1 e2
      rw [e1] at hA
      split at hg
      · rename_i e3
        obtain ⟨e3, e4⟩ := e3
        cases hA with
        | done c h1 h2 h3 h4 =>
          rw [q1] at h4
          cases h2.symm.trans e2
          refine fin h1 ?_
          rw [e2, e4]
          unfold Result
          dsimp only
          rw [ite_eq_left e3]
          exact ⟨rfl, h3, fr0, _, C.o, hfr, hfo (e2 ▸ e3), h4⟩
      · cases hg
    · rename_i r t e1 e2
      rw [e1] at hA
      split at hg
      · rename_i e3
        obtain ⟨e3, e4, e5⟩ := e3
        cases hA with
        | ret c h1 h2 =>
          refine fin h1 ?_
          rw [e2]
          unfold Result
          dsimp only
          rw [e4]
          simp only [Bool.false_eq_true, ite_false]
          rw [← List.map_take, sameL_ok hf e5]
          exact kind_rep e3 h2 _
      · cases hg
    · cases hg
  · cases hg

theorem brW_ok (hC : C.Ok) (h : Rel C θ S s a) {st : List SV} {fs : List Fact} (hf : Holds θ fs) {l : List Sym} {k : Nat}
    (hg : brW C.M.tab.types C.h C.ar S st k fs = some l)
    (hm : ∀ b, Wasm.branch a (frameAt C θ S (st.map (val θ))) (C.caller :: C.rest) k = .next b → move C.P a = some b) :
    Adv C S s a l := by
  unfold brW at hg
  unfold Wasm.branch at hm
  split at hg
  · rename_i e
    refine retW_ok hC h hf hg fun b hb => hm b ?_
    exact (ite_eq_left e).trans hb
  · rename_i e
    split at hg
    · cases hg
    · rename_i lb e1
      split at hg
      · cases hg
      · rename_i e2
        cases hg
        refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl hf (hm _ ?_) rfl h.globals rfl rfl
        refine (ite_eq_right e).trans ?_
        unfold frameAt
        dsimp only
        rw [e1]
        dsimp only
        refine (ite_eq_right (by rw [List.length_map]; exact e2)).trans ?_
        unfold frameOf
        dsimp only
        rw [List.map_append, List.map_take, List.map_drop, List.length_map]

theorem tabW_ok (hC : C.Ok) (h : Rel C θ S s a) {st : List SV} {c : Tm} {d : Nat} :
    ∀ {ls : List Nat} {i : Nat} {fs : List Fact} {l : List Sym}, Holds θ fs → i ≤ (lo (eval θ c)).toNat →
    tabW C.M.tab.types C.h C.ar S st c d ls i fs = some l →
    (∀ b, Wasm.branch a (frameAt C θ S (st.map (val θ))) (C.caller :: C.rest)
      ((ls[(lo (eval θ c)).toNat - i]?).getD d) = .next b → move C.P a = some b) → Adv C S s a l := by
  intro ls
  induction ls with
  | nil => intro i fs l hf _ hg hm; exact brW_ok hC h hf hg hm
  | cons x ls ih =>
    intro i fs l hf hi hg hm
    unfold tabW at hg
    split at hg
    · rename_i hs
      obtain ⟨q, fs', l', h1, h2, h3, h4⟩ := branchOn_ok hg hf
      rw [mkRel_eval, relV_ne] at h4
      simp only [IntRel.eval, eval, beq_iff_eq] at h4
      have hc : (lo (BitVec.ofNat 64 i)).toNat = i := by rw [lo_toNat, BitVec.toNat_ofNat]; omega
      cases q with
      | true =>
        have e := h4.mpr rfl
        refine Adv.mono (brW_ok hC h h3 h1 fun b hb => hm b ?_) h2
        rw [e, hc, Nat.sub_self]
        exact hb
      | false =>
        have e : ¬ (lo (eval θ c)).toNat = i := fun e => nomatch h4.mp (BitVec.eq_of_toNat_eq (e.trans hc.symm))
        refine Adv.mono (ih h3 (show i + 1 ≤ _ by omega) h1 fun b hb => hm b ?_) h2
        rw [show (lo (eval θ c)).toNat - i = ((lo (eval θ c)).toNat - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact hb
    · cases hg

theorem tells_ok (h : Rel C θ S s a) (hb : C.P.mod.body? C.w = some body) {i : Instr} (hi : body.code[S.pc]? = some i)
    (hQ : Path.Quiet C.P) (ht : tellsW C.P C.w S i = true) (l : List Sym) : Adv C S s a l := by
  unfold tellsW at ht
  have hA := h.at_
  split at ht
  · rename_i k st e
    rw [e] at hA
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, bne_iff_ne] at ht
    obtain ⟨⟨e1, e2⟩, e3⟩ := ht
    cases hA with
    | trap c h1 =>
    have hmem := h.mem
    rw [e1] at hmem
    refine .inl (.trap c k st s.mem h1 ⟨hmem.agree, ?_⟩ fun e4 => e2.resolve_left fun k => k e4)
    split at e3
    · refine .inl ⟨?_, C.w, S.pc, at_eq h, of_decide_eq_true e3⟩
      rw [exec_eq hb h hi]; rfl
    · rename_i q
      rw [Bool.and_eq_true] at e3
      obtain ⟨e4, e5⟩ := e3
      split at e5
      · rename_i s0 s1 tl hst
        simp only [Bool.and_eq_true, beq_iff_eq] at e5
        obtain ⟨⟨⟨t0, t1⟩, t2⟩, t3⟩ := e5
        have hk : lo (BitVec.ofNat 64 (kindCode k)) = BitVec.ofNat 32 (kindCode k) := by cases k <;> decide
        have hlo : ∀ n : Nat, lo (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := fun n => by
          apply BitVec.eq_of_toNat_eq; rw [lo_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have key : ∀ n : Nat, s0.tm = .const (BitVec.ofNat 64 n) → (frameOf C θ S).stack =
            .i32 (BitVec.ofNat 32 n) :: .i32 (BitVec.ofNat 32 (kindCode k)) :: tl.map (val θ) := by
          intro n hn
          unfold frameOf
          dsimp only
          rw [hst, List.map_cons, List.map_cons, val_i32 t0, val_i32 t1, t2, hn]
          simp only [eval, hlo]
        rw [Bool.or_eq_true] at t3
        rcases t3 with t3 | t3
        · rw [Bool.and_eq_true, beq_iff_eq] at t3
          exact hQ _ _ _ ⟨q, body, frameOf C θ S, C.caller :: C.rest, _, C.w, S.pc, of_decide_eq_true e4, h.frames, hb, hi, key _ t3.1,
            at_eq h, of_decide_eq_true t3.2⟩
        refine .inr ⟨q, body, frameOf C θ S, C.caller :: C.rest, ?_⟩
        cases st with
        | some n =>
          rw [Bool.and_eq_true, beq_iff_eq] at t3
          exact ⟨n, _, of_decide_eq_true e4, h.frames, hb, hi, key n t3.2, .inl ⟨rfl, of_decide_eq_true t3.1⟩⟩
        | none =>
          rw [beq_iff_eq] at t3
          exact ⟨2 ^ 32 - 1, _, of_decide_eq_true e4, h.frames, hb, hi, key _ t3, .inr ⟨rfl, .inl rfl⟩⟩
      · cases e5
    · cases e3
  · cases ht

theorem inMap_ok {l : List (Tm × Nat)} {t : Tm} {n size cap : Nat} (h : inMap l t n = true) (hl : Mapped θ size cap l) :
    (eval θ t).toNat + n ≤ size ∧ cap ≤ (eval θ t).toNat := by
  obtain ⟨p, h1, h2⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  obtain ⟨h3, h4⟩ := hl p h1
  rw [h2.1] at h3 h4
  exact ⟨by omega, h4⟩

theorem addrT_ok {fs : List Fact} {t : Tm} {off cap : Nat} (hf : Holds θ fs) (h1 : offOk fs t off cap = true) (h2 : off < 2 ^ 32) (h3 : cap ≤ (eval θ (addrT t off)).toNat) :
    (lo (eval θ t)).toNat + off = (eval θ (addrT t off)).toNat := by
  have h4 := ubF_le hf (mkLow t)
  rw [mkLow_eval, up_toNat, lo_toNat] at h4
  unfold offOk at h1
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  unfold addrT at h3 ⊢
  rw [renorm_eval, mkAdd_eval] at h3 ⊢
  simp only [binV, tot, IntBin.eval, eval, up_toNat, BitVec.toNat_add, lo_toNat, BitVec.toNat_ofNat] at h3 ⊢
  omega

theorem pure_exec {fs : List Fact} {i : Instr} {st st' : List SV} (h : pureW fs i st = some st') {M : Wasm.Module} {b : Body}
    {s : Wasm.State} {fr : Wasm.Frame} {rest : List Wasm.Frame} : Wasm.exec M b s fr rest i =
      match Wasm.plain M.mostPages i fr.stack s.mem with
      | .ok st m => .next { s with frames := fr.go st :: rest, mem := m }
      | .trap k => .trap k
      | .stuck w => .stuck w
      | .ask q k => .ask q fun v => (k v).map fun p => { s with frames := fr.go p.1 :: rest, mem := p.2 } := by
  cases i <;> first | rfl | (simp [pureW] at h)

theorem store_rel (h : Rel C θ S s a) {p : Pend} {ps : List Pend} (hp : S.pend = p :: ps) (hc : S.clean (S.ver + 1) = true) {st : List SV}
    (hs : ∀ s ∈ st, s ∈ S.stack)
    (hm : move C.P a = some { a with frames := frameOf C θ { S with pc := S.pc + 1, stack := st } :: C.caller :: C.rest, mem := do1 θ a.mem p }) :
    Adv C S s a [{ S with pc := S.pc + 1, stack := st, pend := ps, ver := S.ver + 1, wm := true }] := by
  refine .inr ⟨_, List.mem_singleton.mpr rfl, θ.put (S.ver + 1) (do1 θ a.mem p), s, _, ?_, .inl ⟨rfl, rfl⟩, .inr ⟨hm, rfl⟩⟩
  unfold Sym.clean at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hc
  have hst : noVs (S.ver + 1) st = true := List.all_eq_true.mpr fun x hx => List.all_eq_true.mp c2 x (hs x hx)
  have henv : ∀ {r : Ir.Env}, EnvOk θ S.env r → EnvOk (θ.put (S.ver + 1) (do1 θ a.mem p)) S.env r := by
    intro r hr v x hv
    obtain ⟨y, h1, h2⟩ := hr v x hv
    exact ⟨y, h1, noVs_is (c3 _ (lookup_mem hv)) h2⟩
  have hdo : ∀ {l : List Pend} (_ : ∀ q ∈ l, q ∈ S.pend) (g : Memory), doS (θ.put (S.ver + 1) (do1 θ a.mem p)) l g = doS θ l g := by
    intro l
    induction l with
    | nil => intro _ g; rfl
    | cons q l ih =>
      intro hl g
      have hq := c6 q (hl q (List.mem_cons_self ..))
      show doS _ l (do1 _ g q) = doS θ l (do1 θ g q)
      rw [ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      congr 1
      unfold Pend.noV at hq
      unfold do1
      cases q <;> dsimp only at hq ⊢ <;> rw [Bool.and_eq_true] at hq
      · rw [noV_eval θ _ _ _ hq.1, noV_val hq.2]
      · rw [noV_eval θ _ _ _ hq.1, noV_eval θ _ _ _ hq.2]
      · rw [noV_eval θ _ _ _ hq.1]
  refine ⟨?_, ?_, ?_, h.left, ?_, ?_, ?_, ?_, ?_, h.base, ?_⟩
  · have hA := h.at_
    dsimp only
    generalize S.at_ = q at hA c9 ⊢
    cases hA with
    | run e0 e1 e2 e3 e4 e5 => exact .run e0 e1 e2 e3 e4 (henv e5)
    | trap c h1 => exact .trap c h1
    | void c h1 => exact .void c h1
    | ret c h1 h2 => exact .ret c h1 (noVs_is c9 h2)
    | done c h1 h2 h3 h4 => refine .done c h1 h2 h3 ?_; rw [hdo fun q hq => hp ▸ List.mem_cons_of_mem _ hq]; rw [hp] at h4; exact h4
    | halt c h1 => exact .halt c h1
  · unfold frameOf
    dsimp only
    rw [noVs_map c1, noVs_map hst]
  · dsimp only
    rw [noV_eval θ _ _ _ c4]
    exact h.globals
  · exact ite_eq_left rfl
  · rw [← h.slots]
    exact List.map_congr_left fun x hx => noV_eval θ _ _ _ (c5 x hx)
  · dsimp only
    rw [hdo fun q hq => hp ▸ List.mem_cons_of_mem _ hq]
    have := h.mem
    rw [hp] at this
    exact this
  · intro f hf
    rw [noV_eval θ _ _ _ (c7 f hf)]
    exact h.facts f hf
  · intro q hq
    rw [noV_eval θ _ _ _ (c8 q hq)]
    exact h.mapd q hq
  · dsimp only
    rw [hdo fun q hq => hp ▸ List.mem_cons_of_mem _ hq]
    have := h.held
    rw [hp] at this
    exact this

theorem stepW_ok (hC : C.Ok) (hb : C.P.mod.body? C.w = some body) (h : Rel C θ S s a) {l : List Sym}
    (hg : stepW C.P C.M.tab.types C.h body C.w C.ar C.cap S = some l) : Adv C S s a l := by
  unfold stepW at hg
  split at hg
  · cases hg
  rename_i i hi
  split at hg
  · rename_i ht; exact tells_ok (hQ := hC.quiet) h hb hi ht l
  rename_i hnt
  clear hnt
  split at hg
  · rename_i ht
    unfold haltW at ht
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ht
    obtain ⟨⟨t1, t2⟩, t3⟩ := ht
    have hA := h.at_
    rw [t1] at hA
    have hm := h.mem.agree
    rw [t2] at hm
    cases hA with
    | halt c h1 => exact .inl (.halt c _ _ h1 hm (by rw [exec_eq hb h hi, t3]; rfl))
  rename_i hnt
  clear hnt
  split at hg
  · cases hg
  rename_i hq
  have hq : C.P.asks C.w S.pc = none := Decidable.byContradiction fun k => hq k
  have mv := fun {b} => moves (b := b) hb h hi hq
  have hfr := h.frames
  dsimp only at hg
  split at hg
  · obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.mp hg
    subst h2
    refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
    unfold Wasm.exec frameOf
    dsimp only
    rw [h1]
    dsimp only
    rw [List.length_map]
  · cases hg
    refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
    unfold Wasm.exec frameOf
    dsimp only
    rw [List.length_map]
  · rename_i t c st hst
    obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
    split at h2
    · rename_i hty
      obtain ⟨q, fs', l', h3, h4, h5, h6⟩ := branchOn_ok h2 h.facts
      rw [mkLow_eval, ne_eq, up_zero] at h6
      refine Adv.mono ?_ h4
      cases q with
      | true =>
        cases h3
        refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h5 (mv ?_) rfl h.globals rfl rfl
        unfold Wasm.exec frameOf
        dsimp only
        rw [hst, List.map_cons, val_i32 hty]
        dsimp only
        rw [h1]
        dsimp only
        rw [ite_eq_left (h6.mpr rfl), List.length_map]
      | false =>
        have h7 : ¬ lo (eval θ c.tm) ≠ 0 := fun k => nomatch h6.mp k
        simp only [Bool.false_eq_true, ite_false] at h3
        split at h3
        · rename_i p hp
          cases h3
          refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h5 (mv ?_) rfl h.globals rfl rfl
          unfold Wasm.exec frameOf
          dsimp only
          rw [hst, List.map_cons, val_i32 hty]
          dsimp only
          rw [h1]
          dsimp only
          rw [ite_eq_right h7, hp, List.length_map]
        · rename_i hp
          cases h3
          refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h5 (mv ?_) rfl h.globals rfl rfl
          unfold Wasm.exec frameOf
          dsimp only
          rw [hst, List.map_cons, val_i32 hty]
          dsimp only
          rw [h1]
          dsimp only
          rw [ite_eq_right h7, hp]
    · cases h2
  · split at hg
    · cases hg
    · rename_i lb ls hls
      cases hg
      refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hls]
  · split at hg
    · rename_i hls
      refine retW_ok hC h h.facts hg fun b hb' => mv ?_
      unfold Wasm.exec frameOf
      dsimp only
      rw [hls]
      unfold frameAt at hb'
      rw [hls] at hb'
      exact hb'
    · rename_i lb ls hls
      cases hg
      refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hls]
  · exact brW_ok hC h h.facts hg fun b hb' => mv hb'
  · rename_i k c st hst
    split at hg
    · rename_i hty
      obtain ⟨q, fs', l', h3, h4, h5, h6⟩ := branchOn_ok hg h.facts
      rw [mkLow_eval, ne_eq, up_zero] at h6
      refine Adv.mono ?_ h4
      cases q with
      | true =>
        refine brW_ok hC h h5 h3 fun b hb' => mv ?_
        unfold Wasm.exec frameOf
        dsimp only
        rw [hst, List.map_cons, val_i32 hty]
        dsimp only
        rw [ite_eq_right (h6.mpr rfl)]
        exact hb'
      | false =>
        have h7 : lo (eval θ c.tm) = 0 := Decidable.byContradiction fun k => nomatch h6.mp k
        cases h3
        refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h5 (mv ?_) rfl h.globals rfl rfl
        unfold Wasm.exec frameOf
        dsimp only
        rw [hst, List.map_cons, val_i32 hty]
        dsimp only
        rw [ite_eq_left h7]
        rfl
    · cases hg
  · rename_i ks d c st hst
    split at hg
    · rename_i hty
      refine tabW_ok hC h h.facts (Nat.zero_le _) hg fun b hb' => mv ?_
      unfold Wasm.exec frameOf
      dsimp only
      rw [hst, List.map_cons, val_i32 hty]
      exact hb'
    · cases hg
  · exact retW_ok hC h h.facts hg fun b hb' => mv hb'
  · rename_i x
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
    cases h2
    refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
    unfold Wasm.exec frameOf
    dsimp only
    rw [List.getElem?_map, h1]
    rfl
  · rename_i x v st hst
    split at hg
    · rename_i hx
      cases hg
      refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hst, List.map_cons]
      dsimp only
      rw [ite_eq_left (by rw [List.length_map]; exact hx), List.map_set]
      rfl
    · cases hg
  · rename_i x v st hst
    split at hg
    · rename_i hx
      cases hg
      refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hst, List.map_cons]
      dsimp only
      rw [ite_eq_left (by rw [List.length_map]; exact hx), List.map_set]
      rfl
    · cases hg
  · cases hg
    refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
    unfold Wasm.exec frameOf
    dsimp only
    rw [h.globals]
    rfl
  · rename_i v st hst
    split at hg
    · rename_i hty
      cases hg
      refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest, globals := .i32 (lo (eval θ v.tm)) :: C.gs }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl rfl rfl rfl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hst, List.map_cons, h.globals, val_i32 hty]
      rfl
    · cases hg
  · rename_i op x v st hst
    split at hg
    · rename_i hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      cases hg
      obtain ⟨m1, m2⟩ := inMap_ok c5 h.mapd
      have ea := addrT_ok (θ := θ) h.facts c2 c3 m2
      have hsz : a.mem.size = C.a0.mem.size := by have := h.mem.size; rw [doS_size] at this; exact this
      refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
      unfold Wasm.exec frameOf
      dsimp only
      rw [hst, List.map_cons, val_i32 c1]
      unfold Wasm.plain Memory.load
      rw [ea, ite_eq_left (by omega)]
      unfold Wasm.Frame.go
      dsimp only
      rw [List.map_cons]
      congr 4
      unfold val
      cases op <;> simp only [ldTy, eval, loadV, h.ver, LoadOp.value, bitsV, lo_up]
    · cases hg
  · rename_i op x v ad st hst
    split at hg
    · rename_i sop to sv ps hp
      split at hg
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hc
        cases hg
        obtain ⟨m1, m2⟩ := inMap_ok c8 h.mapd
        have ea := addrT_ok (θ := θ) h.facts c2 c3 m2
        have hsz : a.mem.size = C.a0.mem.size := by have := h.mem.size; rw [doS_size] at this; exact this
        have hn : op.number (val θ v) = some ((op.number (val θ sv)).getD 0) := by
          rw [sameSV_ok c6 h.facts]
          unfold val
          rw [c7]
          cases op <;> rfl
        refine store_rel h hp c9 (hst ▸ fun s hs => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)) (mv ?_)
        unfold Wasm.exec frameOf
        dsimp only
        rw [hst, List.map_cons, List.map_cons, val_i32 c1]
        unfold Wasm.plain Memory.store
        rw [hn]
        dsimp only
        rw [ea, ite_eq_left (by omega)]
        unfold do1
        dsimp only
        rw [c4, c5]
        rfl
      · cases hg
    · cases hg
  · rename_i n f d st hst
    split at hg
    · rename_i to k ps hp
      split at hg
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c10⟩ := hc
        cases hg
        obtain ⟨m1, _⟩ := inMap_ok c8 h.mapd
        have hsz : a.mem.size = C.a0.mem.size := by have := h.mem.size; rw [doS_size] at this; exact this
        have ed : (eval θ to).toNat = (lo (eval θ d.tm)).toNat := by rw [c7, mkLow_eval, up_toNat]
        have en : (lo (eval θ n.tm)).toNat = k := by
          rw [c4]
          simp only [eval, lo_toNat, BitVec.toNat_ofNat]
          omega
        refine store_rel h hp c10 (hst ▸ fun s hs => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) (mv ?_)
        unfold Wasm.exec frameOf
        dsimp only
        rw [hst, List.map_cons, List.map_cons, List.map_cons, val_i32 c1, val_i32 c2, val_i32 c3]
        unfold Wasm.plain
        rw [ite_eq_left (by omega)]
        unfold do1
        dsimp only
        rw [ed, en, c6]
        rfl
      · cases hg
    · cases hg
  · rename_i n f d st hst
    split at hg
    · rename_i to src k ps hp
      split at hg
      · rename_i hc
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
        cases hg
        obtain ⟨m1, _⟩ := inMap_ok c8 h.mapd
        obtain ⟨m3, _⟩ := inMap_ok c9 h.mapd
        have hsz : a.mem.size = C.a0.mem.size := by have := h.mem.size; rw [doS_size] at this; exact this
        have ed : (eval θ to).toNat = (lo (eval θ d.tm)).toNat := by rw [c7, mkLow_eval, up_toNat]
        have es : (eval θ src).toNat = (lo (eval θ f.tm)).toNat := by rw [c6, mkLow_eval, up_toNat]
        have en : (lo (eval θ n.tm)).toNat = k := by
          rw [c4]
          simp only [eval, lo_toNat, BitVec.toNat_ofNat]
          omega
        refine store_rel h hp c10 (hst ▸ fun s hs => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) (mv ?_)
        unfold Wasm.exec frameOf
        dsimp only
        rw [hst, List.map_cons, List.map_cons, List.map_cons, val_i32 c1, val_i32 c2, val_i32 c3]
        unfold Wasm.plain
        rw [ite_eq_left (by omega)]
        unfold do1
        dsimp only
        rw [ed, es, en]
        rfl
      · cases hg
    · cases hg
  · obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.mp hg
    cases h2
    have h3 := pureW_ok h1 h.facts C.P.mod.mostPages a.mem
    refine adv_w h (b := { a with frames := _ :: C.caller :: C.rest }) rfl rfl rfl rfl rfl rfl rfl rfl h.facts (mv ?_) rfl h.globals rfl rfl
    rw [pure_exec h1, frameOf]
    dsimp only
    rw [h3]
    rfl

end Sound

end WasmLeaf
