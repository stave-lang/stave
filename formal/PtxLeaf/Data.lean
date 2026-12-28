import Ir.Report
import Ptx.Call
import PtxLeaf.Check
set_option autoImplicit false

namespace PtxLeaf

inductive Cell where
  | byte (b : UInt8)
  | part (name : String) (add k : Nat)
  deriving DecidableEq

def Cell.eval (at_ : String → Nat) : Cell → UInt8
  | .byte b => b
  | .part n a k => (Ir.bytes 8 (at_ n + a)).getD k 0

def initCells (w : Nat) : Ptx.Init → List Cell
  | .word v => (Ir.bytes w v).map .byte
  | .generic n a => (List.range w).map (.part n a)

def varCells (v : Ptx.VarDecl) : List Cell :=
  let cs := v.init.flatMap (initCells v.ty.bytes)
  cs ++ List.replicate (v.bytes - cs.length) (.byte 0)

def image (at_ : String → Nat) (v : Ptx.VarDecl) : List UInt8 := (varCells v).map (Cell.eval at_)

def strName (k : Nat) : String := s!"__stave_str_{k}"

def placeName : Nat ⊕ Nat → String
  | .inl k => strName k
  | .inr k => Cx.staticName k

def staticCell (s : Ir.Static) (i : Nat) : Cell :=
  match s.refs.find? fun r => r.off ≤ i && i < r.off + 8 with
  | some r => .part (placeName r.target) r.add (i - r.off)
  | none => match s.data.find? fun d => d.1 ≤ i && i < d.1 + d.2.length with
    | some d => .byte (d.2.getD (i - d.1) 0)
    | none => .byte 0

structure Places (F : Ir.Fixed) (at_ : String → Nat) : Prop where
  str : ∀ k, at_ (strName k) = (F.strAddr k).toNat
  static : ∀ k, at_ (Cx.staticName k) = (F.staticAddr k).toNat

theorem staticCell_eval {F : Ir.Fixed} {at_ : String → Nat} (P : Places F at_) (s : Ir.Static) (i : Nat) :
    (staticCell s i).eval at_ = s.start F i := by
  unfold staticCell Ir.Static.start
  cases s.refs.find? fun r => r.off ≤ i && i < r.off + 8 with
  | some r =>
    obtain ⟨o, t, a⟩ := r
    cases t with
    | inl k => simp only [Cell.eval, placeName, P.str]
    | inr k => simp only [Cell.eval, placeName, P.static]
  | none => cases s.data.find? fun d => d.1 ≤ i && i < d.1 + d.2.length <;> rfl

def neat (w : Nat) : Ptx.Init → Bool
  | .word v => decide (v < 2 ^ (8 * w))
  | .generic _ _ => decide (w = 8)

def covers (v : Ptx.VarDecl) (size align : Nat) : Bool :=
  decide (max 1 size ≤ v.bytes ∧ 0 < v.starts ∧ v.starts % align = 0 ∧ v.init.length ≤ v.len.getD 1) && v.init.all (neat v.ty.bytes)

def namesStatic (M : Ir.Module) (k : Nat) : Bool :=
  (M.tab.statics.any fun s => s.refs.any fun r => r.target == .inr k) ||
  M.fns.any fun f => ((f.bind (·.body)).getD #[]).any fun b => b.insts.any fun i => i.op == .staticAddr k

def namesStr (M : Ir.Module) (k : Nat) : Bool := M.tab.statics.any fun s => s.refs.any fun r => r.target == .inl k

def varsOf (P : Ptx.Module) (n : String) : List Ptx.VarDecl := P.vars.filter (·.name = n)

def staticOk (M : Ir.Module) (P : Ptx.Module) (k : Nat) (s : Ir.Static) : Bool :=
  match varsOf P (Cx.staticName k) with
  | [] => !namesStatic M k
  | [v] => decide (v.space = .glob) && covers v (M.tab.types.lay s.ty).size (max 1 (M.tab.types.lay s.ty).align) &&
      (varCells v).take (M.tab.types.lay s.ty).size == (List.range (M.tab.types.lay s.ty).size).map (staticCell s)
  | _ => false

def strOk (M : Ir.Module) (P : Ptx.Module) (k : Nat) (s : List UInt8) : Bool :=
  match varsOf P (strName k) with
  | [] => !namesStr M k
  | [v] => decide (v.space = .const ∨ v.space = .glob) && covers v s.length 1 && (varCells v).take s.length == s.map .byte
  | _ => false

def wrongData (M : Ir.Module) (P : Ptx.Module) : List String :=
  ((List.range M.tab.statics.size).filterMap fun k => match M.tab.statics[k]? with
    | some s => if staticOk M P k s then none else some s!"static {k} {s.path}"
    | none => none) ++
  ((List.range M.tab.strs.size).filterMap fun k => match M.tab.strs[k]? with
    | some s => if strOk M P k s then none else some s!"string {k}"
    | none => none)

structure Declared (P : Ptx.Module) (n : String) (size align : Nat) (sp : Ptx.Space → Prop) (byte : (String → Nat) → Nat → UInt8) (v : Ptx.VarDecl) : Prop where
  only : P.vars.filter (·.name = n) = [v]
  space : sp v.space
  room : max 1 size ≤ v.bytes
  starts : v.starts % align = 0
  bytes : ∀ at_ i, i < size → (image at_ v)[i]? = some (byte at_ i)

theorem covers_ok {v : Ptx.VarDecl} {size align : Nat} (h : covers v size align = true) : max 1 size ≤ v.bytes ∧ v.starts % align = 0 := by
  unfold covers at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2.2.1⟩

theorem take_at {v : Ptx.VarDecl} {n : Nat} {cs : List Cell} (h : (varCells v).take n = cs) {i : Nat} {x : Cell} (hi : i < n) (hx : cs[i]? = some x)
    (at_ : String → Nat) : (image at_ v)[i]? = some (x.eval at_) := by
  unfold image
  rw [List.getElem?_map, ← List.getElem?_take_of_lt hi, h, hx]
  rfl

theorem static_declared {M : Ir.Module} {P : Ptx.Module} (h : wrongData M P = []) {k : Nat} {s : Ir.Static} (hk : M.tab.statics[k]? = some s)
    (hu : namesStatic M k = true) : ∃ v, Declared P (Cx.staticName k) (M.tab.types.lay s.ty).size (max 1 (M.tab.types.lay s.ty).align) (· = .glob)
      (fun at_ i => (staticCell s i).eval at_) v := by
  unfold wrongData at h
  rw [List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  have hs := h.1 k (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
  rw [hk] at hs
  simp only at hs
  split at hs
  · rename_i ok
    unfold staticOk at ok
    split at ok
    · rw [hu] at ok; cases ok
    · rename_i v hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      obtain ⟨⟨o1, o2⟩, o3⟩ := ok
      obtain ⟨c1, c2⟩ := covers_ok o2
      refine ⟨v, hv, o1, c1, c2, fun at_ i hi => take_at o3 hi ?_ at_⟩
      rw [List.getElem?_map, List.getElem?_range hi]
      rfl
    · cases ok
  · cases hs

theorem str_declared {M : Ir.Module} {P : Ptx.Module} (h : wrongData M P = []) {k : Nat} {s : List UInt8} (hk : M.tab.strs[k]? = some s)
    (hu : namesStr M k = true) : ∃ v, Declared P (strName k) s.length 1 (fun x => x = .const ∨ x = .glob) (fun _ i => s.getD i 0) v := by
  unfold wrongData at h
  rw [List.append_eq_nil_iff, List.filterMap_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  have hs := h.2 k (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
  rw [hk] at hs
  simp only at hs
  split at hs
  · rename_i ok
    unfold strOk at ok
    split at ok
    · rw [hu] at ok; cases ok
    · rename_i v hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      obtain ⟨⟨o1, o2⟩, o3⟩ := ok
      obtain ⟨c1, c2⟩ := covers_ok o2
      refine ⟨v, hv, o1, c1, c2, fun at_ i hi => ?_⟩
      have hx : (s.map Cell.byte)[i]? = some (.byte (s.getD i 0)) := by
        rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      exact take_at o3 hi hx at_
    · cases ok
  · cases hs

theorem data_sound {M : Ir.Module} {P : Ptx.Module} (h : wrongData M P = []) {F : Ir.Fixed} {at_ : String → Nat} (A : Places F at_) {k : Nat} {s : Ir.Static}
    (hk : M.tab.statics[k]? = some s) (hu : namesStatic M k = true) :
    ∃ v, P.vars.filter (·.name = Cx.staticName k) = [v] ∧ v.space = .glob ∧ max 1 (M.tab.types.lay s.ty).size ≤ v.bytes ∧
      v.starts % max 1 (M.tab.types.lay s.ty).align = 0 ∧ ∀ i, i < (M.tab.types.lay s.ty).size → (image at_ v)[i]? = some (s.start F i) := by
  obtain ⟨v, d⟩ := static_declared h hk hu
  exact ⟨v, d.only, d.space, d.room, d.starts, fun i hi => by rw [d.bytes at_ i hi, staticCell_eval A]⟩

end PtxLeaf
