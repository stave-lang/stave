import Wasm.Code

set_option autoImplicit false

namespace Wasm

def Instr.isConst : Instr → Bool
  | .i32Const _ | .i64Const _ | .f32Const _ | .f64Const _ | .vec (.const _) => true
  | _ => false

namespace Reader

def funcTy : Reader FuncTy := do
  exactly 0x60 "a function type"
  let ps ← vec valTy
  let rs ← vec valTy
  pure ⟨ps.toList, rs.toList⟩

def name : Reader (List UInt8) := do
  let n ← u32
  let b ← bytes n
  pure b.data.toList

def imported : Reader Import := do
  let m ← name
  let n ← name
  exactly 0 "an imported function"
  let t ← u32
  pure ⟨m, n, t⟩

def limits : Reader Limits := do
  let p ← place
  let c ← byte
  match c.toNat with
  | 0 => do
    let n ← u32
    pure ⟨n, none⟩
  | 1 => do
    let n ← u32
    let m ← u32
    pure ⟨n, some m⟩
  | _ => failAt p s!"byte {c} is no kind of limits of this model"

def one (what : String) : Reader Unit := exactly 1 what

def table (_ : Nat) : Reader Limits := do
  one "one table"
  exactly 0x70 "funcref"
  limits

def memory (_ : Nat) : Reader Limits := do
  one "one memory"
  limits

def start (_ : Nat) : Reader Instr := do
  let p ← place
  let i ← instr
  if i.isConst then do
    exactly 0x0b "the end of a constant expression"
    pure i
  else failAt p "a constant expression that is not in this model"

def global : Reader Global := do
  let t ← valTy
  let p ← place
  let c ← byte
  match c.toNat with
  | 0 => do
    let i ← start 0
    pure ⟨t, false, i⟩
  | 1 => do
    let i ← start 0
    pure ⟨t, true, i⟩
  | _ => failAt p s!"byte {c} where 0 or 1 is expected"

def exported : Reader Export := do
  let n ← name
  let p ← place
  let c ← byte
  let i ← u32
  match c.toNat with
  | 0 => pure ⟨n, .func, i⟩
  | 1 => pure ⟨n, .table, i⟩
  | 2 => pure ⟨n, .memory, i⟩
  | 3 => pure ⟨n, .global, i⟩
  | _ => failAt p s!"byte {c} is no kind of export of this model"

def offset : Reader (BitVec 32) := do
  exactly 0 "an active segment of table 0 or memory 0"
  exactly 0x41 "i32.const"
  let z ← signed 5 32
  exactly 0x0b "the end of a constant expression"
  pure (BitVec.ofInt 32 z)

def elem : Reader Elem := do
  let o ← offset
  let fs ← vec u32
  pure ⟨o, fs.toList⟩

def data : Reader Data := do
  let o ← offset
  let n ← u32
  let b ← bytes n
  pure ⟨o, b⟩

def locals : Reader (Nat × ValTy) := do
  let n ← u32
  let t ← valTy
  pure (n, t)

def instrs (stop : Nat) : Reader (Array Instr) := fun b p => upTo instr stop (stop - p) #[] b p

def body (stop : Nat) : Reader Body := do
  let ls ← vec locals
  let c ← instrs stop
  pure ⟨ls.toList, c⟩

def fnName : Reader FnName := do
  let i ← u32
  let n ← name
  pure ⟨i, n⟩

def names (_ : Nat) : Reader (List FnName) := do
  let p ← place
  let n ← name
  if n = [110, 97, 109, 101] then do
    exactly 1 "the names of the functions"
    let l ← sized fun _ => vec fnName
    pure l.toList
  else failAt p "a custom section that is not in this model"

def all {α : Type} (r : Reader α) (_ : Nat) : Reader (Array α) := vec r

def header : List UInt8 := [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]

def magic : List UInt8 → Reader Unit
  | [] => pure ()
  | x :: xs => do
    exactly x "the header of a module"
    magic xs

def module : Reader Module := do
  magic header
  let types ← part 1 (all funcTy)
  let imports ← part 2 (all imported)
  let funcs ← part 3 (all u32)
  let table ← part 4 table
  let memory ← part 5 memory
  let globals ← part 6 (all global)
  let exports ← part 7 (all exported)
  let elems ← part 9 (all elem)
  let dataCount ← part 12 fun _ => u32
  let code ← part 10 (all (sized body))
  let data ← part 11 (all data)
  let names ← part 0 names
  pure {
    types := types.getD #[]
    imports := imports.getD #[]
    funcs := funcs.getD #[]
    table := table
    memory := memory
    globals := (globals.map Array.toList).getD []
    exports := (exports.map Array.toList).getD []
    elems := (elems.map Array.toList).getD []
    dataCount := dataCount
    code := code.getD #[]
    data := (data.map Array.toList).getD []
    names := names }

end Reader

def Module.read (b : ByteArray) : Except Fault Module :=
  match Reader.module b 0 with
  | .error e => .error e
  | .ok (m, p) =>
    if p = b.size then .ok m
    else .error ⟨p, "a section that is not in this model or not in its place"⟩

namespace Writer

def funcTy (t : FuncTy) : List UInt8 :=
  0x60 :: (vec (fun t => [valTy t]) t.params ++ vec (fun t => [valTy t]) t.results)

def name (n : List UInt8) : List UInt8 := u32 n.length ++ n

def imported (i : Import) : List UInt8 := name i.module ++ (name i.name ++ 0 :: u32 i.type)

def limits : Limits → List UInt8
  | ⟨n, none⟩ => 0 :: u32 n
  | ⟨n, some m⟩ => 1 :: (u32 n ++ u32 m)

def global (g : Global) : List UInt8 := valTy g.type :: (if g.mutable then 1 else 0) :: (instr g.init ++ [0x0b])

def kind : ExportKind → UInt8 | .func => 0 | .table => 1 | .memory => 2 | .global => 3

def exported (e : Export) : List UInt8 := name e.name ++ kind e.kind :: u32 e.index

def offset (v : BitVec 32) : List UInt8 := 0 :: 0x41 :: (signed 5 v.toInt ++ [0x0b])

def elem (e : Elem) : List UInt8 := offset e.offset ++ vec u32 e.funcs

def data (d : Data) : List UInt8 := offset d.offset ++ (u32 d.bytes.data.toList.length ++ d.bytes.data.toList)

def locals (l : Nat × ValTy) : List UInt8 := u32 l.1 ++ [valTy l.2]

def body (b : Body) : List UInt8 := vec locals b.locals ++ b.code.toList.flatMap instr

def fnName (n : FnName) : List UInt8 := u32 n.index ++ name n.name

def names (l : List FnName) : List UInt8 := name [110, 97, 109, 101] ++ 1 :: sized (vec fnName l)

def some? {α : Type} (f : α → List UInt8) (xs : List α) : Option (List UInt8) := if xs.isEmpty then none else some (vec f xs)

def parted (M : Module) : List (UInt8 × Option (List UInt8)) :=
  [(1, some? funcTy M.types.toList),
   (2, some? imported M.imports.toList),
   (3, some? u32 M.funcs.toList),
   (4, M.table.map fun l => 1 :: 0x70 :: limits l),
   (5, M.memory.map fun l => 1 :: limits l),
   (6, some? global M.globals),
   (7, some? exported M.exports),
   (9, some? elem M.elems),
   (12, M.dataCount.map u32),
   (10, some? (fun b => sized (body b)) M.code.toList),
   (11, some? data M.data),
   (0, M.names.map names)]

end Writer

def Module.write (M : Module) : List UInt8 := Reader.header ++ Writer.parts (Writer.parted M)

def FuncTy.fits (t : FuncTy) : Bool := t.params.length < 2 ^ 32 && t.results.length < 2 ^ 32
def Import.fits (i : Import) : Bool := i.module.length < 2 ^ 32 && i.name.length < 2 ^ 32 && i.type < 2 ^ 32
def Limits.fits (l : Limits) : Bool := l.min < 2 ^ 32 && l.max.all (· < 2 ^ 32)
def Global.fits (g : Global) : Bool := g.init.fits && g.init.isConst
def Export.fits (e : Export) : Bool := e.name.length < 2 ^ 32 && e.index < 2 ^ 32
def Elem.fits (e : Elem) : Bool := e.funcs.length < 2 ^ 32 && e.funcs.all (· < 2 ^ 32)
def Data.fits (d : Data) : Bool := d.bytes.data.toList.length < 2 ^ 32
def Body.fits (b : Body) : Bool :=
  b.locals.length < 2 ^ 32 && b.locals.all (·.1 < 2 ^ 32) && b.code.toList.all Instr.fits && (Writer.body b).length < 2 ^ 32
def FnName.fits (n : FnName) : Bool := n.index < 2 ^ 32 && n.name.length < 2 ^ 32

def fitAll {α : Type} (f : α → Bool) (xs : List α) : Bool := xs.length < 2 ^ 32 && xs.all f

def Module.fits (M : Module) : Bool :=
  fitAll FuncTy.fits M.types.toList && fitAll Import.fits M.imports.toList && fitAll (· < 2 ^ 32) M.funcs.toList &&
  M.table.all Limits.fits && M.memory.all Limits.fits && fitAll Global.fits M.globals && fitAll Export.fits M.exports &&
  fitAll Elem.fits M.elems && M.dataCount.all (· < 2 ^ 32) && fitAll Body.fits M.code.toList && fitAll Data.fits M.data &&
  M.names.all (fun l => fitAll FnName.fits l && (Writer.vec Writer.fnName l).length < 2 ^ 32) &&
  (Writer.parted M).all fun p => p.2.all fun w => w.length < 2 ^ 32

namespace Reads

variable {α β : Type}

theorem unit {f : Unit → Reader β} {x : UInt8} {what : String} {ys : List UInt8} {c : β} (k : Reads (f ()) ys c) :
    Reads (Reader.exactly x what >>= f) (x :: ys) c := (exactly x what).bind k

theorem valTys {ts : List ValTy} (h : ts.length < 2 ^ 32) :
    Reads (Reader.vec Reader.valTy) (Writer.vec (fun t => [Writer.valTy t]) ts) ts.toArray := .vec ts h fun t _ => .valTy t

theorem funcTy {t : FuncTy} (h : t.fits = true) : Reads Reader.funcTy (Writer.funcTy t) t := by
  simp only [FuncTy.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact .unit ((Reads.valTys h.1).bind (.last (.valTys h.2) (.pure _)))

theorem name {n : List UInt8} (h : n.length < 2 ^ 32) : Reads Reader.name (Writer.name n) n :=
  (Reads.u32 h).bind (.last (.bytes n) (.pure _))

theorem imported {i : Import} (h : i.fits = true) : Reads Reader.imported (Writer.imported i) i := by
  simp only [Import.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Reads.name h.1.1).bind ((Reads.name h.1.2).bind (.unit (.last (.u32 h.2) (.pure _))))

theorem limits {l : Limits} (h : l.fits = true) : Reads Reader.limits (Writer.limits l) l := by
  obtain ⟨n, m⟩ := l
  simp only [Limits.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  refine .place fun p => ?_
  cases m with
  | none => exact .head (.last (.u32 h.1) (.pure _))
  | some m =>
    have h2 : m < 2 ^ 32 := by simpa using h.2
    exact .head ((Reads.u32 h.1).bind (.last (.u32 h2) (.pure _)))

theorem table {l : Limits} (h : l.fits = true) (n : Nat) : Reads (Reader.table n) (1 :: 0x70 :: Writer.limits l) l :=
  .unit (.unit (.limits h))

theorem memory {l : Limits} (h : l.fits = true) (n : Nat) : Reads (Reader.memory n) (1 :: Writer.limits l) l := .unit (.limits h)

theorem start {i : Instr} (h : i.fits = true) (hc : i.isConst = true) (n : Nat) : Reads (Reader.start n) (Writer.instr i ++ [0x0b]) i := by
  refine .place fun p => (Reads.instr h).bind ?_
  rw [ite_eq_left hc]
  exact .unit (.pure _)

theorem global {g : Global} (h : g.fits = true) : Reads Reader.global (Writer.global g) g := by
  obtain ⟨t, m, i⟩ := g
  simp only [Global.fits, Bool.and_eq_true] at h
  refine Reads.bind (.valTy t) (.place fun p => ?_)
  cases m <;> exact .head (.last (.start h.1 h.2 0) (.pure _))

theorem exported {e : Export} (h : e.fits = true) : Reads Reader.exported (Writer.exported e) e := by
  obtain ⟨n, k, i⟩ := e
  simp only [Export.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  refine (Reads.name h.1).bind (.place fun p => .head (.last (.u32 h.2) ?_))
  cases k <;> exact .pure _

theorem offset (v : BitVec 32) : Reads Reader.offset (Writer.offset v) v := by
  refine .unit (.unit (.bind (.signed 5 32 v.toInt ?_ ?_ (by omega) (by omega) (by omega)) (.unit ?_)))
  · have := v.le_toInt; simpa using this
  · have := v.toInt_lt; simpa using this
  · rw [BitVec.ofInt_toInt]; exact .pure _

theorem elem {e : Elem} (h : e.fits = true) : Reads Reader.elem (Writer.elem e) e := by
  simp only [Elem.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (Reads.offset _).bind (.last (.vec _ h.1 fun x hx => .u32 (h.2 x hx)) (.pure _))

theorem data {d : Data} (h : d.fits = true) : Reads Reader.data (Writer.data d) d := by
  simp only [Data.fits, decide_eq_true_eq] at h
  exact (Reads.offset _).bind ((Reads.u32 h).bind (.last (.bytes _) (.pure _)))

theorem locals {l : Nat × ValTy} (h : l.1 < 2 ^ 32) : Reads Reader.locals (Writer.locals l) l :=
  (Reads.u32 h).bind (.last (.valTy _) (.pure _))

theorem flat_length {f : α → List UInt8} (xs : List α) (h : ∀ x ∈ xs, f x ≠ []) : xs.length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := ih fun y hy => h y (by simp [hy])
    have := List.length_pos_iff.mpr (h x (by simp))
    omega

theorem body {x : Body} (h : x.fits = true) : Reads (Reader.sized Reader.body) (Writer.sized (Writer.body x)) x := by
  obtain ⟨ls, c⟩ := x
  simp only [Body.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine .sized h.2 fun b p hb => ?_
  have hb := hb.append
  have hv := Reads.vec ls h.1.1.1 (fun x hx => .locals (h.1.1.2 x hx)) b p hb.1
  have hs : ∀ i ∈ c.toList, Writer.instr i ≠ [] := fun i hi => instr_some (h.1.2 i hi)
  have hc := Reads.upTo c.toList (fun i hi => .instr (h.1.2 i hi)) hs (c.toList.flatMap Writer.instr).length #[] b _ hb.2
    (flat_length _ hs)
  show Reader.bind _ _ b p = _
  unfold Reader.bind
  rw [hv]
  show Reader.bind _ _ b _ = _
  unfold Reader.bind Reader.instrs Writer.body
  dsimp only at hc ⊢
  rw [List.length_append, ← Nat.add_assoc, Nat.add_sub_cancel_left, hc]
  simp only [Array.empty_append, Array.toArray_toList]
  rfl

theorem fnName {n : FnName} (h : n.fits = true) : Reads Reader.fnName (Writer.fnName n) n := by
  simp only [FnName.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Reads.u32 h.1).bind (.last (.name h.2) (.pure _))

theorem names {l : List FnName} (h : fitAll FnName.fits l = true) (hn : (Writer.vec Writer.fnName l).length < 2 ^ 32) (n : Nat) :
    Reads (Reader.names n) (Writer.names l) l := by
  simp only [fitAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine .place fun p => (Reads.name (by decide)).bind ?_
  rw [ite_eq_left rfl]
  exact .unit (.last (.sized hn fun b p hb => Reads.vec l h.1 (fun x hx => .fnName (h.2 x hx)) b p hb) (.pure _))

theorem magic (xs : List UInt8) : Reads (Reader.magic xs) xs () := by
  induction xs with
  | nil => exact .pure _
  | cons x xs ih => exact .unit ih

theorem all {r : Reader α} {f : α → List UInt8} {xs : List α} (hl : xs.length < 2 ^ 32) (h : ∀ x ∈ xs, Reads r (f x) x)
    (hs : (Writer.some? f xs).all (fun w => w.length < 2 ^ 32) = true) :
    PartOf (Reader.all r) (Writer.some? f xs) (if xs.isEmpty then none else some xs.toArray) := by
  unfold Writer.some? at hs ⊢
  cases xs with
  | nil => exact trivial
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.all_some, decide_eq_true_eq] at hs ⊢
    exact Reads.sized hs fun b p hb => Reads.vec _ hl h b p hb

theorem mapped {r : Nat → Reader α} {f : α → List UInt8} {x : Option α} (h : ∀ a, x = some a → ∀ n, Reads (r n) (f a) a)
    (hs : (x.map f).all (fun w => w.length < 2 ^ 32) = true) : PartOf r (x.map f) x := by
  cases x with
  | none => exact trivial
  | some a =>
    simp only [Option.map_some, Option.all_some, decide_eq_true_eq] at hs
    exact Reads.sized hs fun b p hb => h a rfl _ b p hb

theorem array (xs : Array α) : (if xs.toList.isEmpty then none else some xs.toList.toArray).getD #[] = xs := by
  obtain ⟨xs⟩ := xs
  cases xs <;> rfl

theorem list (xs : List α) : ((if xs.isEmpty then none else some xs.toArray).map Array.toList).getD [] = xs := by
  cases xs <;> rfl

theorem step {r : Reader α} {f : α → Reader β} {b : ByteArray} {p q : Nat} {a : α} (h : r b p = .ok (a, q)) :
    (r >>= f) b p = f a b q := by
  show Reader.bind r f b p = _
  unfold Reader.bind
  rw [h]

end Reads

theorem Module.reader_write {M : Module} (h : M.fits = true) (b : ByteArray) (hb : Ends b 0 M.write) :
    Reader.module b 0 = .ok (M, b.size) := by
  simp only [Module.fits, fitAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hs⟩ := h
  have hs : ∀ p ∈ Writer.parted M, p.2.all (fun w => w.length < 2 ^ 32) = true := fun p hp => by
    simp only [Option.all_eq_true, decide_eq_true_eq]
    exact hs p hp
  simp only [Writer.parted, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := hs
  have h0 := Reads.ends (.magic Reader.header) hb
  obtain ⟨q1, e1, t1⟩ := Reads.part h0.2 (by simp) (Reads.all h1.1 (fun x hx => .funcTy (h1.2 x hx)) s1)
  obtain ⟨q2, e2, t2⟩ := Reads.part t1 (by simp) (Reads.all h2.1 (fun x hx => .imported (h2.2 x hx)) s2)
  obtain ⟨q3, e3, t3⟩ := Reads.part t2 (by simp) (Reads.all h3.1 (fun x hx => .u32 (h3.2 x hx)) s3)
  obtain ⟨q4, e4, t4⟩ := Reads.part t3 (by simp) (Reads.mapped (fun a ha n => .table (h4 a ha) n) s4)
  obtain ⟨q5, e5, t5⟩ := Reads.part t4 (by simp) (Reads.mapped (fun a ha n => .memory (h5 a ha) n) s5)
  obtain ⟨q6, e6, t6⟩ := Reads.part t5 (by simp) (Reads.all h6.1 (fun x hx => .global (h6.2 x hx)) s6)
  obtain ⟨q7, e7, t7⟩ := Reads.part t6 (by simp) (Reads.all h7.1 (fun x hx => .exported (h7.2 x hx)) s7)
  obtain ⟨q8, e8, t8⟩ := Reads.part t7 (by simp) (Reads.all h8.1 (fun x hx => .elem (h8.2 x hx)) s8)
  obtain ⟨q9, e9, t9⟩ := Reads.part t8 (by simp) (Reads.mapped (fun a ha _ => .u32 (h9 a ha)) s9)
  obtain ⟨q10, e10, t10⟩ := Reads.part t9 (by simp) (Reads.all h10.1 (fun x hx => .body (h10.2 x hx)) s10)
  obtain ⟨q11, e11, t11⟩ := Reads.part t10 (by simp) (Reads.all h11.1 (fun x hx => .data (h11.2 x hx)) s11)
  obtain ⟨q12, e12, t12⟩ := Reads.part t11 (by simp)
    (Reads.mapped (fun a ha n => by
      have := h12 a ha
      exact .names (by simp only [fitAll, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]; exact this.1) this.2 n) s12)
  have hq : q12 = b.size := by simpa [Writer.parts] using t12.size
  unfold Reader.module
  rw [Reads.step h0.1, Reads.step e1, Reads.step e2, Reads.step e3, Reads.step e4, Reads.step e5, Reads.step e6, Reads.step e7,
    Reads.step e8, Reads.step e9, Reads.step e10, Reads.step e11, Reads.step e12]
  simp only [Reads.array, Reads.list]
  rw [← hq]
  rfl

theorem Module.read_write {M : Module} (h : M.fits = true) : Module.read ⟨M.write.toArray⟩ = .ok M := by
  unfold Module.read
  rw [Module.reader_write h _ ⟨Nat.zero_le _, rfl⟩]
  dsimp only
  rw [ite_eq_left rfl]

theorem Module.write_inj {M N : Module} (hm : M.fits = true) (hn : N.fits = true) (h : M.write = N.write) : M = N := by
  have := Module.read_write hm
  rw [h, Module.read_write hn] at this
  cases this
  rfl

end Wasm
