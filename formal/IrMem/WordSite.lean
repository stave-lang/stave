import IrMem.WordStep
import IrMem.Defs
set_option autoImplicit false

namespace Ir.Opt.Word

variable {W : World} {w : Word} {F : Fixed} {M : Module}

structure Shape where
  first : Inst
  mids : List Inst
  last : Inst
  param : Vid × Ty
  ptr : Vid
deriving DecidableEq

def Shape.block (sh : Shape) : Block := ⟨[sh.param], (sh.first :: (sh.mids ++ [sh.last])).toArray, .ret none⟩

def smooth (x : Vid) (i : Inst) : Bool :=
  (match i.op with | .cast _ | .total _ | .addrField _ => true | _ => false) && i.res.isSome && i.res != some x

def Shape.ty (sh : Shape) (T : Types) : Ty := T.pointee ((sh.last.tys.getD 0 none).getD 0)

def Shape.good (sh : Shape) (M : Module) (q : FnId) : Bool :=
  decide (M.body? q = some #[sh.block]) && decide (sh.first.op = .threadBlock) && decide (sh.first.args = []) && sh.first.res.isSome &&
  decide (sh.first.res ≠ some sh.param.1) && sh.mids.all (smooth sh.param.1) && decide (sh.last.op = .store) && decide (sh.last.res = none) &&
  decide (sh.last.args = [.val sh.ptr, .val sh.param.1]) && decide ((M.tab.types.lay (sh.ty M.tab.types)).size = 4)

structure Shape.Good (sh : Shape) (M : Module) (q : FnId) : Prop where
  body : M.body? q = some #[sh.block]
  first : sh.first.op = .threadBlock
  args : sh.first.args = []
  res : sh.first.res.isSome = true
  other : sh.first.res ≠ some sh.param.1
  mids : ∀ i ∈ sh.mids, smooth sh.param.1 i = true
  last : sh.last.op = .store
  lastRes : sh.last.res = none
  lastArgs : sh.last.args = [.val sh.ptr, .val sh.param.1]
  size : (M.tab.types.lay (sh.ty M.tab.types)).size = 4

theorem Shape.good_iff {sh : Shape} {q : FnId} (h : sh.good M q = true) : sh.Good M q := by
  simp only [Shape.good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩ := h
  exact ⟨a, b, c, d, e, f, g, h, i, j⟩

def valOf (F : Fixed) (T : Tables) (i : Inst) (vs : List Val) : Val :=
  match act F T Mem.empty (fun _ => 0) i.op i.ty i.tys vs with | .val (some v) _ => v | _ => .int 0

theorem smooth_act {x : Vid} {i : Inst} (h : smooth x i = true) (T : Tables) (m : Mem) (fill : Raw) (vs : List Val) :
    act F T m fill i.op i.ty i.tys vs = .val (some (valOf F T i vs)) m := by
  unfold smooth at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h, _⟩, _⟩ := h
  unfold valOf
  cases e : i.op <;> rw [e] at h <;> first | cases h | skip
  all_goals
    unfold act
    dsimp only
    split
    · simp [Fixed.lanes, Op.mayTrap]
    · rfl

def chain (F : Fixed) (T : Tables) : List Inst → Env → Env
  | [], e => e
  | i :: is, e => chain F T is (e.set i.res (some (valOf F T i (i.args.map (opnd F T e)))))

def Shape.enter (sh : Shape) (k : Val) : Env := bind [sh.param] [k] ∅

def Shape.env (sh : Shape) (F : Fixed) (T : Tables) (v k : Val) : Env := chain F T sh.mids ((sh.enter k).set sh.first.res (some v))

def Shape.addr (sh : Shape) (F : Fixed) (T : Tables) (v k : Val) : Word := ((sh.env F T v k).val sh.ptr).word

theorem set_val {e : Env} {r x : Vid} {v : Val} (h : r ≠ x) : (e.set (some r) (some v)).val x = e.val x := by
  simp only [Env.set, Env.val]
  rw [Std.TreeMap.getD_insert, ite_eq_right]
  intro e; exact h (Nat.compare_eq_eq.mp e)

theorem chain_val {x : Vid} (T : Tables) : ∀ {is : List Inst} {e : Env}, (∀ i ∈ is, smooth x i = true) → (chain F T is e).val x = e.val x
  | [], _, _ => rfl
  | i :: is, e, h => by
    rw [chain, chain_val T fun j hj => h j (by simp [hj])]
    have := h i (by simp)
    unfold smooth at this
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨_, h1⟩, h2⟩ := this
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h1
    rw [hr] at h2 ⊢
    exact set_val fun e => by simp [e] at h2

theorem Shape.param_val {sh : Shape} {q : FnId} (h : sh.Good M q) (T : Tables) (v k : Val) : (sh.env F T v k).val sh.param.1 = k := by
  unfold Shape.env
  rw [chain_val T h.mids]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h.res
  rw [hr, set_val (r := r) fun e => h.other (by rw [hr, e])]
  simp [Shape.enter, bind, Env.val]

def Sure (F : Fixed) (M : Module) : Nat → State → (State → Prop) → Prop
  | 0, t, P => P t
  | n + 1, t, P => ∀ c, step F M c t = .noChoice ∨ ∃ t', step F M c t = .next t' ∧ Sure F M n t' P

theorem Sure.one {n : Nat} {t t' : State} {P : State → Prop} (h : ∀ c, step F M c t = .next t') (k : Sure F M n t' P) : Sure F M (n + 1) t P :=
  fun c => .inr ⟨t', h c, k⟩

theorem Sure.runs : ∀ {n : Nat} {t : State} {P : State → Prop}, Sure W.toFixed M n t P → ∃ t', Runs W M t [] t' ∧ P t'
  | 0, t, _, h => ⟨t, .here t, h⟩
  | n + 1, t, P, h => by
    obtain ⟨c, hc⟩ := step_has_choice W.toFixed M t
    rcases h c with e | ⟨t1, e, k⟩
    · exact absurd e hc
    · obtain ⟨t', h1, h2⟩ := Sure.runs k
      exact ⟨t', by simpa using Runs.more (.silent e) h1, h2⟩

def seat (d : Dest) (q : FnId) (p : Nat) (e : Env) : Frame := ⟨q, 0, p, e, [], d⟩

abbrev Shape.at (q : FnId) (p : Nat) (e : Env) : Frame := seat .none q p e

theorem site_code {sh : Shape} {q : FnId} (h : sh.Good M q) {p : Nat} {e : Env} {i : Inst} (hp : (sh.first :: (sh.mids ++ [sh.last]))[p]? = some i) :
    M.code (Shape.at q p e) = some (.inl i) := by
  unfold Module.code Module.block? Shape.at seat
  dsimp only
  rw [h.body]
  simp [Shape.block, hp]

theorem site_ret {sh : Shape} {q : FnId} (h : sh.Good M q) {e : Env} : M.code (Shape.at q (sh.mids.length + 2) e) = some (.inr (.ret none)) := by
  unfold Module.code Module.block? Shape.at seat
  dsimp only
  rw [h.body]
  simp [Shape.block]

theorem mids_sure {mids : List Inst} {x : Vid} (hm : ∀ i ∈ mids, smooth x i = true) {q : FnId} {d : Dest} (code : ∀ p i e, mids[p]? = some i → M.code (seat d q (p + 1) e) = some (.inl i))
    {gs : List Frame} {m : Mem} {P : State → Prop} {n : Nat} : ∀ (rest done : List Inst) (e : Env), mids = done ++ rest →
    Sure F M n ⟨seat d q (mids.length + 1) (chain F M.tab rest e) :: gs, m⟩ P → Sure F M (rest.length + n) ⟨seat d q (done.length + 1) e :: gs, m⟩ P
  | [], done, e, hd, k => by
    rw [List.append_nil] at hd
    rw [List.length_nil, Nat.zero_add, ← hd]
    exact k
  | i :: rest, done, e, hd, k => by
    have hi : i ∈ mids := by rw [hd]; simp
    have hs := hm i hi
    have code' : M.code (seat d q (done.length + 1) e) = some (.inl i) := by
      refine code _ _ _ ?_
      rw [hd]; simp
    have ne : i.op ≠ .slot := by
      intro e'
      unfold smooth at hs
      rw [e'] at hs
      cases hs
    rw [show (i :: rest).length + n = rest.length + n + 1 by simp only [List.length_cons]; omega]
    refine Sure.one (t' := ⟨seat d q (done.length + 2) (e.set i.res (some (valOf F M.tab i (i.args.map (opnd F M.tab e))))) :: gs, m⟩) (fun c => ?_) ?_
    · rw [step_act code' ne, smooth_act hs]; rfl
    · have := mids_sure hm code rest (done ++ [i]) (e.set i.res (some (valOf F M.tab i (i.args.map (opnd F M.tab e))))) (by rw [hd]; simp) k
      simpa using this

def writes (sh : Shape) (T : Types) (k : Val) : Cells := T.store (sh.ty T) k

theorem writes_length {sh : Shape} {q : FnId} (h : sh.Good M q) (k : Val) : (writes sh M.tab.types k).length = 4 := (store_length _ _ _).trans h.size

structure Ready (F : Fixed) (T : Tables) (sh : Shape) (w : Word) (m : Mem) (v : Val) : Prop where
  reach : m.reach w 4 true = none
  block : ∀ fill, act F T m fill .threadBlock sh.first.ty sh.first.tys [] = .val (some v) m
  addr : ∀ k, sh.addr F T v k = w

theorem site_sure {sh : Shape} {q : FnId} (h : sh.Good M q) {g : Frame} {gs : List Frame} {m : Mem} {v k : Val} (r : Ready F M.tab sh w m v) :
    Sure F M (sh.mids.length + 3) ⟨Shape.at q 0 (sh.enter k) :: g :: gs, m⟩ (· = ⟨g :: gs, m.write w (writes sh M.tab.types k)⟩) := by
  have c0 : M.code (Shape.at q 0 (sh.enter k)) = some (.inl sh.first) := site_code h rfl
  refine Sure.one (t' := ⟨Shape.at q 1 ((sh.enter k).set sh.first.res (some v)) :: g :: gs, m⟩) (fun c => ?_) ?_
  · rw [step_act c0 (by rw [h.first]; simp), h.args, h.first]
    simp only [List.map_nil, r.block]; rfl
  refine mids_sure (n := 2) h.mids (fun p i e hp => site_code h ?_) sh.mids [] _ (by simp) ?_
  · have hl : p < sh.mids.length := (List.getElem?_eq_some_iff.mp hp).1
    simp [List.getElem?_append_left hl, hp]
  have c1 : M.code (Shape.at q (sh.mids.length + 1) (sh.env F M.tab v k)) = some (.inl sh.last) := site_code h (by simp)
  refine Sure.one (t' := ⟨Shape.at q (sh.mids.length + 2) (sh.env F M.tab v k) :: g :: gs, m.write w (writes sh M.tab.types k)⟩) (fun c => ?_) ?_
  · refine (step_act c1 (by rw [h.last]; simp)).trans ?_
    rw [h.last, h.lastArgs]
    have ha : ((opnd F M.tab (sh.env F M.tab v k) (.val sh.ptr))).word = w := r.addr k
    have hk : opnd F M.tab (sh.env F M.tab v k) (.val sh.param.1) = k := sh.param_val h M.tab v k
    unfold act
    simp only [List.map_cons, List.map_nil, Shape.at, seat]
    rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ha, hk]
    unfold storeAt
    have hsz : (M.tab.types.lay (M.tab.types.pointee ((sh.last.tys.getD 0 none).getD 0))).size = 4 := h.size
    rw [hsz, r.reach]
    show Out.next ⟨Frame.after (Shape.at q (sh.mids.length + 1) (sh.env F M.tab v k)) sh.last.res none :: g :: gs, _⟩ = _
    rw [h.lastRes]
    rfl
  · refine Sure.one (t' := ⟨g :: gs, m.write w (writes sh M.tab.types k)⟩) (fun c => ?_) rfl
    rw [step_term (site_ret h)]
    show Out.next ⟨g :: gs, (m.write w (writes sh M.tab.types k)).close []⟩ = _
    rw [Mem.close_nil]

structure SiteCall (q : FnId) (i : Inst) (k : Opnd) : Prop where
  op : i.op = .call q
  res : i.res = none
  ty : i.ty = none
  args : i.args = [k]

theorem site_step {sh : Shape} {q : FnId} (h : sh.Good M q) {hd : Head} (hh : M.head? q = some hd) {i : Inst} {k : Opnd} (s : SiteCall q i k) {g : Frame}
    (code : M.code g = some (.inl i)) (gs : List Frame) (m : Mem) (c : Choice) :
    step F M c ⟨g :: gs, m⟩ = if c.overflow then .fin (.trap .stackOverflow none m) else
      if hd.fits M.tab.types [opnd F M.tab g.env k] none then
        (match c.slots with
          | [] => .next ⟨Shape.at q 0 (sh.enter (opnd F M.tab g.env k)) :: g.after none none :: gs, m⟩
          | _ => .noChoice)
      else .fin (.wrong .badFn) := by
  rw [step_act code (by rw [s.op]; simp), s.op, s.args]
  have : act F M.tab m c.fill (.call q) i.ty i.tys ([k].map (opnd F M.tab g.env)) = .call q [opnd F M.tab g.env k] false := by
    unfold act
    dsimp only
    rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])]
    rfl
  rw [this]
  unfold stepAct
  dsimp only
  have hb := h.body
  cases hf : M.fn? q with
  | none => simp [Module.head?, hf] at hh
  | some x =>
    rw [fn_head hf] at hh
    rw [fn_body hf] at hb
    cases hh
    dsimp only
    rw [hb]
    dsimp only
    have hblk : M.block? q 0 = some sh.block := by unfold Module.block?; rw [h.body]; rfl
    have hsl : slotLays M.tab.types sh.block = [] := by
      unfold slotLays Shape.block
      simp [h.first]
    have he : enter M c q [opnd F M.tab g.env k] (dest i.res false) m = match c.slots with
        | [] => .go (Shape.at q 0 (sh.enter (opnd F M.tab g.env k))) m
        | _ => .noRoom := by
      unfold enter
      rw [hblk]
      dsimp only
      rw [hsl, s.res]
      cases c.slots with
      | nil => rfl
      | cons a as => rfl
    rw [he]
    have hw : wants i false = none := s.ty
    rw [hw]
    cases c.overflow
    · simp only [Bool.false_eq_true, ite_false]
      split
      · cases c.slots <;> rfl
      · rfl
    · rfl

theorem site_runs {sh : Shape} {q : FnId} (h : sh.Good M q) {hd : Head} (hh : M.head? q = some hd) {i : Inst} {k : Opnd} (s : SiteCall q i k) {g : Frame}
    (code : M.code g = some (.inl i)) (gs : List Frame) {m : Mem} {v : Val} (r : Ready W.toFixed M.tab sh w m v) :
    WrongBy W M ⟨g :: gs, m⟩ [] ∨ (Plus W M ⟨g :: gs, m⟩ ⟨g.after none none :: gs, m.write w (writes sh M.tab.types (opnd W.toFixed M.tab g.env k))⟩ ∧
      hd.fits M.tab.types [opnd W.toFixed M.tab g.env k] none = true) := by
  have hs := site_step (F := W.toFixed) h hh s code gs m ⟨false, [], fun _ => 0⟩
  simp only [Bool.false_eq_true, ite_false] at hs
  by_cases hf : hd.fits M.tab.types [opnd W.toFixed M.tab g.env k] none = true
  · rw [ite_eq_left hf] at hs
    obtain ⟨t', h1, rfl⟩ := Sure.runs (site_sure (F := W.toFixed) (g := g.after none none) (gs := gs) (k := opnd W.toFixed M.tab g.env k) h r)
    exact .inr ⟨⟨_, .silent hs, h1⟩, hf⟩
  · rw [ite_eq_right hf] at hs
    exact .inl ⟨[], _, List.prefix_rfl, _, _, .here _, hs⟩

structure Getter where
  first : Inst
  mids : List Inst
  last : Inst
  ptr : Vid
  out : Vid
deriving DecidableEq

def Getter.block (gt : Getter) : Block := ⟨[], (gt.first :: (gt.mids ++ [gt.last])).toArray, .ret (some (.val gt.out))⟩

def Getter.ty (gt : Getter) : Ty := gt.last.ty.getD 0

def Getter.good (gt : Getter) (M : Module) (q : FnId) : Bool :=
  decide (M.body? q = some #[gt.block]) && decide (gt.first.op = .threadBlock) && decide (gt.first.args = []) && gt.mids.all (smooth gt.out) &&
  decide (gt.last.op = .load) && decide (gt.last.res = some gt.out) && decide (gt.last.args = [.val gt.ptr]) &&
  (match M.tab.types.key gt.ty with | .int _ .w32 => decide ((M.tab.types.lay gt.ty).size = 4) | _ => false)

structure Getter.Good (gt : Getter) (M : Module) (q : FnId) : Prop where
  body : M.body? q = some #[gt.block]
  first : gt.first.op = .threadBlock
  args : gt.first.args = []
  mids : ∀ i ∈ gt.mids, smooth gt.out i = true
  last : gt.last.op = .load
  lastRes : gt.last.res = some gt.out
  lastArgs : gt.last.args = [.val gt.ptr]
  size : (M.tab.types.lay gt.ty).size = 4
  narrow : Narrow M.tab.types gt.ty

theorem Getter.good_iff {gt : Getter} {q : FnId} (h : gt.good M q = true) : gt.Good M q := by
  simp only [Getter.good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ := h
  split at h
  · rename_i sg hk
    have hs := of_decide_eq_true h
    exact ⟨a, b, c, d, e, f, g, hs, Narrow.int hk hs⟩
  · cases h

def Getter.addr (gt : Getter) (F : Fixed) (T : Tables) (v : Val) : Word := ((chain F T gt.mids ((∅ : Env).set gt.first.res (some v))).val gt.ptr).word

structure Given (F : Fixed) (T : Tables) (gt : Getter) (w : Word) (m : Mem) (v : Val) : Prop where
  reach : m.reach w 4 false = none
  block : ∀ fill, act F T m fill .threadBlock gt.first.ty gt.first.tys [] = .val (some v) m
  addr : gt.addr F T v = w

theorem get_code {gt : Getter} {q : FnId} (h : gt.Good M q) {p : Nat} {d : Dest} {e : Env} {i : Inst} (hp : (gt.first :: (gt.mids ++ [gt.last]))[p]? = some i) :
    M.code (seat d q p e) = some (.inl i) := by
  unfold Module.code Module.block? seat
  dsimp only
  rw [h.body]
  simp [Getter.block, hp]

theorem get_ret {gt : Getter} {q : FnId} (h : gt.Good M q) {d : Dest} {e : Env} : M.code (seat d q (gt.mids.length + 2) e) = some (.inr (.ret (some (.val gt.out)))) := by
  unfold Module.code Module.block? seat
  dsimp only
  rw [h.body]
  simp [Getter.block]

def rawOf (cs : Cells) : Raw := fun i => ((cs[i]?).join).getD 0

def keeps (T : Types) (t : Ty) (cs : Cells) (x : Val) : Bool :=
  cs.length == 4 && cs.all (·.isSome) && (match T.load t (rawOf cs), x with | .int a, .int b => a == b | _, _ => false)

theorem keeps_spec {T : Types} {t : Ty} {cs : Cells} {x : Val} (h : keeps T t cs x = true) (hn : Narrow T t) (hs : (T.lay t).size = 4) {m : Mem} (hm : held w m = cs) (fill : Raw) :
    T.load t (m.raw w fill) = x := by
  simp only [keeps, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have : T.load t (m.raw w fill) = T.load t (rawOf cs) := by
    refine hn _ _ fun i hi => ?_
    rw [hs] at hi
    have hg := held_at (n := m) (w := w) hi
    rw [hm] at hg
    have hb := h2 _ (List.mem_of_getElem? hg)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
    simp only [Mem.raw, rawOf, hg, Option.join_some, hb, Option.getD_some]
  rw [this]
  split at h3
  · rename_i a b e; rw [e, eq_of_beq h3]
  · cases h3

theorem get_sure {gt : Getter} {q : FnId} (h : gt.Good M q) {g : Frame} {gs : List Frame} {m : Mem} {v x : Val} (r : Given F M.tab gt w m v) {d : Dest}
    (hx : ∀ fill, M.tab.types.load gt.ty (m.raw w fill) = x) :
    Sure F M (gt.mids.length + 3) ⟨seat d q 0 ∅ :: g :: gs, m⟩ (· = ⟨g.gave d (some x) :: gs, m⟩) := by
  have c0 : M.code (seat d q 0 ∅) = some (.inl gt.first) := get_code h rfl
  refine Sure.one (t' := ⟨seat d q 1 ((∅ : Env).set gt.first.res (some v)) :: g :: gs, m⟩) (fun c => ?_) ?_
  · rw [step_act c0 (by rw [h.first]; simp), h.args, h.first]
    simp only [List.map_nil, r.block]; rfl
  refine mids_sure (n := 2) h.mids (fun p i e hp => get_code h ?_) gt.mids [] _ (by simp) ?_
  · have hl : p < gt.mids.length := (List.getElem?_eq_some_iff.mp hp).1
    simp [List.getElem?_append_left hl, hp]
  generalize he : chain F M.tab gt.mids ((∅ : Env).set gt.first.res (some v)) = e
  have c1 : M.code (seat d q (gt.mids.length + 1) e) = some (.inl gt.last) := get_code h (by simp)
  refine Sure.one (t' := ⟨seat d q (gt.mids.length + 2) (e.set (some gt.out) (some x)) :: g :: gs, m⟩) (fun c => ?_) ?_
  · refine (step_act c1 (by rw [h.last]; simp)).trans ?_
    rw [h.last, h.lastArgs]
    have ha : (opnd F M.tab e (.val gt.ptr)).word = w := by rw [← he]; exact r.addr
    unfold act
    simp only [List.map_cons, List.map_nil, seat]
    rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])]
    simp only [List.getD_cons_zero]
    rw [ha]
    unfold loadAt
    have hsz : (M.tab.types.lay (gt.last.ty.getD 0)).size = 4 := h.size
    rw [hsz, r.reach]
    show Out.next ⟨Frame.after (seat d q (gt.mids.length + 1) e) gt.last.res (some (M.tab.types.load gt.ty (m.raw w c.fill))) :: g :: gs, _⟩ = _
    rw [h.lastRes, hx]
    rfl
  · refine Sure.one (t' := ⟨g.gave d (some x) :: gs, m⟩) (fun c => ?_) rfl
    rw [step_term (get_ret h)]
    have hv : opnd F M.tab (e.set (some gt.out) (some x)) (.val gt.out) = x := by simp [opnd, Env.val, Env.set]
    show Out.next ⟨g.gave d (some (opnd F M.tab (e.set (some gt.out) (some x)) (.val gt.out))) :: gs, m.close []⟩ = _
    rw [hv, Mem.close_nil]

theorem get_runs {gt : Getter} {q : FnId} (h : gt.Good M q) {i : Inst} (op : i.op = .call q) (args : i.args = []) {f : Frame} (code : M.code f = some (.inl i)) (fs : List Frame)
    {m : Mem} {v x : Val} (r : Given W.toFixed M.tab gt w m v) (hx : ∀ fill, M.tab.types.load gt.ty (m.raw w fill) = x) :
    WrongBy W M ⟨f :: fs, m⟩ [] ∨ Plus W M ⟨f :: fs, m⟩ ⟨(f.after none none).gave (dest i.res false) (some x) :: fs, m⟩ := by
  have hb := h.body
  have hblk : M.block? q 0 = some gt.block := by unfold Module.block?; rw [hb]; rfl
  cases hf : M.fn? q with
  | none => rw [Module.body?, hf] at hb; cases hb
  | some y =>
    rw [fn_body hf] at hb
    have hs : step W.toFixed M ⟨false, [], fun _ => 0⟩ ⟨f :: fs, m⟩ =
        if y.head.fits M.tab.types [] (wants i false) then .next ⟨seat (dest i.res false) q 0 ∅ :: f.after none none :: fs, m⟩ else .fin (.wrong .badFn) := by
      rw [step_act code (by rw [op]; simp), op, args]
      have : act W.toFixed M.tab m (fun _ => 0) (.call q) i.ty i.tys (([] : List Opnd).map (opnd W.toFixed M.tab f.env)) = .call q [] false := by
        unfold act
        dsimp only
        rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])]
        rfl
      rw [this]
      unfold stepAct
      simp only [Bool.false_eq_true, ite_false, hf, hb]
      have hsl : slotLays M.tab.types gt.block = [] := by unfold slotLays Getter.block; simp [h.first]
      have he : enter M ⟨false, [], fun _ => 0⟩ q [] (dest i.res false) m = .go (seat (dest i.res false) q 0 ∅) m := by
        unfold enter
        rw [hblk]
        dsimp only
        rw [hsl]
        rfl
      rw [he]
    by_cases hfit : y.head.fits M.tab.types [] (wants i false) = true
    · rw [ite_eq_left hfit] at hs
      obtain ⟨t', h1, rfl⟩ := Sure.runs (get_sure (F := W.toFixed) (g := f.after none none) (gs := fs) h r hx)
      exact .inr ⟨_, .silent hs, h1⟩
    · rw [ite_eq_right hfit] at hs
      exact .inl ⟨[], _, List.prefix_rfl, _, _, .here _, hs⟩

end Ir.Opt.Word
