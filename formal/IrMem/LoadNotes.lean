import IrMem.LoadWhole
import IrMem.Goals
import IrMem.Under
set_option autoImplicit false

namespace Ir.Opt.Load

def Firm (T : Types) (n : Mem) (a : Word) (t : Ty) (v : Val) : Prop := ∀ r, Fits n a (T.lay t).size r → T.load t r = v

theorem Firm.keep {T : Types} {n n' : Mem} {a : Word} {t : Ty} {v : Val} (h : Firm T n a t v)
    (same : ∀ i < (T.lay t).size, n'.byte (a + BitVec.ofNat 64 i) = n.byte (a + BitVec.ofNat 64 i)) : Firm T n' a t v :=
  fun r k => h r fun i hi b hb => k i hi b (by rw [same i hi]; exact hb)

theorem Firm.reads {T : Types} {n m : Mem} {a : Word} {t : Ty} {v : Val} (h : Firm T n a t v) (l : n.Less m)
    (room : m.reach a (T.lay t).size false = none) : Reads T m a t v := by
  refine ⟨room, m.raw a (fun _ => 0), fun i _ b hb => by simp only [Mem.raw, hb, Option.getD_some], h _ fun i _ b hb => ?_⟩
  simp only [Mem.raw, l.1 _ _ hb, Option.getD_some]

theorem Firm.stored {T : Types} {n : Mem} {a : Word} {t : Ty} {v : Val} (h : neat T T.depth t = true) (ok : T.ok t v)
    (small : (T.lay t).size ≤ 2 ^ 64) : Firm T (n.write a (T.store t v)) a t v := by
  have len := store_length T t v
  refine fun r k => (neat_kept _ t h).back v r 0 ok fun i b hb => ?_
  have hb : (T.store t v)[i]? = some (some b) := hb
  have hi : i < (T.store t v).length := (List.getElem?_eq_some_iff.mp hb).1
  rw [Nat.zero_add]
  refine k i (by omega) b ?_
  rw [Ir.Code.write_byte _ _ _ _ (by omega)]
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e, ite_eq_left hi, List.getD_eq_getElem?_getD, hb]
  rfl

theorem has_of_sub {r : Region} (hr : r.base.toNat + r.size ≤ 2 ^ 64) {a x : Word} {s : Nat} (h : r.has a s = true) (hi : (x - a).toNat < s) :
    r.has x 1 = true := by
  have := Region.has_part hr h hi
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

def Out (l : Mem) (x : Word) : Prop := ∀ r ∈ l.live, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.has x 1 = false

theorem write_out {l m : Mem} {x a : Word} {s : Nat} {w : Bool} {cs : Cells} (o : Out l x) (hr : l.reach a s w = none) (len : cs.length ≤ s) :
    (m.write a cs).byte x = m.byte x := by
  by_cases h0 : s = 0
  · have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; rfl
  · obtain ⟨r, h1, h2⟩ := Mem.reach_region hr h0
    obtain ⟨h3, h4⟩ := o r h1
    have sz : s ≤ 2 ^ 64 := by simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    rw [Ir.Code.write_byte _ _ _ _ (by omega), ite_eq_right]
    intro hi
    rw [has_of_sub h3 h2 (by omega)] at h4
    cases h4

theorem lanes_out {x : Word} {w : Nat} : ∀ (ps : List (Option Word × List UInt8)) {l m m' : Mem}, Out l x → storeLanes m w ps = .ok m' →
    (∀ e, storeLanes l w ps ≠ .error e) → m'.byte x = m.byte x
  | [], _, _, _, _, h, _ => by cases h; rfl
  | (none, _) :: ps, _, _, _, o, h, k => lanes_out ps o h k
  | (some a, bs) :: ps, l, m, m', o, h, k => by
    simp only [storeLanes] at h k
    split at h
    · cases h
    · split at k
      · rename_i e _; exact absurd rfl (k e)
      · rename_i hr
        have o' : Out (l.write a (fit w (cells bs))) x := by unfold Out; rw [Mem.write_live]; exact o
        rw [lanes_out ps o' h k, write_out o hr (by rw [fit_length]; exact Nat.le_refl _)]

theorem act_out (F : Fixed) (B : Tables) {l m : Mem} {x : Word} (o : Out l x) (fill : Raw) (op : Op) (ty : Option Ty) (tys : List (Option Ty))
    (as : List Val) {v : Option Val} {m' : Mem} (h : act F B m fill op ty tys as = .val v m') (k : ∀ w, act F B l fill op ty tys as ≠ .wrong w) :
    m'.byte x = m.byte x := by
  have st : ∀ a t u, storeAt B.types m a t u = .val v m' → (∀ w, storeAt B.types l a t u ≠ .wrong w) → m'.byte x = m.byte x := by
    intro a t u h k
    unfold storeAt at h k
    split at h
    · cases h
    · cases h
      split at k
      · rename_i w _; exact absurd rfl (k w)
      · rename_i hr; exact write_out o hr (by rw [store_length]; exact Nat.le_refl _)
  unfold act at h k
  dsimp only at h k
  split at h
  · unfold Fixed.lanes at h
    dsimp only at h
    split at h <;> cases h
    rfl
  · rename_i hc
    rw [ite_eq_right hc] at k
    cases op
    case load => rw [loadAt_val h]
    case threadBlock =>
      dsimp only at h
      split at h
      · rw [loadAt_val h]
      · cases h; rfl
    case store => exact st _ _ _ h k
    case storeStream => exact st _ _ _ h k
    case vecMem q =>
      unfold vecMem at h k
      dsimp only at h k
      split at h
      · cases h
      · rename_i p hp
        rw [hp] at k
        dsimp only at k
        split at h
        · unfold runLoad at h; split at h <;> cases h; rfl
        · rename_i hl
          simp only [hl] at k
          unfold runStore at h k
          split at h
          · rename_i hs
            cases h
            refine lanes_out _ o hs fun e he => ?_
            rw [he] at k
            exact k _ rfl
          · cases h
    case copyBytes =>
      dsimp only at h k
      split at h
      · split at h
        · cases h
        · rename_i no
          cases h
          split at k
          · rename_i hr; exact write_out o hr (by simp [Mem.cells])
          all_goals exact absurd rfl (k _)
      all_goals cases h
    case fillBytes =>
      dsimp only at h k
      split at h
      · cases h
        split at k
        · rename_i hr; exact write_out o hr (by simp)
        · rename_i w _; exact absurd rfl (k w)
      · cases h
    all_goals
      dsimp only at h
      repeat' split at h
      all_goals first | (cases h; rfl) | (cases h; done)

def aloof (A : Module) (f : Frame) (i : Inst) : Bool := (privates A f.fn).all (leaves A f.fn i)

def under (A : Module) (f : Frame) (fs : List Frame) (i : Inst) : List Region :=
  fs.flatMap (hidden A) ++ if aloof A f i then hidden A f else []

theorem under_beneath {A : Module} {f : Frame} {fs : List Frame} {i : Inst} : ∀ r ∈ under A f fs i, r ∈ beneath A f fs i := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ hr
  · split at hr
    · rename_i h
      obtain ⟨k, hk, e⟩ := List.mem_filterMap.mp hr
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨k, hk, by rw [ite_eq_left (List.all_eq_true.mp h k hk)]; exact e⟩)
    · cases hr

structure Calm (ps : List Region) (m m' : Mem) : Prop where
  live : ∀ p ∈ ps, p ∈ m'.live
  byte : ∀ p ∈ ps, ∀ x, p.has x 1 = true → m'.byte x = m.byte x

theorem has_same {m : Mem} (hm : m.Ok) {p r : Region} (hp : p ∈ m.live) (hr : r ∈ m.live) {x : Word} (h1 : p.has x 1 = true) (h2 : r.has x 1 = true) : r = p :=
  Classical.byContradiction fun ne => live_sep hm hr hp ne h2 h1 0 (by omega) 0 (by omega) rfl

theorem Blind.calm {W : World} {A : Module} {m m' : Mem} {i : Inst} {as : List Val} {ps : List Region} {fill : Raw} {v : Option Val} (B : Blind W A m i as ps)
    (hm : m.Ok) (hp : ∀ p ∈ ps, p ∈ m.live) (h : act W.toFixed A.tab m fill i.op i.ty i.tys as = .val v m') : Calm ps m m' where
  live p h1 := by rw [act_live _ _ _ _ _ _ _ _ h]; exact hp p h1
  byte p h1 x hx := by
    refine act_out W.toFixed A.tab (l := m.close ps) (fun r hr => ?_) fill i.op i.ty i.tys as h fun w e => ?_
    · obtain ⟨h2, h3⟩ := Mem.close_live.mp hr
      refine ⟨hm.fits r h2, ?_⟩
      cases e : r.has x 1 with
      | false => rfl
      | true => rw [has_same hm (hp p h1) h2 hx e] at h3; exact absurd h1 h3
    · obtain ⟨u, e⟩ := B.own fill w e
      rw [h] at e; cases e

structure Note where
  slot : Nat
  reg : Vid
  ty : Ty
  val : Option Opnd
deriving DecidableEq, Repr

def Note.uses (n : Note) (v : Vid) : Bool := n.reg == v || n.val == some (.val v)

def Note.True (F : Fixed) (A : Module) (g : Frame) (m : Mem) (n : Note) : Prop :=
  ∃ r, g.slots[n.slot]? = some r ∧ g.env.val n.reg = .addr r.base ∧ ∀ o, n.val = some o → n.slot ∈ privates A g.fn ∧
    (A.tab.types.lay n.ty).size ≤ r.size ∧ Firm A.tab.types m r.base n.ty (opnd F A.tab g.env o)

def sealed (A : Module) (q : FnId) (i : Inst) : Bool := aloof A ⟨q, 0, 0, ∅, [], .none⟩ i

def solid (A : Module) (q : FnId) (t : Ty) (o : Opnd) : Bool :=
  neat A.tab.types A.tab.types.depth t && decide ((A.tab.types.lay t).size < 2 ^ 63) && match o with
    | .val v => A.tyOf q v == some t
    | .int z u => A.tab.types.has A.tab.types.depth t (match u with | some u => (A.tab.types.key u).val z | none => .int z)
    | _ => false

structure Secret where
  priv : List Nat
  marks : List Vid

def Secret.hides (S : Secret) (i : Inst) : Bool := i.args.all (!names · S.marks)

def secret (A : Module) (q : FnId) : Secret :=
  match A.body? q with
  | some bs => match bs[0]? with
    | some b =>
      let ps := privates A q
      ⟨ps, ps.flatMap fun k => match b.insts[k]? with | some s => s.res.elim [] (reach bs) | none => []⟩
    | none => ⟨[], []⟩
  | none => ⟨[], []⟩

structure Secret.Of (S : Secret) (A : Module) (q : FnId) : Prop where
  priv : ∀ k ∈ S.priv, k ∈ privates A q
  hides : ∀ i, S.hides i = true → sealed A q i = true

theorem names_part {o : Opnd} {l r : List Vid} (h : ∀ x ∈ r, x ∈ l) (k : names o l = false) : names o r = false := by
  cases o with
  | val v =>
    simp only [names, List.contains_eq_mem, decide_eq_false_iff_not] at k ⊢
    exact fun e => k (h v e)
  | _ => rfl

theorem secret_of (A : Module) (q : FnId) : (secret A q).Of A q := by
  unfold secret
  split
  · rename_i bs hb
    split
    · rename_i b hb0
      refine ⟨fun k h => h, fun i h => ?_⟩
      unfold sealed aloof
      refine List.all_eq_true.mpr fun k hk => ?_
      unfold leaves
      dsimp only
      rw [hb]
      dsimp only
      rw [hb0]
      dsimp only
      cases hs : b.insts[k]? with
      | none => rfl
      | some s =>
        show s.res.all _ = true
        cases hr : s.res with
        | none => rfl
        | some r =>
          simp only [Option.all_some, List.all_eq_true, Bool.not_eq_true']
          intro o ho
          have := List.all_eq_true.mp h o ho
          rw [Bool.not_eq_true'] at this
          refine names_part (fun x hx => List.mem_flatMap.mpr ⟨k, hk, ?_⟩) this
          rw [hs]
          dsimp only
          rw [hr]
          exact hx
    · rename_i hb0
      refine ⟨fun k h => (by cases h), fun i h => ?_⟩
      unfold sealed aloof
      refine List.all_eq_true.mpr fun k hk => ?_
      unfold leaves; dsimp only; rw [hb]; dsimp only; rw [hb0]
  · rename_i hb
    refine ⟨fun k h => (by cases h), fun i h => ?_⟩
    unfold sealed aloof
    refine List.all_eq_true.mpr fun k hk => ?_
    unfold leaves; dsimp only; rw [hb]

def foreign (S : Secret) (i : Inst) (ns : List Note) : List Note := if S.hides i then ns else ns.filter (·.val.isNone)

def over (S : Secret) (A : Module) (q : FnId) (i : Inst) (pos : Nat) (ns : List Note) : List Note :=
  let ks := ns.filter fun n => !(i.res.any n.uses)
  match i.op with
  | .slot => match i.res with | some r => if S.priv.contains pos then ⟨pos, r, 0, none⟩ :: ks else ks | none => ks
  | .load => ks
  | .store => match i.args with
    | [p, v] => match ks.find? fun n => p == .val n.reg && S.priv.contains n.slot with
      | some h =>
        let t := A.tab.types.pointee ((i.tys.getD 0 none).getD 0)
        let ls := ks.filter fun n => n.val.isNone || n.slot != h.slot
        if solid A q t v then ⟨h.slot, h.reg, t, some v⟩ :: ls else ls
      | none => foreign S i ks
    | _ => foreign S i ks
  | op => if op.pure then ks else foreign S i ks

def along (S : Secret) (A : Module) (q : FnId) (is : List Inst) (ns : List Note) : List Note := is.zipIdx.foldl (fun ns p => over S A q p.1 p.2 ns) ns

abbrev Book := List (List Note)

def notesOn (S : Secret) (A : Module) (bk : Book) (q : FnId) (b : Bid) (p : Nat) : List Note :=
  match A.block? q b with | some k => along S A q (k.insts.toList.take p) (bk.getD b []) | none => []

def notesAt (A : Module) (bk : Book) (q : FnId) (b : Bid) (p : Nat) : List Note := notesOn (secret A q) A bk q b p

theorem along_next {S : Secret} {A : Module} {q : FnId} {is : List Inst} {ns : List Note} {p : Nat} {i : Inst} (h : is[p]? = some i) :
    along S A q (is.take (p + 1)) ns = over S A q i p (along S A q (is.take p) ns) := by
  have hp : p < is.length := (List.getElem?_eq_some_iff.mp h).1
  unfold along
  rw [List.take_add_one, h, Option.toList_some, List.zipIdx_append, List.foldl_append, List.length_take, Nat.min_eq_left (by omega)]
  simp

theorem notes_next {A : Module} {bk : Book} {q : FnId} {b : Bid} {p : Nat} {k : Block} {i : Inst} (hb : A.block? q b = some k) (hi : k.insts[p]? = some i) :
    notesAt A bk q b (p + 1) = over (secret A q) A q i p (notesAt A bk q b p) := by
  unfold notesAt notesOn
  rw [hb]
  exact along_next (by rw [Array.getElem?_toList]; exact hi)

variable {F : Fixed} {A : Module} {g : Frame} {m m' : Mem} {n : Note}

theorem opnd_set {e : Env} {o : Opnd} {d : Option Vid} {v : Option Val} (h : ∀ r, d = some r → o ≠ .val r) :
    opnd F A.tab (e.set d v) o = opnd F A.tab e o := by
  cases o with
  | val w =>
    cases d with
    | none => rfl
    | some r => cases v with
      | none => rfl
      | some x =>
        have ne : r ≠ w := fun e => h r rfl (by rw [e])
        simp only [opnd, Env.set, Env.val, Std.TreeMap.getD_insert]
        rw [ite_eq_right]
        simpa using ne
  | _ => rfl

theorem Note.uses_not {d : Option Vid} (h : d.any n.uses = false) : ∀ r, d = some r → n.reg ≠ r ∧ n.val ≠ some (.val r) := by
  rintro r rfl
  simp only [Option.any_some, Note.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact h

theorem Note.True.env (h : n.True F A g m) {g' : Frame} (hf : g'.fn = g.fn) (hs : g'.slots = g.slots) (h1 : g'.env.val n.reg = g.env.val n.reg)
    (h2 : ∀ o, n.val = some o → opnd F A.tab g'.env o = opnd F A.tab g.env o) : n.True F A g' m := by
  obtain ⟨r, a, b, c⟩ := h
  refine ⟨r, hs ▸ a, h1.trans b, fun o ho => ?_⟩
  obtain ⟨d, e, f⟩ := c o ho
  exact ⟨hf ▸ d, e, by rw [h2 o ho]; exact f⟩

theorem Note.True.after (h : n.True F A g m) {d : Option Vid} (u : d.any n.uses = false) (v : Option Val) : n.True F A (g.after d v) m := by
  have k := Note.uses_not u
  refine h.env rfl rfl ?_ fun o ho => opnd_set fun r hr e => (k r hr).2 (by rw [ho, e])
  exact opnd_set (F := F) (A := A) (o := .val n.reg) fun r hr e => (k r hr).1 (by injection e)

theorem mem_hidden {k : Nat} {r : Region} (h1 : k ∈ privates A g.fn) (h2 : g.slots[k]? = some r) : r ∈ hidden A g := List.mem_filterMap.mpr ⟨k, h1, h2⟩

theorem hidden_slots {r : Region} (h : r ∈ hidden A g) : r ∈ g.slots := by
  obtain ⟨k, _, h⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? h

theorem reach_base {r : Region} (h : r ∈ m.live) {s : Nat} (l : s ≤ r.size) : m.reach r.base s false = none := by
  unfold Mem.reach
  split
  · rfl
  · rw [ite_eq_left]
    refine List.any_eq_true.mpr ⟨r, h, ?_⟩
    simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, Bool.true_or, and_true]
    omega

theorem Note.True.move (hm : m.Ok) (h : n.True F A g m) (c : ∀ r, r ∈ hidden A g → g.slots[n.slot]? = some r → r ∈ m.live ∧ r ∈ m'.live ∧
    ∀ x, r.has x 1 = true → m'.byte x = m.byte x) : n.True F A g m' := by
  obtain ⟨r, a, b, k⟩ := h
  refine ⟨r, a, b, fun o ho => ?_⟩
  obtain ⟨d, e, f⟩ := k o ho
  obtain ⟨c1, c2, c3⟩ := c r (mem_hidden d a) a
  refine ⟨d, e, f.keep fun i hi => c3 _ ?_⟩
  refine Region.has_part (k := (A.tab.types.lay n.ty).size) (hm.fits r c1) ?_ hi
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem Note.True.calm (hm : m.Ok) (hl : ∀ r ∈ hidden A g, r ∈ m.live) (h : n.True F A g m) (c : Calm (hidden A g) m m') : n.True F A g m' :=
  h.move hm fun r hr _ => ⟨hl r hr, c.live r hr, c.byte r hr⟩

theorem Note.True.drained (h : n.True F A g m) (e : n.val.isNone = true) : n.True F A g m' := by
  obtain ⟨r, a, b, _⟩ := h
  exact ⟨r, a, b, fun o ho => by rw [ho] at e; cases e⟩

theorem size_fits (hm : m.Ok) {r : Region} (hr : r ∈ m.live) {s : Nat} {w : Bool} (h : m.reach r.base s w = Option.none) : s ≤ r.size := by
  by_cases h0 : s = 0
  · omega
  · obtain ⟨p, h1, h2⟩ := Mem.reach_region h h0
    by_cases e : p = r
    · subst e; simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    · have := live_apart hm hr h1 (Ne.symm e)
      simp only [Region.has, Region.apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h2 this
      have ne : r.base.toNat ≠ p.base.toNat := fun e => by
        have e' := BitVec.eq_of_toNat_eq e
        rcases this with t | t
        · exact t.1 e'
        · exact t.1 e'.symm
      omega

theorem write_calm (hm : m.Ok) {r p : Region} (hr : r ∈ m.live) (hp : p ∈ m.live) (ne : p ≠ r) {cs : Cells} (l : cs.length ≤ r.size) {x : Word}
    (hx : p.has x 1 = true) : (m.write r.base cs).byte x = m.byte x := by
  have fr := hm.fits r hr
  rw [Ir.Code.write_byte _ _ _ _ (by omega), ite_eq_right]
  intro hi
  have h1 : r.has r.base r.size = true := by simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]; omega
  exact ne (has_same hm hp hr hx (has_of_sub fr h1 (by omega))).symm

theorem foreign_true {S : Secret} (hS : S.Of A g.fn) {i : Inst} {ns : List Note} (hm : m.Ok) (hl : ∀ r ∈ hidden A g, r ∈ m.live) (h : ∀ n ∈ ns, n.True F A g m)
    (c : sealed A g.fn i = true → Calm (hidden A g) m m') : ∀ n ∈ foreign S i ns, n.True F A g m' := by
  intro n hn
  unfold foreign at hn
  split at hn
  · rename_i e; exact (h n hn).calm hm hl (c (hS.hides i e))
  · obtain ⟨hk, e⟩ := List.mem_filter.mp hn
    exact (h n hk).drained e

theorem over_true {S : Secret} (hS : S.Of A g.fn) {i : Inst} {p : Nat} {ns : List Note} {v : Option Val} (hm : m.Ok) (nd : g.slots.Nodup) (hs : ∀ r ∈ g.slots, r ∈ m.live)
    (h : ∀ n ∈ ns, n.True F A g m) (sl : i.op ≠ .slot) (ty : ∀ w x t, g.env[w]? = some x → A.tyOf g.fn w = some t → A.tab.types.ok t x)
    (bound : ∀ w, Opnd.val w ∈ i.args → (g.env[w]?).isSome) (same : i.op = .load ∨ i.op.pure = true → m' = m)
    (st : i.op = .store → v = none ∧ m.reach ((i.args.map (opnd F A.tab g.env)).getD 0 (.int 0)).word
        (A.tab.types.lay (A.tab.types.pointee ((i.tys.getD 0 none).getD 0))).size true = none ∧
      m' = m.write ((i.args.map (opnd F A.tab g.env)).getD 0 (.int 0)).word
        (A.tab.types.store (A.tab.types.pointee ((i.tys.getD 0 none).getD 0)) ((i.args.map (opnd F A.tab g.env)).getD 1 (.int 0))))
    (c : sealed A g.fn i = true → Calm (hidden A g) m m') : ∀ n ∈ over S A g.fn i p ns, n.True F A (g.after i.res v) m' := by
  have hl : ∀ r ∈ hidden A g, r ∈ m.live := fun r hr => hs r (hidden_slots hr)
  have kt : ∀ n ∈ ns.filter fun n => !(i.res.any n.uses), n.True F A g m ∧ i.res.any n.uses = false := fun n hn => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hn
    exact ⟨h n h1, by simpa using h2⟩
  have keep : m' = m → ∀ n ∈ ns.filter fun n => !(i.res.any n.uses), n.True F A (g.after i.res v) m' := fun e n hn => by
    subst e; exact (kt n hn).1.after (kt n hn).2 v
  have far : ∀ n ∈ foreign S i (ns.filter fun n => !(i.res.any n.uses)), n.True F A (g.after i.res v) m' := fun n hn => by
    refine (foreign_true hS hm hl (fun n hn => (kt n hn).1) c n hn).after ?_ v
    unfold foreign at hn
    split at hn
    · exact (kt n hn).2
    · exact (kt n (List.mem_filter.mp hn).1).2
  intro n hn
  unfold over at hn
  dsimp only at hn
  split at hn
  · rename_i e; exact absurd e sl
  · rename_i e; exact keep (same (.inl e)) n hn
  · rename_i e
    split at hn
    · rename_i a u hargs
      split at hn
      · rename_i q hq
        have h1 := List.mem_of_find?_eq_some hq
        have h2 := List.find?_some hq
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h2
        obtain ⟨rfl, h2⟩ := h2
        obtain ⟨rfl, hr, rfl⟩ := st e
        obtain ⟨r, r1, r2, _⟩ := (kt q h1).1
        rw [hargs] at hr ⊢
        simp only [List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at hr ⊢
        have r3 : (opnd F A.tab g.env (.val q.reg)).word = r.base := by show (g.env.val q.reg).word = _; rw [r2]; rfl
        rw [r3] at hr ⊢
        have rl := hs r (List.mem_of_getElem? r1)
        have rs := size_fits hm rl hr
        have len := store_length A.tab.types (A.tab.types.pointee ((i.tys.getD 0 none).getD 0)) (opnd F A.tab g.env u)
        have old : ∀ n ∈ (ns.filter fun n => !(i.res.any n.uses)).filter fun n => n.val.isNone || n.slot != q.slot,
            n.True F A (g.after i.res none) (m.write r.base (A.tab.types.store (A.tab.types.pointee ((i.tys.getD 0 none).getD 0)) (opnd F A.tab g.env u))) := by
          intro n hn
          obtain ⟨hk, hc⟩ := List.mem_filter.mp hn
          have kk := (kt n hk).1
          have aft : ∀ {k : Note} {m : Mem}, k.True F A g m → k.True F A (g.after i.res none) m := fun h =>
            h.env rfl rfl (by unfold Frame.after Env.set; cases i.res <;> rfl) fun o _ => by unfold Frame.after Env.set; cases i.res <;> rfl
          rw [Bool.or_eq_true] at hc
          rcases hc with hc | hc
          · exact aft (kk.drained hc)
          · have ne : n.slot ≠ q.slot := by simpa using hc
            refine aft (kk.move hm fun s hs1 hs2 => ?_)
            have sl := hl s hs1
            refine ⟨sl, by rw [Mem.write_live]; exact sl, fun x hx => write_calm hm rl sl (fun e => ne ?_) (by rw [len]; exact rs) hx⟩
            subst e
            obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.mp hs2
            obtain ⟨l3, l4⟩ := List.getElem?_eq_some_iff.mp r1
            exact (List.Nodup.getElem_inj nd).mp (l2.trans l4.symm)
        split at hn
        · rename_i hso
          rcases List.mem_cons.mp hn with rfl | hn
          · unfold solid at hso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hso
            obtain ⟨⟨s1, s2⟩, s3⟩ := hso
            have e1 : (g.after i.res none).env = g.env := by unfold Frame.after Env.set; cases i.res <;> rfl
            refine ⟨r, r1, by rw [e1]; exact r2, fun o ho => ?_⟩
            cases ho
            refine ⟨hS.priv _ h2, rs, ?_⟩
            rw [e1]
            refine Firm.stored s1 ?_ (by omega)
            split at s3
            · rename_i w
              have b := bound w (by rw [hargs]; simp)
              obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp b
              have := ty w y _ hy (eq_of_beq s3)
              simp only [opnd, Env.val, Std.TreeMap.getD_eq_getD_getElem?, hy, Option.getD_some]
              exact this
            · exact s3
            · cases s3
          · exact old n hn
        · exact old n hn
      · exact far n hn
    · exact far n hn
  · split at hn
    · rename_i pu; exact keep (same (.inr pu)) n hn
    · exact far n hn

def aims : Term → List Target | .br t => [t] | .cbr _ a b => [a, b] | .switch _ cs d => d :: cs.map (·.2) | _ => []

theorem aims_pick {F : Fixed} {T : Tables} {e : Env} {k : Term} {t : Target} (h : k.pick F T e = some t) : t ∈ aims k := by
  cases k with
  | br u => cases h; exact List.mem_cons_self ..
  | cbr c a b => simp only [Term.pick, Option.some.injEq] at h; subst h; simp only [aims]; split <;> simp
  | switch c cs d =>
    simp only [Term.pick, Option.some.injEq] at h
    subst h
    unfold aims
    cases hf : cs.find? (·.1 == (opnd F T e c).toInt) with
    | none => simp
    | some p => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
  | ret => cases h
  | unreachable => cases h

def spot (ps : List Vid) (v : Vid) : Option Nat := match ps with | [] => none | p :: ps => if p = v then some 0 else (spot ps v).map (· + 1)

def carried (ps : List Vid) (as : List Opnd) (ns : List Note) (n : Note) : Bool :=
  !ps.contains n.reg && ns.any fun s => s.slot == n.slot && s.reg == n.reg && match n.val with
    | none => true
    | some o => s.ty == n.ty && match o with
      | .val v => match spot ps v with
        | some j => s.val.isSome && as[j]? == s.val
        | none => s.val == some (.val v)
      | o => s.val == some o

theorem bind_out : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env) {r : Vid}, r ∉ ps.map (·.1) → (bind ps vs e).val r = e.val r
  | [], vs, e, r, _ => by cases vs <;> rfl
  | p :: ps, [], e, r, _ => rfl
  | p :: ps, v :: vs, e, r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : bind (p :: ps) (v :: vs) e = bind ps vs (e.insert p.1 v) := rfl
    rw [this, bind_out ps vs _ h.2]
    simp only [Env.val, Std.TreeMap.getD_insert]
    rw [ite_eq_right]
    simpa using fun e => h.1 e.symm

theorem spot_none : ∀ {ps : List Vid} {v : Vid}, spot ps v = none → v ∉ ps
  | [], _, _ => by simp
  | p :: ps, v, h => by
    unfold spot at h
    split at h
    · cases h
    · rename_i ne
      rw [Option.map_eq_none_iff] at h
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => ne e.symm, spot_none h⟩

theorem bind_spot : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env) {v : Vid} {j : Nat} {x : Val}, (ps.map (·.1)).Nodup → spot (ps.map (·.1)) v = some j →
    vs[j]? = some x → (bind ps vs e).val v = x
  | [], _, _, _, _, _, _, h, _ => by cases h
  | p :: ps, [], _, _, _, _, _, _, h => by simp at h
  | p :: ps, w :: vs, e, v, j, x, nd, h, hx => by
    simp only [List.map_cons, List.nodup_cons] at nd
    have : bind (p :: ps) (w :: vs) e = bind ps vs (e.insert p.1 w) := rfl
    rw [this]
    simp only [List.map_cons, spot] at h
    split at h
    · rename_i eq
      cases h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx eq
      rw [bind_out ps vs _ nd.1]
      simp [Env.val]
    · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      exact bind_spot ps vs _ nd.2 hi (by simpa using hx)

theorem carried_true {ps : List (Vid × Ty)} {as : List Opnd} {ns : List Note} {b : Bid} (nd : (ps.map (·.1)).Nodup) (h : ∀ n ∈ ns, n.True F A g m)
    (c : carried (ps.map (·.1)) as ns n = true) : n.True F A { g with blk := b, pos := 0, env := bind ps (as.map (opnd F A.tab g.env)) g.env } m := by
  unfold carried at c
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at c
  obtain ⟨c1, s, hs, ⟨c2, c3⟩, c4⟩ := c
  obtain ⟨r, a, b, k⟩ := h s hs
  rw [eq_of_beq c2] at a
  rw [eq_of_beq c3] at b
  refine ⟨r, a, ?_, fun o ho => ?_⟩
  · dsimp only
    rw [bind_out ps _ _ (by simpa using c1)]
    exact b
  · rw [ho] at c4
    dsimp only at c4
    rw [Bool.and_eq_true] at c4
    obtain ⟨c5, c6⟩ := c4
    have same : ∃ u, s.val = some u ∧ opnd F A.tab (bind ps (as.map (opnd F A.tab g.env)) g.env) o = opnd F A.tab g.env u := by
      cases o with
      | val v =>
        dsimp only at c6
        split at c6
        · rename_i j hj
          rw [Bool.and_eq_true] at c6
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp c6.1
          refine ⟨u, hu, ?_⟩
          have e := eq_of_beq c6.2
          rw [hu] at e
          exact bind_spot ps _ _ nd hj (by rw [List.getElem?_map, e]; rfl)
        · rename_i hj
          exact ⟨_, eq_of_beq c6, bind_out ps _ _ (spot_none hj)⟩
      | _ => exact ⟨_, eq_of_beq c6, rfl⟩
    obtain ⟨u, hu, e⟩ := same
    obtain ⟨d1, d2, d3⟩ := k u hu
    rw [eq_of_beq c2] at d1
    rw [eq_of_beq c5] at d2 d3
    exact ⟨d1, d2, by rw [e]; exact d3⟩

def bookOkOn (S : Secret) (A : Module) (q : FnId) (bk : Book) : Bool :=
  (bk.getD 0 []).isEmpty && match A.body? q with
    | some bs => (List.range bs.size).all fun b => match bs[b]? with
      | some k =>
        let ns := along S A q k.insts.toList (bk.getD b [])
        (aims k.term).all fun t => match bs[t.blk]? with
          | some c => (bk.getD t.blk []).isEmpty || decide (c.params.map (·.1)).Nodup && (bk.getD t.blk []).all (carried (c.params.map (·.1)) t.args ns)
          | none => true
      | none => true
    | none => true

def bookOk (A : Module) (q : FnId) (bk : Book) : Bool := bookOkOn (secret A q) A q bk

theorem bookOk_edge {q : FnId} {bk : Book} (h : bookOk A q bk = true) {b : Bid} {k c : Block} {t : Target} (hk : A.block? q b = some k)
    (ht : t ∈ aims k.term) (hc : A.block? q t.blk = some c) : ∀ n ∈ bk.getD t.blk [], (c.params.map (·.1)).Nodup ∧
      carried (c.params.map (·.1)) t.args (notesAt A bk q b k.insts.size) n = true := by
  intro n hn
  unfold bookOk bookOkOn at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  simp only [Module.block?] at hk hc
  cases hb : A.body? q with
  | none => rw [hb] at hk; cases hk
  | some bs =>
    rw [hb] at h hk hc
    simp only [Option.bind_some] at hk hc
    dsimp only at h
    have := List.all_eq_true.mp h b (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
    rw [hk] at this
    have := List.all_eq_true.mp this t ht
    rw [hc] at this
    dsimp only at this
    rw [Bool.or_eq_true] at this
    rcases this with e | e
    · rw [List.isEmpty_iff.mp e] at hn; cases hn
    · rw [Bool.and_eq_true, decide_eq_true_eq] at e
      refine ⟨e.1, ?_⟩
      have := List.all_eq_true.mp e.2 n hn
      unfold notesAt notesOn
      rw [show A.block? q b = some k by simp only [Module.block?, hb, Option.bind_some, hk]]
      dsimp only
      rw [List.take_of_length_le (by simp)]
      exact this

def meant (d : Dest) (n : Note) : Bool := match d with | .none => false | .reg r | .status r => n.uses r

def Quiet (A : Module) (bk : FnId → Book) : List Frame → Prop
  | f :: w :: fs => (∀ n ∈ notesAt A (bk w.fn) w.fn w.blk w.pos, meant f.dest n = false) ∧ Quiet A bk (w :: fs)
  | _ => True

structure Inv (F : Fixed) (A : Module) (bk : FnId → Book) (s : State) : Prop where
  own : ∃ n0, Owns (slotsOf s.frames) n0 s.mem
  all : ∀ g ∈ s.frames, ∀ n ∈ notesAt A (bk g.fn) g.fn g.blk g.pos, n.True F A g s.mem
  link : Quiet A bk s.frames

variable {bk : FnId → Book} {fs : List Frame} {f : Frame}

theorem Quiet.tail : ∀ {fs : List Frame}, Quiet A bk (f :: fs) → Quiet A bk fs
  | [], _ => trivial
  | _ :: _, h => h.2

theorem Quiet.swap : ∀ {fs : List Frame}, Quiet A bk (f :: fs) → g.dest = f.dest → Quiet A bk (g :: fs)
  | [], _, _ => trivial
  | _ :: _, h, e => ⟨fun n hn => e ▸ h.1 n hn, h.2⟩

theorem slots_of {r : Region} (h : g ∈ fs) (hr : r ∈ g.slots) : r ∈ slotsOf fs := List.mem_flatMap.mpr ⟨g, h, hr⟩

theorem Inv.top (I : Inv F A bk ⟨f :: fs, m⟩) (hm : m.Ok) (hf : g.slots = f.slots) (hd : g.dest = f.dest) (ss : SameSlots m m')
    (c : ∀ w ∈ fs, Calm (hidden A w) m m') (h : ∀ n ∈ notesAt A (bk g.fn) g.fn g.blk g.pos, n.True F A g m') : Inv F A bk ⟨g :: fs, m'⟩ where
  own := by
    obtain ⟨n0, o⟩ := I.own
    refine ⟨n0, ?_⟩
    have : slotsOf (g :: fs) = slotsOf (f :: fs) := by rw [slotsOf_cons, slotsOf_cons, hf]
    show Owns (slotsOf (g :: fs)) n0 m'
    rw [this]; exact o.same ss
  all w hw := by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h
    · intro n hn
      obtain ⟨n0, o⟩ := I.own
      exact (I.all w (List.mem_cons_of_mem _ hw) n hn).calm hm (fun r hr => o.live (slots_of (List.mem_cons_of_mem _ hw) (hidden_slots hr))) (c w hw)
  link := I.link.swap hd

theorem Calm.refl {ps : List Region} (h : ∀ p ∈ ps, p ∈ m.live) : Calm ps m m := ⟨h, fun _ _ _ _ => rfl⟩
theorem Calm.sub {ps qs : List Region} (h : Calm ps m m') (k : ∀ q ∈ qs, q ∈ ps) : Calm qs m m' := ⟨fun p hp => h.live p (k p hp), fun p hp => h.byte p (k p hp)⟩

theorem code_at {k : Block} {i : Inst} (h : A.code f = some (.inl i)) (hb : A.block? f.fn f.blk = some k) : k.insts[f.pos]? = some i := by
  unfold Module.code at h
  rw [hb] at h
  simp only [Option.map_some, Option.some.injEq] at h
  split at h
  · rename_i e; cases h; exact e
  · cases h

theorem code_block {x : Inst ⊕ Term} (h : A.code f = some x) : ∃ k, A.block? f.fn f.blk = some k := by
  unfold Module.code at h
  cases hb : A.block? f.fn f.blk with
  | none => rw [hb] at h; cases h
  | some k => exact ⟨k, rfl⟩

theorem slot_true {S : Secret} {i : Inst} {ns : List Note} {r : Region} (h : ∀ n ∈ ns, n.True F A g m) (hi : i.op = .slot) (hr : g.slots[g.pos]? = some r) :
    ∀ n ∈ over S A g.fn i g.pos ns, n.True F A (g.after i.res (some (.addr r.base))) m := by
  have kt : ∀ n ∈ ns.filter fun n => !(i.res.any n.uses), n.True F A (g.after i.res (some (.addr r.base))) m := fun n hn => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hn
    exact (h n h1).after (by simpa using h2) _
  intro n hn
  unfold over at hn
  rw [hi] at hn
  dsimp only at hn
  split at hn
  · rename_i d hd
    split at hn
    · rcases List.mem_cons.mp hn with rfl | hn
      · refine ⟨r, hr, ?_, fun o ho => by cases ho⟩
        rw [hd]
        simp [Frame.after, Env.set, Env.val]
      · exact kt n hn
    · exact kt n hn
  · exact kt n hn

theorem act_store_val {W : World} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} {v : Option Val}
    (h : act W.toFixed A.tab m fill .store ty tys as = .val v m') : v = none ∧
      m.reach (as.getD 0 (.int 0)).word (A.tab.types.lay (A.tab.types.pointee ((tys.getD 0 none).getD 0))).size true = none ∧
      m' = m.write (as.getD 0 (.int 0)).word (A.tab.types.store (A.tab.types.pointee ((tys.getD 0 none).getD 0)) (as.getD 1 (.int 0))) := by
  have h : storeAt A.tab.types m (as.getD 0 (.int 0)).word (A.tab.types.pointee ((tys.getD 0 none).getD 0)) (as.getD 1 (.int 0)) = .val v m' := h
  unfold storeAt at h
  split at h
  · cases h
  · rename_i hr; cases h; exact ⟨rfl, hr, rfl⟩

theorem over_calls {S : Secret} {i : Inst} {q : FnId} {p : Nat} {ns : List Note} (h1 : i.op ≠ .load) (h2 : i.op ≠ .store) (h3 : i.op ≠ .slot) (h4 : i.op.pure = false) :
    over S A q i p ns = foreign S i (ns.filter fun n => !(i.res.any n.uses)) := by
  unfold over
  dsimp only
  split
  · rename_i e; exact absurd e h3
  · rename_i e; exact absurd e h1
  · rename_i e; exact absurd e h2
  · rw [h4]; rfl

theorem far_true {S : Secret} (hS : S.Of A g.fn) {i : Inst} {ns : List Note} (hm : m.Ok) (hl : ∀ r ∈ hidden A g, r ∈ m.live) (h : ∀ n ∈ ns, n.True F A g m)
    (c : sealed A g.fn i = true → Calm (hidden A g) m m') : ∀ n ∈ foreign S i (ns.filter fun n => !(i.res.any n.uses)),
      n.True F A g m' ∧ i.res.any n.uses = false := by
  intro n hn
  refine ⟨foreign_true hS hm hl (fun n hn => h n (List.mem_filter.mp hn).1) c n hn, ?_⟩
  unfold foreign at hn
  split at hn
  · simpa using (List.mem_filter.mp hn).2
  · simpa using (List.mem_filter.mp (List.mem_filter.mp hn).1).2

theorem act_asks {W : World} {fill : Raw} {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}
    (h : ∀ v m', act W.toFixed A.tab m fill op ty tys as ≠ .val v m') (k : ∀ w, act W.toFixed A.tab m fill op ty tys as ≠ .wrong w)
    (l : ∀ q, act W.toFixed A.tab m fill op ty tys as ≠ .trap q) : op ≠ .load ∧ op ≠ .store ∧ op.pure = false := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have e : act W.toFixed A.tab m fill .load ty tys as = loadAt A.tab.types m fill (as.getD 0 (.int 0)).word (ty.getD 0) := rfl
    rw [e] at h k
    unfold loadAt at h k
    split at h
    · rename_i w hw; rw [hw] at k; exact k w rfl
    · exact h _ _ rfl
  · rintro rfl
    have e : act W.toFixed A.tab m fill .store ty tys as = storeAt A.tab.types m (as.getD 0 (.int 0)).word (A.tab.types.pointee ((tys.getD 0 none).getD 0)) (as.getD 1 (.int 0)) := rfl
    rw [e] at h k
    unfold storeAt at h k
    split at h
    · rename_i w hw; rw [hw] at k; exact k w rfl
    · exact h _ _ rfl
  · cases p : op.pure with
    | false => rfl
    | true =>
      rw [act_pure p] at h k l
      cases hg : got W.toFixed A.tab op ty tys as with
      | val v => rw [hg] at h; exact absurd rfl (h v m)
      | trap q => rw [hg] at l; exact absurd rfl (l q)
      | wrong w => rw [hg] at k; exact absurd rfl (k w)

theorem Note.True.give (h : n.True F A g m) {d : Dest} (u : meant d n = false) (v : Option Val) : n.True F A { g with env := give g.env d v } m := by
  have key : ∀ (r : Vid) (x : Val), n.uses r = false → n.True F A { g with env := g.env.insert r x } m := fun r x e =>
    h.after (d := some r) (by simpa using e) (some x) |>.env rfl rfl rfl fun _ _ => rfl
  cases d with
  | none => exact h
  | reg r => exact key r _ u
  | status r => exact key r _ u

theorem closed_calm (hm : m.Ok) {n0 : Mem} (o : Owns (slotsOf (f :: fs)) n0 m) {w : Frame} (hw : w ∈ fs) : Calm (hidden A w) m (m.close f.slots) := by
  have nd := o.once
  rw [slotsOf_cons, List.nodup_append] at nd
  have out : ∀ r ∈ hidden A w, r ∈ m.live ∧ r ∉ f.slots := fun r hr =>
    ⟨o.live (slots_of (List.mem_cons_of_mem _ hw) (hidden_slots hr)), fun h => nd.2.2 r h r (slots_of hw (hidden_slots hr)) rfl⟩
  refine ⟨fun r hr => Mem.close_live.mpr (out r hr), fun r hr x hx => ?_⟩
  rw [Mem.close_byte, ite_eq_right]
  rintro ⟨q, hq, h2⟩
  have := has_same hm (out r hr).1 (o.live (by rw [slotsOf_cons]; exact List.mem_append_left _ hq)) hx h2
  subst this
  exact (out q hr).2 hq

theorem inv_step {W : World} (ok : ∀ q, bookOk A q (bk q) = true) {s s' : State} {tr : List Event} (hm : s.mem.Ok)
    (fine : ∀ f, s.frames.head? = some f → f.Fine A) (un : ∀ f fs, s.frames = f :: fs → ∀ i, A.code f = some (.inl i) → i.op ≠ .slot →
      Blind W A s.mem i (Duo.inputs W.toFixed A f i) (under A f fs i)) (I : Inv W.toFixed A bk s) (st : Step W A s tr s') : Inv W.toFixed A bk s' := by
  obtain ⟨frames, m⟩ := s
  have hm : m.Ok := hm
  cases frames with
  | nil => cases st with
    | silent e => cases e
    | outside e _ => cases e
  | cons f fs =>
    obtain ⟨n0, o⟩ := I.own
    have o : Owns (slotsOf (f :: fs)) n0 m := o
    have live : ∀ w ∈ f :: fs, ∀ r ∈ hidden A w, r ∈ m.live := fun w hw r hr => o.live (slots_of hw (hidden_slots hr))
    have base := I.all f (List.mem_cons_self ..)
    cases code : A.code f with
    | none =>
      have e : ∀ c, step W.toFixed A c ⟨f :: fs, m⟩ = .fin (.wrong .stuck) := fun c => by
        unfold Module.code at code
        unfold step
        dsimp only
        cases hb : A.block? f.fn f.blk with
        | none => rfl
        | some b => rw [hb] at code; cases code
      cases st with
      | silent h => rw [e] at h; cases h
      | outside h _ => rw [e] at h; cases h
    | some x =>
      obtain ⟨k, hk⟩ := code_block code
      cases x with
      | inl i =>
        have hi := code_at code hk
        have next := notes_next (bk := bk f.fn) hk hi
        by_cases sl : i.op = .slot
        · have e : ∀ c, step W.toFixed A c ⟨f :: fs, m⟩ = stepInst W.toFixed A c f fs m i := fun c => step_inst code
          unfold stepInst at e
          simp only [sl, ite_true] at e
          cases hr : f.slots[f.pos]? with
          | none =>
            simp only [hr] at e
            cases st with
            | silent h => rw [e] at h; cases h
            | outside h _ => rw [e] at h; cases h
          | some r =>
            simp only [hr] at e
            cases st with
            | silent h =>
              rw [e] at h; cases h
              refine I.top hm rfl rfl (SameSlots.refl _) (fun w hw => Calm.refl (live w (List.mem_cons_of_mem _ hw))) ?_
              show ∀ n ∈ notesAt A (bk f.fn) f.fn f.blk (f.pos + 1), _
              rw [next]
              exact slot_true base sl hr
            | outside h _ => rw [e] at h; cases h
        · have blind := un f fs rfl i code sl
          have psl : ∀ p ∈ under A f fs i, p ∈ m.live := fun p hp => by
            unfold under at hp
            rcases List.mem_append.mp hp with hp | hp
            · obtain ⟨w, hw, hp⟩ := List.mem_flatMap.mp hp
              exact live w (List.mem_cons_of_mem _ hw) p hp
            · split at hp
              · exact live f (List.mem_cons_self ..) p hp
              · cases hp
          have below : ∀ w ∈ fs, ∀ r ∈ hidden A w, r ∈ under A f fs i := fun w hw r hr =>
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, hr⟩)
          have own : sealed A f.fn i = true → ∀ r ∈ hidden A f, r ∈ under A f fs i := fun h r hr => by
            refine List.mem_append_right _ ?_
            rw [ite_eq_left (show aloof A f i = true from h)]
            exact hr
          have code_step : ∀ c, step W.toFixed A c ⟨f :: fs, m⟩ = _ := fun c => step_act (F := W.toFixed) (c := c) (ss := fs) (n := m) code sl
          have nd : f.slots.Nodup := by
            have := o.once
            rw [slotsOf_cons, List.nodup_append] at this
            exact this.1
          cases st with
          | @silent c _ _ h =>
            rw [code_step] at h
            cases ha : act W.toFixed A.tab m c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) with
            | trap q => rw [ha] at h; cases h
            | wrong q => rw [ha] at h; cases h
            | ask q bs => rw [ha] at h; cases h
            | val v m' =>
              rw [ha] at h; cases h
              have C := Blind.calm blind hm psl ha
              refine I.top hm rfl rfl (SameSlots.of_live (act_live _ _ _ _ _ _ _ _ ha)) (fun w hw => C.sub (below w hw)) ?_
              show ∀ n ∈ notesAt A (bk f.fn) f.fn f.blk (f.pos + 1), _
              rw [next]
              have ff := fine f rfl
              refine over_true (secret_of A f.fn) hm nd (fun r hr => o.live (slots_of (List.mem_cons_self ..) hr)) base sl ff.typed (fun w hw => ff.bound k w hk ?_) (fun h => ?_)
                (fun h => ?_) fun h => C.sub (own h)
              · unfold Block.usesAt; rw [hi]; exact List.mem_flatMap.mpr ⟨_, hw, by simp [Opnd.uses]⟩
              · rcases h with h | h
                · rw [h] at ha; exact loadAt_val ha
                · rw [act_pure h] at ha
                  cases hg : got W.toFixed A.tab i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) <;> rw [hg] at ha <;> cases ha
                  rfl
              · rw [h] at ha
                exact act_store_val ha
            | call q bs sb =>
              rw [ha] at h
              have kind := act_asks (W := W) (A := A) (m := m) (fill := c.fill) (op := i.op) (ty := i.ty) (tys := i.tys) (as := i.args.map (opnd W.toFixed A.tab f.env))
                (fun _ _ e => by rw [ha] at e; cases e) (fun _ e => by rw [ha] at e; cases e) (fun _ e => by rw [ha] at e; cases e)
              unfold stepAct at h
              dsimp only at h
              split at h
              · cases h
              · split at h
                · cases h
                · rename_i x hx
                  split at h
                  · cases h
                  · split at h
                    · split at h
                      · rename_i fr m' hen
                        cases h
                        obtain ⟨b, _, _, h3, h4, h5⟩ := enter_go hen
                        obtain ⟨p1, p2, _⟩ := place_some h3
                        have calm : ∀ w ∈ f :: fs, Calm (hidden A w) m m' := fun w hw => by
                          rw [h5]
                          exact ⟨fun r hr => by rw [Mem.open_live]; exact List.mem_append_right _ (live w hw r hr), fun _ _ _ _ => rfl⟩
                        have wait : ∀ n ∈ notesAt A (bk f.fn) f.fn f.blk (f.pos + 1), n.True W.toFixed A f m' ∧ i.res.any n.uses = false := by
                          rw [next, over_calls kind.1 kind.2.1 sl kind.2.2]
                          exact far_true (secret_of A f.fn) hm (live f (List.mem_cons_self ..)) base fun _ => calm f (List.mem_cons_self ..)
                        refine ⟨⟨n0, ?_⟩, fun w hw => ?_, ?_, ?_⟩
                        · show Owns (fr.slots ++ slotsOf (f :: fs)) n0 m'
                          rw [h5]; exact o.push p1 p2
                        · rcases List.mem_cons.mp hw with rfl | hw
                          · intro n hn
                            have ok0 := ok w.fn
                            unfold bookOk bookOkOn at ok0
                            rw [Bool.and_eq_true, List.isEmpty_iff] at ok0
                            have e1 : w.blk = 0 := by rw [h4]
                            have e2 : w.pos = 0 := by rw [h4]
                            rw [e1, e2] at hn
                            unfold notesAt notesOn at hn
                            split at hn
                            · rw [ok0.1, List.take_zero] at hn; cases hn
                            · cases hn
                          · rcases List.mem_cons.mp hw with rfl | hw
                            · intro n hn; exact (wait n hn).1.after (d := none) rfl none
                            · intro n hn
                              exact (I.all w (List.mem_cons_of_mem _ hw) n hn).calm hm (live w (List.mem_cons_of_mem _ hw)) (calm w (List.mem_cons_of_mem _ hw))
                        · intro n hn
                          have u := (wait n hn).2
                          have e : fr.dest = dest i.res sb := by rw [h4]
                          rw [e]
                          unfold dest
                          split
                          · rfl
                          · rename_i r hr
                            rw [hr] at u
                            split <;> exact u
                        · exact I.link.swap rfl
                      · cases h
                      · cases h
                    · cases h
          | @outside c _ q bs kk r seen m' h out =>
            rw [code_step] at h
            have answered : ∀ (v : Option Val), Asks W A m c.fill i (i.args.map (opnd W.toFixed A.tab f.env)) q bs →
                Inv W.toFixed A bk ⟨f.after i.res v :: fs, m'⟩ := by
              intro v asks
              have kind := act_asks (W := W) (A := A) (m := m) (fill := c.fill) (op := i.op) (ty := i.ty) (tys := i.tys) (as := i.args.map (opnd W.toFixed A.tab f.env))
                (fun _ _ e => by rcases asks with k | ⟨_, _, _, k, _⟩ <;> rw [k] at e <;> cases e)
                (fun _ e => by rcases asks with k | ⟨_, _, _, k, _⟩ <;> rw [k] at e <;> cases e)
                (fun _ e => by rcases asks with k | ⟨_, _, _, k, _⟩ <;> rw [k] at e <;> cases e)
              have ss : SameSlots m m' := W.slots out
              have C : Calm (under A f fs i) m m' := by
                refine ⟨fun p hp => (ss p ?_).mpr (psl p hp), blind.outside c.fill _ _ asks r seen m' out⟩
                unfold under at hp
                rcases List.mem_append.mp hp with hp | hp
                · obtain ⟨w, hw, hp⟩ := List.mem_flatMap.mp hp
                  exact o.slot p (slots_of (List.mem_cons_of_mem _ hw) (hidden_slots hp))
                · split at hp
                  · exact o.slot p (slots_of (List.mem_cons_self ..) (hidden_slots hp))
                  · cases hp
              refine I.top hm rfl rfl ss (fun w hw => C.sub (below w hw)) ?_
              show ∀ n ∈ notesAt A (bk f.fn) f.fn f.blk (f.pos + 1), _
              rw [next, over_calls kind.1 kind.2.1 sl kind.2.2]
              intro n hn
              have z := far_true (secret_of A f.fn) hm (live f (List.mem_cons_self ..)) base (fun h => C.sub (own h)) n hn
              exact z.1.after z.2 _
            cases ha : act W.toFixed A.tab m c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) with
            | trap q => rw [ha] at h; cases h
            | wrong q => rw [ha] at h; cases h
            | val v m' => rw [ha] at h; cases h
            | call q bs sb =>
              rw [ha] at h
              unfold stepAct at h
              dsimp only at h
              split at h
              · cases h
              · split at h
                · cases h
                · rename_i x hx
                  split at h
                  · rename_i hb
                    cases h
                    exact answered _ (.inr ⟨_, _, _, ha, hx, hb, rfl⟩)
                  · split at h
                    · split at h <;> cases h
                    · cases h
            | ask q' bs' =>
              rw [ha] at h; cases h
              exact answered _ (.inl ha)
      | inr t =>
        have code_step : ∀ c, step W.toFixed A c ⟨f :: fs, m⟩ = stepTerm W.toFixed A f fs m t := fun c => step_term code
        have full : notesAt A (bk f.fn) f.fn f.blk f.pos = notesAt A (bk f.fn) f.fn f.blk k.insts.size ∧ k.term = t := by
          unfold Module.code at code
          rw [hk] at code
          simp only [Option.map_some, Option.some.injEq] at code
          split at code
          · cases code
          · rename_i e
            cases code
            refine ⟨?_, rfl⟩
            unfold notesAt notesOn
            rw [hk]
            dsimp only
            have := Array.getElem?_eq_none_iff.mp e
            rw [List.take_of_length_le (by simpa using this), List.take_of_length_le (by simp)]
        obtain ⟨full, rfl⟩ := full
        cases hp : k.term.pick W.toFixed A.tab f.env with
        | some u =>
          have jumps : ∀ c, step W.toFixed A c ⟨f :: fs, m⟩ = jump W.toFixed A f fs m u := fun c => (code_step c).trans (stepTerm_pick hp)
          cases hc : A.block? f.fn u.blk with
          | none =>
            cases st with
            | silent h => rw [jumps, jump_none hc] at h; cases h
            | outside h _ => rw [jumps, jump_none hc] at h; cases h
          | some c' =>
            cases st with
            | silent h =>
              rw [jumps, jump_some hc] at h; cases h
              refine I.top hm rfl rfl (SameSlots.refl _) (fun w hw => Calm.refl (live w (List.mem_cons_of_mem _ hw))) ?_
              intro n hn
              have hn : n ∈ notesAt A (bk f.fn) f.fn u.blk 0 := hn
              unfold notesAt notesOn at hn
              rw [hc] at hn
              dsimp only at hn
              rw [List.take_zero] at hn
              have hn : n ∈ (bk f.fn).getD u.blk [] := hn
              obtain ⟨e1, e2⟩ := bookOk_edge (ok f.fn) hk (aims_pick hp) hc n hn
              rw [full] at base
              exact carried_true e1 base e2
            | outside h _ => rw [jumps, jump_some hc] at h; cases h
        | none =>
          cases ht : k.term with
          | br u => rw [ht] at hp; cases hp
          | cbr _ _ _ => rw [ht] at hp; cases hp
          | switch _ _ _ => rw [ht] at hp; cases hp
          | unreachable =>
            rw [ht] at code_step
            cases st with
            | silent h => rw [code_step] at h; cases h
            | outside h _ => rw [code_step] at h; cases h
          | ret v =>
            rw [ht] at code_step
            cases fs with
            | nil => cases st with
              | silent h => rw [code_step] at h; cases h
              | outside h _ => rw [code_step] at h; cases h
            | cons g tl => cases st with
              | outside h _ => rw [code_step] at h; cases h
              | silent h =>
                rw [code_step] at h; cases h
                have C : ∀ w ∈ g :: tl, Calm (hidden A w) m (m.close f.slots) := fun w hw => closed_calm hm o hw
                refine ⟨⟨n0, ?_⟩, fun w hw => ?_, ?_⟩
                · show Owns (slotsOf ({ g with env := _ } :: tl)) n0 _
                  exact o.pop
                · rcases List.mem_cons.mp hw with rfl | hw
                  · intro n hn
                    have hn : n ∈ notesAt A (bk g.fn) g.fn g.blk g.pos := hn
                    have h1 := (I.all g (List.mem_cons_of_mem _ (List.mem_cons_self ..)) n hn).calm hm (live g (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                      (C g (List.mem_cons_self ..))
                    exact h1.give (I.link.1 n hn) _
                  · intro n hn
                    exact (I.all w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) n hn).calm hm
                      (live w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))) (C w (List.mem_cons_of_mem _ hw))
                · exact I.link.tail.swap rfl

def renames (ps : List Vid) (as : List Opnd) (n : Note) : List Note :=
  if ps.contains n.reg then [] else match n.val with
  | none => [n]
  | some o => ((ps.zip as).filterMap fun p => if p.2 == o then some { n with val := some (.val p.1) } else none) ++
    match o with | .val v => if ps.contains v then [] else [n] | _ => [n]

def spread (S : Secret) (A : Module) (q : FnId) (bs : Array Block) : Nat → Array (Option (List Note)) → List Bid → Array (Option (List Note))
  | 0, st, _ => st
  | _, st, [] => st
  | n + 1, st, b :: todo => match bs[b]?, (st[b]?).join with
    | some k, some ns =>
      let out := along S A q k.insts.toList ns
      let r := (aims k.term).foldl (fun (r : Array (Option (List Note)) × List Bid) t => match bs[t.blk]? with
        | some c =>
          let ps := c.params.map (·.1)
          match (r.1[t.blk]?).join with
          | none => (r.1.set! t.blk (some (out.flatMap (renames ps t.args))), t.blk :: r.2)
          | some old =>
            let left := old.filter (carried ps t.args out)
            if left.length == old.length then r else (r.1.set! t.blk (some left), if r.2.contains t.blk then r.2 else t.blk :: r.2)
        | none => r) (st, todo)
      spread S A q bs n r.1 r.2
    | _, _ => spread S A q bs n st todo

def bookOn (S : Secret) (A : Module) (q : FnId) : Book :=
  if S.priv.isEmpty then [] else match A.body? q with
  | some bs =>
    let b := ((spread S A q bs (bs.size * 16) ((Array.replicate bs.size none).set! 0 (some [])) [0]).map (·.getD [])).toList
    if bookOkOn S A q b then b else []
  | none => []

def bookOf (A : Module) (q : FnId) : Book := bookOn (secret A q) A q

theorem bookOk_nil (S : Secret) (A : Module) (q : FnId) : bookOkOn S A q [] = true := by
  unfold bookOkOn
  simp only [List.getD_nil, List.isEmpty_nil, Bool.true_and, Bool.true_or]
  split
  · refine List.all_eq_true.mpr fun b _ => ?_
    split
    · refine List.all_eq_true.mpr fun t _ => ?_
      split <;> rfl
    · rfl
  · rfl

theorem bookOf_ok (A : Module) (q : FnId) : bookOk A q (bookOf A q) = true := by
  unfold bookOk bookOf bookOn
  split
  · exact bookOk_nil ..
  · split
    · dsimp only
      split
      · assumption
      · exact bookOk_nil ..
    · exact bookOk_nil ..

def Noted (W : World) (A : Module) (s : State) : Prop := ∀ g ∈ s.frames, (∀ r ∈ hidden A g, r ∈ s.mem.live) ∧ ∀ n ∈ notesAt A (bookOf A g.fn) g.fn g.blk g.pos, n.True W.toFixed A g s.mem

theorem noted_from {W : World} {Z : Starts} (hA : Fine W A) (un : Unseen Z W A) {s : State} (r : Elide.From (Elide.atDoor Z A) W A s) : Noted W A s := by
  suffices h : Inv W.toFixed A (bookOf A) s by
    obtain ⟨n0, o⟩ := h.own
    exact fun g hg => ⟨fun r hr => o.live (slots_of hg (hidden_slots hr)), h.all g hg⟩
  obtain ⟨f, as, m, c, t, tr, z, a, b, d, r⟩ := r
  have first : Elide.From (Elide.atDoor Z A) W A t := ⟨f, as, m, c, t, [], z, a, b, d, .here _⟩
  have base : Inv W.toFixed A (bookOf A) t := by
    unfold start at d
    split at d
    · rename_i fr m' hen
      cases d
      obtain ⟨b, _, _, h3, h4, h5⟩ := enter_go hen
      obtain ⟨p1, p2, _⟩ := place_some h3
      refine ⟨⟨m, ?_⟩, fun g hg n hn => ?_, trivial⟩
      · show Owns (slotsOf [fr]) m m'
        rw [slotsOf_cons, h5]
        simpa [slotsOf] using Owns.start p1 p2
      · rw [List.mem_singleton] at hg
        subst hg
        have ok0 := bookOf_ok A g.fn
        unfold bookOk bookOkOn at ok0
        rw [Bool.and_eq_true, List.isEmpty_iff] at ok0
        have e1 : g.blk = 0 := by rw [h4]
        have e2 : g.pos = 0 := by rw [h4]
        rw [e1, e2] at hn
        unfold notesAt notesOn at hn
        split at hn
        · rw [ok0.1, List.take_zero] at hn; cases hn
        · cases hn
    · cases d
  clear z a b d
  induction r with
  | here => exact base
  | more st _ ih =>
    have k := hA.at first.reached
    exact ih (first.step st) (inv_step (bookOf_ok A) k.1 k.2 (fun f fs h i hi ns => un _ first f fs h i hi ns _ under_beneath) base st)

end Ir.Opt.Load
