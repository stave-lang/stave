import IrGate.Worded
import IrMem.WordSound
set_option autoImplicit false

namespace Ir.Gate.Worded

open Ir.Opt.Word (inWord Off Aside Beside Blind Stands Shy Ready Given Watched held chain valOf)
open Ir.Opt.Slot (snug snugAt snug_all narrow next_add at_congr)

variable {w : Word}

theorem hits_miss {a : Word} {n : Nat} (h : hits w a n = false) {j : Nat} (hj : j < n) : ¬ inWord w (a + BitVec.ofNat 64 j) := by
  rintro ⟨i, hi, e⟩
  simp only [hits, List.any_eq_false, List.mem_range, decide_eq_true_eq] at h
  refine h i hi ?_
  rw [← e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj

theorem write_alike {x : Word} (cs : Cells) : ∀ {m m' : Mem} (a : Word), m.byte x = m'.byte x → (m.write a cs).byte x = (m'.write a cs).byte x := by
  induction cs with
  | nil => exact fun _ h => h
  | cons c cs ih => exact fun a h => ih (a + 1) (by rw [Mem.poke_byte, Mem.poke_byte, h])

theorem write_far {x : Word} (cs : Cells) : ∀ (m : Mem) (a : Word), (∀ j < cs.length, a + BitVec.ofNat 64 j ≠ x) → (m.write a cs).byte x = m.byte x := by
  induction cs with
  | nil => exact fun _ _ _ => rfl
  | cons c cs ih =>
    intro m a h
    refine (ih (m.poke a c) (a + 1) fun j hj => ?_).trans ?_
    · rw [next_add]; exact h (j + 1) (by simpa using hj)
    · rw [Mem.poke_byte, ite_eq_right]
      have := h 0 (by simp)
      rwa [show a + BitVec.ofNat 64 0 = a by simp] at this

theorem held_far {m : Mem} {a : Word} {cs : Cells} (h : ∀ j < cs.length, ¬ inWord w (a + BitVec.ofNat 64 j)) : held w (m.write a cs) = held w m :=
  List.map_congr_left fun i hi => write_far cs m a fun j hj e => h j hj ⟨i, List.mem_range.mp hi, e⟩

theorem Aside.write {n n' : Mem} (h : Aside w n n') (a : Word) (cs : Cells) : Aside w (n.write a cs) (n'.write a cs) :=
  ⟨fun x no => write_alike cs a (h.bytes x no), by rw [Mem.write_live, Mem.write_live, h.live], by rw [Opt.Word.write_thread, Opt.Word.write_thread, h.thread]⟩

theorem reach_same {n n' : Mem} (h : n.live = n'.live) (a : Word) (k : Nat) (b : Bool) : n'.reach a k b = n.reach a k b := by unfold Mem.reach; rw [h]

inductive Alike (w : Word) (n n' : Mem) : Act → Act → Prop
  | val {v : Option Val} {m m' : Mem} : Aside w m m' → held w m = held w n → held w m' = held w n' → Alike w n n' (.val v m) (.val v m')
  | same (a : Act) : (∀ v m, a ≠ .val v m) → Alike w n n' a a

theorem Alike.ite {n n' : Mem} {p : Prop} [Decidable p] {a b c d : Act} (h : Alike w n n' a c) (k : Alike w n n' b d) :
    Alike w n n' (if p then a else b) (if p then c else d) := by split <;> assumption

section
variable {n n' m m' : Mem} {T : Types}

theorem load_alike (S : ∀ t, snugAt T t = true) (h : Aside w n n') (fill : Raw) (a : Word) (t : Ty) (k : hits w a (T.lay t).size = false) :
    Alike w n n' (loadAt T n fill a t) (loadAt T n' fill a t) := by
  unfold loadAt
  rw [reach_same h.live]
  cases n.reach a (T.lay t).size false with
  | some x => exact .same _ fun _ _ e => by cases e
  | none =>
    dsimp only
    rw [narrow S t (n.raw a fill) (n'.raw a fill) fun i hi => by unfold Mem.raw; rw [h.bytes _ (hits_miss k hi)]]
    exact .val h rfl rfl

theorem store_alike (h : Aside w n n') (a : Word) (t : Ty) (v : Val) (k : hits w a (T.lay t).size = false) :
    Alike w n n' (storeAt T n a t v) (storeAt T n' a t v) := by
  unfold storeAt
  rw [reach_same h.live]
  have far : ∀ j < (T.store t v).length, ¬ inWord w (a + BitVec.ofNat 64 j) := fun j hj => hits_miss k (by rwa [store_length] at hj)
  cases n.reach a (T.lay t).size true with
  | some x => exact .same _ fun _ _ e => by cases e
  | none => exact .val (Aside.write h _ _) (held_far far) (held_far far)

theorem loadLanes_alike (h : Aside w n n') (fill : Raw) (k : Nat) : ∀ (l : List (Option Word)) (j : Nat), (∀ a, some a ∈ l → hits w a k = false) →
    loadLanes n fill k j l = loadLanes n' fill k j l
  | [], _, _ => rfl
  | none :: l, j, q => by simp only [loadLanes, loadLanes_alike h fill k l (j + 1) fun a ha => q a (List.mem_cons_of_mem _ ha)]
  | some a :: l, j, q => by
    simp only [loadLanes, reach_same h.live, loadLanes_alike h fill k l (j + 1) fun a ha => q a (List.mem_cons_of_mem _ ha)]
    rw [at_congr (r := n.raw a fun i => fill (j * k + i)) (s := n'.raw a fun i => fill (j * k + i)) (o := 0) (k := k) fun i hi => by
      rw [Nat.zero_add]; unfold Mem.raw; rw [h.bytes _ (hits_miss (q a List.mem_cons_self) hi)]]

theorem storeLanes_alike (k : Nat) : ∀ (l : List (Option Word × List UInt8)) {m m' : Mem}, Aside w m m' → (∀ p ∈ l, ∀ a, p.1 = some a → hits w a k = false) →
    (∃ e, storeLanes m k l = .error e ∧ storeLanes m' k l = .error e) ∨
      ∃ x x', storeLanes m k l = .ok x ∧ storeLanes m' k l = .ok x' ∧ Aside w x x' ∧ held w x = held w m ∧ held w x' = held w m'
  | [], m, m', h, _ => .inr ⟨m, m', rfl, rfl, h, rfl, rfl⟩
  | (none, _) :: l, _, _, h, q => by simpa only [storeLanes] using storeLanes_alike k l h fun p hp => q p (List.mem_cons_of_mem _ hp)
  | (some a, bs) :: l, m, m', h, q => by
    simp only [storeLanes, reach_same h.live]
    cases m.reach a k true with
    | some e => exact .inl ⟨e, rfl, rfl⟩
    | none =>
      have far : ∀ j < (fit k (cells bs)).length, ¬ inWord w (a + BitVec.ofNat 64 j) := fun j hj => hits_miss (q _ List.mem_cons_self a rfl) (by rwa [fit_length] at hj)
      rcases storeLanes_alike k l (Aside.write h a (fit k (cells bs))) fun p hp => q p (List.mem_cons_of_mem _ hp) with ⟨e, h1, h2⟩ | ⟨x, x', h1, h2, h3, h4, h5⟩
      · exact .inl ⟨e, h1, h2⟩
      · exact .inr ⟨x, x', h1, h2, h3, h4.trans (held_far far), h5.trans (held_far far)⟩

theorem lanes_alike (F : Fixed) (op : Op) (t : Ty) (ks : List Key) (as : List Val) (h : Aside w n n') :
    Alike w n n' (F.lanes T op t ks as n) (F.lanes T op t ks as n') := by
  unfold Fixed.lanes
  dsimp only
  generalize (if op.mayTrap = true then F.trap op (T.key t :: ks.map Key.plain) as else none) = q
  cases q with
  | none => exact .val h rfl rfl
  | some k => exact .same _ fun _ _ e => by cases e

end

theorem act_alike (F : Fixed) (B : Tables) (S : ∀ t, snugAt B.types t = true) {n n' : Mem} (h : Aside w n n') (fill : Raw) (op : Op)
    (ty : Option Ty) (tys : List (Option Ty)) (as : List Val) (k : ∀ p ∈ touched B n.thread op ty tys as, hits w p.1 p.2 = false) :
    Alike w n n' (act F B n fill op ty tys as) (act F B n' fill op ty tys as) := by
  unfold act
  dsimp only
  split
  · exact lanes_alike _ _ _ _ _ h
  · rename_i hg
    clear hg
    cases op
    case load =>
      have q := k ((as.getD 0 (.int 0)).word, (B.types.lay (ty.getD 0)).size) List.mem_cons_self
      exact load_alike S h fill _ _ q
    case store =>
      have q := k ((as.getD 0 (.int 0)).word, (B.types.lay (B.types.pointee ((tys.getD 0 none).getD 0))).size) List.mem_cons_self
      exact store_alike h _ _ _ q
    case storeStream =>
      have q := k ((as.getD 0 (.int 0)).word, (B.types.lay (B.types.pointee ((tys.getD 0 none).getD 0))).size) List.mem_cons_self
      exact store_alike h _ _ _ q
    case threadBlock =>
      dsimp only
      rw [← h.thread]
      cases e : B.selfThread with
      | false => exact .val h rfl rfl
      | true => exact load_alike S h _ _ _ (k (n.thread, (B.types.lay (ty.getD 0)).size) (by simp only [touched, e, ite_true, List.mem_cons_self]))
    case setThreadBlock => exact .val ⟨h.bytes, h.live, rfl⟩ rfl rfl
    case vecMem v =>
      dsimp only
      unfold vecMem
      simp only [touched] at k
      cases e : vecPlan B.types v ty tys as with
      | none => exact .same _ fun _ _ e => by cases e
      | some p =>
        rw [e] at k
        have q : ∀ a, some a ∈ p.at_ → hits w a p.lane = false := fun a ha => k (a, p.lane) (List.mem_filterMap.mpr ⟨some a, ha, rfl⟩)
        refine .ite ?_ ?_
        · unfold runLoad
          rw [loadLanes_alike h fill p.lane p.at_ 0 q]
          cases loadLanes n' fill p.lane 0 p.at_ with
          | ok bs => exact .val h rfl rfl
          | error e => exact .same _ fun _ _ e => by cases e
        · unfold runStore
          rcases storeLanes_alike p.lane (p.at_.zipIdx.map fun x => (x.1, (as.getD 2 (.int 0)).lane p.lane x.2)) h (fun x hx a ha => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact q a (ha ▸ List.fst_mem_of_mem_zipIdx hy)) with ⟨e, h1, h2⟩ | ⟨x, x', h1, h2, h3, h4, h5⟩
          · rw [h1, h2]; exact .same _ fun _ _ e => by cases e
          · rw [h1, h2]; exact .val h3 h4 h5
    case copyBytes =>
      simp only [touched] at k
      dsimp only
      rw [reach_same h.live, reach_same h.live]
      cases n.reach (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat false with
      | some x => exact .same _ fun _ _ e => by cases e
      | none =>
        cases n.reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
        | some x => exact .same _ fun _ _ e => by cases e
        | none =>
          refine .ite (.same _ fun _ _ e => by cases e) ?_
          rw [show n'.cells (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat = n.cells (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat
            from List.map_congr_left fun i hi => (h.bytes _ (hits_miss (k _ (List.mem_cons_of_mem _ List.mem_cons_self)) (List.mem_range.mp hi))).symm]
          have far : ∀ j < (n.cells (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat).length, ¬ inWord w ((as.getD 0 (.int 0)).word + BitVec.ofNat 64 j) :=
            fun j hj => hits_miss (k _ List.mem_cons_self) (by simpa [Mem.cells] using hj)
          exact .val (Aside.write h _ _) (held_far far) (held_far far)
    case fillBytes =>
      simp only [touched] at k
      dsimp only
      rw [reach_same h.live]
      cases n.reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
      | some x => exact .same _ fun _ _ e => by cases e
      | none =>
        have far : ∀ j < (List.replicate (as.getD 2 (.int 0)).toInt.toNat (some (UInt8.ofNat (as.getD 1 (.int 0)).toInt.toNat))).length,
            ¬ inWord w ((as.getD 0 (.int 0)).word + BitVec.ofNat 64 j) := fun j hj => hits_miss (k _ List.mem_cons_self) (by simpa using hj)
        exact .val (Aside.write h _ _) (held_far far) (held_far far)
    all_goals
      dsimp only
      repeat' split
      all_goals first | exact .val h rfl rfl | exact .same _ fun _ _ e => by cases e

theorem close_aside {n n' : Mem} (h : Aside w n n') (rs : List Region) : Aside w (n.close rs) (n'.close rs) := by
  refine ⟨fun x no => ?_, by simp only [Mem.close, h.live], h.thread⟩
  rw [Mem.close_byte, Mem.close_byte, h.bytes x no]

theorem held_close {n : Mem} {rs : List Region} (h : ∀ r ∈ rs, hits w r.base r.size = false) : held w (n.close rs) = held w n := by
  unfold held Mem.cells
  refine List.map_congr_left fun i hi => ?_
  rw [Mem.close_byte, ite_eq_right]
  rintro ⟨r, hr, k⟩
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at k
  refine hits_miss (h r hr) (j := (w + BitVec.ofNat 64 i).toNat - r.base.toNat) (by omega) ⟨i, List.mem_range.mp hi, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (w + BitVec.ofNat 64 i).isLt
  omega

theorem opnd_only (F : Fixed) (P : Opt.Word.Plan) (T : Tables) (e : Env) (o : Opnd) : opnd (F.only P) T e o = opnd F T e o := by cases o <;> rfl

theorem act_only (F : Fixed) (P : Opt.Word.Plan) (B : Tables) (m : Mem) (fill : Raw) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Val)
    (h : isIndirect op = false) : act (F.only P) B m fill op ty tys as = act F B m fill op ty tys as := by
  cases op <;> first | rfl | cases h

theorem act_open (F : Fixed) (P : Opt.Word.Plan) (B : Tables) (m : Mem) (fill : Raw) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Val)
    (h : ∀ q bs st, act F B m (fun _ => 0) op ty tys as = .call q bs st → isIndirect op = true → P.isOpen q = true) :
    act (F.only P) B m fill op ty tys as = act F B m fill op ty tys as := by
  cases i : isIndirect op with
  | false => exact act_only _ _ _ _ _ _ _ _ _ i
  | true =>
    have plain : ∀ F' : Fixed, act F' B m fill op ty tys as = act F' B m (fun _ => 0) op ty tys as := fun F' => by cases op <;> first | rfl | cases i
    rw [plain, plain]
    have at_ : ∀ a, (F.only P).fnAt a = (F.fnAt a).filter P.isOpen := fun _ => rfl
    cases op <;> try cases i
    · rw [act_callInd] at h ⊢
      rw [act_callInd]
      generalize as.getD 0 (.int 0) = v at h ⊢
      cases v <;> try rfl
      rename_i f e
      dsimp only at h ⊢
      rw [at_]
      cases k : F.fnAt f with
      | none => rfl
      | some g =>
        rw [k] at h
        rw [Option.filter_some, ite_eq_left (h _ _ _ rfl rfl)]
    · rw [act_callOnStack] at h ⊢
      rw [act_callOnStack]
      rw [show (F.only P).table = F.table from rfl]
      split
      · rfl
      · rename_i no
        rw [ite_eq_right no] at h
        rw [at_]
        cases k : F.fnAt (as.getD 0 (.int 0)).word with
        | none => rfl
        | some g =>
          rw [k] at h
          rw [Option.filter_some, ite_eq_left (h _ _ _ rfl rfl)]

theorem step_alike (F : Fixed) (A : Module) (S : ∀ t, snugAt A.tab.types t = true) (f : Frame) (fs : List Frame) {n n' : Mem} (h : Aside w n n') (c : Choice)
    (inst : ∀ i, A.code f = some (.inl i) → ∀ p ∈ touched A.tab n.thread i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)), hits w p.1 p.2 = false)
    (term : ∀ o, A.code f = some (.inr (.ret o)) → ∀ r ∈ f.slots, hits w r.base r.size = false) :
    Beside w n n' (step F A c ⟨f :: fs, n⟩) (step F A c ⟨f :: fs, n'⟩) := by
  cases code : A.code f with
  | none => rw [Opt.Word.step_lost code, Opt.Word.step_lost code]; exact .wrong
  | some x =>
    cases x with
    | inl i =>
      by_cases hs : i.op = .slot
      · unfold Module.code at code
        obtain ⟨b, h1, h2⟩ := Option.map_eq_some_iff.mp code
        split at h2
        · rename_i hi
          cases h2
          unfold step
          simp only [h1, hi]
          unfold stepInst
          rw [ite_eq_left hs, ite_eq_left hs]
          cases f.slots[f.pos]? with
          | some r => exact .next h rfl rfl
          | none => exact .wrong
        · cases h2
      · rw [step_act code hs, step_act code hs]
        have k := act_alike F A.tab S h c.fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) (inst i code)
        generalize act F A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = a at k
        generalize act F A.tab n' c.fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = b at k
        cases k with
        | val k1 k2 k3 => exact .next k1 k2 k3
        | same _ no =>
          cases a with
          | val v m => exact absurd rfl (no v m)
          | trap k => exact .trap h
          | wrong x => exact .wrong
          | ask o as => exact .ask
          | call g as st =>
            unfold stepAct
            dsimp only
            split
            · exact .trap h
            · cases A.fn? g with
              | none => exact .wrong
              | some x =>
                dsimp only
                cases x.body with
                | none => exact .ask
                | some bs =>
                  dsimp only
                  split
                  · unfold enter
                    rw [← h.live]
                    cases A.block? g 0 with
                    | none => exact .wrong
                    | some b =>
                      dsimp only
                      by_cases hl : as.length < b.params.length
                      · rw [ite_eq_left hl, ite_eq_left hl]; exact .wrong
                      · rw [ite_eq_right hl, ite_eq_right hl]
                        cases place (slotLays A.tab.types b) c.slots n.live with
                        | none => exact .none
                        | some rs => exact .next ⟨h.bytes, by simp only [Mem.open, h.live], h.thread⟩ rfl rfl
                  · exact .wrong
    | inr e =>
      rw [step_term code, step_term code]
      have go : ∀ t, Beside w n n' (jump F A f fs n t) (jump F A f fs n' t) := fun t => by
        unfold jump
        cases A.block? f.fn t.blk with
        | none => exact .wrong
        | some b => exact .next h rfl rfl
      cases e with
      | br t => exact go t
      | cbr c' t u => exact go _
      | switch c' cs d => exact go _
      | unreachable => exact .wrong
      | ret o =>
        have far := term o code
        unfold stepTerm
        dsimp only
        cases fs with
        | nil => exact .ret (close_aside h _)
        | cons g tl => exact .next (close_aside h _) (held_close far) (held_close far)

theorem seated_act {F : Fixed} {T : Tables} (S : ∀ t, snugAt T.types t = true) {m m' : Mem} {ty : Option Ty} (q : seated T w m (ty.getD 0) = true) (h : Aside w m m')
    (fill : Raw) (tys : List (Option Ty)) : act F T m' fill .threadBlock ty tys [] = .val (some (seat T m (ty.getD 0))) m' := by
  unfold act
  dsimp only
  rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])]
  unfold seated at q
  unfold seat
  cases e : T.selfThread with
  | false => rw [ite_eq_right (by simp), ite_eq_right (by simp), h.thread]
  | true =>
    simp only [e, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', List.all_eq_true, List.mem_range] at q
    obtain ⟨⟨q1, q2⟩, q3⟩ := q
    rw [ite_eq_left rfl, ite_eq_left rfl]
    unfold loadAt
    rw [← h.thread, reach_same h.live, q1]
    dsimp only
    rw [narrow S (ty.getD 0) (m'.raw m.thread fill) (m.raw m.thread fun _ => 0) fun i hi => by
      unfold Mem.raw
      rw [← h.bytes _ (hits_miss q2 hi)]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (q3 i hi)
      rw [hb]; rfl]

def Agree (x : Vid) (e e' : Env) : Prop := ∀ v, v ≠ x → e.val v = e'.val v

theorem Agree.set {x : Vid} {e e' : Env} (h : Agree x e e') (d : Option Vid) (r : Val) : Agree x (e.set d (some r)) (e'.set d (some r)) := by
  cases d with
  | none => exact h
  | some d =>
    intro v hv
    simp only [Env.set, Env.val]
    rw [Std.TreeMap.getD_insert, Std.TreeMap.getD_insert]
    split
    · rfl
    · exact h v hv

theorem chain_agree {F : Fixed} {T : Tables} {x : Vid} : ∀ (is : List Inst) {e e' : Env}, (∀ i ∈ is, ∀ a ∈ i.args, a ≠ .val x) → Agree x e e' → Agree x (chain F T is e) (chain F T is e')
  | [], _, _, _, h => h
  | i :: is, e, e', q, h => by
    rw [chain, chain]
    have : i.args.map (opnd F T e) = i.args.map (opnd F T e') := List.map_congr_left fun a ha => by
      cases a with
      | val v => exact h v fun k => q i List.mem_cons_self _ ha (by rw [k])
      | _ => rfl
    rw [this]
    exact chain_agree is (fun j hj => q j (List.mem_cons_of_mem _ hj)) (h.set _ _)

theorem addr_agree {F : Fixed} {T : Tables} {sh : Opt.Word.Shape} (h : lone sh = true) (v k k' : Val) : sh.addr F T v k = sh.addr F T v k' := by
  simp only [lone, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
  unfold Opt.Word.Shape.addr Opt.Word.Shape.env
  refine congrArg Val.word (chain_agree sh.mids h.2 (Agree.set (fun u hu => ?_) _ _) _ h.1)
  simp only [Opt.Word.Shape.enter, bind, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Env.val]
  rw [Std.TreeMap.getD_insert, Std.TreeMap.getD_insert, ite_eq_right, ite_eq_right] <;>
    exact fun e => hu (Nat.compare_eq_eq.mp e).symm

theorem stands_sound {F : Fixed} {T : Tables} (S : ∀ t, snugAt T.types t = true) {sh : Opt.Word.Shape} (u : lone sh = true) {m : Mem} (h : standsAt F T sh w m = true) :
    Stands F T sh w m := by
  simp only [standsAt, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨seat T m (sh.first.ty.getD 0), fun n' a => ⟨by rw [reach_same a.live, h1], fun fill => seated_act S h2 a fill _, fun k => (addr_agree u _ _ _).trans h3⟩⟩

theorem shows_sound {F : Fixed} {T : Tables} (S : ∀ t, snugAt T.types t = true) {gt : Opt.Word.Getter} {m : Mem} (h : showsAt F T gt w m = true) : Opt.Word.Shows F T gt w m := by
  simp only [showsAt, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨seat T m (gt.first.ty.getD 0), h1, fun fill => seated_act S h2 (.refl w m) fill _, h3⟩

theorem off_reach {n m : Mem} (h : Off w n m) {a : Word} {k : Nat} {b : Bool} (hn : n.reach a k b = none) : m.reach a k b = none := by
  unfold Mem.reach at hn ⊢
  split
  · rfl
  · rename_i hk
    rw [ite_eq_right hk] at hn
    split at hn
    · rename_i hr
      obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hr
      rw [ite_eq_left (List.any_eq_true.mpr ⟨r, h.live r hr, hp⟩)]
    · split at hn <;> cases hn

theorem write_grows {x : Word} : ∀ (cs ds : Cells) {n m : Mem} (a : Word), cs.length = ds.length → (∀ (j : Nat) (b : UInt8), cs[j]? = some (some b) → ds[j]? = some (some b)) →
    (∀ b, n.byte x = some b → m.byte x = some b) → ∀ b, (n.write a cs).byte x = some b → (m.write a ds).byte x = some b
  | [], [], _, _, _, _, _, h => h
  | c :: cs, d :: ds, n, m, a, hl, k, h => by
    refine write_grows cs ds (a + 1) (by simpa using hl) (fun j b e => by simpa using k (j + 1) b (by simpa using e)) fun b e => ?_
    rw [Mem.poke_byte] at e ⊢
    split at e
    · rename_i ha; rw [ite_eq_left ha]; exact Option.some.inj (k 0 b (by rw [e]; rfl))
    · rename_i ha; rw [ite_eq_right ha]; exact h b e

theorem off_write {n m : Mem} (h : Off w n m) (a : Word) {cs ds : Cells} (hl : cs.length = ds.length) (k : ∀ (j : Nat) (b : UInt8), cs[j]? = some (some b) → ds[j]? = some (some b)) :
    Off w (n.write a cs) (m.write a ds) :=
  ⟨fun x b no e => write_grows cs ds a hl k (fun b => h.bytes x b no) b e, by rw [Mem.write_live, Mem.write_live]; exact h.live, by rw [Opt.Word.write_thread, Opt.Word.write_thread, h.thread]⟩

structure Kin (w : Word) (n m n' m' : Mem) : Prop where
  off : Off w n' m'
  left : held w n' = held w n
  right : held w m' = held w m

theorem span_miss {a : Word} {k : Nat} (h : hits w a k = false) {i : Nat} (hi : i < 4) : ¬ (range a k).has (w + BitVec.ofNat 64 i).toNat = true := by
  intro e
  have e : a.toNat ≤ (w + BitVec.ofNat 64 i).toNat ∧ (w + BitVec.ofNat 64 i).toNat < a.toNat + k := (Span.has_iff _ _).mp e
  refine hits_miss h (j := (w + BitVec.ofNat 64 i).toNat - a.toNat) (by omega) ⟨i, hi, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (w + BitVec.ofNat 64 i).isLt
  omega

def Reaches (w a : Word) (n : Nat) : Prop := ∀ j < n, ¬ inWord w (a + BitVec.ofNat 64 j)

def Far (w : Word) : Do → Prop
  | .put a bs => Reaches w a bs.length
  | .map a n | .unmap a n => hits w a n = false
  | .copy a b n => Reaches w a n ∧ Reaches w b n
  | .thread _ => True

theorem run_kin {n m : Mem} (h : Off w n m) (d : Do) (f : Far w d) : Kin w n m (d.run n) (d.run m) := by
  cases d with
  | put a bs =>
    simp only [Do.run]
    have len : ∀ (p : Prop) [Decidable p], (if p then cells bs else List.replicate bs.length none).length = bs.length := fun p _ => by split <;> simp [cells]
    refine ⟨off_write h a (by rw [len, len]) fun j b e => ?_, held_far (by rw [len]; exact f), held_far (by rw [len]; exact f)⟩
    split at e
    · rename_i hn; rw [ite_eq_left (off_reach h hn)]; exact e
    · rw [List.getElem?_replicate] at e; split at e <;> cases e
  | copy a b k =>
    simp only [Do.run]
    have len : ∀ (p : Prop) [Decidable p] (x : Mem), (if p then x.cells b k else List.replicate k none).length = k := fun p _ x => by split <;> simp [Mem.cells]
    refine ⟨off_write h a (by rw [len, len]) fun j c e => ?_, held_far (by rw [len]; exact f.1), held_far (by rw [len]; exact f.1)⟩
    split at e
    · rename_i hn
      rw [ite_eq_left (off_reach h hn)]
      unfold Mem.cells at e ⊢
      rw [List.getElem?_map] at e ⊢
      cases hj : (List.range k)[j]? with
      | none => rw [hj] at e; cases e
      | some i =>
        rw [hj] at e
        have hi : i < k := List.mem_range.mp (List.mem_of_getElem? hj)
        exact congrArg some (h.bytes _ _ (f.2 i hi) (Option.some.inj e))
    · rw [List.getElem?_replicate] at e; split at e <;> cases e
  | map a k =>
    refine ⟨⟨fun x b no e => ?_, fun r hr => ?_, h.thread⟩, ?_, ?_⟩
    · simp only [Do.run, Mem.byte, Bytes.getElem?_clear] at e ⊢
      split at e
      · rename_i hs; rw [ite_eq_left hs]; exact e
      · rename_i hs; rw [ite_eq_right hs]; exact h.bytes x b no e
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.live r hr)
    all_goals
      unfold held Mem.cells
      refine List.map_congr_left fun i hi => ?_
      simp only [Do.run, Mem.byte, Bytes.getElem?_clear]
      rw [ite_eq_right (span_miss f (List.mem_range.mp hi))]
  | unmap a k =>
    refine ⟨⟨fun x b no e => ?_, fun r hr => ?_, h.thread⟩, ?_, ?_⟩
    · simp only [Do.run, Mem.byte, Bytes.getElem?_cut] at e ⊢
      split at e
      · cases e
      · rename_i hs; rw [ite_eq_right hs]; exact h.bytes x b no e
    · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      exact List.mem_flatMap.mpr ⟨q, h.live q hq, hr⟩
    all_goals
      unfold held Mem.cells
      refine List.map_congr_left fun i hi => ?_
      simp only [Do.run, Mem.byte, Bytes.getElem?_cut]
      rw [ite_eq_right (span_miss f (List.mem_range.mp hi))]
  | thread a => exact ⟨⟨h.bytes, h.live, rfl⟩, rfl, rfl⟩

theorem off_fits {n m : Mem} (h : Off w n m) {d : Do} (hm : d.fits m = true) : d.fits n = true := by
  cases d with
  | map a k =>
    simp only [Do.fits, Bool.and_eq_true, List.all_eq_true] at hm ⊢
    exact ⟨hm.1, fun r hr => hm.2 r (h.live r hr)⟩
  | _ => rfl

theorem all_kin : ∀ {ds : List Do} {n m m' : Mem}, Off w n m → (∀ d ∈ ds, Far w d) → Do.all m ds = some m' → ∃ n', Do.all n ds = some n' ∧ Kin w n m n' m'
  | [], n, m, m', h, _, e => by cases e; exact ⟨n, rfl, h, rfl, rfl⟩
  | d :: ds, n, m, m', h, f, e => by
    simp only [Do.all] at e ⊢
    split at e
    · rename_i hf
      rw [ite_eq_left (off_fits h hf)]
      have k := run_kin h d (f d List.mem_cons_self)
      obtain ⟨n', h1, h2⟩ := all_kin k.off (fun d hd => f d (List.mem_cons_of_mem _ hd)) e
      exact ⟨n', h1, h2.off, h2.left.trans k.left, h2.right.trans k.right⟩
    · cases e

theorem holds_off {n m : Mem} (h : Off w n m) {c : Word × List UInt8} (f : Reaches w c.1 c.2.length) (k : holds m c = true) : holds n c = true := by
  simp only [holds, List.all_eq_true, List.mem_range] at k ⊢
  intro i hi
  have := k i hi
  cases hb : n.byte (c.1 + BitVec.ofNat 64 i) with
  | none => rfl
  | some b => rwa [h.bytes _ _ (f i hi) hb] at this

structure Ample (w : Word) (n : Mem) : Prop where
  ends : w.toNat + 4 ≤ 2 ^ 64
  live : n.reach w 4 false = none

theorem map_miss {n m : Mem} (h : Off w n m) (k : Ample w n) {a : Word} {c : Nat} (f : (Do.map a c).fits m = true) : hits w a c = false := by
  have r := off_reach h k.live
  have e := k.ends
  simp only [Do.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at f
  obtain ⟨⟨f1, f2⟩, f3⟩ := f
  unfold Mem.reach at r
  rw [ite_eq_right (by omega)] at r
  obtain ⟨q, h1, h2⟩ : ∃ q ∈ m.live, q.has w 4 = true := by
    split at r
    · rename_i x
      obtain ⟨q, h1, h2⟩ := List.any_eq_true.mp x
      exact ⟨q, h1, (Bool.and_eq_true _ _ ▸ h2).1⟩
    · split at r <;> cases r
  have h3 := (Region.apart_iff _ _).mp (f3 q h1)
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at h2 h3
  simp only [hits, List.any_eq_false, List.mem_range, decide_eq_true_eq]
  intro i hi
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem hits_sub {a : Word} {n p q : Nat} (h : hits w a n = false) (k : p + q ≤ n) : hits w (a + BitVec.ofNat 64 p) q = false := by
  simp only [hits, List.any_eq_false, List.mem_range, decide_eq_true_eq] at h ⊢
  intro i hi
  have := h i hi
  rw [BitVec.toNat_sub] at this ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have h2 := (w + BitVec.ofNat 64 i).isLt
  omega

theorem Reaches.of {a : Word} {n k : Nat} (h : hits w a n = false) (hk : k ≤ n) : Reaches w a k := fun _ hj => hits_miss h (Nat.lt_of_lt_of_le hj hk)

def Clear (w : Word) (ds : List Do) : Prop := ∀ d ∈ ds, Far w d

theorem Clear.nil : Clear w [] := fun _ h => by cases h
theorem Clear.one {d : Do} (h : Far w d) : Clear w [d] := fun _ k => by cases List.mem_singleton.mp k; exact h

theorem quiet_clear {ret : Int} {ds : List Do} (h : Linux.quiet ret ds = true) : Clear w ds := by
  simp only [Linux.quiet, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2]; exact .nil

theorem fails_clear {ret : Int} {ds : List Do} (h : Linux.fails ret ds = true) : Clear w ds := by
  simp only [Linux.fails, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2]; exact .nil

theorem put_clear {a : Word} {n k : Nat} {ds : List Do} (h : Linux.put a n ds = true) (hk : n ≤ k) (m : hits w a k = false) : Clear w ds := by
  unfold Linux.put at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .one (.of m (by omega))
  · cases h

theorem fills_clear {a len : Word} {ret : Int} {ds : List Do} (h : Linux.fills a len ret ds = true) (m : hits w a len.toNat = false) : Clear w ds := by
  simp only [Linux.fills, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h | h⟩
  · exact fails_clear h
  · exact put_clear h (by omega) m
  · rw [h.2]; exact .nil

theorem record_clear {a : Word} {n : Nat} {ret : Int} {ds : List Do} (h : Linux.record a n ret ds = true) (m : hits w a n = false) : Clear w ds := by
  unfold Linux.record at h
  split at h
  · exact quiet_clear h
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact fails_clear h
    · exact put_clear h.2 (Nat.le_refl _) m

theorem pages_le (n : Nat) : n ≤ Linux.pages n := by unfold Linux.pages; omega

theorem tail_clear {a : Word} {old new : Nat} (m : hits w a (Linux.pages old) = false) : Clear w (Linux.tail a old new) := by
  unfold Linux.tail
  split
  · exact .one (hits_sub (n := Linux.pages old) m (by omega))
  · exact .nil

theorem text_clear {n m : Mem} (h : Off w n m) : ∀ (k : Nat) (a : Word) (seen : List UInt8), textMiss w n k a = true → Linux.isPath seen = true → holds m (a, seen) = true →
    Reaches w a seen.length
  | 0, _, _, t, _, _ => by cases t
  | k + 1, a, [], _, _, _ => fun j hj => by cases hj
  | k + 1, a, b :: seen, t, p, e => by
    simp only [textMiss, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at t
    have first : ¬ inWord w a := by have := hits_miss t.1 (j := 0) (by omega); rwa [show a + BitVec.ofNat 64 0 = a by simp] at this
    simp only [holds, List.all_eq_true, List.mem_range] at e
    have done : seen = [] → Reaches w a (b :: seen).length := fun z j hj => by
      subst z
      have : j = 0 := by simpa using hj
      rw [this]
      exact hits_miss t.1 (j := 0) (by omega)
    cases seen with
    | nil => exact done rfl
    | cons c rest =>
      simp only [Linux.isPath, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at p
      obtain ⟨p1, p2⟩ := p
      rw [List.getLast?_cons_cons] at p1
      rw [List.dropLast_cons_cons, List.contains_cons, Bool.or_eq_false_iff] at p2
      rcases t.2 with z | z
      · have := e 0 (by simp)
        rw [show a + BitVec.ofNat 64 0 = a by simp, h.bytes a 0 first z] at this
        simp only [List.getElem?_cons_zero, beq_iff_eq, Option.some.injEq] at this
        rw [this] at p2
        simp at p2
      · have ih := text_clear h k (a + 1) (c :: rest) z (by simp only [Linux.isPath, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]; exact ⟨p1, p2.2⟩) (by
          simp only [holds, List.all_eq_true, List.mem_range]
          intro i hi
          have := e (i + 1) (by simpa using hi)
          rw [next_add]
          simpa using this)
        intro j hj
        cases j with
        | zero => exact hits_miss t.1 (j := 0) (by omega)
        | succ j => rw [← next_add]; exact ih j (by simpa using hj)

theorem call_clear {n m m' : Mem} (h : Off w n m) (am : Ample w n) {nr : Nat} {a : Nat → Word} {ret : Int} {seen : List UInt8} {ds : List Do}
    (k : (Linux.callMay nr a).all (glanceMiss w n) = true) (c : Linux.calls nr a ret seen ds = true) (r : (Linux.reads nr a seen).all (holds m) = true)
    (e : Do.all m ds = some m') : Clear w ds ∧ ∀ x ∈ Linux.reads nr a seen, Reaches w x.1 x.2.length := by
  have none_ : ∀ x ∈ ([] : List (Word × List UInt8)), Reaches w x.1 x.2.length := fun _ h => by cases h
  have one : ∀ {a : Word} {l : List UInt8}, Reaches w a l.length → ∀ x ∈ [(a, l)], Reaches w x.1 x.2.length := fun h x hx => by cases List.mem_singleton.mp hx; exact h
  unfold Linux.calls at c
  split at c
  all_goals simp only [Linux.callMay, Linux.reads, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, glanceMiss, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at k c r ⊢
  all_goals try exact ⟨quiet_clear c.2, none_⟩
  all_goals try exact ⟨fills_clear c.2 k, none_⟩
  all_goals try exact ⟨record_clear c.2 k, none_⟩
  all_goals try exact ⟨quiet_clear c.2, one (text_clear h _ _ _ k c.1 r)⟩
  all_goals try exact ⟨quiet_clear c.2, one (.of k (by rw [c.1.1]; exact Nat.le_refl _))⟩
  · exact ⟨fills_clear c.2 k.2, one (text_clear h _ _ _ k.1 c.1 r)⟩
  · exact ⟨fails_clear c.2, one (text_clear h _ _ _ k c.1 r)⟩
  · refine ⟨quiet_clear c.2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact text_clear h _ _ _ k.1 c.1.1 r.1
    · cases List.mem_singleton.mp hx; exact text_clear h _ _ _ k.2 c.1.2 r.2
  · refine ⟨?_, none_⟩
    have c := c.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c
    rcases c with c | ⟨⟨_, rfl⟩, _⟩
    · exact fails_clear c
    · simp only [Do.all] at e
      split at e
      · rename_i f; exact .one (map_miss h am f)
      · cases e
  · refine ⟨?_, none_⟩
    have c := c.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c
    rcases c with c | ⟨_, rfl⟩
    · exact fails_clear c
    · exact .one k
  · refine ⟨?_, none_⟩
    have c := c.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c
    rcases c with (c | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact fails_clear c
    · exact tail_clear k
    · simp only [Do.all] at e
      split at e
      · rename_i f
        have f := map_miss h am f
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact f
        · exact ⟨.of f (by omega), .of k (Nat.le_trans (Nat.min_le_left _ _) (pages_le _))⟩
        · exact k
      · cases e
  · refine ⟨?_, none_⟩
    have c := c.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c
    rcases c with c | ⟨_, rfl⟩
    · exact fails_clear c
    · exact .one trivial
  · cases c

theorem swap_clear {p : Word} {k : Nat} {r new seen : List UInt8} {ds : List Do} (h : Linux.swap p k r new seen ds = true) (hl : new.length = k) (m : hits w p k = false) :
    Clear w ds ∧ ∀ x ∈ [(p, r)], Reaches w x.1 x.2.length := by
  simp only [Linux.swap, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, h1⟩, rfl⟩ := h
  exact ⟨.one (.of m (by omega)), fun x hx => by cases List.mem_singleton.mp hx; exact .of m (Nat.le_of_eq h1)⟩

theorem still_clear {p : Word} {k : Nat} {r seen : List UInt8} {ds : List Do} (h : (seen == [] && r.length == k && ds == []) = true) (m : hits w p k = false) :
    Clear w ds ∧ ∀ x ∈ [(p, r)], Reaches w x.1 x.2.length := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, h1⟩, rfl⟩ := h
  exact ⟨.nil, fun x hx => by cases List.mem_singleton.mp hx; exact .of m (Nat.le_of_eq h1)⟩

theorem ask_clear {n m m' : Mem} (h : Off w n m) (am : Ample w n) {o : Ask} {as : List Val} {r seen : List UInt8} {ds : List Do}
    (k : (Linux.may o as).all (glanceMiss w n) = true) (c : Linux.allowed o as r seen ds = true) (q : (Linux.claims o as r seen).all (holds m) = true)
    (e : Do.all m ds = some m') : Clear w ds ∧ ∀ x ∈ Linux.claims o as r seen, Reaches w x.1 x.2.length := by
  have none_ : ∀ x ∈ ([] : List (Word × List UInt8)), Reaches w x.1 x.2.length := fun _ h => by cases h
  cases o with
  | extern f => simp [Linux.allowed] at c
  | sys o =>
    cases i : Linux.isCall o with
    | true =>
      simp only [Linux.may, Linux.allowed, Linux.claims, i, ite_true, Bool.and_eq_true] at k c q ⊢
      exact call_clear h am k c.2 q e
    | false =>
      simp only [Linux.may, Linux.allowed, Linux.claims, i, Bool.false_eq_true, ite_false] at k c q ⊢
      cases o <;> simp only [Bool.false_eq_true] at c <;>
        simp only [List.all_cons, List.all_nil, Bool.and_true, glanceMiss, Bool.not_eq_true'] at k ⊢
      all_goals try exact swap_clear c rfl k
      all_goals try exact still_clear c k
      all_goals try (split at c; exact swap_clear c rfl k; exact still_clear c k)
      all_goals
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        rw [c.2]
        exact ⟨.nil, none_⟩

theorem shy_sound {num : Nat → Nat} {F : Fixed} {n : Mem} {o : Ask} {as : List Val} (am : Ample w n)
    (k : (Linux.may o (Linux.numbered num o as)).all (glanceMiss w n) = true) : Shy (Linux.worldBy num F) w n o as := by
  rintro m r seen m' h ⟨ds, a⟩
  unfold Linux.answer at a
  split at a
  · rename_i c
    simp only [Bool.and_eq_true] at c
    obtain ⟨f1, f2⟩ := ask_clear h am k c.1 c.2 a
    obtain ⟨n', h1, h2⟩ := all_kin h f1 a
    refine ⟨n', ⟨ds, ?_⟩, h2.off, h2.left, h2.right⟩
    unfold Linux.answer
    rw [ite_eq_left, h1]
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨c.1, fun x hx => holds_off h (f2 x hx) (List.all_eq_true.mp c.2 x hx)⟩
  · cases a

def Look.world (L : Look) : World := Linux.worldBy L.num (L.fixed.only L.plan)

theorem Look.asks_sound {L : Look} {m : Mem} {o : Sys} {as : List Val} (h : L.asks m o as = []) : Shy L.world L.word m (.sys o) as := by
  simp only [Look.asks, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  split at h1
  · rename_i q
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at q
    exact shy_sound ⟨q.1, q.2⟩ (List.all_eq_true.mpr fun g hg => by simpa using h2 g hg)
  · cases h1

theorem only_if {c : Prop} [Decidable c] {x : Fault} (h : (if c then [] else [x]) = []) : c := by
  split at h
  · assumption
  · cases h

theorem code_cases {M : Module} {f : Frame} {x : Inst ⊕ Term} (h : M.code f = some x) : ∃ b, M.block? f.fn f.blk = some b ∧
    (match b.insts[f.pos]? with | some i => .inl i | none => .inr b.term) = x := Option.map_eq_some_iff.mp h

theorem Look.at_inst {L : Look} {stop : FnId → Bool} {f : Frame} {fs : List Frame} {m : Mem} {i : Inst} (h : L.faults stop ⟨f :: fs, m⟩ = []) (c : L.M.code f = some (.inl i)) :
    L.inst m f i = [] := by
  obtain ⟨b, h1, h2⟩ := code_cases c
  simp only [Look.faults, List.append_eq_nil_iff, h1] at h
  split at h2
  · rename_i e; cases h2; rw [e] at h; exact h.2
  · cases h2

theorem Look.at_term {L : Look} {stop : FnId → Bool} {f : Frame} {fs : List Frame} {m : Mem} {e : Term} (h : L.faults stop ⟨f :: fs, m⟩ = []) (c : L.M.code f = some (.inr e)) :
    L.term f e = [] := by
  obtain ⟨b, h1, h2⟩ := code_cases c
  simp only [Look.faults, List.append_eq_nil_iff, h1] at h
  split at h2
  · cases h2
  · rename_i e'; cases h2; rw [e'] at h; exact h.2

theorem Look.same_step {L : Look} {stop : FnId → Bool} {s : State} (h : L.faults stop s = []) (c : Choice) : step L.world.toFixed L.M c s = step L.fixed L.M c s := by
  obtain ⟨fs, m⟩ := s
  cases fs with
  | nil => rfl
  | cons f fs =>
    show step (L.fixed.only L.plan) L.M c _ = _
    have args : ∀ as : List Opnd, as.map (opnd (L.fixed.only L.plan) L.M.tab f.env) = as.map (opnd L.fixed L.M.tab f.env) := fun as =>
      List.map_congr_left fun a _ => opnd_only _ _ _ _ _
    cases code : L.M.code f with
    | none => rw [Opt.Word.step_lost code, Opt.Word.step_lost code]
    | some x =>
      cases x with
      | inl i =>
        rw [step_inst code, step_inst code]
        unfold stepInst
        rw [args]
        have k := L.at_inst h code
        simp only [Look.inst, List.append_eq_nil_iff] at k
        rw [act_open L.fixed L.plan L.M.tab m c.fill i.op i.ty i.tys _ fun q bs st e hi => ?_]
        have k := k.1
        rw [ite_eq_left hi, e] at k
        dsimp only at k
        split at k
        · assumption
        · cases k
      | inr e =>
        rw [step_term code, step_term code]
        have go : ∀ t, jump (L.fixed.only L.plan) L.M f fs m t = jump L.fixed L.M f fs m t := fun t => by unfold jump; rw [args]
        cases e with
        | br t => exact go t
        | cbr a t u => simp only [stepTerm, opnd_only, go]
        | switch a cs d => simp only [stepTerm, opnd_only, go]
        | ret o => simp only [stepTerm]; cases o <;> simp only [Option.map_some, Option.map_none, opnd_only]
        | unreachable => rfl

theorem Look.sound {L : Look} {stop : FnId → Bool} (hs : ∀ q, Opt.Word.sited L.plan L.M q = true → stop q = true) (hk : able L.M L.plan = none) {s : State}
    (h : L.faults stop s = []) : Watched L.world L.M L.plan L.word s := by
  obtain ⟨S, u⟩ : snug L.M.tab.types = true ∧ lone L.plan.shape = true := by
    unfold able at hk
    split at hk
    · cases hk
    · split at hk
      · cases hk
      · rename_i a b; exact ⟨by simpa using a, by simpa using b⟩
  have S := snug_all S
  refine ⟨fun a q e => ?_, fun f fs hf free no => ?_, fun f fs i o c as k hf code hw ho e => ?_, fun f fs hf q => ?_⟩
  · have e : (L.fixed.fnAt a).filter L.plan.isOpen = some q := e
    exact (Option.filter_eq_some_iff.mp e).2
  · obtain ⟨gs, m⟩ := s
    cases hf
    intro n' a c
    refine step_alike L.world.toFixed L.M S f fs a c (fun i code p hp => ?_) fun o code r hr => ?_
    · have k := L.at_inst h code
      obtain ⟨n1, n2⟩ := no i code
      simp only [Look.inst, n1, n2, List.append_eq_nil_iff, Bool.false_or, Option.isSome_none, Bool.false_eq_true, ite_false] at k
      have k := k.2.1
      split at k
      · rename_i t
        rw [show i.args.map (opnd L.world.toFixed L.M.tab f.env) = i.args.map (opnd L.fixed L.M.tab f.env) from List.map_congr_left fun a _ => opnd_only _ _ _ _ _] at hp
        rw [Bool.or_eq_true, Bool.not_eq_true'] at t
        rcases t with t | t
        · rw [touched_none t] at hp; cases hp
        · simpa using List.all_eq_true.mp t p hp
      · cases k
    · have k := L.at_term h code
      simp only [Look.term, free, Bool.false_or] at k
      split at k
      · rename_i t; simpa using List.all_eq_true.mp t r hr
      · cases k
  · obtain ⟨gs, m⟩ := s
    cases hf
    have k := L.at_inst h code
    simp only [Look.inst, List.append_eq_nil_iff] at k
    have none_ : L.plan.call? i = none := by
      cases z : L.plan.call? i with
      | none => rfl
      | some x => rw [(Opt.Word.call_spec z).op] at ho; cases ho
    have k := k.2
    rw [ite_eq_right (by rw [hw, none_]; simp)] at k
    simp only [List.append_eq_nil_iff] at k
    have k := k.2
    rw [ho] at k
    dsimp only at k
    have ha : act L.world.toFixed L.M.tab m c.fill i.op i.ty i.tys (i.args.map (opnd L.world.toFixed L.M.tab f.env)) = .ask (.sys o) (i.args.map (opnd L.fixed L.M.tab f.env)) := by
      rw [ho, show i.args.map (opnd L.world.toFixed L.M.tab f.env) = i.args.map (opnd L.fixed L.M.tab f.env) from List.map_congr_left fun a _ => opnd_only _ _ _ _ _]
      unfold act
      dsimp only
      rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])]
    rw [step_act code (by rw [ho]; simp), ha] at e
    cases e
    exact L.asks_sound k
  · obtain ⟨gs, m⟩ := s
    cases hf
    simp only [Look.faults, List.append_eq_nil_iff, hs _ q, ite_true] at h
    have k := h.1
    unfold Look.stands at k
    dsimp only at k
    have t := only_if k
    rw [Bool.and_eq_true] at t
    refine ⟨stands_sound S u t.1, fun g gt e => ?_⟩
    have t := t.2
    rw [e] at t
    exact shows_sound S t

theorem Look.kept_step {L : Look} {stop : FnId → Bool} {s s' : State} {tr : List Event} (h : L.faults stop s = []) (k : Step (Linux.worldBy L.num L.fixed) L.M s tr s') :
    Step L.world L.M s tr s' := by
  cases k with
  | silent e => exact .silent ((L.same_step h _).trans e)
  | outside e x => exact .outside ((L.same_step h _).trans e) x

theorem stops_sound (M : Module) (P : Opt.Word.Plan) (q : FnId) (h : Opt.Word.sited P M q = true) : (Wording.stopsOf M P).getD q false = true := by
  have hq : q < M.fns.size := by
    refine Nat.lt_of_not_le fun k => ?_
    unfold Opt.Word.sited Module.body? Module.fn? at h
    simp [Array.getElem?_eq_none k] at h
  unfold Wording.stopsOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left hq]
  exact h

inductive Clean (L : Look) (stop : FnId → Bool) : State → List Event → State → Prop
  | here {s} : L.faults stop s = [] → Clean L stop s [] s
  | more {s tr s' tr' s''} : L.faults stop s = [] → Step (Linux.worldBy L.num L.fixed) L.M s tr s' → Clean L stop s' tr' s'' → Clean L stop s (tr ++ tr') s''

theorem Clean.sound {L : Look} {stop : FnId → Bool} (hs : ∀ q, Opt.Word.sited L.plan L.M q = true → stop q = true) (hk : able L.M L.plan = none) {s s' : State} {tr : List Event}
    (h : Clean L stop s tr s') : Runs L.world L.M s tr s' ∧ Watched L.world L.M L.plan L.word s' := by
  induction h with
  | here h => exact ⟨.here _, L.sound hs hk h⟩
  | more h k _ ih => exact ⟨.more (L.kept_step h k) ih.1, ih.2⟩

structure Wider (P Q : Opt.Word.Plan) : Prop where
  site : Q.site = P.site
  shape : Q.shape = P.shape
  get : Q.get = P.get
  names : Q.names = P.names
  opens : Q.opens = P.opens
  free : ∀ q, P.isFree q = true → Q.isFree q = true

def wider (P Q : Opt.Word.Plan) : Bool :=
  Q.site == P.site && decide (Q.shape = P.shape) && decide (Q.get = P.get) && Q.names == P.names && Q.opens == P.opens &&
    (List.range (max P.free.size Q.free.size)).all fun q => !P.isFree q || Q.isFree q

theorem wider_ok {P Q : Opt.Word.Plan} (h : wider P Q = true) : Wider P Q := by
  simp only [wider, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun q hq => ?_⟩
  by_cases k : q < max P.free.size Q.free.size
  · exact (h6 q k).resolve_left (by rw [hq]; simp)
  · unfold Opt.Word.Plan.isFree
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_not_lt k))]
    rfl

theorem Wider.watched {P Q : Opt.Word.Plan} (h : Wider P Q) {W : World} {A : Module} {s : State} (k : Watched W A P w s) : Watched W A Q w s := by
  have call : ∀ i, Q.call? i = P.call? i := fun i => by unfold Opt.Word.Plan.call?; rw [h.site]
  have weak : ∀ q i, Q.strong q i = false → P.strong q i = false := fun q i e => by
    unfold Opt.Word.Plan.strong Opt.Word.Plan.named at e ⊢
    rw [h.names] at e
    rw [Bool.or_eq_false_iff] at e ⊢
    refine ⟨?_, e.2⟩
    cases f : P.isFree q with
    | false => rfl
    | true => rw [h.free q f] at e; cases e.1
  have sited : Opt.Word.sited Q A = Opt.Word.sited P A := funext fun q => by unfold Opt.Word.sited Opt.Word.Plan.isGet; simp only [call, h.get]
  refine ⟨fun a q e => ?_, fun f fs hf free no => ?_, fun f fs i o c as k' hf code hw ho e => ?_, fun f fs hf q => ?_⟩
  · unfold Opt.Word.Plan.isOpen; rw [h.opens]; exact k.placed a q e
  · refine k.blind f fs hf ?_ fun i hi => ⟨weak _ _ (no i hi).1, (call i).symm.trans (no i hi).2⟩
    cases e : P.isFree f.fn with
    | false => rfl
    | true => rw [h.free _ e] at free; cases free
  · exact k.shy f fs i o c as k' hf code (weak _ _ hw) ho e
  · rw [h.shape, h.get]; rw [sited] at q; exact k.stands f fs hf q

end Ir.Gate.Worded
