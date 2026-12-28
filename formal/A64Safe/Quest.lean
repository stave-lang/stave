import A64Run

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

inductive Why where
  | wild | raw | callee | div0 | minus | shift | cross | wrap | near
  deriving DecidableEq, Repr

def Why.num : Why → Nat
  | .wild => 0 | .raw => 1 | .callee => 2 | .div0 => 3 | .minus => 4 | .shift => 5 | .cross => 6 | .wrap => 7 | .near => 8

def code (y : Why) (pc : Nat) : Nat := 16 * pc + y.num

def numOf (c : Nat) : Nat := c % 16

def pcOf (c : Nat) : Nat := c / 16

inductive Note where
  | div (w : Width) (b : E)
  | sdiv (w : Width) (a b : E)
  | shift (w : Width) (b : E)
  | cross (o : E) (lo hi : Nat)
  | near (o : E) (lo hi : Nat)
  | wrap (o : Bin) (w : Width) (a b : E)
  deriving DecidableEq, Repr

def Note.why : Note → Why
  | .div _ _ => .div0
  | .sdiv _ _ _ => .minus
  | .shift _ _ => .shift
  | .cross _ _ _ => .cross
  | .near _ _ _ => .near
  | .wrap _ _ _ _ => .wrap

def Note.ok (ρ : Env) : Note → Bool
  | .div w b => (b.ev ρ w).toNat != 0
  | .sdiv w a b => !((a.ev ρ w).toNat == 2 ^ (w.bits - 1) && (b.ev ρ w).toNat == 2 ^ w.bits - 1)
  | .shift w b => decide ((b.ev ρ w).toNat < w.bits)
  | .cross o lo hi => decide (lo ≤ (o.ev ρ .x).toNat) && decide ((o.ev ρ .x).toNat < hi)
  | .near o lo hi => decide (lo ≤ (o.ev ρ .x).toNat) && decide ((o.ev ρ .x).toNat < hi)
  | .wrap _ _ _ _ => true

inductive Q where
  | ret (e : E)
  | bind (w : Width) (r : Rhs) (k : Q)
  | ite (c : Cnd) (t f : Q)
  | jump (h : Nat) (as : List (Width × E))
  | callT (w : Width) (g : Nat) (as : List (Width × E)) (k : Q)
  | callP (pc : Nat) (w : Width) (g : Nat) (as : List (Width × E)) (k : Q)
  | load (pc : Nat) (w : Width) (size : Nat) (off : E) (k : Q)
  | store (pc : Nat) (w : Width) (size : Nat) (off v : E) (k : Q)
  | note (pc : Nat) (c : Note) (k : Q)
  deriving DecidableEq, Repr

def Q.strip : Q → Prog
  | .ret e => .ret e
  | .bind w r k => .bind w r k.strip
  | .ite c t f => .ite c t.strip f.strip
  | .jump h as => .jump h as
  | .callT w g as k => .callT w g as k.strip
  | .callP _ w g as k => .callP w g as k.strip
  | .load _ w _ o k => .load w o k.strip
  | .store _ w z o v k => .store w z o v k.strip
  | .note _ _ k => k.strip

def mark : Nat := 2 ^ 64

def say (n : Nat) (as : List (Width × E)) : Prog → Prog := .callP .x (mark + n) as

def binNum : Bin → Nat
  | .add => 0
  | .sub => 1
  | _ => 2

def arith (o : Bin) (w : Width) (a b : Option E) : List (Nat × List (Width × E)) :=
  match a, b with
  | some a, some b => [(4 + binNum o, [(w, a), (w, b)])]
  | _, _ => []

def immE (imm : BitVec 12) (sh : Bool) : E := .lit (if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64).toNat

def ended (st : St) (o : Bin) (w : Width) (rn rm ra : Reg) : List (Nat × List (Width × E)) :=
  if ra = 31#5 ∧ o = .add then []
  else arith o w (rdE st ra w) ((rdE st rn w).bind fun a => (rdE st rm w).map fun b => .bin .mul a b)

def sites (st : St) : Instr → List (Nat × List (Width × E))
  | .udiv w _ _ rm => (rdE st rm w).toList.map fun b => (1, [(w, b)])
  | .sdiv w _ rn rm => match rdE st rn w, rdE st rm w with
    | some a, some b => [(1, [(w, b)]), (2, [(w, a), (w, b)])]
    | _, _ => []
  | .shiftReg _ w _ _ rm => (lowE st rm w true).toList.map fun b => (3, [(w, b)])
  | .bitfield .ubfm w _ rn _ immr imms =>
    if imms.toNat + 1 = immr.toNat then arith .mul w (rdE st rn w) (some (.lit (2 ^ (w.bits - immr.toNat)))) else []
  | .addSubImm op w rd rn imm sh =>
    if rd = 31#5 then [] else arith (if op = .add ∨ op = .adds then .add else .sub) w (rdE st rn w) (some (immE imm sh))
  | .addSubReg op w rd rn rm sh k =>
    if rd = 31#5 ∨ rm = 31#5 then []
    else
      (if sh = .lsl ∧ k.toNat ≠ 0 then arith .mul w (rdE st rm w) (some (.lit (2 ^ k.toNat))) else []) ++
        (if (op = .add ∨ op = .adds) ∧ rn = 31#5 then []
        else arith (if op = .add ∨ op = .adds then .add else .sub) w (rdE st rn w) ((rdE st rm w).map fun b => shE w sh b k.toNat))
  | .madd w _ rn rm ra => arith .mul w (rdE st rn w) (rdE st rm w) ++ ended st .add w rn rm ra
  | .msub w _ rn rm ra => arith .mul w (rdE st rn w) (rdE st rm w) ++ ended st .sub w rn rm ra
  | i@(.addSubExt ..) | i@(.smaddl ..) | i@(.smsubl ..) | i@(.umaddl ..) | i@(.umsubl ..) => match valX st i with
    | some ⟨rd, w, .val (.bin o a b), _⟩ => if rd = 31#5 then [] else arith o w (some a) (some b)
    | _ => []
  | _ => []

def told (pc : Nat) (l : List (Nat × List (Width × E))) (p : Prog) : Prog :=
  say 0 [(.x, .lit pc)] (l.foldr (fun s p => say s.1 s.2 p) p)

def look (u : Fn) (arrive : Nat → Nat → St → Res) : Nat → Bool → Nat → St → Res
  | 0, _, _, _ => .error .fuel
  | f + 1, first, pc, st =>
    match (if first then none else findHead u.heads 0 pc) with
    | some h => arrive h pc st
    | none =>
      match u.code[pc]? with
      | none => .error (.outside pc)
      | some (.call g) => (callI u pc st g (look u arrive f false (pc + 1))).map (told pc [])
      | some (.page rd _) => (look u arrive f false (pc + 1) { st with regs := putR st.regs rd.toNat (.page pc) }).map (told pc [])
      | some (.loadD rt rn k) => (dataI u pc st rt rn k (look u arrive f false (pc + 1))).map (told pc [])
      | some (.word w) =>
        match decode w with
        | none =>
          (match decodeDM w with
          | some d => dmI u.zone pc w st (look u arrive f false (pc + 1)) d
          | none =>
            match decodeV w with
            | none => floatI pc w st (look u arrive f false (pc + 1))
            | some v => vecI u.zone pc w st (look u arrive f false (pc + 1)) v).map (told pc [])
        | some i => (instrI u pc st i (look u arrive f false)).map (told pc (sites st i))

def Fn.told (u : Fn) (h : Nat) : Res :=
  match u.heads[h]? with
  | some t => look u (jumpTo u.heads) (u.code.length + 1) true t.pc t.st
  | none => .error .fuel

def startOf : E → Option Nat
  | .lit _ => none
  | .bin .add (.lit b) _ => some b
  | _ => some 0

def starts : Prog → List Nat
  | .bind _ _ k => starts k
  | .ite _ t f => starts t ++ starts f
  | .callT _ _ _ k => starts k
  | .callP _ _ _ k => starts k
  | .load _ o k => (startOf o).toList ++ starts k
  | .store _ _ o _ k => (startOf o).toList ++ starts k
  | _ => []

def fixedAt : E → Option Nat
  | .lit b => some b
  | _ => none

def fixed : Prog → List Nat
  | .bind _ _ k => fixed k
  | .ite _ t f => fixed t ++ fixed f
  | .callT _ _ _ k => fixed k
  | .callP _ _ _ k => fixed k
  | .load _ o k => (fixedAt o).toList ++ fixed k
  | .store _ _ o _ k => (fixedAt o).toList ++ fixed k
  | _ => []

def least (b size : Nat) (l : List Nat) : Nat := l.foldr (fun x a => if b < x ∧ x < a then x else a) size

def fence (l fs : List Nat) (size pc : Nat) (o : E) (k : Q) : Q :=
  match startOf o with
  | none => k
  | some b =>
    let hi := least b size l
    let k := if hi = size ∧ l.all (b ≤ ·) then k else .note pc (.cross o b hi) k
    if fs.any (fun x => x < b ∨ (b < x ∧ x < hi)) then .note pc (.near o b (least b size (l ++ fs))) k else k

def read (l fs : List Nat) (size : Nat) : Nat → Prog → Q
  | _, .ret e => .ret e
  | p, .bind w r k => .bind w r (read l fs size p k)
  | p, .ite c t f => .ite c (read l fs size p t) (read l fs size p f)
  | _, .jump h as => .jump h as
  | p, .callT w g as k => .callT w g as (read l fs size p k)
  | p, .load w o k => fence l fs size p o (.load p w size o (read l fs size p k))
  | p, .store w z o v k => fence l fs size p o (.store p w z o v (read l fs size p k))
  | p, .callP w g as k =>
    if g < mark then .callP p w g as (read l fs size p k)
    else match g - mark, as with
      | 0, [(_, .lit q)] => read l fs size q k
      | 1, [(w, b)] => .note p (.div w b) (read l fs size p k)
      | 2, [(w, a), (_, b)] => .note p (.sdiv w a b) (read l fs size p k)
      | 3, [(w, b)] => .note p (.shift w b) (read l fs size p k)
      | 4, [(w, a), (_, b)] => .note p (.wrap .add w a b) (read l fs size p k)
      | 5, [(w, a), (_, b)] => .note p (.wrap .sub w a b) (read l fs size p k)
      | 6, [(w, a), (_, b)] => .note p (.wrap .mul w a b) (read l fs size p k)
      | _, _ => .callP p w g as (read l fs size p k)

def quests (u : Fn) (ps : List Prog) : List Q :=
  let l := ps.flatMap starts
  let fs := ps.flatMap fixed
  (List.range u.heads.length).map fun h => match Fn.told u h with
    | .ok p => read l fs u.size 0 p
    | .error _ => .ret (.lit 0)

def same (u : Fn) (ps : List Prog) : Bool := decide ((quests u ps).map Q.strip = ps)

inductive Stop where
  | fuel
  | at (y : Why) (pc : Nat)
  deriving DecidableEq, Repr

def widthBytes : Width → Nat
  | .w => 4
  | .x => 8

def missed (size : Nat) (w : Width) (o : BitVec 64) : Why :=
  if o.toNat + widthBytes w ≤ size then .raw else .wild

abbrev Out (rw : Width) := Except Stop (BitVec rw.bits)

def Q.run {rw : Width} (sk : Nat → Bool) (C : Calls) (F : Nat → List Val → Mem → Out rw) : Q → Nat → Env → Mem → Out rw
  | .ret e, _, ρ, _ => .ok (e.ev ρ rw)
  | .bind w r k, n, ρ, m => k.run sk C F (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ then t.run sk C F n ρ m else f.run sk C F n ρ m
  | .jump h as, _, ρ, m => F h (argVals ρ as) m
  | .callT w g as k, n, ρ, m => k.run sk C F (n + 1) (ρ.set n (Val.mk w (C.t w g (argVals ρ as)))) m
  | .callP pc w g as k, n, ρ, m => match C.p w g (argVals ρ as) with
    | some v => k.run sk C F (n + 1) (ρ.set n (Val.mk w v)) m
    | none => .error (.at .callee pc)
  | .load pc w size o k, n, ρ, m => match ldW m (o.ev ρ .x) w with
    | some v => k.run sk C F (n + 1) (ρ.set n (Val.mk w v)) m
    | none => .error (.at (missed size w (o.ev ρ .x)) pc)
  | .store pc w size o v k, n, ρ, m => match stW size m (o.ev ρ .x) w (v.ev ρ w) with
    | some m' => k.run sk C F n ρ m'
    | none => .error (.at .wild pc)
  | .note pc c k, n, ρ, m =>
    if c.ok ρ || sk (code c.why pc) then k.run sk C F n ρ m else .error (.at c.why pc)

def body (qs : List Q) (h : Nat) : Q := qs.getD h (.ret (.lit 0))

def iterQ {rw : Width} (sk : Nat → Bool) (qs : List Q) (C : Calls) : Nat → Nat → List Val → Mem → Out rw
  | 0 => fun _ _ _ => .error .fuel
  | k + 1 => fun h as m => (body qs h).run sk C (iterQ sk qs C k) as.length (envOf as) m

def hidden (c : Nat) : Bool := decide (3 ≤ numOf c)

theorem run_strip {rw : Width} {sk : Nat → Bool} {C : Calls} {F : Nat → List Val → Mem → Out rw} {B : Blocks rw}
    (hf : ∀ h as m r, F h as m = .ok r → B h as m = some r) (q : Q) :
    ∀ n ρ m r, q.run sk C F n ρ m = .ok r → q.strip.run C B n ρ m = some r := by
  induction q with
  | ret e => intro n ρ m r h; cases h; rfl
  | bind w r k ih => exact fun n ρ m r h => ih _ _ _ _ h
  | ite c t f iht ihf =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run] at h ⊢
    split at h
    · rename_i hc; rw [ite_eq_left hc]; exact iht _ _ _ _ h
    · rename_i hc; rw [ite_eq_right hc]; exact ihf _ _ _ _ h
  | jump h as => exact fun n ρ m r e => hf _ _ _ _ e
  | callT w g as k ih => exact fun n ρ m r h => ih _ _ _ _ h
  | callP pc w g as k ih =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run, onTop_eq] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih _ _ _ _ h
    · cases h
  | load pc w size o k ih =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih _ _ _ _ h
    · cases h
  | store pc w size o v k ih =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih _ _ _ _ h
    · cases h
  | note pc c k ih =>
    intro n ρ m r h
    simp only [Q.run, Q.strip] at h ⊢
    split at h
    · exact ih _ _ _ _ h
    · cases h

theorem run_none {rw : Width} {C : Calls} {F : Nat → List Val → Mem → Out rw} {B : Blocks rw}
    (hf : ∀ h as m y, F h as m = .error y → B h as m = none) (q : Q) :
    ∀ n ρ m y, q.run hidden C F n ρ m = .error y → q.strip.run C B n ρ m = none := by
  induction q with
  | ret e => intro n ρ m r h; cases h
  | bind w r k ih => exact fun n ρ m r h => ih _ _ _ _ h
  | ite c t f iht ihf =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run] at h ⊢
    split at h
    · rename_i hc; rw [ite_eq_left hc]; exact iht _ _ _ _ h
    · rename_i hc; rw [ite_eq_right hc]; exact ihf _ _ _ _ h
  | jump h as => exact fun n ρ m r e => hf _ _ _ _ e
  | callT w g as k ih => exact fun n ρ m r h => ih _ _ _ _ h
  | callP pc w g as k ih =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run, onTop_eq] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih _ _ _ _ h
    · rename_i hv; rw [hv]; rfl
  | load pc w size o k ih =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih _ _ _ _ h
    · rename_i hv; rw [hv]; rfl
  | store pc w size o v k ih =>
    intro n ρ m r h
    simp only [Q.run, Q.strip, Prog.run] at h ⊢
    split at h
    · rename_i v hv; rw [hv]; exact ih _ _ _ _ h
    · rename_i hv; rw [hv]; rfl
  | note pc c k ih =>
    intro n ρ m r h
    have hs : hidden (code c.why pc) = true := by
      cases c <;> simp [hidden, numOf, code, Note.why, Why.num] <;> omega
    simp only [Q.run, Q.strip, hs, Bool.or_true, ite_true] at h ⊢
    exact ih _ _ _ _ h

theorem body_strip {qs : List Q} {ps : List Prog} (h : qs.map Q.strip = ps) (i : Nat) : (body qs i).strip = A64Run.body ps i := by
  subst h
  simp only [body, A64Run.body, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases qs[i]? <;> rfl

variable {u : Fn} {ps : List Prog} {C : Calls} {sk : Nat → Bool}

theorem iter_ok (hs : (quests u ps).map Q.strip = ps) (k : Nat) : ∀ h as m r,
    iterQ (rw := u.sig.ret) sk (quests u ps) C k h as m = .ok r → iter u ps C k h as m = some r := by
  induction k with
  | zero => intro h as m r e; cases e
  | succ k ih =>
    intro h as m r e
    have := run_strip (B := iter u ps C k) ih _ _ _ _ _ e
    rw [body_strip hs] at this
    exact this

theorem iter_none (hs : (quests u ps).map Q.strip = ps) (k : Nat) : ∀ h as m y,
    iterQ (rw := u.sig.ret) hidden (quests u ps) C k h as m = .error y → iter u ps C k h as m = none := by
  induction k with
  | zero => intro h as m r e; rfl
  | succ k ih =>
    intro h as m r e
    have := run_none (B := iter u ps C k) ih _ _ _ _ _ e
    rw [body_strip hs] at this
    exact this

theorem run_stop {rw : Width} {C : Calls} {F G : Nat → List Val → Mem → Out rw}
    (hf : ∀ h as m x, F h as m = x → x ≠ .error .fuel → G h as m = x) (q : Q) :
    ∀ n ρ m x, q.run sk C F n ρ m = x → x ≠ .error .fuel → q.run sk C G n ρ m = x := by
  induction q with
  | ret e => exact fun n ρ m x h _ => h
  | bind w r k ih => exact fun n ρ m r h => ih _ _ _ _ h
  | ite c t f iht ihf =>
    intro n ρ m x h hx
    simp only [Q.run] at h ⊢
    split at h
    · rename_i hc; rw [ite_eq_left hc]; exact iht _ _ _ _ h hx
    · rename_i hc; rw [ite_eq_right hc]; exact ihf _ _ _ _ h hx
  | jump h as => exact fun n ρ m x e hx => hf _ _ _ _ e hx
  | callT w g as k ih => exact fun n ρ m r h => ih _ _ _ _ h
  | callP pc w g as k ih =>
    intro n ρ m x h hx
    simp only [Q.run] at h ⊢
    split at h
    · rename_i v hv; exact ih _ _ _ _ h hx
    · exact h
  | load pc w size o k ih =>
    intro n ρ m x h hx
    simp only [Q.run] at h ⊢
    split at h
    · rename_i v hv; exact ih _ _ _ _ h hx
    · exact h
  | store pc w size o v k ih =>
    intro n ρ m x h hx
    simp only [Q.run] at h ⊢
    split at h
    · rename_i v hv; exact ih _ _ _ _ h hx
    · exact h
  | note pc c k ih =>
    intro n ρ m x h hx
    simp only [Q.run] at h ⊢
    split at h
    · rename_i hc; rw [ite_eq_left hc]; exact ih _ _ _ _ h hx
    · rename_i hc; rw [ite_eq_right hc]; exact h

theorem iter_more {rw : Width} {qs : List Q} (k : Nat) : ∀ h as m x,
    iterQ (rw := rw) sk qs C k h as m = x → x ≠ .error .fuel → iterQ sk qs C (k + 1) h as m = x := by
  induction k with
  | zero => intro h as m x e hx; exact absurd e.symm hx
  | succ k ih => exact fun h as m x e hx => run_stop ih _ _ _ _ _ e hx

theorem iter_add {rw : Width} {qs : List Q} (j k : Nat) {h : Nat} {as : List Val} {m : Mem} {x : Out rw}
    (e : iterQ sk qs C k h as m = x) (hx : x ≠ .error .fuel) : iterQ sk qs C (k + j) h as m = x := by
  induction j with
  | zero => exact e
  | succ j ih => exact iter_more _ _ _ _ _ ih hx

theorem stops {F : Blocks u.sig.ret} (hs : (quests u ps).map Q.strip = ps) (hl : Least u ps C F) (hn : 0 < u.heads.length)
    {k : Nat} {as : List Val} {y : Why} {pc : Nat} (hw : as.map Val.wd = paramsAt u 0)
    (e : iterQ (rw := u.sig.ret) hidden (quests u ps) C k 0 as noMem = .error (.at y pc)) : F 0 as noMem = none := by
  cases hf : F 0 as noMem with
  | none => rfl
  | some r =>
    obtain ⟨j, hj⟩ := hl 0 as noMem r hn hw hf
    have h1 := iter_add j k e (by intro h; cases h)
    have h2 := iter_none hs _ _ _ _ _ h1
    have mono : ∀ (i k : Nat) (h : Nat) (as : List Val) (m : Mem) (r : BitVec u.sig.ret.bits),
        iter u ps C k h as m = some r → iter u ps C (k + i) h as m = some r := by
      intro i k
      induction i with
      | zero => exact fun _ _ _ _ h => h
      | succ i ih =>
        intro h as m r e
        have step : ∀ (k h : Nat) (as : List Val) (m : Mem) (r : BitVec u.sig.ret.bits),
            iter u ps C k h as m = some r → iter u ps C (k + 1) h as m = some r := by
          intro k
          induction k with
          | zero => intro h as m r e; cases e
          | succ k ihk =>
            intro h as m r e
            rcases run_shape (rw := u.sig.ret) C (A64Run.body ps h) as.length (envOf as) m with ⟨x, h1⟩ | ⟨h', as', m', _, h2⟩
            · exact (h1 _).trans ((h1 _).symm.trans e)
            · exact (h2 _).trans (ihk _ _ _ _ ((h2 _).symm.trans e))
        exact step _ _ _ _ _ (ih _ _ _ _ e)
    have h3 := mono k j 0 as noMem r hj
    rw [Nat.add_comm] at h3
    rw [h2] at h3
    cases h3

end A64Safe

#print axioms A64Safe.stops
#print axioms A64Safe.iter_ok
