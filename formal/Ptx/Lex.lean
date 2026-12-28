import Ptx.Syntax

namespace Ptx

inductive Tok where
  | w (cs : List Char)
  | p (c : Char)
  deriving DecidableEq, Repr, Inhabited

inductive Piece where
  | w (cs : List Char)
  | p (c : Char)
  | sp
  deriving DecidableEq, Repr, Inhabited

def isWord (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$' || c == '%' || c == '.' || c == '-'

def isPunct (c : Char) : Bool :=
  [',', ';', ':', '[', ']', '{', '}', '(', ')', '@', '!', '+', '=', '<', '>'].contains c

namespace Piece

def chars : Piece → List Char
  | w cs => cs
  | p c => [c]
  | sp => [' ']

def tok : Piece → Option Tok
  | w cs => some (.w cs)
  | p c => some (.p c)
  | sp => none

end Piece

def charsOf (ps : List Piece) : List Char := ps.flatMap Piece.chars

def toksOf (ps : List Piece) : List Tok := ps.filterMap Piece.tok

def flush (acc : List Char) (ts : List Tok) : List Tok :=
  if acc.isEmpty then ts else .w acc.reverse :: ts

def lexGo : List Char → List Char → Option (List Tok)
  | [], acc => some (flush acc [])
  | c :: cs, acc =>
    if isWord c then lexGo cs (c :: acc)
    else if c = ' ' then (lexGo cs []).map (flush acc)
    else if isPunct c then (lexGo cs []).map fun ts => flush acc (.p c :: ts)
    else none

def lex (cs : List Char) : Option (List Tok) := lexGo cs []

def Spaced : Bool → List Piece → Prop
  | _, [] => True
  | b, .w cs :: r => b = false ∧ cs ≠ [] ∧ cs.all isWord = true ∧ Spaced true r
  | _, .p c :: r => (isPunct c = true ∧ isWord c = false ∧ c ≠ ' ') ∧ Spaced false r
  | _, .sp :: r => Spaced false r

theorem lexGo_word (cs r acc : List Char) (h : cs.all isWord = true) :
    lexGo (cs ++ r) acc = lexGo r (cs.reverse ++ acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.cons_append, lexGo, h.1, ite_true, List.reverse_cons, List.append_assoc,
      List.nil_append]
    exact ih _ h.2

theorem lexGo_pieces (ps : List Piece) (acc : List Char) (h : Spaced (!acc.isEmpty) ps) :
    lexGo (charsOf ps) acc = some (flush acc (toksOf ps)) := by
  induction ps generalizing acc with
  | nil => rfl
  | cons a ps ih =>
    cases a with
    | w cs =>
      obtain ⟨h1, h2, h3, h4⟩ := h
      have ha : acc = [] := by simpa using h1
      subst ha
      have hr : cs.reverse.isEmpty = false := by simp [h2]
      have he : cs.isEmpty = false := by simp [h2]
      show lexGo (cs ++ charsOf ps) [] = _
      rw [lexGo_word _ _ _ h3, List.append_nil, ih _ (by rw [hr]; exact h4)]
      simp [flush, he, toksOf, Piece.tok]
    | p c =>
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
      show lexGo (c :: charsOf ps) acc = _
      simp only [lexGo, h1, h2, h3, ite_true, ite_false, Bool.false_eq_true]
      rw [ih [] h4]
      simp [flush, toksOf, Piece.tok]
    | sp =>
      show lexGo (' ' :: charsOf ps) acc = _
      have hw : isWord ' ' = false := by decide
      simp only [lexGo, hw, ite_true, ite_false, Bool.false_eq_true]
      rw [ih [] h]
      rfl

theorem lex_pieces (ps : List Piece) (h : Spaced false ps) : lex (charsOf ps) = some (toksOf ps) := by
  have := lexGo_pieces ps [] h
  simpa [lex, flush] using this

def digit (k : Nat) : Char := Char.ofNat (if k < 10 then 48 + k else 87 + k)

def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

theorem digitVal_digit : ∀ k : Fin 16, digitVal (digit k) = some k.val := by decide

def dec (n : Nat) : List Char :=
  if _h : n < 10 then [digit n] else dec (n / 10) ++ [digit (n % 10)]
termination_by n

def digits (b : Nat) : Nat → List Char → Option Nat
  | a, [] => some a
  | a, c :: cs => match digitVal c with
    | some k => if k < b then digits b (b * a + k) cs else none
    | none => none

def readDec (cs : List Char) : Option Nat := if cs.isEmpty then none else digits 10 0 cs

theorem digits_snoc (b a : Nat) (xs : List Char) (c : Char) :
    digits b a (xs ++ [c]) = (digits b a xs).bind fun n => digits b n [c] := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, digits]
    cases digitVal x with
    | none => rfl
    | some k =>
      simp only
      split
      · exact ih _
      · rfl

theorem digits_one (b a k : Nat) (hk : k < b) (hb : b ≤ 16) :
    digits b a [digit k] = some (b * a + k) := by
  have h := digitVal_digit ⟨k, Nat.lt_of_lt_of_le hk hb⟩
  simp only at h
  simp [digits, h, hk]

theorem digits_dec (n : Nat) : digits 10 0 (dec n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold dec
    split
    · rename_i h
      rw [digits_one 10 0 n h (by decide)]
      simp
    · rename_i h
      rw [digits_snoc, ih (n / 10) (by omega)]
      simp only [Option.bind_some]
      rw [digits_one 10 _ _ (Nat.mod_lt _ (by decide)) (by decide)]
      congr 1
      omega

theorem dec_head (n : Nat) : ∃ k, k < 10 ∧ ∃ r, dec n = digit k :: r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold dec
    split
    · rename_i h; exact ⟨n, h, [], rfl⟩
    · rename_i h
      obtain ⟨k, hk, r, hr⟩ := ih (n / 10) (by omega)
      exact ⟨k, hk, r ++ [digit (n % 10)], by rw [hr]; rfl⟩

theorem dec_ne (n : Nat) : dec n ≠ [] := by
  obtain ⟨k, _, r, h⟩ := dec_head n
  rw [h]; exact List.cons_ne_nil _ _

theorem digit_word : ∀ k : Fin 16, isWord (digit k) = true := by decide

theorem dec_word (n : Nat) : (dec n).all isWord = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold dec
    split
    · rename_i h
      simpa using digit_word ⟨n, by omega⟩
    · rename_i h
      rw [List.all_append, ih _ (by omega)]
      simpa using digit_word ⟨n % 10, by omega⟩

theorem readDec_dec (n : Nat) : readDec (dec n) = some n := by
  unfold readDec
  have h : (dec n).isEmpty = false := by simp [dec_ne n]
  rw [h]
  exact digits_dec n

def hexes : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, v => hexes n (v / 16) ++ [digit (v % 16)]

theorem hexes_length (n v : Nat) : (hexes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [hexes, ih]

theorem hexes_word (n v : Nat) : (hexes n v).all isWord = true := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [hexes, List.all_append, ih]
    simpa using digit_word ⟨v % 16, by omega⟩

theorem digits_hexes (n v : Nat) (h : v < 16 ^ n) : digits 16 0 (hexes n v) = some v := by
  induction n generalizing v with
  | zero => have : v = 0 := by simpa using h
            subst this; rfl
  | succ n ih =>
    rw [hexes, digits_snoc, ih (v / 16) (by rw [Nat.pow_succ] at h; omega)]
    simp only [Option.bind_some]
    rw [digits_one 16 _ _ (Nat.mod_lt _ (by decide)) (by decide)]
    congr 1
    omega

def splitDot : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '.' then [] :: splitDot cs
    else match splitDot cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

def joinDot : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: ps => p ++ '.' :: joinDot ps

theorem splitDot_one (p : List Char) (h : '.' ∉ p) : splitDot p = [p] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [splitDot, ite_eq_right (fun e => h.1 e.symm), ih h.2]

theorem splitDot_app (p r : List Char) (h : '.' ∉ p) : splitDot (p ++ '.' :: r) = p :: splitDot r := by
  induction p with
  | nil => simp [splitDot]
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, splitDot, ite_eq_right (fun e => h.1 e.symm), ih h.2]

theorem splitDot_joinDot (ps : List (List Char)) (hn : ps ≠ []) (h : ∀ p ∈ ps, '.' ∉ p) :
    splitDot (joinDot ps) = ps := by
  induction ps with
  | nil => exact absurd rfl hn
  | cons p ps ih =>
    cases ps with
    | nil => exact splitDot_one p (h p List.mem_cons_self)
    | cons q qs =>
      rw [joinDot, splitDot_app _ _ (h p List.mem_cons_self)]
      · rw [ih (List.cons_ne_nil _ _) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      · exact fun e => List.cons_ne_nil _ _ e

def readAll {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a with
    | some b => (readAll f as).map (b :: ·)
    | none => none

theorem readAll_map {α β : Type} (f : α → Option β) (g : β → α) (bs : List β)
    (h : ∀ b ∈ bs, f (g b) = some b) : readAll f (bs.map g) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, readAll, h b List.mem_cons_self]
    simp only
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem map_readAll {α β : Type} (f : α → Option β) (g : β → α) (as : List α) (bs : List β)
    (h : ∀ a b, f a = some b → g b = a) (hr : readAll f as = some bs) : bs.map g = as := by
  induction as generalizing bs with
  | nil => cases hr; rfl
  | cons a as ih =>
    rw [readAll] at hr
    split at hr
    · rename_i b hb
      cases hs : readAll f as with
      | none => rw [hs] at hr; cases hr
      | some cs =>
        rw [hs] at hr
        cases hr
        rw [List.map_cons, h a b hb, ih cs hs]
    · cases hr

end Ptx
