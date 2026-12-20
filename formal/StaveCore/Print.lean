import StaveCore.Print.Tok
import StaveCore.Print.Parse

/-!
# Stave Core: surface syntax

A printer from core ASTs to Stave tokens and a parser back. Parsing inverts printing, so
printing is injective and a printed program means exactly its AST. That the compiler accepts
the rendered text, with the meaning the AST has, is tested, not proved here.

The round trip is proved in the form `parse (print x ++ rest) = some (x, rest)`, for every
`rest` that cannot extend `x`.
-/

namespace StaveCore

/-! ## First tokens -/

/-- The tokens a printed expression can start with. -/
def exprStart : Tok → Bool
  | .lit _ _ | .kTrue | .kFalse | .var _ | .fname _ | .un _ | .lparen | .lbrack => true
  | _ => false

def headOK : List Tok → Bool
  | t :: _ => exprStart t
  | [] => false

theorem headOK_append {l : List Tok} (h : headOK l = true) (r : List Tok) :
    headOK (l ++ r) = true := by
  cases l with
  | nil => simp [headOK] at h
  | cons t l => simpa [headOK] using h

theorem printExpr_headOK : ∀ e : Expr, headOK (printExpr e) = true
  | .lit _ _ => rfl
  | .blit b => by cases b <;> rfl
  | .var _ => rfl
  | .un _ _ => rfl
  | .bin _ _ _ => rfl
  | .cmp _ _ _ => rfl
  | .land _ _ => rfl
  | .lor _ _ => rfl
  | .cast _ _ _ => rfl
  | .ifte _ _ _ => rfl
  | .call _ _ => rfl
  | .arrLit _ => rfl
  | .arrRep _ _ => rfl
  | .index a i => by
    by_cases ha : isChain a = true
    · simp only [printExpr, ha, ite_true, List.append_assoc]
      exact headOK_append (printExpr_headOK a) _
    · simp [printExpr, ha, headOK, exprStart]
  | .len a => by
    by_cases ha : isChain a = true
    · simp only [printExpr, ha, ite_true]
      exact headOK_append (printExpr_headOK a) _
    · simp [printExpr, ha, headOK, exprStart]

theorem printExpr_length_pos (e : Expr) : 0 < (printExpr e).length := by
  have h := printExpr_headOK e
  cases hp : printExpr e with
  | nil => simp [hp, headOK] at h
  | cons t l => simp

theorem headIs_printExpr (e : Expr) (r : List Tok) {c : Tok} (hc : exprStart c = false) :
    headIs c (printExpr e ++ r) = false := by
  have h := headOK_append (printExpr_headOK e) r
  generalize printExpr e ++ r = l at h
  cases l with
  | nil => rfl
  | cons t l =>
    simp only [headIs, decide_eq_false_iff_not]
    rintro rfl
    simp [headOK, hc] at h

theorem kwHead_printExpr (e : Expr) (r : List Tok) : kwHead (printExpr e ++ r) = false := by
  have h := headOK_append (printExpr_headOK e) r
  generalize printExpr e ++ r = l at h
  cases l with
  | nil => rfl
  | cons t l => cases t <;> first | rfl | simp [headOK, exprStart] at h

theorem endsBlock_printExpr (e : Expr) (r : List Tok) :
    endsBlock (printExpr e ++ r) = false := by
  have h := headOK_append (printExpr_headOK e) r
  generalize printExpr e ++ r = l at h
  cases l with
  | nil => simp [headOK] at h
  | cons t l => cases t <;> first | rfl | simp [headOK, exprStart] at h

theorem postK_printList (es : List Expr) {c : Tok} (hc : c = .rparen ∨ c = .rbrack)
    (r : List Tok) : postK (printList false es ++ c :: r) = .stop := by
  cases es with
  | nil => rcases hc with rfl | rfl <;> rfl
  | cons e es => simp [printList]; rfl

theorem parseChain_stop (m : Nat) (acc : Expr) (ts : List Tok) (h : postK ts = .stop) :
    parseChain m acc ts = some (acc, ts) := by
  cases m <;> simp [parseChain, h]

/-! ## Expressions -/

/-! The round trip, with what the parser does after a place: it goes on reading `[i]`s, so
after any tokens it continues as `parseChain` from the place, with at least the fuel the
place did not use. -/

mutual
theorem rtE : ∀ e : Expr,
    (∀ n rest, (printExpr e).length ≤ n → postK rest = .stop →
      parseE n (printExpr e ++ rest) = some (e, rest)) ∧
    (isChain e = true → ∀ n rest, (printExpr e).length ≤ n →
      ∃ m, n ≤ m + (printExpr e).length ∧
        parseE n (printExpr e ++ rest) = parseChain m e rest)
  | .lit t z => by
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printExpr] at hn; omega⟩
    simp [printExpr, parseE]
  | .blit b => by
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printExpr] at hn; omega⟩
    cases b <;> simp [printExpr, parseE]
  | .var x => by
    have hc : ∀ n rest, (printExpr (.var x)).length ≤ n →
        ∃ m, n ≤ m + (printExpr (.var x)).length ∧
          parseE n (printExpr (.var x) ++ rest) = parseChain m (.var x) rest := by
      intro n rest hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printExpr] at hn; omega⟩
      exact ⟨k, by simp [printExpr], by simp [printExpr, parseE]⟩
    refine ⟨fun n rest hn hr => ?_, fun _ => hc⟩
    obtain ⟨m, -, h⟩ := hc n rest hn
    rw [h, parseChain_stop m _ rest hr]
  | .un o e => by
    have he := (rtE e).1
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := he k (.rparen :: rest) (by omega) rfl
    simp [printExpr, parseE, h1]
  | .bin o a b => by
    have ha := (rtE a).1
    have hb := (rtE b).1
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := ha k (.bin o :: (printExpr b ++ .rparen :: rest)) (by omega) rfl
    have h2 := hb k (.rparen :: rest) (by omega) rfl
    simp [printExpr, parseE, h1, h2]
  | .cmp o a b => by
    have ha := (rtE a).1
    have hb := (rtE b).1
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := ha k (.cmp o :: (printExpr b ++ .rparen :: rest)) (by omega) rfl
    have h2 := hb k (.rparen :: rest) (by omega) rfl
    simp [printExpr, parseE, h1, h2]
  | .land a b => by
    have ha := (rtE a).1
    have hb := (rtE b).1
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := ha k (.andand :: (printExpr b ++ .rparen :: rest)) (by omega) rfl
    have h2 := hb k (.rparen :: rest) (by omega) rfl
    simp [printExpr, parseE, h1, h2]
  | .lor a b => by
    have ha := (rtE a).1
    have hb := (rtE b).1
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := ha k (.oror :: (printExpr b ++ .rparen :: rest)) (by omega) rfl
    have h2 := hb k (.rparen :: rest) (by omega) rfl
    simp [printExpr, parseE, h1, h2]
  | .cast c e t => by
    have he := (rtE e).1
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := he k (.cast c :: .ity t :: .rparen :: rest) (by omega) rfl
    simp [printExpr, parseE, h1]
  | .ifte c a b => by
    have hc := (rtE c).1
    have ha := (rtE a).1
    have hb := (rtE b).1
    refine ⟨fun n rest hn hr => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
    have h1 := hc k (.kThen :: (printExpr a ++ .kElse :: (printExpr b ++ .rparen :: rest)))
      (by omega) rfl
    have h2 := ha k (.kElse :: (printExpr b ++ .rparen :: rest)) (by omega) rfl
    have h3 := hb k (.rparen :: rest) (by omega) rfl
    simp [printExpr, parseE, h1, h2, h3, hr]
  | .call f [] => by
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printExpr, printList] at hn; omega⟩
    simp [printExpr, printList, parseE, headIs]
  | .call f (e :: es) => by
    have he := (rtE e).1
    have hl := rtL es
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr, printList] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := he k (printList false es ++ .rparen :: rest) (by omega)
      (postK_printList es (Or.inl rfl) rest)
    have h2 := hl .rparen k rest (Or.inl rfl) (by omega)
    have h0 : headIs .rparen (printExpr e ++ (printList false es ++ .rparen :: rest)) = false :=
      headIs_printExpr _ _ rfl
    simp [printExpr, printList, parseE, h0, h1, h2]
  | .arrLit [] => by
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printExpr, printList] at hn; omega⟩
    simp [printExpr, printList, parseE, headIs]
  | .arrLit (e :: es) => by
    have he := (rtE e).1
    have hl := rtL es
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr, printList] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := he k (printList false es ++ .rbrack :: rest) (by omega)
      (postK_printList es (Or.inr rfl) rest)
    have h2 := hl .rbrack k rest (Or.inr rfl) (by omega)
    have h0 : headIs .rbrack (printExpr e ++ (printList false es ++ .rbrack :: rest)) = false :=
      headIs_printExpr _ _ rfl
    cases es with
    | nil =>
      simp only [printList, List.nil_append] at h1 h2 h0
      simp [printExpr, printList, parseE, h0, h1, h2]
    | cons e' es' =>
      simp only [printList, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append,
        List.append_assoc] at h1 h2 h0
      simp [printExpr, printList, parseE, h0, h1, h2]
  | .arrRep e m => by
    have he := (rtE e).1
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    simp [printExpr] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := he k (.semi :: .num m :: .rbrack :: rest) (by omega) rfl
    have h0 : headIs .rbrack (printExpr e ++ .semi :: .num m :: .rbrack :: rest) = false :=
      headIs_printExpr _ _ rfl
    simp [printExpr, parseE, h0, h1]
  | .index a i => by
    have ha := rtE a
    have hi := (rtE i).1
    by_cases hca : isChain a = true
    · have hch : ∀ n rest, (printExpr (.index a i)).length ≤ n →
          ∃ m, n ≤ m + (printExpr (.index a i)).length ∧
            parseE n (printExpr (.index a i) ++ rest) = parseChain m (.index a i) rest := by
        intro n rest hn
        simp [printExpr, hca] at hn
        obtain ⟨m, hm, h⟩ := ha.2 hca n (.lbrack :: (printExpr i ++ .rbrack :: rest)) (by omega)
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h1 := hi m' (.rbrack :: rest) (by omega) rfl
        refine ⟨m', by simp [printExpr, hca]; omega, ?_⟩
        simp only [printExpr, hca, ite_true, List.append_assoc, List.cons_append,
          List.nil_append]
        rw [h]
        simp [parseChain, postK, h1]
      refine ⟨fun n rest hn hr => ?_, fun _ => hch⟩
      obtain ⟨m, -, h⟩ := hch n rest hn
      rw [h, parseChain_stop m _ rest hr]
    · refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h; exact absurd h hca⟩
      simp [printExpr, hca] at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 := ha.1 k (.rparen :: .lbrack :: (printExpr i ++ .rbrack :: rest)) (by omega) rfl
      have h2 := hi k (.rbrack :: rest) (by omega) rfl
      simp [printExpr, hca, parseE, h1, h2, postK]
  | .len a => by
    have ha := rtE a
    refine ⟨fun n rest hn _ => ?_, fun h => by simp [isChain] at h⟩
    by_cases hca : isChain a = true
    · simp [printExpr, hca] at hn
      obtain ⟨m, -, h⟩ := ha.2 hca n (.dotLen :: rest) (by omega)
      simp only [printExpr, hca, ite_true, List.append_assoc, List.singleton_append]
      rw [h]
      cases m <;> simp [parseChain, postK]
    · simp [printExpr, hca] at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h1 := ha.1 k (.rparen :: .dotLen :: rest) (by omega) rfl
      simp [printExpr, hca, parseE, h1, postK]

theorem rtL : ∀ es : List Expr, ∀ c n rest, (c = .rparen ∨ c = .rbrack) →
    (printList false es).length + 1 ≤ n →
    parseRest n c (printList false es ++ c :: rest) = some (es, rest)
  | [] => by
    intro c n rest _ hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printList] at hn; omega⟩
    simp [printList, parseRest, headIs]
  | e :: es => by
    have he := (rtE e).1
    have hl := rtL es
    intro c n rest hc hn
    simp [printList] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := he k (printList false es ++ c :: rest) (by omega) (postK_printList es hc rest)
    have h2 := hl c k rest hc (by omega)
    rcases hc with rfl | rfl <;> simp [printList, parseRest, headIs, h1, h2]
end

theorem parseE_print (e : Expr) {n : Nat} {rest : List Tok} (hn : (printExpr e).length ≤ n)
    (hr : postK rest = .stop) : parseE n (printExpr e ++ rest) = some (e, rest) :=
  (rtE e).1 n rest hn hr

theorem parseExpr_printExpr (e : Expr) : parseExpr (printExpr e) = some e := by
  have h := parseE_print e (n := (printExpr e).length) (rest := []) (Nat.le_refl _) rfl
  simp only [List.append_nil] at h
  simp [parseExpr, h]

/-! ## Types and places -/

theorem parseTy_print : ∀ (τ : Ty) (n : Nat) (rest : List Tok), (printTy τ).length ≤ n →
    parseTy n (printTy τ ++ rest) = some (τ, rest)
  | .int t, n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printTy] at hn; omega⟩
    simp [printTy, parseTy]
  | .bool, n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printTy] at hn; omega⟩
    simp [printTy, parseTy]
  | .unit, n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printTy] at hn; omega⟩
    simp [printTy, parseTy]
  | .arr τ m, n, rest, hn => by
    simp [printTy] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseTy_print τ k (.semi :: .num m :: .rbrack :: rest) (by omega)
    simp [printTy, parseTy, h1]

theorem toPlace_foldl : ∀ (idx : List Expr) (b : Expr) (x : VarId) (is : List Expr),
    toPlace b = some (x, is) → toPlace (idx.foldl Expr.index b) = some (x, is ++ idx)
  | [], b, x, is, h => by simpa using h
  | i :: idx, b, x, is, h => by
    have h' : toPlace (Expr.index b i) = some (x, is ++ [i]) := by simp [toPlace, h]
    simpa using toPlace_foldl idx (.index b i) x (is ++ [i]) h'

theorem toPlace_mkIdx (x : VarId) (idx : List Expr) : toPlace (mkIdx x idx) = some (x, idx) := by
  simpa [mkIdx] using toPlace_foldl idx (.var x) x [] rfl

/-! ## Statements -/

theorem printStmt_length_pos (s : Stmt) : 0 < (printStmt s).length := by
  cases s with
  | ret e => cases e <;> simp [printStmt]
  | _ => simp [printStmt] <;> omega

theorem endsBlock_printStmt (s : Stmt) (r : List Tok) : endsBlock (printStmt s ++ r) = false := by
  cases s with
  | assign x idx e =>
    simpa [printStmt, List.append_assoc] using
      endsBlock_printExpr (mkIdx x idx) (.assign :: (printExpr e ++ .semi :: r))
  | expr e => simpa [printStmt, List.append_assoc] using endsBlock_printExpr e (.semi :: r)
  | letS x m τ e => cases m <;> rfl
  | ret e => cases e <;> rfl
  | _ => rfl

mutual
theorem rtS : ∀ (s : Stmt) (n : Nat) (rest : List Tok), (printStmt s).length ≤ n →
    parseS n (printStmt s ++ rest) = some (s, rest)
  | .letS x true τ e, n, rest, hn => by
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseTy_print τ k (.assign :: (printExpr e ++ .semi :: rest)) (by omega)
    have h2 := parseE_print e (n := k) (rest := .semi :: rest) (by omega) rfl
    simp [printStmt, parseS, kwHead, stmtKw, parseLet, h1, h2]
  | .letS x false τ e, n, rest, hn => by
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseTy_print τ k (.assign :: (printExpr e ++ .semi :: rest)) (by omega)
    have h2 := parseE_print e (n := k) (rest := .semi :: rest) (by omega) rfl
    simp [printStmt, parseS, kwHead, stmtKw, parseLet, h1, h2]
  | .assign x idx e, n, rest, hn => by
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseE_print (mkIdx x idx) (n := k)
      (rest := .assign :: (printExpr e ++ .semi :: rest)) (by omega) rfl
    have h2 := parseE_print e (n := k) (rest := .semi :: rest) (by omega) rfl
    have h0 := kwHead_printExpr (mkIdx x idx) (.assign :: (printExpr e ++ .semi :: rest))
    simp [printStmt, parseS, parseSimple, h0, h1, h2, toPlace_mkIdx]
  | .expr e, n, rest, hn => by
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseE_print e (n := k) (rest := .semi :: rest) (by omega) rfl
    have h0 := kwHead_printExpr e (.semi :: rest)
    simp [printStmt, parseS, parseSimple, h0, h1]
  | .discard e, n, rest, hn => by
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseE_print e (n := k) (rest := .semi :: rest) (by omega) rfl
    simp [printStmt, parseS, kwHead, stmtKw, h1]
  | .ifte c a b, n, rest, hn => by
    have ha := rtSS a
    have hb := rtSS b
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseE_print c (n := k)
      (rest := .lbrace :: (printStmts a ++ .rbrace :: .kElse :: .lbrace ::
        (printStmts b ++ .rbrace :: rest))) (by omega) rfl
    have h2 := ha k (.rbrace :: .kElse :: .lbrace :: (printStmts b ++ .rbrace :: rest))
      (by omega) rfl
    have h3 := hb k (.rbrace :: rest) (by omega) rfl
    simp [printStmt, parseS, kwHead, stmtKw, h1, h2, h3]
  | .whileS c b, n, rest, hn => by
    have hb := rtSS b
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseE_print c (n := k) (rest := .lbrace :: (printStmts b ++ .rbrace :: rest))
      (by omega) rfl
    have h2 := hb k (.rbrace :: rest) (by omega) rfl
    simp [printStmt, parseS, kwHead, stmtKw, h1, h2]
  | .loopS b, n, rest, hn => by
    have hb := rtSS b
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2 := hb k (.rbrace :: rest) (by omega) rfl
    simp [printStmt, parseS, kwHead, stmtKw, h2]
  | .brk, n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printStmt] at hn; omega⟩
    simp [printStmt, parseS, kwHead, stmtKw]
  | .cont, n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printStmt] at hn; omega⟩
    simp [printStmt, parseS, kwHead, stmtKw]
  | .ret none, n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printStmt] at hn; omega⟩
    simp [printStmt, parseS, kwHead, stmtKw, headIs]
  | .ret (some e), n, rest, hn => by
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseE_print e (n := k) (rest := .semi :: rest) (by omega) rfl
    have h0 : headIs .semi (printExpr e ++ .semi :: rest) = false := headIs_printExpr _ _ rfl
    simp [printStmt, parseS, kwHead, stmtKw, h0, h1]
  | .block b, n, rest, hn => by
    have hb := rtSS b
    simp [printStmt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2 := hb k (.rbrace :: rest) (by omega) rfl
    simp [printStmt, parseS, kwHead, stmtKw, h2]

theorem rtSS : ∀ (ss : List Stmt) (n : Nat) (rest : List Tok), (printStmts ss).length < n →
    endsBlock rest = true → parseSS n (printStmts ss ++ rest) = some (ss, rest)
  | [], n, rest, hn, hr => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printStmts] at hn; omega⟩
    simp [printStmts, parseSS, hr]
  | s :: ss, n, rest, hn, hr => by
    have h1 := rtS s
    have h2 := rtSS ss
    simp [printStmts] at hn
    have hpos := printStmt_length_pos s
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 := h1 k (printStmts ss ++ rest) (by omega)
    have e2 := h2 k rest (by omega) hr
    have h0 := endsBlock_printStmt s (printStmts ss ++ rest)
    simp [printStmts, parseSS, h0, e1, e2]
end

theorem parseStmts_printStmts (ss : List Stmt) : parseStmts (printStmts ss) = some ss := by
  have h := rtSS ss ((printStmts ss).length + 1) [] (Nat.lt_succ_self _) rfl
  simp only [List.append_nil] at h
  simp [parseStmts, h]

/-! ## Fns and programs -/

theorem parseParams_print : ∀ (ps : List (VarId × Ty)) (first : Bool) (n : Nat)
    (rest : List Tok), (printParams first ps).length < n →
    parseParams n first (printParams first ps ++ .rparen :: rest) = some (ps, .rparen :: rest)
  | [], first, n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printParams] at hn; omega⟩
    cases first <;> simp [printParams, parseParams, headIs]
  | (x, τ) :: ps, first, n, rest, hn => by
    simp [printParams] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by cases first <;> simp at hn <;> omega⟩
    have h1 := parseTy_print τ k (printParams false ps ++ .rparen :: rest)
      (by cases first <;> simp at hn <;> omega)
    have h2 := parseParams_print ps false k rest (by cases first <;> simp at hn <;> omega)
    cases first <;> simp [printParams, parseParams, h1, h2]

theorem parseReqs_print : ∀ (cs : List Expr) (n : Nat) (rest : List Tok),
    (printReqs cs).length < n →
    parseReqs n (printReqs cs ++ .lbrace :: rest) = some (cs, .lbrace :: rest)
  | [], n, rest, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printReqs] at hn; omega⟩
    simp [printReqs, parseReqs]
  | c :: cs, n, rest, hn => by
    simp [printReqs] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseE_print c (n := k) (rest := .rparen :: (printReqs cs ++ .lbrace :: rest))
      (by omega) rfl
    have h2 := parseReqs_print cs k rest (by omega)
    simp [printReqs, parseReqs, h1, h2]

theorem headIs_arrow_printReqs (cs : List Expr) (r : List Tok) :
    headIs .arrow (printReqs cs ++ .lbrace :: r) = false := by
  cases cs <;> rfl

theorem parseRet_print (ρ : Ty) (cs : List Expr) (n : Nat) (rest : List Tok)
    (hn : (printRet ρ).length < n) :
    parseRet n (printRet ρ ++ printReqs cs ++ .lbrace :: rest) =
      some (ρ, printReqs cs ++ .lbrace :: rest) := by
  cases ρ with
  | unit => simp [printRet, parseRet, headIs_arrow_printReqs]
  | int t =>
    have h := parseTy_print (.int t) n (printReqs cs ++ .lbrace :: rest)
      (by simp [printRet] at hn; omega)
    simpa [printRet, parseRet, headIs] using h
  | bool =>
    have h := parseTy_print .bool n (printReqs cs ++ .lbrace :: rest)
      (by simp [printRet] at hn; omega)
    simpa [printRet, parseRet, headIs] using h
  | arr τ m =>
    have h := parseTy_print (.arr τ m) n (printReqs cs ++ .lbrace :: rest)
      (by simp [printRet] at hn; omega)
    simpa [printRet, parseRet, headIs, List.append_assoc] using h

theorem parseFn_print (fd : Fn) (n : Nat) (rest : List Tok) (hn : (printFn fd).length ≤ n) :
    parseFn n (printFn fd ++ rest) = some (fd, rest) := by
  obtain ⟨f, isRec, ps, ρ, cs, body⟩ := fd
  have hp := parseParams_print ps true n
    (printRet ρ ++ printReqs cs ++ .lbrace :: (printStmts body ++ .rbrace :: rest))
    (by cases isRec <;> simp [printFn] at hn <;> omega)
  have hr := parseRet_print ρ cs n (printStmts body ++ .rbrace :: rest)
    (by cases isRec <;> simp [printFn] at hn <;> omega)
  have hq := parseReqs_print cs n (printStmts body ++ .rbrace :: rest)
    (by cases isRec <;> simp [printFn] at hn <;> omega)
  have hb := rtSS body n (.rbrace :: rest) (by cases isRec <;> simp [printFn] at hn <;> omega) rfl
  simp only [List.append_assoc] at hp hr
  cases isRec <;> simp [printFn, parseFn, parseFnAfter, hp, hr, hq, hb]

theorem printFn_ne_nil (fd : Fn) : printFn fd ≠ [] := by
  simp [printFn]

theorem parseFns_print : ∀ (fs : List Fn) (n : Nat), (printFns fs).length < n →
    parseFns n (printFns fs) = some (fs, [])
  | [], n, hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp [printFns] at hn; omega⟩
    simp [printFns, parseFns]
  | fd :: fs, n, hn => by
    simp [printFns] at hn
    have hpos : 0 < (printFn fd).length := List.length_pos_iff.mpr (printFn_ne_nil fd)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := parseFn_print fd k (printFns fs) (by omega)
    have h2 := parseFns_print fs k (by omega)
    simp [printFns, parseFns, printFn_ne_nil, h1, h2]

/-- The text names `main` but not its number, so the number is fixed. -/
theorem parseProg_printProg (P : Prog) (h : P.main = 0) : parseProg (printProg P) = some P := by
  obtain ⟨fs, m⟩ := P
  simp only at h
  subst h
  have h1 := parseFns_print fs ((printFns fs).length + 1) (Nat.lt_succ_self _)
  simp [parseProg, printProg, h1]

/-! ## Printing is injective -/

theorem printExpr_injective {e₁ e₂ : Expr} (h : printExpr e₁ = printExpr e₂) : e₁ = e₂ := by
  have h1 := parseExpr_printExpr e₁
  rw [h, parseExpr_printExpr] at h1
  exact (Option.some.inj h1).symm

theorem printStmts_injective {ss₁ ss₂ : List Stmt} (h : printStmts ss₁ = printStmts ss₂) :
    ss₁ = ss₂ := by
  have h1 := parseStmts_printStmts ss₁
  rw [h, parseStmts_printStmts] at h1
  exact (Option.some.inj h1).symm

theorem printProg_injective {P₁ P₂ : Prog} (h₁ : P₁.main = 0) (h₂ : P₂.main = 0)
    (h : printProg P₁ = printProg P₂) : P₁ = P₂ := by
  have h1 := parseProg_printProg P₁ h₁
  rw [h, parseProg_printProg P₂ h₂] at h1
  exact (Option.some.inj h1).symm

end StaveCore
