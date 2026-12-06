import Foundation.FirstOrder.Arithmetic.Basic
import Foundation.FirstOrder.Arithmetic.Schemata
import Foundation.FirstOrder.Arithmetic.Induction.Equiv
import Foundation.FirstOrder.LK.Hauptsatz
import SOA.Logic.BoundedLob

set_option autoImplicit false

/-!
# First-Order Arithmetic Syntax Coding, Binary Numerals, and Boolean-Prenex Rank

Provides the syntactic foundation for resource-bounded first-order Peano Arithmetic (`𝗣𝗔`) and
`𝗜𝚺₁`:

1. **Binary Numerals (`bnum`)**: `O(log₂ n)`-size closed `ℒₒᵣ`-terms representing `n : ℕ`
   faithfully in every `ORingStructure V`.
2. **Prefix-Free Base-32 Polish Coding (`toksOfTerm`, `toksOfForm`, `sentCode`)**:
   injective Gödel numbering with strictly linear bit-length `Nat.log2 (sentCode σ) ≤ 5 * |σ|`,
   involution negation `toksOfForm (∼φ) = (toksOfForm φ).map flipTok`, and `O(log₂ n)` code
   length for binary numerals.
3. **Single-Occurrence Parameter Wrappers (`wrapParams1`, `wrapParams2`, `wrapParams3`)**:
   ensuring that substituting binary numerals into fixed templates increases token length by
   only `O(∑ log₂ nᵢ)` with zero exponential duplication.
4. **Boolean-Prenex Hierarchy Rank (`bpRank`, `sigRank`, `piRank`)**:
   exact decidable rank matching `ℬ[<, ℒₒᵣ].Closure` at rank `0`, containing all `𝗣𝗔⁻` and
   `𝗜𝚺₁` axioms at rank `≤ 3`, and preserved under subformulas of cut-free `LK` derivations.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SOA.Logic.BoundedLob

/-! ### 1. Binary Numerals in `ℒₒᵣ` -/

/-- Auxiliary binary numeral term builder (at any bound-variable arity `n`).
Uses `0`, `1`, `(1 + 1) * bnum m`, and `(1 + 1) * bnum m + 1` so `bnum k` has `O(log₂ k)` tokens. -/
def bnumAux {ξ : Type*} {n : ℕ} : ℕ → Semiterm ℒₒᵣ ξ n
  | 0 => Semiterm.func Language.Zero.zero ![]
  | 1 => Semiterm.func Language.One.one ![]
  | k + 2 =>
    let q := (k + 2) / 2
    let two : Semiterm ℒₒᵣ ξ n :=
      Semiterm.func Language.Add.add
        ![Semiterm.func Language.One.one ![], Semiterm.func Language.One.one ![]]
    have _hq : q < k + 2 := Nat.div_lt_self (by omega) (by decide)
    let base : Semiterm ℒₒᵣ ξ n :=
      Semiterm.func Language.Mul.mul ![two, bnumAux q]
    if (k + 2) % 2 = 0 then base
    else Semiterm.func Language.Add.add ![base, Semiterm.func Language.One.one ![]]
termination_by k => k

/-- Closed binary numeral term in `ℒₒᵣ` representing `k : ℕ`. -/
def bnum (k : ℕ) : ClosedSemiterm ℒₒᵣ 0 := bnumAux k

/-- Binary numeral term with `n` bound variables (closed: no bound or free vars occur). -/
abbrev bnumAt {ξ : Type*} (n : ℕ) (k : ℕ) : Semiterm ℒₒᵣ ξ n := bnumAux k

lemma bnumAux_zero {ξ : Type*} {n : ℕ} :
    (bnumAux 0 : Semiterm ℒₒᵣ ξ n) = Semiterm.func Language.Zero.zero ![] := by
  rw [bnumAux]

lemma bnumAux_one {ξ : Type*} {n : ℕ} :
    (bnumAux 1 : Semiterm ℒₒᵣ ξ n) = Semiterm.func Language.One.one ![] := by
  rw [bnumAux]

lemma bnumAux_eq_even {ξ : Type*} {n : ℕ} {m : ℕ} (hm : 0 < m) :
    (bnumAux (2 * m) : Semiterm ℒₒᵣ ξ n) =
      Semiterm.func Language.Mul.mul
        ![Semiterm.func Language.Add.add
            ![Semiterm.func Language.One.one ![], Semiterm.func Language.One.one ![]],
          bnumAux m] := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (m' + 1) = (2 * m') + 2 := by omega
  rw [h1, bnumAux]
  have hdiv : (2 * m' + 2) / 2 = m' + 1 := by omega
  have hmod : (2 * m' + 2) % 2 = 0 := by omega
  simp [hdiv, hmod]

lemma bnumAux_eq_odd {ξ : Type*} {n : ℕ} {m : ℕ} (hm : 0 < m) :
    (bnumAux (2 * m + 1) : Semiterm ℒₒᵣ ξ n) =
      Semiterm.func Language.Add.add
        ![Semiterm.func Language.Mul.mul
            ![Semiterm.func Language.Add.add
                ![Semiterm.func Language.One.one ![], Semiterm.func Language.One.one ![]],
              bnumAux m],
          Semiterm.func Language.One.one ![]] := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
  rw [h1, bnumAux]
  have hdiv : (2 * m' + 1 + 2) / 2 = m' + 1 := by omega
  have hmod : (2 * m' + 1 + 2) % 2 = 1 := by omega
  simp [hdiv, hmod]

/-- Rewriting any closed `bnumAux` leaves it invariant. -/
lemma rew_bnumAux {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) (k : ℕ) :
    ω (bnumAux k : Semiterm ℒₒᵣ ξ₁ n₁) = (bnumAux k : Semiterm ℒₒᵣ ξ₂ n₂) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [bnumAux_zero, Rew.func, Matrix.empty_eq]
    | 1 => simp [bnumAux_one, Rew.func, Matrix.empty_eq]
    | k + 2 =>
      have hq' : k / 2 + 1 < k + 2 := by omega
      have ihq := ih (k / 2 + 1) hq'
      conv_lhs => rw [bnumAux]
      conv_rhs => rw [bnumAux]
      split_ifs
      · simp [Rew.func, Matrix.empty_eq, ihq]
      · simp [Rew.func, Matrix.empty_eq, ihq]

/-- Evaluation of `bnumAux k` in any model of `𝗣𝗔⁻` equals `(k : V)` (which on `ℕ` is `k`). -/
theorem bnumAux_val {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {ξ : Type*} {n : ℕ}
    (k : ℕ) (e : Fin n → V) (ε : ξ → V) :
    (bnumAux k : Semiterm ℒₒᵣ ξ n).val e ε = (k : V) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [bnumAux_zero, Semiterm.val_func]
    | 1 => simp [bnumAux_one, Semiterm.val_func]
    | k + 2 =>
      have hq : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have ihq := ih ((k + 2) / 2) hq
      have hdiv : 2 * ((k + 2) / 2) + (k + 2) % 2 = k + 2 := Nat.div_add_mod (k + 2) 2
      conv_lhs => rw [bnumAux]
      split_ifs with hmod
      · have hnat : k + 2 = 2 * ((k + 2) / 2) := by omega
        have hcast : ((k + 2 : ℕ) : V) = ((1 : V) + 1) * (((k + 2) / 2 : ℕ) : V) := by
          conv_lhs => rw [hnat]
          simp [Nat.cast_mul, one_add_one_eq_two]
        have hval :
            (Semiterm.func Language.Mul.mul
              ![Semiterm.func Language.Add.add
                  ![Semiterm.func Language.One.one ![], Semiterm.func Language.One.one ![]],
                bnumAux ((k + 2) / 2)] : Semiterm ℒₒᵣ ξ n).val e ε =
            ((1 : V) + 1) * (((k + 2) / 2 : ℕ) : V) := by
          have ih' : Semiterm.val e ε (bnumAux (k / 2 + 1)) = ↑(k / 2) + 1 := by
            simpa using ih (k / 2 + 1) (by omega)
          simp [Semiterm.val_func, ih']
        exact hval.trans hcast.symm
      · have hnat : k + 2 = 2 * ((k + 2) / 2) + 1 := by omega
        have hcast : ((k + 2 : ℕ) : V) = ((1 : V) + 1) * (((k + 2) / 2 : ℕ) : V) + 1 := by
          conv_lhs => rw [hnat]
          simp [Nat.cast_mul, Nat.cast_add, one_add_one_eq_two]
        have hval :
            (Semiterm.func Language.Add.add
              ![Semiterm.func Language.Mul.mul
                  ![Semiterm.func Language.Add.add
                      ![Semiterm.func Language.One.one ![], Semiterm.func Language.One.one ![]],
                    bnumAux ((k + 2) / 2)],
                Semiterm.func Language.One.one ![]] : Semiterm ℒₒᵣ ξ n).val e ε =
            ((1 : V) + 1) * (((k + 2) / 2 : ℕ) : V) + 1 := by
          have ih' : Semiterm.val e ε (bnumAux (k / 2 + 1)) = ↑(k / 2) + 1 := by
            simpa using ih (k / 2 + 1) (by omega)
          simp [Semiterm.val_func, ih']
        exact hval.trans hcast.symm

/-- Headline evaluation lemma for `bnum` on any model of `𝗣𝗔⁻`. -/
theorem bnum_val (k : ℕ) (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] :
    (bnum k).valb (M := V) ![] = (k : V) :=
  bnumAux_val k ![] Empty.elim

@[simp] theorem bnum_val_nat (k : ℕ) :
    (bnum k).valb (M := ℕ) ![] = k := by
  simpa using bnum_val k ℕ

/-! ### 2. Prefix-Free Base-32 Polish Token Coding -/

/-- Token alphabet `{1..16}` for prefix-free Polish serialization of closed `ℒₒᵣ` terms and
formulas. Notice the formula tokens are arranged in negation-partner pairs:
`7 ↔ 8` (`⊤ ↔ ⊥`), `9 ↔ 10` (`= ↔ ≠`), `11 ↔ 12` (`< ↔ ≮`), `13 ↔ 14` (`⋏ ↔ ⋎`),
`15 ↔ 16` (`∀ ↔ ∃`). -/
def TOK_ZERO  : ℕ := 1
def TOK_ONE   : ℕ := 2
def TOK_ADD   : ℕ := 3
def TOK_MUL   : ℕ := 4
def TOK_BVAR0 : ℕ := 5
def TOK_BVARS : ℕ := 6
def TOK_VERUM : ℕ := 7
def TOK_FALSUM : ℕ := 8
def TOK_EQ    : ℕ := 9
def TOK_NEQ   : ℕ := 10
def TOK_LT    : ℕ := 11
def TOK_NLT   : ℕ := 12
def TOK_AND   : ℕ := 13
def TOK_OR    : ℕ := 14
def TOK_ALL   : ℕ := 15
def TOK_EXS   : ℕ := 16

/-- Base used for numeric encoding of token lists (`32 = 2^5`, strictly above `16`). -/
def TOK_BASE : ℕ := 32

/-- Flip formula polarity token (`7↔8`, `9↔10`, `11↔12`, `13↔14`, `15↔16`), fixing term tokens. -/
def flipTok : ℕ → ℕ
  | 7 => 8
  | 8 => 7
  | 9 => 10
  | 10 => 9
  | 11 => 12
  | 12 => 11
  | 13 => 14
  | 14 => 13
  | 15 => 16
  | 16 => 15
  | t => t

lemma flipTok_term {t : ℕ} (ht : t ≤ 6) : flipTok t = t := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega

lemma flipTok_involutive (t : ℕ) : flipTok (flipTok t) = t := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Unary Polish token list for a bound variable index `k : ℕ`: `k` copies of `TOK_BVARS`
followed by `TOK_BVAR0`. -/
def toksOfBvar : ℕ → List ℕ
  | 0 => [TOK_BVAR0]
  | k + 1 => TOK_BVARS :: toksOfBvar k

/-- Prefix-free Polish token list for a closed `ℒₒᵣ`-semiterm (`ξ = Empty`). -/
def toksOfTerm {n : ℕ} : ClosedSemiterm ℒₒᵣ n → List ℕ
  | #x => toksOfBvar x.val
  | &x => Empty.elim x
  | .func (arity := 0) .zero _ => [TOK_ZERO]
  | .func (arity := 0) .one _ => [TOK_ONE]
  | .func (arity := 2) .add v => TOK_ADD :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))
  | .func (arity := 2) .mul v => TOK_MUL :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))

/-- Prefix-free Polish token list for a closed `ℒₒᵣ`-semiformula (`ξ = Empty`). -/
def toksOfForm : {n : ℕ} → ArithmeticSemisentence n → List ℕ
  | _, ⊤ => [TOK_VERUM]
  | _, ⊥ => [TOK_FALSUM]
  | _, .rel (arity := 2) .eq v => TOK_EQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))
  | _, .rel (arity := 2) .lt v => TOK_LT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))
  | _, .nrel (arity := 2) .eq v => TOK_NEQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))
  | _, .nrel (arity := 2) .lt v => TOK_NLT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))
  | _, φ ⋏ ψ => TOK_AND :: (toksOfForm φ ++ toksOfForm ψ)
  | _, φ ⋎ ψ => TOK_OR :: (toksOfForm φ ++ toksOfForm ψ)
  | _, ∀¹ φ => TOK_ALL :: toksOfForm φ
  | _, ∃¹ φ => TOK_EXS :: toksOfForm φ

/-- Token length of a closed `ℒₒᵣ`-sentence. -/
def sentTokLen (σ : ArithmeticSentence) : ℕ := (toksOfForm σ).length

/-- Base-32 little-endian Horner encoding of a token list. -/
def encodeTokens : List ℕ → ℕ
  | [] => 0
  | t :: ts => t + TOK_BASE * encodeTokens ts

/-- Base-32 Gödel number of a closed `ℒₒᵣ`-term. -/
def termCode {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) : ℕ := encodeTokens (toksOfTerm t)

/-- Base-32 Gödel number of a closed `ℒₒᵣ`-sentence. -/
def sentCode (σ : ArithmeticSentence) : ℕ := encodeTokens (toksOfForm σ)

/-! #### Token Range, Negation Flip, and Injectivity -/

lemma toksOfBvar_mem {k t : ℕ} (ht : t ∈ toksOfBvar k) : 1 ≤ t ∧ t ≤ 6 := by
  induction k with
  | zero =>
    simp only [toksOfBvar, List.mem_singleton] at ht
    subst ht; decide
  | succ k ih =>
    simp only [toksOfBvar, List.mem_cons] at ht
    rcases ht with rfl | h
    · decide
    · exact ih h

lemma toksOfTerm_mem {n : ℕ} (u : ClosedSemiterm ℒₒᵣ n) {t : ℕ} (ht : t ∈ toksOfTerm u) :
    1 ≤ t ∧ t ≤ 6 := by
  induction u with
  | bvar x => exact toksOfBvar_mem ht
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      simp only [toksOfTerm, List.mem_singleton] at ht; subst ht; decide
    | 0, .one =>
      simp only [toksOfTerm, List.mem_singleton] at ht; subst ht; decide
    | 2, .add =>
      simp only [toksOfTerm, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h | h
      · decide
      · exact ih 0 h
      · exact ih 1 h
    | 2, .mul =>
      simp only [toksOfTerm, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h | h
      · decide
      · exact ih 0 h
      · exact ih 1 h

lemma toksOfForm_mem {n : ℕ} (φ : ArithmeticSemisentence n) {t : ℕ} (ht : t ∈ toksOfForm φ) :
    1 ≤ t ∧ t ≤ 16 := by
  induction φ with
  | verum => simp only [toksOfForm, List.mem_singleton] at ht; subst ht; decide
  | falsum => simp only [toksOfForm, List.mem_singleton] at ht; subst ht; decide
  | @rel n ar r v =>
    match ar, r with
    | 2, .eq =>
      simp only [toksOfForm, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h | h
      · decide
      · have := toksOfTerm_mem (v 0) h; omega
      · have := toksOfTerm_mem (v 1) h; omega
    | 2, .lt =>
      simp only [toksOfForm, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h | h
      · decide
      · have := toksOfTerm_mem (v 0) h; omega
      · have := toksOfTerm_mem (v 1) h; omega
  | @nrel n ar r v =>
    match ar, r with
    | 2, .eq =>
      simp only [toksOfForm, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h | h
      · decide
      · have := toksOfTerm_mem (v 0) h; omega
      · have := toksOfTerm_mem (v 1) h; omega
    | 2, .lt =>
      simp only [toksOfForm, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h | h
      · decide
      · have := toksOfTerm_mem (v 0) h; omega
      · have := toksOfTerm_mem (v 1) h; omega
  | and φ ψ ihφ ihψ =>
    simp only [toksOfForm, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h | h
    · decide
    · exact ihφ h
    · exact ihψ h
  | or φ ψ ihφ ihψ =>
    simp only [toksOfForm, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | h | h
    · decide
    · exact ihφ h
    · exact ihψ h
  | all φ ih =>
    simp only [toksOfForm, List.mem_cons] at ht
    rcases ht with rfl | h
    · decide
    · exact ih h
  | exs φ ih =>
    simp only [toksOfForm, List.mem_cons] at ht
    rcases ht with rfl | h
    · decide
    · exact ih h

lemma map_flipTok_toksOfTerm {n : ℕ} (u : ClosedSemiterm ℒₒᵣ n) :
    (toksOfTerm u).map flipTok = toksOfTerm u := by
  have h : ∀ l : List ℕ, (∀ t ∈ l, t ≤ 6) → l.map flipTok = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, flipTok_term (hl a (List.mem_cons_self ..)),
        ih (fun t ht => hl t (List.mem_cons_of_mem a ht))]
  exact h _ (fun t ht => (toksOfTerm_mem u ht).2)

/-- Negating an `ℒₒᵣ`-formula flips each token in its Polish serialization pointwise. -/
theorem toksOfForm_neg {n : ℕ} (φ : ArithmeticSemisentence n) :
    toksOfForm (∼φ) = (toksOfForm φ).map flipTok := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | @rel n ar r v =>
    match ar, r with
    | 2, .eq =>
      change TOK_NEQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) =
        flipTok TOK_EQ :: ((toksOfTerm (v 0) ++ toksOfTerm (v 1)).map flipTok)
      rw [List.map_append, map_flipTok_toksOfTerm, map_flipTok_toksOfTerm]; rfl
    | 2, .lt =>
      change TOK_NLT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) =
        flipTok TOK_LT :: ((toksOfTerm (v 0) ++ toksOfTerm (v 1)).map flipTok)
      rw [List.map_append, map_flipTok_toksOfTerm, map_flipTok_toksOfTerm]; rfl
  | @nrel n ar r v =>
    match ar, r with
    | 2, .eq =>
      change TOK_EQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) =
        flipTok TOK_NEQ :: ((toksOfTerm (v 0) ++ toksOfTerm (v 1)).map flipTok)
      rw [List.map_append, map_flipTok_toksOfTerm, map_flipTok_toksOfTerm]; rfl
    | 2, .lt =>
      change TOK_LT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) =
        flipTok TOK_NLT :: ((toksOfTerm (v 0) ++ toksOfTerm (v 1)).map flipTok)
      rw [List.map_append, map_flipTok_toksOfTerm, map_flipTok_toksOfTerm]; rfl
  | and φ ψ ihφ ihψ =>
    change TOK_OR :: (toksOfForm (∼φ) ++ toksOfForm (∼ψ)) =
      flipTok TOK_AND :: ((toksOfForm φ ++ toksOfForm ψ).map flipTok)
    rw [List.map_append, ihφ, ihψ]; rfl
  | or φ ψ ihφ ihψ =>
    change TOK_AND :: (toksOfForm (∼φ) ++ toksOfForm (∼ψ)) =
      flipTok TOK_OR :: ((toksOfForm φ ++ toksOfForm ψ).map flipTok)
    rw [List.map_append, ihφ, ihψ]; rfl
  | all φ ih =>
    change TOK_EXS :: toksOfForm (∼φ) = flipTok TOK_ALL :: (toksOfForm φ).map flipTok
    rw [ih]; rfl
  | exs φ ih =>
    change TOK_ALL :: toksOfForm (∼φ) = flipTok TOK_EXS :: (toksOfForm φ).map flipTok
    rw [ih]; rfl

theorem toksOfForm_imp {n : ℕ} (φ ψ : ArithmeticSemisentence n) :
    toksOfForm (φ 🡒 ψ) = TOK_OR :: ((toksOfForm φ).map flipTok ++ toksOfForm ψ) := by
  change toksOfForm (∼φ ⋎ ψ) = _
  simp [toksOfForm, toksOfForm_neg]

lemma encodeTokens_append (xs ys : List ℕ) :
    encodeTokens (xs ++ ys) = encodeTokens xs + TOK_BASE ^ xs.length * encodeTokens ys := by
  induction xs with
  | nil => simp [encodeTokens]
  | cons x xs ih =>
    simp only [List.cons_append, encodeTokens, ih, List.length_cons, pow_succ]
    ring

lemma encodeTokens_lt {xs : List ℕ} (h : ∀ t ∈ xs, t < TOK_BASE) :
    encodeTokens xs < TOK_BASE ^ xs.length := by
  induction xs with
  | nil => simp [encodeTokens]
  | cons x xs ih =>
    simp only [encodeTokens, List.length_cons, pow_succ]
    have hx : x < TOK_BASE := h x (List.mem_cons_self ..)
    have hxs : encodeTokens xs < TOK_BASE ^ xs.length :=
      ih (fun t ht => h t (List.mem_cons_of_mem x ht))
    have hmul : TOK_BASE * (encodeTokens xs + 1) ≤ TOK_BASE * TOK_BASE ^ xs.length :=
      Nat.mul_le_mul_left TOK_BASE hxs
    have hmul' : TOK_BASE * (encodeTokens xs + 1) = TOK_BASE * encodeTokens xs + TOK_BASE :=
      Nat.mul_add ..
    have hcomm : TOK_BASE * TOK_BASE ^ xs.length = TOK_BASE ^ xs.length * TOK_BASE :=
      Nat.mul_comm _ _
    omega

lemma encodeTokens_inj {xs ys : List ℕ}
    (hx : ∀ t ∈ xs, 1 ≤ t ∧ t < TOK_BASE) (hy : ∀ t ∈ ys, 1 ≤ t ∧ t < TOK_BASE)
    (heq : encodeTokens xs = encodeTokens ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hy1 := (hy y (List.mem_cons_self ..)).1
      simp only [encodeTokens] at heq
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hx1 := (hx x (List.mem_cons_self ..)).1
      simp only [encodeTokens] at heq
      omega
    | cons y ys =>
      have hx' := hx x (List.mem_cons_self ..)
      have hy' := hy y (List.mem_cons_self ..)
      simp only [encodeTokens, TOK_BASE] at heq hx' hy'
      have hxy : x = y := by omega
      have htail : encodeTokens xs = encodeTokens ys := by omega
      subst hxy
      exact congrArg (x :: ·) (ih (fun t ht => hx t (List.mem_cons_of_mem x ht))
        (fun t ht => hy t (List.mem_cons_of_mem x ht)) htail)

/-- Prefix-free injectivity of `toksOfBvar`. -/
lemma toksOfBvar_prefix_inj : ∀ {k₁ k₂ : ℕ} {r₁ r₂ : List ℕ},
    toksOfBvar k₁ ++ r₁ = toksOfBvar k₂ ++ r₂ → k₁ = k₂ ∧ r₁ = r₂
  | 0, 0, _, _, h => by simpa [toksOfBvar] using h
  | 0, _ + 1, _, _, h => by simp [toksOfBvar, TOK_BVAR0, TOK_BVARS] at h
  | _ + 1, 0, _, _, h => by simp [toksOfBvar, TOK_BVAR0, TOK_BVARS] at h
  | k₁ + 1, k₂ + 1, r₁, r₂, h => by
    simp only [toksOfBvar, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hk, hr⟩ := toksOfBvar_prefix_inj h
    exact ⟨congrArg Nat.succ hk, hr⟩

/-- Prefix-free injectivity of `toksOfTerm`. -/
lemma toksOfTerm_prefix_inj {n : ℕ} : ∀ {t₁ t₂ : ClosedSemiterm ℒₒᵣ n} {r₁ r₂ : List ℕ},
    toksOfTerm t₁ ++ r₁ = toksOfTerm t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂
  | #x, #y, r₁, r₂, h => by
    obtain ⟨hxy, hr⟩ := toksOfBvar_prefix_inj h
    exact ⟨congrArg Semiterm.bvar (Fin.ext hxy), hr⟩
  | &x, _, _, _, _ => Empty.elim x
  | _, &y, _, _, _ => Empty.elim y
  | .func (arity := 0) .zero v₁, .func (arity := 0) .zero v₂, r₁, r₂, h => by
    simp only [toksOfTerm, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨by congr; exact Subsingleton.elim v₁ v₂, h⟩
  | .func (arity := 0) .one v₁, .func (arity := 0) .one v₂, r₁, r₂, h => by
    simp only [toksOfTerm, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨by congr; exact Subsingleton.elim v₁ v₂, h⟩
  | .func (arity := 2) .add v₁, .func (arity := 2) .add v₂, r₁, r₂, h => by
    simp only [toksOfTerm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨h0, hrest⟩ := toksOfTerm_prefix_inj h
    obtain ⟨h1, hr⟩ := toksOfTerm_prefix_inj hrest
    refine ⟨?_, hr⟩
    congr 1; funext i; fin_cases i <;> assumption
  | .func (arity := 2) .mul v₁, .func (arity := 2) .mul v₂, r₁, r₂, h => by
    simp only [toksOfTerm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨h0, hrest⟩ := toksOfTerm_prefix_inj h
    obtain ⟨h1, hr⟩ := toksOfTerm_prefix_inj hrest
    refine ⟨?_, hr⟩
    congr 1; funext i; fin_cases i <;> assumption
  | #x, .func (arity := 0) .zero _, _, _, h => by
    cases hx : x.val <;> simp [toksOfTerm, toksOfBvar, hx, TOK_BVAR0, TOK_BVARS, TOK_ZERO] at h
  | #x, .func (arity := 0) .one _, _, _, h => by
    cases hx : x.val <;> simp [toksOfTerm, toksOfBvar, hx, TOK_BVAR0, TOK_BVARS, TOK_ONE] at h
  | #x, .func (arity := 2) .add _, _, _, h => by
    cases hx : x.val <;> simp [toksOfTerm, toksOfBvar, hx, TOK_BVAR0, TOK_BVARS, TOK_ADD] at h
  | #x, .func (arity := 2) .mul _, _, _, h => by
    cases hx : x.val <;> simp [toksOfTerm, toksOfBvar, hx, TOK_BVAR0, TOK_BVARS, TOK_MUL] at h
  | .func (arity := 0) .zero _, #y, _, _, h => by
    cases hy : y.val <;> simp [toksOfTerm, toksOfBvar, hy, TOK_BVAR0, TOK_BVARS, TOK_ZERO] at h
  | .func (arity := 0) .one _, #y, _, _, h => by
    cases hy : y.val <;> simp [toksOfTerm, toksOfBvar, hy, TOK_BVAR0, TOK_BVARS, TOK_ONE] at h
  | .func (arity := 2) .add _, #y, _, _, h => by
    cases hy : y.val <;> simp [toksOfTerm, toksOfBvar, hy, TOK_BVAR0, TOK_BVARS, TOK_ADD] at h
  | .func (arity := 2) .mul _, #y, _, _, h => by
    cases hy : y.val <;> simp [toksOfTerm, toksOfBvar, hy, TOK_BVAR0, TOK_BVARS, TOK_MUL] at h
  | .func (arity := 0) .zero _, .func (arity := 0) .one _, _, _, h => by
    simp [toksOfTerm, TOK_ZERO, TOK_ONE] at h
  | .func (arity := 0) .zero _, .func (arity := 2) .add _, _, _, h => by
    simp [toksOfTerm, TOK_ZERO, TOK_ADD] at h
  | .func (arity := 0) .zero _, .func (arity := 2) .mul _, _, _, h => by
    simp [toksOfTerm, TOK_ZERO, TOK_MUL] at h
  | .func (arity := 0) .one _, .func (arity := 0) .zero _, _, _, h => by
    simp [toksOfTerm, TOK_ZERO, TOK_ONE] at h
  | .func (arity := 0) .one _, .func (arity := 2) .add _, _, _, h => by
    simp [toksOfTerm, TOK_ONE, TOK_ADD] at h
  | .func (arity := 0) .one _, .func (arity := 2) .mul _, _, _, h => by
    simp [toksOfTerm, TOK_ONE, TOK_MUL] at h
  | .func (arity := 2) .add _, .func (arity := 0) .zero _, _, _, h => by
    simp [toksOfTerm, TOK_ZERO, TOK_ADD] at h
  | .func (arity := 2) .add _, .func (arity := 0) .one _, _, _, h => by
    simp [toksOfTerm, TOK_ONE, TOK_ADD] at h
  | .func (arity := 2) .add _, .func (arity := 2) .mul _, _, _, h => by
    simp [toksOfTerm, TOK_ADD, TOK_MUL] at h
  | .func (arity := 2) .mul _, .func (arity := 0) .zero _, _, _, h => by
    simp [toksOfTerm, TOK_ZERO, TOK_MUL] at h
  | .func (arity := 2) .mul _, .func (arity := 0) .one _, _, _, h => by
    simp [toksOfTerm, TOK_ONE, TOK_MUL] at h
  | .func (arity := 2) .mul _, .func (arity := 2) .add _, _, _, h => by
    simp [toksOfTerm, TOK_ADD, TOK_MUL] at h

/-- Prefix-free injectivity of `toksOfForm`. -/
lemma toksOfForm_prefix_inj : ∀ {n : ℕ} {φ₁ φ₂ : ArithmeticSemisentence n} {r₁ r₂ : List ℕ},
    toksOfForm φ₁ ++ r₁ = toksOfForm φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
  intro n φ₁
  induction φ₁ with
  | verum =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | verum => simpa [toksOfForm] using h
    | falsum => simp [toksOfForm, TOK_VERUM, TOK_FALSUM] at h
    | rel r _ => cases r <;> simp [toksOfForm, TOK_VERUM, TOK_EQ, TOK_LT] at h
    | nrel r _ => cases r <;> simp [toksOfForm, TOK_VERUM, TOK_NEQ, TOK_NLT] at h
    | and _ _ => simp [toksOfForm, TOK_VERUM, TOK_AND] at h
    | or _ _ => simp [toksOfForm, TOK_VERUM, TOK_OR] at h
    | all _ => simp [toksOfForm, TOK_VERUM, TOK_ALL] at h
    | exs _ => simp [toksOfForm, TOK_VERUM, TOK_EXS] at h
  | falsum =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | falsum => simpa [toksOfForm] using h
    | verum => simp [toksOfForm, TOK_VERUM, TOK_FALSUM] at h
    | rel r _ => cases r <;> simp [toksOfForm, TOK_FALSUM, TOK_EQ, TOK_LT] at h
    | nrel r _ => cases r <;> simp [toksOfForm, TOK_FALSUM, TOK_NEQ, TOK_NLT] at h
    | and _ _ => simp [toksOfForm, TOK_FALSUM, TOK_AND] at h
    | or _ _ => simp [toksOfForm, TOK_FALSUM, TOK_OR] at h
    | all _ => simp [toksOfForm, TOK_FALSUM, TOK_ALL] at h
    | exs _ => simp [toksOfForm, TOK_FALSUM, TOK_EXS] at h
  | @rel n ar r₁' v₁ =>
    intro φ₂ r₁ r₂ h
    match ar, r₁' with
    | 2, .eq =>
      cases φ₂ with
      | @rel _ ar₂ r₂' v₂ =>
        match ar₂, r₂' with
        | 2, .eq =>
          simp only [toksOfForm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
          obtain ⟨h0, hrest⟩ := toksOfTerm_prefix_inj h
          obtain ⟨h1, hr⟩ := toksOfTerm_prefix_inj hrest
          exact ⟨by congr 1; funext i; fin_cases i <;> assumption, hr⟩
        | 2, .lt => simp [toksOfForm, TOK_EQ, TOK_LT] at h
      | verum => simp [toksOfForm, TOK_EQ, TOK_VERUM] at h
      | falsum => simp [toksOfForm, TOK_EQ, TOK_FALSUM] at h
      | nrel r _ => cases r <;> simp [toksOfForm, TOK_EQ, TOK_NEQ, TOK_NLT] at h
      | and _ _ => simp [toksOfForm, TOK_EQ, TOK_AND] at h
      | or _ _ => simp [toksOfForm, TOK_EQ, TOK_OR] at h
      | all _ => simp [toksOfForm, TOK_EQ, TOK_ALL] at h
      | exs _ => simp [toksOfForm, TOK_EQ, TOK_EXS] at h
    | 2, .lt =>
      cases φ₂ with
      | @rel _ ar₂ r₂' v₂ =>
        match ar₂, r₂' with
        | 2, .lt =>
          simp only [toksOfForm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
          obtain ⟨h0, hrest⟩ := toksOfTerm_prefix_inj h
          obtain ⟨h1, hr⟩ := toksOfTerm_prefix_inj hrest
          exact ⟨by congr 1; funext i; fin_cases i <;> assumption, hr⟩
        | 2, .eq => simp [toksOfForm, TOK_EQ, TOK_LT] at h
      | verum => simp [toksOfForm, TOK_LT, TOK_VERUM] at h
      | falsum => simp [toksOfForm, TOK_LT, TOK_FALSUM] at h
      | nrel r _ => cases r <;> simp [toksOfForm, TOK_LT, TOK_NEQ, TOK_NLT] at h
      | and _ _ => simp [toksOfForm, TOK_LT, TOK_AND] at h
      | or _ _ => simp [toksOfForm, TOK_LT, TOK_OR] at h
      | all _ => simp [toksOfForm, TOK_LT, TOK_ALL] at h
      | exs _ => simp [toksOfForm, TOK_LT, TOK_EXS] at h
  | @nrel n ar r₁' v₁ =>
    intro φ₂ r₁ r₂ h
    match ar, r₁' with
    | 2, .eq =>
      cases φ₂ with
      | @nrel _ ar₂ r₂' v₂ =>
        match ar₂, r₂' with
        | 2, .eq =>
          simp only [toksOfForm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
          obtain ⟨h0, hrest⟩ := toksOfTerm_prefix_inj h
          obtain ⟨h1, hr⟩ := toksOfTerm_prefix_inj hrest
          exact ⟨by congr 1; funext i; fin_cases i <;> assumption, hr⟩
        | 2, .lt => simp [toksOfForm, TOK_NEQ, TOK_NLT] at h
      | verum => simp [toksOfForm, TOK_NEQ, TOK_VERUM] at h
      | falsum => simp [toksOfForm, TOK_NEQ, TOK_FALSUM] at h
      | rel r _ => cases r <;> simp [toksOfForm, TOK_NEQ, TOK_EQ, TOK_LT] at h
      | and _ _ => simp [toksOfForm, TOK_NEQ, TOK_AND] at h
      | or _ _ => simp [toksOfForm, TOK_NEQ, TOK_OR] at h
      | all _ => simp [toksOfForm, TOK_NEQ, TOK_ALL] at h
      | exs _ => simp [toksOfForm, TOK_NEQ, TOK_EXS] at h
    | 2, .lt =>
      cases φ₂ with
      | @nrel _ ar₂ r₂' v₂ =>
        match ar₂, r₂' with
        | 2, .lt =>
          simp only [toksOfForm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
          obtain ⟨h0, hrest⟩ := toksOfTerm_prefix_inj h
          obtain ⟨h1, hr⟩ := toksOfTerm_prefix_inj hrest
          exact ⟨by congr 1; funext i; fin_cases i <;> assumption, hr⟩
        | 2, .eq => simp [toksOfForm, TOK_NEQ, TOK_NLT] at h
      | verum => simp [toksOfForm, TOK_NLT, TOK_VERUM] at h
      | falsum => simp [toksOfForm, TOK_NLT, TOK_FALSUM] at h
      | rel r _ => cases r <;> simp [toksOfForm, TOK_NLT, TOK_EQ, TOK_LT] at h
      | and _ _ => simp [toksOfForm, TOK_NLT, TOK_AND] at h
      | or _ _ => simp [toksOfForm, TOK_NLT, TOK_OR] at h
      | all _ => simp [toksOfForm, TOK_NLT, TOK_ALL] at h
      | exs _ => simp [toksOfForm, TOK_NLT, TOK_EXS] at h
  | and φ ψ ihφ ihψ =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | and φ' ψ' =>
      simp only [toksOfForm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨h1, hrest⟩ := ihφ h
      obtain ⟨h2, hr⟩ := ihψ hrest
      exact ⟨by rw [h1, h2], hr⟩
    | verum => simp [toksOfForm, TOK_AND, TOK_VERUM] at h
    | falsum => simp [toksOfForm, TOK_AND, TOK_FALSUM] at h
    | rel r _ => cases r <;> simp [toksOfForm, TOK_AND, TOK_EQ, TOK_LT] at h
    | nrel r _ => cases r <;> simp [toksOfForm, TOK_AND, TOK_NEQ, TOK_NLT] at h
    | or _ _ => simp [toksOfForm, TOK_AND, TOK_OR] at h
    | all _ => simp [toksOfForm, TOK_AND, TOK_ALL] at h
    | exs _ => simp [toksOfForm, TOK_AND, TOK_EXS] at h
  | or φ ψ ihφ ihψ =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | or φ' ψ' =>
      simp only [toksOfForm, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨h1, hrest⟩ := ihφ h
      obtain ⟨h2, hr⟩ := ihψ hrest
      exact ⟨by rw [h1, h2], hr⟩
    | verum => simp [toksOfForm, TOK_OR, TOK_VERUM] at h
    | falsum => simp [toksOfForm, TOK_OR, TOK_FALSUM] at h
    | rel r _ => cases r <;> simp [toksOfForm, TOK_OR, TOK_EQ, TOK_LT] at h
    | nrel r _ => cases r <;> simp [toksOfForm, TOK_OR, TOK_NEQ, TOK_NLT] at h
    | and _ _ => simp [toksOfForm, TOK_OR, TOK_AND] at h
    | all _ => simp [toksOfForm, TOK_OR, TOK_ALL] at h
    | exs _ => simp [toksOfForm, TOK_OR, TOK_EXS] at h
  | all φ ih =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | all φ' =>
      simp only [toksOfForm, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, hr⟩ := ih h
      exact ⟨by rw [h1], hr⟩
    | verum => simp [toksOfForm, TOK_ALL, TOK_VERUM] at h
    | falsum => simp [toksOfForm, TOK_ALL, TOK_FALSUM] at h
    | rel r _ => cases r <;> simp [toksOfForm, TOK_ALL, TOK_EQ, TOK_LT] at h
    | nrel r _ => cases r <;> simp [toksOfForm, TOK_ALL, TOK_NEQ, TOK_NLT] at h
    | and _ _ => simp [toksOfForm, TOK_ALL, TOK_AND] at h
    | or _ _ => simp [toksOfForm, TOK_ALL, TOK_OR] at h
    | exs _ => simp [toksOfForm, TOK_ALL, TOK_EXS] at h
  | exs φ ih =>
    intro φ₂ r₁ r₂ h
    cases φ₂ with
    | exs φ' =>
      simp only [toksOfForm, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, hr⟩ := ih h
      exact ⟨by rw [h1], hr⟩
    | verum => simp [toksOfForm, TOK_EXS, TOK_VERUM] at h
    | falsum => simp [toksOfForm, TOK_EXS, TOK_FALSUM] at h
    | rel r _ => cases r <;> simp [toksOfForm, TOK_EXS, TOK_EQ, TOK_LT] at h
    | nrel r _ => cases r <;> simp [toksOfForm, TOK_EXS, TOK_NEQ, TOK_NLT] at h
    | and _ _ => simp [toksOfForm, TOK_EXS, TOK_AND] at h
    | or _ _ => simp [toksOfForm, TOK_EXS, TOK_OR] at h
    | all _ => simp [toksOfForm, TOK_EXS, TOK_ALL] at h

theorem sentCode_injective : Function.Injective sentCode := by
  intro σ₁ σ₂ h
  have htoks : toksOfForm σ₁ = toksOfForm σ₂ :=
    encodeTokens_inj
      (fun t ht => by have := toksOfForm_mem σ₁ ht; simp only [TOK_BASE]; omega)
      (fun t ht => by have := toksOfForm_mem σ₂ ht; simp only [TOK_BASE]; omega)
      h
  have := toksOfForm_prefix_inj (r₁ := []) (r₂ := []) (by simpa using htoks)
  exact this.1

/-- Linear bit-length bound: `Nat.log2 (sentCode σ) ≤ 5 * sentTokLen σ`. -/
theorem log2_sentCode_le (σ : ArithmeticSentence) :
    Nat.log2 (sentCode σ) ≤ 5 * sentTokLen σ := by
  have hlt : sentCode σ < 2 ^ (5 * sentTokLen σ) := by
    have h1 : sentCode σ < TOK_BASE ^ sentTokLen σ :=
      encodeTokens_lt fun t ht => by
        have := toksOfForm_mem σ ht; simp only [TOK_BASE]; omega
    have h2 : TOK_BASE ^ sentTokLen σ = 2 ^ (5 * sentTokLen σ) := by
      rw [show TOK_BASE = 2 ^ 5 by rfl, ← pow_mul]
    omega
  by_cases h0 : sentCode σ = 0
  · simp [h0]
  · have := (Nat.log2_lt h0).mpr hlt
    omega

/-- Binary numeral token length is strictly `O(log₂ k)`. -/
theorem bnumAux_tokLen_le {n : ℕ} (k : ℕ) :
    (toksOfTerm (bnumAux k : ClosedSemiterm ℒₒᵣ n)).length ≤ 6 * Nat.log2 k + 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [bnumAux_zero, toksOfTerm]
    | 1 => simp [bnumAux_one, toksOfTerm]
    | k + 2 =>
      have hq_pos : 0 < (k + 2) / 2 := by omega
      have hq_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have ihq := ih ((k + 2) / 2) hq_lt
      have hlog : Nat.log2 ((k + 2) / 2) + 1 ≤ Nat.log2 (k + 2) := by
        have hpow : 2 ^ (Nat.log2 ((k + 2) / 2) + 1) ≤ k + 2 := by
          have := Nat.log2_self_le (show (k + 2) / 2 ≠ 0 by omega)
          rw [pow_succ]; omega
        exact (Nat.le_log2 (by omega)).mpr hpow
      rw [bnumAux]
      split_ifs
      · simp only [toksOfTerm, List.length_cons, List.length_append, List.length_nil,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · simp only [toksOfTerm, List.length_cons, List.length_append, List.length_nil,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        omega

theorem bnum_tokLen_le (k : ℕ) :
    (toksOfTerm (bnum k)).length ≤ 6 * Nat.log2 k + 1 :=
  bnumAux_tokLen_le k

/-- Base-32 code length of `bnum k` is `O(log₂ k)`. -/
theorem log2_termCode_bnum_le (k : ℕ) :
    Nat.log2 (termCode (bnum k)) ≤ 30 * Nat.log2 k + 5 := by
  have hlen := bnum_tokLen_le k
  have hlt : termCode (bnum k) < 2 ^ (5 * (toksOfTerm (bnum k)).length) := by
    have h1 : termCode (bnum k) < TOK_BASE ^ (toksOfTerm (bnum k)).length :=
      encodeTokens_lt fun t ht => by
        have := toksOfTerm_mem (bnum k) ht; simp only [TOK_BASE]; omega
    have h2 : TOK_BASE ^ (toksOfTerm (bnum k)).length =
        2 ^ (5 * (toksOfTerm (bnum k)).length) := by
      rw [show TOK_BASE = 2 ^ 5 by rfl, ← pow_mul]
    omega
  by_cases h0 : termCode (bnum k) = 0
  · simp [h0]
  · have := (Nat.log2_lt h0).mpr hlt
    omega

/-! ### 3. Single-Occurrence Parameter Wrappers -/

/-- Wrap a 1-ary semisentence `θ` so `#0` occurs literally once (`∃ u, u = #0 ∧ θ(u)`). -/
def wrapParams1 (θ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. ∃ u, u = x ∧ !θ u”

/-- Wrap a 2-ary semisentence `θ` so `#0` and `#1` each occur literally once. -/
def wrapParams2 (θ : ArithmeticSemisentence 2) : ArithmeticSemisentence 2 :=
  “x y. ∃ u v, u = x ∧ v = y ∧ !θ u v”

/-- Wrap a 3-ary semisentence `θ` so `#0`, `#1`, `#2` each occur literally once. -/
def wrapParams3 (θ : ArithmeticSemisentence 3) : ArithmeticSemisentence 3 :=
  “x y z. ∃ u v w, u = x ∧ v = y ∧ w = z ∧ !θ u v w”

lemma eval_wrapParams1 {V : Type*} [ORingStructure V] (θ : ArithmeticSemisentence 1)
    (v : Fin 1 → V) :
    V ⊧/v (wrapParams1 θ) ↔ V ⊧/v θ := by
  have hv : ![v 0] = v := by funext i; fin_cases i; rfl
  simp [wrapParams1, hv]

lemma eval_wrapParams2 {V : Type*} [ORingStructure V] (θ : ArithmeticSemisentence 2)
    (v : Fin 2 → V) :
    V ⊧/v (wrapParams2 θ) ↔ V ⊧/v θ := by
  have hv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  simp [wrapParams2, hv]

lemma eval_wrapParams3 {V : Type*} [ORingStructure V] (θ : ArithmeticSemisentence 3)
    (v : Fin 3 → V) :
    V ⊧/v (wrapParams3 θ) ↔ V ⊧/v θ := by
  have hv : ![v 0, v 1, v 2] = v := by funext i; fin_cases i <;> rfl
  simp [wrapParams3, hv]

/-! ### 4. Decidable Boolean-Prenex Hierarchy Rank (`sigRank`, `piRank`, `bpRank`) -/

/-- Decidable syntactic check for `t.Positive` (i.e. `#0` does not occur in `t`). -/
def isPosTerm {ξ : Type*} {n : ℕ} : Semiterm ℒₒᵣ ξ (n + 1) → Bool
  | #x => decide (0 < x.val)
  | &_ => true
  | .func (arity := 0) .zero _ => true
  | .func (arity := 0) .one _ => true
  | .func (arity := 2) .add v => isPosTerm (v 0) && isPosTerm (v 1)
  | .func (arity := 2) .mul v => isPosTerm (v 0) && isPosTerm (v 1)

lemma isPosTerm_iff {ξ : Type*} {n : ℕ} (t : Semiterm ℒₒᵣ ξ (n + 1)) :
    isPosTerm t = true ↔ t.Positive := by
  induction t with
  | bvar x =>
    simp only [isPosTerm, decide_eq_true_eq, Semiterm.Positive.bvar]
    exact Iff.rfl
  | fvar x => simp [isPosTerm]
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => simp [isPosTerm, Semiterm.Positive.func]
    | 0, .one => simp [isPosTerm, Semiterm.Positive.func]
    | 2, .add =>
      simp only [isPosTerm, Bool.and_eq_true, Semiterm.Positive.func, ih]
      exact ⟨fun ⟨h0, h1⟩ i => by fin_cases i <;> assumption, fun h => ⟨h 0, h 1⟩⟩
    | 2, .mul =>
      simp only [isPosTerm, Bool.and_eq_true, Semiterm.Positive.func, ih]
      exact ⟨fun ⟨h0, h1⟩ i => by fin_cases i <;> assumption, fun h => ⟨h 0, h 1⟩⟩

/-- Decidable check for `ℬ[<, ℒₒᵣ].Closure` (`Δ₀` bounded formulas). -/
def isDelta0 {ξ : Type*} : {n : ℕ} → ArithmeticSemiformula ξ n → Bool
  | _, ⊤ => true
  | _, ⊥ => true
  | _, .rel _ _ => true
  | _, .nrel _ _ => true
  | _, φ ⋏ ψ => isDelta0 φ && isDelta0 ψ
  | _, φ ⋎ ψ => isDelta0 φ && isDelta0 ψ
  | _, ∀¹ ((.nrel (arity := 2) .lt v) ⋎ ψ) =>
      match v 0 with
      | #⟨0, _⟩ => isPosTerm (v 1) && isDelta0 ψ
      | _ => false
  | _, ∀¹ _ => false
  | _, ∃¹ ((.rel (arity := 2) .lt v) ⋏ ψ) =>
      match v 0 with
      | #⟨0, _⟩ => isPosTerm (v 1) && isDelta0 ψ
      | _ => false
  | _, ∃¹ _ => false

/-- Joint `(sigRank, piRank)` in the strict boolean-prenex hierarchy:
* `(0, 0)` iff `isDelta0 φ` (`Δ₀` with arbitrary bounded quantifiers);
* `and`/`or` take pointwise `max`;
* unbounded `∀¹ φ` has `pr = max 1 pr(φ), sr = pr + 1`;
* unbounded `∃¹ φ` has `sr = max 1 sr(φ), pr = sr + 1`. -/
def bpRanks {ξ : Type*} : {n : ℕ} → ArithmeticSemiformula ξ n → ℕ × ℕ
  | _, ⊤ => (0, 0)
  | _, ⊥ => (0, 0)
  | _, .rel _ _ => (0, 0)
  | _, .nrel _ _ => (0, 0)
  | _, φ ⋏ ψ =>
      let a := bpRanks φ
      let b := bpRanks ψ
      (max a.1 b.1, max a.2 b.2)
  | _, φ ⋎ ψ =>
      let a := bpRanks φ
      let b := bpRanks ψ
      (max a.1 b.1, max a.2 b.2)
  | _, ∀¹ φ =>
      if isDelta0 (∀¹ φ) then (0, 0)
      else
        let p := max 1 (bpRanks φ).2
        (p + 1, p)
  | _, ∃¹ φ =>
      if isDelta0 (∃¹ φ) then (0, 0)
      else
        let s := max 1 (bpRanks φ).1
        (s, s + 1)

def sigRank {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) : ℕ := (bpRanks φ).1
def piRank {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) : ℕ := (bpRanks φ).2
def bpRank {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) : ℕ := max (sigRank φ) (piRank φ)

lemma isDelta0_iff_closure {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    isDelta0 φ = true ↔ ℬ[<, ℒₒᵣ].Closure φ := by
  constructor
  · induction φ with
    | verum => intro _; exact .verum _
    | falsum => intro _; exact .falsum _
    | rel r v => intro _; exact .rel r v
    | nrel r v => intro _; exact .nrel r v
    | and φ ψ ihφ ihψ =>
      intro h
      simp only [isDelta0, Bool.and_eq_true] at h
      exact .and (ihφ h.1) (ihψ h.2)
    | or φ ψ ihφ ihψ =>
      intro h
      simp only [isDelta0, Bool.and_eq_true] at h
      exact .or (ihφ h.1) (ihψ h.2)
    | all φ ih =>
      intro h
      cases φ with
      | or l r =>
        cases l with
        | @nrel _ ar relSym v =>
          match ar, relSym with
          | 2, .lt =>
            cases hv0 : v 0 with
            | bvar idx =>
              cases idx with
              | mk val hlt =>
                cases val with
                | zero =>
                  simp only [isDelta0, hv0, Bool.and_eq_true] at h
                  have hpos : (v 1).Positive := (isPosTerm_iff (v 1)).mp h.1
                  have hr : ℬ[<, ℒₒᵣ].Closure r :=
                    ((Bounding.Closure.or_iff (ℬ := ℬ[<, ℒₒᵣ])).mp
                      (ih (by simp [isDelta0, h.2]))).2
                  have hv_eq : v = ![#0, v 1] := by
                    funext i; fin_cases i
                    · exact hv0
                    · rfl
                  rw [hv_eq]
                  exact Bounding.Closure.ball (R := Semiformula.Operator.LT.lt)
                    (by rfl) hpos hr
                | succ _ => simp only [isDelta0, hv0] at h; cases h
            | fvar _ => simp only [isDelta0, hv0] at h; cases h
            | func _ _ => simp only [isDelta0, hv0] at h; cases h
          | 2, .eq => simp [isDelta0] at h
        | _ => simp [isDelta0] at h
      | _ => simp [isDelta0] at h
    | exs φ ih =>
      intro h
      cases φ with
      | and l r =>
        cases l with
        | @rel _ ar relSym v =>
          match ar, relSym with
          | 2, .lt =>
            cases hv0 : v 0 with
            | bvar idx =>
              cases idx with
              | mk val hlt =>
                cases val with
                | zero =>
                  simp only [isDelta0, hv0, Bool.and_eq_true] at h
                  have hpos : (v 1).Positive := (isPosTerm_iff (v 1)).mp h.1
                  have hr : ℬ[<, ℒₒᵣ].Closure r :=
                    ((Bounding.Closure.and_iff (ℬ := ℬ[<, ℒₒᵣ])).mp
                      (ih (by simp [isDelta0, h.2]))).2
                  have hv_eq : v = ![#0, v 1] := by
                    funext i; fin_cases i
                    · exact hv0
                    · rfl
                  rw [hv_eq]
                  exact Bounding.Closure.bexs (R := Semiformula.Operator.LT.lt)
                    (by rfl) hpos hr
                | succ _ => simp only [isDelta0, hv0] at h; cases h
            | fvar _ => simp only [isDelta0, hv0] at h; cases h
            | func _ _ => simp only [isDelta0, hv0] at h; cases h
          | 2, .eq => simp [isDelta0] at h
        | _ => simp [isDelta0] at h
      | _ => simp [isDelta0] at h
  · intro h
    induction h with
    | verum _ => rfl
    | falsum _ => rfl
    | rel _ _ => rfl
    | nrel _ _ => rfl
    | and _ _ ih1 ih2 => simp [isDelta0, ih1, ih2]
    | or _ _ ih1 ih2 => simp [isDelta0, ih1, ih2]
    | ball hR ht _ ih =>
      obtain rfl := Set.mem_singleton_iff.mp hR
      have hpos : isPosTerm _ = true := (isPosTerm_iff _).mpr ht
      change (isPosTerm _ && isDelta0 _) = true
      simp [hpos, ih]
    | bexs hR ht _ ih =>
      obtain rfl := Set.mem_singleton_iff.mp hR
      have hpos : isPosTerm _ = true := (isPosTerm_iff _).mpr ht
      change (isPosTerm _ && isDelta0 _) = true
      simp [hpos, ih]

lemma isDelta0_neg {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    isDelta0 (∼φ) = isDelta0 φ := by
  have h1 : isDelta0 (∼φ) = true ↔ isDelta0 φ = true := by
    rw [isDelta0_iff_closure, isDelta0_iff_closure]
    exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩
  cases ha : isDelta0 (∼φ) <;> cases hb : isDelta0 φ <;> simp_all

lemma bpRanks_neg {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    bpRanks (∼φ) = ((bpRanks φ).2, (bpRanks φ).1) := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel _ _ => rfl
  | nrel _ _ => rfl
  | and φ ψ ihφ ihψ =>
    change bpRanks (∼φ ⋎ ∼ψ) = _
    simp only [bpRanks, ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    change bpRanks (∼φ ⋏ ∼ψ) = _
    simp only [bpRanks, ihφ, ihψ]
  | all φ ih =>
    change bpRanks (∃¹ (∼φ)) = _
    have hd : isDelta0 (∃¹ (∼φ)) = isDelta0 (∀¹ φ) := by
      simpa using isDelta0_neg (∀¹ φ)
    simp only [bpRanks, hd, ih]
    split_ifs <;> rfl
  | exs φ ih =>
    change bpRanks (∀¹ (∼φ)) = _
    have hd : isDelta0 (∀¹ (∼φ)) = isDelta0 (∃¹ φ) := by
      simpa using isDelta0_neg (∃¹ φ)
    simp only [bpRanks, hd, ih]
    split_ifs <;> rfl

lemma bpRank_neg {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    bpRank (∼φ) = bpRank φ := by
  simp only [bpRank, sigRank, piRank, bpRanks_neg, max_comm]

lemma bpRanks_zero_iff_isDelta0 {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    bpRanks φ = (0, 0) ↔ isDelta0 φ = true := by
  induction φ with
  | verum => simp [bpRanks, isDelta0]
  | falsum => simp [bpRanks, isDelta0]
  | rel _ _ => simp [bpRanks, isDelta0]
  | nrel _ _ => simp [bpRanks, isDelta0]
  | and φ ψ ihφ ihψ =>
    simp only [bpRanks, isDelta0, Prod.mk.injEq, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ihφ.mp (Prod.ext (by omega) (by omega)), ihψ.mp (Prod.ext (by omega) (by omega))⟩
    · rintro ⟨h1, h2⟩
      have ha := ihφ.mpr h1
      have hb := ihψ.mpr h2
      simp [ha, hb]
  | or φ ψ ihφ ihψ =>
    simp only [bpRanks, isDelta0, Prod.mk.injEq, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ihφ.mp (Prod.ext (by omega) (by omega)), ihψ.mp (Prod.ext (by omega) (by omega))⟩
    · rintro ⟨h1, h2⟩
      have ha := ihφ.mpr h1
      have hb := ihψ.mpr h2
      simp [ha, hb]
  | all φ _ =>
    change (if isDelta0 (∀¹ φ) = true then (0, 0) else _) = (0, 0) ↔ isDelta0 (∀¹ φ) = true
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun heq => by have h1 := congrArg Prod.fst heq; dsimp at h1; omega,
        fun h' => absurd h' h⟩
  | exs φ _ =>
    change (if isDelta0 (∃¹ φ) = true then (0, 0) else _) = (0, 0) ↔ isDelta0 (∃¹ φ) = true
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun heq => by have h2 := congrArg Prod.snd heq; dsimp at h2; omega,
        fun h' => absurd h' h⟩

/-- Every formula with `sigRank φ ≤ 1` lies in `Foundation`'s broad `Σ₁` hierarchy `Hierarchy 𝚺 1`. -/
theorem hierarchy_sigma1_of_sigRank_le_one {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n)
    (h : sigRank φ ≤ 1) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ := by
  induction φ with
  | verum => exact .verum _ _ _
  | falsum => exact .falsum _ _ _
  | rel r v => exact .rel _ _ r v
  | nrel r v => exact .nrel _ _ r v
  | and φ ψ ihφ ihψ =>
    simp only [sigRank, bpRanks, max_le_iff] at h
    exact .and (ihφ h.1) (ihψ h.2)
  | or φ ψ ihφ ihψ =>
    simp only [sigRank, bpRanks, max_le_iff] at h
    exact .or (ihφ h.1) (ihψ h.2)
  | all φ _ =>
    simp only [sigRank, bpRanks] at h
    split_ifs at h with hd
    · exact .bounded _ _ _ ((isDelta0_iff_closure _).mp hd)
    · omega
  | exs φ ih =>
    simp only [sigRank, bpRanks] at h
    split_ifs at h with hd
    · exact .bounded _ _ _ ((isDelta0_iff_closure _).mp hd)
    · exact .exs (ih (by simp only [sigRank]; omega))

/-- Every `PrenexHierarchy 𝚺 1` formula has `sigRank ≤ 1` and `piRank ≤ 2`. -/
theorem bpRanks_of_prenexSigma1 {ξ : Type*} {n : ℕ} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 φ) : sigRank φ ≤ 1 ∧ piRank φ ≤ 2 := by
  rcases h with ⟨ψ, rfl⟩
  have hcl : isDelta0 ψ.matrix.val = true := (isDelta0_iff_closure _).mpr ψ.matrix.bounded
  have h0 : bpRanks ψ.matrix.val = (0, 0) := (bpRanks_zero_iff_isDelta0 _).mpr hcl
  change sigRank (∃¹ ψ.matrix.val) ≤ 1 ∧ piRank (∃¹ ψ.matrix.val) ≤ 2
  simp only [sigRank, piRank, bpRanks, h0]
  split_ifs <;> omega

end SOA.Logic.ArithPA
