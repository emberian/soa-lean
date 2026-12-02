import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TFAE

/-!
# Two-party, two-setting, two-outcome behaviours

The Bell–CHSH scenario: Alice chooses a setting `x : Bool`, Bob a setting `y : Bool`, and each
sees an outcome `a, b : Bool` (read as `±1` through `sgn`). A *behaviour* is a table
`p x y a b = P(a, b | x, y)` of conditional probabilities. This file fixes the vocabulary used by
the rest of `SOA.Bell`:

* `IsBehaviour p`: nonnegative, and a probability distribution for each pair of settings;
* `NoSignalling p`: Alice's marginal does not depend on Bob's setting and conversely;
* `corr p x y`: the correlator `⟨A_x B_y⟩ = ∑ sgn a · sgn b · p x y a b`;
* `chsh p x₀ y₀`: the CHSH expression with the minus sign on the pair `(x₀, y₀)`;
  the eight CHSH inequalities are `|chsh p x₀ y₀| ≤ 2` for the four choices of `(x₀, y₀)`;
* `ch p x₀ y₀`: the Clauser–Horne form used by Fine (1982, eq. (8)), in probabilities;
* `jointMarg J`: the pairwise marginals of a global joint distribution `J a₀ a₁ b₀ b₁` of the four
  observables `A₀, A₁, B₀, B₁`; `IsGlobalJoint p J` says that they return `p`;
* `prBox`: the Popescu–Rohrlich box.

## Main results

* `chsh_eq_two_add_four_mul_ch`: under no-signalling, `chsh p x₀ y₀ = 2 + 4 · ch p x₀ y₀`, so the
  eight CHSH inequalities in correlators are Fine's eight Bell/CH inequalities
  `-1 ≤ ch p x₀ y₀ ≤ 0` (`abs_chsh_le_two_iff`).
* `prBox_isBehaviour`, `prBox_noSignalling`, `chsh_prBox`: the PR box is a no-signalling
  behaviour with CHSH value `4`, the algebraic maximum (`abs_chsh_le_four`).

## Fidelity

* Fine (1982) phrases everything for "a correlation experiment" with well-defined single and
  pair probabilities `P(A), P(B), P(AB), …`; well-defined single marginals are exactly
  `NoSignalling`. His inequality (8) reads
  `-1 ≤ P(AB) + P(AB') + P(A'B') - P(A'B) - P(A) - P(B') ≤ 0`, the case `x₀ = A'`, `y₀ = B` of
  `ch`; his remaining seven come from swapping `A ↔ A'` and/or `B ↔ B'` and are the other
  `(x₀, y₀)`. The correlator form `|⟨AB⟩ + ⟨AB'⟩ + ⟨A'B⟩ - ⟨A'B'⟩| ≤ 2` is CHSH (1969).
* Negative test: the identity `chsh = 2 + 4 ch` needs no-signalling (`ch` uses Alice's marginal
  at Bob's setting `false`). `chsh_ne_two_add_four_mul_ch_of_signalling` exhibits a signalling
  behaviour for which it fails.

## References

* J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Proposed experiment to test local
  hidden-variable theories*, Phys. Rev. Lett. 23 (1969) 880–884, doi:10.1103/PhysRevLett.23.880
  (metadata verified via Crossref; the inequality is quoted as in Fine and Hall).
* A. Fine, *Hidden variables, joint probability, and the Bell inequalities*, Phys. Rev. Lett. 48
  (1982) 291–295, doi:10.1103/PhysRevLett.48.291 (read: author's copy, OCR).
* S. Popescu, D. Rohrlich, *Quantum nonlocality as an axiom*, Found. Phys. 24 (1994) 379–385,
  doi:10.1007/BF02058098 (metadata verified via Crossref; the box is quoted as in Hall 2011, §III).
-/

namespace SOA.Bell

open Finset

/-- The `±1` value of an outcome: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl

/-- A table of conditional probabilities `p x y a b = P(a, b | x, y)`. -/
abbrev Table := Bool → Bool → Bool → Bool → ℝ

/-- `p` is a behaviour: for each pair of settings, a probability distribution on outcomes. -/
def IsBehaviour (p : Table) : Prop :=
  (∀ x y a b, 0 ≤ p x y a b) ∧ ∀ x y, ∑ a, ∑ b, p x y a b = 1

/-- No-signalling: Alice's marginal is independent of Bob's setting and conversely. -/
def NoSignalling (p : Table) : Prop :=
  (∀ x a, ∑ b, p x false a b = ∑ b, p x true a b) ∧
    ∀ y b, ∑ a, p false y a b = ∑ a, p true y a b

/-- Alice's marginal `P(A_x = a)` (read at Bob's setting `false`; any setting under
no-signalling). -/
def margA (p : Table) (x a : Bool) : ℝ := ∑ b, p x false a b

/-- Bob's marginal `P(B_y = b)` (read at Alice's setting `false`). -/
def margB (p : Table) (y b : Bool) : ℝ := ∑ a, p false y a b

/-- The correlator `⟨A_x B_y⟩`. -/
def corr (p : Table) (x y : Bool) : ℝ := ∑ a, ∑ b, sgn a * sgn b * p x y a b

/-- The sign pattern of a CHSH expression: `-1` on `(x₀, y₀)`, `+1` elsewhere. -/
def chshSign (x₀ y₀ x y : Bool) : ℝ := if x = x₀ ∧ y = y₀ then -1 else 1

/-- The CHSH expression with the minus sign on `(x₀, y₀)`. The canonical
`⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ - ⟨A₁B₁⟩` is `chsh p true true`. -/
def chsh (p : Table) (x₀ y₀ : Bool) : ℝ := ∑ x, ∑ y, chshSign x₀ y₀ x y * corr p x y

/-- Fine's Clauser–Horne form: `∑ ± P(A_x = B_y = +) - P(A_{¬x₀} = +) - P(B_{¬y₀} = +)`. -/
def ch (p : Table) (x₀ y₀ : Bool) : ℝ :=
  (∑ x, ∑ y, chshSign x₀ y₀ x y * p x y true true) - margA p (!x₀) true - margB p (!y₀) true

/-- Selecting the observable for a setting from a tuple `(v₀, v₁)`. -/
def pick (x v₀ v₁ : Bool) : Bool := cond x v₁ v₀

/-- The pairwise marginals of a global joint distribution `J a₀ a₁ b₀ b₁` of the four
observables `A₀, A₁, B₀, B₁`: `P(A_x = a, B_y = b)`. -/
def jointMarg (J : Bool → Bool → Bool → Bool → ℝ) : Table := fun x y a b =>
  ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, if pick x a₀ a₁ = a ∧ pick y b₀ b₁ = b then J a₀ a₁ b₀ b₁ else 0

/-- `J` is a global joint distribution for `p`: nonnegative, with pairwise marginals `p`.
(Normalisation follows from that of `p`.) -/
def IsGlobalJoint (p : Table) (J : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  (∀ a₀ a₁ b₀ b₁, 0 ≤ J a₀ a₁ b₀ b₁) ∧ p = jointMarg J

/-- The Popescu–Rohrlich box: `a ⊕ b = x ∧ y`, each allowed pair with probability `1/2`. -/
noncomputable def prBox : Table := fun x y a b => if (a ^^ b) = (x && y) then 1 / 2 else 0

section lemmas

variable {p : Table}

lemma margA_eq_of_noSignalling (h : NoSignalling p) (x y a : Bool) :
    margA p x a = ∑ b, p x y a b := by
  cases y
  · rfl
  · exact h.1 x a

lemma margB_eq_of_noSignalling (h : NoSignalling p) (x y b : Bool) :
    margB p y b = ∑ a, p x y a b := by
  cases x
  · rfl
  · exact h.2 y b

/-- Under no-signalling the four cells of `p x y` are fixed by `P(A_x=+)`, `P(B_y=+)` and
`P(A_x=+, B_y=+)`. -/
lemma cells_of_noSignalling (hb : IsBehaviour p) (h : NoSignalling p) (x y : Bool) :
    p x y true false = margA p x true - p x y true true ∧
    p x y false true = margB p y true - p x y true true ∧
    p x y false false = 1 - margA p x true - margB p y true + p x y true true := by
  have hA := margA_eq_of_noSignalling h x y true
  have hB := margB_eq_of_noSignalling h x y true
  have ht := hb.2 x y
  simp only [Fintype.sum_bool] at hA hB ht
  refine ⟨by linarith, by linarith, by linarith⟩

lemma corr_eq (x y : Bool) :
    corr p x y = p x y true true - p x y true false - p x y false true + p x y false false := by
  simp [corr]
  ring

/-- **CHSH = 2 + 4 · CH** under no-signalling. -/
theorem chsh_eq_two_add_four_mul_ch (hb : IsBehaviour p) (h : NoSignalling p) (x₀ y₀ : Bool) :
    chsh p x₀ y₀ = 2 + 4 * ch p x₀ y₀ := by
  have c := cells_of_noSignalling hb h
  obtain ⟨c1, c2, c3⟩ := c false false
  obtain ⟨d1, d2, d3⟩ := c false true
  obtain ⟨e1, e2, e3⟩ := c true false
  obtain ⟨f1, f2, f3⟩ := c true true
  have hA1 := margA_eq_of_noSignalling h true false true
  have hB1 := margB_eq_of_noSignalling h false true true
  simp only [Fintype.sum_bool] at hA1 hB1
  cases x₀ <;> cases y₀ <;>
    simp only [chsh, ch, corr_eq, chshSign, Fintype.sum_bool, margA, margB, Bool.not_true,
      Bool.not_false] <;> simp <;> linarith

/-- The eight CHSH inequalities are Fine's eight Bell/CH inequalities. -/
theorem abs_chsh_le_two_iff (hb : IsBehaviour p) (h : NoSignalling p) (x₀ y₀ : Bool) :
    |chsh p x₀ y₀| ≤ 2 ↔ -1 ≤ ch p x₀ y₀ ∧ ch p x₀ y₀ ≤ 0 := by
  rw [chsh_eq_two_add_four_mul_ch hb h, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma abs_corr_le_one (hb : IsBehaviour p) (x y : Bool) : |corr p x y| ≤ 1 := by
  have := hb.2 x y
  have h0 := hb.1 x y
  simp only [Fintype.sum_bool] at this
  rw [corr_eq, abs_le]
  constructor <;> nlinarith [h0 true true, h0 true false, h0 false true, h0 false false]

/-- Every behaviour has `|CHSH| ≤ 4`. -/
theorem abs_chsh_le_four (hb : IsBehaviour p) (x₀ y₀ : Bool) : |chsh p x₀ y₀| ≤ 4 := by
  have h := fun x y => abs_le.1 (abs_corr_le_one hb x y)
  rw [abs_le]
  cases x₀ <;> cases y₀ <;> simp [chsh, chshSign] <;>
    constructor <;> linarith [(h true true).1, (h true true).2, (h true false).1, (h true false).2,
      (h false true).1, (h false true).2, (h false false).1, (h false false).2]

/-- The pairwise marginals, as explicit sums over the two unobserved variables. -/
lemma jointMarg_ff (J : Bool → Bool → Bool → Bool → ℝ) (a b : Bool) :
    jointMarg J false false a b = ∑ a₁, ∑ b₁, J a a₁ b b₁ := by
  cases a <;> cases b <;> simp [jointMarg, pick]

lemma jointMarg_ft (J : Bool → Bool → Bool → Bool → ℝ) (a b : Bool) :
    jointMarg J false true a b = ∑ a₁, ∑ b₀, J a a₁ b₀ b := by
  cases a <;> cases b <;> simp [jointMarg, pick]

lemma jointMarg_tf (J : Bool → Bool → Bool → Bool → ℝ) (a b : Bool) :
    jointMarg J true false a b = ∑ a₀, ∑ b₁, J a₀ a b b₁ := by
  cases a <;> cases b <;> simp [jointMarg, pick]

lemma jointMarg_tt (J : Bool → Bool → Bool → Bool → ℝ) (a b : Bool) :
    jointMarg J true true a b = ∑ a₀, ∑ b₀, J a₀ a b₀ b := by
  cases a <;> cases b <;> simp [jointMarg, pick]

/-- The marginals of a joint distribution never signal. -/
theorem noSignalling_jointMarg (J : Bool → Bool → Bool → Bool → ℝ) :
    NoSignalling (jointMarg J) := by
  constructor <;> intro x a <;> cases x <;> cases a <;>
    simp [jointMarg, pick] <;> ring

end lemmas

section prBox

lemma prBox_isBehaviour : IsBehaviour prBox := by
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · unfold prBox; split_ifs <;> norm_num
  · cases x <;> cases y <;> norm_num [prBox]

lemma prBox_noSignalling : NoSignalling prBox := by
  constructor <;> intro x a <;> cases x <;> cases a <;> simp [prBox]

/-- The PR box reaches the algebraic maximum of the canonical CHSH expression. -/
theorem chsh_prBox : chsh prBox true true = 4 := by
  simp [chsh, chshSign, corr_eq, prBox]
  norm_num

/-- Negative test for `chsh_eq_two_add_four_mul_ch`: without no-signalling it fails. Here Alice
answers `x && y` (she sees Bob's setting) and Bob always answers `true`. -/
theorem chsh_ne_two_add_four_mul_ch_of_signalling :
    ∃ p : Table, IsBehaviour p ∧ ¬ NoSignalling p ∧ chsh p true true ≠ 2 + 4 * ch p true true := by
  refine ⟨fun x y a b => if a = (x && y) ∧ b = true then 1 else 0, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a b; dsimp only; split_ifs <;> norm_num
  · intro x y; cases x <;> cases y <;> simp only [Fintype.sum_bool] <;> norm_num
  · rintro ⟨h, -⟩
    have := h true true
    simp only [Fintype.sum_bool] at this
    norm_num at this
  · simp only [chsh, ch, chshSign, corr_eq, margA, margB, Fintype.sum_bool]
    norm_num

end prBox

end SOA.Bell
