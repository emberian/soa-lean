import SOA.Solomonoff.Pinsker

set_option autoImplicit false

/-!
# Finite Probability Distributions and Bit-Denominated Information Functionals

This module defines finite probability mass functions `Dist α` together with their canonical
equivalence with Mathlib's `PMF α` (`Dist.equivPMF`), pushforwards, expectations, uniform
distributions over `BitVec n`, marginals and product-marginal distributions (`fstMarginal`,
`sndMarginal`, `Dist.prodMarginal`), and base-2 information functionals (`shannonEntropy`,
`crossEntropy`, `klDiv2`, `mutualInfo2`) along with Gibbs' inequality, Pinsker's inequality in bits
(`pinsker_klDiv2`), and Jensen's inequality (`logb_inv_expect_le_expect_neg_logb`).
-/

namespace SOA.Bounded

open Finset Real

/-- Canonical equivalence `BitVec n ≃ Fin (2 ^ n)`. -/
def bitVecEquivFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := by simp
  right_inv _ := by simp

/-- Computable `Fintype` instance on `BitVec n` via `bitVecEquivFin`. -/
scoped instance instFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) (bitVecEquivFin n).symm

@[simp] theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (bitVecEquivFin n), Fintype.card_fin]

/-- Summing a function over the diagonal of a finite square counts each index once. -/
theorem sum_diag_filter {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [AddCommMonoid R] (f : α × α → R) :
    ∑ p ∈ (univ.filter fun p : α × α => p.1 = p.2), f p = ∑ a, f (a, a) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp

/-- A probability mass function on a finite type `α`. -/
structure Dist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_eq_one : ∑ x, pmf x = 1

namespace Dist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Probability of a finite event `S : Finset α` under `X`. -/
def probSet (X : Dist α) (S : Finset α) : ℝ := ∑ x ∈ S, X.pmf x

/-- Twice the signed difference on any event is bounded by the ℓ¹ distance. -/
theorem two_mul_probSet_sub_le_l1 (P Q : Dist α) (S : Finset α) :
    2 * (P.probSet S - Q.probSet S) ≤ ∑ x, |P.pmf x - Q.pmf x| := by
  classical
  have h (A : Finset α) (X Y : Dist α) :
      X.probSet A - Y.probSet A ≤ ∑ x ∈ A, |X.pmf x - Y.pmf x| := by
    rw [probSet, probSet, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => le_abs_self _
  have compl (X : Dist α) : X.probSet S + X.probSet Sᶜ = 1 :=
    (S.sum_add_sum_compl X.pmf).trans X.sum_eq_one
  have hneg := h Sᶜ Q P
  simp_rw [abs_sub_comm (Q.pmf _) (P.pmf _)] at hneg
  rw [← S.sum_add_sum_compl]
  linarith [h S P Q, compl P, compl Q]

/-- Expected value `E_{x ~ X}[f x]`. -/
def expect (X : Dist α) (f : α → ℝ) : ℝ := ∑ x, X.pmf x * f x

/-- Uniform distribution on `BitVec n`. -/
noncomputable def uniform (n : ℕ) : Dist (BitVec n) where
  pmf _ := (2 : ℝ)⁻¹ ^ n
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]

/-- Pushforward distribution `f(X)` along a deterministic map `f : α → β`. -/
noncomputable def map [DecidableEq β] (f : α → β) (X : Dist α) : Dist β where
  pmf y := ∑ x ∈ univ.filter (fun x => f x = y), X.pmf x
  nonneg _ := Finset.sum_nonneg fun x _ => X.nonneg x
  sum_eq_one :=
    (Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
      (fun _ _ => Finset.mem_univ _) X.pmf).trans X.sum_eq_one

@[simp] theorem uniform_pmf (n : ℕ) (x : BitVec n) :
    (Dist.uniform n).pmf x = (2 : ℝ)⁻¹ ^ n := rfl

@[simp] theorem map_pmf [DecidableEq β] (f : α → β) (X : Dist α) (y : β) :
    (X.map f).pmf y = ∑ x ∈ univ.filter (fun x => f x = y), X.pmf x := rfl

@[simp] theorem expect_const (X : Dist α) (c : ℝ) :
    X.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, X.sum_eq_one, one_mul]

theorem expect_boole (X : Dist α) (p : α → Prop) [DecidablePred p] :
    X.expect (fun x => if p x then (1 : ℝ) else 0) = X.probSet (univ.filter p) := by
  simp [expect, probSet, Finset.sum_filter]

theorem probSet_uniform (n : ℕ) (S : Finset (BitVec n)) :
    (Dist.uniform n).probSet S = (S.card : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  simp [probSet]

theorem expect_uniform (n : ℕ) (f : BitVec n → ℝ) :
    (Dist.uniform n).expect f = (2 : ℝ)⁻¹ ^ n * ∑ x, f x := by
  simp [expect, ← Finset.mul_sum]

theorem expect_pos_of_pos (X : Dist α) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < X.expect f := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < X.pmf x₀ := by
    by_contra hcon; push Not at hcon
    have := Finset.sum_nonpos (s := (univ : Finset α)) fun x _ => hcon x
    linarith [X.sum_eq_one]
  exact Finset.sum_pos' (fun x _ => mul_nonneg (X.nonneg x) (hf x).le)
    ⟨x₀, Finset.mem_univ _, mul_pos hx₀ (hf x₀)⟩

theorem expect_map [DecidableEq β] (f : α → β) (X : Dist α) (g : β → ℝ) :
    (X.map f).expect g = X.expect (g ∘ f) := by
  unfold expect map
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
  rw [Function.comp_apply, (Finset.mem_filter.1 hx).2]

/-- **Law of total expectation over a finite partition**: grouping `g ∘ key` along the fibers
`key⁻¹(b)` expresses `E[g (key x)]` as `∑ b, P(key x = b) * g b`. -/
theorem expect_eq_sum_fiber [DecidableEq β] (D : Dist α) (key : α → β) (g : β → ℝ) :
    D.expect (fun x => g (key x)) =
      ∑ b : β, D.probSet (univ.filter fun x => key x = b) * g b :=
  (D.expect_map key g).symm

@[ext] theorem ext {X Y : Dist α} (h : ∀ x, X.pmf x = Y.pmf x) : X = Y := by
  cases X; cases Y; simp only [mk.injEq]; funext x; exact h x

theorem map_bijective_uniform {n : ℕ} {f : BitVec n → BitVec n}
    (hf : Function.Bijective f) : (Dist.uniform n).map f = Dist.uniform n := by
  refine ext fun y => ?_
  obtain ⟨x, rfl⟩ := hf.2 y
  have hflt : (univ.filter fun x' : BitVec n => f x' = f x) = {x} := by
    ext x'; simp [hf.1.eq_iff]
  simp [hflt]

/-- Convert a finite distribution `Dist α` into Mathlib's `PMF α`. -/
noncomputable def toPMF (X : Dist α) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (X.pmf x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => X.nonneg x), X.sum_eq_one, ENNReal.ofReal_one])

@[simp] theorem toPMF_apply (X : Dist α) (x : α) : X.toPMF x = ENNReal.ofReal (X.pmf x) := rfl

@[simp] theorem toReal_toPMF (X : Dist α) (x : α) : (X.toPMF x).toReal = X.pmf x :=
  ENNReal.toReal_ofReal (X.nonneg x)

/-- Convert Mathlib's `PMF α` on a finite type into `Dist α`. -/
noncomputable def ofPMF (p : PMF α) : Dist α where
  pmf x := (p x).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_eq_one := by
    have hsum : ∑ x : α, p x = 1 := by simpa using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), hsum, ENNReal.toReal_one]

@[simp] theorem ofPMF_pmf (p : PMF α) (x : α) : (ofPMF p).pmf x = (p x).toReal := rfl

/-- Canonical equivalence `Dist α ≃ PMF α` on any finite type `α`. -/
noncomputable def equivPMF (α : Type*) [Fintype α] : Dist α ≃ PMF α where
  toFun := toPMF
  invFun := ofPMF
  left_inv X := ext fun x => ENNReal.toReal_ofReal (X.nonneg x)
  right_inv p := PMF.ext fun x => ENNReal.ofReal_toReal (p.apply_ne_top x)

theorem expect_eq_sum_toPMF (X : Dist α) (f : α → ℝ) :
    X.expect f = ∑ x, (X.toPMF x).toReal * f x := by
  unfold expect
  refine Finset.sum_congr rfl fun x _ => by rw [toReal_toPMF]

theorem expect_ofPMF (p : PMF α) (f : α → ℝ) :
    (ofPMF p).expect f = ∑ x, (p x).toReal * f x := rfl

end Dist

/-! ### Entropy, Cross-Entropy, KL Divergence, Pinsker, and Jensen -/

/-- Shannon entropy `H(X) = ∑_x X(x) log₂ (1 / X(x))` in bits. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (X : Dist α) : ℝ :=
  ∑ x, if X.pmf x = 0 then 0 else X.pmf x * (-Real.logb 2 (X.pmf x))

/-- Cross-entropy `E_{x ~ X}[-log₂ q(x)]` in bits. -/
noncomputable def crossEntropy {α : Type*} [Fintype α] (X : Dist α) (q : α → ℝ) : ℝ :=
  ∑ x, X.pmf x * (-Real.logb 2 (q x))

/-- Base-2 Kullback–Leibler divergence `KL(P ‖ Q) = ∑_x P(x) log₂(P(x) / Q(x))`. -/
noncomputable def klDiv2 {α : Type*} [Fintype α] (P : Dist α) (Q : α → ℝ) : ℝ :=
  ∑ x, P.pmf x * Real.logb 2 (P.pmf x / Q x)

theorem crossEntropy_eq_shannon_add_kl {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ : ∀ x, 0 < P.pmf x → 0 < Q x) :
    crossEntropy P Q = shannonEntropy P + klDiv2 P Q := by
  unfold crossEntropy shannonEntropy klDiv2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (P.nonneg x).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [ite_eq_right hpos.ne']
    have hqx := hQ x hpos
    simp only [Real.logb, Real.log_div hpos.ne' hqx.ne']
    ring

theorem klDiv2_nonneg {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x ≤ 1) (hQpos : ∀ x, 0 < P.pmf x → 0 < Q x) :
    0 ≤ klDiv2 P Q := by
  unfold klDiv2
  simp only [Real.logb, div_eq_mul_inv _ (Real.log 2), ← mul_assoc, ← Finset.sum_mul]
  refine mul_nonneg ?_ (inv_nonneg.2 (Real.log_nonneg (by norm_num)))
  exact SOA.Solomonoff.sum_mul_log_div_nonneg (fun x _ => P.nonneg x) (fun x _ => hQ0 x)
    (fun x _ => hQpos x) (by rwa [P.sum_eq_one])

/-- **Gibbs' inequality in bits**: `H(X) ≤ E_{x ~ X}[-log₂ Q(x)]`. -/
theorem shannonEntropy_le_crossEntropy {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x ≤ 1) (hQpos : ∀ x, 0 < P.pmf x → 0 < Q x) :
    shannonEntropy P ≤ crossEntropy P Q := by
  rw [crossEntropy_eq_shannon_add_kl P hQpos]
  linarith [klDiv2_nonneg P hQ0 hQ1 hQpos]

/-- **Pinsker's inequality in bits (`pinsker_klDiv2`)**, bridging `Dist` / `klDiv2` directly to
`SOA.Solomonoff.sq_sum_abs_sub_le_two_mul_sum_mul_log`: for any finite distribution `P : Dist α`
and subprobability reference `Q` (`Q ≥ 0`, `∑ Q ≤ 1`, `Q > 0` on `supp P`),
`2 * (∑ x, |P.pmf x - Q x|) ^ 2 ≤ (4 * Real.log 2) * klDiv2 P Q`. -/
theorem pinsker_klDiv2 {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x ≤ 1) (hQpos : ∀ x, 0 < P.pmf x → 0 < Q x) :
    2 * (∑ x, |P.pmf x - Q x|) ^ 2 ≤ (4 * Real.log 2) * klDiv2 P Q := by
  have hp := SOA.Solomonoff.sq_sum_abs_sub_le_two_mul_sum_mul_log
    P.nonneg P.sum_eq_one hQ0 hQ1 hQpos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl : ∑ x, P.pmf x * Real.log (P.pmf x / Q x) = Real.log 2 * klDiv2 P Q := by
    unfold klDiv2
    simp only [Real.logb, div_eq_mul_inv _ (Real.log 2), ← mul_assoc, ← Finset.sum_mul]
    rw [mul_comm (Real.log 2), mul_assoc, mul_inv_cancel₀ hlog2.ne', mul_one]
  linarith

theorem shannonEntropy_uniform (n : ℕ) : shannonEntropy (Dist.uniform n) = n := by
  unfold shannonEntropy
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlog : -Real.logb 2 ((2 : ℝ)⁻¹ ^ n) = n := by
    rw [inv_pow, Real.logb_inv, neg_neg, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  simp only [Dist.uniform_pmf, hpos.ne', ↓reduceIte, hlog]
  rw [Finset.sum_const, card_univ, card_bitVec, nsmul_eq_mul, ← mul_assoc,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]

theorem crossEntropy_nonneg {α : Type*} [Fintype α] (X : Dist α) {Q : α → ℝ}
    (hQpos : ∀ x, 0 < X.pmf x → 0 < Q x) (hQ1 : ∀ x, Q x ≤ 1) :
    0 ≤ crossEntropy X Q := by
  refine Finset.sum_nonneg fun x _ => ?_
  rcases (X.nonneg x).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine mul_nonneg hpos.le (neg_nonneg.2 ?_)
    exact Real.logb_nonpos (by norm_num) (hQpos x hpos).le (hQ1 x)

/-- Jensen lower bound for negative binary logarithm: `log₂ (1 / E[ϕ]) ≤ E[-log₂ ϕ]` for any
strictly positive `ϕ` under a distribution `X`. -/
theorem logb_inv_expect_le_expect_neg_logb {α : Type*} [Fintype α] (X : Dist α) {ϕ : α → ℝ}
    (hϕ : ∀ x, 0 < ϕ x) :
    Real.logb 2 (1 / X.expect ϕ) ≤ X.expect (fun x => -Real.logb 2 (ϕ x)) := by
  have hμ_pos : 0 < X.expect ϕ := X.expect_pos_of_pos hϕ
  set μ := X.expect ϕ
  have hpt : ∀ x : α, X.pmf x * (Real.log (ϕ x) - Real.log μ) ≤ X.pmf x * (ϕ x / μ - 1) := by
    intro x
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hϕ x) hμ_pos)
    rw [Real.log_div (hϕ x).ne' hμ_pos.ne'] at hlog
    exact mul_le_mul_of_nonneg_left hlog (X.nonneg x)
  have hsum := Finset.sum_le_sum (s := (univ : Finset α)) fun x _ => hpt x
  have hrhs : ∑ x : α, X.pmf x * (ϕ x / μ - 1) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, div_eq_mul_inv, ← mul_assoc,
      ← Finset.sum_mul, X.sum_eq_one]
    change μ * μ⁻¹ - 1 = 0
    rw [mul_inv_cancel₀ hμ_pos.ne', sub_self]
  rw [hrhs] at hsum
  have hlhs : ∑ x : α, X.pmf x * (Real.log (ϕ x) - Real.log μ) =
      (∑ x : α, X.pmf x * Real.log (ϕ x)) - Real.log μ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, X.sum_eq_one, one_mul]
  rw [hlhs] at hsum
  have hneg_log : -Real.log μ ≤ ∑ x : α, X.pmf x * (-Real.log (ϕ x)) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]; linarith
  have hdiv := div_le_div_of_nonneg_right hneg_log (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [Real.logb, one_div, Real.log_inv]
  refine hdiv.trans_eq ?_
  unfold Dist.expect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Real.logb]; ring

/-! ### Marginals, Product Marginals, and Mutual Information -/

/-- First marginal of a joint distribution on `α × β`. -/
noncomputable def fstMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) (a : α) :
    ℝ :=
  ∑ b : β, XY.pmf (a, b)

/-- Second marginal of a joint distribution on `α × β`. -/
noncomputable def sndMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) (b : β) :
    ℝ :=
  ∑ a : α, XY.pmf (a, b)

theorem fstMarginal_nonneg {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) (a : α) :
    0 ≤ fstMarginal XY a :=
  Finset.sum_nonneg fun b _ => XY.nonneg (a, b)

theorem sndMarginal_nonneg {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) (b : β) :
    0 ≤ sndMarginal XY b :=
  Finset.sum_nonneg fun a _ => XY.nonneg (a, b)

theorem sum_fstMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) :
    ∑ a : α, fstMarginal XY a = 1 := by
  unfold fstMarginal
  rw [← Fintype.sum_prod_type, XY.sum_eq_one]

theorem sum_sndMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) :
    ∑ b : β, sndMarginal XY b = 1 := by
  unfold sndMarginal
  rw [Finset.sum_comm, ← Fintype.sum_prod_type, XY.sum_eq_one]

theorem pmf_le_fstMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β))
    (a : α) (b : β) : XY.pmf (a, b) ≤ fstMarginal XY a :=
  Finset.single_le_sum (fun b' _ => XY.nonneg (a, b')) (Finset.mem_univ b)

theorem pmf_le_sndMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β))
    (a : α) (b : β) : XY.pmf (a, b) ≤ sndMarginal XY b :=
  Finset.single_le_sum (fun a' _ => XY.nonneg (a', b)) (Finset.mem_univ a)

/-- Product distribution of the marginals `P_X ⊗ P_Y` of a joint distribution `XY : Dist (α × β)`. -/
noncomputable def Dist.prodMarginal {α β : Type*} [Fintype α] [Fintype β]
    (XY : Dist (α × β)) : Dist (α × β) where
  pmf ab := fstMarginal XY ab.1 * sndMarginal XY ab.2
  nonneg ab := mul_nonneg (fstMarginal_nonneg XY ab.1) (sndMarginal_nonneg XY ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_fstMarginal, sum_sndMarginal, mul_one]

@[simp] theorem Dist.prodMarginal_pmf {α β : Type*} [Fintype α] [Fintype β]
    (XY : Dist (α × β)) (ab : α × β) :
    (Dist.prodMarginal XY).pmf ab = fstMarginal XY ab.1 * sndMarginal XY ab.2 := rfl

theorem Dist.prodMarginal_pos_of_pos {α β : Type*} [Fintype α] [Fintype β]
    (XY : Dist (α × β)) {ab : α × β} (h : 0 < XY.pmf ab) :
    0 < (Dist.prodMarginal XY).pmf ab :=
  mul_pos (lt_of_lt_of_le h (pmf_le_fstMarginal XY ab.1 ab.2))
    (lt_of_lt_of_le h (pmf_le_sndMarginal XY ab.1 ab.2))

/-- Mutual information `I(X ; Y) = KL₂(XY ‖ P_X ⊗ P_Y)` in bits for a finite joint distribution. -/
noncomputable def mutualInfo2 {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) : ℝ :=
  klDiv2 XY (Dist.prodMarginal XY).pmf

theorem mutualInfo2_nonneg {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) :
    0 ≤ mutualInfo2 XY :=
  klDiv2_nonneg XY (Dist.prodMarginal XY).nonneg (Dist.prodMarginal XY).sum_eq_one.le
    (fun _ h => Dist.prodMarginal_pos_of_pos XY h)

end SOA.Bounded

#print axioms SOA.Bounded.Dist.equivPMF
#print axioms SOA.Bounded.pinsker_klDiv2
#print axioms SOA.Bounded.mutualInfo2_nonneg
