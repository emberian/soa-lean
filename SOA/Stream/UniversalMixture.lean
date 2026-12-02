import SOA.Stream.UniversalSemicomputable
import SOA.Stream.Validation

set_option autoImplicit false

/-!
# Hypothesis families inside a universal `M`, weighted by `2^{-K}`

`SOA.Stream.M_eq_tsum_add_residual` puts finitely or countably many machines inside `M U`, each
with the weight `2^{-|w|}` of one chosen code, with no control of the code lengths. This file
controls them. For a universal monotone machine `U` on bits, a prefix machine `V` on an index
type `ι` and a family `φ i` of semimeasures that is lower semicomputable jointly in `i` and the
history,

  `M U h = ∑' i, 2^{-k} * 2^{-V.KP i} * φ i h + ρ h`  for all `h`,

with one constant `k` and a semimeasure `ρ` (`Universal.exists_M_eq_mixture_twoPowNeg_KP_add`).
This is one decomposition of `M U` among many. `V` is an arbitrary prefix machine: the weights
are prefix complexities only when `V` is optimal, and a different `V` gives a different
decomposition of the same `M U`.

The proof mixes the family with the weights `2^{-V.KP i}` (lower semicomputable, with sum at
most `1` by Kraft's inequality), applies Levin's theorem to the mixture and then simulates the
resulting machine in `U`. Levin's theorem is proved here for the binary alphabet only, so all
results about `M U` in this file are for `MonoMachine Bool`.

## Main definitions

* `share ν φ c h = c * φ h / ν h`: the posterior share after `h` of a component `c * φ` of `ν`.
* `componentWeight ν φ`: the supremum of the weights `a` in decompositions `ν = a * φ + ρ` with
  `ρ` a semimeasure. That the supremum is attained is not proved, and for `φ = 0` it is `⊤`.

## Main results

* `Universal.exists_M_eq_mixture_twoPowNeg_KP_add`: the decomposition above.
* `Kernel.IsComputable.exists_monoMachine_M_eq`, `Kernel.IsComputable.exists_M_eq_add`: a
  computable rational stream rule is the semimeasure of a monotone machine, and a component of
  every universal `M` with the weight of one code.

Within one decomposition, members that give a history the same probability keep the ratio of
their weights: that is `posterior_div_posterior_of_eq` (`SOA.Stream.Mixture`) for the mixture
part, and it is not restated here.

## What is not claimed

* **No decomposition-independent weight is computed here.** The weight `2^{-k} * 2^{-V.KP i}`
  belongs to the decomposition that `V` gives; another `V` decomposes the same `M U` with other
  weights. The decomposition-independent `componentWeight` is studied in
  `SOA.Stream.ComponentWeight` and `SOA.Stream.HypothesisWeight`, which proves the lower bound
  `2^{-k} 2^{-V.KP i} ≤ componentWeight (M U) (φ i)` for every family
  (`Universal.exists_isComponent_twoPowNeg_KP`) and a matching upper bound under effective
  separation. A bound `C * 2^{-V.KP i}` cannot hold for an arbitrary family: if `φ i` is the same
  `φ` for every `i` in an infinite index type, the decomposition gives `φ` the weight
  `2^{-k} * ∑' i, 2^{-V.KP i}`, while `2^{-V.KP i}` is not bounded below (Kraft's inequality).

References: Zvonkin–Levin (1970) for Levin's theorem as used in `SOA.Solomonoff.Levin`;
Li–Vitányi, *An Introduction to Kolmogorov Complexity*, §4.5 for mixtures of enumerable
semimeasures (cited from memory, not checked against the text).
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Stream

open SOA.Solomonoff

/-! ### Components of a semimeasure and their shares -/

section Share

variable {α : Type*} {ν φ φ' ρ : List α → ℝ≥0∞} {c c' : ℝ≥0∞} {h : List α}

/-- The posterior share after the history `h` of a component `c * φ` of `ν`. When
`ν = c * φ + ρ`, this is the posterior weight of `φ` in the two-part mixture. -/
noncomputable def share (ν φ : List α → ℝ≥0∞) (c : ℝ≥0∞) (h : List α) : ℝ≥0∞ := c * φ h / ν h

/-- The **component weight** of `φ` in `ν`: the supremum of the weights `a` for which
`ν = a * φ + ρ` with `ρ` a semimeasure. It does not depend on a choice of decomposition; the
weight of any particular decomposition is a lower bound for it (`le_componentWeight`). Nothing
else about it is proved in this file. -/
noncomputable def componentWeight (ν φ : List α → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {a | ∃ ρ : List α → ℝ≥0∞, IsSemimeasure ρ ∧ ∀ h, ν h = a * φ h + ρ h}

/-- The weight of a decomposition is at most the component weight (by definition). -/
theorem le_componentWeight (hρ : IsSemimeasure ρ) (hν : ∀ x, ν x = c * φ x + ρ x) :
    c ≤ componentWeight ν φ :=
  le_sSup ⟨ρ, hρ, hν⟩

theorem share_le_one (hle : c * φ h ≤ ν h) : share ν φ c h ≤ 1 :=
  (ENNReal.div_le_div_right hle _).trans ENNReal.div_self_le_one

/-- The sum of two semimeasures is a semimeasure when its value at the empty history is at most
`1`. -/
theorem IsSemimeasure.add_of_nil_le {μ : List α → ℝ≥0∞} (hμ : IsSemimeasure μ)
    (hρ : IsSemimeasure ρ) (h1 : μ [] + ρ [] ≤ 1) : IsSemimeasure fun h => μ h + ρ h where
  nil_le := h1
  superadditive h s := by
    rw [Finset.sum_add_distrib]
    exact add_le_add (hμ.superadditive h s) (hρ.superadditive h s)

/-- A semimeasure on bits in the form used by Levin's theorem. -/
theorem IsSemimeasure.add_le_bool {ν : List Bool → ℝ≥0∞} (hν : IsSemimeasure ν)
    (x : List Bool) : ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x := by
  have := hν.superadditive x Finset.univ
  rwa [Fintype.sum_bool, add_comm] at this

end Share

/-! ### A jointly lower semicomputable family inside a universal `M` -/

section Universal

variable {ι : Type} [Primcodable ι]

/-- **A hypothesis family inside a universal `M`, weighted by `2^{-V.KP}`.** Let `U` be a universal
monotone machine on bits, `V` a prefix machine on the index type `ι`, and `φ i` semimeasures on
bit strings, lower semicomputable jointly in `i` and the history. Then there are a constant `k`
and a semimeasure `ρ` with

  `M U h = ∑' i, 2^{-k} * 2^{-V.KP i} * φ i h + ρ h`  for every history `h`.

The constant `k` does not depend on `i` or `h`. `V` is arbitrary; for an optimal `V`, `V.KP` is
prefix complexity (`PrefixMachine.exists_optimal`). This is one decomposition of `M U`. Its
weights are lower bounds for `componentWeight (M U) (φ i)`
(`Universal.exists_isComponent_twoPowNeg_KP` in `SOA.Stream.HypothesisWeight`). -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_mixture_twoPowNeg_KP_add
    {U : MonoMachine Bool} (hU : Universal U) (V : PrefixMachine ι)
    {φ : ι → List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable fun p : ι × List Bool => φ p.1 p.2)
    (hsemi : ∀ i, IsSemimeasure (φ i)) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = mixture (fun i => 2⁻¹ ^ k * twoPowNeg (V.KP i)) φ h + ρ h := by
  set ξ : List Bool → ℝ≥0∞ := mixture (fun i => twoPowNeg (V.KP i)) φ with hξdef
  have hξs : IsSemimeasure ξ := isSemimeasure_mixture V.tsum_twoPowNeg_KP_le_one hsemi
  have hξl : LowerSemicomputable ξ :=
    ((V.lowerSemicomputable_twoPowNeg_KP.comp Computable.fst).mul hφ).tsum_fst
  obtain ⟨T, hT⟩ := exists_monoMachine_M_eq_of_ne_nil hξl hξs.nil_le hξs.add_le_bool
  obtain ⟨w, hw⟩ := hU T
  have hle : ∀ h, ξ h ≤ M T h := fun h => by
    rcases eq_or_ne h [] with rfl | hh
    · rw [M_nil]
      exact hξs.nil_le
    · exact (hT h hh).ge
  have hmix : ∀ h, mixture (fun i => 2⁻¹ ^ w.length * twoPowNeg (V.KP i)) φ h =
      2⁻¹ ^ w.length * ξ h := fun h => by
    simp only [hξdef, mixture, mul_assoc]
    rw [ENNReal.tsum_mul_left]
  have hnil := hw.M_eq_add_residual []
  rw [M_nil, M_nil, mul_one] at hnil
  refine ⟨w.length, fun h => residual U (fun _ : Unit => w) h + 2⁻¹ ^ w.length * (M T h - ξ h),
    ⟨?_, fun h s => ?_⟩, fun h => ?_⟩
  · rw [M_nil]
    calc residual U (fun _ : Unit => w) [] + 2⁻¹ ^ w.length * (1 - ξ [])
        ≤ residual U (fun _ : Unit => w) [] + 2⁻¹ ^ w.length := by
          gcongr
          exact (mul_le_mul_right tsub_le_self _).trans (mul_one _).le
      _ = 1 := by rw [add_comm]; exact hnil.symm
  · have hzero : ∀ a, M T (h ++ [a]) - ξ (h ++ [a]) = 0 := fun a => by
      rw [hT _ (by simp), tsub_self]
    simp only [hzero, mul_zero, add_zero]
    exact ((isSemimeasure_residual U _).superadditive h s).trans le_self_add
  · rw [hmix, hw.M_eq_add_residual h, add_left_comm, ← mul_add, add_tsub_cancel_of_le (hle h),
      add_comm]

end Universal

/-! ### Computable kernels inside a universal `M` -/

/-- **A computable rational stream rule is the semimeasure of a monotone machine** (Levin's
theorem; binary alphabet). -/
theorem Kernel.IsComputable.exists_monoMachine_M_eq {κ : Kernel Bool} (hκ : κ.IsComputable) :
    ∃ T : MonoMachine Bool, M T = κ.pathProb :=
  SOA.Solomonoff.exists_monoMachine_M_eq hκ.lowerSemicomputable_pathProb κ.pathProb_nil
    κ.isSemimeasure_pathProb.add_le_bool

/-- **A computable rational stream rule sits inside every universal `M`** with the weight
`2^{-k}` of a code, the rest being a semimeasure (binary alphabet). -/
theorem Kernel.IsComputable.exists_M_eq_add {κ : Kernel Bool} (hκ : κ.IsComputable)
    {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k * κ.pathProb h + ρ h :=
  hU.exists_M_eq_add_of_lowerSemicomputable hκ.lowerSemicomputable_pathProb κ.pathProb_nil
    κ.isSemimeasure_pathProb.add_le_bool

end SOA.Stream
