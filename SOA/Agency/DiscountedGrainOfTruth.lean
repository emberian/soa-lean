import SOA.Agency.GrainOfTruth
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false

/-!
# Discounted continuation values in reflective games

A chronological policy represents its action probabilities by cylinder masses. A deviation
at a history can choose its continuation freely, but its own prefix mass must be positive
for the conditional distribution to be defined. For nonnegative rewards,
`discountedRegret_eq_all_policies` identifies this supremum with the unrestricted one.

`exists_reflective_discounted_epsNash` constructs a profile for every completed world.
`RepeatedGame.exists_discounted_epsNash` treats full monitoring with player-specific
action alphabets and signed rational rewards. Its probability bound is for a round
sampled uniformly among the first T rounds.

## References

* J. Leike, J. Taylor and B. Fallenstein, [A Formal Solution to the Grain of Truth Problem](https://arxiv.org/abs/1609.05058).
* B. Fallenstein, J. Taylor and P. Christiano, [Reflective Oracles: A Foundation for Classical Game Theory](https://arxiv.org/abs/1508.04145).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream
open Nat.Partrec (Code)

variable {A E : Type} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

private def lastPayoff (u : A → E → ℝ) (z : List (A × E)) : ℝ :=
  (z.getLast?.map fun p => u p.1 p.2).getD 0

omit [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E] in
private theorem lastPayoff_bound {u : A → E → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ a e, |u a e| ≤ B) (z : List (A × E)) : |lastPayoff u z| ≤ B := by
  cases hz : z.getLast? with
  | none => simpa [lastPayoff, hz] using hB
  | some p => simpa [lastPayoff, hz] using hu p.1 p.2

/-- Conditional expected payoff at offset `k` (offset zero is the next round). -/
noncomputable def stepExpectedPayoff (u : A → E → ℝ) (μ π : List A → List E → ℝ≥0∞)
    (h : List (A × E)) (k : ℕ) : ℝ :=
  ∑ z ∈ words (A × E) (k + 1), condProb (fun x => (dual μ π x).toReal) h z * lastPayoff u z

/-- Unnormalised geometrically discounted continuation payoff. -/
noncomputable def discountedValue (γ : ℝ) (u : A → E → ℝ) (μ π : List A → List E → ℝ≥0∞)
    (h : List (A × E)) : ℝ :=
  ∑' k : ℕ, γ ^ k * stepExpectedPayoff u μ π h k

/-- The gain available by deviating after the observed history. -/
noncomputable def discountedRegret (γ : ℝ) (u : A → E → ℝ) (μ π : List A → List E → ℝ≥0∞)
    (h : List (A × E)) : ℝ :=
  (⨆ π' : {p : List A → List E → ℝ≥0∞ // IsPolicyMeasure p ∧
      0 < (p (h.map Prod.fst) (h.map Prod.snd)).toReal}, discountedValue γ u μ π'.1 h) -
    discountedValue γ u μ π h

variable {γ B : ℝ} {u : A → E → ℝ} {μ ξ π : List A → List E → ℝ≥0∞}

theorem abs_stepExpectedPayoff_le (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B)
    (hμ : IsChronMeasure μ) (hπ : IsPolicyMeasure π) (h : List (A × E)) (k : ℕ) :
    |stepExpectedPayoff u μ π h k| ≤ B := by
  let p := fun x => (dual μ π x).toReal
  have hp : IsSeqMeasure p := (isMeasure_dual hμ hπ).toReal_isSeqMeasure
  have hn (z) : 0 ≤ condProb p h z := div_nonneg (hp.nonneg _) (hp.nonneg _)
  have hm : ∑ z ∈ words (A × E) (k+1), condProb p h z ≤ 1 := by
    simp only [condProb, ← Finset.sum_div, hp.sum_words_append]
    exact div_self_le_one _
  calc
    _ ≤ ∑ z ∈ words (A × E) (k+1), |condProb p h z * lastPayoff u z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ words (A × E) (k+1), condProb p h z * B := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul, abs_of_nonneg (hn z)]
      exact mul_le_mul_of_nonneg_left (lastPayoff_bound hB hu z) (hn z)
    _ ≤ B := by rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right hm hB).trans_eq (one_mul B)

private theorem summable_payoff (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (hu : ∀ a e, |u a e| ≤ B) (hμ : IsChronMeasure μ) (hπ : IsPolicyMeasure π)
    (h : List (A × E)) : Summable fun k : ℕ => γ ^ k * stepExpectedPayoff u μ π h k := by
  apply ((summable_geometric_of_lt_one hγ hγ').mul_right B).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ _)]
  exact mul_le_mul_of_nonneg_left (abs_stepExpectedPayoff_le hB hu hμ hπ h k) (pow_nonneg hγ _)

/-- Uniform geometric error bound for a finite lookahead, also valid at discount zero. -/
theorem discountedValue_truncation (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (hu : ∀ a e, |u a e| ≤ B) (hμ : IsChronMeasure μ) (hπ : IsPolicyMeasure π)
    (h : List (A × E)) (K : ℕ) :
    |discountedValue γ u μ π h - ∑ k ∈ range K, γ ^ k * stepExpectedPayoff u μ π h k| ≤
      B * γ ^ K / (1 - γ) := by
  have hs := summable_payoff hγ hγ' hB hu hμ hπ h
  rw [discountedValue, ← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hb := (summable_geometric_of_lt_one hγ hγ').mul_right (B * γ ^ K)
  have hle (j : ℕ) : ‖γ ^ (j + K) * stepExpectedPayoff u μ π h (j+K)‖ ≤ γ ^ j * (B * γ ^ K) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ _)]
    calc
      _ ≤ γ ^ (j+K) * B := mul_le_mul_of_nonneg_left
        (abs_stepExpectedPayoff_le hB hu hμ hπ h _) (pow_nonneg hγ _)
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ ∑' j : ℕ, ‖γ ^ (j+K) * stepExpectedPayoff u μ π h (j+K)‖ :=
      norm_tsum_le_tsum_norm (hb.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
    _ ≤ ∑' j : ℕ, γ ^ j * (B * γ ^ K) :=
      (hb.of_nonneg_of_le (fun _ => norm_nonneg _) hle).tsum_le_tsum hle hb
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ hγ']; ring

private theorem discountedValue_nonneg (hγ : 0 ≤ γ) (hu : ∀ a e, 0 ≤ u a e)
    (h : List (A × E)) : 0 ≤ discountedValue γ u μ π h := by
  have hn (z : List (A × E)) : 0 ≤ lastPayoff u z := by
    cases he : z.getLast? with
    | none => simp [lastPayoff,he]
    | some ae => simpa [lastPayoff,he] using hu ae.1 ae.2
  exact tsum_nonneg fun k => mul_nonneg (pow_nonneg hγ k) (sum_nonneg fun z _ =>
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hn z))

private theorem discountedValue_zero_of_null (h : List (A × E)) (hh : (dual μ π h).toReal = 0) :
    discountedValue γ u μ π h = 0 := by
  simp only [discountedValue,stepExpectedPayoff,condProb,hh,div_zero,zero_mul,sum_const_zero,mul_zero,tsum_zero]

/-- For nonnegative bounded rewards the continuation regret at a supported history
also equals the supremum taken over all policy measures, including measures assigning
the observed action prefix mass zero. -/
theorem discountedRegret_eq_all_policies (hγ : 0 ≤ γ) (hg : γ < 1) (hμ : IsChronMeasure μ)
    (hπ : IsPolicyMeasure π) (hB : 0 ≤ B) (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) B)
    (h : List (A × E)) (hp : 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal) :
    discountedRegret γ u μ π h =
      (⨆ p : List A → List E → ℝ≥0∞, ⨆ _ : IsPolicyMeasure p, discountedValue γ u μ p h) -
        discountedValue γ u μ π h := by
  let D := {p : List A → List E → ℝ≥0∞ // IsPolicyMeasure p ∧ 0 < (p (h.map Prod.fst) (h.map Prod.snd)).toReal}
  let V (p : List A → List E → ℝ≥0∞) := discountedValue γ u μ p h
  classical
  let : Nonempty D := ⟨⟨π,hπ,hp⟩⟩
  have hsup {p : List A → List E → ℝ≥0∞} (hm : IsPolicyMeasure p) : V p ≤ B/(1-γ) := by
    have H := discountedValue_truncation hγ hg hB (fun a e => by rw [abs_of_nonneg (hu a e).1]; exact (hu a e).2) hμ hm h 0
    exact (le_abs_self _).trans (by simpa using H)
  have hbd : BddAbove (Set.range (fun d : D => V d.1)) := ⟨_,Set.forall_mem_range.mpr fun d => hsup d.2.1⟩
  have hnonneg : 0 ≤ ⨆ d : D, V d.1 :=
    (discountedValue_nonneg (μ := μ) (π := π) hγ (fun a e => (hu a e).1) h).trans
      (le_ciSup (f := fun d : D => V d.1) hbd (⟨π,hπ,hp⟩ : D))
  have inner (p : List A → List E → ℝ≥0∞) : (⨆ _ : IsPolicyMeasure p, V p) = if IsPolicyMeasure p then V p else 0 := by
    by_cases hm : IsPolicyMeasure p
    · let : Nonempty (IsPolicyMeasure p) := ⟨hm⟩
      simp [hm]
    · let : IsEmpty (IsPolicyMeasure p) := ⟨hm⟩
      simp [hm]
  have hbAll : BddAbove (Set.range fun p : List A → List E → ℝ≥0∞ => ⨆ _ : IsPolicyMeasure p, V p) := by
    refine ⟨B/(1-γ),Set.forall_mem_range.mpr fun p => ?_⟩
    rw [inner]; split
    · exact hsup ‹_›
    · exact div_nonneg hB (sub_nonneg.mpr hg.le)
  change (⨆ d : D, V d.1) - V π = (⨆ p, ⨆ _ : IsPolicyMeasure p, V p) - V π
  congr 1
  apply le_antisymm
  · apply ciSup_le
    intro d
    have H := le_ciSup (f := fun p => ⨆ _ : IsPolicyMeasure p, V p) hbAll d.1
    rwa [inner d.1,ite_eq_left d.2.1] at H
  · apply ciSup_le
    intro p
    rw [inner]
    split
    · rename_i hm
      by_cases hx : 0 < (p (h.map Prod.fst) (h.map Prod.snd)).toReal
      · exact le_ciSup (f := fun d : D => V d.1) hbd (⟨p,hm,hx⟩ : D)
      · have hz := le_antisymm (le_of_not_gt hx) ENNReal.toReal_nonneg
        have hz' : (dual μ p h).toReal = 0 := by rw [dual,ENNReal.toReal_mul,hz,zero_mul]
        exact (discountedValue_zero_of_null h hz').le.trans hnonneg
    · exact hnonneg

/-- Merging along a single trajectory transfers the complete discounted continuation value. -/
theorem tendsto_discountedValue_sub_of_mergesAlong (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B) (hμ : IsChronMeasure μ)
    (hξ : IsChronMeasure ξ) (hπ : IsPolicyMeasure π) {z : ℕ → A × E}
    (hm : MergesAlongSeq (fun h => (dual μ π h).toReal) (fun h => (dual ξ π h).toReal) z) :
    Tendsto (fun t => discountedValue γ u μ π (seqTake z t) -
      discountedValue γ u ξ π (seqTake z t)) atTop (𝓝 0) := by
  let d (t k : ℕ) := γ ^ k * (stepExpectedPayoff u μ π (seqTake z t) k -
    stepExpectedPayoff u ξ π (seqTake z t) k)
  have ht (k : ℕ) : Tendsto (fun t => d t k) atTop (𝓝 0) := by
    have hw (w : List (A × E)) := (hm.tendsto_condWordSeq_sub w).mul_const (lastPayoff u w)
    have hh := tendsto_finsetSum (words (A × E) (k+1)) (fun w _ => hw w)
    simpa [d, stepExpectedPayoff, condProb, condWordSeq, Finset.sum_sub_distrib, sub_mul]
      using hh.const_mul (γ ^ k)
  have hdom (t k : ℕ) : ‖d t k‖ ≤ γ ^ k * (B+B) := by
    dsimp only [d]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (abs_stepExpectedPayoff_le hB hu hμ hπ _ _) (abs_stepExpectedPayoff_le hB hu hξ hπ _ _)))
      (pow_nonneg hγ _)
  have hc := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hγ hγ').mul_right (B+B)) ht (Eventually.of_forall hdom)
  simpa [d, mul_sub, discountedValue, (summable_payoff hγ hγ' hB hu hμ hπ _).tsum_sub
    (summable_payoff hγ hγ' hB hu hξ hπ _)] using hc

/-- A vanishing allowance for suboptimal decisions. The comparison ranges over all
continuations at the history, including mixed and history-dependent deviations. -/
def IsApproxDiscountedBayesOptimal (γ : ℝ) (u : A → E → ℝ) (ξ π : List A → List E → ℝ≥0∞)
    (ε : ℕ → ℝ) : Prop :=
  ∀ h : List (A × E), 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal →
    ∀ p : List A → List E → ℝ≥0∞, IsPolicyMeasure p →
      0 < (p (h.map Prod.fst) (h.map Prod.snd)).toReal →
      discountedValue γ u ξ p h ≤ discountedValue γ u ξ π h + ε h.length

theorem IsApproxDiscountedBayesOptimal.regret_bounds {ε : ℕ → ℝ}
    (ho : IsApproxDiscountedBayesOptimal γ u ξ π ε) (hp : IsPolicyMeasure π)
    {h : List (A × E)} (hs : 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal) :
    discountedRegret γ u ξ π h ∈ Set.Icc 0 (ε h.length) := by
  let C := {p : List A → List E → ℝ≥0∞ // IsPolicyMeasure p ∧
    0 < (p (h.map Prod.fst) (h.map Prod.snd)).toReal}
  let A' : C → ℝ := fun q => discountedValue γ u ξ q.1 h
  let q : C := ⟨π,hp,hs⟩
  let := Nonempty.intro q
  have hub (r : C) : A' r ≤ A' q + ε h.length := ho h hs _ r.2.1 r.2.2
  exact ⟨sub_nonneg.mpr (le_ciSup (f := A') ⟨_, Set.forall_mem_range.mpr hub⟩ q),
    sub_le_iff_le_add'.mpr (ciSup_le hub)⟩

/-- Almost surely, subjective optimality and predictive merging give vanishing subjective
regret plus absolute discounted value-estimation error for each player in a completed game. -/
theorem ae_subjectiveEpsNash_of_discountedBayesOptimal [Nonempty A] [Nonempty E]
    {n : ℕ} (world : Code) (players : Fin n → Code) {O : Query → ℝ}
    (hO : IsReflectiveOracle O) (i : Fin n) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hopt : IsApproxDiscountedBayesOptimal γ u (reflectiveGrainPrior n A E O i)
      (completedPolicy (players i) O) ε) :
    letI : MeasurableSpace (A × E) := ⊤
    let μ := subjEnv (completedJointEnv (A := A) (E := E) world O)
      (fun j => completedPolicy (players j) O) i
    let ξ := reflectiveGrainPrior n A E O i
    let π := completedPolicy (A := A) (E := E) (players i) O
    ∀ᵐ z ∂seqMeasureOf (fun h => (dual μ π h).toReal),
      MergesAlongSeq (fun h => (dual ξ π h).toReal) (fun h => (dual μ π h).toReal) z ∧
      Tendsto (fun t => discountedRegret γ u ξ π (seqTake z t) +
        |discountedValue γ u μ π (seqTake z t) - discountedValue γ u ξ π (seqTake z t)|)
        atTop (𝓝 0) := by
  let : MeasurableSpace (A × E) := ⊤
  intro μ ξ π
  have hμ : IsChronMeasure μ := isChronMeasure_subjEnv (isChronMeasure_completedJointEnv _ _)
    (fun _ => isPolicyMeasure_completedPolicy _ _) i
  have hp : IsPolicyMeasure π := isPolicyMeasure_completedPolicy _ _
  have hx : IsChronMeasure ξ := isChronMeasure_reflectiveGrainPrior _ _ _ _ _
  have hseq := (isMeasure_dual hμ hp).toReal_isSeqMeasure
  let P := seqMeasureOf (fun h => (dual μ π h).toReal)
  have : IsProbabilityMeasure P := hseq.isProbabilityMeasure_seqMeasureOf
  filter_upwards [ae_mergesAlong_reflective_game_completed (A := A) (E := E) world players hO i,
    ae_forall_prefixMassSeq_pos P] with z hm hs
  refine ⟨hm, ?_⟩
  have hb (t : ℕ) : discountedRegret γ u ξ π (seqTake z t) ∈ Set.Icc 0 (ε t) := by
    have ht := hs t
    rw [prefixMassSeq, hseq.seqMeasureOf_real_cylSeq, dual, ENNReal.toReal_mul] at ht
    simpa only [length_seqTake] using hopt.regret_bounds hp (h := seqTake z t)
      (pos_of_mul_pos_left ht ENNReal.toReal_nonneg)
  have hr := squeeze_zero (fun t => (hb t).1) (fun t => (hb t).2) hε
  have he := (tendsto_discountedValue_sub_of_mergesAlong hγ hγ' hB hu hx hμ hp hm).abs
  simpa [abs_sub_comm (discountedValue γ u ξ π _)] using hr.add he

/-- Ratio of the extended cylinder mass to the prefix mass, for a policy or an environment. -/
noncomputable def blockCylinderRatio (π : List A → List E → ℝ≥0∞) (h z : List (A × E)) : ℝ :=
  (π ((h++z).map Prod.fst) ((h++z).map Prod.snd)).toReal /
    (π (h.map Prod.fst) (h.map Prod.snd)).toReal

omit [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E] in
private theorem condProb_dual_factor (μ π : List A → List E → ℝ≥0∞) (h z : List (A × E)) :
    condProb (fun x => (dual μ π x).toReal) h z = blockCylinderRatio π h z * blockCylinderRatio μ h z := by
  simp only [condProb, dual, ENNReal.toReal_mul, blockCylinderRatio]
  ring

omit [Fintype E] [DecidableEq A] [DecidableEq E] in
theorem blockCylinderRatio_le_one_of_policy (hπ : IsPolicyMeasure π) (h z : List (A × E)) :
    blockCylinderRatio π h z ≤ 1 := by
  let m (x : List (A × E)) := π (x.map Prod.fst) (x.map Prod.snd)
  have hm : m (h++z) ≤ m h := by
    induction z using List.reverseRecOn with
    | nil => simp
    | append_singleton z ae ih =>
      apply le_trans _ ih
      simp only [m, ← List.append_assoc, List.map_append, List.map_singleton]
      exact hπ.isPolicy.append_both_le (by simp) _ _
  apply div_le_one_of_le₀ _ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono (hπ.isPolicy.ne_top_of_length_eq (by simp)) hm

/-- A lower bound on exploratory action mass transfers the observed block distance to
every counterfactual policy, including policies that react to intermediate percepts. -/
theorem offPolicy_blockL1Dist_le {π' : List A → List E → ℝ≥0∞} (hπ' : IsPolicyMeasure π')
    (h : List (A × E)) (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hex : ∀ z ∈ words (A × E) K, δ ≤ blockCylinderRatio π h z) :
    blockL1Dist (fun x => (dual μ π' x).toReal) (fun x => (dual ξ π' x).toReal) h K ≤
      δ⁻¹ * blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h K := by
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  unfold blockL1Dist
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  have nonneg (p : List A → List E → ℝ≥0∞) : 0 ≤ blockCylinderRatio p h z :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp only [condProb_dual_factor, ← mul_sub, abs_mul, abs_of_nonneg (nonneg π),
    abs_of_nonneg (nonneg π')]
  calc
    _ = (blockCylinderRatio π' h z * δ) * |blockCylinderRatio μ h z - blockCylinderRatio ξ h z| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hδ.le (blockCylinderRatio_le_one_of_policy hπ' h z)).trans (hex z hz)) (abs_nonneg _)

/-- A bounded terminal payoff tests at most its supremum norm times the block distance. -/
theorem abs_stepExpectedPayoff_sub_le (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B)
    (h : List (A × E)) (k : ℕ) :
    |stepExpectedPayoff u μ π h k - stepExpectedPayoff u ξ π h k| ≤
      B * blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h (k+1) := by
  unfold stepExpectedPayoff blockL1Dist
  rw [← sum_sub_distrib, mul_comm, Finset.sum_mul]
  simp only [← sub_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (lastPayoff_bound hB hu z) (abs_nonneg _))

/-- Finite-block importance weighting plus the two geometric tails bounds the value
error for an arbitrary deviation at positive discount. -/
theorem offPolicy_discountedValue_sub_le {π' : List A → List E → ℝ≥0∞} (hπ' : IsPolicyMeasure π')
    (hμ : IsChronMeasure μ) (hξ : IsChronMeasure ξ) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B) (h : List (A × E)) (K : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hex : ∀ k < K, ∀ z ∈ words (A × E) (k+1), δ ≤ blockCylinderRatio π h z) :
    |discountedValue γ u μ π' h - discountedValue γ u ξ π' h| ≤
      2 * (B * γ^K / (1-γ)) + ∑ k ∈ range K, γ^k * (B * (δ⁻¹ *
        blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h (k+1))) := by
  let V (m : List A → List E → ℝ≥0∞) := discountedValue γ u m π' h
  let f (m : List A → List E → ℝ≥0∞) (k : ℕ) := γ^k * stepExpectedPayoff u m π' h k
  let v (m : List A → List E → ℝ≥0∞) := ∑ k ∈ range K, f m k
  have hm : |V μ - v μ| ≤ _ := discountedValue_truncation hγ hγ' hB hu hμ hπ' h K
  have hx : |V ξ - v ξ| ≤ _ := discountedValue_truncation hγ hγ' hB hu hξ hπ' h K
  have hb : |v μ - v ξ| ≤ ∑ k ∈ range K, γ^k * (B * (δ⁻¹ *
      blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h (k+1))) := calc
    |v μ - v ξ| = |∑ k ∈ range K, (f μ k - f ξ k)| := by rw [sum_sub_distrib]
    _ ≤ ∑ k ∈ range K, |f μ k - f ξ k| := abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum fun k hk => by
      dsimp only [f]
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ _)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ _)
      exact (abs_stepExpectedPayoff_sub_le (μ := μ) (ξ := ξ) (π := π') hB hu h k).trans
        (mul_le_mul_of_nonneg_left (offPolicy_blockL1Dist_le hπ' h _ hδ (hex k (mem_range.mp hk))) hB)
  change |V μ - V ξ| ≤ _
  linarith [abs_sub_le (V μ) (v μ) (V ξ), abs_sub_le (v μ) (v ξ) (V ξ), abs_sub_comm (v ξ) (V ξ)]

private theorem blockL1Dist_mono {α : Type} [Fintype α] [DecidableEq α] {P Q : List α → ℝ}
    (hP : IsSeqMeasure P) (hQ : IsSeqMeasure Q) (h : List α) {j K : ℕ} (hj : j ≤ K) :
    blockL1Dist P Q h j ≤ blockL1Dist P Q h K := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold blockL1Dist
  rw [sum_words_add]
  apply sum_le_sum
  intro z _
  have he {R : List α → ℝ} (hR : IsSeqMeasure R) :
      ∑ y ∈ words α l, condProb R h (z++y) = condProb R h z := by
    simp only [condProb,← List.append_assoc,← sum_div,hR.sum_words_append]
  rw [← he hP,← he hQ,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- At a supported history, one observable block discrepancy controls the objective regret
against all alternative continuation policies. -/
theorem discountedRegret_le_block {ε : ℕ → ℝ} (hopt : IsApproxDiscountedBayesOptimal γ u ξ π ε)
    (hμ : IsChronMeasure μ) (hξ : IsChronMeasure ξ) (hπ : IsPolicyMeasure π)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B)
    (h : List (A × E)) (hs : 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal)
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hex : ∀ k < K, ∀ z ∈ words (A × E) (k+1), δ ≤ blockCylinderRatio π h z) :
    discountedRegret γ u μ π h ∈ Set.Icc 0 (ε h.length + 4 * B * γ^K / (1-γ) +
      2 * B / (1-γ) * δ⁻¹ * blockL1Dist (fun x => (dual μ π x).toReal)
        (fun x => (dual ξ π x).toReal) h K) := by
  let d (k : ℕ) := blockL1Dist (fun x => (dual μ π x).toReal) (fun x => (dual ξ π x).toReal) h k
  let R := 2 * (B * γ^K / (1-γ)) + B / (1-γ) * δ⁻¹ * d K
  let V (ν q : List A → List E → ℝ≥0∞) := discountedValue γ u ν q h
  have hd (k : ℕ) : 0 ≤ d k := sum_nonneg fun _ _ => abs_nonneg _
  have hscale : 0 ≤ B*(δ⁻¹*d K) := mul_nonneg hB (mul_nonneg (inv_nonneg.mpr hδ.le) (hd _))
  have hgeo : ∑ k ∈ range K, γ^k ≤ 1/(1-γ) := by
    rw [one_div,← tsum_geometric_of_lt_one hγ hγ']
    exact (summable_geometric_of_lt_one hγ hγ').sum_le_tsum _ (fun j _ => pow_nonneg hγ j)
  have hbound {q} (hq : IsPolicyMeasure q) : |V μ q - V ξ q| ≤ R := by
    apply (offPolicy_discountedValue_sub_le hq hμ hξ hγ hγ' hB hu h K hδ hex).trans
    dsimp only [R]
    refine add_le_add le_rfl ?_
    calc
      ∑ k ∈ range K, γ^k * (B*(δ⁻¹*d (k+1))) ≤ ∑ k ∈ range K, γ^k * (B*(δ⁻¹*d K)) := by
        apply sum_le_sum
        intro k hk
        have hh : d (k+1) ≤ d K := blockL1Dist_mono (isMeasure_dual hμ hπ).toReal_isSeqMeasure
          (isMeasure_dual hξ hπ).toReal_isSeqMeasure h (mem_range.mp hk)
        gcongr
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right hgeo hscale).trans_eq (by ring)
  let C := {q : List A → List E → ℝ≥0∞ // IsPolicyMeasure q ∧
    0 < (q (h.map Prod.fst) (h.map Prod.snd)).toReal}
  let : Nonempty C := ⟨⟨π,hπ,hs⟩⟩
  have hb (q : C) : V μ q.1 ≤ V μ π + ε h.length + 2*R := by
    have h₁ := (abs_le.mp (hbound q.2.1)).2
    have h₂ := (abs_le.mp (hbound hπ)).1
    have h₃ := hopt h hs q.1 q.2.1 q.2.2
    change V ξ q.1 ≤ V ξ π + _ at h₃
    linarith
  have hsup := ciSup_le hb
  have hin := le_ciSup (f := fun q : C => V μ q.1) ⟨_,Set.forall_mem_range.mpr hb⟩ ⟨π,hπ,hs⟩
  change 0 ≤ (⨆ q : C, V μ q.1) - V μ π ∧ _
  refine ⟨sub_nonneg.mpr hin,?_⟩
  change (⨆ q : C, V μ q.1) - V μ π ≤ ε h.length + 4*B*γ^K/(1-γ)+2*B/(1-γ)*δ⁻¹*d K
  calc
    _ ≤ ε h.length + 2*R := by linarith only [hsup]
    _ = _ := by dsimp only [R]; ring

/-- The least probability assigned to a prescribed action block before round `T` can
decrease with `T`. For each fixed length its inverse square must grow sublinearly. -/
def ExploresBlocks (π : List A → List E → ℝ≥0∞) (δ : ℕ → ℕ → ℝ) : Prop :=
  (∀ K T, 0 < δ K T) ∧
  (∀ K, Tendsto (fun T : ℕ => (δ K T)⁻¹^2/T) atTop (𝓝 0)) ∧
  ∀ K T (h : List (A × E)), h.length < T → 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal →
    ∀ j < K, ∀ z ∈ words (A × E) (j+1), δ K T ≤ blockCylinderRatio π h z

/-- Block prediction at arbitrary fixed horizon, coverage of deviations, and a vanishing
geometric tail imply Cesàro mean-square convergence of objective discounted regret. -/
theorem tendsto_meanSq_discountedRegret {ε : ℕ → ℝ} {δ : ℕ → ℕ → ℝ} {c : ℝ}
    (hopt : IsApproxDiscountedBayesOptimal γ u ξ π ε) (hε : Tendsto ε atTop (𝓝 0))
    (hex : ExploresBlocks π δ) (hc : 0 < c) (hdom : ∀ as es, c*(μ as es).toReal ≤ (ξ as es).toReal)
    (hμ : IsChronMeasure μ) (hξ : IsChronMeasure ξ) (hπ : IsPolicyMeasure π)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B) (hu : ∀ a e, |u a e| ≤ B) :
    Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ words (A × E) t,
      (dual μ π h).toReal * discountedRegret γ u μ π h ^ 2) atTop (𝓝 0) := by
  let P := fun h => (dual μ π h).toReal
  let Q := fun h => (dual ξ π h).toReal
  let r := discountedRegret γ u μ π
  let R (K : ℕ) := 4*B*γ^K/(1-γ)
  let L := 2*B/(1-γ)
  let F (t : ℕ) := ∑ h ∈ words (A × E) t, P h * r h ^ 2
  have hP : IsSeqMeasure P := (isMeasure_dual hμ hπ).toReal_isSeqMeasure
  have hQ := (isSemimeasure_dual hξ.isChronSemimeasure hπ.isPolicy).toReal_isSeqSemimeasure
  have hb (K T : ℕ) {t : ℕ} (ht : t < T) :
      F t ≤ 3*(ε t)^2 + 3*(R K)^2 + 3*(L*(δ K T)⁻¹)^2 * expectedSqBlockDist P Q t K := by
    have hpoint (h : List (A × E)) (hh : h ∈ words (A × E) t) :
        P h * r h^2 ≤ P h * (3*(ε t)^2+3*(R K)^2) +
          3*(L*(δ K T)⁻¹)^2 * (P h * (blockL1Dist P Q h K)^2) := by
      by_cases hp : P h = 0
      · simp [hp]
      have hpp : 0 < P h := lt_of_le_of_ne (hP.nonneg _) (Ne.symm hp)
      have hs : 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal := by
        change 0 < (_ * _ : ℝ≥0∞).toReal at hpp
        rw [ENNReal.toReal_mul] at hpp
        exact pos_of_mul_pos_left hpp ENNReal.toReal_nonneg
      have hn := mem_words.mp hh
      have hreg := discountedRegret_le_block hopt hμ hξ hπ hγ hγ' hB hu h hs K (hex.1 ..)
        (hex.2.2 K T h (hn ▸ ht) hs)
      let x := L*(δ K T)⁻¹*blockL1Dist P Q h K
      change 0 ≤ r h ∧ r h ≤ ε h.length + R K + x at hreg
      rw [hn] at hreg
      have hh' := pow_le_pow_left₀ hreg.1 hreg.2 2
      have han : r h ^2 ≤ 3*(ε t)^2 + 3*(R K)^2 + 3*x^2 := by
        nlinarith only [hh',sq_nonneg (ε t-R K),sq_nonneg (ε t-x),sq_nonneg (R K-x)]
      calc
        _ ≤ P h * (3*(ε t)^2 + 3*(R K)^2 + 3*x^2) := mul_le_mul_of_nonneg_left han (hP.nonneg _)
        _ = _ := by unfold x; ring
    have H := sum_le_sum hpoint
    simpa only [F,expectedSqBlockDist,sum_add_distrib,← sum_mul,← mul_sum,hP.sum_words,one_mul] using H
  have hT (K T : ℕ) (ht : 0 < T) :
      (T:ℝ)⁻¹ * ∑ t ∈ range T, F t ≤ 3*((T:ℝ)⁻¹ * ∑ t ∈ range T,(ε t)^2) +
        3*(R K)^2 + (3*L^2*(2*K*Real.log (1/c))) * ((δ K T)⁻¹^2 / T) := by
    have hs := sum_le_sum (s := range T) (fun t ht => hb K T (mem_range.mp ht))
    have hblock := sum_expectedSqBlockDist_le hP hQ hc (dual_toReal_dominates π hdom) T K
    have hsum := mul_le_mul_of_nonneg_left hblock (show 0 ≤ 3*(L*(δ K T)⁻¹)^2 by positivity)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hs
    have h := le_trans hs (add_le_add_right hsum _)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T:ℝ)⁻¹)
      _ = _ := by field_simp [show (T:ℝ) ≠ 0 by exact_mod_cast ht.ne']
  have hR : Tendsto (fun k => 3*(R k)^2) atTop (𝓝 0) := by
    simpa [R] using ((((tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ').const_mul (4*B)).div_const (1-γ)).pow 2).const_mul 3
  have havg : Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, (ε t)^2) atTop (𝓝 0) := by
    simpa using (hε.pow 2).cesaro
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨K,hK⟩ := (hR.eventually_lt_const he).exists
  have hl : Tendsto (fun T : ℕ => 3*((T:ℝ)⁻¹ * ∑ t ∈ range T,(ε t)^2) +
        3*(R K)^2 + (3*L^2*(2*K*Real.log (1/c))) * ((δ K T)⁻¹^2/T)) atTop (𝓝 (3*(R K)^2)) := by
    simpa only [mul_zero,zero_add,add_zero] using ((havg.const_mul 3).add_const (3*(R K)^2)).add
      ((hex.2.1 K).const_mul (3*L^2*(2*K*Real.log (1/c))))
  filter_upwards [hl.eventually_lt_const hK,eventually_gt_atTop 0] with T h ht
  change dist ((T:ℝ)⁻¹ * ∑ t ∈ range T, F t) 0 < e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (sum_nonneg
    (fun t _ => sum_nonneg fun y _ => mul_nonneg (hP.nonneg y) (sq_nonneg _))))]
  exact (hT K T ht).trans_lt h

/-- The exploration probability on date `t`. -/
noncomputable def logExploration (t : ℕ) : ℝ := (Real.logb 2 ((t:ℝ)+4))⁻¹

theorem logExploration_pos (t : ℕ) : 0 < logExploration t :=
  inv_pos.mpr (Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t] : 1 < (t:ℝ)+4))

theorem logExploration_le_one (t : ℕ) : logExploration t ≤ 1 := by
  apply inv_le_one_of_one_le₀
  rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])

theorem antitone_logExploration : Antitone logExploration := by
  intro s t h
  apply inv_anti₀ (Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s]))
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  linarith [show (s:ℝ) ≤ t from Nat.cast_le.mpr h]

theorem tendsto_logExploration : Tendsto logExploration atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ)≤4)) tendsto_natCast_atTop_atTop))

/-- Uniform logarithmic exploration of each action gives the required coverage of every
fixed counterfactual block, even when the policy reacts to intermediate observations. -/
theorem exploresBlocks_of_logExploration [Nonempty A]
    (explore : ∀ (h : List (A × E)), 0 < (π (h.map Prod.fst) (h.map Prod.snd)).toReal →
      ∀ ae, logExploration h.length / Fintype.card A ≤ blockCylinderRatio π h [ae]) :
    ExploresBlocks π (fun K T => (logExploration (T+K) / Fintype.card A)^K) := by
  let C := (Fintype.card A : ℝ)
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Fintype.card_pos (α := A)
  have hC1 : 1 ≤ C := by dsimp [C]; exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  have hpos (t : ℕ) := div_pos (logExploration_pos t) hC
  refine ⟨fun K T => pow_pos (hpos _) _,fun K => ?_,?_⟩
  · have ht : Tendsto (fun T : ℕ => (T:ℝ)+(K+4)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by positivity)) tendsto_natCast_atTop_atTop
    have H := ((Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-(K+4:ℝ)) (K*2) one_ne_zero).comp ht).const_mul
      (C^(K*2))
    simpa only [mul_zero] using H.congr (fun T => by
      dsimp [logExploration,C,Function.comp_def]
      simp only [one_mul,Nat.cast_add,add_assoc,inv_pow,← pow_mul]
      ring_nf
      simp only [inv_inv]
      ring)
  · intro K T h ht hp j hj z hz
    let b := logExploration (T+K) / C
    have hb : 0 < b := hpos _
    have hb1 : b ≤ 1 := (div_le_one hC).mpr ((logExploration_le_one _).trans hC1)
    have hl := mem_words.mp hz
    suffices H : b^z.length ≤ blockCylinderRatio π h z from
      (pow_le_pow_of_le_one hb.le hb1 (by omega : z.length ≤ K)).trans H
    have hlen : h.length + z.length ≤ T+K := by omega
    clear hz hl hj
    induction z using List.reverseRecOn with
    | nil => simp [blockCylinderRatio,hp.ne']
    | append_singleton z ae ih =>
      have hlen' : h.length + z.length < T+K := by simp at hlen; omega
      have hmass := ih hlen'.le
      let m (x : List (A × E)) := (π (x.map Prod.fst) (x.map Prod.snd)).toReal
      have hcur : 0 < m (h++z) := by
        have H := (pow_pos hb _).trans_le hmass
        change 0 < m (h++z) / m h at H
        rw [div_eq_mul_inv] at H
        exact pos_of_mul_pos_left H (inv_nonneg.mpr hp.le)
      have hstep : b ≤ blockCylinderRatio π (h++z) [ae] := (div_le_div_of_nonneg_right
        (antitone_logExploration (by simp; omega : (h++z).length ≤ T+K)) hC.le).trans (explore _ hcur ae)
      calc
        b^(z++[ae]).length = b^z.length*b := by simp [pow_succ]
        _ ≤ blockCylinderRatio π h z * blockCylinderRatio π (h++z) [ae] :=
          mul_le_mul hmass hstep hb.le ((pow_pos hb _).le.trans hmass)
        _ = _ := by
          change (m (h++z) / m h) * (m ((h++z)++[ae]) / m (h++z)) = m (h++(z++[ae])) / m h
          rw [List.append_assoc]
          field_simp [hcur.ne']

/-- All completed players satisfying approximate subjective optimality and logarithmic
exploration simultaneously have vanishing mean-square objective regret. -/
theorem reflective_discounted_regret_of_exploration [Nonempty A] [Nonempty E] {n : ℕ}
    (world : Code) (players : Fin n → Code) (O : Query → ℝ)
    (payoff : Fin n → A → E → ℝ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (hu : ∀ i a e, |payoff i a e| ≤ B) (ε : Fin n → ℕ → ℝ) (hε : ∀ i, Tendsto (ε i) atTop (𝓝 0))
    (ho : ∀ i, IsApproxDiscountedBayesOptimal γ (payoff i) (reflectiveGrainPrior n A E O i)
      (completedPolicy (players i) O) (ε i))
    (hex : ∀ i (h : List (A × E)), 0 < ((completedPolicy (players i) O)
      (h.map Prod.fst) (h.map Prod.snd)).toReal → ∀ ae,
      logExploration h.length / Fintype.card A ≤ blockCylinderRatio (completedPolicy (players i) O) h [ae]) :
    let π := fun i => completedPolicy (A := A) (E := E) (players i) O
    let μ := fun i => subjEnv (completedJointEnv world O) π i
    Tendsto (fun T : ℕ => ∑ i : Fin n, (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ words (A × E) t,
      (dual (μ i) (π i) h).toReal * discountedRegret γ (payoff i) (μ i) (π i) h ^ 2) atTop (𝓝 0) := by
  intro π μ
  have hp (i) : IsPolicyMeasure (π i) := isPolicyMeasure_completedPolicy _ _
  have H (i : Fin n) : Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ words (A × E) t,
      (dual (μ i) (π i) h).toReal * discountedRegret γ (payoff i) (μ i) (π i) h ^ 2) atTop (𝓝 0) := by
    obtain ⟨c,hc,hfin,hd⟩ := reflectiveGrainPrior_dominates (A := A) (E := E) O i world players
    have hm := isChronMeasure_subjEnv (isChronMeasure_completedJointEnv world O) hp i
    have hξ := isChronMeasure_reflectiveGrainPrior n A E O i
    have hdom (as : List A) (es : List E) : c.toReal * (μ i as es).toReal ≤ (reflectiveGrainPrior n A E O i as es).toReal := by
      simpa only [ENNReal.toReal_mul] using (ENNReal.toReal_mono (hξ.isChronSemimeasure.ne_top as es) (hd as es))
    exact tendsto_meanSq_discountedRegret (ho i) (hε i) (exploresBlocks_of_logExploration (hex i))
      (ENNReal.toReal_pos hc hfin) hdom hm hξ (hp i) hγ hγ' hB (hu i)
  simpa using tendsto_finsetSum univ (fun i _ => H i)

/-- Probability of a large regret at a uniformly sampled past round. This is the
probability statement implied by Cesàro mean-square convergence. -/
theorem tendsto_uniformRound_prob_large {α : Type} [Fintype α] [DecidableEq α]
    (P r : List α → ℝ) (hP : ∀ h, 0 ≤ P h)
    (hm : Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ words α t, P h * r h^2) atTop (𝓝 0))
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ (words α t).filter (fun h => e < |r h|), P h)
      atTop (𝓝 0) := by
  have hb (t : ℕ) : (∑ h ∈ (words α t).filter (fun h => e < |r h|), P h)*e^2 ≤
      ∑ h ∈ words α t, P h*r h^2 := by
    rw [sum_mul]
    apply le_trans (b := ∑ h ∈ (words α t).filter (fun h => e < |r h|), P h * r h^2) _
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (hP _) (sq_nonneg _)))
    apply sum_le_sum
    intro h hh
    have heh : e ≤ |r h| := (mem_filter.mp hh).2.le
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ he.le heh 2) (hP _)
  apply squeeze_zero (fun T => mul_nonneg (by positivity) (sum_nonneg fun t _ => sum_nonneg fun h _ => hP h)) _
    (by simpa using hm.div_const (e^2))
  intro T
  apply (le_div_iff₀ (sq_pos_of_pos he)).mpr
  rw [mul_assoc,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hb t) (by positivity)

open Encodable in
private theorem samplable_draw : OracleSamplable (fun O (d : OracleDraw) => d.prob O) := by
  obtain ⟨C,hC⟩ := exists_reflective_mux (α := OracleDraw) (fun _ => .coin ⟨1,0⟩)
    (fun x => x.2.1) (fun _ => false) (Computable.const _) (Computable.fst.comp Computable.snd) (Computable.const _)
  refine ⟨fun d => ⟨C,encode d,halfThresh⟩,by oracle_computable,fun hO d => ?_⟩
  simpa [OracleDraw.prob,signedBias,threshVal,clamp01] using hC hO d

/-- Compare a dyadic numerator against the logarithmic exploration probability using
integer powers. This also decides equality at dyadic exploration probabilities. -/
private def logCut (t k m : ℕ) : Bool := decide ((t+4)^m ≤ 2^(2^k))

private theorem logCut_spec (t k m : ℕ) :
    logCut t k m = true ↔ (m:ℝ) ≤ logExploration t * 2^k := by
  have hp : (0:ℝ) < Real.logb 2 ((t:ℝ)+4) := Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t])
  rw [logCut,decide_eq_true_eq,logExploration,inv_mul_eq_div,le_div_iff₀ hp]
  have h := Real.logb_le_logb (b := 2) (by norm_num) (by positivity : 0 < ((t:ℝ)+4)^m)
    (by positivity : 0 < (2:ℝ)^(2^k : ℕ))
  simp only [Real.logb_pow,Real.logb_self_eq_one one_lt_two,mul_one,Nat.cast_pow,Nat.cast_ofNat] at h
  exact (show (t+4)^m ≤ 2^(2^k) ↔ ((t:ℝ)+4)^m ≤ (2:ℝ)^(2^k : ℕ) by norm_cast).trans h.symm

private def logNumerator (t : ℕ) : ℕ → ℕ := Nat.rec 0 fun k m => 2*m + (logCut t (k+1) (2*m+1)).toNat

private def logDigit (k t : ℕ) : Bool := logCut t (k+1) (2*logNumerator t k+1)

private theorem logNumerator_succ (t k : ℕ) :
    logNumerator t (k+1) = 2*logNumerator t k + (logDigit k t).toNat := rfl

private theorem logNumerator_bounds (t k : ℕ) :
    (logNumerator t k:ℝ) ≤ logExploration t*2^k ∧ logExploration t*2^k ≤ (logNumerator t k:ℝ)+1 := by
  induction k with
  | zero => simpa [logNumerator] using And.intro (logExploration_pos t).le (logExploration_le_one t)
  | succ k ih =>
    rw [logNumerator_succ]
    by_cases h : logDigit k t = true
    · have hh := (logCut_spec ..).mp h
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ] at hh
      simp only [h,Bool.toNat_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ]
      constructor <;> linarith [ih.2]
    · have hh := lt_of_not_ge (fun H => h ((logCut_spec ..).mpr H))
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ] at hh
      simp only [Bool.eq_false_iff.mpr h,Bool.toNat_false,add_zero,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      constructor <;> linarith [ih.1]

private theorem logExploration_series (t : ℕ) :
    (∑' k : ℕ, (1/2:ℝ)^(k+1) * (logDigit k t).toNat) = logExploration t := by
  let f (k : ℕ) := (1/2:ℝ)^(k+1) * (logDigit k t).toNat
  have hs : Summable f := by
    apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right (1/2)).of_nonneg_of_le
    · intro k; dsimp only [f]; positivity
    · intro k; cases h : logDigit k t <;> simp [f,h,pow_succ]
  have hsum (k : ℕ) : (∑ j ∈ range k, f j) = (logNumerator t k:ℝ)/2^k := by
    induction k with
    | zero => simp [logNumerator]
    | succ k ih => rw [sum_range_succ,ih,logNumerator_succ]; dsimp only [f]; push_cast; simp only [div_eq_mul_inv,← inv_pow]; ring
  have hlim : Tendsto (fun k => ∑ j ∈ range k, f j) atTop (𝓝 (logExploration t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
    intro k
    obtain ⟨hl,hu⟩ := logNumerator_bounds t k
    have hp : 0 < (2:ℝ)^k := by positivity
    rw [hsum,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr hl)),neg_sub,one_div,inv_pow]
    rw [sub_le_iff_le_add',← one_div,← add_div,(le_div_iff₀ hp)]
    linarith
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlim

/-- A single computable family of reflective queries samples the exact real exploration
probability on every date. No transcendental real is passed to a rational coin. -/
theorem samplable_logExploration : OracleSamplable fun _ (t : ℕ) => logExploration t := by
  have hd : Primrec₂ logDigit := by
    have hcut : Primrec fun x : ℕ × ℕ × ℕ => logCut x.1 x.2.1 x.2.2 := by unfold logCut; primrec_tac
    have hn : Primrec₂ logNumerator := by
      unfold logNumerator
      apply Primrec.nat_rec (g := fun t (x : ℕ × ℕ) => 2*x.2 + (logCut t (x.1+1) (2*x.2+1)).toNat) (Primrec.const 0)
      primrec_tac [hcut]
    unfold logDigit
    primrec_tac
  let d (x : ℕ × ℕ) : OracleDraw := .coin ⟨(logDigit x.1 x.2).toNat,0⟩
  have hd' : Computable d := by unfold d; apply Primrec.to_comp; primrec_tac [RatThresh.primrec_mk,OracleDraw.primrec_coin]
  obtain ⟨q,hq,H⟩ := (samplable_draw.comp hd').geometricMixture
  refine ⟨q,hq,fun hO t => ?_⟩
  rw [H hO]
  dsimp only
  rw [← logExploration_series t]
  apply tsum_congr
  intro k
  cases h : logDigit k t <;> simp [d,h,OracleDraw.prob,threshVal,clamp01]

private theorem horizon_test (r : RatThresh) (t k : ℕ) :
    (t+2)*r.num^k ≤ (r.denPred+1)^k ↔ threshVal r^k ≤ 1/((t:ℝ)+2) := by
  have hd : 0 < ((r.denPred:ℝ)+1)^k := by positivity
  have ht : 0 < (t:ℝ)+2 := by positivity
  rw [threshVal,div_pow,div_le_div_iff₀ hd ht,one_mul,mul_comm]
  norm_cast

private theorem horizon_exists (r : RatThresh) (hr : threshVal r < 1) (t : ℕ) :
    ∃ k, (t+2)*r.num^k ≤ (r.denPred+1)^k := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ threshVal r by unfold threshVal; positivity) hr
  obtain ⟨k,hk⟩ := (h.eventually_lt_const (by positivity : 0 < 1/((t:ℝ)+2))).exists
  exact ⟨k,(horizon_test ..).mpr hk.le⟩

/-- The least horizon with `γ^K ≤ 1/(t+2)`, i.e. rounded-up logarithmic lookahead at
positive discount. At zero discount it is one. -/
def discountLookahead (r : RatThresh) (hr : threshVal r < 1) (t : ℕ) : ℕ :=
  Nat.find (horizon_exists r hr t)

theorem computable_discountLookahead (r : RatThresh) (hr : threshVal r < 1) :
    Computable (discountLookahead r hr) := by
  apply Computable.find (P := fun t k : ℕ => (t+2)*r.num^k ≤ (r.denPred+1)^k) _ (horizon_exists r hr)
  apply Computable.computablePred
  computable_tac

theorem discountLookahead_spec (r : RatThresh) (hr : threshVal r < 1) (t : ℕ) :
    threshVal r^(discountLookahead r hr t) ≤ 1/((t:ℝ)+2) ∧
    ∀ j < discountLookahead r hr t, 1/((t:ℝ)+2) < threshVal r^j :=
  ⟨(horizon_test ..).mp (Nat.find_spec (horizon_exists r hr t)),fun j hj => lt_of_not_ge fun h =>
    Nat.find_min (horizon_exists r hr t) hj ((horizon_test r t j).mpr h)⟩

private theorem discountLookahead_pos (d : RatThresh) (hd : threshVal d < 1) (t : ℕ) :
    0 < discountLookahead d hd t := by
  by_contra! hn
  have H := (discountLookahead_spec d hd t).1
  rw [Nat.eq_zero_of_le_zero hn,pow_zero] at H
  have hh := (le_div_iff₀ (by positivity : 0 < (t:ℝ)+2)).mp H
  linarith [Nat.cast_nonneg (α := ℝ) t]

theorem tendsto_discountLookahead_tail (r : RatThresh) (hr : threshVal r < 1) :
    Tendsto (fun t => threshVal r^(discountLookahead r hr t)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => pow_nonneg (by unfold threshVal; positivity) _) (fun t => (discountLookahead_spec r hr t).1)
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (f := fun t : ℕ => (t:ℝ)) (g := fun t => (t:ℝ)+2)
      (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)

namespace OracleQuery

open Encodable

private theorem exists_mix : ∃ mix : OracleDraw × OracleDraw × OracleDraw → Query, Computable mix ∧
    ∀ {O}, IsReflectiveOracle O → ∀ x, O (mix x) = x.1.prob O * x.2.1.prob O +
      (1-x.1.prob O) * x.2.2.prob O := by
  obtain ⟨C,hC⟩ := exists_reflective_mux (α := OracleDraw × OracleDraw × OracleDraw)
    (fun x => x.2.1) (fun x => if x.2.2 then x.2.1.2.1 else x.2.1.2.2) (fun _ => false)
    (by oracle_computable) (by oracle_computable) (Computable.const _)
  exact ⟨fun x => ⟨C,encode x,halfThresh⟩,by oracle_computable,fun hO x => by
    simpa [signedBias] using hC hO x⟩

/-- Compile one conditional Bernoulli experiment. -/
noncomputable def mix := Classical.choose exists_mix
theorem computable_mix : Computable mix := (Classical.choose_spec exists_mix).1
theorem mix_spec {O} (hO : IsReflectiveOracle O) (s a b : OracleDraw) :
    O (mix (s,a,b)) = s.prob O * a.prob O + (1-s.prob O) * b.prob O :=
  (Classical.choose_spec exists_mix).2 hO _

private theorem exists_compare : ∃ f : Query × Query → Query, Computable f ∧
    ∀ {O}, IsReflectiveOracle O → ∀ q, (O q.1 < O q.2 → O (f q) = 0) ∧ (O q.2 < O q.1 → O (f q) = 1) :=
  OracleSamplable.compareScores (f := fun O (q : Query × Query) => O q.1) (g := fun O q => O q.2)
    ⟨Prod.fst,Computable.fst,fun _ _ => rfl⟩ ⟨Prod.snd,Computable.snd,fun _ _ => rfl⟩

noncomputable def compare := Classical.choose exists_compare
theorem computable_compare : Computable compare := (Classical.choose_spec exists_compare).1
theorem compare_spec {O} (hO : IsReflectiveOracle O) (x y : Query) :
    (O x < O y → O (compare (x,y)) = 0) ∧ (O y < O x → O (compare (x,y)) = 1) :=
  (Classical.choose_spec exists_compare).2 hO (x,y)

private theorem draw_query {O} (hO : IsReflectiveOracle O) (q : Query) :
    (OracleDraw.query q).prob O = O q := clamp01_of_mem_Icc (hO.mem_Icc q)

private theorem draw_zero (O : Query → ℝ) : (OracleDraw.coin ⟨0,0⟩).prob O = 0 := by
  norm_num [OracleDraw.prob,threshVal,clamp01]
private theorem draw_one (O : Query → ℝ) : (OracleDraw.coin ⟨1,0⟩).prob O = 1 := by
  norm_num [OracleDraw.prob,threshVal,clamp01]
private theorem draw_half (O : Query → ℝ) : (OracleDraw.coin halfThresh).prob O = 1/2 := by
  simp only [OracleDraw.prob,threshVal_halfThresh,clamp01_of_mem_Icc (by norm_num : (1/2:ℝ) ∈ Set.Icc 0 1)]

noncomputable def coin (r : RatThresh) := mix (.coin r,.coin ⟨1,0⟩,.coin ⟨0,0⟩)
noncomputable def product (x y : Query) := mix (.query x,.query y,.coin ⟨0,0⟩)
noncomputable def maximum (x y : Query) := mix (.query (compare (x,y)),.query x,.query y)

theorem coin_spec {O} (hO : IsReflectiveOracle O) (r : RatThresh) : O (coin r) = clamp01 (threshVal r) := by
  simp [coin,mix_spec hO,OracleDraw.prob,threshVal,clamp01]

theorem product_spec {O} (hO : IsReflectiveOracle O) (x y : Query) : O (product x y) = O x * O y := by
  simp only [product,mix_spec hO,draw_query hO,draw_zero,mul_zero,add_zero]

theorem maximum_spec {O} (hO : IsReflectiveOracle O) (x y : Query) : O (maximum x y) = max (O x) (O y) := by
  simp only [maximum,mix_spec hO,draw_query hO]
  obtain ⟨hl,hr⟩ := compare_spec hO x y
  rcases lt_trichotomy (O x) (O y) with h | h | h
  · simp [hl h,max_eq_right h.le]
  · rw [h,max_self]; ring
  · simp [hr h,max_eq_left h.le]

private theorem exists_add : ∃ f : Query × Query → Query, Computable f ∧
    ∀ {O}, IsReflectiveOracle O → ∀ x y, O x + O y ≤ 1 → O (f (x,y)) = O x + O y := by
  let branch (x : Code × (Query × Query) × Bool) : OracleDraw :=
    let z := Query.mk x.1 (encode x.2.1) halfThresh
    .query (compare (mix (.coin halfThresh,.query x.2.1.1,.query x.2.1.2),
      mix (.coin halfThresh,.query z,.coin ⟨0,0⟩)))
  obtain ⟨C,hC⟩ := exists_reflective_mux (α := Query × Query) (fun _ => .coin ⟨1,0⟩) branch
    (fun _ => false) (Computable.const _) (by unfold branch; computable_tac [computable_compare,computable_mix,
      OracleDraw.primrec_query,Query.primrec_mk]) (Computable.const _)
  refine ⟨fun x => ⟨C,encode x,halfThresh⟩,by oracle_computable,fun {O} hO x y hu => ?_⟩
  let z := Query.mk C (encode (x,y)) halfThresh
  let a := mix (.coin halfThresh,.query x,.query y)
  let b := mix (.coin halfThresh,.query z,.coin ⟨0,0⟩)
  have hz : O z = O (compare (a,b)) := by
    simpa only [z,a,b,branch,signedBias,Bool.false_eq_true,↓reduceIte,draw_query hO,draw_one,one_mul,sub_self,zero_mul,add_zero] using hC hO (x,y)
  have hab : O a = (O x+O y)/2 := by
    simp only [a,mix_spec hO,draw_query hO,draw_half]; ring
  have hbb : O b = O z/2 := by
    simp only [b,mix_spec hO,draw_query hO,draw_half,draw_zero]; ring
  have hh := compare_spec hO a b
  change O z = O x+O y
  rcases lt_trichotomy (O z) (O x+O y) with h | h | h
  · have H := hh.2 (by linarith)
    linarith
  · exact h
  · have H := hh.1 (by linarith)
    linarith [(hO.mem_Icc x).1,(hO.mem_Icc y).1]

/-- Addition compiles uniformly; the caller proves the two disjoint masses sum to at most one. -/
noncomputable def add := Classical.choose exists_add
theorem computable_add : Computable add := (Classical.choose_spec exists_add).1
theorem add_spec {O} (hO : IsReflectiveOracle O) (x y : Query) (hu : O x + O y ≤ 1) :
    O (add (x,y)) = O x + O y := (Classical.choose_spec exists_add).2 hO x y hu

noncomputable def sum (qs : List Query) := qs.foldr (fun x z => add (x,z)) (coin ⟨0,0⟩)
theorem computable_sum : Computable sum := by unfold sum; computable_tac [computable_add]

theorem sum_spec {O} (hO : IsReflectiveOracle O) (qs : List Query) (hu : (qs.map O).sum ≤ 1) :
    O (sum qs) = (qs.map O).sum := by
  induction qs with
  | nil => simp [sum,coin_spec hO,threshVal,clamp01]
  | cons q qs ih =>
    have hr : (qs.map O).sum ≤ 1 := (le_add_of_nonneg_left (hO.mem_Icc q).1).trans hu
    change O (add (q,sum qs)) = O q + (qs.map O).sum
    rw [add_spec hO q _ (by rwa [ih hr]),ih hr]

noncomputable def complement (q : Query) := mix (.query q,.coin ⟨0,0⟩,.coin ⟨1,0⟩)
noncomputable def prod (qs : List Query) := qs.foldr product (coin ⟨1,0⟩)

theorem prod_spec {O} (hO : IsReflectiveOracle O) (qs : List Query) : O (prod qs) = (qs.map O).prod := by
  induction qs with
  | nil => simp [prod,coin_spec hO,threshVal,clamp01]
  | cons q qs ih => exact (product_spec hO q (prod qs)).trans (congrArg (O q * ·) ih)

theorem complement_spec {O} (hO : IsReflectiveOracle O) (q : Query) : O (complement q) = 1-O q := by
  simp [complement,mix_spec hO,draw_query hO,draw_zero,draw_one]

noncomputable def stick (qs : List Query) (j : ℕ) : Query :=
  product (prod ((qs.take j).map complement))
    (if j+1 < qs.length then qs.getD j (coin ⟨0,0⟩) else coin ⟨1,0⟩)

theorem computable_stick : Computable₂ stick := by
  unfold stick product prod complement
  computable_tac [computable_mix,OracleDraw.primrec_query]

theorem stick_spec {O} (hO : IsReflectiveOracle O) (qs : List Query) {m : ℕ} (hm : qs.length = m)
    (f : ℕ → ℝ) (hf : ∀ j < m, O (qs.getD j (coin ⟨0,0⟩)) = f j) (i : Fin m) :
    O (stick qs i.val) = stickBreak f i := by
  induction m using Nat.twoStepInduction generalizing qs f with
  | zero => exact Fin.elim0 i
  | one =>
    simp [stick,product_spec hO,hm,prod_spec hO,coin_spec hO,threshVal,clamp01,stickBreak]
  | more m _ ih =>
    cases qs with
    | nil => simp at hm
    | cons q qs =>
      have hl : qs.length = m+1 := by simpa using hm
      have hq : O q = f 0 := hf 0 (by omega)
      have hs := clamp01_of_mem_Icc (hq ▸ hO.mem_Icc q)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [stick,prod_spec hO,product_spec hO,stickBreak,hq,hs,hl]
      · have hi := ih qs hl (fun x => f (x+1)) (fun x hx => hf (x+1) (by omega)) j
        simp only [stick,product_spec hO,prod_spec hO] at hi ⊢
        simp only [Fin.val_succ,List.take_succ_cons,List.map_cons,List.prod_cons,complement_spec hO,
          List.length_cons,Nat.add_lt_add_iff_right,List.getD_cons_succ,stickBreak,Fin.cases_succ,← hq,
          clamp01_of_mem_Icc (hO.mem_Icc _)]
        rw [mul_assoc,hi]

end OracleQuery

open Encodable Denumerable

private theorem samplable_stick {X : Type} [Primcodable X] {f : (Query → ℝ) → X → ℕ → ℝ}
    (hf : OracleSamplable fun O (x : X × ℕ) => f O x.1 x.2) {m : ℕ} (i : X → Fin m)
    (hi : Computable fun x => (i x).val) : OracleSamplable fun O x => stickBreak (f O x) (i x) := by
  obtain ⟨q,hq,H⟩ := hf
  let qs (x : X) := (List.range m).map fun j => q (x,j)
  refine ⟨fun x => OracleQuery.stick (qs x) (i x),OracleQuery.computable_stick.comp ?_ hi,fun {O} hO x => ?_⟩
  · unfold qs; computable_tac
  · apply OracleQuery.stick_spec hO _ (by simp [qs])
    intro j hj
    simp [qs,List.getD_eq_getElem?_getD,hj,H hO]

private noncomputable def rank {α : Type} [Fintype α] (a : α) := (Fintype.equivFin α a).val

private theorem completedPolicy_step {A E : Type} [Fintype A] [Nonempty A] [Fintype E] (M : Code)
    (O : Query → ℝ) (as : List A) (es : List E) (hl : as.length = es.length) (a : A) :
    completedPolicy M O (as++[a]) es = completedPolicy M O as es * ENNReal.ofReal
      (stickBreak (fun k => completedProb M (encode (as.map rank,es.map rank,k)) O) (Fintype.equivFin A a)) := by
  have h (xs ps : List A) : completedPolicyFrom M O ps es (xs++[a]) =
      completedPolicyFrom M O ps es xs * ENNReal.ofReal (stickBreak (fun k => completedProb M
        (encode ((ps++xs).map rank,(es.take (ps++xs).length).map rank,k)) O) (Fintype.equivFin A a)) := by
    induction xs generalizing ps with
    | nil => simp [completedPolicyFrom]; rfl
    | cons b xs ih =>
      simp only [List.cons_append,completedPolicyFrom,ih,mul_assoc,List.append_assoc]
      rfl
  simpa only [completedPolicy,List.nil_append,hl,List.take_length] using h as []

omit [DecidableEq A] [DecidableEq E] in
theorem samplable_completedPolicy [Primcodable A] [Primcodable E] [Nonempty A] [Nonempty E] :
    OracleSamplable fun O (x : Code × List (A × E)) =>
      (completedPolicy x.1 O (x.2.map Prod.fst) (x.2.map Prod.snd)).toReal := by
  let : Inhabited (A × E) := Classical.inhabited_of_nonempty inferInstance
  let X := Code × List (A × E) × (A × E)
  let input (v : X × ℕ) := encode ((v.1.2.1.map Prod.fst).map rank,(v.1.2.1.map Prod.snd).map rank,v.2)
  have ha := SOA.Solomonoff.Tactic.computable_of_fintype (rank (α := A))
  have he := SOA.Solomonoff.Tactic.computable_of_fintype (rank (α := E))
  have hc : Computable input := by unfold input X; computable_tac
  let f (O : Query → ℝ) (x : X) (k : ℕ) := completedProb x.1 (input (x,k)) O
  have hf : OracleSamplable fun O (x : X × ℕ) => f O x.1 x.2 := OracleSamplable.completed.comp
    (g := fun v : X × ℕ => (v.1.1,input v)) (by unfold X at *; computable_tac)
  have hs := samplable_stick hf (fun x : X => Fintype.equivFin A x.2.2.1)
    (ha.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  apply OracleSamplable.prefixProduct _ _ (fun _ => false) (Computable.const _) hs
  · intro _ _; simp [completedPolicy,completedPolicyFrom]
  · intro O hO M h ae
    simp only [List.map_append,List.map_singleton,signedBias,Bool.false_eq_true,↓reduceIte]
    rw [(isPolicyMeasure_completedPolicy M O).percept_invariant _ _ (by simp),
      completedPolicy_step _ _ _ _ (by simp),ENNReal.toReal_mul,ENNReal.toReal_ofReal (stickBreak_nonneg ..)]

omit [DecidableEq A] [DecidableEq E] in
theorem samplable_completedChronEnv [Primcodable A] [Primcodable E] [Nonempty A] [Nonempty E] :
    OracleSamplable fun O (x : Code × List (A × E)) =>
      (completedChronEnv x.1 O (x.2.map Prod.fst) (x.2.map Prod.snd)).toReal := by
  let : Inhabited (A × E) := Classical.inhabited_of_nonempty inferInstance
  let X := Code × List (A × E) × (A × E)
  let input (v : X × ℕ) := encode ((v.1.2.1.map Prod.fst).map rank,(v.1.2.1.map Prod.snd).map rank,
    rank v.1.2.2.1,v.2)
  have ha := SOA.Solomonoff.Tactic.computable_of_fintype (rank (α := A))
  have he := SOA.Solomonoff.Tactic.computable_of_fintype (rank (α := E))
  have hc : Computable input := by unfold input X; computable_tac
  let f (O : Query → ℝ) (x : X) (k : ℕ) := completedProb x.1 (input (x,k)) O
  have hf : OracleSamplable fun O (x : X × ℕ) => f O x.1 x.2 := OracleSamplable.completed.comp
    (g := fun v : X × ℕ => (v.1.1,input v)) (by unfold X at *; computable_tac)
  have hs := samplable_stick hf (fun x : X => Fintype.equivFin E x.2.2.2)
    (he.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  apply OracleSamplable.prefixProduct _ _ (fun _ => false) (Computable.const _) hs
  · intro _ _; simp
  · intro O _ M h ae
    simp only [List.map_append,List.map_singleton,signedBias,Bool.false_eq_true,↓reduceIte,completedChronEnv]
    rw [completedChronEnvFrom_append_singleton _ _ _ _ _ _ (by simp)]
    simp only [List.nil_append,ENNReal.toReal_mul,completedChronStep,ENNReal.toReal_ofReal (stickBreak_nonneg ..)]
    rfl

private noncomputable def wordList (α : Type) [Fintype α] : ℕ → List (List α) :=
  Nat.rec [[]] fun _ ws => ws.flatMap fun w => (Finset.univ : Finset α).toList.map fun a => w++[a]

private theorem computable_wordList {α : Type} [Fintype α] [Primcodable α] : Computable (wordList α) := by
  unfold wordList
  apply Primrec.to_comp
  apply Primrec.nat_rec₁
  primrec_tac

private theorem flatMap_sum {α β R : Type} [AddCommMonoid R] (xs : List α) (g : α → List β) (f : β → R) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs <;> simp_all

private theorem wordList_sum {α R : Type} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (n : ℕ) (f : List α → R) : ((wordList α n).map f).sum = ∑ w ∈ words α n, f w := by
  induction n generalizing f with
  | zero => simp [wordList]
  | succ n ih =>
    rw [sum_words_succ]
    change (List.map f ((wordList α n).flatMap _)).sum = _
    simp only [flatMap_sum,List.map_map,Finset.sum_map_toList,Function.comp_def]
    exact ih _

@[instance_reducible] private noncomputable def finAlphabet {α : Type} [Fintype α] : Primcodable α :=
  Primcodable.ofEquiv (Fin (Fintype.card α)) (Fintype.equivFin α)

private theorem computable_zip {α β : Type} [Primcodable α] [Primcodable β] [Inhabited α] [Inhabited β] :
    Computable₂ (List.zip (α := α) (β := β)) := by
  let f (p : List α × List β) := (List.range (min p.1.length p.2.length)).map fun i =>
    (p.1.getD i default,p.2.getD i default)
  have h : Computable f := by unfold f; computable_tac
  apply h.of_eq
  rintro ⟨l,r⟩
  apply List.ext_getElem
  · simp [f]
  · intro j hj _
    simp [f] at hj
    simp [f,List.getD_eq_getElem?_getD,hj.1,hj.2]

private def playerView {n : ℕ} {α : Type} (i : Fin n) (p : Fin n → α) : α := p i

private def viewOf {n : ℕ} {α : Type} (j : Fin n) (xs : List (Fin n → α)) := xs.map (playerView j)

private theorem computable_viewOf {n : ℕ} {α : Type} [Fintype α] [Primcodable α] [Primcodable (Fin n → α)] :
    Computable₂ (viewOf (n := n) (α := α)) :=
  SOA.Solomonoff.Tactic.computable_list_map (f := Prod.snd) Computable.snd
    ((SOA.Solomonoff.Tactic.computable_of_fintype (fun x : Fin n × (Fin n → α) => x.2 x.1)).comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd))

private theorem computable_pairwise {X Y Z R : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable R]
    {ys : X → List Y} {zs : X → List Z} {f : X × Y × Z → R}
    (hy : Computable ys) (hz : Computable zs) (hf : Computable f) :
    Computable fun x => (ys x).flatMap fun y => (zs x).map fun z => f (x,y,z) := by
  apply SOA.Solomonoff.Tactic.computable_list_flatMap hy
  apply SOA.Solomonoff.Tactic.computable_list_map (hz.comp Computable.fst)
  exact hf.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))

private def modelMachine (m j : ℕ) := ofNat Code (((decode (α := List ℕ) m).getD []).getD j 0)

private theorem computable_modelMachine : Computable₂ modelMachine := by
  unfold modelMachine
  computable_tac

section SubjectiveQueries

variable {n : ℕ} (i : Fin n)
  (worldQ : Code × List ((Fin n → A) × (Fin n → E)) → Query)
  (policyQ : Code × List (A × E) → Query)

private def worldQuery (m : ℕ) (as : List (Fin n → A)) (es : List (Fin n → E)) :=
  worldQ (modelMachine m 0, as.zip es)

private def playerQuery (m : ℕ) (as : List (Fin n → A)) (es : List (Fin n → E)) (j : Fin n) :=
  policyQ (modelMachine m (j.val+1), (viewOf j as).zip (viewOf j es))

private noncomputable def subjectiveTerm (v : ℕ × List (A × E))
    (as : List (Fin n → A)) (es : List (Fin n → E)) :=
  if viewOf i as = v.2.map Prod.fst ∧ viewOf i es = v.2.map Prod.snd then
    OracleQuery.product (worldQuery worldQ v.1 as es)
      (OracleQuery.prod ((univ.erase i).toList.map (playerQuery policyQ v.1 as es)))
  else OracleQuery.coin ⟨0,0⟩

private noncomputable def subjectiveQueries (v : ℕ × List (A × E)) : List Query :=
  (wordList (Fin n → A) v.2.length).flatMap fun as =>
    (wordList (Fin n → E) v.2.length).map fun es => subjectiveTerm i worldQ policyQ v as es

variable [Primcodable A] [Primcodable E] [Primcodable (Fin n → A)] [Primcodable (Fin n → E)]
  [Inhabited A] [Inhabited E]

omit [DecidableEq A] [DecidableEq E] in
private theorem computable_playerQuery (hpQ : Computable policyQ) :
    Computable fun x : (ℕ × List (Fin n → A) × List (Fin n → E)) × Fin n =>
      playerQuery policyQ x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  unfold playerQuery
  computable_tac [computable_modelMachine, computable_viewOf, computable_zip]

private theorem computable_subjectiveTerm (hwQ : Computable worldQ) (hpQ : Computable policyQ) :
    Computable fun x : (ℕ × List (A × E)) × List (Fin n → A) × List (Fin n → E) =>
      subjectiveTerm i worldQ policyQ x.1 x.2.1 x.2.2 := by
  have hplayer := computable_playerQuery (n := n) policyQ hpQ
  unfold subjectiveTerm worldQuery OracleQuery.product OracleQuery.prod
  computable_tac [computable_zip, OracleQuery.computable_mix, OracleDraw.primrec_query,
    computable_modelMachine, computable_viewOf]

private theorem computable_subjectiveQueries (hwQ : Computable worldQ) (hpQ : Computable policyQ) :
    Computable (subjectiveQueries i worldQ policyQ) := by
  unfold subjectiveQueries
  apply computable_pairwise (f := fun x => subjectiveTerm i worldQ policyQ x.1 x.2.1 x.2.2)
    (ys := fun v => wordList (Fin n → A) v.2.length) (zs := fun v => wordList (Fin n → E) v.2.length)
    (computable_wordList.comp (g := fun x : ℕ × List (A × E) => x.2.length) (Computable.list_length.comp Computable.snd))
    (computable_wordList.comp (g := fun x : ℕ × List (A × E) => x.2.length) (Computable.list_length.comp Computable.snd))
    (computable_subjectiveTerm i worldQ policyQ hwQ hpQ)

end SubjectiveQueries

/-- One sampler represents every component of the reflective grain prior, uniformly in
the model index and the observed action and percept history. -/
private theorem samplable_subjectiveModel [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    {n : ℕ} (i : Fin n) :
    OracleSamplable fun O (v : ℕ × List (A × E)) =>
      (subjectiveModel n A E O i v.1 (v.2.map Prod.fst) (v.2.map Prod.snd)).toReal := by
  let JA := Fin n → A
  let JE := Fin n → E
  let : Primcodable JA := finAlphabet
  let : Primcodable JE := finAlphabet
  let : Inhabited A := Classical.inhabited_of_nonempty inferInstance
  let : Inhabited E := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨worldQ,hwQ,hw⟩ := samplable_completedChronEnv (A := JA) (E := JE)
  obtain ⟨policyQ,hpQ,hp⟩ := samplable_completedPolicy (A := A) (E := E)
  have hmodel (O : Query → ℝ) (hO : IsReflectiveOracle O) (m : ℕ) (h : List (A × E)) :
      ((subjectiveQueries i worldQ policyQ (m,h)).map O).sum = (subjectiveModel n A E O i m (h.map Prod.fst) (h.map Prod.snd)).toReal := by
    let σ := completedJointEnv (n := n) (A := A) (E := E) (modelMachine m 0) O
    let π (j : Fin n) := completedPolicy (A := A) (E := E) (modelMachine m (j.val+1)) O
    let V (as : List JA) (es : List JE) := σ as es * ∏ j ∈ univ.erase i, π j (as.map (playerView j)) (es.map (playerView j))
    have hpfin (j : Fin n) (as : List JA) (es : List JE) (hl : as.length = es.length) :
        π j (as.map (playerView j)) (es.map (playerView j)) ≠ ⊤ :=
      (isPolicyMeasure_completedPolicy _ O).isPolicy.ne_top_of_length_eq (by simpa using hl)
    have hfin (as : List JA) (es : List JE) (hl : as.length = es.length) : V as es ≠ ⊤ :=
      ENNReal.mul_ne_top ((isChronMeasure_completedJointEnv _ O).isChronSemimeasure.ne_top _ _)
        (ENNReal.prod_ne_top fun j _ => hpfin j as es hl)
    change ((subjectiveQueries i worldQ policyQ (m,h)).map O).sum = (subjEnv σ π i _ _).toReal
    simp only [subjectiveQueries,flatMap_sum,List.map_map,Function.comp_def,wordList_sum,subjEnv,List.length_map,↓reduceIte]
    rw [ENNReal.toReal_sum]
    · apply sum_congr rfl
      intro as has
      by_cases ha : as.map (playerView i) = h.map Prod.fst
      · change as.map (fun x => x i) = h.map Prod.fst at ha
        rw [ite_eq_left (show as.map (fun x => x i) = h.map Prod.fst from ha),ENNReal.toReal_sum]
        · apply sum_congr rfl
          intro es hes
          have hl : as.length = es.length := (mem_words.mp has).trans (mem_words.mp hes).symm
          by_cases he : es.map (playerView i) = h.map Prod.snd
          · have hget (j : Fin n) := hp hO (modelMachine m (j.val+1),(as.map (playerView j)).zip (es.map (playerView j)))
            have hget' (j : Fin n) : O (playerQuery policyQ m as es j) = (π j (as.map (playerView j)) (es.map (playerView j))).toReal := by
              have hml : (as.map (playerView j)).length = (es.map (playerView j)).length := by simpa using hl
              simpa only [playerQuery,viewOf,playerView,π,List.map_fst_zip hml.le,List.map_snd_zip hml.ge] using hget j
            simp only [subjectiveTerm,show viewOf i as = h.map Prod.fst from ha,show viewOf i es = h.map Prod.snd from he,and_self,↓reduceIte]
            change O (OracleQuery.product _ _) = (if es.map (playerView i) = h.map Prod.snd then V as es else 0).toReal
            simp only [he,↓reduceIte]
            rw [OracleQuery.product_spec hO,OracleQuery.prod_spec hO,List.map_map]
            simp only [worldQuery,hw hO,V,σ,ENNReal.toReal_mul,
              ENNReal.toReal_prod,Function.comp_def,hget',Finset.prod_map_toList]
            rw [List.map_fst_zip hl.le,List.map_snd_zip hl.ge]
          · change O (subjectiveTerm i worldQ policyQ (m,h) as es) = (if es.map (playerView i) = _ then V as es else 0).toReal
            simp [subjectiveTerm,show viewOf i es ≠ h.map Prod.snd from he,he,OracleQuery.coin_spec hO,threshVal,clamp01]
        · intro es hes
          split
          · exact hfin _ _ ((mem_words.mp has).trans (mem_words.mp hes).symm)
          · simp
      · change _ = ENNReal.toReal (if as.map (playerView i) = h.map Prod.fst then _ else 0)
        simp [ha,subjectiveTerm,show viewOf i as ≠ h.map Prod.fst from ha,OracleQuery.coin_spec hO,threshVal,clamp01]
    · intro as has
      split
      · apply ENNReal.sum_ne_top.mpr
        intro es hes
        split
        · exact hfin _ _ ((mem_words.mp has).trans (mem_words.mp hes).symm)
        · simp
      · simp
  refine ⟨fun v => OracleQuery.sum (subjectiveQueries i worldQ policyQ v),OracleQuery.computable_sum.comp (computable_subjectiveQueries i worldQ policyQ hwQ hpQ),fun {O} hO ⟨m,h⟩ => ?_⟩
  have hmeas : IsChronMeasure (subjectiveModel n A E O i m) := isChronMeasure_subjEnv
    (isChronMeasure_completedJointEnv _ O) (fun _ => isPolicyMeasure_completedPolicy _ O) i
  have hle := ENNReal.toReal_mono ENNReal.one_ne_top (hmeas.isChronSemimeasure.le_one (h.map Prod.fst) (h.map Prod.snd))
  rw [ENNReal.toReal_one] at hle
  exact (OracleQuery.sum_spec hO _ ((hmodel O hO m h).le.trans hle)).trans (hmodel O hO m h)

/-- The full subjective prior has a single oracle sampler over all histories. It sums
the joint action and percept cylinders of the other players before mixing over codes. -/
theorem samplable_reflectiveGrainPrior [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    {n : ℕ} (i : Fin n) :
    OracleSamplable fun O (h : List (A × E)) =>
      (reflectiveGrainPrior n A E O i (h.map Prod.fst) (h.map Prod.snd)).toReal := by
  obtain ⟨q,hq,H⟩ := (samplable_subjectiveModel (A := A) (E := E) i).geometricMixture
  refine ⟨q,hq,fun {O} hO h => ?_⟩
  rw [H hO]
  change _ = (∑' m, reflectiveWeight m * subjectiveModel n A E O i m _ _).toReal
  rw [ENNReal.tsum_toReal_eq]
  · simp [reflectiveWeight,ENNReal.toReal_mul,ENNReal.toReal_pow,one_div]
  · intro m
    exact ENNReal.mul_ne_top (by simp [reflectiveWeight]) ((isChronMeasure_subjEnv
      (isChronMeasure_completedJointEnv _ O) (fun _ => isPolicyMeasure_completedPolicy _ O) i).isChronSemimeasure.ne_top _ _)

namespace DiscountedDecision

private noncomputable def acts (A : Type) [Fintype A] := (univ : Finset A).toList
noncomputable def mass (ξ : List A → List E → ℝ≥0∞) (h : List (A × E)) := (ξ (h.map Prod.fst) (h.map Prod.snd)).toReal

omit [Fintype A] [DecidableEq A] [DecidableEq E] in
private theorem sum_mass (hξ : IsChronMeasure ξ) (h : List (A × E)) (a : A) :
    ∑ e : E, mass ξ (h++[(a,e)]) = mass ξ h := by
  simp only [mass,List.map_append,List.map_singleton,← ENNReal.toReal_sum (fun _ _ => hξ.isChronSemimeasure.ne_top _ _)]
  rw [hξ.chron_additive _ _ (by simp)]

noncomputable def score (v : List (A × E) → ℝ) (γ : ℝ) (u : A → E → ℝ)
    (ξ : List A → List E → ℝ≥0∞) (h : List (A × E)) (a : A) :=
  ∑ e : E, ((1-γ) * u a e * mass ξ (h++[(a,e)]) + γ * v (h++[(a,e)]))

noncomputable def best (γ : ℝ) (u : A → E → ℝ) (ξ : List A → List E → ℝ≥0∞) :
    ℕ → List (A × E) → ℝ := Nat.rec (fun _ => 0) fun _ v h =>
      ((acts A).map (score v γ u ξ h)).foldr max 0

private theorem le_fold_max {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hh
    · exact le_max_left ..
    · exact (ih hh).trans (le_max_right ..)

private theorem fold_max_le {l : List ℝ} {b : ℝ} (hb : 0 ≤ b) (hl : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact hb
  | cons y l ih => exact max_le (hl _ List.mem_cons_self) (ih fun _ hh => hl _ (List.mem_cons_of_mem _ hh))

omit [DecidableEq A] [DecidableEq E] in
private theorem best_bounds (hξ : IsChronMeasure ξ) (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (h : List (A × E)) :
    best γ u ξ k h ∈ Set.Icc (0:ℝ) (mass ξ h) := by
  induction k generalizing h with
  | zero => exact ⟨le_rfl,ENNReal.toReal_nonneg⟩
  | succ k ih =>
    change 0 ≤ List.foldr max 0 _ ∧ List.foldr max 0 _ ≤ _
    constructor
    · have hzero (l : List ℝ) : 0 ≤ l.foldr max 0 := by
        induction l with
        | nil => rfl
        | cons x xs h => exact h.trans (le_max_right ..)
      exact hzero _
    · apply fold_max_le ENNReal.toReal_nonneg
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      change score (best γ u ξ k) γ u ξ h a ≤ mass ξ h
      rw [← sum_mass hξ h a]
      apply sum_le_sum
      intro e _
      have hp := mul_le_mul_of_nonneg_right ((hu a e).2) (show 0 ≤ mass ξ (h++[(a,e)]) from ENNReal.toReal_nonneg)
      have H := mul_le_mul_of_nonneg_left (ih (h++[(a,e)])).2 hγ.1
      have H' := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hγ.2)
      linarith only [H,H',mul_assoc (1-γ) (u a e) (mass ξ (h++[(a,e)]))]

omit [DecidableEq A] [DecidableEq E] in
private theorem score_nonneg (hξ : IsChronMeasure ξ) (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (h : List (A × E)) (a : A) :
    0 ≤ score (best γ u ξ k) γ u ξ h a := sum_nonneg fun e _ =>
      add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2) (hu a e).1) ENNReal.toReal_nonneg)
        (mul_nonneg hγ.1 (best_bounds hξ hγ hu k _).1)

omit [DecidableEq A] [DecidableEq E] in
private theorem score_le_best (k : ℕ) (h : List (A × E)) (a : A) :
    score (best γ u ξ k) γ u ξ h a ≤ best γ u ξ (k+1) h :=
  le_fold_max (List.mem_map.mpr ⟨a,by simp [acts],rfl⟩)

open OracleQuery in
private noncomputable def actionQuery (d : RatThresh) (reward : A → E → RatThresh)
    (q : List (A × E) → Query) (v : List (A × E) → Query) (h : List (A × E)) (a : A) : Query :=
  OracleQuery.sum ((acts E).map fun e => mix (.coin d,.query (v (h++[(a,e)])),
    .query (product (coin (reward a e)) (q (h++[(a,e)])))))

private noncomputable def bestQuery (qs : List Query) := qs.foldr OracleQuery.maximum (OracleQuery.coin ⟨0,0⟩)

private theorem bestQuery_spec {O} (hO : IsReflectiveOracle O) (qs : List Query) :
    O (bestQuery qs) = (qs.map O).foldr max 0 := by
  induction qs with
  | nil => simp [bestQuery,OracleQuery.coin_spec hO,threshVal,clamp01]
  | cons a qs ih => exact (OracleQuery.maximum_spec hO _ _).trans (congrArg (max (O a)) ih)

omit [DecidableEq A] [DecidableEq E] in
private theorem actionQuery_spec {O} (hO : IsReflectiveOracle O) (d : RatThresh) (reward : A → E → RatThresh)
    (hd : threshVal d ∈ Set.Icc (0:ℝ) 1) (hu : ∀ a e, threshVal (reward a e) ∈ Set.Icc (0:ℝ) 1)
    (hξ : IsChronMeasure ξ) {q v : List (A × E) → Query}
    (hq : ∀ h, O (q h) = mass ξ h) (h : List (A × E)) (k : ℕ)
    (hv : ∀ a e, O (v (h++[(a,e)])) = best (threshVal d) (fun a e => threshVal (reward a e)) ξ k (h++[(a,e)]))
    (a : A) :
    O (actionQuery d reward q v h a) =
      score (best (threshVal d) (fun a e => threshVal (reward a e)) ξ k)
        (threshVal d) (fun a e => threshVal (reward a e)) ξ h a := by
  unfold actionQuery
  let qs := (acts E).map fun e => OracleQuery.mix (.coin d,.query (v (h++[(a,e)])),
    .query (OracleQuery.product (OracleQuery.coin (reward a e)) (q (h++[(a,e)]))))
  have he : (qs.map O).sum = score (best (threshVal d) (fun a e => threshVal (reward a e)) ξ k)
      (threshVal d) (fun a e => threshVal (reward a e)) ξ h a := by
    simp only [qs,acts,List.map_map,Function.comp_def,Finset.sum_map_toList,score]
    apply sum_congr rfl
    intro e _
    simp only [OracleQuery.mix_spec hO,OracleQuery.draw_query hO,OracleQuery.product_spec hO,
      OracleQuery.coin_spec hO,show (OracleDraw.coin d).prob O = threshVal d from clamp01_of_mem_Icc hd,
      clamp01_of_mem_Icc (hu a e),hv,hq]
    ring
  have hb := (score_le_best (γ := threshVal d) (u := fun a e => threshVal (reward a e)) (ξ := ξ) k h a).trans
    (best_bounds hξ hd hu (k+1) h).2
  have hone : mass ξ h ≤ 1 := by simpa [mass] using
    (ENNReal.toReal_mono ENNReal.one_ne_top (hξ.isChronSemimeasure.le_one (h.map Prod.fst) (h.map Prod.snd)))
  exact (OracleQuery.sum_spec hO qs (he.le.trans (hb.trans hone))).trans he

private theorem mem_wordList {α : Type} [Fintype α] {w : List α} {j : ℕ} :
    w ∈ wordList α j ↔ w.length = j := by
  induction j generalizing w with
  | zero => simp [wordList]
  | succ j ih =>
    constructor
    · intro h
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
      simp [ih.mp hu]
    · intro h
      cases w using List.reverseRecOn with
      | nil => simp at h
      | append_singleton u a =>
        exact List.mem_flatMap.mpr ⟨u,ih.mpr (by simpa using h),List.mem_map.mpr ⟨a,by simp,rfl⟩⟩

private abbrev Table (A E : Type) := List (List (A × E) × Query)

private noncomputable def lookup (tab : Table A E) (h : List (A × E)) :=
  tab.foldr (fun t rest => if t.1 = h then t.2 else rest) (OracleQuery.coin ⟨0,0⟩)

omit [Fintype A] [Fintype E] in
private theorem lookup_map (hs : List (List (A × E))) (f : List (A × E) → Query) (h : List (A × E))
    (hm : h ∈ hs) : lookup (hs.map fun t => (t,f t)) h = f h := by
  induction hs with
  | nil => simp at hm
  | cons h' hs ih =>
    by_cases hh : h'=h
    · simp [lookup,hh]
    · exact (ite_eq_right hh).trans (ih (List.mem_cons.mp hm |>.resolve_left (Ne.symm hh)))

private noncomputable def sweep (d : RatThresh) (reward : A → E → RatThresh) (q : List (A × E) → Query)
    (h : List (A × E)) (K : ℕ) (j : ℕ) (tab : Table A E) : Table A E :=
  ((wordList (A × E) (K-(j+1))).map (h++·)).map fun x =>
    (x,bestQuery ((acts A).map (actionQuery d reward q (lookup tab) x)))

/-- The oracle program expands all finite continuations and evaluates
their action scores from the leaves back to the current history. -/
private noncomputable def tables (d : RatThresh) (reward : A → E → RatThresh) (q : List (A × E) → Query)
    (h : List (A × E)) (K : ℕ) : ℕ → Table A E := Nat.rec [] (sweep d reward q h K)

private theorem table_spec {O} (hO : IsReflectiveOracle O) (d : RatThresh) (reward : A → E → RatThresh)
    (hd : threshVal d ∈ Set.Icc (0:ℝ) 1) (hu : ∀ a e, threshVal (reward a e) ∈ Set.Icc (0:ℝ) 1)
    (hξ : IsChronMeasure ξ) (q : List (A × E) → Query) (hq : ∀ h, O (q h) = mass ξ h)
    (h : List (A × E)) (K j : ℕ) (hj : j ≤ K) (z : List (A × E)) (hz : z.length = K-j) :
    O (lookup (tables d reward q h K j) (h++z)) =
      best (threshVal d) (fun a e => threshVal (reward a e)) ξ j (h++z) := by
  induction j generalizing z with
  | zero => simp [tables,lookup,best,OracleQuery.coin_spec hO,threshVal,clamp01]
  | succ j ih =>
    change O (lookup (sweep _ _ _ _ _ _ _) _) = _
    unfold sweep
    rw [lookup_map _ _ _ (List.mem_map.mpr ⟨z,mem_wordList.mpr hz,rfl⟩),bestQuery_spec hO]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    apply actionQuery_spec hO _ _ hd hu hξ hq _ _ _ a
    intro a' e
    rw [List.append_assoc]
    apply ih (by omega)
    simp [hz]; omega

omit [Fintype A] [Fintype E] in
private theorem computable_lookup [Primcodable A] [Primcodable E] :
    Computable₂ (lookup (A := A) (E := E)) := by unfold lookup; computable_tac

omit [DecidableEq A] [DecidableEq E] in
private theorem computable_actionQuery {X : Type} [Primcodable X] [Primcodable A] [Primcodable E]
    (d : RatThresh) (reward : A → E → RatThresh) {q : List (A × E) → Query}
    {v : X → List (A × E) → Query} (hq : Computable q) (hv : Computable₂ v) :
    Computable fun x : X × List (A × E) × A => actionQuery d reward q (v x.1) x.2.1 x.2.2 := by
  have hr := SOA.Solomonoff.Tactic.computable_of_fintype (fun x : A × E => reward x.1 x.2)
  unfold actionQuery OracleQuery.product OracleQuery.coin
  computable_tac [OracleQuery.computable_sum,OracleQuery.computable_mix,OracleDraw.primrec_query,OracleDraw.primrec_coin]

private theorem computable_sweep {P H J Q : Type} [Primcodable P] [Primcodable H] [Primcodable J] [Primcodable Q]
    (l : List J) {keys : P → List H} {tab : P → List (H × Q)} {f : List (H × Q) × H × J → Q}
    {b : List Q → Q} (hk : Computable keys) (ht : Computable tab) (hf : Computable f) (hb : Computable b) :
    Computable fun p => (keys p).map fun h => (h,b (l.map fun j => f (tab p,h,j))) := by
  apply SOA.Solomonoff.Tactic.computable_list_map hk
  apply Computable.pair Computable.snd
  apply Computable.comp hb
  apply SOA.Solomonoff.Tactic.computable_list_map (Computable.const l)
  exact hf.comp ((ht.comp (Computable.fst.comp Computable.fst)).pair ((Computable.snd.comp Computable.fst).pair Computable.snd))

private theorem computable_diagonal {H Y Q : Type} [Primcodable H] [Primcodable Y] [Primcodable Q]
    {f : (H × Y) × Y → Q} (hf : Computable f) : Computable₂ (fun (n : Y) (h : H) => f ((h,n),n)) :=
  hf.comp ((Computable.snd.pair Computable.fst).pair Computable.fst)

private theorem computable_table_step [Primcodable A] [Primcodable E] (d : RatThresh)
    (reward : A → E → RatThresh) {q : List (A × E) → Query} (hq : Computable q) :
    Computable fun p : (List (A × E) × ℕ) × ℕ × Table A E => sweep d reward q p.1.1 p.1.2 p.2.1 p.2.2 := by
  have hb : Computable bestQuery := by unfold bestQuery OracleQuery.maximum; computable_tac
      [OracleQuery.computable_compare,OracleQuery.computable_mix,OracleDraw.primrec_query]
  have ha := computable_actionQuery d reward hq (computable_lookup (A := A) (E := E))
  exact computable_sweep (P := (List (A × E) × ℕ) × ℕ × Table A E) (H := List (A × E)) (Q := Query) (acts A) (b := bestQuery) (tab := fun p => p.2.2)
      (keys := fun p => (wordList (A × E) (p.1.2-(p.2.1+1))).map (p.1.1++·))
      (f := fun x => actionQuery d reward q (lookup x.1) x.2.1 x.2.2)
      (by computable_tac [computable_wordList]) (Computable.snd.comp Computable.snd) ha hb

private theorem computable_iterate {X Y : Type} [Primcodable X] [Primcodable Y] (y : Y)
    {step : X → ℕ → Y → Y} (hs : Computable fun p : X × ℕ × Y => step p.1 p.2.1 p.2.2) :
    Computable fun z : X × ℕ => Nat.rec (motive := fun _ => Y) y (step z.1) z.2 :=
  Computable.nat_rec (f := Prod.snd) (g := fun _ => y) (h := fun x t => step x.1 t.1 t.2)
    Computable.snd (Computable.const y) (hs.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))

private theorem computable_tables [Primcodable A] [Primcodable E] (d : RatThresh)
    (reward : A → E → RatThresh) {q : List (A × E) → Query} (hq : Computable q) :
    Computable fun x : (List (A × E) × ℕ) × ℕ => tables d reward q x.1.1 x.1.2 x.2 :=
  computable_iterate (X := List (A × E) × ℕ) (Y := Table A E) [] (step := fun x => sweep d reward q x.1 x.2)
    (computable_table_step d reward hq)

/-- The oracle compiles a single family of finite-horizon expectimax scores, uniformly in
the horizon, history, and first action. Scores use the unnormalised history mass and the
reward normalization `1-γ`. -/
theorem samplable_discounted_scores [Primcodable A] [Primcodable E]
    (d : RatThresh) (reward : A → E → RatThresh) (hd : threshVal d ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ a e, threshVal (reward a e) ∈ Set.Icc (0:ℝ) 1)
    (env : (Query → ℝ) → List A → List E → ℝ≥0∞) (hm : ∀ O, IsChronMeasure (env O))
    (hξ : OracleSamplable fun O h => mass (env O) h) :
    OracleSamplable fun O (x : ℕ × List (A × E) × A) =>
      score (best (threshVal d) (fun a e => threshVal (reward a e)) (env O) x.1)
        (threshVal d) (fun a e => threshVal (reward a e)) (env O) x.2.1 x.2.2 := by
  obtain ⟨q,hq,H⟩ := hξ
  let v (k : ℕ) (h : List (A × E)) := lookup (tables d reward q h k k) h
  have ht := computable_tables d reward hq
  have hv : Computable₂ v := by
    exact Computable₂.comp (f := lookup) computable_lookup
      (computable_diagonal (f := fun x => tables d reward q x.1.1 x.1.2 x.2) ht) Computable.snd
  refine ⟨fun x => actionQuery d reward q (v x.1) x.2.1 x.2.2,computable_actionQuery d reward hq hv,fun {O} hO x => ?_⟩
  · apply actionQuery_spec hO _ _ hd hu (hm O) (H hO) _ _ _ x.2.2
    intro a e
    simpa only [List.append_nil] using table_spec hO d reward hd hu (hm O) q (H hO)
      (x.2.1++[(a,e)]) x.1 x.1 le_rfl [] (by simp)

/-- A finite tournament uses reflective comparisons. Ties can randomize, and every
action receiving positive mass attains the largest score. -/
private noncomputable def tournament {X : Type} (q : X → A → Query) (x : X) (seed y : A)
    (l : List A) : Query × Query :=
  l.foldr (fun a r => (OracleQuery.maximum (q x a) r.1, OracleQuery.mix
    (.query (OracleQuery.compare (q x a,r.1)),.coin (if a=y then ⟨1,0⟩ else ⟨0,0⟩),.query r.2)))
    (q x seed,OracleQuery.coin (if seed=y then ⟨1,0⟩ else ⟨0,0⟩))

omit [Fintype A] in
private theorem tournament_max {X : Type} (q : X → A → Query) (x : X) (seed y : A) (l : List A) :
    (tournament q x seed y l).1 = (l.map (q x)).foldr OracleQuery.maximum (q x seed) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (OracleQuery.maximum (q x a)) ih

omit [Fintype A] in
private theorem tournament_step {X : Type} {O} (hO : IsReflectiveOracle O) (q : X → A → Query)
    (x : X) (seed y a : A) (l : List A) :
    O (tournament q x seed y (a::l)).2 =
      let c := O (OracleQuery.compare (q x a,(l.map (q x)).foldr OracleQuery.maximum (q x seed)))
      c * (if a=y then 1 else 0) + (1-c) * O (tournament q x seed y l).2 := by
  change O (OracleQuery.mix (.query (OracleQuery.compare (q x a,(tournament q x seed y l).1)),
    .coin (if a=y then ⟨1,0⟩ else ⟨0,0⟩),.query (tournament q x seed y l).2)) = _
  rw [OracleQuery.mix_spec hO,OracleQuery.draw_query hO,OracleQuery.draw_query hO,tournament_max]
  split <;> simp_all [OracleQuery.draw_one,OracleQuery.draw_zero]

omit [Fintype A] in
private theorem tournament_nil {X : Type} {O} (hO : IsReflectiveOracle O) (q : X → A → Query)
    (x : X) (seed y : A) : O (tournament q x seed y []).2 = if seed=y then 1 else 0 := by
  change O (OracleQuery.coin (if seed=y then _ else _)) = _
  split <;> norm_num [OracleQuery.coin_spec hO,threshVal,clamp01]

private theorem tournament_sum {X : Type} {O} (hO : IsReflectiveOracle O) (q : X → A → Query)
    (x : X) (seed : A) (l : List A) : ∑ y : A, O (tournament q x seed y l).2 = 1 := by
  induction l with
  | nil => simp [tournament_nil hO]
  | cons a l ih =>
    simp only [tournament_step hO,Finset.sum_add_distrib,← Finset.mul_sum,ih]
    simp

private theorem tournament_value {X : Type} {O} (hO : IsReflectiveOracle O) (q : X → A → Query)
    (x : X) (seed : A) (l : List A) :
    ∑ y : A, O (tournament q x seed y l).2 * O (q x y) =
      O ((l.map (q x)).foldr OracleQuery.maximum (q x seed)) := by
  induction l with
  | nil => simp [tournament_nil hO,ite_mul]
  | cons a l ih =>
    simp only [tournament_step hO,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,ih,
      List.map_cons,List.foldr_cons,OracleQuery.maximum,OracleQuery.mix_spec hO,OracleQuery.draw_query hO]
    simp [ite_mul]

/-- An oracle-independent sampler for a finite greedy action distribution. The returned
distribution has total mass one and its expected score dominates every single action. -/
theorem samplable_greedy {X : Type} [Primcodable X] [Primcodable A] [Nonempty A]
    {s : (Query → ℝ) → X → A → ℝ} (hs : OracleSamplable fun O (z : X × A) => s O z.1 z.2) :
    ∃ g : (Query → ℝ) → X → A → ℝ, (OracleSamplable fun O (z : X × A) => g O z.1 z.2) ∧
      ∀ {O}, IsReflectiveOracle O → ∀ x, (∑ a, g O x a) = 1 ∧
        ∀ a, s O x a ≤ ∑ b, g O x b * s O x b := by
  obtain ⟨Q,hQ,H⟩ := hs
  let seed : A := Classical.choice inferInstance
  let q (x : X) (a : A) := Q (x,a)
  let G (z : X × A) := (tournament q z.1 seed z.2 (acts A)).2
  refine ⟨fun O x a => O (G (x,a)),⟨G,?_,fun _ _ => rfl⟩,fun {O} hO x => ⟨tournament_sum hO q x seed _,?_⟩⟩
  · unfold G tournament OracleQuery.maximum q
    computable_tac [OracleQuery.computable_mix,OracleQuery.computable_compare,OracleDraw.primrec_query,OracleDraw.primrec_coin]
  · intro a
    change s O x a ≤ ∑ b, O (tournament q x seed b (acts A)).2 * s O x b
    have h (b : A) : s O x b = O (q x b) := (H hO (x,b)).symm
    simp only [h,tournament_value hO]
    have bound (l : List Query) (v : Query) (hv : v ∈ l) :
        O v ≤ O (l.foldr OracleQuery.maximum (q x seed)) := by
      induction l with
      | nil => simp at hv
      | cons b l ih =>
        rw [List.foldr_cons,OracleQuery.maximum_spec hO]
        rcases List.mem_cons.mp hv with rfl | hm
        · exact le_max_left ..
        · exact (ih hm).trans (le_max_right ..)
    exact bound _ _ (List.mem_map.mpr ⟨a,by simp [acts],rfl⟩)

private theorem stick_times_sum {m : ℕ} (w : Fin m → ℝ) (f : ℕ → ℝ)
    (hf : ∀ k, f k ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ i : Fin m, f i.val * (∑ j : Fin m, if i.val ≤ j.val then w j else 0) = w i)
    (i : Fin m) : stickBreak f i * (∑ j : Fin m, w j) = w i := by
  induction m generalizing f with
  | zero => exact i.elim0
  | succ m ih =>
    cases m with
    | zero => have hi : i = 0 := Fin.ext (by omega); simp [hi,stickBreak]
    | succ m =>
      have hzero := hs 0
      simp only [Fin.val_zero,Nat.zero_le,↓reduceIte] at hzero
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [stickBreak,clamp01_of_mem_Icc (hf 0)] using hzero
      · have ht : (1-f 0) * (∑ r, w r) = ∑ r : Fin (m+1), w r.succ := by
          rw [sub_mul,one_mul,hzero,Fin.sum_univ_succ]; ring
        have hrem (r : Fin (m+1)) : f (r.val+1) * (∑ j : Fin (m+1),
            if r.val ≤ j.val then w j.succ else 0) = w r.succ := by
          have H := hs r.succ
          rw [Fin.sum_univ_succ] at H
          simpa using H
        change ((1-clamp01 (f 0)) * stickBreak (fun k => f (k+1)) j) * _ = _
        rw [clamp01_of_mem_Icc (hf 0),mul_right_comm,ht,mul_comm]
        exact ih (fun r => w r.succ) (fun k => f (k+1)) (fun k => hf (k+1)) hrem j

private noncomputable def unrank (α : Type) [Fintype α] [Nonempty α] (k : ℕ) : α :=
  (List.ofFn (Fintype.equivFin α).symm).getD k (Classical.choice inferInstance)

private theorem unrank_rank {α : Type} [Fintype α] [Nonempty α] (a : α) : unrank α (rank a) = a := by
  simp [unrank,rank,List.getD_eq_getElem?_getD]

omit [DecidableEq A] in
private theorem finite_kernel_queries {Y : Type} [Primcodable Y] [Inhabited Y] [Primcodable A] [Nonempty A]
    (p : (Query → ℝ) → Y → A → ℝ) (hp : OracleSamplable fun O (x : Y × A) => p O x.1 x.2)
    (hnorm : ∀ {O}, IsReflectiveOracle O → ∀ h, ∑ a : A, p O h a = 1) :
    ∃ r : Y × ℕ → Query, Computable r ∧ ∀ {O}, IsReflectiveOracle O → ∀ h a,
      stickBreak (fun k => O (r (h,k))) (Fintype.equivFin A a) = p O h a := by
  obtain ⟨q,hq,H⟩ := hp
  let X := Y × ℕ
  let cut (b : Bool) (k : ℕ) (a : A) : Bool := if b then decide (rank a = k) else decide (k < rank a)
  let part (O : Query → ℝ) (b : Bool) (x : X) := ∑ a : A, if cut b x.2 a then p O x.1 a else 0
  have hpart (b : Bool) : OracleSamplable fun O x => part O b x := by
    let qs (x : X) := (acts A).map fun a => if cut b x.2 a then q (x.1,a) else OracleQuery.coin ⟨0,0⟩
    have hr := SOA.Solomonoff.Tactic.computable_of_fintype (rank (α := A))
    refine ⟨fun x => OracleQuery.sum (qs x),OracleQuery.computable_sum.comp ?_,fun {O} hO x => ?_⟩
    · unfold qs cut X; computable_tac
    · have he : ((qs x).map O).sum = part O b x := by
        simp only [qs,acts,part,List.map_map,Finset.sum_map_toList,Function.comp_def]
        apply Finset.sum_congr rfl
        intro a _
        split <;> simp [*,OracleQuery.coin_spec hO,threshVal,clamp01]
      apply (OracleQuery.sum_spec hO _ _).trans he
      rw [he,← hnorm hO x.1]
      exact sum_le_sum fun a _ => by
        split
        · exact le_rfl
        · exact (hO.mem_Icc (q (x.1,a))).1.trans_eq (H hO (x.1,a))
  obtain ⟨r,hr,R⟩ := OracleSamplable.odds (hpart true) (hpart false)
  refine ⟨r,hr,fun {O} hO h a => ?_⟩
  let f (k : ℕ) := O (r (h,k))
  let e := Fintype.equivFin A
  let w (i : Fin (Fintype.card A)) := p O h (e.symm i)
  have hsum : ∑ i, w i = 1 := (e.symm.sum_comp (p O h)).trans (hnorm hO h)
  have hs (i : Fin (Fintype.card A)) :
      f i.val * (∑ j : Fin (Fintype.card A), if i.val ≤ j.val then w j else 0) = w i := by
    have Hs := R hO (h,i.val)
    have hpart' (b : Bool) : part O b (h,i.val) =
        ∑ j : Fin (Fintype.card A), if cut b i.val (e.symm j) then w j else 0 :=
      (e.symm.sum_comp (fun a => if cut b i.val a then p O h a else 0)).symm
    have ht : part O true (h,i.val) = w i := by
      rw [hpart']; simp [cut,rank,e,Fin.val_inj]
    have he : part O true (h,i.val) + part O false (h,i.val) =
        ∑ j : Fin (Fintype.card A), if i.val ≤ j.val then w j else 0 := by
      rw [hpart',hpart',← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      simp only [cut,rank,e,Equiv.apply_symm_apply,↓reduceIte,decide_eq_true_eq]
      rcases lt_trichotomy i.val j.val with hj | hj | hj
      · simp [hj, hj.le, Ne.symm hj.ne]
      · simp [hj]
      · simp [hj.ne,not_lt.mpr hj.le,not_le.mpr hj]
    rw [← he,Hs,ht]
  have hstick := stick_times_sum w f (fun k => hO.mem_Icc _) hs (e a)
  rw [hsum,mul_one] at hstick
  exact hstick.trans (by simp [w])

omit [DecidableEq A] [DecidableEq E] in
/-- Compile a samplable probability distribution on a finite action alphabet into an
almost surely halting policy machine. Its completed cylinder masses have the prescribed
transition at every history, including histories of probability zero. -/
theorem exists_completedPolicy_kernel [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    (p : (Query → ℝ) → List (A × E) → A → ℝ)
    (hp : OracleSamplable fun O (x : List (A × E) × A) => p O x.1 x.2)
    (hnorm : ∀ {O}, IsReflectiveOracle O → ∀ h, ∑ a : A, p O h a = 1) :
    ∃ M : Code, ∀ {O}, IsReflectiveOracle O →
      (∀ x, acceptProb M x O + rejectProb M x O = 1) ∧
      ∀ (h : List (A × E)) (ae : A × E), mass (completedPolicy M O) (h++[ae]) =
        mass (completedPolicy M O) h * p O h ae.1 := by
  let : Inhabited A := Classical.inhabited_of_nonempty inferInstance
  let : Inhabited E := Classical.inhabited_of_nonempty inferInstance
  let X := List (A × E) × ℕ
  obtain ⟨r,hr,R⟩ := finite_kernel_queries p hp (fun hO => hnorm hO)
  let dec (x : ℕ) := (decode (α := List ℕ × List ℕ × ℕ) x).getD ([],[],0)
  let arg (x : ℕ) : X := (((dec x).1.map (unrank A)).zip ((dec x).2.1.map (unrank E)),(dec x).2.2)
  have harg : Computable arg := by unfold arg dec unrank; computable_tac [computable_zip]
  obtain ⟨M,hM⟩ := (show OracleSamplable (fun O (x : ℕ) => O (r (arg x))) from
    ⟨_,hr.comp harg,fun _ _ => rfl⟩).machine
  refine ⟨M,fun {O} hO => ⟨fun x => (hM hO x).2,fun h ae => ?_⟩⟩
  let f (k : ℕ) := completedProb M (encode ((h.map Prod.fst).map rank,(h.map Prod.snd).map rank,k)) O
  have hmap {α : Type} [Fintype α] [Nonempty α] (ys : List α) : (ys.map rank).map (unrank α) = ys := by
    simp only [List.map_map,Function.comp_def,unrank_rank,List.map_id']
  have hf (k : ℕ) : f k = O (r (h,k)) := by
    simpa only [f,arg,dec,Encodable.encodek,Option.getD_some,hmap,← List.unzip_fst,← List.unzip_snd,List.zip_unzip] using (hM hO (encode ((h.map Prod.fst).map rank,(h.map Prod.snd).map rank,k))).1
  have hstick : stickBreak f (Fintype.equivFin A ae.1) = p O h ae.1 := by
    rw [show f = (fun k => O (r (h,k))) from funext hf]
    exact R hO h ae.1
  simp only [mass,List.map_append,List.map_singleton]
  rw [(isPolicyMeasure_completedPolicy M O).percept_invariant _ _ (by simp),
    completedPolicy_step _ _ _ _ (by simp),ENNReal.toReal_mul,ENNReal.toReal_ofReal (stickBreak_nonneg ..)]
  exact congrArg (_ * ·) hstick

omit [DecidableEq A] [DecidableEq E] in
/-- An observation kernel on finite alphabets can be compiled into a chronological
environment machine. The current action is an input to its observation draw. -/
theorem exists_completedChronEnv_kernel [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    (p : (Query → ℝ) → List (A × E) → A → E → ℝ)
    (hp : OracleSamplable fun O (x : (List (A × E) × A) × E) => p O x.1.1 x.1.2 x.2)
    (hnorm : ∀ {O}, IsReflectiveOracle O → ∀ h a, ∑ e : E, p O h a e = 1) :
    ∃ C : Code, ∀ {O}, IsReflectiveOracle O → ∀ (h : List (A × E)) (a : A) (e : E),
      mass (completedChronEnv C O) (h++[(a,e)]) = mass (completedChronEnv C O) h * p O h a e := by
  let : Inhabited A := Classical.inhabited_of_nonempty inferInstance
  let : Inhabited E := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨r,hr,R⟩ := finite_kernel_queries (fun O (x : List (A × E) × A) => p O x.1 x.2) hp
    (fun {O} hO x => hnorm hO x.1 x.2)
  let dec (x : ℕ) := (decode (α := List ℕ × List ℕ × ℕ × ℕ) x).getD ([],[],0,0)
  let arg (x : ℕ) := ((((dec x).1.map (unrank A)).zip ((dec x).2.1.map (unrank E)),unrank A (dec x).2.2.1),(dec x).2.2.2)
  have harg : Computable arg := by unfold arg dec unrank; computable_tac [computable_zip]
  obtain ⟨C,hC⟩ := (show OracleSamplable (fun O (x : ℕ) => O (r (arg x))) from
    ⟨_,hr.comp harg,fun _ _ => rfl⟩).machine
  refine ⟨C,fun {O} hO h a e => ?_⟩
  let f (k : ℕ) := completedProb C (encode ((h.map Prod.fst).map rank,(h.map Prod.snd).map rank,rank a,k)) O
  have hmap {α : Type} [Fintype α] [Nonempty α] (ys : List α) : (ys.map rank).map (unrank α) = ys := by
    simp only [List.map_map,Function.comp_def,unrank_rank,List.map_id']
  have hf (k : ℕ) : f k = O (r ((h,a),k)) := by
    simpa only [f,arg,dec,Encodable.encodek,Option.getD_some,hmap,unrank_rank,
      ← List.unzip_fst,← List.unzip_snd,List.zip_unzip] using (hC hO
        (encode ((h.map Prod.fst).map rank,(h.map Prod.snd).map rank,rank a,k))).1
  simp only [mass,List.map_append,List.map_singleton,completedChronEnv]
  rw [completedChronEnvFrom_append_singleton _ _ _ _ _ _ (by simp)]
  simp only [completedChronStep,List.nil_append,ENNReal.toReal_mul,ENNReal.toReal_ofReal (stickBreak_nonneg ..)]
  change _ * stickBreak f _ = _
  rw [show f = _ from funext hf,R hO (h,a) e]

omit [DecidableEq A] [DecidableEq E] in
private theorem samplable_reflectiveChronM [Primcodable A] [Primcodable E] [Nonempty A] [Nonempty E] :
    OracleSamplable fun O h => mass (reflectiveChronM A E O) h := by
  have H := (samplable_completedChronEnv (A := A) (E := E)).comp (g := fun x : ℕ × List (A × E) => (ofNat Code x.1,x.2))
    (by computable_tac)
  obtain ⟨q,hq,Hq⟩ := H.geometricMixture
  refine ⟨q,hq,fun {O} hO h => ?_⟩
  rw [Hq hO]
  change _ = (∑' m, reflectiveWeight m * completedChronEnv (ofNat Code m) O (h.map Prod.fst) (h.map Prod.snd)).toReal
  rw [ENNReal.tsum_toReal_eq]
  · simp [reflectiveWeight,ENNReal.toReal_mul,ENNReal.toReal_pow,one_div]
  · intro m
    exact ENNReal.mul_ne_top (by simp [reflectiveWeight]) ((isChronMeasure_completedChronEnv _ O).isChronSemimeasure.ne_top _ _)

private noncomputable def rawStep (u : A → E → ℝ) (ξ π : List A → List E → ℝ≥0∞)
    (h : List (A × E)) (k : ℕ) : ℝ :=
  ∑ z ∈ words (A × E) (k+1), (dual ξ π (h++z)).toReal * lastPayoff u z

private theorem rawStep_div (h : List (A × E)) (k : ℕ) :
    rawStep u ξ π h k / (dual ξ π h).toReal = stepExpectedPayoff u ξ π h k := by
  simp only [rawStep,stepExpectedPayoff,condProb,Finset.sum_div]
  apply sum_congr rfl
  intro z _
  ring

private theorem rawStep_zero (h : List (A × E)) :
    rawStep u ξ π h 0 = ∑ a, ∑ e, mass π (h++[(a,e)]) * (u a e * mass ξ (h++[(a,e)])) := by
  unfold rawStep
  rw [sum_words_succ]
  simp only [words,Finset.sum_singleton,List.nil_append,Fintype.sum_prod_type,dual,ENNReal.toReal_mul,mass]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro e _
  simp only [lastPayoff,List.getLast?_singleton,Option.map_some,Option.getD_some]
  ring

private theorem rawStep_succ (h : List (A × E)) (k : ℕ) :
    rawStep u ξ π h (k+1) = ∑ a : A, ∑ e : E, rawStep u ξ π (h++[(a,e)]) k := by
  unfold rawStep
  rw [show k+1+1=1+(k+1) by omega,sum_words_add,sum_words_succ _ 0]
  simp only [words_zero,Finset.sum_singleton,List.nil_append,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro z hz
  have hn : z ≠ [] := fun h => by simpa [h] using mem_words.mp hz
  simp [List.append_assoc,lastPayoff,List.getLast?_cons_of_ne_nil hn]

private noncomputable def rawValue (γ : ℝ) (u : A → E → ℝ) (ξ π : List A → List E → ℝ≥0∞)
    (h : List (A × E)) (d : ℕ) := (1-γ) * ∑ k ∈ range d, γ^k * rawStep u ξ π h k

private theorem rawValue_succ (h : List (A × E)) (d : ℕ) :
    rawValue γ u ξ π h (d+1) = ∑ a, ∑ e,
      (mass π (h++[(a,e)]) * ((1-γ)*u a e * mass ξ (h++[(a,e)])) +
        γ * rawValue γ u ξ π (h++[(a,e)]) d) := by
  simp only [rawValue,Finset.sum_range_succ',pow_zero,one_mul,rawStep_zero,rawStep_succ,pow_succ,
    Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro e _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro k _
    ring

private noncomputable def actionMass (π : List A → List E → ℝ≥0∞) (h : List (A × E)) (a : A) :=
  (π ((h.map Prod.fst)++[a]) (h.map Prod.snd)).toReal

omit [Fintype E] [DecidableEq A] [DecidableEq E] in
private theorem mass_succ (hp : IsPolicyMeasure π) (h : List (A × E)) (a : A) (e : E) :
    mass π (h++[(a,e)]) = actionMass π h a := by
  simp [mass,actionMass,hp.percept_invariant (h.map Prod.fst) (h.map Prod.snd) (by simp)]

omit [Fintype E] [DecidableEq A] [DecidableEq E] in
private theorem sum_actionMass (hp : IsPolicyMeasure π) (h : List (A × E)) :
    ∑ a, actionMass π h a = mass π h := by
  have hn (a : A) : π ((h.map Prod.fst)++[a]) (h.map Prod.snd) ≠ ⊤ :=
    ne_top_of_le_ne_top (hp.isPolicy.ne_top_of_length_eq (by simp : (h.map Prod.fst).length = (h.map Prod.snd).length))
      ((Finset.single_le_sum (f := fun b : A => π ((h.map Prod.fst)++[b]) (h.map Prod.snd))
        (fun _ _ => zero_le) (mem_univ a)).trans_eq (hp.action_additive (h.map Prod.fst) (h.map Prod.snd) (by simp)))
  simp only [actionMass,← ENNReal.toReal_sum (fun a _ => hn a),hp.action_additive (h.map Prod.fst) (h.map Prod.snd) (by simp),mass]

private theorem rawValue_le_best (hp : IsPolicyMeasure π) (hγ : 0 ≤ γ) (h : List (A × E)) (d : ℕ) :
    rawValue γ u ξ π h d ≤ mass π h * best γ u ξ d h := by
  induction d generalizing h with
  | zero => simp [rawValue,best]
  | succ d ih =>
    rw [rawValue_succ,← sum_actionMass hp h,Finset.sum_mul]
    apply sum_le_sum
    intro a _
    apply le_trans _ (mul_le_mul_of_nonneg_left (score_le_best d h a) (show 0 ≤ actionMass π h a from ENNReal.toReal_nonneg))
    rw [score,Finset.mul_sum]
    apply sum_le_sum
    intro e _
    rw [mul_add,mass_succ hp]
    have H := mul_le_mul_of_nonneg_left (ih (h++[(a,e)])) hγ
    rw [mass_succ hp] at H
    linarith only [H,mul_left_comm γ (actionMass π h a) (best γ u ξ d (h++[(a,e)]))]

omit [Fintype A] [DecidableEq A] [DecidableEq E] in
private theorem score_gap {v v' : List (A × E) → ℝ} {c : ℝ} (hξ : IsChronMeasure ξ)
    (hγ : 0 ≤ γ) (hw : ∀ h, v h ≤ v' h + c * mass ξ h) (h : List (A × E)) (a : A) :
    score v γ u ξ h a ≤ score v' γ u ξ h a + γ*c*mass ξ h := by
  rw [← sum_mass hξ h a,Finset.mul_sum,score,score,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have H := mul_le_mul_of_nonneg_left (hw (h++[(a,e)])) hγ
  linarith only [H,mul_add γ (v' (h++[(a,e)])) (c * mass ξ (h++[(a,e)])),mul_assoc γ c (mass ξ (h++[(a,e)]))]

omit [DecidableEq A] [DecidableEq E] in
private theorem best_gap (hξ : IsChronMeasure ξ) (hγ : γ ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1) (l k : ℕ) (h : List (A × E)) :
    best γ u ξ l h ≤ best γ u ξ k h + γ^k * mass ξ h := by
  induction k generalizing l h with
  | zero => simpa [best] using (best_bounds hξ hγ hu l h).2
  | succ k ih =>
    have hb : 0 ≤ best γ u ξ (k+1) h + γ^(k+1)*mass ξ h := add_nonneg (best_bounds hξ hγ hu (k+1) h).1
      (mul_nonneg (pow_nonneg hγ.1 _) (show 0 ≤ mass ξ h from ENNReal.toReal_nonneg))
    cases l with
    | zero => exact hb
    | succ l =>
      apply fold_max_le hb
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact (score_gap hξ hγ.1 (ih l) h a).trans ((add_le_add (score_le_best k h a)
        (show γ * γ^k * mass ξ h ≤ γ^(k+1)*mass ξ h by rw [pow_succ'])))

omit [DecidableEq E] in
private theorem exploring_kernel [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    (s : (Query → ℝ) → List (A × E) → A → ℝ) (B : (Query → ℝ) → List (A × E) → ℝ)
    (hs : OracleSamplable fun O (x : List (A × E) × A) => s O x.1 x.2)
    (hsnn : ∀ {O}, IsReflectiveOracle O → ∀ h a, 0 ≤ s O h a)
    (hsle : ∀ {O}, IsReflectiveOracle O → ∀ h a, s O h a ≤ B O h) :
    ∃ (M : Code) (p : (Query → ℝ) → List (A × E) → A → ℝ),
      (OracleSamplable fun O (x : List (A × E) × A) => p O x.1 x.2) ∧
      ∀ {O}, IsReflectiveOracle O → (∀ z, acceptProb M z O + rejectProb M z O = 1) ∧
      ∀ h : List (A × E), (∑ a, p O h a) = 1 ∧
        (∀ a, logExploration h.length / Fintype.card A ≤ p O h a) ∧
        (∀ ae : A × E, mass (completedPolicy M O) (h++[ae]) = mass (completedPolicy M O) h * p O h ae.1) ∧
        ∀ a, s O h a ≤ (∑ b, p O h b * s O h b) + logExploration h.length * B O h := by
  obtain ⟨g,⟨q,hq,H⟩,hg⟩ := samplable_greedy (s := s) hs
  obtain ⟨l,hl,L⟩ := samplable_logExploration
  let C := (Fintype.card A : ℝ)
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Fintype.card_pos (α := A)
  let c : RatThresh := ⟨1,Fintype.card A - 1⟩
  have hcard : Fintype.card A - 1 + 1 = Fintype.card A := Nat.sub_add_cancel Fintype.card_pos
  have hc : threshVal c = 1/C := by
    change (1:ℝ)/((Fintype.card A - 1 : ℕ)+1:ℝ)=1/C
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,hcard,Nat.cast_one]
  have hc1 : 1 ≤ C := by dsimp [C]; exact_mod_cast Fintype.card_pos (α := A)
  let p (O : Query → ℝ) (h : List (A × E)) (a : A) :=
    logExploration h.length * (1/C) + (1-logExploration h.length)*g O h a
  have hp : OracleSamplable fun O (x : List (A × E) × A) => p O x.1 x.2 := by
    refine ⟨fun x => OracleQuery.mix (.query (l x.1.length),.coin c,.query (q x)),?_,fun {O} hO x => ?_⟩
    · computable_tac [OracleQuery.computable_mix,OracleDraw.primrec_query]
    · change O (OracleQuery.mix _) = _
      rw [OracleQuery.mix_spec hO,OracleQuery.draw_query hO,OracleQuery.draw_query hO,L hO,H hO]
      simp only [p,OracleDraw.prob,hc,clamp01_of_mem_Icc (show 1/C ∈ Set.Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one hC).mpr hc1⟩)]
  have hnorm {O} (hO : IsReflectiveOracle O) (h : List (A × E)) : ∑ a, p O h a = 1 := by
    simp only [p,sum_add_distrib,← mul_sum,(hg hO h).1,mul_one,sum_const,card_univ,nsmul_eq_mul]
    change logExploration h.length * (C * (1/C)) + (1-logExploration h.length) = 1
    field_simp [hC.ne']; ring
  obtain ⟨M,hM⟩ := exists_completedPolicy_kernel p hp (fun hO => hnorm hO)
  refine ⟨M,p,hp,fun {O} hO => ⟨(hM hO).1,fun h => ⟨hnorm hO h,?_,(hM hO).2 h,?_⟩⟩⟩
  · intro a
    have H' : 0 ≤ g O h a := (hO.mem_Icc _).1.trans_eq (H hO (h,a))
    exact (show logExploration h.length/C = logExploration h.length*(1/C) by ring).le.trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (logExploration_le_one _)) H'))
  · intro a
    have hscore (b : A) := hsnn hO h b
    have hgreedy := (hg hO h).2 a
    have hbd : (∑ b, g O h b * s O h b) ≤ B O h := by
      calc
        _ ≤ ∑ b, g O h b * B O h := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (hsle hO h b)
          ((hO.mem_Icc _).1.trans_eq (H hO (h,b)))
        _ = _ := by rw [← sum_mul,(hg hO h).1,one_mul]
    have hex : 0 ≤ ∑ b, logExploration h.length * (1/C) * s O h b :=
      sum_nonneg fun b _ => mul_nonneg (mul_nonneg (logExploration_pos _).le (by positivity)) (hscore b)
    have heq : (∑ b, p O h b * s O h b) = (∑ b, logExploration h.length * (1/C) * s O h b) +
        (1-logExploration h.length)*(∑ b, g O h b*s O h b) := by
      simp only [p,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    rw [heq]
    linarith only [hgreedy,hex,mul_le_mul_of_nonneg_left hbd (logExploration_pos h.length).le,
      sub_mul 1 (logExploration h.length) (∑ b, g O h b * s O h b),one_mul (∑ b, g O h b * s O h b)]

/-- Compile an exploring finite-lookahead policy. At every history its one-step
expected lookahead score lies within the exploration probability times the subjective
history mass of every action score. -/
theorem exists_discounted_planningPolicy [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    (d : RatThresh) (hd : threshVal d < 1) (r : A → E → RatThresh)
    (hu : ∀ a e, threshVal (r a e) ∈ Set.Icc (0:ℝ) 1)
    (env : (Query → ℝ) → List A → List E → ℝ≥0∞) (hm : ∀ O, IsChronMeasure (env O))
    (hξ : OracleSamplable fun O h => mass (env O) h) :
    ∃ (M : Code) (p : (Query → ℝ) → List (A × E) → A → ℝ),
      (OracleSamplable fun O (x : List (A × E) × A) => p O x.1 x.2) ∧
      ∀ {O}, IsReflectiveOracle O → (∀ z, acceptProb M z O + rejectProb M z O = 1) ∧
      ∀ h : List (A × E), (∑ a, p O h a) = 1 ∧
        (∀ a, logExploration h.length / Fintype.card A ≤ p O h a) ∧
        (∀ ae : A × E, mass (completedPolicy M O) (h++[ae]) = mass (completedPolicy M O) h * p O h ae.1) ∧
        ∀ a, let γ := threshVal d
             let u := fun a e => threshVal (r a e)
             let s := score (best γ u (env O) (discountLookahead d hd h.length - 1)) γ u (env O) h
             s a ≤ (∑ b, p O h b * s b) + logExploration h.length * mass (env O) h := by
  let γ := threshVal d
  let u := fun a e => threshVal (r a e)
  have hγ : γ ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [γ,threshVal]; positivity,hd.le⟩
  let K (h : List (A × E)) := discountLookahead d hd h.length - 1
  let s (O : Query → ℝ) (h : List (A × E)) := score (best γ u (env O) (K h)) γ u (env O) h
  have htime := computable_discountLookahead d hd
  have hK : Computable K := by unfold K; computable_tac
  have hs : OracleSamplable fun O (x : List (A × E) × A) => s O x.1 x.2 :=
    OracleSamplable.comp (f := fun O (x : ℕ × List (A × E) × A) =>
      score (best γ u (env O) x.1) γ u (env O) x.2.1 x.2.2)
      (samplable_discounted_scores d r hγ hu env hm hξ) (g := fun x : List (A × E) × A => (K x.1,x))
      ((hK.comp Computable.fst).pair Computable.id)
  exact exploring_kernel s (fun O h => mass (env O) h) hs
    (fun {O} _ h a => score_nonneg (hm O) hγ hu (K h) h a)
    (fun {O} _ h a => (score_le_best (K h) h a).trans (best_bounds (hm O) hγ hu (K h+1) h).2)

private noncomputable def planningError (t : ℕ) := logExploration t + 1/((t:ℝ)+2)

private theorem antitone_planningError : Antitone planningError := by
  intro i j hij
  exact add_le_add (antitone_logExploration hij)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2))

private theorem tendsto_planningError : Tendsto planningError atTop (𝓝 0) := by
  have H : Tendsto (fun t : ℕ => 1/((t:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (f := fun t : ℕ => (t:ℝ)) (g := fun t => (t:ℝ)+2)
        (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)
  unfold planningError
  simpa only [zero_add] using tendsto_logExploration.add H

omit [DecidableEq A] [DecidableEq E] in
private theorem planning_residual (d : RatThresh) (hd : threshVal d < 1) (hξ : IsChronMeasure ξ)
    (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1) (h : List (A × E)) (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hgreedy : ∀ a,
      let s := score (best (threshVal d) u ξ (discountLookahead d hd h.length - 1)) (threshVal d) u ξ h
      s a ≤ (∑ b, p b*s b) + logExploration h.length * mass ξ h) (l : ℕ) :
    best (threshVal d) u ξ l h ≤ (∑ a, p a * score (best (threshVal d) u ξ l) (threshVal d) u ξ h a) +
      (planningError h.length + (threshVal d)^l) * mass ξ h := by
  let γ := threshVal d
  let k := discountLookahead d hd h.length - 1
  let s (j : ℕ) := score (best γ u ξ j) γ u ξ h
  have hγ : γ ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [γ,threshVal]; positivity,hd.le⟩
  have H := best_gap hξ hγ hu l (k+1) h
  have he : best γ u ξ (k+1) h ≤ (∑ a, p a*s k a) + logExploration h.length * mass ξ h := by
    apply fold_max_le (add_nonneg (sum_nonneg fun a _ => mul_nonneg (hp a) (score_nonneg hξ hγ hu k h a))
      (mul_nonneg (logExploration_pos _).le ENNReal.toReal_nonneg))
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact hgreedy a
  have ht : (∑ a, p a*s k a) ≤ (∑ a, p a*s l a) + γ^l * mass ξ h := by
    calc
      _ ≤ ∑ a, p a * (s l a + γ^l * mass ξ h) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        ((score_gap hξ hγ.1 (best_gap hξ hγ hu k l) h a).trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg hγ.1 _) hγ.2) ENNReal.toReal_nonneg) _)) (hp a)
      _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,hp1,one_mul]
  have hk : γ^(k+1) ≤ 1/((h.length:ℝ)+2) := by
    simpa only [k,Nat.sub_add_cancel (discountLookahead_pos d hd h.length)] using (discountLookahead_spec d hd h.length).1
  change best γ u ξ l h ≤ (∑ a, p a*s l a) + (planningError h.length + γ^l)*mass ξ h
  unfold planningError
  linarith only [H,he,ht,mul_le_mul_of_nonneg_right hk (show 0 ≤ mass ξ h from ENNReal.toReal_nonneg),
    add_mul (logExploration h.length) (1/((h.length:ℝ)+2)) (mass ξ h),
    add_mul (logExploration h.length + 1/((h.length:ℝ)+2)) (γ^l) (mass ξ h)]

private theorem rawValue_lower (hξ : IsChronMeasure ξ) (hγ : γ ∈ Set.Icc (0:ℝ) 1) (hγ' : γ < 1)
    (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1) (l t : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (p : List (A × E) → A → ℝ) (hsum : ∀ h, ∑ a, p h a = 1)
    (htr : ∀ h (ae : A × E), mass π (h++[ae]) = mass π h * p h ae.1)
    (hres : ∀ h : List (A × E), t ≤ h.length →
      best γ u ξ l h ≤ (∑ a, p h a * score (best γ u ξ l) γ u ξ h a) + c * mass ξ h)
    (j : ℕ) (h : List (A × E)) (hlen : t ≤ h.length) :
    mass π h * best γ u ξ l h ≤ rawValue γ u ξ π h j +
      mass π h * mass ξ h * (γ^j+c/(1-γ)) := by
  induction j generalizing h with
  | zero =>
    simp only [rawValue,range_zero,sum_empty,mul_zero,zero_add,pow_zero]
    exact (mul_le_mul_of_nonneg_left (best_bounds hξ hγ hu l h).2 ENNReal.toReal_nonneg).trans
      (le_mul_of_one_le_right (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (le_add_of_nonneg_right (div_nonneg hc (sub_nonneg.mpr hγ.2))))
  | succ j ih =>
    let g := γ^j+c/(1-γ)
    have hm : ∑ a, ∑ e, mass π (h++[(a,e)]) * mass ξ (h++[(a,e)]) = mass π h * mass ξ h := by
      simp only [htr,← Finset.mul_sum,sum_mass hξ,mul_assoc,← Finset.sum_mul,hsum,one_mul]
    have H := mul_le_mul_of_nonneg_left (hres h hlen) (show 0 ≤ mass π h from ENNReal.toReal_nonneg)
    have hscore : mass π h * (∑ a, p h a * score (best γ u ξ l) γ u ξ h a) ≤
        rawValue γ u ξ π h (j+1) + (mass π h*mass ξ h)*(γ*g) := by
      rw [rawValue_succ,← hm,Finset.sum_mul,← sum_add_distrib,Finset.mul_sum]
      apply sum_le_sum
      intro a _
      rw [score,← mul_assoc,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
      apply sum_le_sum
      intro e _
      rw [← htr h (a,e)]
      have HI := mul_le_mul_of_nonneg_left (ih (h++[(a,e)]) (by simpa using Nat.le_succ_of_le hlen)) hγ.1
      dsimp only [g]
      linear_combination (norm := (ring_nf; norm_num)) HI
    have he : γ*g+c = γ^(j+1)+c/(1-γ) := by
      dsimp [g]
      field_simp [ne_of_gt (sub_pos.mpr hγ')]; ring
    rw [← he]
    linarith only [H,hscore,mul_add (mass π h) (∑ a, p h a * score (best γ u ξ l) γ u ξ h a) (c*mass ξ h),mul_add (mass π h * mass ξ h) (γ*g) c,
      show mass π h * (c*mass ξ h) = mass π h * mass ξ h * c by ring]

private theorem rawValue_div (h : List (A × E)) (k : ℕ) :
    rawValue γ u ξ π h k / (mass π h * mass ξ h) =
      (1-γ) * ∑ j ∈ range k, γ^j * stepExpectedPayoff u ξ π h j := by
  have H (j : ℕ) := rawStep_div (u := u) (ξ := ξ) (π := π) h j
  simp only [dual,ENNReal.toReal_mul] at H
  change ∀ j, rawStep u ξ π h j / (mass π h * mass ξ h) = stepExpectedPayoff u ξ π h j at H
  simp only [rawValue,mul_div_assoc,Finset.sum_div,H]

private theorem approxOptimal_of_residual {β : ℕ → ℝ} (hβ : Antitone β) (hn : ∀ t, 0 ≤ β t)
    (hξ : IsChronMeasure ξ) (hπ : IsPolicyMeasure π) (hγ : γ ∈ Set.Icc (0:ℝ) 1) (hγ' : γ < 1)
    (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1)
    (p : List (A × E) → A → ℝ) (hsum : ∀ h, ∑ a, p h a = 1)
    (htr : ∀ h (ae : A × E), mass π (h++[ae]) = mass π h * p h ae.1)
    (hres : ∀ l (h : List (A × E)), best γ u ξ l h ≤
      (∑ a, p h a * score (best γ u ξ l) γ u ξ h a) + (β h.length + γ^l) * mass ξ h) :
    IsApproxDiscountedBayesOptimal γ u ξ π (fun t => β t/(1-γ)^2) := by
  intro h hπpos π' hπ' hp'
  have hd : 0 < 1-γ := sub_pos.mpr hγ'
  have h0 : 0 ≤ mass ξ h := ENNReal.toReal_nonneg
  rcases h0.eq_or_lt with hz | hpos
  · have step0 (p : List A → List E → ℝ≥0∞) (k : ℕ) : stepExpectedPayoff u ξ p h k = 0 := by
      rw [← rawStep_div]
      rw [dual, ENNReal.toReal_mul]
      change _ / (mass p h * mass ξ h) = 0
      simp [hz.symm]
    simp only [discountedValue,step0,mul_zero,tsum_zero,zero_add]
    exact div_nonneg (hn _) (sq_nonneg _)
  · change 0 < mass π h at hπpos
    change 0 < mass π' h at hp'
    let part (p : List A → List E → ℝ≥0∞) (k : ℕ) := (1-γ) * ∑ j ∈ range k, γ^j * stepExpectedPayoff u ξ p h j
    have hpbound (k : ℕ) : part π' k ≤ part π k + (γ^k + (β h.length + γ^k)/(1-γ)) := by
      let c := β h.length + γ^k
      have hres' (z : List (A × E)) (ht : h.length ≤ z.length) := (hres k z).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (add_le_add_left (hβ ht) (γ^k)) (show 0 ≤ mass ξ z from ENNReal.toReal_nonneg)) _)
      have Hl := rawValue_lower hξ hγ hγ' hu k h.length c (add_nonneg (hn _) (pow_nonneg hγ.1 _))
        p hsum htr hres' k h le_rfl
      have Hu := rawValue_le_best (ξ := ξ) (u := u) hπ' hγ.1 h k
      calc
        part π' k = rawValue γ u ξ π' h k/(mass π' h*mass ξ h) := (rawValue_div h k).symm
        _ ≤ (mass π' h * best γ u ξ k h)/(mass π' h*mass ξ h) :=
          div_le_div_of_nonneg_right Hu (mul_nonneg hp'.le hpos.le)
        _ = best γ u ξ k h / mass ξ h := by field_simp
        _ = (mass π h * best γ u ξ k h)/(mass π h*mass ξ h) := by field_simp
        _ ≤ (rawValue γ u ξ π h k + mass π h*mass ξ h*(γ^k+c/(1-γ)))/(mass π h*mass ξ h) :=
          div_le_div_of_nonneg_right Hl (mul_nonneg hπpos.le hpos.le)
        _ = part π k + (γ^k+c/(1-γ)) := by rw [add_div,rawValue_div]; unfold part; field_simp
    have hlim (p : List A → List E → ℝ≥0∞) (hp : IsPolicyMeasure p) :
        Tendsto (part p) atTop (𝓝 ((1-γ)*discountedValue γ u ξ p h)) :=
      (summable_payoff hγ.1 hγ' zero_le_one (fun a e => by rw [abs_of_nonneg (hu a e).1]; exact (hu a e).2)
        hξ hp h).hasSum.tendsto_sum_nat.const_mul _
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1 hγ'
    have herr : Tendsto (fun k : ℕ => γ^k + (β h.length+γ^k)/(1-γ)) atTop (𝓝 (β h.length/(1-γ))) := by
      simpa only [add_zero,zero_add] using hg.add ((tendsto_const_nhds (x := β h.length)).add hg |>.div_const (1-γ))
    have H := le_of_tendsto_of_tendsto' (hlim π' hπ') ((hlim π hπ).add herr) hpbound
    apply (le_of_mul_le_mul_left (a := 1-γ) _ hd)
    calc
      _ ≤ _ := H
      _ = (1-γ)*(discountedValue γ u ξ π h + β h.length/(1-γ)^2) := by field_simp

/-- The time-dependent expectimax machine has a vanishing subjective discounted
optimality gap. Its transition sampler is available uniformly even off its realized path. -/
theorem exists_exploring_bayesPolicy [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    (d : RatThresh) (hd : threshVal d < 1) (u : A → E → RatThresh)
    (hu : ∀ a e, threshVal (u a e) ∈ Set.Icc (0:ℝ) 1)
    (env : (Query → ℝ) → List A → List E → ℝ≥0∞) (hm : ∀ O, IsChronMeasure (env O))
    (hξ : OracleSamplable fun O h => mass (env O) h) :
    ∃ (M : Code) (p : (Query → ℝ) → List (A × E) → A → ℝ),
      (OracleSamplable fun O (x : List (A × E) × A) => p O x.1 x.2) ∧ ∀ {O}, IsReflectiveOracle O →
      (∀ z, acceptProb M z O + rejectProb M z O = 1) ∧
      IsApproxDiscountedBayesOptimal (threshVal d) (fun a e => threshVal (u a e)) (env O) (completedPolicy M O)
        (fun t => (logExploration t + 1/((t:ℝ)+2))/(1-threshVal d)^2) ∧
      ∀ h : List (A × E), (∑ a, p O h a) = 1 ∧
        (∀ a, logExploration h.length / Fintype.card A ≤ p O h a) ∧ ∀ ae : A × E,
        mass (completedPolicy M O) (h++[ae]) = mass (completedPolicy M O) h * p O h ae.1 := by
  obtain ⟨M,p,hp,H⟩ := exists_discounted_planningPolicy d hd u hu env hm hξ
  refine ⟨M,p,hp,fun {O} hO => ⟨(H hO).1,?_,fun h => ⟨((H hO).2 h).1,((H hO).2 h).2.1,((H hO).2 h).2.2.1⟩⟩⟩
  have hγ : threshVal d ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [threshVal]; positivity,hd.le⟩
  exact approxOptimal_of_residual antitone_planningError
    (fun t => add_nonneg (logExploration_pos t).le (by positivity))
    (hm O) (isPolicyMeasure_completedPolicy M O) hγ hd hu (p O)
    (fun h => ((H hO).2 h).1) (fun h => ((H hO).2 h).2.2.1)
    (fun l h => planning_residual d hd (hm O) hu h (p O h)
      (fun a => (div_nonneg (logExploration_pos _).le (Nat.cast_nonneg _)).trans (((H hO).2 h).2.1 a))
      ((H hO).2 h).1 ((H hO).2 h).2.2.2 l)

omit [DecidableEq A] [DecidableEq E] in
private theorem logExploration_of_transition (M : Code) {O : Query → ℝ} (p : List (A × E) → A → ℝ)
    [Nonempty A] (H : ∀ h : List (A × E), (∀ a, logExploration h.length / Fintype.card A ≤ p h a) ∧
      ∀ ae : A × E, mass (completedPolicy M O) (h++[ae]) = mass (completedPolicy M O) h * p h ae.1) :
    ∀ h : List (A × E), 0 < mass (completedPolicy M O) h → ∀ ae,
      logExploration h.length / Fintype.card A ≤ blockCylinderRatio (completedPolicy M O) h [ae] := by
  intro h hh ae
  change _ ≤ mass (completedPolicy M O) (h++[ae]) / mass (completedPolicy M O) h
  rw [(H h).2 ae,mul_div_cancel_left₀ _ hh.ne']
  exact (H h).1 _

private def rationalThreshold (x : ℚ) : RatThresh := ⟨x.num.toNat,x.den-1⟩

private theorem rationalThreshold_spec {x : ℚ} (hx : 0 ≤ x) : threshVal (rationalThreshold x) = (x:ℝ) := by
  have hn := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  have hnum : (x.num.toNat : ℝ) = x.num := by exact_mod_cast hn
  have hden : ((x.den-1 : ℕ) : ℝ)+1 = x.den := by exact_mod_cast Nat.sub_add_cancel x.den_pos
  simp only [rationalThreshold,threshVal,hnum,hden,Rat.cast_def]

private theorem discountedValue_affine {c b : ℝ} (hγ : 0 ≤ γ) (hg : γ < 1) (hξ : IsChronMeasure ξ)
    (hπ : IsPolicyMeasure π) (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1) (h : List (A × E))
    (hp : 0 < (dual ξ π h).toReal) :
    discountedValue γ (fun a e => c*u a e+b) ξ π h = c*discountedValue γ u ξ π h + b/(1-γ) := by
  let P (z : List (A × E)) := (dual ξ π z).toReal
  have hP : IsSeqMeasure P := (isMeasure_dual hξ hπ).toReal_isSeqMeasure
  have hstep (k : ℕ) : stepExpectedPayoff (fun a e => c*u a e+b) ξ π h k = c*stepExpectedPayoff u ξ π h k + b := by
    have hs : (∑ z ∈ words (A × E) (k+1), condProb P h z) = 1 := by
      simp only [condProb,← sum_div,hP.sum_words_append,div_self (show P h ≠ 0 from hp.ne')]
    have hz {z : List (A × E)} (hm : z ∈ words (A × E) (k+1)) :
        lastPayoff (fun a e => c*u a e+b) z = c*lastPayoff u z+b := by
      cases he : z.getLast? with
      | none =>
        have hn := List.getLast?_eq_none_iff.mp he
        simp [hn] at hm
      | some p => simp [lastPayoff,he]
    calc
      _ = ∑ z ∈ words (A × E) (k+1), (c*(condProb P h z * lastPayoff u z) + condProb P h z * b) :=
        sum_congr rfl fun z hm => by rw [hz hm]; ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,hs,one_mul]; rfl
  have hsum := summable_payoff hγ hg zero_le_one
    (fun a e => by rw [abs_of_nonneg (hu a e).1]; exact (hu a e).2) hξ hπ h
  unfold discountedValue
  simp only [hstep,mul_add,mul_left_comm (γ^_) c]
  rw [Summable.tsum_add (hsum.mul_left c) ((summable_geometric_of_lt_one hγ hg).mul_right b),
    tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one hγ hg]
  ring

private theorem approxOptimal_affine {ε : ℕ → ℝ} (hc : 0 ≤ B) (b : ℝ) (hγ : 0 ≤ γ) (hg : γ < 1)
    (hξ : IsChronMeasure ξ) (hπ : IsPolicyMeasure π) (hu : ∀ a e, u a e ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ t, 0 ≤ ε t) (ho : IsApproxDiscountedBayesOptimal γ u ξ π ε) :
    IsApproxDiscountedBayesOptimal γ (fun a e => B*u a e+b) ξ π (fun t => B*ε t) := by
  intro h hp p hp' hpp
  by_cases hpos : 0 < mass ξ h
  · have hd (q : List A → List E → ℝ≥0∞) (hq : 0 < mass q h) : 0 < (dual ξ q h).toReal := by
      rw [dual,ENNReal.toReal_mul]; exact mul_pos hq hpos
    rw [discountedValue_affine hγ hg hξ hp' hu h (hd _ hpp),discountedValue_affine hγ hg hξ hπ hu h (hd _ hp)]
    linarith only [mul_le_mul_of_nonneg_left (ho h hp p hp' hpp) hc,mul_add B (discountedValue γ u ξ π h) (ε h.length)]
  · have hh : mass ξ h = 0 := le_antisymm (le_of_not_gt hpos) ENNReal.toReal_nonneg
    have hv (q : List A → List E → ℝ≥0∞) : discountedValue γ (fun a e => B*u a e+b) ξ q h = 0 := by
      have hs (k : ℕ) : stepExpectedPayoff (fun a e => B*u a e+b) ξ q h k = 0 := by
        rw [← rawStep_div,dual,ENNReal.toReal_mul]
        change _ / (mass q h * mass ξ h) = 0
        simp [hh]
      simp [discountedValue,hs]
    rw [hv,hv,zero_add]
    exact mul_nonneg hc (he _)

private def payoffBound (r : A → E → ℚ) : ℚ := 1+∑ x : A × E, |r x.1 x.2|

omit [DecidableEq A] [DecidableEq E] in
private theorem abs_le_payoffBound (r : A → E → ℚ) (a : A) (e : E) : |r a e| ≤ payoffBound r := by
  exact (single_le_sum (f := fun x : A × E => |r x.1 x.2|) (fun _ _ => abs_nonneg _) (mem_univ (a,e))).trans
    (le_add_of_nonneg_left zero_le_one)

omit [DecidableEq A] [DecidableEq E] in
private theorem payoffBound_pos (r : A → E → ℚ) : 0 < payoffBound r :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)

/-- Bounded signed rational payoffs are rescaled before compiling the oracle machine.
Positive affine rescaling preserves continuation comparisons at every supported prefix. -/
theorem exists_rational_bayesPolicy [Nonempty A] [Nonempty E] [Primcodable A] [Primcodable E]
    (d : RatThresh) (hd : threshVal d < 1) (r : A → E → ℚ)
    (env : (Query → ℝ) → List A → List E → ℝ≥0∞) (hm : ∀ O, IsChronMeasure (env O))
    (hξ : OracleSamplable fun O h => mass (env O) h) :
    ∃ (M : Code) (p : (Query → ℝ) → List (A × E) → A → ℝ) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧ (OracleSamplable fun O (x : List (A × E) × A) => p O x.1 x.2) ∧
      ∀ {O}, IsReflectiveOracle O → (∀ z, acceptProb M z O + rejectProb M z O = 1) ∧
      IsApproxDiscountedBayesOptimal (threshVal d) (fun a e => (r a e:ℝ)) (env O) (completedPolicy M O) ε ∧
      ∀ h : List (A × E), (∑ a, p O h a) = 1 ∧ (∀ a, logExploration h.length / Fintype.card A ≤ p O h a) ∧
        ∀ ae : A × E, mass (completedPolicy M O) (h++[ae]) = mass (completedPolicy M O) h * p O h ae.1 := by
  let b := payoffBound r
  let y (a : A) (e : E) := (r a e + b)/(2*b)
  let u (a : A) (e : E) := rationalThreshold (y a e)
  have hb : 0 < b := payoffBound_pos r
  have hy (a e) : y a e ∈ Set.Icc (0:ℚ) 1 := by
    obtain ⟨h0,h1⟩ := abs_le.mp (abs_le_payoffBound r a e)
    exact ⟨div_nonneg (by dsimp [b]; linarith) (by positivity),(div_le_one (by positivity)).mpr (by dsimp [b]; linarith)⟩
  have hu (a e) : threshVal (u a e) ∈ Set.Icc (0:ℝ) 1 := by
    rw [show threshVal (u a e) = (y a e : ℝ) from rationalThreshold_spec (hy a e).1]
    exact ⟨by exact_mod_cast (hy a e).1,by exact_mod_cast (hy a e).2⟩
  obtain ⟨M,p,hp,H⟩ := exists_exploring_bayesPolicy d hd u hu env hm hξ
  let c := 2*(b:ℝ)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hal (a e) : c*threshVal (u a e) + (-(b:ℝ)) = (r a e:ℝ) := by
    dsimp only [u,c]
    rw [rationalThreshold_spec (hy a e).1]
    dsimp [y]; push_cast; field_simp; ring
  let f (t : ℕ) := planningError t/(1-threshVal d)^2
  refine ⟨M,p,fun t => c*f t,?_,hp,fun {O} hO => ⟨(H hO).1,?_,(H hO).2.2⟩⟩
  · simpa only [mul_zero,zero_div] using (tendsto_planningError.div_const ((1-threshVal d)^2)).const_mul c
  · have hex := approxOptimal_affine (B := c) (by dsimp [c]; positivity) (-(b:ℝ))
      (show 0 ≤ threshVal d by dsimp [threshVal]; positivity) hd (hm O) (isPolicyMeasure_completedPolicy M O) hu
      (ε := f) (fun t => div_nonneg (add_nonneg (logExploration_pos t).le (by positivity)) (sq_nonneg _)) (H hO).2.1
    simpa only [hal] using hex

end DiscountedDecision

open DiscountedDecision in
/-- One profile of almost surely halting oracle machines works at every reflective
oracle and against every completed world. Its total expected squared discounted
unilateral improvement, averaged over the first T rounds, tends to zero. -/
theorem exists_reflective_discounted_epsNash [Nonempty A] [Nonempty E] {n : ℕ}
    (d : RatThresh) (hd : threshVal d < 1) (r : Fin n → A → E → RatThresh)
    (hu : ∀ i a e, threshVal (r i a e) ∈ Set.Icc (0:ℝ) 1) :
    ∃ players : Fin n → Code, ∀ {O}, IsReflectiveOracle O →
      (∀ i, RealizesCompletion (players i) (players i) O) ∧
      ∀ world : Code,
      let π := fun i => completedPolicy (A := A) (E := E) (players i) O
      let μ := fun i => subjEnv (completedJointEnv world O) π i
      Tendsto (fun T : ℕ => ∑ i : Fin n, (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ words (A × E) t,
        (dual (μ i) (π i) h).toReal * discountedRegret (threshVal d) (fun a e => threshVal (r i a e))
          (μ i) (π i) h ^ 2) atTop (𝓝 0) := by
  let : Primcodable A := finAlphabet
  let : Primcodable E := finAlphabet
  let γ := threshVal d
  have hγ : γ ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [γ,threshVal]; positivity,hd.le⟩
  have H (i : Fin n) := exists_exploring_bayesPolicy d hd (r i) (hu i)
    (fun O => reflectiveGrainPrior n A E O i) (fun O => isChronMeasure_reflectiveGrainPrior n A E O i)
    (samplable_reflectiveGrainPrior i)
  choose M p hp hM using H
  refine ⟨M,fun {O} hO => ⟨fun i => RealizesCompletion.self_of_halts hO (hM i hO).1,fun world => ?_⟩⟩
  exact reflective_discounted_regret_of_exploration world M O _ hγ.1 hd (B := 1) zero_le_one
    (fun i a e => by rw [abs_of_nonneg (hu i a e).1]; exact (hu i a e).2)
    (fun _ t => planningError t/(1-γ)^2) (fun _ => by simpa using tendsto_planningError.div_const ((1-γ)^2))
    (fun i => (hM i hO).2.1) (fun i => logExploration_of_transition _ (p i O) (fun h => ((hM i hO).2.2 h).2))

namespace RepeatedGame

open DiscountedDecision

variable {n : ℕ} {S : Fin n → Type}

/-- One action choice for each player. -/
abbrev JointAction (S : Fin n → Type) := (i : Fin n) → S i

/-- A public joint-action history viewed from a single player's policy interface. -/
def history (i : Fin n) (ys : List (JointAction S)) : List (S i × (JointAction S)) := ys.map fun y => (y i,y)

variable [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] [∀ i, DecidableEq (S i)]

/-- The objective environment of a player in a simultaneous repeated game with full
monitoring. On a history consistent with its own moves, the cylinder mass is the
product of the other players' action probabilities. -/
noncomputable def opponentEnv (M : Fin n → Code) (O : Query → ℝ) (i : Fin n)
    (as : List (S i)) (ys : List (JointAction S)) : ℝ≥0∞ :=
  if as = ys.map (fun y => y i) then
    ∏ j ∈ univ.erase i, completedPolicy (M j) O (ys.map (fun y => y j)) ys else 0

/-- The cylinder law of public play when all players follow the machine profile. -/
noncomputable def playMass (M : Fin n → Code) (O : Query → ℝ) (ys : List (JointAction S)) : ℝ :=
  ∏ j, mass (completedPolicy (M j) O) (history j ys)

omit [∀ i, DecidableEq (S i)] in
theorem isSeqMeasure_playMass (M : Fin n → Code) (O : Query → ℝ) :
    IsSeqMeasure (playMass (S := S) M O) where
  nonneg _ := prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  nil := by simp [playMass,history,mass,completedPolicy,completedPolicyFrom]
  additive ys := by
    let π (i : Fin n) := completedPolicy (A := S i) (E := JointAction S) (M i) O
    have hp (i) : IsPolicyMeasure (π i) := isPolicyMeasure_completedPolicy _ _
    have he (y : JointAction S) : playMass M O (ys++[y]) =
        ∏ i, actionMass (π i) (history i ys) (y i) := by
      unfold playMass
      apply prod_congr rfl
      intro i _
      simpa only [history,List.map_append,List.map_singleton] using mass_succ (hp i) (history i ys) (y i) y
    calc
      _ = ∑ y : JointAction S, ∏ i, actionMass (π i) (history i ys) (y i) := sum_congr rfl fun y _ => he y
      _ = _ := by rw [← Fintype.prod_sum]; exact prod_congr rfl fun i _ => sum_actionMass (hp i) (history i ys)

private theorem opponent_mass (M : Fin n → Code) (O : Query → ℝ) (i : Fin n) (h : List (S i × (JointAction S))) :
    mass (opponentEnv (S := S) M O i) h =
      if h.map Prod.fst = (h.map Prod.snd).map (fun y => y i) then
        ∏ j ∈ univ.erase i, mass (completedPolicy (M j) O) (history j (h.map Prod.snd)) else 0 := by
  unfold mass opponentEnv
  split <;> simp [history,Function.comp_def,ENNReal.toReal_prod]

private noncomputable def kernel (p : ∀ j, (Query → ℝ) → List (S j × (JointAction S)) → S j → ℝ) (O : Query → ℝ)
    (i : Fin n) (h : List (S i × (JointAction S))) (a : S i) (y : (JointAction S)) : ℝ :=
  (if y i = a then 1 else 0) * ∏ j ∈ univ.erase i, p j O (history j (h.map Prod.snd)) (y j)

omit [∀ i, Nonempty (S i)] in
private theorem kernel_sum (p : ∀ j, (Query → ℝ) → List (S j × (JointAction S)) → S j → ℝ) {O : Query → ℝ}
    (P : ∀ j h, ∑ a, p j O h a = 1) (i : Fin n) (h : List (S i × (JointAction S))) (a : S i) :
    ∑ y : (JointAction S), kernel p O i h a y = 1 := by
  let w (j : Fin n) (b : S j) := if he : j=i then (if he ▸ b = a then (1:ℝ) else 0)
    else p j O (history j (h.map Prod.snd)) b
  have Hw (y : (JointAction S)) : kernel p O i h a y = ∏ j, w j (y j) := by
    rw [← Finset.mul_prod_erase univ (fun j => w j (y j)) (mem_univ i)]
    unfold kernel
    congr 1
    · simp [w]
    · exact prod_congr rfl fun j hj => by simp [w,(mem_erase.mp hj).1]
  rw [show (∑ y : (JointAction S), kernel p O i h a y) = ∑ y : (JointAction S), ∏ j, w j (y j) from sum_congr rfl fun y _ => Hw y,
    ← Fintype.prod_sum]
  apply prod_eq_one
  intro j _
  by_cases hj : j=i
  · subst j; simp [w]
  · simp [w,hj,P]

private theorem samplable_prod {D I : Type} [Primcodable D] (f : I → (Query → ℝ) → D → ℝ)
    (hf : ∀ i, OracleSamplable (f i)) (is : Finset I) :
    OracleSamplable fun O x => ∏ i ∈ is, f i O x := by
  classical
  induction is using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => OracleQuery.coin ⟨1,0⟩,Computable.const _,fun hO x => by
      norm_num [OracleQuery.coin_spec hO,threshVal,clamp01]⟩
  | @insert i l hi ih =>
    obtain ⟨q,hq,H⟩ := hf i
    obtain ⟨r,hr,R⟩ := ih
    refine ⟨fun x => OracleQuery.product (q x) (r x),?_,fun {O} hO x => ?_⟩
    · unfold OracleQuery.product; computable_tac [OracleQuery.computable_mix,OracleDraw.primrec_query]
    · simp [hi,OracleQuery.product_spec hO,H hO,R hO]

omit [∀ j, Nonempty (S j)] in
private theorem kernel_sampler [∀ j, Primcodable (S j)] [Primcodable (JointAction S)]
    (p : ∀ j, (Query → ℝ) → List (S j × (JointAction S)) → S j → ℝ)
    (hp : ∀ j, OracleSamplable fun O (x : List (S j × (JointAction S)) × S j) => p j O x.1 x.2) (i : Fin n) :
    OracleSamplable fun O (x : (List (S i × (JointAction S)) × S i) × (JointAction S)) => kernel p O i x.1.1 x.1.2 x.2 := by
  let X := (List (S i × (JointAction S)) × S i) × (JointAction S)
  let view (j : Fin n) (x : X) := (history j (x.1.1.map Prod.snd),x.2 j)
  have hc (j : Fin n) : Computable (view j) := by
    let pr (y : (JointAction S)) := y j
    have hpr := SOA.Solomonoff.Tactic.computable_of_fintype pr
    change Computable fun x : X => ((x.1.1.map Prod.snd).map (fun y => (pr y,y)),pr x.2)
    apply Computable.pair _ (hpr.comp Computable.snd)
    exact SOA.Solomonoff.Tactic.computable_list_map (g := fun _ y => (pr y,y)) (by computable_tac)
      ((hpr.comp Computable.snd).pair Computable.snd)
  obtain ⟨q,hq,H⟩ := samplable_prod (fun j O (x : X) => p j O (view j x).1 (view j x).2)
    (fun j => (hp j).comp (hc j)) (univ.erase i)
  let pick (z : (JointAction S) × S i) := decide (z.1 i = z.2)
  have hk := SOA.Solomonoff.Tactic.computable_of_fintype pick
  refine ⟨fun x => cond (pick (x.2,x.1.2)) (q x) (OracleQuery.coin ⟨0,0⟩),
    Computable.cond (hk.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))) hq (Computable.const _),
    fun {O} hO x => ?_⟩
  by_cases hx : x.2 i = x.1.2 <;> simp [pick,hx,kernel,H hO,view,OracleQuery.coin_spec hO,threshVal,clamp01]

private theorem realizes_opponents [∀ j, Primcodable (S j)] [Primcodable (JointAction S)] (M : Fin n → Code)
    (p : ∀ j, (Query → ℝ) → List (S j × (JointAction S)) → S j → ℝ)
    (hp : ∀ j, OracleSamplable fun O (x : List (S j × (JointAction S)) × S j) => p j O x.1 x.2)
    (htr : ∀ {O}, IsReflectiveOracle O → ∀ j (h : List (S j × (JointAction S))), (∑ a, p j O h a) = 1 ∧
      ∀ b : S j × (JointAction S), mass (completedPolicy (M j) O) (h++[b]) = mass (completedPolicy (M j) O) h * p j O h b.1)
    (i : Fin n) : ∃ C : Code, ∀ {O}, IsReflectiveOracle O → completedChronEnv C O = opponentEnv (S := S) M O i := by
  obtain ⟨C,H⟩ := exists_completedChronEnv_kernel (fun O => kernel p O i) (kernel_sampler p hp i)
    (fun {O} hO => kernel_sum p (fun j h => (htr hO j h).1) i)
  refine ⟨C,fun {O} hO => ?_⟩
  have hh (h : List (S i × (JointAction S))) : mass (completedChronEnv C O) h = mass (opponentEnv (S := S) M O i) h := by
    induction h using List.reverseRecOn with
    | nil =>
      simp [mass,opponentEnv,completedPolicy,completedPolicyFrom]
    | append_singleton h b ih =>
      obtain ⟨a,y⟩ := b
      rw [H hO,ih,opponent_mass,opponent_mass]
      have step (j : Fin n) : mass (completedPolicy (M j) O) (history j ((h.map Prod.snd)++[y])) =
          mass (completedPolicy (M j) O) (history j (h.map Prod.snd)) * p j O (history j (h.map Prod.snd)) (y j) := by
        simpa only [history,List.map_append,List.map_singleton] using (htr hO j (history j (h.map Prod.snd))).2 (y j,y)
      have happ (xs zs : List (S i)) (a b : S i) : xs++[a] = zs++[b] ↔ xs=zs ∧ a=b := by
        constructor
        · intro he; obtain ⟨hx,hab⟩ := List.append_inj' he rfl; exact ⟨hx,by simpa using hab⟩
        · rintro ⟨rfl,rfl⟩; rfl
      simp only [List.map_append,List.map_singleton,happ,step,Finset.prod_mul_distrib]
      by_cases hold : h.map Prod.fst = (h.map Prod.snd).map (fun y => y i) <;> by_cases ha : a=y i <;>
        simp [kernel,hold,ha,eq_comm (a := y i) (b := a)]
  funext as ys
  by_cases hl : as.length = ys.length
  · have Hh := hh (as.zip ys)
    have hn : opponentEnv (S := S) M O i as ys ≠ ⊤ := by
      unfold opponentEnv; split
      · exact ENNReal.prod_ne_top fun j _ => (isPolicyMeasure_completedPolicy _ O).isPolicy.ne_top_of_length_eq (by simp)
      · simp
    apply (ENNReal.toReal_eq_toReal_iff' ((isChronMeasure_completedChronEnv C O).isChronSemimeasure.ne_top _ _) hn).mp
    simpa only [mass,List.map_fst_zip hl.le,List.map_snd_zip hl.ge] using Hh
  · have he : as ≠ ys.map (fun y => y i) := fun e => hl (by simp [e])
    simp [opponentEnv,he,(isChronMeasure_completedChronEnv C O).length_ne hl]

/-- Unilateral improvement evaluated against the actual opponents, after the public history. -/
noncomputable def regret (γ : ℝ) (u : ∀ j, S j → (JointAction S) → ℚ) (M : Fin n → Code)
    (O : Query → ℝ) (i : Fin n) (ys : List (JointAction S)) : ℝ :=
  discountedRegret γ (fun a y => (u i a y : ℝ)) (opponentEnv (S := S) M O i) (completedPolicy (M i) O) (history i ys)

private theorem dual_history (M : Fin n → Code) (O : Query → ℝ) (i : Fin n) (ys : List (JointAction S)) :
    (dual (opponentEnv (S := S) M O i) (completedPolicy (M i) O) (history i ys)).toReal = playMass M O ys := by
  rw [dual,ENNReal.toReal_mul]
  change mass (completedPolicy (M i) O) (history i ys) * mass (opponentEnv (S := S) M O i) (history i ys) = _
  rw [opponent_mass,playMass,← mul_prod_erase univ _ (mem_univ i)]
  simp [history,Function.comp_def]

private theorem public_sum_le (M : Fin n → Code) (O : Query → ℝ) (i : Fin n)
    (r : List (S i × (JointAction S)) → ℝ) (t : ℕ) :
    (∑ ys ∈ words (JointAction S) t, playMass M O ys * r (history i ys)^2) ≤
      ∑ h ∈ words (S i × (JointAction S)) t,
        (dual (opponentEnv (S := S) M O i) (completedPolicy (M i) O) h).toReal * r h^2 := by
  let f (h : List (S i × (JointAction S))) :=
    (dual (opponentEnv (S := S) M O i) (completedPolicy (M i) O) h).toReal * r h^2
  have hinj : Function.Injective (history (S := S) i) := by
    intro x y he
    simpa [history,Function.comp_def] using congrArg (List.map Prod.snd) he
  calc
    _ = ∑ ys ∈ words (JointAction S) t, f (history i ys) := by simp only [f,dual_history]
    _ = ∑ h ∈ (words (JointAction S) t).image (history i), f h := (sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun h hm => by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
      exact mem_words.mpr (by simpa [history] using mem_words.mp hz))
      (fun h _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg (r h)))

private theorem joint_prob_large {α : Type} [Fintype α] [DecidableEq α]
    (P : List α → ℝ) (r : Fin n → List α → ℝ) (hP : ∀ h, 0 ≤ P h)
    (hm : Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ words α t,
      P h * (∑ i, r i h^2)) atTop (𝓝 0)) {e : ℝ} (he : 0 < e) :
    Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ h ∈ (words α t).filter (fun h => ∃ i, e < |r i h|), P h)
      atTop (𝓝 0) := by
  let R (h : List α) := Real.sqrt (∑ i, r i h^2)
  have HR (h) : R h^2 = ∑ i, r i h^2 := Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg _))
  have hm' := tendsto_uniformRound_prob_large P R hP (by simpa only [HR] using hm) he
  apply squeeze_zero (fun T => mul_nonneg (by positivity) (sum_nonneg fun t _ => sum_nonneg fun h _ => hP h)) _ hm'
  intro T
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro t _
  apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hP h)
  intro h hh
  obtain ⟨hmt,i,hi⟩ := mem_filter.mp hh
  have H := single_le_sum (f := fun j : Fin n => r j h^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hR : |r i h| ≤ R h := by simpa only [R,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt H
  exact mem_filter.mpr ⟨hmt,hi.trans_le (hR.trans (le_abs_self _))⟩

/-- In a repeated game with full monitoring, players can have different finite action
alphabets and arbitrary signed rational stage payoffs. One machine profile works at
every reflective oracle. Under its public play law, the Cesàro mean of the total
squared objective regret vanishes. At a uniform past round the probability that any
player can gain more than a fixed positive amount vanishes as well. -/
theorem exists_discounted_epsNash (γ : ℚ) (hγ : 0 ≤ γ) (hg : γ < 1)
    (u : ∀ j, S j → (JointAction S) → ℚ) :
    ∃ M : Fin n → Code, ∀ {O}, IsReflectiveOracle O →
      (∀ i, RealizesCompletion (M i) (M i) O) ∧
      Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ ys ∈ words (JointAction S) t,
        playMass M O ys * (∑ i, regret (γ:ℝ) u M O i ys^2)) atTop (𝓝 0) ∧
      ∀ e : ℝ, 0 < e → Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T,
        ∑ ys ∈ (words (JointAction S) t).filter (fun ys => ∃ i, e < |regret (γ:ℝ) u M O i ys|),
        playMass M O ys) atTop (𝓝 0) := by
  let (i : Fin n) : Primcodable (S i) := finAlphabet
  let : Primcodable (JointAction S) := finAlphabet
  let d := rationalThreshold γ
  have hv : threshVal d = (γ:ℝ) := rationalThreshold_spec hγ
  have hd : threshVal d < 1 := hv ▸ (by exact_mod_cast hg)
  have H (i : Fin n) := exists_rational_bayesPolicy d hd (u i)
    (reflectiveChronM (S i) (JointAction S)) (isChronMeasure_reflectiveChronM _ _) samplable_reflectiveChronM
  choose M p ε hε hp hM using H
  obtain ⟨C,HC⟩ : ∃ C : Fin n → Code, ∀ i {O}, IsReflectiveOracle O → completedChronEnv (C i) O = opponentEnv (S := S) M O i := by
    choose C hC using realizes_opponents M p hp (fun {O} hO j h => ⟨((hM j hO).2.2 h).1,((hM j hO).2.2 h).2.2⟩)
    exact ⟨C,hC⟩
  refine ⟨M,fun {O} hO => ⟨fun i => RealizesCompletion.self_of_halts hO (hM i hO).1,?_⟩⟩
  have hP := (isSeqMeasure_playMass (S := S) M O).nonneg
  have hi (i : Fin n) : Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ ys ∈ words (JointAction S) t,
      playMass M O ys * regret (γ:ℝ) u M O i ys^2) atTop (𝓝 0) := by
    let ν := opponentEnv (S := S) M O i
    let ξ := reflectiveChronM (S i) (JointAction S) O
    let π := completedPolicy (A := S i) (E := JointAction S) (M i) O
    have hm : IsChronMeasure ν := by
      dsimp [ν]; rw [← HC i hO]; exact isChronMeasure_completedChronEnv (C i) O
    have hξ := isChronMeasure_reflectiveChronM (S i) (JointAction S) O
    obtain ⟨c,hc,hf,hd⟩ := reflectiveChronM_dominates (A := S i) (E := JointAction S) O (C i)
    have hdom (as es) : c.toReal*(ν as es).toReal ≤ (ξ as es).toReal := by
      simpa only [ENNReal.toReal_mul,HC i hO,ν,ξ] using ENNReal.toReal_mono (hξ.isChronSemimeasure.ne_top _ _) (hd as es)
    have Hlocal := tendsto_meanSq_discountedRegret (hv ▸ (hM i hO).2.1) (hε i)
      (exploresBlocks_of_logExploration (logExploration_of_transition (M i) (p i O) (fun h => ((hM i hO).2.2 h).2)))
      (ENNReal.toReal_pos hc hf) hdom hm hξ (isPolicyMeasure_completedPolicy (M i) O)
      (by exact_mod_cast hγ) (by exact_mod_cast hg) (B := (payoffBound (u i):ℝ))
      (by exact_mod_cast (payoffBound_pos (u i)).le)
      (fun a e => by exact_mod_cast abs_le_payoffBound (u i) a e)
    apply squeeze_zero (fun T => mul_nonneg (by positivity) (sum_nonneg fun t _ => sum_nonneg fun ys _ =>
      mul_nonneg (hP ys) (sq_nonneg _))) _ Hlocal
    intro T
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => public_sum_le M O i
      (discountedRegret (γ:ℝ) (fun a e => (u i a e:ℝ)) ν π) t) (by positivity)
  have htot : Tendsto (fun T : ℕ => (T:ℝ)⁻¹ * ∑ t ∈ range T, ∑ ys ∈ words (JointAction S) t,
      playMass M O ys * (∑ i, regret (γ:ℝ) u M O i ys^2)) atTop (𝓝 0) := by
    have HT := tendsto_finsetSum univ (fun i _ => hi i)
    simp only [sum_const_zero] at HT
    apply HT.congr
    intro T; rw [← mul_sum,sum_comm]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    simp only [mul_sum]
  exact ⟨htot,fun e he => joint_prob_large _ (regret (γ:ℝ) u M O) hP htot he⟩

end RepeatedGame

end SOA.Agency

open SOA.Agency

#print axioms discountedRegret_eq_all_policies
#print axioms discountedRegret_le_block
#print axioms tendsto_meanSq_discountedRegret
#print axioms exploresBlocks_of_logExploration
#print axioms reflective_discounted_regret_of_exploration
#print axioms tendsto_uniformRound_prob_large
#print axioms samplable_logExploration
#print axioms computable_discountLookahead
#print axioms discountLookahead_spec
#print axioms samplable_reflectiveGrainPrior
#print axioms DiscountedDecision.samplable_discounted_scores
#print axioms DiscountedDecision.samplable_greedy
#print axioms DiscountedDecision.exists_completedPolicy_kernel
#print axioms DiscountedDecision.exists_completedChronEnv_kernel
#print axioms DiscountedDecision.exists_discounted_planningPolicy
#print axioms DiscountedDecision.exists_exploring_bayesPolicy
#print axioms DiscountedDecision.exists_rational_bayesPolicy
#print axioms exists_reflective_discounted_epsNash
#print axioms RepeatedGame.isSeqMeasure_playMass
#print axioms RepeatedGame.exists_discounted_epsNash
#print axioms discountedValue_truncation
#print axioms tendsto_discountedValue_sub_of_mergesAlong
#print axioms ae_subjectiveEpsNash_of_discountedBayesOptimal
#print axioms offPolicy_blockL1Dist_le
#print axioms offPolicy_discountedValue_sub_le
