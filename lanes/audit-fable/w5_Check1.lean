import SOA.Papers.Grace.GreatFilter
import SOA.Papers.Sandberg.Drake
import SOA.Papers.Muller.Exotic

open scoped ENNReal
open Finset

namespace SOA.Stream

/-- Independent steps, no condition on the total filter: uniform prior on four worlds. -/
noncomputable def indepModel : FilterModel (Bool × Bool) 1 where
  prior _ := 4⁻¹
  sum_prior := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, Fintype.card_bool]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  reach w j := if j = 0 then pairScore w.1 else pairScore w.1 * pairScore w.2
  size _ := 1

theorem indepModel_ssaWeight (p q : Bool) :
    indepModel.ssaWeight univ 0 (p, q) =
      (pairScore p : ℝ≥0∞) / ((pairScore p : ℝ≥0∞) + (pairScore p : ℝ≥0∞) * (pairScore q : ℝ≥0∞)) := by
  simp [FilterModel.ssaWeight, indepModel, Fin.sum_univ_two]

theorem indepModel_ssa_shift :
    ∑ w ∈ univ ×ˢ ({false} : Finset Bool), indepModel.prior w ≤
      indepModel.ssaProb univ 0 (univ ×ˢ ({false} : Finset Bool)) := by
  have hw1 : ∀ w, indepModel.ssaWeight univ 0 w ≤ 1 := by
    rintro ⟨p, q⟩
    rw [indepModel_ssaWeight]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  refine indepModel.sum_prior_le_ssaProb_indep univ 0 (fun _ => 2⁻¹) (fun _ => 2⁻¹)
    (fun p => (pairScore p : ℝ≥0∞)) (fun p => (pairScore p : ℝ≥0∞)) (fun p => (pairScore p : ℝ≥0∞))
    (fun q => (pairScore q : ℝ≥0∞)) {false} (fun p q => ?_) indepModel_ssaWeight
    (fun q hq q' hq' => ?_) (fun h => ?_) ?_
  · change (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹
    rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num
  · have hq0 : q = false := by simpa using hq
    have hq1 : q' = true := by simpa using hq'
    subst hq0 hq1; simp [pairScore]
  · have := Finset.sum_eq_zero_iff.1 h (false, false) (mem_univ _)
    rw [indepModel_ssaWeight] at this
    simp [indepModel, pairScore] at this
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← indepModel.sum_prior]
    exact Finset.sum_le_sum fun w _ => (mul_le_mul_right (hw1 w) _).trans (mul_one _).le

end SOA.Stream

namespace SOA.Fermi

/-- The weight of the prior in `bayes_fallible` is at most `p / Z`. -/
theorem fallibleWeight_le_div {p Z : ℝ≥0∞} (hp : p ≤ 1) (hZ : Z ≤ 1) :
    p / (p + (1 - p) * Z) ≤ p / Z := by
  refine ENNReal.div_le_div_left ?_ _
  calc Z = (p + (1 - p)) * Z := by rw [add_tsub_cancel_of_le hp, one_mul]
    _ = p * Z + (1 - p) * Z := add_mul _ _ _
    _ ≤ p + (1 - p) * Z := add_le_add_left ((mul_le_mul_right hZ _).trans (mul_one _).le) _

end SOA.Fermi

#print axioms SOA.Stream.indepModel_ssa_shift
#print axioms SOA.Fermi.fallibleWeight_le_div
