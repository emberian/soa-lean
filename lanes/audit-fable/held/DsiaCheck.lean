import SOA.DSIA
open SOA.DSIA

/-- q = (1/2,1/4,1/4), first type observes O1, others O2 (the module's own example). -/
noncomputable def q3 : Fin 3 → ℝ := ![1/2, 1/4, 1/4]
def o3 : Fin 3 → Bool := ![false, true, true]

-- D(O2) = 2/3 (module proves D(O1) = 4/3)
example : anchorRatio q3 o3 true = 2/3 := by
  simp [anchorRatio, condObs, simpson, qObs, Fin.sum_univ_three, q3, o3]; norm_num

/-- D = early/late. Delaying the anchor multiplies the weight by 1/D, and under the world's own
predictive `q(O)` that has expectation 9/8, not 1. -/
example : ∑ o : Bool, qObs q3 o3 o * (anchorRatio q3 o3 o)⁻¹ = 9/8 := by
  simp [anchorRatio, condObs, simpson, qObs, Fin.sum_univ_three, q3, o3]; norm_num

/-- Total early-anchor weight of the world (summed over what may be observed) is 1/q² = 8/3;
total late-anchor weight Σ_O 1/(q|O)² is 3. -/
example : (∑ o : Bool, qObs q3 o3 o / simpson q3) = 8/3 ∧
    (∑ o : Bool, (simpson (condObs q3 o3 o))⁻¹) = 3 := by
  constructor <;>
  · simp [condObs, simpson, qObs, Fin.sum_univ_three, q3, o3]; norm_num
