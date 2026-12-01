import SOA.Papers.Neal.FNC
open MeasureTheory SOA.Papers.Neal.FNC
open scoped ENNReal

/-- The junk case: memories of probability zero give "credence" 0/0 = 0, and
`fncPost_beauty_lt_of_lt` counts that as a strictly lower credence. -/
example : fncPost (uniform Bool) (uniform Bool) awake (∅ : Set Bool) {true} <
    fncPost (uniform Bool) (uniform Bool) awake Set.univ {true} :=
  fncPost_beauty_lt_of_lt _ MeasurableSet.univ MeasurableSet.empty (by rw [measure_empty, measure_univ]; exact one_pos)

/-- Size of the "violation": 1/(3-ε') and 1/(3-ε) differ by at most ε/4, so it vanishes in
Neal's regime (ε extremely small). -/
example (ε ε' : ℝ) (h0 : 0 ≤ ε') (h : ε' ≤ ε) (h1 : ε ≤ 1) :
    1 / (3 - ε) - 1 / (3 - ε') ≤ ε / 4 := by
  have a : 0 < 3 - ε := by linarith
  have b : 0 < 3 - ε' := by linarith
  have e : 1 / (3 - ε) - 1 / (3 - ε') = (ε - ε') / ((3 - ε) * (3 - ε')) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]

#print axioms beauty_not_lawOfTotalProbability
