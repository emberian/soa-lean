import SOA.UDASSA
open MeasureTheory Finset SOA SOA.UDASSA
open scoped ENNReal

local macro "ennreal_arith" : tactic => `(tactic| (
  rw [← ENNReal.toReal_eq_toReal_iff'
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.add_eq_top]))

/-- The module's own `momentCensus` recipe (name the observer, then one of her moments
uniformly), applied to forgetful Beauty. -/
noncomputable def forgetCensus : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w ∧ 1 ≤ x.2.val ∧ x.2.val ≤ (forgetLife x.1).length then
    ((forgetLife x.1).length : ℝ≥0∞)⁻¹ else 0⟩

/-- (U1) UDASSA, memoryless moments, census over moments: 1/2, not 2/3. -/
example : udassaPost Measure.count forgetCensus forgetContent [false] {true} = 2⁻¹ := by
  rw [udassaPost, post_count_bool]
  have key : ((2⁻¹ : ℝ≥0∞) + 2⁻¹) / (2⁻¹ + 2⁻¹ + 1) = 2⁻¹ := by ennreal_arith
  simpa [forgetCensus, momentKernel, forgetContent, forgetLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-- A prefix code for the time: moment 1 costs one bit, moment 2 two bits. -/
noncomputable def forgetClock : General.Bridge Bool (Bool × Fin 3) :=
  ⟨fun w x => if x.1 = w then (if x.2.val = 1 then 2⁻¹ else if x.2.val = 2 then 4⁻¹ else 0)
    else 0⟩

/-- (U2) UDASSA, memoryless moments, prefix-coded time: 3/5. -/
example : udassaPost Measure.count forgetClock forgetContent [false] {true} = 3 / 5 := by
  rw [udassaPost, post_count_bool]
  have key : ((2⁻¹ : ℝ≥0∞) + 4⁻¹) / (2⁻¹ + 4⁻¹ + 2⁻¹) = 3 / 5 := by ennreal_arith
  simpa [forgetClock, momentKernel, forgetContent, forgetLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-- (U3) Longevity, same contents, but weight 1 per moment (`momentAddress`, the bridge the
module uses for its 2/3): no longevity penalty, 1/2. -/
example : udassaPost Measure.count momentAddress (clockContent longevityLife) [false] {true}
    = 2⁻¹ := by
  rw [udassaPost, post_count_bool]
  have key : (1 : ℝ≥0∞) / (1 + 1) = 2⁻¹ := by ennreal_arith
  simpa [momentAddress, momentKernel, clockContent, longevityLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key

/-- (U4) `prefixKernel_eq_momentKernel`'s hypothesis fails for clock contents: a later moment's
content strictly extends an earlier one's. -/
example : clockContent (N := 2) longevityLife (true, 2) = some [false, true] ∧
    [false] <+: [false, true] ∧ [false, true] ≠ [false] := by
  refine ⟨by simp [clockContent, longevityLife], by simp, by simp⟩

/-- (U5) So on the machine side (Finney's two-part programs as composite machines, whose `M`
uses `prefixKernel`) the longevity example gives 1/2, not `longevity_udassa`'s 1/3. -/
example : General.post Measure.count momentCensus (prefixKernel (clockContent longevityLife))
    [false] {true} = 2⁻¹ := by
  rw [post_count_bool]
  have key : ((2⁻¹ : ℝ≥0∞) + 2⁻¹) / (2⁻¹ + 2⁻¹ + 1) = 2⁻¹ := by ennreal_arith
  simpa [momentCensus, prefixKernel, clockContent, longevityLife, Fintype.sum_prod_type,
    Fin.sum_univ_three] using key
