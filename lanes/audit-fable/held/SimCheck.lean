import SOA.Simulation
open MeasureTheory Finset SOA SOA.Simulation
open scoped ENNReal

local macro "ennreal_arith" : tactic => `(tactic| (
  rw [← ENNReal.toReal_eq_toReal_iff'
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])
    (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top, ENNReal.add_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top,
    ENNReal.add_eq_top]))

/-- (S1) Fixed location cost `k`: Bostrom's limit survives. With `s = 99·2^k·r` simulated
observers the description-length credence is 99/100, for every `k`. -/
example (k r : ℕ) (hr : r ≠ 0) :
    credence (99 * 2 ^ k * r) r 1 ((2 : ℝ)⁻¹ ^ k * 1) = 99 / 100 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [credence_dlBridge _ _ k one_pos (by positivity)]
  push_cast
  rw [div_eq_div_iff (by positivity) (by norm_num)]; ring

/-- (S2) `k : ℕ` only allows simulated observers to be dearer. If they are cheaper to locate by
`k` bits the credence exceeds `f_sim`. -/
example {s r k : ℕ} (hs : s ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) :
    frac s r < credence s r 1 ((2 : ℝ) ^ k) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hr' : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have h2 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) hk
  rw [frac, credence, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hs' hr']

/-- (S3) `credence_dlBridge_index` charges an index to the `2^k` simulated observers only. If the
`2^j` unsimulated ones pay for theirs too, the credence is 1/2 whatever the counts. -/
example (k j : ℕ) :
    credence (2 ^ k) (2 ^ j) ((2 : ℝ)⁻¹ ^ j) ((2 : ℝ)⁻¹ ^ k) = 1 / 2 := by
  simp only [credence]; push_cast
  have a : (2 : ℝ) ^ k * 2⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
  have b : (2 : ℝ) ^ j * 2⁻¹ ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [a, b]; norm_num

/-- (S4) `(#)` does not force equal prices: a bridge with weights 1,3 on the two unsimulated
and 3,1 on the two simulated observers gives credence `f_sim = 1/2`. -/
example : simPost (Measure.dirac ()) (⟨fun _ o => ![1, 3, 3, 1] o⟩ : General.Bridge Unit (Fin 4))
    (fun _ o => 2 ≤ o.val) Set.univ = 2⁻¹ := by
  have key : ((3 : ℝ≥0∞) + 1) / (1 + 3 + 3 + 1) = 2⁻¹ := by ennreal_arith
  simpa [simPost, simWeight, totalWeight, Fin.sum_univ_four] using key
