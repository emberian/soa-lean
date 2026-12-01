import SOA.Stream.Experiment
/-! Follow-up checks on SOA/Stream. -/
open SOA.Stream
open scoped ENNReal NNReal

/-- (a) With a single candidate observer (Armstrong's fifth-planet kind of existence evidence:
"would I exist?"), the address and the census bridge are the SAME bridge, for every experiment.
Histories made of such events cannot separate them. -/
example {W α : Type*} [Fintype W] (E : Experiment W Unit α) (w : W) (o : Unit) :
    E.addressBridge.sel w o = E.censusBridge.sel w o := by
  simp only [Experiment.addressBridge, Experiment.censusBridge]
  split_ifs with h
  · have : E.alive w = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩
    simp [this]
  · rfl

/-- (b) The address bridge that the n-fold world actually yields is `leaky`
(`incubator_address_rule`), and it is below the census rule on EVERY history, by 2^{-#heads}. -/
theorem audit_leaky_mul_eq_halfer (x : List Bool) :
    leaky.pathProb x * 2 ^ x.count true = halfer.pathProb x := by
  rw [leaky, halfer, pathProb_coinRule, pathProb_coinRule]
  have : ((4⁻¹ : ℝ≥0) ^ x.count true * 2⁻¹ ^ x.count false) * 2 ^ x.count true =
      2⁻¹ ^ x.count true * 2⁻¹ ^ x.count false := by
    have h4 : (4⁻¹ : ℝ≥0) = 2⁻¹ * 2⁻¹ := by
      rw [← NNReal.coe_inj]; push_cast; norm_num
    rw [h4, mul_pow]
    have h2 : (2⁻¹ : ℝ≥0) ^ x.count true * 2 ^ x.count true = 1 := by
      rw [← mul_pow]; simp
    have key : ∀ u v w : ℝ≥0, u * w = 1 → u * u * v * w = u * v := fun u v w h => by
      calc u * u * v * w = u * v * (u * w) := by ring
        _ = u * v := by rw [h, mul_one]
    exact key _ _ _ h2
  exact_mod_cast this

theorem audit_leaky_le_halfer (x : List Bool) : leaky.pathProb x ≤ halfer.pathProb x := by
  rw [← leaky_mul_eq_halfer]
  exact le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))

/-- (c) Nobody ever fails to exist in the repeated incubator: every world has a lineage. The
mass that `leaky` loses is a missed address, not a death. -/
example (n : ℕ) (ω : Fin n → Bool) : ((incubator.pow n).alive ω).Nonempty := by
  simp only [Experiment.pow]
  refine Fintype.piFinset_nonempty.2 fun i => ?_
  cases ω i <;> simp [incubator]

/-- (d) and the number of lineages doubles at each tails stage (repeated duplication). -/
example (n : ℕ) (ω : Fin n → Bool) :
    ((incubator.pow n).alive ω).card = ∏ i, (bif ω i then 1 else 2) := by
  simp only [Experiment.pow, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases ω i <;> simp [incubator]
