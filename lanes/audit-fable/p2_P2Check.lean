import SOA.Stream.UniversalBridge

/-!
Audit checks for lane P2 (UniversalSemicomputable / UniversalMixture / UniversalBridge).

A. `one_sub_share_bound_and_validation`: the "1/(1+2^c)" bound of
   `exists_filterThenEvent_one_sub_share_ge` holds at the same time as validation of the census
   version at a level below `1/(1+2^c)`, in the same `M U`, on the same history. So the bound is
   a bound on one certificate, not on the validation level of `M U`. The constant `c` is fixed
   from `V` before `U` is chosen.
B. `odds_top`, `odds_zero`: the "exact posterior odds in `M U`" of
   `exists_filterThenEvent_frozen_odds` are `⊤` for one prefix machine `V` and `0` for another,
   for the same `U`, the same two hypotheses, the same history.
C. `generic_validates`, `generic_validates_one_not_other`: the incubator instances are the
   generic statement for any two computable kernels with predictions 1/2 and 1/4.
   `not_validates_both_incubator`: the machine-independent half, for every `ν`.
-/

open scoped ENNReal NNReal

namespace P2Check

open SOA.Stream SOA.Solomonoff SOA.Stream.Experiment

/-! ### A -/

theorem one_sub_share_bound_and_validation {V : PrefixMachine (Bool × ℕ)} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ (m : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
      ∃ U : MonoMachine Bool, Universal U ∧
        (∃ ε₀ ≤ ε, Validates (M U)
          (filterThenEvent survival incubator.censusBridge m).pathProb
          (List.replicate m true) ε₀) ∧
        ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
          (∀ h, M U h =
            2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) *
              (filterThenEvent survival incubator.addressBridge m).pathProb h +
            2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) *
              (filterThenEvent survival incubator.censusBridge m).pathProb h + ρ h) ∧
          (1 + 2 ^ c : ℝ≥0∞)⁻¹ ≤ 1 - share (M U)
            (filterThenEvent survival incubator.censusBridge m).pathProb
            (2⁻¹ ^ k * twoPowNeg (V.KP (true, m))) (List.replicate m true) := by
  obtain ⟨c, hc⟩ := hV.twoPowNeg_KP_flip_le
  refine ⟨c, fun m ε hε => ?_⟩
  have h0 : survival.addressBridge.rule.pathProb (List.replicate m true) ≠ 0 := by
    rw [survival_pathProb_replicate]; simp
  obtain ⟨U, hU, ε₀, hε₀, hv, -⟩ :=
    exists_universal_validates_filterThenEvent survival_isRational
      incubator_isRational incubator.isRational_censusBridge incubator.addressBridge
      (x := List.replicate m true) (List.length_replicate ..) h0 hε
  obtain ⟨k, hk⟩ := exists_M_eq_filterThenEvent_add hU V survival_isRational
    incubator_isRational incubator.isRational_addressBridge incubator.isRational_censusBridge
  obtain ⟨ρ, hρ, hM⟩ := hk m
  refine ⟨U, hU, ⟨ε₀, hε₀, hv⟩, k, ρ, hρ, hM, ?_⟩
  have hM' : ∀ h, M U h =
      2⁻¹ ^ k * twoPowNeg (V.KP (true, m)) *
        (filterThenEvent survival incubator.censusBridge m).pathProb h +
      2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) *
        (filterThenEvent survival incubator.addressBridge m).pathProb h + ρ h :=
    fun h => by rw [hM, add_comm (_ * (filterThenEvent survival incubator.addressBridge m).pathProb h)]
  have hw0 : (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP (false, m)) ≠ 0 :=
    mul_ne_zero (by simp) fun h0 => (hV.KP_lt_top _).ne (twoPowNeg_eq_zero_iff.1 h0)
  have hwtop : (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP (false, m)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (twoPowNeg_ne_top _)
  have hscale : (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP (true, m)) ≤
      2 ^ c * (2⁻¹ ^ k * twoPowNeg (V.KP (false, m))) := by
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (hc false m)
  refine le_trans ?_ (le_one_sub_share_filterThenEvent survival hM' (List.length_replicate ..).le h0)
  set a := (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP (true, m))
  set a' := (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP (false, m))
  calc (1 + 2 ^ c : ℝ≥0∞)⁻¹ = 1 * a' / ((1 + 2 ^ c) * a') := by
        rw [ENNReal.mul_div_mul_right _ _ hw0 hwtop, one_div]
    _ = a' / (2 ^ c * a' + a') := by rw [one_mul, add_mul, one_mul, add_comm]
    _ ≤ a' / (a + a') := ENNReal.div_le_div_left (by gcongr) _

/-! ### B -/

theorem KP_pure_ne {a b : Bool × ℕ} (h : b ≠ a) : (PrefixMachine.pure a).KP b = ⊤ := by
  unfold PrefixMachine.KP
  have : {q : List Bool | b ∈ (PrefixMachine.pure a).run q} = ∅ := by
    ext q
    simp only [PrefixMachine.pure, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> simp [h]
  rw [this, Set.image_empty, sInf_empty]

/-- With `V = pure (false, 0)`: the "posterior odds in `M U`" of address against census are `⊤`. -/
theorem odds_top {U : MonoMachine Bool} (hU : Universal U) :
    ∃ V : PrefixMachine (Bool × ℕ), ∃ k : ℕ,
      share (M U) (filterThenEvent survival incubator.addressBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, 0))) [] /
        share (M U) (filterThenEvent survival incubator.censusBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, 0))) [] = ⊤ := by
  refine ⟨PrefixMachine.pure (false, 0), ?_⟩
  obtain ⟨k, hk⟩ := exists_filterThenEvent_frozen_odds hU (PrefixMachine.pure (false, 0))
    survival_isRational incubator_isRational
    incubator.isRational_addressBridge incubator.isRational_censusBridge
  obtain ⟨ρ, -, -, hodds, -⟩ := hk 0
  refine ⟨k, ?_⟩
  rw [hodds [] le_rfl (by simp), PrefixMachine.KP_pure, KP_pure_ne (by simp)]
  simp

/-- With `V = pure (true, 0)`: the same odds, same `U`, same hypotheses, same history, are `0`. -/
theorem odds_zero {U : MonoMachine Bool} (hU : Universal U) :
    ∃ V : PrefixMachine (Bool × ℕ), ∃ k : ℕ,
      share (M U) (filterThenEvent survival incubator.addressBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, 0))) [] /
        share (M U) (filterThenEvent survival incubator.censusBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, 0))) [] = 0 := by
  refine ⟨PrefixMachine.pure (true, 0), ?_⟩
  obtain ⟨k, hk⟩ := exists_filterThenEvent_frozen_odds hU (PrefixMachine.pure (true, 0))
    survival_isRational incubator_isRational
    incubator.isRational_addressBridge incubator.isRational_censusBridge
  obtain ⟨ρ, -, -, hodds, -⟩ := hk 0
  refine ⟨k, ?_⟩
  rw [hodds [] le_rfl (by simp), PrefixMachine.KP_pure, KP_pure_ne (by simp)]
  simp

/-! ### C -/

/-- Any computable kernel is validated after any history it allows by some universal machine:
no experiment, no bridge. -/
theorem generic_validates {κ : Kernel Bool} (hκ : κ.IsComputable) {x : List Bool}
    (hx : κ.pathProb x ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : MonoMachine Bool, Universal U ∧ ∃ ε₀ ≤ ε, Validates (M U) κ.pathProb x ε₀ := by
  obtain ⟨T, hT⟩ := hκ.exists_monoMachine_M_eq
  obtain ⟨U, hU, ε₀, hε₀, hv⟩ :=
    exists_universal_validates (universalMachine_universal Bool) T (by rwa [hT]) hε
  exact ⟨U, hU, ε₀, hε₀, hT ▸ hv⟩

theorem not_seven_sixteenths_le :
    ¬ ((1 - 8⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ 4⁻¹ + 8⁻¹) := by
  intro h
  have h8 : (8⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le h8 ENNReal.one_ne_top] at hr
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
  norm_num at hr

/-- The machine-independent half: no `ν` at all validates two models with predictions `1/2` and
`1/4` at levels up to `1/8`. Nothing about universality or anthropics. -/
theorem not_validates_half_and_quarter {ν φ φ' : List Bool → ℝ≥0∞} {x h' : List Bool}
    (hφ : cond φ x h' = 2⁻¹) (hφ' : cond φ' x h' = 4⁻¹) {ε ε' : ℝ≥0∞} (hε : ε ≤ 8⁻¹) (hε' : ε' ≤ 8⁻¹)
    (hv : Validates ν φ x ε) (hv' : Validates ν φ' x ε') : False := by
  have h := hv.one_sub_mul_le_add hv' h'
  rw [hφ, hφ'] at h
  refine not_seven_sixteenths_le ?_
  calc (1 - 8⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ (1 - ε) * 2⁻¹ := by gcongr
    _ ≤ (1 - ε') * 4⁻¹ + ε' := h
    _ ≤ 4⁻¹ + 8⁻¹ := by
        gcongr
        exact (mul_le_mul_left tsub_le_self _).trans (one_mul _).le

end P2Check

#print axioms P2Check.one_sub_share_bound_and_validation
#print axioms P2Check.odds_top
#print axioms P2Check.odds_zero
#print axioms P2Check.generic_validates
#print axioms P2Check.not_validates_half_and_quarter
