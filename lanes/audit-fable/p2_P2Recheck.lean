import SOA.Stream.UniversalBridge

/-!
Re-check of lane P2 after corrections.

A'. `bound_and_validation`: the claim in the docstring of
    `exists_filterThenEvent_one_sub_share_ge` (bound and validation at any `ε` in the same `M U`),
    with the re-signed theorem.
B'. `odds_top_with_decomposition`: `exists_prefixMachine_odds_eq_top` with the decomposition
    conjunct that the ported statement lacks.
D.  `weight_le_componentWeight`: the claim "each weight is a lower bound for `componentWeight`",
    which the files state but do not prove.
-/

open scoped ENNReal NNReal

namespace P2Recheck

open SOA.Stream SOA.Solomonoff SOA.Stream.Experiment

theorem bound_and_validation {V : PrefixMachine (Bool × ℕ)} (hV : V.Optimal) {c : ℕ}
    (hc : ∀ (s : Bool) (m : ℕ), twoPowNeg (V.KP (!s, m)) ≤ 2 ^ c * twoPowNeg (V.KP (s, m)))
    (m : ℕ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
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
  have h0 : survival.addressBridge.rule.pathProb (List.replicate m true) ≠ 0 := by
    rw [survival_pathProb_replicate]; simp
  obtain ⟨U, hU, ε₀, hε₀, hv, -⟩ :=
    exists_universal_validates_filterThenEvent survival_isRational
      incubator_isRational incubator.isRational_censusBridge incubator.addressBridge
      (x := List.replicate m true) (List.length_replicate ..) h0 hε
  obtain ⟨k, hk⟩ := exists_filterThenEvent_one_sub_share_ge hU hV hc survival_isRational
    incubator_isRational incubator.isRational_addressBridge incubator.isRational_censusBridge
  obtain ⟨ρ, hρ, hM, hb⟩ := hk m
  exact ⟨U, hU, ⟨ε₀, hε₀, hv⟩, k, ρ, hρ, hM, (hb _ (List.length_replicate ..).le h0).2⟩

theorem KP_pure_ne {a b : Bool × ℕ} (h : b ≠ a) : (PrefixMachine.pure a).KP b = ⊤ := by
  unfold PrefixMachine.KP
  have : {q : List Bool | b ∈ (PrefixMachine.pure a).run q} = ∅ := by
    ext q
    simp only [PrefixMachine.pure, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> simp [h]
  rw [this, Set.image_empty, sInf_empty]

theorem odds_top_with_decomposition {U : MonoMachine Bool} (hU : Universal U) :
    ∃ V : PrefixMachine (Bool × ℕ), ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      (∀ h, M U h =
        2⁻¹ ^ k * twoPowNeg (V.KP (false, 0)) *
          (filterThenEvent survival incubator.addressBridge 0).pathProb h +
        2⁻¹ ^ k * twoPowNeg (V.KP (true, 0)) *
          (filterThenEvent survival incubator.censusBridge 0).pathProb h + ρ h) ∧
      share (M U) (filterThenEvent survival incubator.addressBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (false, 0))) [] /
        share (M U) (filterThenEvent survival incubator.censusBridge 0).pathProb
          (2⁻¹ ^ k * twoPowNeg (V.KP (true, 0))) [] = ⊤ := by
  refine ⟨PrefixMachine.pure (false, 0), ?_⟩
  obtain ⟨k, hk⟩ := exists_filterThenEvent_frozen_odds hU (PrefixMachine.pure (false, 0))
    survival_isRational incubator_isRational
    incubator.isRational_addressBridge incubator.isRational_censusBridge
  obtain ⟨ρ, hρ, hM, hodds, -⟩ := hk 0
  refine ⟨k, ρ, hρ, hM, ?_⟩
  rw [hodds [] le_rfl (by simp), PrefixMachine.KP_pure, KP_pure_ne (by simp)]
  simp

theorem weight_le_componentWeight {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (Bool × ℕ)) :
    ∃ k : ℕ, ∀ m : ℕ, 2⁻¹ ^ k * twoPowNeg (V.KP (false, m)) ≤
      componentWeight (M U) (filterThenEvent survival incubator.addressBridge m).pathProb := by
  obtain ⟨k, hk⟩ := exists_M_eq_filterThenEvent_add hU V survival_isRational
    incubator_isRational incubator.isRational_addressBridge incubator.isRational_censusBridge
  refine ⟨k, fun m => ?_⟩
  obtain ⟨ρ, hρ, hM⟩ := hk m
  set a₁ := (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP (true, m))
  set φ₁ := (filterThenEvent survival incubator.censusBridge m).pathProb
  have hφ₁ : IsSemimeasure φ₁ := Kernel.isSemimeasure_pathProb _
  refine le_componentWeight (ρ := fun h => a₁ * φ₁ h + ρ h) ⟨?_, fun h s => ?_⟩
    (fun x => by rw [hM, add_assoc])
  · calc a₁ * φ₁ [] + ρ [] ≤ M U [] := by rw [hM, add_assoc]; exact le_add_self
      _ ≤ 1 := (M_nil U).le
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_right (hφ₁.superadditive h s) _) (hρ.superadditive h s)

end P2Recheck

#print axioms P2Recheck.bound_and_validation
#print axioms P2Recheck.odds_top_with_decomposition
#print axioms P2Recheck.weight_le_componentWeight
