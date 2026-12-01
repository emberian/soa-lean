import SOA.Stream.EncodedBridge
import SOA.Problems.WorldReadingBridge

open scoped ENNReal

namespace W1Audit

section C1
open SOA.Solomonoff SOA.Stream

/-- The comparison with the uniform exception is one-sided. -/
theorem exists_componentWeight_uniformLeaky_eq_zero :
    ∃ (ν : List Bool → ℝ≥0∞) (κ κ' : Kernel Bool), ν [] ≤ 1 ∧
      componentWeight ν (κ.exceptAt (Kernel.uniformLeaky Bool) 0).pathProb = 0 ∧
      1 ≤ componentWeight ν (κ.exceptAt κ' 0).pathProb := by
  refine ⟨((Kernel.point true).exceptAt (Kernel.point true) 0).pathProb, Kernel.point true,
    Kernel.point true, (Kernel.pathProb_nil _).le, ?_, ?_⟩
  · have h := componentWeight_mul_le
      ((Kernel.point true).exceptAt (Kernel.point true) 0).pathProb
      ((Kernel.point true).exceptAt (Kernel.uniformLeaky Bool) 0).pathProb [false]
    have e1 := Kernel.pathProb_exceptAt_append_cons_eq (Kernel.point true) (Kernel.point true)
      (m := 0) (x := []) rfl false []
    have e2 := Kernel.pathProb_exceptAt_append_cons_eq (Kernel.point true)
      (Kernel.uniformLeaky Bool) (m := 0) (x := []) rfl false []
    simp only [List.nil_append] at e1 e2
    rw [e1, e2] at h
    simpa [Kernel.point] using h
  · refine IsComponent.le_componentWeight
      ((isComponent_iff_forall_le (Kernel.isSemimeasure_pathProb _)).2 ⟨fun x => ?_, fun x s => ?_⟩)
    · rw [one_mul]
    · rw [one_mul, one_mul]

end C1

section C2
open SOA.Solomonoff SOA.Problems.WorldReading

variable {α : Type} [Primcodable α]

theorem exists_K_zero_le {W : CondPrefixMachine (WorldData α) ℕ} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ z z' : WorldData α, W.K z 0 ≤ W.K z' 0 + c := by
  obtain ⟨c, hc⟩ := hW.exists_K_selector_le (b := fun _ : WorldData α => (0 : ℕ))
    (Computable.const 0)
  exact ⟨c, fun z z' => (hc z).trans le_add_self⟩

theorem exists_scenario_siblingIncompressible_map
    (W' : CondPrefixMachine (WorldData α) (List α)) (n : ℕ) {a b : α} (hab : a ≠ b) :
    ∃ S : Scenario α, SiblingIncompressible W' S n ∧ S.Exclusive [a] ∧ S.Possible [a] ∧
      ∃ f : List α → List α, Computable f ∧ ∀ ω, S.lifeB ω = f (S.lifeA ω) := by
  have hfin : {y : List α | (2⁻¹ : ℝ≥0∞) ^ n ≤
      twoPowNeg ((W'.fix [(0, [a])]).KP y)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (W'.fix _).tsum_twoPowNeg_KP_le_one) (by simp)
  have : Nonempty α := ⟨a⟩
  obtain ⟨y, ⟨l, rfl⟩, hy⟩ :=
    (Set.infinite_range_of_injective (List.cons_injective (a := b))).exists_notMem_finite hfin
  refine ⟨
    { Ω := Unit
      μ := fun _ => 1
      sum_μ := by simp
      lifeA := fun _ => [a]
      lifeB := fun _ => b :: l
      crowd := fun _ => []
      crowd_role := by simp },
    fun _ => ?_, fun _ => ⟨by simp [hab], by simp⟩, ⟨(), by simp, List.prefix_refl _⟩,
    fun _ => b :: l, Computable.const _, fun _ => rfl⟩
  refine not_le.1 fun hle => hy ?_
  rw [Set.mem_ofPred_eq, ← twoPowNeg_coe]
  exact twoPowNeg_antitone hle

end C2

section C4
open SOA.Solomonoff SOA.Problems.WorldReading
open CondPrefixMachine

variable {γ β : Type} [Primcodable γ] [Primcodable β]

theorem K_shortcut_snd_of_neg (W₀ : CondPrefixMachine γ β) (P : γ → Bool) (hP : Computable P)
    (y₀ y₁ : β) {z : γ} (hz : P z = false) : (shortcut W₀ P hP y₀ y₁).K z y₁ = (1 : ℕ) := by
  refine le_antisymm ?_ (le_K fun q hq => ?_)
  · have := K_le (W := shortcut W₀ P hP y₀ y₁) (z := z) (q := [false]) (y := y₁)
      (by rw [shortcut_run_false, hz]; exact Part.mem_some _)
    simpa using this
  · rcases mem_shortcut_run W₀ P hP y₀ y₁ hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨q', rfl⟩ <;> simp

theorem two_le_K_shortcut_snd_of_pos (W₀ : CondPrefixMachine γ β) (P : γ → Bool)
    (hP : Computable P) {y₀ y₁ : β} (hy : y₀ ≠ y₁) {z : γ} (hz : P z = true) :
    ((2 : ℕ) : ℕ∞) ≤ (shortcut W₀ P hP y₀ y₁).K z y₁ := by
  refine le_K fun q hq => ?_
  rcases mem_shortcut_run W₀ P hP y₀ y₁ hq with ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨q', rfl⟩
  · rw [hz] at h
    exact absurd h.symm hy
  · simp
  · simp

variable {α : Type} [Primcodable α]

/-- One outcome, no bystanders: `A` lives `[a]`, `B` lives `[b]`. -/
def pairScenario (a b : α) : Scenario α where
  Ω := Unit
  μ := fun _ => 1
  sum_μ := by simp
  lifeA := fun _ => [a]
  lifeB := fun _ => [b]
  crowd := fun _ => []
  crowd_role := by simp

open Classical in
theorem cred_pairScenario_B (W : CondPrefixMachine (WorldData α) ℕ) {a b : α} (hab : a ≠ b) :
    (pairScenario a b).cred W [b] =
      4⁻¹ * selWeight W [(1, [b])] 0 /
        (4⁻¹ * selWeight W [(1, [b])] 0 + 2⁻¹ * selWeight W [(0, [a]), (1, [b])] 1) := by
  have hba : ¬[b] <+: [a] := by simp [hab.symm]
  have h1 : streamWeight W [(0, [a])] [b] = 0 := by
    rw [streamWeight_cons W _ _ _ (by simp)]
    exact ite_eq_right hba
  have h2 : streamWeight W [(1, [b])] [b] = selWeight W [(1, [b])] 0 := by
    rw [streamWeight_cons W _ _ _ (by simp)]
    exact ite_eq_left (List.prefix_refl _)
  have h3 : streamWeight W [(0, [a]), (1, [b])] [b] = selWeight W [(0, [a]), (1, [b])] 1 := by
    change (∑ i : Fin 2, if [b] <+: ([(0, [a]), (1, [b])].get i).2 then
      selWeight W [(0, [a]), (1, [b])] i else 0) = _
    rw [Fin.sum_univ_two]
    simp [hab.symm]
  have hH : (pairScenario a b).headsMass W [b] = 4⁻¹ * selWeight W [(1, [b])] 0 := by
    change 4⁻¹ * ∑ _ω : Unit, (1 : ℝ≥0∞) * streamWeight W [(0, [a])] [b] +
      4⁻¹ * ∑ _ω : Unit, (1 : ℝ≥0∞) * streamWeight W [(1, [b])] [b] = _
    simp [h1, h2]
  have hT : (pairScenario a b).tailsMass W [b] = 2⁻¹ * selWeight W [(0, [a]), (1, [b])] 1 := by
    change 2⁻¹ * ∑ _ω : Unit, (1 : ℝ≥0∞) * streamWeight W [(0, [a]), (1, [b])] [b] = _
    simp [h3]
  rw [Scenario.cred, hH, hT]

private theorem div_add_mul_self {x : ℝ≥0∞} (k : ℝ≥0∞) (hx0 : x ≠ 0) (hxtop : x ≠ ⊤) :
    x / (x + k * x) = (1 + k)⁻¹ := by
  rw [show x + k * x = (1 + k) * x by ring, show x / ((1 + k) * x) = 1 * x / ((1 + k) * x) by
    rw [one_mul], ENNReal.mul_div_mul_right _ _ hx0 hxtop, one_div]

/-- Under the machine of `exists_optimal_cred_eq_half`, subject `B` is a thirder. -/
theorem cred_B_halfMachine (W₀ : CondPrefixMachine (WorldData α) ℕ) {a b : α} (hab : a ≠ b) :
    (pairScenario a b).cred (shortcut W₀ notPair computable_notPair 0 1) [b] = 3⁻¹ := by
  have hH : selWeight (shortcut W₀ notPair computable_notPair 0 1) [(1, [b])] 0 = 2⁻¹ ^ 1 := by
    rw [selWeight, K_shortcut_of_pos W₀ _ computable_notPair 0 1 (z := [(1, [b])])
      (by simp [notPair]), twoPowNeg_coe]
  have hT : selWeight (shortcut W₀ notPair computable_notPair 0 1) [(0, [a]), (1, [b])] 1 =
      2⁻¹ ^ 1 := by
    rw [selWeight, K_shortcut_snd_of_neg W₀ _ computable_notPair 0 1
      (z := [(0, [a]), (1, [b])]) (by simp [notPair]), twoPowNeg_coe]
  rw [cred_pairScenario_B _ hab, hH, hT]
  have h4 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 1 = 2 * (4⁻¹ * 2⁻¹ ^ 1) := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [h4, div_add_mul_self 2 (by simp) (ENNReal.mul_ne_top (by simp) (by simp))]
  norm_num

/-- Under the machine of `exists_optimal_cred_eq_third`, subject `B` has credence at least
`1/2`. -/
theorem le_cred_B_thirdMachine (W₀ : CondPrefixMachine (WorldData α) ℕ) {a b : α} (hab : a ≠ b) :
    2⁻¹ ≤ (pairScenario a b).cred
      (shortcut W₀ (fun _ => true) (Computable.const true) 0 1) [b] := by
  set W := shortcut W₀ (fun _ : WorldData α => true) (Computable.const true) 0 1 with hWdef
  have hH : selWeight W [(1, [b])] 0 = 2⁻¹ ^ 1 := by
    rw [selWeight, K_shortcut_of_pos W₀ _ (Computable.const true) 0 1 (z := [(1, [b])]) rfl,
      twoPowNeg_coe]
  have hT : selWeight W [(0, [a]), (1, [b])] 1 ≤ 2⁻¹ ^ 2 := by
    rw [selWeight, ← twoPowNeg_coe]
    exact twoPowNeg_antitone (two_le_K_shortcut_snd_of_pos W₀ _ (Computable.const true)
      (by decide) rfl)
  rw [cred_pairScenario_B _ hab, hH]
  have h4 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 2 = 4⁻¹ * 2⁻¹ ^ 1 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    ring
  have hx0 : (4 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 1 ≠ 0 := by simp
  have hxtop : (4 : ℝ≥0∞)⁻¹ * 2⁻¹ ^ 1 ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  calc (2 : ℝ≥0∞)⁻¹ = 4⁻¹ * 2⁻¹ ^ 1 / (4⁻¹ * 2⁻¹ ^ 1 + 1 * (4⁻¹ * 2⁻¹ ^ 1)) := by
        rw [div_add_mul_self 1 hx0 hxtop]; norm_num
    _ ≤ _ := by
        refine ENNReal.div_le_div_left ?_ _
        rw [one_mul, ← h4]
        gcongr

end C4

end W1Audit

#print axioms W1Audit.exists_componentWeight_uniformLeaky_eq_zero
#print axioms W1Audit.exists_K_zero_le
#print axioms W1Audit.exists_scenario_siblingIncompressible_map
#print axioms W1Audit.cred_B_halfMachine
#print axioms W1Audit.le_cred_B_thirdMachine
