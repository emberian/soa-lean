import SOA.Agency.ReflectiveOracle.Machine
import SOA.Agency.Chronological
import SOA.Solomonoff.Merging.Semimeasure

set_option autoImplicit false

/-!
# Reflective completion and universal mixtures

Dyadic threshold search completes each machine to a Bernoulli probability between its
raw acceptance probability and one minus its rejection probability. These probabilities
generate binary stream measures and finite-alphabet chronological environments.
Geometric description weights give universal mixtures of both kinds.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

/-- Depth-`k` dyadic binary search over threshold intervals `[num / 2^s, (num + 1) / 2^s]`
querying `O` at the midpoint `(2 * num + 1) / 2^(s + 1)` (`1609.05058` §2.2). -/
noncomputable def binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, s, num => (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ)
  | k + 1, s, num =>
    let p := clamp01 (O ⟨M, x, ⟨2 * num + 1, 2 ^ (s + 1) - 1⟩⟩)
    p * binSearchFrom M x O k (s + 1) (2 * num + 1) +
      (1 - p) * binSearchFrom M x O k (s + 1) (2 * num)

private theorem threshVal_dyadicMid (s num : ℕ) :
    threshVal ⟨2 * num + 1, 2 ^ (s + 1) - 1⟩ = (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
  unfold threshVal
  have hge : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow (s + 1) 2 (by decide)
  have hden : ((2 ^ (s + 1) - 1 : ℕ) : ℝ) + 1 = (2 ^ (s + 1) : ℝ) := by
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hden]
  push_cast
  rfl

theorem binSearchFrom_bounds (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (k s num : ℕ),
      (num : ℝ) / (2 ^ s : ℝ) ≤ binSearchFrom M x O k s num ∧
      binSearchFrom M x O k s num ≤ ((num : ℝ) + 1) / (2 ^ s : ℝ)
  | 0, s, num => by
    simp only [binSearchFrom, pow_succ]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    constructor
    · rw [div_le_div_iff₀ h2 (by positivity)]; ring_nf; linarith
    · rw [div_le_div_iff₀ (by positivity) h2]; ring_nf; linarith
  | k + 1, s, num => by
    simp only [binSearchFrom]
    obtain ⟨hu1, hu2⟩ := binSearchFrom_bounds M x O k (s + 1) (2 * num + 1)
    obtain ⟨hl1, hl2⟩ := binSearchFrom_bounds M x O k (s + 1) (2 * num)
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O ⟨M, x, ⟨2 * num + 1, 2 ^ (s + 1) - 1⟩⟩)
    have hlow_u : (num : ℝ) / (2 ^ s : ℝ) ≤ ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [pow_succ, div_le_div_iff₀ h2 (by positivity)]; push_cast; ring_nf; linarith
    have hlow_l : (num : ℝ) / (2 ^ s : ℝ) = ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      rw [pow_succ]; push_cast; field_simp
    have hhigh_u : (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
        ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      rw [pow_succ]; push_cast; field_simp; ring
    have hhigh_l : (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) ≤
        ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [pow_succ, div_le_div_iff₀ (by positivity) h2]; push_cast; ring_nf; linarith
    exact ⟨by nlinarith, by nlinarith⟩

theorem abs_binSearchFrom_succ_sub_le (M : Code) (x : ℕ) (O : Query → ℝ) :
    ∀ (k s num : ℕ),
      |binSearchFrom M x O (k + 1) s num - binSearchFrom M x O k s num| ≤
        (1 / 2 : ℝ) ^ (s + k + 2)
  | 0, s, num => by
    simp only [binSearchFrom, Nat.add_zero]
    set p := clamp01 (O ⟨M, x, ⟨2 * num + 1, 2 ^ (s + 1) - 1⟩⟩)
    obtain ⟨hp0, hp1⟩ := clamp01_mem_Icc (O ⟨M, x, ⟨2 * num + 1, 2 ^ (s + 1) - 1⟩⟩)
    have hdiff : p * ((2 * ((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 2) : ℝ)) +
        (1 - p) * ((2 * ((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 2) : ℝ)) -
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
        (2 * p - 1) * (1 / 2 : ℝ) ^ (s + 2) := by
      have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
      push_cast
      rw [one_div, inv_pow]
      field_simp
      ring
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 2) := pow_pos (by norm_num) (s + 2)
    rw [hdiff, abs_mul, abs_of_pos hpow_pos]
    have habs : |2 * p - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right habs hpow_pos.le
  | k + 1, s, num => by
    rw [binSearchFrom]
    nth_rw 3 [binSearchFrom]
    set p := clamp01 (O ⟨M, x, ⟨2 * num + 1, 2 ^ (s + 1) - 1⟩⟩)
    have hp0 : 0 ≤ p := (clamp01_mem_Icc _).1
    have hp1 : p ≤ 1 := (clamp01_mem_Icc _).2
    have ihu := abs_binSearchFrom_succ_sub_le M x O k (s + 1) (2 * num + 1)
    have ihl := abs_binSearchFrom_succ_sub_le M x O k (s + 1) (2 * num)
    have hexp : s + 1 + k + 2 = s + (k + 1) + 2 := by omega
    rw [hexp] at ihu ihl
    have hcomb : (p * binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) +
          (1 - p) * binSearchFrom M x O (k + 1) (s + 1) (2 * num)) -
        (p * binSearchFrom M x O k (s + 1) (2 * num + 1) +
          (1 - p) * binSearchFrom M x O k (s + 1) (2 * num)) =
        p * (binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) -
            binSearchFrom M x O k (s + 1) (2 * num + 1)) +
          (1 - p) * (binSearchFrom M x O (k + 1) (s + 1) (2 * num) -
            binSearchFrom M x O k (s + 1) (2 * num)) := by ring
    rw [hcomb]
    calc |p * _ + (1 - p) * _|
        ≤ |p * _| + |(1 - p) * _| := abs_add_le _ _
      _ = p * |binSearchFrom M x O (k + 1) (s + 1) (2 * num + 1) -
            binSearchFrom M x O k (s + 1) (2 * num + 1)| +
          (1 - p) * |binSearchFrom M x O (k + 1) (s + 1) (2 * num) -
            binSearchFrom M x O k (s + 1) (2 * num)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.2 hp1)]
      _ ≤ p * (1 / 2 : ℝ) ^ (s + (k + 1) + 2) +
          (1 - p) * (1 / 2 : ℝ) ^ (s + (k + 1) + 2) := by nlinarith
      _ = (1 / 2 : ℝ) ^ (s + (k + 1) + 2) := by ring

theorem cauchySeq_binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) :
    CauchySeq (fun k => binSearchFrom M x O k 0 0) := by
  refine cauchySeq_of_le_geometric (1 / 2) (1 / 4) (by norm_num) fun k => ?_
  rw [dist_comm, Real.dist_eq]
  have h := abs_binSearchFrom_succ_sub_le M x O k 0 0
  have heq : (1 / 2 : ℝ) ^ (0 + k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [Nat.zero_add, pow_add]; ring
  rwa [heq] at h

/-- **Reflectively Completed Acceptance Probability (`λ̄_M^O(1 | x)`, `1609.05058` §2.2,
`2611.14454` §1.1)**: the Cauchy limit of dyadic binary search on `O` for `(M, x)`. -/
noncomputable def completedProb (M : Code) (x : ℕ) (O : Query → ℝ) : ℝ :=
  limUnder atTop (fun k => binSearchFrom M x O k 0 0)

theorem tendsto_binSearchFrom (M : Code) (x : ℕ) (O : Query → ℝ) :
    Tendsto (fun k => binSearchFrom M x O k 0 0) atTop (𝓝 (completedProb M x O)) :=
  (cauchySeq_binSearchFrom M x O).tendsto_limUnder

theorem completedProb_mem_Icc (M : Code) (x : ℕ) (O : Query → ℝ) :
    completedProb M x O ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := tendsto_binSearchFrom M x O
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Eventually.of_forall fun k => by simpa using (binSearchFrom_bounds M x O k 0 0).1),
    le_of_tendsto_of_tendsto ht tendsto_const_nhds
      (Eventually.of_forall fun k => by simpa using (binSearchFrom_bounds M x O k 0 0).2)⟩

private theorem binSearchFrom_reflective_sandwich {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (x : ℕ) :
    ∀ (k s num : ℕ),
      (num : ℝ) / (2 ^ s : ℝ) ≤ 1 - rejectProb M x O →
      acceptProb M x O ≤ ((num : ℝ) + 1) / (2 ^ s : ℝ) →
      acceptProb M x O - (1 / 2 : ℝ) ^ (s + k + 1) ≤ binSearchFrom M x O k s num ∧
      binSearchFrom M x O k s num ≤ 1 - rejectProb M x O + (1 / 2 : ℝ) ^ (s + k + 1)
  | 0, s, num, hL, hR => by
    simp only [binSearchFrom, Nat.add_zero]
    have hmid_L : ((num : ℝ) + 1) / (2 ^ s : ℝ) - (1 / 2 : ℝ) ^ (s + 1) =
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      rw [one_div, inv_pow]; field_simp; ring
    have hmid_R : (num : ℝ) / (2 ^ s : ℝ) + (1 / 2 : ℝ) ^ (s + 1) =
        (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      rw [one_div, inv_pow]; field_simp; ring
    exact ⟨by linarith, by linarith⟩
  | k + 1, s, num, hL, hR => by
    simp only [binSearchFrom]
    set q : Query := ⟨M, x, ⟨2 * num + 1, 2 ^ (s + 1) - 1⟩⟩
    have hmid : threshVal q.threshold = (2 * (num : ℝ) + 1) / (2 ^ (s + 1) : ℝ) :=
      threshVal_dyadicMid s num
    have hp_eq : clamp01 (O q) = O q := clamp01_of_mem_Icc (hO.mem_Icc q)
    rw [hp_eq]
    have hexp : s + 1 + k + 1 = s + (k + 1) + 1 := by omega
    have hu_R : acceptProb M x O ≤ (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
      have heq : (((2 * num + 1 : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) =
          ((num : ℝ) + 1) / (2 ^ s : ℝ) := by
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [pow_succ]; push_cast; field_simp; ring
      rwa [heq]
    have hl_L : ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
      have heq : ((2 * num : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) = (num : ℝ) / (2 ^ s : ℝ) := by
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [pow_succ]; push_cast; field_simp
      rwa [heq]
    have hab : acceptProb M x O ≤ 1 - rejectProb M x O := by
      linarith [acceptProb_add_rejectProb_le_one M x O]
    rcases lt_or_ge (threshVal q.threshold) (acceptProb M x O) with hlt_a | hge_a
    · -- `mid < acceptProb`: reflectivity forces `O q = 1`:
      have hOq : O q = 1 := hO.gt_imp_one trivial hlt_a
      have hu_L : ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
        push_cast; linarith
      obtain ⟨ihu1, ihu2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num + 1)
        hu_L hu_R
      rw [hexp] at ihu1 ihu2
      rw [hOq]
      exact ⟨by linarith, by linarith⟩
    · rcases lt_or_ge (1 - rejectProb M x O) (threshVal q.threshold) with hgt_b | hle_b
      · -- `mid > 1 - rejectProb`: reflectivity forces `O q = 0`:
        have hOq : O q = 0 := hO.lt_imp_zero trivial (by linarith)
        have hl_R : acceptProb M x O ≤ (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
          push_cast; linarith
        obtain ⟨ihl1, ihl2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num)
          hl_L hl_R
        rw [hexp] at ihl1 ihl2
        rw [hOq]
        exact ⟨by linarith, by linarith⟩
      · -- `acceptProb ≤ mid ≤ 1 - rejectProb`: both halves intersect `[a, b]`:
        have hu_L : ((2 * num + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) ≤ 1 - rejectProb M x O := by
          push_cast; linarith
        have hl_R : acceptProb M x O ≤ (((2 * num : ℕ) : ℝ) + 1) / (2 ^ (s + 1) : ℝ) := by
          push_cast; linarith
        obtain ⟨ihu1, ihu2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num + 1)
          hu_L hu_R
        obtain ⟨ihl1, ihl2⟩ := binSearchFrom_reflective_sandwich hO M x k (s + 1) (2 * num)
          hl_L hl_R
        rw [hexp] at ihu1 ihu2 ihl1 ihl2
        obtain ⟨hp0, hp1⟩ := hO.mem_Icc q
        exact ⟨by nlinarith, by nlinarith⟩

/-- Lower half of the reflective completion sandwich (`1609.05058` §2.2, `2611.14454` §1.1):
`acceptProb M x O ≤ completedProb M x O`. -/
theorem acceptProb_le_completedProb {O : Query → ℝ}
    (hO : IsReflectiveOracle O) (M : Code) (x : ℕ) :
    acceptProb M x O ≤ completedProb M x O := by
  have ht := tendsto_binSearchFrom M x O
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hL0 : (0 : ℝ) / (2 ^ 0 : ℝ) ≤ 1 - rejectProb M x O := by
    simp [sub_nonneg, rejectProb_le_one M x O]
  have hR0 : acceptProb M x O ≤ ((0 : ℝ) + 1) / (2 ^ 0 : ℝ) := by
    simpa using acceptProb_le_one M x O
  have hlow : Tendsto (fun k => acceptProb M x O - (1 / 2 : ℝ) ^ (k + 1)) atTop
      (𝓝 (acceptProb M x O)) := by
    simpa using tendsto_const_nhds.sub hpow
  exact le_of_tendsto_of_tendsto hlow ht <| Eventually.of_forall fun k => by
    simpa [Nat.zero_add] using (binSearchFrom_reflective_sandwich hO M x k 0 0 hL0 hR0).1

/-- Upper half of the reflective completion sandwich (`1609.05058` §2.2, `2611.14454` §1.1):
`completedProb M x O ≤ 1 - rejectProb M x O`. -/
theorem completedProb_le_one_sub_rejectProb {O : Query → ℝ}
    (hO : IsReflectiveOracle O) (M : Code) (x : ℕ) :
    completedProb M x O ≤ 1 - rejectProb M x O := by
  have ht := tendsto_binSearchFrom M x O
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2 : ℝ)
  have hL0 : (0 : ℝ) / (2 ^ 0 : ℝ) ≤ 1 - rejectProb M x O := by
    simp [sub_nonneg, rejectProb_le_one M x O]
  have hR0 : acceptProb M x O ≤ ((0 : ℝ) + 1) / (2 ^ 0 : ℝ) := by
    simpa using acceptProb_le_one M x O
  have hhigh : Tendsto (fun k => 1 - rejectProb M x O + (1 / 2 : ℝ) ^ (k + 1)) atTop
      (𝓝 (1 - rejectProb M x O)) := by
    simpa using tendsto_const_nhds.add hpow
  exact le_of_tendsto_of_tendsto ht hhigh <| Eventually.of_forall fun k => by
    simpa [Nat.zero_add] using (binSearchFrom_reflective_sandwich hO M x k 0 0 hL0 hR0).2

/-- When `M` halts almost surely on `x` (`acceptProb + rejectProb = 1`), reflective completion
leaves its acceptance probability unchanged (`2611.14454` §1.1). -/
theorem completedProb_eq_acceptProb_of_halts {O : Query → ℝ} (hO : IsReflectiveOracle O)
    {M : Code} {x : ℕ} (hhalts : acceptProb M x O + rejectProb M x O = 1) :
    completedProb M x O = acceptProb M x O := by
  linarith [acceptProb_le_completedProb hO M x, completedProb_le_one_sub_rejectProb hO M x]

theorem OracleDraw.completedProb_sampleCmd (d : OracleDraw) {M : Code} {x : ℕ} {O : Query → ℝ}
    (hO : IsReflectiveOracle O)
    (hm : ∀ tr, Code.eval M (encode (x, tr)) = Part.some (encode (d.sampleCmd tr))) :
    completedProb M x O = d.prob O := by
  obtain ⟨ha, hh⟩ := d.sampleCmd_spec hm O
  exact (completedProb_eq_acceptProb_of_halts hO hh).trans ha

/-! ### Raw `O`-Oracle Semimeasures vs. Completed `O`-Oracle Probability Measures -/

/-- Sub-probability kernel induced directly by `M`'s raw acceptance/rejection probabilities. -/
noncomputable def rawOracleKernel (M : Code) (O : Query → ℝ) : Kernel Bool where
  toFun h b :=
    if b then ENNReal.ofReal (acceptProb M (encode h) O)
    else ENNReal.ofReal (rejectProb M (encode h) O)
  sum_le_one h := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (acceptProb_nonneg _ _ _) (rejectProb_nonneg _ _ _)]
    exact ENNReal.ofReal_le_one.2 (by linarith [acceptProb_add_rejectProb_le_one M (encode h) O])

/-- Raw `O`-oracle sequential semimeasure `λ_M^O` (`1609.05058` eq. (1)). -/
noncomputable def oracleSemimeasure (M : Code) (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  (rawOracleKernel M O).pathProb

theorem isSemimeasure_oracleSemimeasure (M : Code) (O : Query → ℝ) :
    IsSemimeasure (oracleSemimeasure M O) :=
  (rawOracleKernel M O).isSemimeasure_pathProb

/-- Stochastic kernel induced by the machine's completed acceptance probability. -/
noncomputable def completedKernel (M : Code) (O : Query → ℝ) : Kernel Bool :=
  Kernel.bernoulli fun h => ⟨_, completedProb_mem_Icc M (encode h) O⟩

theorem isStochastic_completedKernel (M : Code) (O : Query → ℝ) : (completedKernel M O).IsStochastic :=
  Kernel.isStochastic_bernoulli _

/-- **Reflectively Completed Measure `λ̄_M^O`** (`1609.05058` §2.2, `2611.14454` §2.1). -/
noncomputable def completedMeasure (M : Code) (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  (completedKernel M O).pathProb

@[simp] theorem completedMeasure_nil (M : Code) (O : Query → ℝ) :
    completedMeasure M O [] = 1 := rfl

theorem isMeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsMeasure (completedMeasure M O) :=
  Kernel.isMeasure_pathProb (isStochastic_completedKernel M O)

theorem isSemimeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsSemimeasure (completedMeasure M O) :=
  (isMeasure_completedMeasure M O).isSemimeasure

/-- **Completion Monotonicity (`1609.05058` §2.2: `λ̄_T^O(x) ≥ λ_T^O(x)`)**:
under a reflective oracle `O`, `completedMeasure M O` dominates `oracleSemimeasure M O` everywhere
with constant `1`. -/
theorem oracleSemimeasure_le_completedMeasure {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (h : List Bool) :
    oracleSemimeasure M O h ≤ completedMeasure M O h := by
  have hstep : ∀ (pre t : List Bool),
      Kernel.pathProbFrom (rawOracleKernel M O) pre t ≤
        Kernel.pathProbFrom (completedKernel M O) pre t := by
    intro pre t
    induction t generalizing pre with
    | nil => simp
    | cons b t ih =>
      simp only [Kernel.pathProbFrom_cons]
      refine mul_le_mul' ?_ (ih (pre ++ [b]))
      have h1 := acceptProb_le_completedProb hO M (encode pre)
      have h2 := completedProb_le_one_sub_rejectProb hO M (encode pre)
      cases b
      · simp only [rawOracleKernel, completedKernel, Kernel.bernoulli_apply, Bool.false_eq_true, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · simp only [rawOracleKernel, completedKernel, Kernel.bernoulli_apply, ↓reduceIte]
        exact ENNReal.ofReal_le_ofReal h1
  exact hstep [] h

/-- When `M` halts almost surely at every history, its reflective completion `completedMeasure M O`
coincides identically with `oracleSemimeasure M O`. -/
theorem completedMeasure_eq_oracleSemimeasure_of_halts {O : Query → ℝ} (hO : IsReflectiveOracle O)
    {M : Code} (hhalts : ∀ h : List Bool, acceptProb M (encode h) O + rejectProb M (encode h) O = 1) :
    completedMeasure M O = oracleSemimeasure M O := by
  have hk : completedKernel M O = rawOracleKernel M O := by
    ext h b
    have heq := completedProb_eq_acceptProb_of_halts hO (hhalts h)
    have hrej : 1 - acceptProb M (encode h) O = rejectProb M (encode h) O := by
      linarith [hhalts h]
    cases b <;> simp [completedKernel, rawOracleKernel, heq, hrej]
  unfold completedMeasure oracleSemimeasure
  rw [hk]

/-! ### Universal Reflective Solomonoff Mixture `reflectiveM O` (`2611.14454` §2.1) -/

/-- Universal prior weight `2^{-(i + 1)}` on the `i`-th `Code` in `Denumerable.ofNat Code`. -/
noncomputable def reflectiveWeight (i : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (i + 1)

theorem tsum_reflectiveWeight : ∑' i : ℕ, reflectiveWeight i = 1 :=
  tsum_geometric_two_inv_succ

/-- **Universal `O`-Reflective Solomonoff Predictor `reflectiveM O`** (`2611.14454` §2.1, `ξ^O`):
countable mixture `∑' i, 2^{-(i + 1)} * completedMeasure (ofNat Code i) O` over all `O`-oracle
probabilistic Turing machines. -/
noncomputable def reflectiveM (O : Query → ℝ) : List Bool → ℝ≥0∞ :=
  mixture reflectiveWeight (fun i => completedMeasure (ofNat Code i) O)

/-- **`reflectiveM O` is a proper probability measure** (`IsMeasure`), not merely a semimeasure. -/
theorem isMeasure_reflectiveM (O : Query → ℝ) : IsMeasure (reflectiveM O) where
  nil := by
    simp only [reflectiveM, mixture, (isMeasure_completedMeasure _ O).nil, mul_one]
    exact tsum_reflectiveWeight
  additive h := by
    simp only [reflectiveM, mixture]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun i => ?_
    rw [← Finset.mul_sum, (isMeasure_completedMeasure (ofNat Code i) O).additive h]

theorem isSemimeasure_reflectiveM (O : Query → ℝ) : IsSemimeasure (reflectiveM O) :=
  (isMeasure_reflectiveM O).isSemimeasure

/-- **Universal Dominance over `O`-Completed Environments (`2611.14454` §2.1)**:
`reflectiveM O` multiplicatively dominates `completedMeasure M O` for every `M : Code` with explicit
weight `2^{-(encode M + 1)} > 0`. -/
theorem reflectiveM_dominates_completed (O : Query → ℝ) (M : Code) (h : List Bool) :
    (2⁻¹ : ℝ≥0∞) ^ (encode M + 1) * completedMeasure M O h ≤ reflectiveM O h := by
  have h := mul_le_mixture reflectiveWeight (fun i => completedMeasure (ofNat Code i) O)
    (encode M) h
  simpa [reflectiveM, reflectiveWeight, ofNat_encode] using h

/-- **Universal Dominance over Raw `O`-Oracle Semimeasures**: under any reflective oracle `O`,
`reflectiveM O` multiplicatively dominates `oracleSemimeasure M O` for every `M : Code`. -/
theorem reflectiveM_dominates_semimeasure {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (M : Code) (h : List Bool) :
    (2⁻¹ : ℝ≥0∞) ^ (encode M + 1) * oracleSemimeasure M O h ≤ reflectiveM O h :=
  (mul_le_mul_right (oracleSemimeasure_le_completedMeasure hO M h) _).trans
    (reflectiveM_dominates_completed O M h)

/-- Step command of the fair-coin oracle machine: flips a `1/2` coin and outputs its result. -/
def fairCoinCmd : List Bool → OracleCmd :=
  (OracleDraw.coin halfThresh).sampleCmd

theorem exists_fairCoinOracleCode :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (fairCoinCmd trace)) :=
  exists_drawCode (fun _ => OracleDraw.coin halfThresh) (Computable.const _)

noncomputable def fairCoinOracleCode : Code :=
  Classical.choose exists_fairCoinOracleCode

/-- Any oracle machine whose completed probability is identically `1 / 2` on all binary histories
induces the fair-coin cylinder measure `2^{-|h|}`. -/
theorem completedMeasure_eq_pow_half_of_completedProb_half (M : Code) (O : Query → ℝ)
    (hprob : ∀ x : List Bool, completedProb M (encode x) O = 1 / 2) (h : List Bool) :
    completedMeasure M O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton x b ih =>
    rw [completedMeasure, Kernel.pathProb_append_singleton, ← completedMeasure, ih,
      List.length_append, List.length_singleton, pow_succ]
    congr 1
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    cases b
    · change ENNReal.ofReal (1 - completedProb M (encode x) O) = 2⁻¹
      rw [hprob x, hsub, hhalf]
    · change ENNReal.ofReal (completedProb M (encode x) O) = 2⁻¹
      rw [hprob x, hhalf]

theorem completedMeasure_fairCoinOracleCode {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (h : List Bool) :
    completedMeasure fairCoinOracleCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
  refine completedMeasure_eq_pow_half_of_completedProb_half fairCoinOracleCode O (fun x => ?_) h
  rw [(OracleDraw.coin halfThresh).completedProb_sampleCmd (M := fairCoinOracleCode) hO
    (Classical.choose_spec exists_fairCoinOracleCode (encode x))]
  change clamp01 (threshVal halfThresh) = 1 / 2
  rw [threshVal_halfThresh, clamp01_of_mem_Icc (by norm_num)]

/-- **`reflectiveM O` has full support (`2611.14454` §2.1)**: under any reflective oracle `O`,
every finite binary history `h` receives strictly positive probability. -/
theorem reflectiveM_pos {O : Query → ℝ} (hO : IsReflectiveOracle O) (h : List Bool) :
    0 < (reflectiveM O h).toReal := by
  refine ENNReal.toReal_pos ?_ ((isSemimeasure_reflectiveM O).ne_top h)
  have hdom := reflectiveM_dominates_completed O fairCoinOracleCode h
  rw [completedMeasure_fairCoinOracleCode hO h] at hdom
  have hpos : (2⁻¹ : ℝ≥0∞) ^ (encode fairCoinOracleCode + 1) * (2⁻¹ : ℝ≥0∞) ^ h.length ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp))
  exact fun h0 => hpos (le_antisymm (hdom.trans h0.le) zero_le)

/-- Concrete `O`-oracle environment embedding the self-referential reflective agent `liarMachine`
at every step: queries `liarQuery` and emits its answer as the stream bit. -/
noncomputable def liarStreamCmd : List Bool → OracleCmd :=
  (OracleDraw.query liarQuery).sampleCmd

theorem exists_liarStreamCode :
    ∃ c : Code, ∀ (x : ℕ) (trace : List Bool),
      Code.eval c (encode (x, trace)) = Part.some (encode (liarStreamCmd trace)) :=
  exists_drawCode (fun _ => OracleDraw.query liarQuery) (Computable.const _)

noncomputable def liarStreamCode : Code :=
  Classical.choose exists_liarStreamCode

/-- **Dominance over Embedded Self-Referential Agents**: `reflectiveM O` dominates the stream
environment `liarStreamCode` generated by querying `liarMachine`, and under any reflective oracle `O`
evaluates `liarStreamCode`'s exact uniform equilibrium law `2^{-|h|}`. -/
theorem reflectiveM_dominates_embedded_liar {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (h : List Bool) :
    completedMeasure liarStreamCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length ∧
    (2⁻¹ : ℝ≥0∞) ^ (encode liarStreamCode + 1) * (2⁻¹ : ℝ≥0∞) ^ h.length ≤ reflectiveM O h := by
  have heq : completedMeasure liarStreamCode O h = (2⁻¹ : ℝ≥0∞) ^ h.length := by
    refine completedMeasure_eq_pow_half_of_completedProb_half liarStreamCode O (fun x => ?_) h
    rw [(OracleDraw.query liarQuery).completedProb_sampleCmd (M := liarStreamCode) hO
      (Classical.choose_spec exists_liarStreamCode (encode x))]
    exact (clamp01_of_mem_Icc (hO.mem_Icc liarQuery)).trans (reflective_liar_eq_half hO)
  exact ⟨heq, heq ▸ reflectiveM_dominates_completed O liarStreamCode h⟩

/-! ### Stick-Breaking Chronological Reflective Environments and `reflectiveChronM` -/

/-- Recursive stick-breaking probability vector on `Fin m` (`m ≥ 1`) generated from a sequence of
splitting fractions `f : ℕ → ℝ` in `[0, 1]`, summing identically to `1`. -/
noncomputable def stickBreak (f : ℕ → ℝ) : ∀ {m : ℕ}, Fin m → ℝ
  | 0, i => i.elim0
  | 1, _ => 1
  | _ + 2, i =>
    Fin.cases (clamp01 (f 0))
      (fun j => (1 - clamp01 (f 0)) * stickBreak (fun k => f (k + 1)) j) i

theorem stickBreak_nonneg (f : ℕ → ℝ) : ∀ {m : ℕ} (i : Fin m), 0 ≤ stickBreak f i
  | 0, i => i.elim0
  | 1, _ => zero_le_one
  | m + 2, i => by
    refine Fin.cases ?_ ?_ i
    · exact (clamp01_mem_Icc (f 0)).1
    · intro j
      simp only [stickBreak, Fin.cases_succ]
      exact mul_nonneg (by linarith [(clamp01_mem_Icc (f 0)).2])
        (stickBreak_nonneg (fun k => f (k + 1)) j)

theorem sum_stickBreak (f : ℕ → ℝ) : ∀ {m : ℕ}, 0 < m → ∑ i : Fin m, stickBreak f i = 1
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp [stickBreak]
  | m + 2, _ => by
    rw [Fin.sum_univ_succ]
    simp only [stickBreak, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
    rw [sum_stickBreak (fun k => f (k + 1)) (Nat.succ_pos m)]
    ring

/-- Step conditional `completedChronStep M O as es a e` over any finite action type `A` and
finite nonempty percept type `E`, indexing both via `Fintype.equivFin` so no `Primcodable`
instance is needed. -/
noncomputable def completedChronStep {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) (a : A) (e : E) : ℝ≥0∞ :=
  ENNReal.ofReal <|
    stickBreak
      (fun k => completedProb M
        (encode (as.map (fun x => (Fintype.equivFin A x).val),
          es.map (fun y => (Fintype.equivFin E y).val),
          (Fintype.equivFin A a).val, k)) O)
      (Fintype.equivFin E e)

/-- Chronological environment `completedChronEnv M O` over finite `(A, E)` (`1609.05058` §3.2).
Both actions and percepts are indexed via `Fintype.equivFin` so neither `[Primcodable A]` nor
`[Primcodable E]` is required. -/
noncomputable def completedChronEnvFrom {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) : List A → List E → List A → List E → ℝ≥0∞
  | _, _, [], [] => 1
  | preA, preE, a :: as, e :: es =>
    completedChronStep M O preA preE a e *
      completedChronEnvFrom M O (preA ++ [a]) (preE ++ [e]) as es
  | _, _, _, _ => 0

noncomputable def completedChronEnv {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) (as : List A) (es : List E) : ℝ≥0∞ :=
  completedChronEnvFrom M O [] [] as es

@[simp] theorem completedChronEnv_nil {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    completedChronEnv (A := A) (E := E) M O [] [] = 1 := rfl

private theorem completedChronEnvFrom_length_ne {A E : Type} [Fintype A] [Fintype E]
    [Nonempty E] (M : Code) (O : Query → ℝ) :
    ∀ (preA : List A) (preE : List E) (as : List A) (es : List E),
      as.length ≠ es.length → completedChronEnvFrom M O preA preE as es = 0
  | _, _, [], [] => fun h => absurd rfl h
  | _, _, [], _ :: _ => fun _ => rfl
  | _, _, _ :: _, [] => fun _ => rfl
  | preA, preE, a :: as, e :: es => fun hlen => by
    simp only [List.length_cons] at hlen
    simp [completedChronEnvFrom,
      completedChronEnvFrom_length_ne M O (preA ++ [a]) (preE ++ [e]) as es (by omega)]

theorem completedChronEnvFrom_append_singleton {A E : Type} [Fintype A] [Fintype E]
    [Nonempty E] (M : Code) (O : Query → ℝ) :
    ∀ (preA : List A) (preE : List E) (as : List A) (es : List E),
      as.length = es.length → ∀ (a : A) (e : E),
      completedChronEnvFrom M O preA preE (as ++ [a]) (es ++ [e]) =
        completedChronEnvFrom M O preA preE as es *
          completedChronStep M O (preA ++ as) (preE ++ es) a e
  | preA, preE, [], [], _, a, e => by simp [completedChronEnvFrom]
  | preA, preE, a₀ :: as, e₀ :: es, hlen, a, e => by
    simp only [List.length_cons] at hlen
    have ih := completedChronEnvFrom_append_singleton M O (preA ++ [a₀]) (preE ++ [e₀])
      as es (by omega) a e
    simp only [List.cons_append, completedChronEnvFrom, ih, mul_assoc, List.append_assoc]
    rfl

theorem isChronMeasure_completedChronEnv {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (M : Code) (O : Query → ℝ) :
    IsChronMeasure (completedChronEnv (A := A) (E := E) M O) where
  nil := rfl
  length_ne hlen := completedChronEnvFrom_length_ne M O [] [] _ _ hlen
  chron_additive as es hlen a := by
    have happ : ∀ e : E, completedChronEnv M O (as ++ [a]) (es ++ [e]) =
        completedChronEnv M O as es * completedChronStep M O as es a e := by
      intro e
      simpa [completedChronEnv] using completedChronEnvFrom_append_singleton M O [] [] as es hlen a e
    simp only [happ, ← Finset.mul_sum, completedChronStep]
    set f : ℕ → ℝ := fun k =>
      completedProb M
        (encode (as.map (fun x => (Fintype.equivFin A x).val),
          es.map (fun y => (Fintype.equivFin E y).val),
          (Fintype.equivFin A a).val, k)) O
    have hsum_real : ∑ e : E, ENNReal.ofReal (stickBreak f (Fintype.equivFin E e)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => stickBreak_nonneg f _)]
      have hbij : ∑ e : E, stickBreak f (Fintype.equivFin E e) =
          ∑ i : Fin (Fintype.card E), stickBreak f i :=
        Fintype.sum_equiv (Fintype.equivFin E) _ _ fun _ => rfl
      rw [hbij, sum_stickBreak f Fintype.card_pos, ENNReal.ofReal_one]
    rw [hsum_real, mul_one]

/-- Geometric description-length prior on a family of chronological models. The model
interpreter determines whether a description denotes an environment, an opponent, or a game. -/
noncomputable def reflectiveChronPrior {A E : Type} (model : ℕ → List A → List E → ℝ≥0∞)
    (as : List A) (es : List E) : ℝ≥0∞ := ∑' i, reflectiveWeight i * model i as es

theorem reflectiveChronPrior_component_le {A E : Type} (model : ℕ → List A → List E → ℝ≥0∞)
    (i : ℕ) (as : List A) (es : List E) :
    reflectiveWeight i * model i as es ≤ reflectiveChronPrior model as es :=
  le_tsum (fun j => reflectiveWeight j * model j as es) i

theorem reflectiveChronPrior_dominates {A E : Type} (model : ℕ → List A → List E → ℝ≥0∞)
    (i : ℕ) : ChronDominates (reflectiveChronPrior model) (model i) :=
  ⟨reflectiveWeight i, pow_ne_zero _ (by simp), by simp [reflectiveWeight],
    reflectiveChronPrior_component_le model i⟩

/-- **Universal `O`-Reflective Chronological Prior `reflectiveChronM O`** (`1609.05058` §3.2, `ξ`):
mixture over all `O`-completed chronological environments `completedChronEnv (ofNat Code i) O`. -/
noncomputable def reflectiveChronM (A E : Type) [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) : List A → List E → ℝ≥0∞ :=
  reflectiveChronPrior fun i => completedChronEnv (ofNat Code i) O

theorem isChronMeasure_reflectiveChronM (A E : Type) [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) :
    IsChronMeasure (reflectiveChronM A E O) :=
  isChronMeasure_tsum tsum_reflectiveWeight (fun _ => isChronMeasure_completedChronEnv _ O)

theorem isChronSemimeasure_reflectiveChronM (A E : Type) [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) :
    IsChronSemimeasure (reflectiveChronM A E O) :=
  (isChronMeasure_reflectiveChronM A E O).isChronSemimeasure

/-- **Chronological Dominance of `reflectiveChronM O` (`1609.05058` Proposition 20)**:
`reflectiveChronM A E O` multiplicatively dominates every `completedChronEnv M O`. -/
theorem reflectiveChronM_dominates {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    (O : Query → ℝ) (M : Code) :
    ChronDominates (reflectiveChronM A E O) (completedChronEnv M O) := by
  simpa only [reflectiveChronM, ofNat_encode] using
    reflectiveChronPrior_dominates (fun i => completedChronEnv (A := A) (E := E) (ofNat Code i) O) (encode M)

theorem isBitMeasure_completedMeasure (M : Code) (O : Query → ℝ) :
    IsBitMeasure (fun x => (completedMeasure M O x).toReal) :=
  (isMeasure_completedMeasure M O).toReal_isBitMeasure

theorem isBitMeasure_reflectiveM (O : Query → ℝ) :
    IsBitMeasure (fun x => (reflectiveM O x).toReal) :=
  (isMeasure_reflectiveM O).toReal_isBitMeasure

end SOA.Agency
