import SOA.Solomonoff.Combinators
import SOA.Solomonoff.Measure

/-!
# The choice of universal machine does not constrain finite conditional predictions

For every machine `U`, every machine `D` and all `h h'` with `M D h ≠ 0`,
`cond (switch k U D) h h' → cond D h h'` as `k → ∞`, while every `switch k U D` is universal
when `U` is. Whatever a computable `D` predicts after `h`, some universal machine predicts
arbitrarily closely.

The measure theory (measurability of `Produces`, independence of the first `k` bits from the
shifted rest) comes from `SOA.Solomonoff.Measure`.

## Main results

* `produces_switch`, `M_switch`: `M (switch k U D) = 2⁻¹ ^ k • M U + (1 - 2⁻¹ ^ k) • M D`.
* `tendsto_cond_switch`, `universal_cond_unconstrained`: the qualitative headline.
* `cond_switch_error`: the quantitative version, error at most `2 * 2⁻¹ ^ k / M D h`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-! ### The semimeasure of the switch machine -/

/-- The tapes on which `switch k U D` produces `h`: those starting with `k` zeros whose shift
makes `U` produce `h`, and the others, whose shift makes `D` produce `h`. -/
theorem produces_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    Produces (switch k U D) h =
      {ω | ω.take k ∈ ({List.replicate k false} : Set (List Bool)) ∧
          Tape.shift k ω ∈ Produces U h} ∪
      {ω | ω.take k ∈ ({List.replicate k false}ᶜ : Set (List Bool)) ∧
          Tape.shift k ω ∈ Produces D h} := by
  ext ω
  have key : ∀ m, (switch k U D).run (ω.take (k + m)) =
      if ω.take k = List.replicate k false then U.run ((Tape.shift k ω).take m)
      else D.run ((Tape.shift k ω).take m) := fun m => by
    rw [Tape.take_add, switch_run_append _ _ _ _ _ (Tape.length_take ω k)]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnk : n < k
    · rw [switch_run_of_lt _ _ _ _ (by rw [Tape.length_take]; exact hnk), List.prefix_nil] at hn
      subst hn
      by_cases hz : ω.take k = List.replicate k false
      · exact Or.inl ⟨hz, by simp⟩
      · exact Or.inr ⟨hz, by simp⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      rw [key] at hn
      by_cases hz : ω.take k = List.replicate k false
      · rw [ite_eq_left hz] at hn
        exact Or.inl ⟨hz, m, hn⟩
      · rw [ite_eq_right hz] at hn
        exact Or.inr ⟨hz, m, hn⟩
  · rintro (⟨hz, m, hm⟩ | ⟨hz, m, hm⟩)
    · exact ⟨k + m, by rw [key, ite_eq_left hz]; exact hm⟩
    · exact ⟨k + m, by rw [key, ite_eq_right hz]; exact hm⟩

/-- The semimeasure of the switch machine is the `2⁻¹ ^ k`-mixture of those of `U` and `D`. -/
theorem M_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    M (switch k U D) h = 2⁻¹ ^ k * M U h + (1 - 2⁻¹ ^ k) * M D h := by
  have hz : tapeMeasure {ω : Tape | ω.take k ∈ ({List.replicate k false} : Set (List Bool))} =
      2⁻¹ ^ k :=
    tapeMeasure_take_eq List.length_replicate
  have hnz : tapeMeasure
      {ω : Tape | ω.take k ∈ ({List.replicate k false}ᶜ : Set (List Bool))} = 1 - 2⁻¹ ^ k := by
    rw [← hz, ← prob_compl_eq_one_sub (measurableSet_take_mem k _)]
    rfl
  unfold M
  rw [produces_switch, measure_union,
    tapeMeasure_take_mem_and_shift_mem _ _ (measurableSet_produces U h),
    tapeMeasure_take_mem_and_shift_mem _ _ (measurableSet_produces D h), hz, hnz]
  · exact Set.disjoint_left.2 fun ω h1 h2 => h2.1 h1.1
  · exact (measurableSet_take_mem k ({List.replicate k false}ᶜ : Set (List Bool))).inter
      (measurable_shift k (measurableSet_produces D h))

/-! ### The headline -/

/-- A `2⁻¹ ^ k`-mixture of `x` and `y` tends to `y`. -/
theorem tendsto_inv_two_pow_mix (x y : ℝ≥0∞) (hx : x ≠ ⊤) :
    Tendsto (fun k : ℕ => 2⁻¹ ^ k * x + (1 - 2⁻¹ ^ k) * y) atTop (𝓝 y) := by
  have h0 : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
  have h1 : Tendsto (fun k : ℕ => 1 - (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
  have := (ENNReal.Tendsto.mul_const (b := x) h0 (Or.inr hx)).add
    (ENNReal.Tendsto.mul_const (b := y) h1 (Or.inl one_ne_zero))
  simpa using this

/-- **Universality does not constrain finite conditional predictions.** For any machines
`U` and `D` and any history `h` that `D` gives positive weight, the switch machines
`switch k U D` predict `h'` after `h` with probability tending to `D`'s prediction. -/
theorem tendsto_cond_switch (U D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) :
    Tendsto (fun k => cond (switch k U D) h h') atTop (𝓝 (cond D h h')) := by
  unfold cond
  simp only [M_switch]
  exact ENNReal.Tendsto.div
    (tendsto_inv_two_pow_mix _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U _)))
    (Or.inr hD)
    (tendsto_inv_two_pow_mix _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one U _)))
    (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one D _)))

/-- Headline, packaged: when `U` is universal, every `switch k U D` is universal and their
conditional predictions converge to `D`'s. -/
theorem universal_cond_unconstrained {U : MonoMachine α} (hU : Universal U)
    (D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) :
    (∀ k, Universal (switch k U D)) ∧
      Tendsto (fun k => cond (switch k U D) h h') atTop (𝓝 (cond D h h')) :=
  ⟨fun k => switch_universal k D hU, tendsto_cond_switch U D h h' hD⟩

/-! ### Quantitative version -/

/-- Perturbing the numerator and denominator of `X / Y` by an `A`-mixture moves it by at most
`2 * A / Y`. -/
theorem abs_mix_div_sub_div_le {A x y X Y : ℝ} (hA0 : 0 < A) (hA : A ≤ 1 / 2) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hX0 : 0 ≤ X) (hXY : X ≤ Y) (hY : 0 < Y) :
    |(A * x + (1 - A) * X) / (A * y + (1 - A) * Y) - X / Y| ≤ 2 * A / Y := by
  have hDn : 0 < A * y + (1 - A) * Y := by nlinarith
  have hDn' : (1 - A) * Y ≤ A * y + (1 - A) * Y := by nlinarith
  rw [div_sub_div _ _ hDn.ne' hY.ne', abs_div, abs_of_pos (mul_pos hDn hY)]
  have hnum : (A * x + (1 - A) * X) * Y - (A * y + (1 - A) * Y) * X = A * (x * Y - y * X) := by
    ring
  rw [hnum, div_le_div_iff₀ (mul_pos hDn hY) hY, abs_mul, abs_of_pos hA0]
  have h1 : |x * Y - y * X| ≤ Y := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : A * |x * Y - y * X| * Y ≤ A * Y * Y := by
    have := mul_le_mul_of_nonneg_left h1 hA0.le
    nlinarith
  have h3 : A * Y * Y ≤ 2 * A * ((A * y + (1 - A) * Y) * Y) := by
    have : Y ≤ 2 * (A * y + (1 - A) * Y) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hA0.le hY.le)
    nlinarith
  linarith

/-- **Quantitative headline.** For `k ≥ 1` the switch machine's conditional prediction is within
`2 * 2⁻¹ ^ k / M D h` of `D`'s (as real numbers). So `2 * 2⁻¹ ^ k < ε * M D h` gives error `< ε`. -/
theorem cond_switch_error (U D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    |(cond (switch k U D) h h').toReal - (cond D h h').toReal| ≤
      2 * (2⁻¹ : ℝ) ^ k / (M D h).toReal := by
  have fin : ∀ (T : MonoMachine α) (g : List α), M T g ≠ ⊤ := fun T g =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (M_le_one T g)
  have hreal : ∀ (T : MonoMachine α) (g : List α), (M T g).toReal ≤ 1 := fun T g =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using M_le_one T g)
  have ha : ((2⁻¹ : ℝ≥0∞) ^ k).toReal = (2⁻¹ : ℝ) ^ k := by
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv]
  have hale : (2⁻¹ : ℝ≥0∞) ^ k ≤ 1 := pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
  have hfa : (2⁻¹ : ℝ≥0∞) ^ k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hale
  have hsub : (1 - (2⁻¹ : ℝ≥0∞) ^ k).toReal = 1 - (2⁻¹ : ℝ) ^ k := by
    rw [ENNReal.toReal_sub_of_le hale ENNReal.one_ne_top, ha, ENNReal.toReal_one]
  have hfs : (1 - (2⁻¹ : ℝ≥0∞) ^ k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  unfold cond
  simp only [M_switch]
  rw [ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_add (ENNReal.mul_ne_top hfa (fin _ _)) (ENNReal.mul_ne_top hfs (fin _ _)),
    ENNReal.toReal_add (ENNReal.mul_ne_top hfa (fin _ _)) (ENNReal.mul_ne_top hfs (fin _ _))]
  simp only [ENNReal.toReal_mul, ha, hsub]
  apply abs_mix_div_sub_div_le
  · positivity
  · calc (2⁻¹ : ℝ) ^ k ≤ 2⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  · exact ENNReal.toReal_nonneg
  · exact hreal _ _
  · exact ENNReal.toReal_nonneg
  · exact hreal _ _
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_mono (fin _ _) (M_append_le D h h')
  · exact ENNReal.toReal_pos hD (fin _ _)

end SOA.Solomonoff

#print axioms SOA.Solomonoff.M_switch
#print axioms SOA.Solomonoff.tendsto_cond_switch
#print axioms SOA.Solomonoff.universal_cond_unconstrained
#print axioms SOA.Solomonoff.switch_universal
#print axioms SOA.Solomonoff.Simulates.trans
#print axioms SOA.Solomonoff.cond_switch_error
