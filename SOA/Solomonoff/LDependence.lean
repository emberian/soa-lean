import SOA.Solomonoff.Combinators

/-!
# The choice of universal machine does not constrain finite conditional predictions

For every machine `U`, every machine `D` and all `h h'` with `M D h ≠ 0`,
`cond (switch k U D) h h' → cond D h h'` as `k → ∞`, while every `switch k U D` is universal
when `U` is. Whatever a computable `D` predicts after `h`, some universal machine predicts
arbitrarily closely.

The measure-theoretic facts used here (measurability of `Produces`, the shift being measure
preserving, and independence of the first `k` bits from the shifted rest) are proved locally
under `ldep_` names; they duplicate lane A's `Measure.lean` and are to be deduplicated.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-! ### Shift and measurability -/

/-- Drop the first `k` bits of a tape. -/
def ldep_shift (k : ℕ) (ω : Tape) : Tape := fun i => ω (i + k)

theorem ldep_take_add (ω : Tape) (k m : ℕ) :
    ω.take (k + m) = ω.take k ++ (ldep_shift k ω).take m := by
  apply List.ext_getElem
  · simp [Tape.take]
  · intro i h1 h2
    simp only [Tape.take, List.length_ofFn] at h1
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simp [Tape.take]; omega)]
      simp [Tape.take]
    · rw [List.getElem_append_right (by simp [Tape.take]; omega)]
      simp [Tape.take, ldep_shift]
      congr 1
      omega

theorem ldep_length_take (ω : Tape) (n : ℕ) : (ω.take n).length = n := by
  simp [Tape.take]

/-- A set of tapes determined by the first `n` bits is measurable for any σ-algebra in which
those coordinates are measurable. -/
theorem ldep_measurableSet_take_of {m : MeasurableSpace Tape} (n : ℕ) (P : List Bool → Prop)
    (hm : ∀ i < n, Measurable[m] (fun ω : Tape => ω i)) :
    MeasurableSet[m] {ω : Tape | P (ω.take n)} := by
  have hf : Measurable[m] (fun (ω : Tape) (i : Fin n) => ω i) :=
    measurable_pi_iff.mpr fun i => hm i i.2
  have : {ω : Tape | P (ω.take n)} =
      (fun (ω : Tape) (i : Fin n) => ω i) ⁻¹' {f | P (List.ofFn f)} := rfl
  rw [this]
  exact hf (Set.toFinite _).measurableSet

theorem ldep_measurableSet_take (n : ℕ) (P : List Bool → Prop) :
    MeasurableSet {ω : Tape | P (ω.take n)} :=
  ldep_measurableSet_take_of n P fun i _ => measurable_pi_apply i

theorem ldep_measurableSet_produces (U : MonoMachine α) (h : List α) :
    MeasurableSet (Produces U h) := by
  have : Produces U h = ⋃ n, {ω : Tape | h <+: U.run (ω.take n)} := by
    ext ω; simp [Produces]
  rw [this]
  exact MeasurableSet.iUnion fun n => ldep_measurableSet_take n (fun l => h <+: U.run l)

theorem ldep_measurable_shift_of {m : MeasurableSpace Tape} (k : ℕ)
    (hm : ∀ i, k ≤ i → Measurable[m] (fun ω : Tape => ω i)) :
    @Measurable Tape Tape m MeasurableSpace.pi (ldep_shift k) :=
  measurable_pi_iff.mpr fun i => hm (i + k) (by omega)

theorem ldep_measurable_shift (k : ℕ) : Measurable (ldep_shift k) :=
  ldep_measurable_shift_of k fun i _ => measurable_pi_apply i

/-- The shift preserves the fair-coin measure. -/
theorem ldep_map_shift (k : ℕ) : tapeMeasure.map (ldep_shift k) = tapeMeasure := by
  have := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin)
    (f := fun i : ℕ => i + k) (add_left_injective k)
  exact this

theorem ldep_measure_shift_preimage (k : ℕ) {S : Set Tape} (hS : MeasurableSet S) :
    tapeMeasure (ldep_shift k ⁻¹' S) = tapeMeasure S := by
  rw [← Measure.map_apply (ldep_measurable_shift k) hS, ldep_map_shift]

/-- Independence: an event about the first `k` bits is independent of any event about the
tape shifted by `k`. -/
theorem ldep_indep_take_shift (k : ℕ) (P : List Bool → Prop) {S : Set Tape}
    (hS : MeasurableSet S) :
    tapeMeasure ({ω | P (ω.take k)} ∩ ldep_shift k ⁻¹' S) =
      tapeMeasure {ω | P (ω.take k)} * tapeMeasure S := by
  let m : ℕ → MeasurableSpace Tape := fun i => MeasurableSpace.comap (fun ω : Tape => ω i) ⊤
  have hind : iIndep m tapeMeasure := by
    have := iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ (b : Bool) => b)
      (fun _ => measurable_id)
    exact (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace Bool)) _ _).1 this
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace Tape) := fun i =>
    (measurable_pi_apply i).comap_le
  have hI := indep_iSup_of_disjoint hle hind
    (S := Set.Iio k) (T := Set.Ici k) (Set.Iio_disjoint_Ici le_rfl)
  rw [Indep_iff] at hI
  rw [hI, ldep_measure_shift_preimage k hS]
  · apply ldep_measurableSet_take_of
    intro i hi
    exact (comap_measurable (fun ω : Tape => ω i)).mono
      (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio k) => m j) i hi) le_rfl
  · have hsh : Measurable[⨆ i ∈ Set.Ici k, m i] (ldep_shift k) := by
      apply ldep_measurable_shift_of
      intro j hj
      exact (comap_measurable (fun ω : Tape => ω j)).mono
        (le_iSup₂ (f := fun j (_ : j ∈ Set.Ici k) => m j) j hj) le_rfl
    exact hsh hS

/-- The probability that the first `k` bits are all `false` is `2⁻¹ ^ k`. -/
theorem ldep_measure_zeros (k : ℕ) :
    tapeMeasure {ω : Tape | ω.take k = List.replicate k false} = 2⁻¹ ^ k := by
  have hset : {ω : Tape | ω.take k = List.replicate k false} =
      Set.pi (Finset.range k : Set ℕ) (fun _ => ({false} : Set Bool)) := by
    ext ω
    simp [Tape.take, List.eq_replicate_iff, Set.mem_pi]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩
  have hcoin : coin {false} = 2⁻¹ := by
    unfold coin
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.bernoulli, ENNReal.one_sub_inv_two]
  rw [hset, tapeMeasure, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [hcoin]

/-! ### The semimeasure of the switch machine -/

theorem ldep_nil_mem_produces (T : MonoMachine α) (ω : Tape) : ω ∈ Produces T [] :=
  ⟨0, List.nil_prefix⟩

theorem ldep_produces_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    Produces (switch k U D) h =
      ({ω | ω.take k = List.replicate k false} ∩ ldep_shift k ⁻¹' Produces U h) ∪
      ({ω | ¬ ω.take k = List.replicate k false} ∩ ldep_shift k ⁻¹' Produces D h) := by
  ext ω
  have key : ∀ m, (switch k U D).run (ω.take (k + m)) =
      if ω.take k = List.replicate k false then U.run ((ldep_shift k ω).take m)
      else D.run ((ldep_shift k ω).take m) := fun m => by
    rw [ldep_take_add, switch_run_append _ _ _ _ _ (ldep_length_take ω k)]
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnk : n < k
    · rw [switch_run_of_lt _ _ _ _ (by rw [ldep_length_take]; exact hnk),
        List.prefix_nil] at hn
      subst hn
      by_cases hz : ω.take k = List.replicate k false
      · exact Or.inl ⟨hz, ldep_nil_mem_produces _ _⟩
      · exact Or.inr ⟨hz, ldep_nil_mem_produces _ _⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      rw [key] at hn
      by_cases hz : ω.take k = List.replicate k false
      · rw [ite_eq_left hz] at hn; exact Or.inl ⟨hz, m, hn⟩
      · rw [ite_eq_right hz] at hn; exact Or.inr ⟨hz, m, hn⟩
  · rintro (⟨hz, m, hm⟩ | ⟨hz, m, hm⟩)
    · exact ⟨k + m, by rw [key, ite_eq_left hz]; exact hm⟩
    · exact ⟨k + m, by rw [key, ite_eq_right hz]; exact hm⟩

theorem ldep_M_le_one (T : MonoMachine α) (h : List α) : M T h ≤ 1 := prob_le_one

/-- The semimeasure of the switch machine is the `2⁻¹ ^ k`-mixture of those of `U` and `D`. -/
theorem M_switch (k : ℕ) (U D : MonoMachine α) (h : List α) :
    M (switch k U D) h = 2⁻¹ ^ k * M U h + (1 - 2⁻¹ ^ k) * M D h := by
  unfold M
  rw [ldep_produces_switch, measure_union]
  · rw [ldep_indep_take_shift k (fun l => l = List.replicate k false)
        (ldep_measurableSet_produces U h),
      ldep_indep_take_shift k (fun l => ¬ l = List.replicate k false)
        (ldep_measurableSet_produces D h), ldep_measure_zeros]
    congr 2
    have hc : {ω : Tape | ¬ ω.take k = List.replicate k false} =
        {ω : Tape | ω.take k = List.replicate k false}ᶜ := rfl
    rw [hc, prob_compl_eq_one_sub (ldep_measurableSet_take k (fun l => l = List.replicate k false)),
      ldep_measure_zeros]
  · exact Set.disjoint_left.2 fun ω h1 h2 => h2.1 h1.1
  · exact (ldep_measurableSet_take k (fun l => ¬ l = List.replicate k false)).inter
      ((ldep_measurable_shift k) (ldep_measurableSet_produces D h))

/-! ### The headline -/

theorem ldep_tendsto_mix (x y : ℝ≥0∞) (hx : x ≠ ⊤) :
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
    (ldep_tendsto_mix _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (ldep_M_le_one U _)))
    (Or.inr hD)
    (ldep_tendsto_mix _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (ldep_M_le_one U _)))
    (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top (ldep_M_le_one D _)))

/-- Headline, packaged: when `U` is universal, every `switch k U D` is universal and their
conditional predictions converge to `D`'s. -/
theorem universal_cond_unconstrained {U : MonoMachine α} (hU : Universal U)
    (D : MonoMachine α) (h h' : List α) (hD : M D h ≠ 0) :
    (∀ k, Universal (switch k U D)) ∧
      Tendsto (fun k => cond (switch k U D) h h') atTop (𝓝 (cond D h h')) :=
  ⟨fun k => switch_universal k D hU, tendsto_cond_switch U D h h' hD⟩

/-! ### Quantitative version -/

theorem ldep_M_append_le (T : MonoMachine α) (h h' : List α) : M T (h ++ h') ≤ M T h :=
  measure_mono fun _ ⟨n, hn⟩ => ⟨n, (List.prefix_append h h').trans hn⟩

theorem ldep_real_bound {A x y X Y : ℝ} (hA0 : 0 < A) (hA : A ≤ 1 / 2) (hx0 : 0 ≤ x)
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
    ne_top_of_le_ne_top ENNReal.one_ne_top (ldep_M_le_one T g)
  have hreal : ∀ (T : MonoMachine α) (g : List α), (M T g).toReal ≤ 1 := fun T g =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ldep_M_le_one T g)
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
  apply ldep_real_bound
  · positivity
  · calc (2⁻¹ : ℝ) ^ k ≤ 2⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  · exact ENNReal.toReal_nonneg
  · exact hreal _ _
  · exact ENNReal.toReal_nonneg
  · exact hreal _ _
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_mono (fin _ _) (ldep_M_append_le D h h')
  · exact ENNReal.toReal_pos hD (fin _ _)

end SOA.Solomonoff

#print axioms SOA.Solomonoff.M_switch
#print axioms SOA.Solomonoff.tendsto_cond_switch
#print axioms SOA.Solomonoff.universal_cond_unconstrained
#print axioms SOA.Solomonoff.switch_universal
#print axioms SOA.Solomonoff.Simulates.trans
#print axioms SOA.Solomonoff.cond_switch_error
