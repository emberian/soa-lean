import SOA.Stream.Semimeasure
import SOA.Solomonoff.Combinators
import SOA.Solomonoff.Levin

set_option autoImplicit false

/-!
# Mixtures of stream hypotheses and their posterior weights

A hypothesis about an observer's stream is a semimeasure `ν i` on finite histories: a world
sampler followed by a readout of somebody's observations, or a direct model of the stream. A
prior over hypotheses is a family of weights `a i` with `∑ a i ≤ 1`, and the mixture is
`ν = ∑ a i * ν i`. Nothing here mentions observers, worlds or bridges, and nothing assumes that
the weight of a hypothesis is independent of the history: the posterior weight
`a i * ν i h / ν h` is a quantity to compute.

## Main definitions

* `mixture a ν`: the mixture semimeasure.
* `posterior a ν i h`: the posterior weight of hypothesis `i` after the history `h`.
* `residual U w`: the part of Solomonoff's `M U` that is not routed through the codes `w i`.

## Main results

* `isSemimeasure_mixture`: a mixture with `∑ a i ≤ 1` is a semimeasure.
* `cond_mixture`: predictions are posterior-weighted averages of the hypotheses' predictions.
* `posterior_append`, `posterior_div_posterior`: Bayes' rule; posterior odds are prior odds
  times the likelihood ratio.
* `posterior_div_posterior_of_eq`: frozen odds; hypotheses that agree on the history keep their
  prior odds (the single statement of this fact in the development).
* `posterior_le_of_eq`: a hypothesis that has so far predicted exactly like another one has
  posterior weight at most its prior share against that one.
* `M_eq_tsum_add_residual`: for a universal (or any) machine `U` that simulates machines `T i`
  after pairwise incomparable codes `w i`, `M U = ∑ 2^{-|w i|} * M (T i) + residual`, exactly,
  with a semimeasure residual. So `M U` *is* a mixture in which every such family appears with
  weights `2^{-|w i|}`. The weight is that of the one chosen code `w i`: the residual contains
  every other program of `U` that computes the same `T i`, so `2^{-|w i|} * M (T i) h / M U h`
  is a lower bound on the posterior weight of the hypothesis, not its value.
* `Universal.exists_M_eq_add_add`: every pair of machines appears in a universal `M U` in this
  way; `Universal.exists_M_eq_add_of_lowerSemicomputable`: so does every lower semicomputable
  binary semimeasure (by Levin's theorem).
-/

open scoped ENNReal

namespace SOA.Stream

variable {α : Type*} {ι : Type*}

/-! ### Mixtures -/

/-- The mixture `∑ a i * ν i` of the hypotheses `ν i` with prior weights `a i`. -/
noncomputable def mixture (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  ∑' i, a i * ν i h

/-- The posterior weight of hypothesis `i` after the history `h`. -/
noncomputable def posterior (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (i : ι) (h : List α) :
    ℝ≥0∞ :=
  a i * ν i h / mixture a ν h

variable {a : ι → ℝ≥0∞} {ν : ι → List α → ℝ≥0∞}

/-- A mixture of semimeasures with weights of total mass at most `1` is a semimeasure. -/
theorem isSemimeasure_mixture (ha : ∑' i, a i ≤ 1) (hν : ∀ i, IsSemimeasure (ν i)) :
    IsSemimeasure (mixture a ν) where
  nil_le :=
    (tsum_le_tsum fun i => (mul_le_mul_right (hν i).nil_le (a i)).trans (mul_one _).le).trans
      ha
  superadditive h s := by
    simp only [mixture]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun i => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right ((hν i).superadditive h s) _

/-- A mixture dominates each of its hypotheses, with the prior weight as the constant. -/
theorem mul_le_mixture (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (i : ι) (h : List α) :
    a i * ν i h ≤ mixture a ν h :=
  le_tsum (fun i => a i * ν i h) i

theorem posterior_le_one (a : ι → ℝ≥0∞) (ν : ι → List α → ℝ≥0∞) (i : ι) (h : List α) :
    posterior a ν i h ≤ 1 :=
  (ENNReal.div_le_div_right (mul_le_mixture a ν i h) _).trans ENNReal.div_self_le_one

/-- Posterior weights sum to `1`. -/
theorem tsum_posterior {h : List α} (h0 : mixture a ν h ≠ 0) (htop : mixture a ν h ≠ ⊤) :
    ∑' i, posterior a ν i h = 1 := by
  simp only [posterior, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel h0 htop

theorem posterior_mul_cond (hν : ∀ i, IsSemimeasure (ν i)) (i : ι) (h h' : List α) :
    posterior a ν i h * cond (ν i) h h' = a i * ν i (h ++ h') / mixture a ν h :=
  mul_div_mul_cond (hν i) _ _ h h'

/-- **Predictions of a mixture.** The predictive probability of a continuation is the average of
the hypotheses' predictions, weighted by their posterior weights after the history. -/
theorem cond_mixture (hν : ∀ i, IsSemimeasure (ν i)) (h h' : List α) :
    cond (mixture a ν) h h' = ∑' i, posterior a ν i h * cond (ν i) h h' := by
  simp only [posterior_mul_cond hν, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  rfl

/-- **Bayes' rule for hypotheses.** -/
theorem posterior_append (hν : ∀ i, IsSemimeasure (ν i)) (i : ι) (h h' : List α)
    (htop : mixture a ν (h ++ h') ≠ ⊤) :
    posterior a ν i (h ++ h') * cond (mixture a ν) h h' =
      posterior a ν i h * cond (ν i) h h' := by
  rw [posterior_mul_cond hν]
  by_cases h0 : mixture a ν (h ++ h') = 0
  · have : a i * ν i (h ++ h') = 0 := le_antisymm ((mul_le_mixture a ν i _).trans h0.le) zero_le
    simp [posterior, this]
  · rw [posterior, cond, ENNReal.div_mul_div_cancel h0 htop]

/-- **Posterior odds are prior odds times the likelihood ratio.** -/
theorem posterior_div_posterior (i j : ι) {h : List α} (h0 : mixture a ν h ≠ 0)
    (htop : mixture a ν h ≠ ⊤) :
    posterior a ν i h / posterior a ν j h = a i * ν i h / (a j * ν j h) := by
  simp only [posterior, div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr (by simpa using h0)) (Or.inr (by simpa using htop)), inv_inv]
  calc a i * ν i h * (mixture a ν h)⁻¹ * ((a j * ν j h)⁻¹ * mixture a ν h)
      = a i * ν i h * (a j * ν j h)⁻¹ * (mixture a ν h * (mixture a ν h)⁻¹) := by ring
    _ = a i * ν i h * (a j * ν j h)⁻¹ := by rw [ENNReal.mul_inv_cancel h0 htop, mul_one]

/-- **Frozen odds.** Two hypotheses that give the history `h` the same probability have
posterior odds equal to their prior odds. This is `posterior_div_posterior` with likelihood
ratio `1`, and it is the one place the fact is proved: every "frozen odds" statement of the
anthropic layer (an exception rule against its global rule, the address against the census
version of single-observer filters, two members of one decomposition of `M U` that agree on the
history) is an instance, with `ν i h = ν j h` holding by the construction of the hypotheses. -/
theorem posterior_div_posterior_of_eq (i j : ι) {h : List α} (heq : ν i h = ν j h)
    (hj0 : ν j h ≠ 0) (hjtop : ν j h ≠ ⊤) (h0 : mixture a ν h ≠ 0) (htop : mixture a ν h ≠ ⊤) :
    posterior a ν i h / posterior a ν j h = a i / a j := by
  rw [posterior_div_posterior i j h0 htop, heq, ENNReal.mul_div_mul_right _ _ hj0 hjtop]

/-- A hypothesis `x` whose likelihood on `h` equals that of a rival `g` has posterior weight at
most its prior share `a x / (a x + a g)` against that rival, whatever else is in the mixture. No
history on which the two agree can raise it. -/
theorem posterior_le_of_eq {x g : ι} (hxg : x ≠ g) {h : List α} (heq : ν x h = ν g h)
    (h0 : ν g h ≠ 0) (htop : ν g h ≠ ⊤) : posterior a ν x h ≤ a x / (a x + a g) := by
  classical
  have hle : (a x + a g) * ν g h ≤ mixture a ν h := by
    have := sum_le_tsum (f := fun i => a i * ν i h) {x, g}
    rwa [Finset.sum_pair hxg, heq, ← add_mul] at this
  calc posterior a ν x h ≤ a x * ν g h / ((a x + a g) * ν g h) := by
        rw [posterior, heq]
        exact ENNReal.div_le_div_left hle _
    _ = a x / (a x + a g) := ENNReal.mul_div_mul_right _ _ h0 htop

/-- A mixture's prediction is at most the largest prediction among its hypotheses. -/
theorem cond_mixture_le (hν : ∀ i, IsSemimeasure (ν i)) {h h' : List α} {c : ℝ≥0∞}
    (hc : ∀ i, cond (ν i) h h' ≤ c) : cond (mixture a ν) h h' ≤ c := by
  rw [cond_mixture hν]
  calc ∑' i, posterior a ν i h * cond (ν i) h h' ≤ ∑' i, posterior a ν i h * c :=
        tsum_le_tsum fun i => mul_le_mul_right (hc i) _
    _ = (∑' i, posterior a ν i h) * c := ENNReal.tsum_mul_right
    _ ≤ 1 * c := by
        refine mul_le_mul_left ?_ _
        simp only [posterior, div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.div_self_le_one
    _ = c := one_mul c

/-- A mixture's prediction is at least the smallest prediction among the hypotheses that the
history has not refuted. -/
theorem le_cond_mixture (hν : ∀ i, IsSemimeasure (ν i)) {h h' : List α} {c : ℝ≥0∞}
    (h0 : mixture a ν h ≠ 0) (htop : mixture a ν h ≠ ⊤)
    (hc : ∀ i, a i * ν i h ≠ 0 → c ≤ cond (ν i) h h') : c ≤ cond (mixture a ν) h h' := by
  rw [cond_mixture hν]
  calc c = (∑' i, posterior a ν i h) * c := by rw [tsum_posterior h0 htop, one_mul]
    _ = ∑' i, posterior a ν i h * c := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' i, posterior a ν i h * cond (ν i) h h' := tsum_le_tsum fun i => by
        by_cases hi : a i * ν i h = 0
        · simp [posterior, hi]
        · exact mul_le_mul_right (hc i hi) _

/-! ### Solomonoff's `M` as a mixture -/

section Universal

open SOA.Solomonoff MeasureTheory

variable {β : Type} [Primcodable β]

/-- The part of `M U h` that does not come from tapes beginning with one of the codes `w i`. -/
noncomputable def residual (U : MonoMachine β) (w : ι → List Bool) (h : List β) : ℝ≥0∞ :=
  tapeMeasure (Produces U h \ ⋃ i, {ω : Tape | ω.take (w i).length = w i})

/-- The residual is a semimeasure. -/
theorem isSemimeasure_residual [Countable ι] (U : MonoMachine β) (w : ι → List Bool) :
    IsSemimeasure (residual U w) where
  nil_le := prob_le_one
  superadditive h s := by
    simp only [residual]
    rw [← measure_biUnion_finset]
    · exact measure_mono (Set.iUnion₂_subset fun a _ =>
        Set.sdiff_subset_sdiff_left (Produces.mono (List.prefix_append _ _)))
    · intro a _ b _ hab
      exact (Produces.disjoint_singleton U h hab).mono Set.sdiff_subset Set.sdiff_subset
    · intro a _
      exact (measurableSet_produces U _).diff
        (MeasurableSet.iUnion fun i => measurableSet_take_eq _ _)

/-- The tapes that begin with a code `w` after which `U` simulates `T`, and on which `U` produces
`h`, have probability `2^{-|w|} * M T h`. -/
theorem tapeMeasure_produces_inter_code {U T : MonoMachine β} {w : List Bool}
    (hs : Simulates U T w) (h : List β) :
    tapeMeasure (Produces U h ∩ {ω : Tape | ω.take w.length = w}) = 2⁻¹ ^ w.length * M T h := by
  rw [M, ← tapeMeasure_take_eq_shift_mem rfl (measurableSet_produces T h)]
  congr 1
  ext ω
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, (hs (Tape.shift w.length ω) h).1 ?_⟩
    rw [Tape.prepend_shift_of_take_eq h2]
    exact h1
  · rintro ⟨h1, h2⟩
    have := (hs (Tape.shift w.length ω) h).2 h2
    rw [Tape.prepend_shift_of_take_eq h1] at this
    exact ⟨this, h1⟩

/-- **`M U` is a mixture.** If `U` simulates the machines `T i` after pairwise incomparable codes
`w i`, then `M U` is exactly the mixture of the `M (T i)` with weights `2^{-|w i|}`, plus a
semimeasure residual (`isSemimeasure_residual`). -/
theorem M_eq_tsum_add_residual [Countable ι] {U : MonoMachine β} {T : ι → MonoMachine β}
    {w : ι → List Bool} (hw : ∀ i j, i ≠ j → ¬ w i <+: w j)
    (hs : ∀ i, Simulates U (T i) (w i)) (h : List β) :
    M U h = ∑' i, 2⁻¹ ^ (w i).length * M (T i) h + residual U w h := by
  have hmeas : ∀ i, MeasurableSet {ω : Tape | ω.take (w i).length = w i} :=
    fun i => measurableSet_take_eq _ _
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i => Produces U h ∩ {ω : Tape | ω.take (w i).length = w i}) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rcases Tape.take_eq_take_prefix hi.2 hj.2 with hp | hp
    · exact hw i j hij hp
    · exact hw j i (Ne.symm hij) hp
  rw [M, ← measure_inter_add_sdiff (Produces U h) (MeasurableSet.iUnion hmeas), residual,
    Set.inter_iUnion, measure_iUnion hdisj fun i => (measurableSet_produces U h).inter (hmeas i)]
  simp only [tapeMeasure_produces_inter_code (hs _)]

/-- **Kraft's inequality for codes of machines**: the weights `2^{-|w i|}` of pairwise incomparable
codes sum to at most `1`, and the residual carries the rest of the prior mass. -/
theorem tsum_code_weight_add_residual_nil [Countable ι] {U : MonoMachine β}
    {T : ι → MonoMachine β} {w : ι → List Bool} (hw : ∀ i j, i ≠ j → ¬ w i <+: w j)
    (hs : ∀ i, Simulates U (T i) (w i)) :
    ∑' i, (2⁻¹ : ℝ≥0∞) ^ (w i).length + residual U w [] = 1 := by
  have := M_eq_tsum_add_residual hw hs []
  simpa only [M_nil, mul_one] using this.symm

/-- The switch machine with one switch bit simulates its second machine after the bit `true`. -/
theorem switch_one_simulates_true (U D : MonoMachine β) : Simulates (switch 1 U D) D [true] := by
  have key : ∀ (ω : Tape) (m : ℕ),
      (switch 1 U D).run ((Tape.prepend [true] ω).take (1 + m)) = D.run (ω.take m) := by
    intro ω m
    have := Tape.take_prepend_add [true] ω m
    rw [List.length_singleton] at this
    rw [this, switch_run_append 1 U D [true] _ rfl]
    simp
  intro ω h
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnk : n < 1
    · rw [switch_run_of_lt _ _ _ _ (by simpa using hnk)] at hn
      rw [List.prefix_nil.1 hn]
      exact ⟨0, List.nil_prefix⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by lia⟩
      rw [key] at hn
      exact ⟨m, hn⟩
  · rintro ⟨m, hm⟩
    exact ⟨1 + m, by rwa [key]⟩

/-- A universal machine simulates any two machines after incomparable codes. -/
theorem _root_.SOA.Solomonoff.Universal.exists_incomparable_codes {U : MonoMachine β}
    (hU : Universal U) (T₁ T₂ : MonoMachine β) :
    ∃ w₁ w₂ : List Bool, ¬ w₁ <+: w₂ ∧ ¬ w₂ <+: w₁ ∧ Simulates U T₁ w₁ ∧ Simulates U T₂ w₂ := by
  obtain ⟨c, hc⟩ := hU (switch 1 T₁ T₂)
  refine ⟨c ++ [false], c ++ [true], ?_, ?_, hc.trans (switch_simulates 1 T₁ T₂),
    hc.trans (switch_one_simulates_true T₁ T₂)⟩
  · intro hp
    simpa using hp.eq_of_length (by simp)
  · intro hp
    simpa using hp.eq_of_length (by simp)

/-- **Every pair of machine hypotheses sits inside a universal `M` as a mixture.** For a
universal `U` and machines `T₁`, `T₂` there are code lengths `k₁`, `k₂` and a semimeasure `ρ`
with `M U = 2^{-k₁} * M T₁ + 2^{-k₂} * M T₂ + ρ`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_add_add {U : MonoMachine β}
    (hU : Universal U) (T₁ T₂ : MonoMachine β) :
    ∃ (k₁ k₂ : ℕ) (ρ : List β → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k₁ * M T₁ h + 2⁻¹ ^ k₂ * M T₂ h + ρ h := by
  obtain ⟨w₁, w₂, h₁₂, h₂₁, hs₁, hs₂⟩ := hU.exists_incomparable_codes T₁ T₂
  refine ⟨w₁.length, w₂.length, residual U fun b : Bool => bif b then w₂ else w₁,
    isSemimeasure_residual _ _, fun h => ?_⟩
  have := M_eq_tsum_add_residual (U := U) (T := fun b : Bool => bif b then T₂ else T₁)
    (w := fun b : Bool => bif b then w₂ else w₁)
    (by rintro (_ | _) (_ | _) hij <;> simp_all) (by rintro (_ | _) <;> simpa) h
  rw [this, tsum_bool]
  rfl

/-- One machine: `M U = 2^{-|w|} * M T + ρ` with `ρ` a semimeasure, whenever `U` simulates `T`
after `w`. Dominance (`Simulates.dominates`) is the inequality obtained by dropping `ρ`. -/
theorem _root_.SOA.Solomonoff.Simulates.M_eq_add_residual {U T : MonoMachine β} {w : List Bool}
    (hs : Simulates U T w) (h : List β) :
    M U h = 2⁻¹ ^ w.length * M T h + residual U (fun _ : Unit => w) h := by
  have := M_eq_tsum_add_residual (U := U) (T := fun _ : Unit => T) (w := fun _ : Unit => w)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hs) h
  rwa [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at this

/-- **Lower semicomputable hypotheses sit inside a universal `M`** (by Levin's theorem). Every
lower semicomputable binary semimeasure `φ` with `φ [] = 1` (the readout of a computable world
sampler, or a direct stream model) is a component of `M U`: `M U = 2^{-k} * φ + ρ` for a
semimeasure `ρ`. -/
theorem _root_.SOA.Solomonoff.Universal.exists_M_eq_add_of_lowerSemicomputable
    {U : MonoMachine Bool} (hU : Universal U) {φ : List Bool → ℝ≥0∞}
    (hφ : LowerSemicomputable φ) (hnil : φ [] = 1)
    (hsub : ∀ x, φ (x ++ [false]) + φ (x ++ [true]) ≤ φ x) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧ ∀ h, M U h = 2⁻¹ ^ k * φ h + ρ h := by
  obtain ⟨T, rfl⟩ := exists_monoMachine_M_eq_iff.2 ⟨hφ, hnil, hsub⟩
  obtain ⟨w, hw⟩ := hU T
  exact ⟨w.length, _, isSemimeasure_residual _ _, hw.M_eq_add_residual⟩

end Universal

end SOA.Stream
