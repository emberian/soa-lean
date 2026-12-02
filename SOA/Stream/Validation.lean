import SOA.Stream.Mixture
import SOA.Solomonoff.Muller.Emergence

set_option autoImplicit false

/-!
# Validation of a world model by a history (Armstrong's §1.4)

Armstrong, *Stream of Observations Assumption*, §1.4: a history `h` validates a world model `φ`
at level `ε` when, for every longer history `h' ≥ h`,

  `P_L(h' | h) = (1 - ε) * P_φ(h' | h) + ε * e(h' | h)`

for some error distribution `e`. `Validates ν φ h ε` is this statement, with the prior `ν` and
the model `φ` arbitrary functions on histories and `e` a semimeasure on continuations.

## Main results

* `validates_iff_forall_le`: for a measure `φ`, validation at level `ε` says exactly that
  `(1 - ε) * φ(h' | h) ≤ ν(h' | h)` for all continuations `h'`: after `h`, the prior dominates
  the model with constant `1 - ε`.
* `validates_posterior`, `Validates.le_posterior`: in a mixture, `h` validates hypothesis `i`
  at level `1 - posterior i h`, and at no smaller level if some continuation is allowed by `i`
  alone. Validation is posterior weight.
* `validates_of_dominates`, `Simulates.validates`: a semimeasure that dominates a measure `φ`
  with constant `c` validates it at level `1 - c * φ h / ν h`; Solomonoff's `M U` validates `M T`
  at level `1 - 2^{-|w|} * M T h / M U h`.
* `validates_congr`, `cond_eq_of_forall_append_eq_mul`: models with the same predictions after
  `h` are validated together (§1.4, §2.2.1), for instance models that differ by a constant factor
  on the extensions of `h` and arbitrarily elsewhere.
* `Validates.one_sub_mul_le`, `not_validates_both`: two models that give some continuation
  probabilities `1/2` and `1/3` are not both validated at any level below `1/7` (Armstrong's reply
  to Kosoy).
* `Validates.validatesInVariation`, `ae_eventually_validatesInVariation`: validation implies
  closeness in total variation over every horizon, and *that* is what dominance gives almost
  surely when `φ` generates the data (merging of opinions).
* `not_validates_rare`: validation as literally stated does **not** follow from dominance and
  merging. For a true model `rare` in which an event of probability `1/(n+2)²` may happen at
  each time `n`, and the prior `(rare + quiet)/2` with `quiet` the model "it never happens",
  the event never happens with probability at least `1/2`, and then no history validates `rare`
  at any level below `1/2`, although the two predictions differ by at most `1/(n+2)²`. The
  identity of §1.4 controls the *ratio* of the probabilities of rare continuations ("miracles",
  in the words of Armstrong's footnote); merging controls their difference. On that quiet path
  *neither* model is validated at a small level, although all predictions converge. The example
  is a prior with two hypotheses; nothing is shown here about a universal prior.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Stream

variable {α : Type*} {ι : Type*}

/-- **Validation** (Armstrong §1.4). The history `h` validates the model `φ` for the prior `ν` at
level `ε`: after `h`, the prior's predictions are those of `φ` with weight `1 - ε` plus an error
semimeasure with weight `ε`. -/
def Validates (ν φ : List α → ℝ≥0∞) (h : List α) (ε : ℝ≥0∞) : Prop :=
  ∃ e : List α → ℝ≥0∞, IsSemimeasure e ∧
    ∀ h', cond ν h h' = (1 - ε) * cond φ h h' + ε * e h'

section Basic

variable {ν φ φ' : List α → ℝ≥0∞} {h : List α} {ε : ℝ≥0∞}

/-- After a validating history the prior dominates the model with constant `1 - ε`. -/
theorem Validates.le_cond (hv : Validates ν φ h ε) (h' : List α) :
    (1 - ε) * cond φ h h' ≤ cond ν h h' := by
  obtain ⟨e, -, he⟩ := hv
  rw [he]
  exact le_self_add

/-- After a validating history the prior exceeds the model's share by at most `ε`. -/
theorem Validates.cond_le (hv : Validates ν φ h ε) (h' : List α) :
    cond ν h h' ≤ (1 - ε) * cond φ h h' + ε := by
  obtain ⟨e, hsemi, he⟩ := hv
  rw [he]
  exact add_le_add_right ((mul_le_mul_right (hsemi.le_one h') ε).trans (mul_one ε).le) _

/-- Models with the same predictions after `h` are validated together (§1.4: "if `φ` and `φ'`
have the same probability distributions, then if `h` validates one, it will automatically
validate the other"). -/
theorem validates_congr (hφ : ∀ h', cond φ h h' = cond φ' h h') :
    Validates ν φ h ε ↔ Validates ν φ' h ε := by
  simp only [Validates, hφ]

/-- Two models that differ by a constant factor on the extensions of `h` make the same
predictions after `h`, whatever they say about histories that are not extensions of `h`. -/
theorem cond_eq_of_forall_append_eq_mul {k : ℝ≥0∞} (hk0 : k ≠ 0) (hktop : k ≠ ⊤)
    (hφ : ∀ h', φ' (h ++ h') = k * φ (h ++ h')) (h' : List α) : cond φ' h h' = cond φ h h' := by
  have := hφ []
  rw [List.append_nil] at this
  rw [cond, cond, hφ, this, ENNReal.mul_div_mul_left _ _ hk0 hktop]

/-- **Validation does not see counterfactual worlds** (§2.2.1). If `φ'` agrees with `φ` up to a
constant factor on the extensions of `h`, then `h` validates both or neither. -/
theorem validates_iff_of_forall_append_eq_mul {k : ℝ≥0∞} (hk0 : k ≠ 0) (hktop : k ≠ ⊤)
    (hφ : ∀ h', φ' (h ++ h') = k * φ (h ++ h')) : Validates ν φ' h ε ↔ Validates ν φ h ε :=
  validates_congr (cond_eq_of_forall_append_eq_mul hk0 hktop hφ)

/-- If `h` validates both `φ` and `φ'` at level `ε`, their predictions after `h` differ by at
most `ε / (1 - ε)`. -/
theorem Validates.one_sub_mul_le (hv : Validates ν φ h ε) (hv' : Validates ν φ' h ε)
    (h' : List α) : (1 - ε) * cond φ h h' ≤ (1 - ε) * cond φ' h h' + ε :=
  (hv.le_cond h').trans (hv'.cond_le h')

/-- **Markedly different models are not validated together.** If one model gives a continuation
probability `1/2` and another gives it `1/3`, no history validates both at a level below `1/7`.
(Armstrong to Kosoy: "since that approach generates a markedly different probability for H (1/2
rather than 1/3), it can't be validated at the same time as the other model".) -/
theorem not_validates_both {h' : List α} (hφ : cond φ h h' = 2⁻¹) (hφ' : cond φ' h h' = 3⁻¹)
    (hε : ε < 7⁻¹) : ¬ (Validates ν φ h ε ∧ Validates ν φ' h ε) := by
  rintro ⟨hv, hv'⟩
  have hle := hv.one_sub_mul_le hv' h'
  rw [hφ, hφ'] at hle
  have hεtop : ε ≠ ⊤ := (hε.trans_le le_top).ne
  have hε1 : ε ≤ 1 := hε.le.trans (ENNReal.inv_le_one.2 (by norm_num))
  have hlt : ε.toReal < 7⁻¹ := by
    have := (ENNReal.toReal_lt_toReal hεtop (by simp)).2 hε
    simpa using this
  have hreal := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_add (by finiteness) hεtop, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hε1 ENNReal.one_ne_top] at hreal
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
  linarith

end Basic

/-! ### Validation is domination after the history -/

section Measure

variable [Fintype α] {ν φ : List α → ℝ≥0∞} {h : List α} {ε : ℝ≥0∞}

/-- **Validation as domination.** For a measure `φ` and a semimeasure `ν`, the history `h`
validates `φ` at level `ε` exactly when `(1 - ε) * φ(h' | h) ≤ ν(h' | h)` for every
continuation `h'`. -/
theorem validates_iff_forall_le (hν : IsSemimeasure ν) (hφ : IsMeasure φ) (hνh : ν h ≠ 0)
    (hφh : φ h ≠ 0) (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) :
    Validates ν φ h ε ↔ ∀ h', (1 - ε) * cond φ h h' ≤ cond ν h h' := by
  refine ⟨fun hv => hv.le_cond, fun hle => ?_⟩
  have hεtop : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  have hφs := hφ.isSemimeasure
  have hadd : ∀ h', ∑ a, cond φ h (h' ++ [a]) = cond φ h h' := fun h' => by
    simp only [cond, div_eq_mul_inv, ← List.append_assoc]
    rw [← Finset.sum_mul, hφ.additive]
  refine ⟨fun h' => (cond ν h h' - (1 - ε) * cond φ h h') / ε, ⟨?_, fun h' s => ?_⟩, fun h' => ?_⟩
  · rw [cond_nil ν hνh (hν.ne_top h), cond_nil φ hφh (hφs.ne_top h), mul_one,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hε1]
    exact ENNReal.div_self_le_one
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    refine (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans ?_
    refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top (by finiteness)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one hφs h h'))) ?_
    calc ∑ a, (cond ν h (h' ++ [a]) - (1 - ε) * cond φ h (h' ++ [a])) + (1 - ε) * cond φ h h'
        = ∑ a, cond ν h (h' ++ [a]) := by
          rw [← hadd, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => tsub_add_cancel_of_le (hle _)
      _ ≤ cond ν h h' := (hν.cond h).superadditive h' Finset.univ
  · rw [ENNReal.mul_div_cancel hε0 hεtop, add_tsub_cancel_of_le (hle h')]

/-- For a measure `φ`, validation at one level gives validation at every larger level. -/
theorem Validates.mono (hν : IsSemimeasure ν) (hφ : IsMeasure φ) (hνh : ν h ≠ 0) (hφh : φ h ≠ 0)
    (hv : Validates ν φ h ε) {ε' : ℝ≥0∞} (hle : ε ≤ ε') (hε' : ε' ≤ 1) : Validates ν φ h ε' := by
  by_cases h0 : ε' = 0
  · have : ε = 0 := le_antisymm (hle.trans h0.le) zero_le
    rwa [h0, ← this]
  · rw [validates_iff_forall_le hν hφ hνh hφh h0 hε']
    exact fun h' => (mul_le_mul_left (tsub_le_tsub_left hle 1) _).trans (hv.le_cond h')

end Measure

/-! ### Validation is posterior weight -/

section Decomposition

variable {ν φ ρ : List α → ℝ≥0∞} {h : List α} {c : ℝ≥0∞}

/-- If `ν = c * φ + ρ` with `φ` and `ρ` semimeasures, then `h` validates `φ` at level
`1 - c * φ h / ν h`, one minus the share of `c * φ` in `ν h`. -/
theorem validates_of_eq_add (hφ : IsSemimeasure φ) (hρ : IsSemimeasure ρ)
    (hν : ∀ x, ν x = c * φ x + ρ x) (h0 : ν h ≠ 0) (htop : ν h ≠ ⊤) :
    Validates ν φ h (1 - c * φ h / ν h) := by
  have hsum : c * φ h / ν h + ρ h / ν h = 1 := by
    rw [ENNReal.div_add_div_same, ← hν, ENNReal.div_self h0 htop]
  have hle : c * φ h / ν h ≤ 1 := hsum ▸ le_self_add
  have hε : 1 - c * φ h / ν h = ρ h / ν h :=
    (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
      ((add_comm _ _).trans hsum)).symm
  refine ⟨cond ρ h, hρ.cond h, fun h' => ?_⟩
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle, hε, mul_div_mul_cond hφ]
  have := mul_div_mul_cond hρ 1 (ν h) h h'
  simp only [one_mul] at this
  rw [this, ENNReal.div_add_div_same, ← hν, cond]

/-- **Validation from dominance.** A semimeasure `ν` that dominates a measure `φ` with constant
`c` validates it after `h` at level `1 - c * φ h / ν h`. -/
theorem validates_of_dominates [Fintype α] (hν : IsSemimeasure ν) (hφ : IsMeasure φ)
    (hdom : ∀ x, c * φ x ≤ ν x) (h0 : ν h ≠ 0) : Validates ν φ h (1 - c * φ h / ν h) := by
  refine validates_of_eq_add (ρ := fun x => ν x - c * φ x) hφ.isSemimeasure
    ⟨tsub_le_self.trans hν.nil_le, fun x s => ?_⟩ (fun x => (add_tsub_cancel_of_le (hdom x)).symm)
    h0 (hν.ne_top h)
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans
    (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (hν.ne_top x) (hdom x)) ?_)
  calc ∑ a, (ν (x ++ [a]) - c * φ (x ++ [a])) + c * φ x
      = ∑ a, ν (x ++ [a]) := by
        rw [← hφ.additive, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => tsub_add_cancel_of_le (hdom _)
    _ ≤ ν x := hν.superadditive x Finset.univ

variable {a : ι → ℝ≥0∞} {μ : ι → List α → ℝ≥0∞}

/-- **Validation is posterior weight.** In a mixture, the history `h` validates hypothesis `i` at
level `1 - posterior i h`. -/
theorem validates_posterior (ha : ∑' i, a i ≤ 1) (hμ : ∀ i, IsSemimeasure (μ i)) (i : ι)
    (h0 : mixture a μ h ≠ 0) :
    Validates (mixture a μ) (μ i) h (1 - posterior a μ i h) := by
  classical
  have hsemi : IsSemimeasure (mixture (fun j => if j = i then 0 else a j) μ) :=
    isSemimeasure_mixture ((tsum_le_tsum fun j => by split_ifs <;> simp).trans ha) hμ
  refine validates_of_eq_add (hμ i) hsemi (fun x => ?_) h0
    ((isSemimeasure_mixture ha hμ).ne_top h)
  rw [mixture, mixture, tsum_eq_add_tsum_ite i]
  congr 2
  funext j
  split_ifs <;> simp

/-- **No smaller level.** If some continuation of `h` is allowed by hypothesis `i` and by no
other hypothesis of the mixture, then `h` validates `i` at level `ε` only if
`1 - ε ≤ posterior i h`. -/
theorem Validates.le_posterior {ε : ℝ≥0∞} {i : ι} (hv : Validates (mixture a μ) (μ i) h ε)
    (hμ : ∀ i, IsSemimeasure (μ i)) {h' : List α} (hi : a i * μ i (h ++ h') ≠ 0)
    (hother : ∀ j, j ≠ i → a j * μ j (h ++ h') = 0) : 1 - ε ≤ posterior a μ i h := by
  have hmix : mixture a μ (h ++ h') = a i * μ i (h ++ h') :=
    tsum_eq_single i fun j hj => hother j hj
  have hle := hv.le_cond h'
  have e : cond (mixture a μ) h h' = posterior a μ i h * cond (μ i) h h' := by
    rw [posterior_mul_cond hμ, cond, hmix]
  rw [e] at hle
  have hc0 : cond (μ i) h h' ≠ 0 :=
    ENNReal.div_ne_zero.2 ⟨right_ne_zero_of_mul hi, (hμ i).ne_top h⟩
  exact (ENNReal.mul_le_mul_iff_left hc0
    (ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one (hμ i) h h'))).1 hle

end Decomposition

/-! ### Solomonoff's `M` -/

section Solomonoff

open SOA.Solomonoff

variable {β : Type} [Primcodable β]

/-- **A universal prior validates the machines it simulates, at the level of their posterior
weight.** If `U` simulates `T` after the code `w`, then every history `h` that `U` can produce
validates `M T` for `M U` at level `1 - 2^{-|w|} * M T h / M U h`. -/
theorem _root_.SOA.Solomonoff.Simulates.validates {U T : MonoMachine β} {w : List Bool}
    (hs : Simulates U T w) {h : List β} (h0 : M U h ≠ 0) :
    Validates (M U) (M T) h (1 - 2⁻¹ ^ w.length * M T h / M U h) :=
  validates_of_eq_add (isSemimeasure_M T) (isSemimeasure_residual U _) hs.M_eq_add_residual h0
    ((isSemimeasure_M U).ne_top h)

end Solomonoff

/-! ### Validation in total variation, and merging -/

section Variation

open SOA.Solomonoff

variable {ν φ : List Bool → ℝ≥0∞} {h : List Bool} {ε : ℝ≥0∞}

/-- A stream semimeasure on bits is a bit semimeasure in the sense of
`SOA.Solomonoff.IsBitSemimeasure`. -/
theorem IsSemimeasure.isBitSemimeasure (hν : IsSemimeasure ν) :
    IsBitSemimeasure fun x => (ν x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hν.nil_le
  superadditive x := by
    have h := hν.superadditive x Finset.univ
    rw [Fintype.sum_bool] at h
    have h' := ENNReal.toReal_mono (hν.ne_top x) h
    rw [ENNReal.toReal_add (hν.ne_top _) (hν.ne_top _)] at h'
    linarith

/-- **Validation in total variation.** After `h`, the predictions of `ν` and `φ` for the next
`k` symbols are within `ε` of each other in `ℓ¹` distance (twice the total variation distance),
for every horizon `k`. -/
def ValidatesInVariation (ν φ : List Bool → ℝ≥0∞) (h : List Bool) (ε : ℝ) : Prop :=
  ∀ k, blockDist (fun x => (ν x).toReal) (fun x => (φ x).toReal) h k ≤ ε

/-- Armstrong's validation at level `ε` implies validation in total variation at level `2 ε`. -/
theorem Validates.validatesInVariation (hφ : IsSemimeasure φ) (hv : Validates ν φ h ε)
    (hε : ε ≤ 1) : ValidatesInVariation ν φ h (2 * ε.toReal) := by
  obtain ⟨e, he, heq⟩ := hv
  have hεtop : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  intro k
  have hcφ := (hφ.cond h).isBitSemimeasure
  have he' := he.isBitSemimeasure
  have hsum : ∀ {f : List Bool → ℝ}, IsBitSemimeasure f → ∑ y ∈ words Bool k, f y ≤ 1 :=
    fun {f} hf => by
      have := sum_words_bool_append_le hf.superadditive [] k
      simp only [List.nil_append] at this
      exact this.trans hf.nil_le
  have hterm : ∀ y, |condWord (fun x => (ν x).toReal) h y - condWord (fun x => (φ x).toReal) h y|
      ≤ ε.toReal * ((e y).toReal + (cond φ h y).toReal) := by
    intro y
    have h1 : condWord (fun x => (ν x).toReal) h y = (cond ν h y).toReal := by
      rw [condWord, cond, ENNReal.toReal_div]
    have h2 : condWord (fun x => (φ x).toReal) h y = (cond φ h y).toReal := by
      rw [condWord, cond, ENNReal.toReal_div]
    have hcfin : cond φ h y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one hφ h y)
    rw [h1, h2, heq, ENNReal.toReal_add (ENNReal.mul_ne_top (by finiteness) hcfin)
      (ENNReal.mul_ne_top hεtop (he.ne_top y)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
    have hr : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
    have ha : 0 ≤ (e y).toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ (cond φ h y).toReal := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hr ha, mul_nonneg hr hb]
  calc blockDist (fun x => (ν x).toReal) (fun x => (φ x).toReal) h k
      ≤ ∑ y ∈ words Bool k, ε.toReal * ((e y).toReal + (cond φ h y).toReal) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = ε.toReal * (∑ y ∈ words Bool k, (e y).toReal +
          ∑ y ∈ words Bool k, (cond φ h y).toReal) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ε.toReal * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add (hsum he') (hsum hcφ)) ENNReal.toReal_nonneg
    _ = 2 * ε.toReal := by ring

/-- **Validation in total variation follows from dominance** (merging of opinions,
`SOA.Solomonoff.ae_mergesAlong`). If the semimeasure `ν` dominates the measure `φ`, then along
`φ`-almost every stream, for every `ε > 0` all sufficiently long histories validate `φ` in total
variation at level `ε`. -/
theorem ae_eventually_validatesInVariation (hν : IsSemimeasure ν) (hφ : IsMeasure φ) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hdom : ∀ x, c * φ x ≤ ν x) :
    ∀ᵐ z ∂seqMeasure φ, ∀ ε > 0, ∀ᶠ n in atTop, ValidatesInVariation ν φ (z.take n) ε := by
  have hadd : ∀ x, φ (x ++ [false]) + φ (x ++ [true]) = φ x := fun x => by
    rw [← hφ.additive x, Fintype.sum_bool, add_comm]
  have := isProbabilityMeasure_seqMeasure hφ.nil
  have hpm : prefixMass (seqMeasure φ) = fun x => (φ x).toReal := funext fun x => by
    rw [prefixMass_eq, measureReal_def, seqMeasure_cyl (by simp [hφ.nil]) hadd]
  have hmerge := ae_mergesAlong (P := seqMeasure φ) hν.isBitSemimeasure
    (ENNReal.toReal_pos hc0 hctop) fun x => by
      rw [hpm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (hν.ne_top x) (hdom x)
  rw [hpm] at hmerge
  exact hmerge

end Variation

/-! ### The literal definition does not follow from dominance and merging -/

namespace RareEvent

open scoped NNReal

/-- The probability `1 / (n + 2)²` of the rare event at time `n`. -/
noncomputable def p (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 2) ^ 2

/-- The probability `(n + 1) (n + 3) / (n + 2)²` that the rare event does not happen at time
`n`. -/
noncomputable def q (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1) * (n + 3) / ((n : ℝ≥0) + 2) ^ 2

theorem p_add_q (n : ℕ) : p n + q n = 1 := by
  unfold p q
  field_simp
  ring

/-- The true model: at each time `n` the event `true` has probability `1 / (n + 2)²`. -/
noncomputable def rare : Kernel Bool where
  toFun x b := if b then (p x.length : ℝ≥0∞) else q x.length
  sum_le_one x := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    exact_mod_cast (p_add_q x.length).le

/-- The rival model: the event never happens. -/
def quiet : Kernel Bool where
  toFun _ b := if b then 0 else 1
  sum_le_one _ := by simp

theorem rare_isStochastic : rare.IsStochastic := fun x => by
  change ∑ b : Bool, (if b = true then (p x.length : ℝ≥0∞) else q x.length) = 1
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  exact_mod_cast p_add_q x.length

/-- Under the true model, the event has not happened by time `n` with probability
`(n + 2) / (2 (n + 1))`. -/
theorem rare_pathProb_replicate (n : ℕ) :
    rare.pathProb (List.replicate n false) = (((n : ℝ≥0) + 2) / (2 * (n + 1)) : ℝ≥0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', Kernel.pathProb_append_singleton, ih]
    change _ * ((q (List.replicate n false).length : ℝ≥0) : ℝ≥0∞) = _
    rw [List.length_replicate, ← ENNReal.coe_mul, ENNReal.coe_inj]
    unfold q
    push_cast
    field_simp
    ring

/-- The event never happens with probability at least `1/2`. -/
theorem half_le_rare_pathProb (n : ℕ) : 2⁻¹ ≤ rare.pathProb (List.replicate n false) := by
  rw [rare_pathProb_replicate]
  have : (2⁻¹ : ℝ≥0) ≤ ((n : ℝ≥0) + 2) / (2 * (n + 1)) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
    _ ≤ _ := ENNReal.coe_le_coe.2 this

theorem quiet_pathProb_replicate (n : ℕ) : quiet.pathProb (List.replicate n false) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', Kernel.pathProb_append_singleton, ih]
    simp [quiet]

/-- The prior: equal weights on the true model and on "it never happens". -/
noncomputable def prior : List Bool → ℝ≥0∞ :=
  mixture (fun _ : Bool => 2⁻¹) fun b => bif b then quiet.pathProb else rare.pathProb

theorem isSemimeasure_prior : IsSemimeasure prior :=
  isSemimeasure_mixture (by rw [tsum_bool, ENNReal.inv_two_add_inv_two])
    (by rintro (_ | _) <;> exact Kernel.isSemimeasure_pathProb _)

/-- The prior dominates the true model. -/
theorem half_mul_rare_le_prior (x : List Bool) : 2⁻¹ * rare.pathProb x ≤ prior x :=
  mul_le_mixture (fun _ : Bool => 2⁻¹) (fun b => bif b then quiet.pathProb else rare.pathProb)
    false x

/-- **Dominance and merging do not give validation as stated in §1.4.** While the rare event has
not happened (probability at least `1/2` under the true model, `half_le_rare_pathProb`), the
history does not validate the true model at any level below `1/2`. -/
theorem not_validates_rare (n : ℕ) {ε : ℝ≥0∞} (hε : ε < 2⁻¹) :
    ¬ Validates prior rare.pathProb (List.replicate n false) ε := by
  intro hv
  have hr0 : rare.pathProb (List.replicate n false) ≠ 0 := fun h0 => by
    have := half_le_rare_pathProb n
    rw [h0] at this
    simp at this
  have hpost := Validates.le_posterior (a := fun _ : Bool => 2⁻¹)
    (μ := fun b => bif b then quiet.pathProb else rare.pathProb) (i := false) hv
    (by rintro (_ | _) <;> exact Kernel.isSemimeasure_pathProb _) (h' := [true])
    (by
      change 2⁻¹ * rare.pathProb (List.replicate n false ++ [true]) ≠ 0
      rw [Kernel.pathProb_append_singleton]
      refine mul_ne_zero (by simp) (mul_ne_zero hr0 ?_)
      change ((p (List.replicate n false).length : ℝ≥0) : ℝ≥0∞) ≠ 0
      rw [ENNReal.coe_ne_zero]
      unfold p
      positivity)
    (by
      rintro (_ | _) hj
      · exact absurd rfl hj
      · change 2⁻¹ * quiet.pathProb (List.replicate n false ++ [true]) = 0
        rw [Kernel.pathProb_append_singleton]
        simp [quiet])
  have hle : posterior (fun _ : Bool => 2⁻¹)
      (fun b => bif b then quiet.pathProb else rare.pathProb) false (List.replicate n false)
      ≤ 2⁻¹ := by
    rw [posterior, mixture, tsum_bool]
    simp only [Bool.cond_false, Bool.cond_true, quiet_pathProb_replicate, mul_one]
    refine ENNReal.div_le_of_le_mul ?_
    set r := rare.pathProb (List.replicate n false)
    have hr1 : r ≤ 1 := rare.isSemimeasure_pathProb.le_one _
    have hsplit : r = 2⁻¹ * r + 2⁻¹ * r := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    have hr : r ≤ 2⁻¹ * r + 2⁻¹ :=
      hsplit.le.trans (add_le_add_right ((mul_le_mul_right hr1 _).trans (mul_one _).le) _)
    exact mul_le_mul_right hr _
  have h1 : (1 : ℝ≥0∞) ≤ 2⁻¹ + ε := tsub_le_iff_right.1 (hpost.trans hle)
  have h2 : (2⁻¹ : ℝ≥0∞) + ε < 2⁻¹ + 2⁻¹ := ENNReal.add_lt_add_left (by simp) hε
  rw [ENNReal.inv_two_add_inv_two] at h2
  exact absurd h1 (not_le.2 h2)

/-- The true model's probability of the event at time `n`. -/
theorem cond_rare_true (n : ℕ) :
    cond rare.pathProb (List.replicate n false) [true] = (p n : ℝ≥0∞) := by
  rw [Kernel.cond_pathProb_singleton]
  · change ((p (List.replicate n false).length : ℝ≥0) : ℝ≥0∞) = _
    rw [List.length_replicate]
  · intro h0
    have := half_le_rare_pathProb n
    rw [h0] at this
    simp at this

/-- Nevertheless the prior and the true model give the event probabilities that differ by at
most `1 / (n + 2)²`: both are at most that. -/
theorem cond_prior_true_le (n : ℕ) :
    cond prior (List.replicate n false) [true] ≤ (p n : ℝ≥0∞) := by
  refine cond_mixture_le (by rintro (_ | _) <;> exact Kernel.isSemimeasure_pathProb _) ?_
  rintro (_ | _)
  · exact (cond_rare_true n).le
  · change cond quiet.pathProb _ _ ≤ _
    rw [Kernel.cond_pathProb_singleton _ (by rw [quiet_pathProb_replicate]; simp)]
    simp [quiet]

/-- The hypotheses of `ae_eventually_validatesInVariation` hold here: validation in total
variation does happen along almost every stream of the true model. -/
example : ∀ᵐ z ∂SOA.Solomonoff.seqMeasure rare.pathProb, ∀ ε > 0, ∀ᶠ n in atTop,
    ValidatesInVariation prior rare.pathProb (z.take n) ε :=
  ae_eventually_validatesInVariation isSemimeasure_prior
    (Kernel.isMeasure_pathProb rare_isStochastic) (c := 2⁻¹) (by simp) (by simp)
    half_mul_rare_le_prior

end RareEvent

end SOA.Stream
