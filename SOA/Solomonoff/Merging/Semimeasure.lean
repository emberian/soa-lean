import SOA.Solomonoff.Merging.BlackwellDubins
import SOA.Stream.Semimeasure

set_option autoImplicit false

/-!
# Multi-step predictions of a dominating semimeasure merge with the truth

Let `P` be a probability measure on infinite sequences (`Tape = ℕ → Bool`, or `ℕ → α` over an
arbitrary finite nonempty alphabet `α`) with cylinder function `μ = prefixMass P`
(`prefixMassSeq P`), and let `ν` be a semimeasure with `c * μ x ≤ ν x` for all `x` and some
`c > 0`. `SOA.Solomonoff.Muller.AlmostSure` shows that the *one-step* predictions of `ν`
converge to those of `μ` along `P`-almost every sequence. Here the same is proved for
continuations of every length, uniformly in the length:

  `sup_k ∑_{|y| = k} |ν(y | z₁…zₙ) - μ(y | z₁…zₙ)| → 0`  for `P`-almost every `z`

(`ae_mergesAlong` on `Tape`; `ae_mergesAlong_seq` on `ℕ → α`), together with horizon-renormalised
merging (`ae_normMergesAlong_seq`), step-by-step Solomonoff-normalised merging
(`ae_mergesAlong_solomonoffNormSeq`), and almost-sure square-summability at each fixed horizon `k`
(`ae_summable_sq_blockL1Dist`).

## Proof

A semimeasure `ν` splits as `ν = ν' + δ`, where `ν' = measurePart ν` (`measurePartSeq ν`) is the
largest measure below `ν` (`ν' x` is the limit of the mass that `ν` still has `k` symbols after
`x`) and `δ` is the mass that leaks. A measure dominated by `ν` is dominated by `ν'`.

* `ν'` is the cylinder function of a finite measure `Q` with `P ≪ Q`, so the predictions of `ν'`
  merge with those of `μ` by the Blackwell–Dubins theorem (`ae_tendsto_condVariation`,
  `ae_tendsto_condVariation_alpha`).
* `δ(z₁…zₙ) / μ(z₁…zₙ)` is a nonnegative supermartingale under `P` whose expectation tends to
  `0`, so it tends to `0` almost surely (`ae_tendsto_div_prefixMass`,
  `ae_tendsto_div_prefixMassSeq`); this bounds the difference between the predictions of `ν` and
  of `ν'` (`blockDist_le_add`, `blockDistSeq_le_add`).

## Main definitions

* `condWord`, `condWordSeq`: the predicted conditional probability `ν (x ++ y) / ν x`.
* `blockDist`, `blockDistSeq`: the `ℓ¹` distance between `k`-step predictions.
* `MergesAlong`, `MergesAlongSeq`: uniform-in-`k` merging along an infinite sequence.
* `normCondWordSeq`, `normBlockDistSeq`, `NormMergesAlongSeq`: horizon-renormalised `k`-step
  predictions and their uniform-in-`k` merging.
* `solomonoffNormSeq`: step-by-step Solomonoff normalisation over a finite nonempty alphabet.
* `measurePart`, `measurePartSeq`: the largest additive measure below `ν`.

## Main results

* `ae_mergesAlong`, `ae_mergesAlong_seq`, `ae_mergesAlong_seq_of_additive`: uniform-in-`k`
  merging of a dominating semimeasure.
* `ae_normMergesAlong_seq`, `ae_mergesAlong_solomonoffNormSeq`: uniform-in-`k` (and total
  variation) merging for horizon-renormalised and Solomonoff-normalised predictions.
* `ae_summable_sq_blockL1Dist`: almost-sure square-summability of `k`-step `ℓ¹` errors from
  `sum_expectedSqBlockDist_le`.
* `ae_tendsto_measurePart_div`, `ae_eventually_sum_condWord_ge`,
  `ae_tendsto_measurePartSeq_div`, `ae_eventually_sum_condWordSeq_ge`: asymptotic normalisation
  uniformly over all horizons.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SOA.Stream

open SOA.Solomonoff

theorem IsMeasure.toReal_isSeqMeasure {α : Type} [Fintype α] [DecidableEq α]
    {μ : List α → ℝ≥0∞} (hm : IsMeasure μ) : IsSeqMeasure (fun x => (μ x).toReal) where
  nonneg _ := ENNReal.toReal_nonneg
  nil := by simp [hm.nil]
  additive x := by
    rw [← ENNReal.toReal_sum (fun _ _ => hm.isSemimeasure.ne_top _), hm.additive]

theorem IsSemimeasure.toReal_isSeqSemimeasure {α : Type} [Fintype α] [DecidableEq α]
    {μ : List α → ℝ≥0∞} (hm : IsSemimeasure μ) : IsSeqSemimeasure (fun x => (μ x).toReal) where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le := (ENNReal.toReal_mono ENNReal.one_ne_top hm.nil_le).trans_eq ENNReal.toReal_one
  superadditive x := by
    rw [← ENNReal.toReal_sum (fun _ _ => hm.ne_top _)]
    exact ENNReal.toReal_mono (hm.ne_top x) (hm.superadditive x Finset.univ)

theorem IsMeasure.toReal_isBitMeasure {μ : List Bool → ℝ≥0∞}
    (hμ : IsMeasure μ) : IsBitMeasure (fun x => (μ x).toReal) :=
  isSeqMeasure_iff_isBitMeasure.mp hμ.toReal_isSeqMeasure

end SOA.Stream

namespace SOA.Solomonoff

/-! ### Multi-step predictions -/

/-- The predicted probability that the word `y` follows `x`. -/
noncomputable def condWord (ν : List Bool → ℝ) (x y : List Bool) : ℝ := ν (x ++ y) / ν x

/-- The `ℓ¹` distance between the predictions of `ν` and of `μ` for the next `k` bits after
`x`. -/
noncomputable def blockDist (ν μ : List Bool → ℝ) (x : List Bool) (k : ℕ) : ℝ :=
  ∑ y ∈ words Bool k, |condWord ν x y - condWord μ x y|

/-- The predictions of `ν` and `μ` merge along the sequence `z`: the `ℓ¹` distance between their
predictions for the next `k` bits after `z₁…zₙ` tends to `0` as `n → ∞`, uniformly in `k`. -/
def MergesAlong (ν μ : List Bool → ℝ) (z : Tape) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ k, blockDist ν μ (z.take n) k ≤ ε

section Defs

variable {ν μ : List Bool → ℝ} {x : List Bool} {z : Tape}

theorem condWord_singleton (ν : List Bool → ℝ) (x : List Bool) (b : Bool) :
    condWord ν x [b] = condBit ν x b := rfl

theorem blockDist_nonneg (ν μ : List Bool → ℝ) (x : List Bool) (k : ℕ) :
    0 ≤ blockDist ν μ x k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem blockDist_comm (ν μ : List Bool → ℝ) (x : List Bool) (k : ℕ) :
    blockDist ν μ x k = blockDist μ ν x k :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem abs_condWord_sub_le_blockDist (ν μ : List Bool → ℝ) (x y : List Bool) :
    |condWord ν x y - condWord μ x y| ≤ blockDist ν μ x y.length :=
  Finset.single_le_sum (f := fun y => |condWord ν x y - condWord μ x y|)
    (fun _ _ => abs_nonneg _) (mem_words.2 rfl)

/-- Merging gives convergence of the predicted probability of each fixed continuation. -/
theorem MergesAlong.tendsto_condWord_sub (h : MergesAlong ν μ z) (y : List Bool) :
    Tendsto (fun n => condWord ν (z.take n) y - condWord μ (z.take n) y) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun n hn => ?_
  rw [Real.dist_eq, sub_zero]
  exact ((abs_condWord_sub_le_blockDist ν μ _ y).trans (hn _)).trans_lt (half_lt_self hε)

end Defs

/-! ### Sums over continuations -/

theorem sum_words_bool_zero (f : List Bool → ℝ) : ∑ y ∈ words Bool 0, f y = f [] := by
  simp

/-- A superadditive function loses mass along continuations. -/
theorem sum_words_bool_append_le {f : List Bool → ℝ}
    (hf : ∀ x, f (x ++ [false]) + f (x ++ [true]) ≤ f x) (x : List Bool) (k : ℕ) :
    ∑ y ∈ words Bool k, f (x ++ y) ≤ f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_words_bool_succ]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) ih
    rw [← List.append_assoc, ← List.append_assoc]
    exact hf _

/-- An additive function keeps its mass along continuations. -/
theorem sum_words_bool_append_eq {f : List Bool → ℝ}
    (hf : ∀ x, f (x ++ [false]) + f (x ++ [true]) = f x) (x : List Bool) (k : ℕ) :
    ∑ y ∈ words Bool k, f (x ++ y) = f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_words_bool_succ, ← ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact hf _

/-- A sum over words of length `k + 1` is a sum over the first bit and words of length `k`. -/
theorem sum_words_bool_succ_cons (g : List Bool → ℝ) (k : ℕ) :
    ∑ y ∈ words Bool (k + 1), g y =
      ∑ w ∈ words Bool k, (g (false :: w) + g (true :: w)) := by
  induction k generalizing g with
  | zero => simp [sum_words_bool_succ]
  | succ k ih =>
    rw [sum_words_bool_succ, ih, sum_words_bool_succ]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [List.cons_append]
    ring

/-! ### Merging for the cylinder functions of two measures -/

section Measures

variable (P Q : Measure Tape)

theorem condWord_measureReal_cyl (x y : List Bool) :
    condWord (fun x => P.real (cyl x)) x y = P[|cyl x].real (cyl (x ++ y)) := by
  rw [cond_cyl_real_apply, Set.inter_eq_right.2 (cyl_append_subset x y), condWord,
    div_eq_inv_mul]

theorem sum_cond_cyl_append (x : List Bool) {k : ℕ} {S : Finset (List Bool)}
    (hS : S ⊆ words Bool k) :
    ∑ y ∈ S, P[|cyl x].real (cyl (x ++ y)) = P[|cyl x].real (⋃ y ∈ S, cyl (x ++ y)) := by
  refine (measureReal_biUnion_finset (fun y hy y' hy' hne => ?_)
    (fun y _ => measurableSet_cyl _)).symm
  refine disjoint_cyl_of_length_eq ?_ fun h => hne (List.append_cancel_left h)
  rw [List.length_append, List.length_append, mem_words.1 (hS hy),
    mem_words.1 (hS hy')]

theorem abs_sum_condWord_sub_le (x : List Bool) {k : ℕ} {S : Finset (List Bool)}
    (hS : S ⊆ words Bool k) :
    |∑ y ∈ S, (condWord (fun x => P.real (cyl x)) x y -
      condWord (fun x => Q.real (cyl x)) x y)| ≤ condVariation P Q x := by
  simp only [condWord_measureReal_cyl, Finset.sum_sub_distrib]
  rw [sum_cond_cyl_append P x hS, sum_cond_cyl_append Q x hS]
  exact abs_cond_sub_le_condVariation
    (Finset.measurableSet_biUnion _ fun y _ => measurableSet_cyl _)

/-- The `ℓ¹` distance between the `k`-step predictions of two measures is at most twice the
total variation distance of their conditional distributions. -/
theorem blockDist_cyl_le (x : List Bool) (k : ℕ) :
    blockDist (fun x => P.real (cyl x)) (fun x => Q.real (cyl x)) x k ≤
      2 * condVariation P Q x := by
  set d : List Bool → ℝ := fun y =>
    condWord (fun x => P.real (cyl x)) x y - condWord (fun x => Q.real (cyl x)) x y with hd
  have h₁ : ∑ y ∈ (words Bool k).filter (fun y => 0 ≤ d y), |d y| ≤ condVariation P Q x := by
    rw [Finset.sum_congr rfl fun y hy => abs_of_nonneg (Finset.mem_filter.1 hy).2]
    exact (le_abs_self _).trans (abs_sum_condWord_sub_le P Q x (Finset.filter_subset _ _))
  have h₂ : ∑ y ∈ (words Bool k).filter (fun y => ¬ 0 ≤ d y), |d y| ≤
      condVariation P Q x := by
    rw [Finset.sum_congr rfl fun y hy => abs_of_neg (not_le.1 (Finset.mem_filter.1 hy).2),
      Finset.sum_neg_distrib]
    exact (neg_le_abs _).trans (abs_sum_condWord_sub_le P Q x (Finset.filter_subset _ _))
  have := Finset.sum_filter_add_sum_filter_not (words Bool k) (fun y => 0 ≤ d y)
    fun y => |d y|
  rw [blockDist, ← this]
  linarith

variable {P Q} [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- **Merging of opinions for cylinder functions.** If `P ≪ Q`, then along `P`-almost every
sequence the predictions of `Q` for the next `k` bits merge with those of `P`, uniformly in
`k`. -/
theorem ae_mergesAlong_of_absolutelyContinuous (hPQ : P ≪ Q) :
    ∀ᵐ z ∂P, MergesAlong (fun x => Q.real (cyl x)) (fun x => P.real (cyl x)) z := by
  filter_upwards [ae_tendsto_condVariation hPQ] with z hz ε hε
  have h := (hz.const_mul 2).eventually (ge_mem_nhds (show (2 : ℝ) * 0 < ε by simpa using hε))
  refine h.mono fun n hn k => ?_
  rw [blockDist_comm]
  exact (blockDist_cyl_le P Q _ k).trans hn

end Measures

/-! ### The measure part of a semimeasure -/

/-- The largest measure below the semimeasure `ν`: `measurePart ν x` is the limit, as `k → ∞`,
of the mass that `ν` gives to the continuations of `x` by `k` bits. -/
noncomputable def measurePart (ν : List Bool → ℝ) (x : List Bool) : ℝ :=
  ⨅ k, ∑ y ∈ words Bool k, ν (x ++ y)

section MeasurePart

variable {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
include hν

theorem IsBitSemimeasure.antitone_sum_append (x : List Bool) :
    Antitone fun k => ∑ y ∈ words Bool k, ν (x ++ y) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [sum_words_bool_succ]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact hν.superadditive _

theorem IsBitSemimeasure.bddBelow_sum_append (x : List Bool) :
    BddBelow (Set.range fun k => ∑ y ∈ words Bool k, ν (x ++ y)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact Finset.sum_nonneg fun _ _ => hν.nonneg _⟩

theorem IsBitSemimeasure.tendsto_sum_append (x : List Bool) :
    Tendsto (fun k => ∑ y ∈ words Bool k, ν (x ++ y)) atTop (𝓝 (measurePart ν x)) :=
  tendsto_atTop_ciInf (hν.antitone_sum_append x) (hν.bddBelow_sum_append x)

theorem IsBitSemimeasure.measurePart_nonneg (x : List Bool) : 0 ≤ measurePart ν x :=
  le_ciInf fun _ => Finset.sum_nonneg fun _ _ => hν.nonneg _

theorem IsBitSemimeasure.measurePart_le (x : List Bool) : measurePart ν x ≤ ν x := by
  refine (ciInf_le (hν.bddBelow_sum_append x) 0).trans_eq ?_
  rw [sum_words_bool_zero fun y => ν (x ++ y), List.append_nil]

/-- The measure part is additive. -/
theorem IsBitSemimeasure.measurePart_additive (x : List Bool) :
    measurePart ν (x ++ [false]) + measurePart ν (x ++ [true]) = measurePart ν x := by
  refine tendsto_nhds_unique
    ((hν.tendsto_sum_append (x ++ [false])).add (hν.tendsto_sum_append (x ++ [true]))) ?_
  refine ((tendsto_add_atTop_iff_nat 1).2 (hν.tendsto_sum_append x)).congr fun k => ?_
  rw [sum_words_bool_succ_cons, Finset.sum_add_distrib]
  simp only [List.append_assoc, List.singleton_append]

omit hν in
/-- A measure dominated by `ν` is dominated by the measure part of `ν`. -/
theorem le_measurePart {μ : List Bool → ℝ} (hμ : IsBitMeasure μ) {c : ℝ}
    (hdom : ∀ x, c * μ x ≤ ν x) (x : List Bool) : c * μ x ≤ measurePart ν x := by
  refine le_ciInf fun k => ?_
  rw [← sum_words_bool_append_eq hμ.additive x k, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hdom _

/-- The total mass that `ν` leaks below the words of length `n` tends to `0`. -/
theorem IsBitSemimeasure.tendsto_sum_sub_measurePart :
    Tendsto (fun n => ∑ x ∈ words Bool n, (ν x - measurePart ν x)) atTop (𝓝 0) := by
  have h := (hν.tendsto_sum_append []).sub_const (measurePart ν [])
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_sub_distrib]
  have := sum_words_bool_append_eq hν.measurePart_additive [] n
  simp only [List.nil_append] at this ⊢
  rw [this]

end MeasurePart

/-- A semimeasure gives the continuations of `x` by `k` bits total probability at most `1`. -/
theorem IsBitSemimeasure.sum_condWord_le_one {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
    (x : List Bool) (k : ℕ) : ∑ y ∈ words Bool k, condWord ν x y ≤ 1 := by
  simp only [condWord]
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_words_bool_append_le hν.superadditive x k) (hν.nonneg x)

/-! ### A vanishing supermartingale -/

theorem prefixMass_eq (P : Measure Tape) (x : List Bool) : prefixMass P x = P.real (cyl x) :=
  rfl

private theorem div_mul_self_le {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : a / b * b ≤ a := by
  by_cases hb : b = 0
  · rw [hb, mul_zero]
    exact ha
  · rw [div_mul_cancel₀ _ hb]

/-- Let `δ ≥ 0` be superadditive with total mass on the words of length `n` tending to `0`.
Then `δ(z₁…zₙ) / P(z₁…zₙ)` (a nonnegative supermartingale under `P`) tends to `0` along
`P`-almost every sequence `z`. -/
theorem ae_tendsto_div_prefixMass (P : Measure Tape) [IsFiniteMeasure P] {δ : List Bool → ℝ}
    (h0 : ∀ x, 0 ≤ δ x) (hsub : ∀ x, δ (x ++ [false]) + δ (x ++ [true]) ≤ δ x)
    (hlim : Tendsto (fun n => ∑ x ∈ words Bool n, δ x) atTop (𝓝 0)) :
    ∀ᵐ z ∂P, Tendsto (fun n => δ (z.take n) / prefixMass P (z.take n)) atTop (𝓝 0) := by
  set G : List Bool → ℝ := fun x => δ x / prefixMass P x with hG
  set X : ℕ → Tape → ℝ := fun n ω => G (ω.take n) with hX
  have hG0 : ∀ x, 0 ≤ G x := fun x => div_nonneg (h0 x) measureReal_nonneg
  have hint : ∀ n, Integrable (X n) P := fun n => integrable_comp_take P G n
  have hmono : ∀ (x : List Bool) (b : Bool), prefixMass P (x ++ [b]) ≤ prefixMass P x :=
    fun x b => measureReal_mono (cyl_append_subset x [b])
  -- the supermartingale inequality on one cylinder
  have hcore : ∀ x, G (x ++ [false]) * prefixMass P (x ++ [false]) +
      G (x ++ [true]) * prefixMass P (x ++ [true]) ≤ G x * prefixMass P x := by
    intro x
    by_cases hx : prefixMass P x = 0
    · have hb : ∀ b, prefixMass P (x ++ [b]) = 0 := fun b =>
        le_antisymm ((hmono x b).trans_eq hx) measureReal_nonneg
      rw [hb, hb, hx]
      simp
    · have h1 := div_mul_self_le (h0 (x ++ [false])) (prefixMass P (x ++ [false]))
      have h2 := div_mul_self_le (h0 (x ++ [true])) (prefixMass P (x ++ [true]))
      have h3 : G x * prefixMass P x = δ x := div_mul_cancel₀ _ hx
      have := hsub x
      simp only [hG]
      linarith
  have hsuper : Supermartingale X prefixFiltration P := by
    refine supermartingale_of_setIntegral_succ_le
      (fun n => stronglyMeasurable_prefixFiltration_comp_take G n) hint fun i s hs => ?_
    obtain ⟨S, rfl⟩ := measurableSet_prefixFiltration_iff.1 hs
    have hset : {ω : Tape | ω.take i ∈ S} = {ω | ω.take (i + 1) ∈ {w | w.take i ∈ S}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Tape.take_take ω (Nat.le_succ i)]
    classical
    rw [setIntegral_comp_take (Q := P) G i S]
    nth_rewrite 1 [hset]
    rw [setIntegral_comp_take (Q := P) G (i + 1), sum_words_bool_succ]
    refine Finset.sum_le_sum fun x hx => ?_
    have hl := mem_words.1 hx
    simp only [Set.mem_ofPred_eq, List.take_left' hl]
    by_cases hxS : x ∈ S
    · simpa only [hxS, ↓reduceIte, prefixMass_eq] using hcore x
    · simp only [hxS, ↓reduceIte, add_zero, le_refl]
  -- expectations are bounded by the level sums of `δ`
  have hE : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P ≤
      ENNReal.ofReal (∑ x ∈ words Bool n, δ x) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun ω => hG0 _)]
    exact ENNReal.ofReal_le_ofReal ((integral_comp_take (Q := P) G n).trans_le
      (Finset.sum_le_sum fun x _ => div_mul_self_le (h0 x) _))
  have hbdd : ⨆ n, eLpNorm ((-X) n) 1 P < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := δ []))
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hint n).1]
    refine (lintegral_congr fun ω : Tape => Real.eNorm_eq_ofReal (hG0 (ω.take n))).le.trans
      ((hE n).trans (ENNReal.ofReal_le_ofReal ?_))
    simpa using sum_words_bool_append_le hsub [] n
  -- the limit exists, and by Fatou's lemma it is `0`
  have hzero : (fun ω => liminf (fun n => ENNReal.ofReal (X n ω)) atTop) =ᵐ[P] 0 := by
    rw [← lintegral_eq_zero_iff
      (Measurable.liminf fun n => (measurable_comp_take G n).ennreal_ofReal)]
    refine le_antisymm ((lintegral_liminf_le fun n =>
      (measurable_comp_take G n).ennreal_ofReal).trans ?_) zero_le
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    rw [ENNReal.ofReal_zero] at h
    exact (liminf_le_liminf (Eventually.of_forall hE)).trans_eq h.liminf_eq
  filter_upwards [hsuper.neg.exists_ae_tendsto_of_bdd hbdd, hzero] with z hz hz0
  obtain ⟨c, hc⟩ := hz
  have hc' : Tendsto (fun n => X n z) atTop (𝓝 (-c)) := by
    simpa using hc.neg
  have h1 : (0 : ℝ) ≤ -c := ge_of_tendsto' hc' fun n => hG0 _
  have h2 : ENNReal.ofReal (-c) = 0 :=
    ((ENNReal.continuous_ofReal.tendsto _).comp hc').liminf_eq.symm.trans hz0
  have h3 : -c = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 h2) h1
  rw [h3] at hc'
  exact hc'

/-! ### Predictions of a semimeasure and of its measure part -/

/-- The `k`-step predictions of `ν` and of an additive `ν' ≤ ν` differ in `ℓ¹` by at most twice
the fraction of the mass of `ν` at `x` that is missing from `ν'`. -/
theorem blockDist_le_add {ν ν' μ : List Bool → ℝ}
    (hadd : ∀ x, ν' (x ++ [false]) + ν' (x ++ [true]) = ν' x) (h0 : ∀ x, 0 ≤ ν' x)
    (hle : ∀ x, ν' x ≤ ν x) (hsup : ∀ x, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x)
    {x : List Bool} (hx : 0 < ν' x) (k : ℕ) :
    blockDist ν μ x k ≤ blockDist ν' μ x k + 2 * ((ν x - ν' x) / ν x) := by
  have hb : 0 < ν x := hx.trans_le (hle x)
  have hterm : ∀ y, |condWord ν x y - condWord μ x y| ≤
      |condWord ν' x y - condWord μ x y| +
        ((ν (x ++ y) - ν' (x ++ y)) / ν x + ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x)) := by
    intro y
    have hid : condWord ν x y - condWord ν' x y =
        (ν (x ++ y) - ν' (x ++ y)) / ν x - ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) := by
      rw [condWord, condWord]
      field_simp
      ring
    have hA : 0 ≤ (ν (x ++ y) - ν' (x ++ y)) / ν x :=
      div_nonneg (sub_nonneg.2 (hle _)) hb.le
    have hB : 0 ≤ ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) :=
      mul_nonneg (div_nonneg (h0 _) hx.le) (div_nonneg (sub_nonneg.2 (hle _)) hb.le)
    have h1 : |condWord ν x y - condWord ν' x y| ≤
        (ν (x ++ y) - ν' (x ++ y)) / ν x + ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) := by
      rw [hid, abs_le]
      constructor <;> linarith
    have h2 := abs_sub_le (condWord ν x y) (condWord ν' x y) (condWord μ x y)
    linarith
  have hsum₁ : ∑ y ∈ words Bool k, (ν (x ++ y) - ν' (x ++ y)) / ν x ≤
      (ν x - ν' x) / ν x := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_words_bool_append_eq hadd]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (sum_words_bool_append_le hsup x k) _) hb.le
  have hsum₂ : ∑ y ∈ words Bool k, ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) =
      (ν x - ν' x) / ν x := by
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_words_bool_append_eq hadd, div_self hx.ne',
      one_mul]
  calc blockDist ν μ x k
      ≤ ∑ y ∈ words Bool k, (|condWord ν' x y - condWord μ x y| +
          ((ν (x ++ y) - ν' (x ++ y)) / ν x + ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x))) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = blockDist ν' μ x k + (∑ y ∈ words Bool k, (ν (x ++ y) - ν' (x ++ y)) / ν x +
          ∑ y ∈ words Bool k, ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, blockDist]
    _ ≤ blockDist ν' μ x k + 2 * ((ν x - ν' x) / ν x) := by
        rw [hsum₂]
        linarith

/-! ### The main theorem -/

section Dominated

variable {P : Measure Tape} [IsProbabilityMeasure P] {ν : List Bool → ℝ}
  (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * prefixMass P x ≤ ν x)
include hν hc hdom

/-- Along `P`-almost every sequence, a semimeasure that dominates `P` asymptotically leaks no
mass: the fraction of `ν(z₁…zₙ)` carried by the measure part of `ν` tends to `1`. This is
asymptotic normalisation over every horizon at once. -/
theorem ae_tendsto_measurePart_div :
    ∀ᵐ z ∂P, Tendsto (fun n => measurePart ν (z.take n) / ν (z.take n)) atTop (𝓝 1) := by
  have hδ := ae_tendsto_div_prefixMass P (δ := fun x => ν x - measurePart ν x)
    (fun x => sub_nonneg.2 (hν.measurePart_le x))
    (fun x => by
      have h1 := hν.superadditive x
      have h2 := hν.measurePart_additive x
      linarith)
    hν.tendsto_sum_sub_measurePart
  filter_upwards [hδ, ae_forall_prefixMass_pos P] with z hz hpos
  have hup : Tendsto (fun n => (ν (z.take n) - measurePart ν (z.take n)) /
      prefixMass P (z.take n) / c) atTop (𝓝 0) := by
    simpa using hz.div_const c
  have hsq : Tendsto (fun n => (ν (z.take n) - measurePart ν (z.take n)) / ν (z.take n))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hup
    · exact div_nonneg (sub_nonneg.2 (hν.measurePart_le _))
        ((mul_pos hc (hpos n)).le.trans (hdom _))
    · rw [div_div, mul_comm]
      exact div_le_div_of_nonneg_left (sub_nonneg.2 (hν.measurePart_le _))
        (mul_pos hc (hpos n)) (hdom _)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have hpos' : 0 < ν (z.take n) := (mul_pos hc (hpos n)).trans_le (hdom _)
  field_simp
  ring

/-- **Asymptotic normalisation for every horizon** (the multi-step form of the second half of
Müller's Lemma 4.3). Along `P`-almost every sequence, the total probability that a dominating
semimeasure gives to the continuations by `k` bits tends to `1`, uniformly in `k`. (It is at
most `1` by `IsBitSemimeasure.sum_condWord_le_one`.) -/
theorem ae_eventually_sum_condWord_ge :
    ∀ᵐ z ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k,
      1 - ε ≤ ∑ y ∈ words Bool k, condWord ν (z.take n) y := by
  filter_upwards [ae_tendsto_measurePart_div hν hc hdom] with z hz ε hε
  filter_upwards [hz.eventually (lt_mem_nhds (sub_lt_self 1 hε))] with n hn k
  refine hn.le.trans ?_
  simp only [condWord]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (ciInf_le (hν.bddBelow_sum_append _) k) (hν.nonneg _)

/-- **Merging of multi-step predictions.** If the semimeasure `ν` dominates the probability
measure `P` on cylinders, then along `P`-almost every sequence the predictions of `ν` for the
next `k` bits merge with the true conditional probabilities, uniformly in `k`. -/
theorem ae_mergesAlong : ∀ᵐ z ∂P, MergesAlong ν (prefixMass P) z := by
  have hμ := isBitMeasure_prefixMass P
  have h0 : ∀ x, 0 ≤ measurePart ν x := hν.measurePart_nonneg
  have hadd := hν.measurePart_additive
  set Q : Measure Tape := seqMeasure fun x => ENNReal.ofReal (measurePart ν x) with hQ
  have hQcyl : ∀ x, Q (cyl x) = ENNReal.ofReal (measurePart ν x) :=
    seqMeasure_cyl ENNReal.ofReal_ne_top fun x => by
      rw [← ENNReal.ofReal_add (h0 _) (h0 _), hadd]
  have : IsFiniteMeasure Q := isFiniteMeasure_seqMeasure ENNReal.ofReal_ne_top
  have hQreal : (fun x => Q.real (cyl x)) = measurePart ν := funext fun x => by
    rw [measureReal_def, hQcyl, ENNReal.toReal_ofReal (h0 x)]
  have hle : ENNReal.ofReal c • P ≤ Q := smul_le_of_cyl_le ENNReal.ofReal_ne_top fun x => by
    rw [hQcyl, ← ofReal_measureReal (μ := P) (s := cyl x), ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (le_measurePart hμ hdom x)
  have hPQ : P ≪ Q :=
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 hc).ne').trans
      (Measure.absolutelyContinuous_of_le hle)
  have hmerge := ae_mergesAlong_of_absolutelyContinuous hPQ
  rw [hQreal] at hmerge
  filter_upwards [hmerge, ae_tendsto_measurePart_div hν hc hdom, ae_forall_prefixMass_pos P]
    with z hz hfrac hpos ε hε
  have hfrac' : Tendsto (fun n => 2 * (1 - measurePart ν (z.take n) / ν (z.take n)))
      atTop (𝓝 0) := by
    simpa using (hfrac.const_sub 1).const_mul 2
  filter_upwards [hz (ε / 2) (half_pos hε), hfrac'.eventually (ge_mem_nhds (half_pos hε))]
    with n hn₁ hn₂ k
  have hpos' : 0 < measurePart ν (z.take n) :=
    (mul_pos hc (hpos n)).trans_le (le_measurePart hμ hdom _)
  have hν' : 0 < ν (z.take n) := hpos'.trans_le (hν.measurePart_le _)
  have h := blockDist_le_add (μ := prefixMass P) hadd h0 hν.measurePart_le hν.superadditive
    hpos' k
  have he : (ν (z.take n) - measurePart ν (z.take n)) / ν (z.take n) =
      1 - measurePart ν (z.take n) / ν (z.take n) := by
    field_simp
  rw [he] at h
  have h' : blockDist (measurePart ν) (prefixMass P) (z.take n) k ≤ ε / 2 := hn₁ k
  linarith

end Dominated

/-! ## Finite-alphabet sequence-semimeasure merging on `ℕ → α` -/

/-- Predicted conditional probability `ν(y | x) = ν (x ++ y) / ν x` over an arbitrary alphabet.
For `α : Type`, this is definitionally `condProb ν x y`. -/
noncomputable def condWordSeq {α : Type*} (ν : List α → ℝ) (x y : List α) : ℝ :=
  ν (x ++ y) / ν x

/-- Horizon-renormalised `k`-step prediction `ν (x ++ y) / ∑_{|z| = |y|} ν (x ++ z)` over a finite
alphabet. -/
noncomputable def normCondWordSeq {α : Type*} [Fintype α] [DecidableEq α]
    (ν : List α → ℝ) (x y : List α) : ℝ :=
  ν (x ++ y) / ∑ z ∈ seqWords α y.length, ν (x ++ z)

/-- The `ℓ¹` distance between the `k`-step predictions of `ν` and `μ` after history `x`. -/
noncomputable def blockDistSeq {α : Type*} [Fintype α] [DecidableEq α]
    (ν μ : List α → ℝ) (x : List α) (k : ℕ) : ℝ :=
  ∑ y ∈ seqWords α k, |condWordSeq ν x y - condWordSeq μ x y|

/-- The `ℓ¹` distance between the horizon-renormalised `k`-step predictions of `ν` and the `k`-step
predictions of `μ` after history `x`. -/
noncomputable def normBlockDistSeq {α : Type*} [Fintype α] [DecidableEq α]
    (ν μ : List α → ℝ) (x : List α) (k : ℕ) : ℝ :=
  ∑ y ∈ seqWords α k, |normCondWordSeq ν x y - condWordSeq μ x y|

/-- Uniform-in-`k` merging of the `k`-step predictions of `ν` and `μ` along `ω : ℕ → α`. -/
def MergesAlongSeq {α : Type*} [Fintype α] [DecidableEq α]
    (ν μ : List α → ℝ) (ω : ℕ → α) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ k, blockDistSeq ν μ (seqTake ω n) k ≤ ε

/-- Uniform-in-`k` merging of the horizon-renormalised `k`-step predictions of `ν` with `μ` along
`ω : ℕ → α`. -/
def NormMergesAlongSeq {α : Type*} [Fintype α] [DecidableEq α]
    (ν μ : List α → ℝ) (ω : ℕ → α) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ k, normBlockDistSeq ν μ (seqTake ω n) k ≤ ε

/-- Cylinder probability mass `P.real (cylSeq x)` on `ℕ → α`. -/
noncomputable def prefixMassSeq {α : Type*} [MeasurableSpace α]
    (P : Measure (ℕ → α)) (x : List α) : ℝ :=
  P.real (cylSeq x)

section DefsAlpha

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem blockDistSeq_nonneg (ν μ : List α → ℝ) (x : List α) (k : ℕ) :
    0 ≤ blockDistSeq ν μ x k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem blockDistSeq_comm (ν μ : List α → ℝ) (x : List α) (k : ℕ) :
    blockDistSeq ν μ x k = blockDistSeq μ ν x k :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem abs_condWordSeq_sub_le_blockDistSeq (ν μ : List α → ℝ) (x y : List α) :
    |condWordSeq ν x y - condWordSeq μ x y| ≤ blockDistSeq ν μ x y.length :=
  Finset.single_le_sum (f := fun y => |condWordSeq ν x y - condWordSeq μ x y|)
    (fun _ _ => abs_nonneg _) (mem_seqWords.2 rfl)

theorem MergesAlongSeq.tendsto_condWordSeq_sub {ν μ : List α → ℝ} {ω : ℕ → α}
    (h : MergesAlongSeq ν μ ω) (y : List α) :
    Tendsto (fun n => condWordSeq ν (seqTake ω n) y - condWordSeq μ (seqTake ω n) y)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun n hn => ?_
  rw [Real.dist_eq, sub_zero]
  exact ((abs_condWordSeq_sub_le_blockDistSeq ν μ _ y).trans (hn _)).trans_lt (half_lt_self hε)

theorem blockDistSeq_eq_blockL1Dist {β : Type} [Fintype β] [DecidableEq β]
    (ν μ : List β → ℝ) (x : List β) (k : ℕ) :
    blockDistSeq ν μ x k = blockL1Dist ν μ x k := by
  rw [blockDistSeq, blockL1Dist, seqWords_eq_words]
  rfl

theorem sum_seqWords_append_le {f : List α → ℝ}
    (hf : ∀ x, ∑ a : α, f (x ++ [a]) ≤ f x) (x : List α) (k : ℕ) :
    ∑ y ∈ seqWords α k, f (x ++ y) ≤ f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_seqWords_succ fun y => f (x ++ y)]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) ih
    simp only [← List.append_assoc]
    exact hf (x ++ w)

theorem sum_seqWords_append_eq {f : List α → ℝ}
    (hf : ∀ x, ∑ a : α, f (x ++ [a]) = f x) (x : List α) (k : ℕ) :
    ∑ y ∈ seqWords α k, f (x ++ y) = f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_seqWords_succ fun y => f (x ++ y), ← ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [← List.append_assoc]
    exact hf (x ++ w)

theorem sum_seqWords_succ_cons (g : List α → ℝ) (k : ℕ) :
    ∑ y ∈ seqWords α (k + 1), g y = ∑ a : α, ∑ w ∈ seqWords α k, g (a :: w) := by
  induction k generalizing g with
  | zero => simp [sum_seqWords_succ]
  | succ k ih =>
    rw [sum_seqWords_succ, ih fun u => ∑ b : α, g (u ++ [b])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_seqWords_succ fun y => g (a :: y)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [List.cons_append]

end DefsAlpha

/-! ### Merging for cylinder functions of two measures on `ℕ → α` -/

section MeasuresAlpha

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

omit [Fintype α] [DecidableEq α] in
theorem condWordSeq_measureReal_cylSeq (P : Measure (ℕ → α)) (x y : List α) :
    condWordSeq (fun x => P.real (cylSeq x)) x y = P[|cylSeq x].real (cylSeq (x ++ y)) := by
  rw [cond_cylSeq_real_apply, Set.inter_eq_right.2 (cylSeq_append_subset x y), condWordSeq,
    div_eq_inv_mul]

theorem sum_cond_cylSeq_append (P : Measure (ℕ → α)) (x : List α) {k : ℕ}
    {S : Finset (List α)} (hS : S ⊆ seqWords α k) :
    ∑ y ∈ S, P[|cylSeq x].real (cylSeq (x ++ y)) =
      P[|cylSeq x].real (⋃ y ∈ S, cylSeq (x ++ y)) := by
  refine (measureReal_biUnion_finset (fun y hy y' hy' hne => ?_)
    (fun y _ => measurableSet_cylSeq _)).symm
  refine disjoint_cylSeq_of_length_eq ?_ fun h => hne (List.append_cancel_left h)
  rw [List.length_append, List.length_append, mem_seqWords.1 (hS hy), mem_seqWords.1 (hS hy')]

theorem abs_sum_condWordSeq_sub_le (P Q : Measure (ℕ → α)) (x : List α) {k : ℕ}
    {S : Finset (List α)} (hS : S ⊆ seqWords α k) :
    |∑ y ∈ S, (condWordSeq (fun x => P.real (cylSeq x)) x y -
      condWordSeq (fun x => Q.real (cylSeq x)) x y)| ≤ condVariationSeq P Q x := by
  simp only [condWordSeq_measureReal_cylSeq, Finset.sum_sub_distrib]
  rw [sum_cond_cylSeq_append P x hS, sum_cond_cylSeq_append Q x hS]
  exact abs_cond_sub_le_condVariationSeq
    (Finset.measurableSet_biUnion _ fun y _ => measurableSet_cylSeq _)

theorem blockDistSeq_cylSeq_le (P Q : Measure (ℕ → α)) (x : List α) (k : ℕ) :
    blockDistSeq (fun x => P.real (cylSeq x)) (fun x => Q.real (cylSeq x)) x k ≤
      2 * condVariationSeq P Q x := by
  set d : List α → ℝ := fun y =>
    condWordSeq (fun x => P.real (cylSeq x)) x y - condWordSeq (fun x => Q.real (cylSeq x)) x y
  have h₁ : ∑ y ∈ (seqWords α k).filter (fun y => 0 ≤ d y), |d y| ≤ condVariationSeq P Q x := by
    rw [Finset.sum_congr rfl fun y hy => abs_of_nonneg (Finset.mem_filter.1 hy).2]
    exact (le_abs_self _).trans (abs_sum_condWordSeq_sub_le P Q x (Finset.filter_subset _ _))
  have h₂ : ∑ y ∈ (seqWords α k).filter (fun y => ¬ 0 ≤ d y), |d y| ≤
      condVariationSeq P Q x := by
    rw [Finset.sum_congr rfl fun y hy => abs_of_neg (not_le.1 (Finset.mem_filter.1 hy).2),
      Finset.sum_neg_distrib]
    exact (neg_le_abs _).trans (abs_sum_condWordSeq_sub_le P Q x (Finset.filter_subset _ _))
  have := Finset.sum_filter_add_sum_filter_not (seqWords α k) (fun y => 0 ≤ d y) fun y => |d y|
  rw [blockDistSeq, ← this]
  linarith

theorem ae_mergesAlongSeq_of_absolutelyContinuous {P Q : Measure (ℕ → α)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    ∀ᵐ ω ∂P, MergesAlongSeq (fun x => Q.real (cylSeq x)) (fun x => P.real (cylSeq x)) ω := by
  filter_upwards [ae_tendsto_condVariation_of_ac hPQ] with ω hω ε hε
  have h := (hω.const_mul 2).eventually (ge_mem_nhds (show (2 : ℝ) * 0 < ε by simpa using hε))
  refine h.mono fun n hn k => ?_
  rw [blockDistSeq_comm]
  exact (blockDistSeq_cylSeq_le P Q _ k).trans hn

omit [DecidableEq α] [DiscreteMeasurableSpace α] in
theorem ae_forall_prefixMassSeq_pos (P : Measure (ℕ → α)) [IsFiniteMeasure P] :
    ∀ᵐ ω ∂P, ∀ n, 0 < prefixMassSeq P (seqTake ω n) := by
  filter_upwards [ae_forall_measure_cylSeq_ne_zero P] with ω hω n
  exact measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (hω n))

end MeasuresAlpha

/-! ### Measure part and vanishing supermartingale on `ℕ → α` -/

/-- The largest additive cylinder function below `ν`:
`measurePartSeq ν x = ⨅ k, ∑_{|y| = k} ν (x ++ y)`. -/
noncomputable def measurePartSeq {α : Type*} [Fintype α] [DecidableEq α]
    (ν : List α → ℝ) (x : List α) : ℝ :=
  ⨅ k, ∑ y ∈ seqWords α k, ν (x ++ y)

section MeasurePartAlpha

variable {α : Type*} [Fintype α] [DecidableEq α] {ν : List α → ℝ}

theorem antitone_sum_seqWords_append (hsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x) (x : List α) :
    Antitone fun k => ∑ y ∈ seqWords α k, ν (x ++ y) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [sum_seqWords_succ fun y => ν (x ++ y)]
  refine Finset.sum_le_sum fun w _ => ?_
  simp only [← List.append_assoc]
  exact hsup (x ++ w)

theorem bddBelow_sum_seqWords_append (h0 : ∀ x, 0 ≤ ν x) (x : List α) :
    BddBelow (Set.range fun k => ∑ y ∈ seqWords α k, ν (x ++ y)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact Finset.sum_nonneg fun _ _ => h0 _⟩

theorem tendsto_sum_seqWords_append (h0 : ∀ x, 0 ≤ ν x)
    (hsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x) (x : List α) :
    Tendsto (fun k => ∑ y ∈ seqWords α k, ν (x ++ y)) atTop (𝓝 (measurePartSeq ν x)) :=
  tendsto_atTop_ciInf (antitone_sum_seqWords_append hsup x) (bddBelow_sum_seqWords_append h0 x)

theorem measurePartSeq_nonneg (h0 : ∀ x, 0 ≤ ν x) (x : List α) :
    0 ≤ measurePartSeq ν x :=
  le_ciInf fun _ => Finset.sum_nonneg fun _ _ => h0 _

theorem measurePartSeq_le (h0 : ∀ x, 0 ≤ ν x) (x : List α) :
    measurePartSeq ν x ≤ ν x := by
  refine (ciInf_le (bddBelow_sum_seqWords_append h0 x) 0).trans_eq ?_
  simp

theorem measurePartSeq_additive (h0 : ∀ x, 0 ≤ ν x)
    (hsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x) (x : List α) :
    ∑ a : α, measurePartSeq ν (x ++ [a]) = measurePartSeq ν x := by
  refine tendsto_nhds_unique
    (tendsto_finsetSum Finset.univ fun a _ => tendsto_sum_seqWords_append h0 hsup (x ++ [a])) ?_
  refine ((tendsto_add_atTop_iff_nat 1).2 (tendsto_sum_seqWords_append h0 hsup x)).congr fun k => ?_
  rw [sum_seqWords_succ_cons fun y => ν (x ++ y)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [List.append_assoc, List.singleton_append]

theorem le_measurePartSeq {μ : List α → ℝ} (hμadd : ∀ x, ∑ a : α, μ (x ++ [a]) = μ x)
    {c : ℝ} (hdom : ∀ x, c * μ x ≤ ν x) (x : List α) :
    c * μ x ≤ measurePartSeq ν x := by
  refine le_ciInf fun k => ?_
  rw [← sum_seqWords_append_eq hμadd x k, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hdom (x ++ y)

theorem tendsto_sum_sub_measurePartSeq (h0 : ∀ x, 0 ≤ ν x)
    (hsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x) :
    Tendsto (fun n => ∑ x ∈ seqWords α n, (ν x - measurePartSeq ν x)) atTop (𝓝 0) := by
  have h := (tendsto_sum_seqWords_append h0 hsup []).sub_const (measurePartSeq ν [])
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_sub_distrib]
  have := sum_seqWords_append_eq (measurePartSeq_additive h0 hsup) [] n
  simp only [List.nil_append] at this ⊢
  rw [this]

theorem sum_condWordSeq_le_one (h0 : ∀ x, 0 ≤ ν x)
    (hsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x) (x : List α) (k : ℕ) :
    ∑ y ∈ seqWords α k, condWordSeq ν x y ≤ 1 := by
  simp only [condWordSeq]
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_seqWords_append_le hsup x k) (h0 x)

theorem ae_tendsto_div_prefixMassSeq [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (P : Measure (ℕ → α)) [IsFiniteMeasure P] {δ : List α → ℝ}
    (h0 : ∀ x, 0 ≤ δ x) (hsub : ∀ x, ∑ a : α, δ (x ++ [a]) ≤ δ x)
    (hlim : Tendsto (fun n => ∑ x ∈ seqWords α n, δ x) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => δ (seqTake ω n) / prefixMassSeq P (seqTake ω n)) atTop (𝓝 0) := by
  set G : List α → ℝ := fun x => δ x / prefixMassSeq P x with hG
  set X : ℕ → (ℕ → α) → ℝ := fun n ω => G (seqTake ω n)
  have hG0 : ∀ x, 0 ≤ G x := fun x => div_nonneg (h0 x) measureReal_nonneg
  have hint : ∀ n, Integrable (X n) P := fun n => integrable_comp_seqTake P G n
  have hmono : ∀ (x : List α) (a : α), prefixMassSeq P (x ++ [a]) ≤ prefixMassSeq P x :=
    fun x a => measureReal_mono (cylSeq_append_subset x [a])
  have hcore : ∀ x, ∑ a : α, G (x ++ [a]) * prefixMassSeq P (x ++ [a]) ≤
      G x * prefixMassSeq P x := by
    intro x
    by_cases hx : prefixMassSeq P x = 0
    · have ha : ∀ a : α, prefixMassSeq P (x ++ [a]) = 0 := fun a =>
        le_antisymm ((hmono x a).trans_eq hx) measureReal_nonneg
      simp [ha, hx]
    · calc ∑ a : α, G (x ++ [a]) * prefixMassSeq P (x ++ [a])
          ≤ ∑ a : α, δ (x ++ [a]) :=
            Finset.sum_le_sum fun a _ => div_mul_self_le (h0 (x ++ [a])) _
        _ ≤ δ x := hsub x
        _ = G x * prefixMassSeq P x := (div_mul_cancel₀ _ hx).symm
  have hsuper : Supermartingale X (prefixFiltrationSeq α) P := by
    refine supermartingale_of_setIntegral_succ_le
      (fun n => stronglyMeasurable_prefixFiltrationSeq_comp_seqTake G n) hint fun i s hs => ?_
    obtain ⟨S, rfl⟩ := measurableSet_prefixFiltrationSeq_iff.1 hs
    have hset : {ω : ℕ → α | seqTake ω i ∈ S} =
        {ω | seqTake ω (i + 1) ∈ {w | w.take i ∈ S}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, seqTake_take ω (Nat.le_succ i)]
    classical
    rw [setIntegral_comp_seqTake (Q := P) G i S]
    nth_rewrite 1 [hset]
    rw [setIntegral_comp_seqTake (Q := P) G (i + 1), sum_seqWords_succ]
    refine Finset.sum_le_sum fun x hx => ?_
    have hl := mem_seqWords.1 hx
    simp only [Set.mem_ofPred_eq, List.take_left' hl]
    by_cases hxS : x ∈ S
    · simpa only [hxS, ↓reduceIte, prefixMassSeq] using hcore x
    · simp only [hxS, ↓reduceIte, Finset.sum_const_zero, le_refl]
  have hE : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P ≤
      ENNReal.ofReal (∑ x ∈ seqWords α n, δ x) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun _ => hG0 _)]
    exact ENNReal.ofReal_le_ofReal ((integral_comp_seqTake (Q := P) G n).trans_le
      (Finset.sum_le_sum fun x _ => div_mul_self_le (h0 x) _))
  have hbdd : ⨆ n, eLpNorm ((-X) n) 1 P < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := δ []))
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hint n).1]
    refine (lintegral_congr fun ω : ℕ → α => Real.eNorm_eq_ofReal (hG0 (seqTake ω n))).le.trans
      ((hE n).trans (ENNReal.ofReal_le_ofReal ?_))
    simpa using sum_seqWords_append_le hsub [] n
  have hzero : (fun ω => liminf (fun n => ENNReal.ofReal (X n ω)) atTop) =ᵐ[P] 0 := by
    rw [← lintegral_eq_zero_iff
      (Measurable.liminf fun n => (measurable_comp_seqTake G n).ennreal_ofReal)]
    refine le_antisymm ((lintegral_liminf_le fun n =>
      (measurable_comp_seqTake G n).ennreal_ofReal).trans ?_) zero_le
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
    rw [ENNReal.ofReal_zero] at h
    exact (liminf_le_liminf (Eventually.of_forall hE)).trans_eq h.liminf_eq
  filter_upwards [hsuper.neg.exists_ae_tendsto_of_bdd hbdd, hzero] with ω hω hω0
  obtain ⟨c, hc⟩ := hω
  have hc' : Tendsto (fun n => X n ω) atTop (𝓝 (-c)) := by
    simpa using hc.neg
  have h1 : (0 : ℝ) ≤ -c := ge_of_tendsto' hc' fun _ => hG0 _
  have h2 : ENNReal.ofReal (-c) = 0 :=
    ((ENNReal.continuous_ofReal.tendsto _).comp hc').liminf_eq.symm.trans hω0
  have h3 : -c = 0 := le_antisymm (ENNReal.ofReal_eq_zero.1 h2) h1
  rw [h3] at hc'
  exact hc'

theorem blockDistSeq_le_add {ν ν' μ : List α → ℝ}
    (hadd : ∀ x, ∑ a : α, ν' (x ++ [a]) = ν' x) (h0 : ∀ x, 0 ≤ ν' x)
    (hle : ∀ x, ν' x ≤ ν x) (hsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x)
    {x : List α} (hx : 0 < ν' x) (k : ℕ) :
    blockDistSeq ν μ x k ≤ blockDistSeq ν' μ x k + 2 * ((ν x - ν' x) / ν x) := by
  have hb : 0 < ν x := hx.trans_le (hle x)
  have hterm : ∀ y, |condWordSeq ν x y - condWordSeq μ x y| ≤
      |condWordSeq ν' x y - condWordSeq μ x y| +
        ((ν (x ++ y) - ν' (x ++ y)) / ν x + ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x)) := by
    intro y
    have hid : condWordSeq ν x y - condWordSeq ν' x y =
        (ν (x ++ y) - ν' (x ++ y)) / ν x - ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) := by
      rw [condWordSeq, condWordSeq]
      field_simp
      ring
    have hA : 0 ≤ (ν (x ++ y) - ν' (x ++ y)) / ν x :=
      div_nonneg (sub_nonneg.2 (hle _)) hb.le
    have hB : 0 ≤ ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) :=
      mul_nonneg (div_nonneg (h0 _) hx.le) (div_nonneg (sub_nonneg.2 (hle _)) hb.le)
    have h1 : |condWordSeq ν x y - condWordSeq ν' x y| ≤
        (ν (x ++ y) - ν' (x ++ y)) / ν x + ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) := by
      rw [hid, abs_le]
      constructor <;> linarith
    have h2 := abs_sub_le (condWordSeq ν x y) (condWordSeq ν' x y) (condWordSeq μ x y)
    linarith
  have hsum₁ : ∑ y ∈ seqWords α k, (ν (x ++ y) - ν' (x ++ y)) / ν x ≤
      (ν x - ν' x) / ν x := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_seqWords_append_eq hadd]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (sum_seqWords_append_le hsup x k) _) hb.le
  have hsum₂ : ∑ y ∈ seqWords α k, ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) =
      (ν x - ν' x) / ν x := by
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_seqWords_append_eq hadd, div_self hx.ne',
      one_mul]
  calc blockDistSeq ν μ x k
      ≤ ∑ y ∈ seqWords α k, (|condWordSeq ν' x y - condWordSeq μ x y| +
          ((ν (x ++ y) - ν' (x ++ y)) / ν x + ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x))) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = blockDistSeq ν' μ x k + (∑ y ∈ seqWords α k, (ν (x ++ y) - ν' (x ++ y)) / ν x +
          ∑ y ∈ seqWords α k, ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, blockDistSeq]
    _ ≤ blockDistSeq ν' μ x k + 2 * ((ν x - ν' x) / ν x) := by
        rw [hsum₂]
        linarith

end MeasurePartAlpha

/-! ### Uniform `k`-step merging for dominating sequence semimeasures -/

section DominatedAlpha

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

theorem ae_tendsto_measurePartSeq_div {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    {ν : List α → ℝ} (hν0 : ∀ x, 0 ≤ ν x) (hνsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * prefixMassSeq P x ≤ ν x) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => measurePartSeq ν (seqTake ω n) / ν (seqTake ω n)) atTop (𝓝 1) := by
  have hδ := ae_tendsto_div_prefixMassSeq P (δ := fun x => ν x - measurePartSeq ν x)
    (fun x => sub_nonneg.2 (measurePartSeq_le hν0 x))
    (fun x => by
      rw [Finset.sum_sub_distrib, measurePartSeq_additive hν0 hνsup x]
      exact sub_le_sub_right (hνsup x) _)
    (tendsto_sum_sub_measurePartSeq hν0 hνsup)
  filter_upwards [hδ, ae_forall_prefixMassSeq_pos P] with ω hω hpos
  have hup : Tendsto (fun n => (ν (seqTake ω n) - measurePartSeq ν (seqTake ω n)) /
      prefixMassSeq P (seqTake ω n) / c) atTop (𝓝 0) := by
    simpa using hω.div_const c
  have hsq : Tendsto (fun n => (ν (seqTake ω n) - measurePartSeq ν (seqTake ω n)) /
      ν (seqTake ω n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => ?_) (fun n => ?_) hup
    · exact div_nonneg (sub_nonneg.2 (measurePartSeq_le hν0 _))
        ((mul_pos hc (hpos _)).le.trans (hdom _))
    · rw [div_div, mul_comm]
      exact div_le_div_of_nonneg_left (sub_nonneg.2 (measurePartSeq_le hν0 _))
        (mul_pos hc (hpos n)) (hdom _)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  have hpos' : 0 < ν (seqTake ω n) := (mul_pos hc (hpos n)).trans_le (hdom _)
  field_simp
  ring

/-- Asymptotic normalisation uniformly over all horizons `k : ℕ` on `ℕ → α`. -/
theorem ae_eventually_sum_condWordSeq_ge {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    {ν : List α → ℝ} (hν0 : ∀ x, 0 ≤ ν x) (hνsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * prefixMassSeq P x ≤ ν x) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k,
      1 - ε ≤ ∑ y ∈ seqWords α k, condWordSeq ν (seqTake ω n) y := by
  filter_upwards [ae_tendsto_measurePartSeq_div hν0 hνsup hc hdom] with ω hω ε hε
  filter_upwards [hω.eventually (lt_mem_nhds (sub_lt_self 1 hε))] with n hn k
  refine hn.le.trans ?_
  simp only [condWordSeq]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (ciInf_le (bddBelow_sum_seqWords_append hν0 _) k) (hν0 _)

/-- **Uniform `k`-step merging on `ℕ → α` against an arbitrary finite measure `P`.** -/
theorem ae_mergesAlongSeq_of_dominates [Nonempty α] {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    {ν : List α → ℝ} (hν0 : ∀ x, 0 ≤ ν x) (hνsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * prefixMassSeq P x ≤ ν x) :
    ∀ᵐ ω ∂P, MergesAlongSeq ν (prefixMassSeq P) ω := by
  have hPadd : ∀ x, ∑ a : α, prefixMassSeq P (x ++ [a]) = prefixMassSeq P x := fun x => by
    simp only [prefixMassSeq]
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext ω
      simp [mem_cylSeq_append_singleton]
    · intro a _ b _ hab
      exact Set.disjoint_left.2 fun ω ha hb =>
        hab ((mem_cylSeq_append_singleton.1 ha).2.symm.trans
          (mem_cylSeq_append_singleton.1 hb).2)
    · intro a _
      exact measurableSet_cylSeq _
  have h0 : ∀ x, 0 ≤ measurePartSeq ν x := measurePartSeq_nonneg hν0
  have hadd := measurePartSeq_additive hν0 hνsup
  set Q : Measure (ℕ → α) := seqMeasureOf (measurePartSeq ν)
  have hQcyl : ∀ x, Q (cylSeq x) = ENNReal.ofReal (measurePartSeq ν x) :=
    seqMeasureOf_cylSeq h0 hadd
  have hQreal : (fun x => Q.real (cylSeq x)) = measurePartSeq ν :=
    funext (seqMeasureOf_real_cylSeq h0 hadd)
  have hle : ENNReal.ofReal c • P ≤ Q := smul_le_of_cylSeq_le ENNReal.ofReal_ne_top fun x => by
    rw [hQcyl, ← ofReal_measureReal (μ := P) (s := cylSeq x), ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (le_measurePartSeq hPadd hdom x)
  have hPQ : P ≪ Q :=
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 hc).ne').trans
      (Measure.absolutelyContinuous_of_le hle)
  have hmerge := ae_mergesAlongSeq_of_absolutelyContinuous hPQ
  rw [hQreal] at hmerge
  filter_upwards [hmerge, ae_tendsto_measurePartSeq_div hν0 hνsup hc hdom,
    ae_forall_prefixMassSeq_pos P] with ω hω hfrac hpos ε hε
  have hfrac' : Tendsto (fun n => 2 * (1 - measurePartSeq ν (seqTake ω n) / ν (seqTake ω n)))
      atTop (𝓝 0) := by
    simpa using (hfrac.const_sub 1).const_mul 2
  filter_upwards [hω (ε / 2) (half_pos hε), hfrac'.eventually (ge_mem_nhds (half_pos hε))]
    with n hn₁ hn₂ k
  have hpos' : 0 < measurePartSeq ν (seqTake ω n) :=
    (mul_pos hc (hpos n)).trans_le (le_measurePartSeq hPadd hdom _)
  have hν' : 0 < ν (seqTake ω n) := hpos'.trans_le (measurePartSeq_le hν0 _)
  have h := blockDistSeq_le_add (μ := prefixMassSeq P) hadd h0 (measurePartSeq_le hν0) hνsup
    hpos' k
  have he : (ν (seqTake ω n) - measurePartSeq ν (seqTake ω n)) / ν (seqTake ω n) =
      1 - measurePartSeq ν (seqTake ω n) / ν (seqTake ω n) := by
    field_simp
  rw [he] at h
  have h' : blockDistSeq (measurePartSeq ν) (prefixMassSeq P) (seqTake ω n) k ≤ ε / 2 := hn₁ k
  linarith

/-- Universe-polymorphic uniform `k`-step merging along `seqMeasureOf μ`. -/
theorem ae_mergesAlong_seq_of_additive [Nonempty α] {μ ν : List α → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμadd : ∀ x, ∑ a : α, μ (x ++ [a]) = μ x)
    (hν0 : ∀ x, 0 ≤ ν x) (hνsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq ν μ ω := by
  have hpref : prefixMassSeq (seqMeasureOf μ) = μ :=
    funext (seqMeasureOf_real_cylSeq hμ0 hμadd)
  have h := ae_mergesAlongSeq_of_dominates (P := seqMeasureOf μ) hν0 hνsup hc fun x => by
    rw [hpref]
    exact hdom x
  rwa [hpref] at h

/-- Universe-polymorphic horizon-renormalised uniform `k`-step merging along `seqMeasureOf μ`. -/
theorem ae_normMergesAlong_seq_of_additive [Nonempty α] {μ ν : List α → ℝ}
    (hμ0 : ∀ x, 0 ≤ μ x) (hμadd : ∀ x, ∑ a : α, μ (x ++ [a]) = μ x)
    (hν0 : ∀ x, 0 ≤ ν x) (hνsup : ∀ x, ∑ a : α, ν (x ++ [a]) ≤ ν x)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    ∀ᵐ ω ∂seqMeasureOf μ, NormMergesAlongSeq ν μ ω := by
  have hpref : prefixMassSeq (seqMeasureOf μ) = μ :=
    funext (seqMeasureOf_real_cylSeq hμ0 hμadd)
  have hdomP : ∀ x, c * prefixMassSeq (seqMeasureOf μ) x ≤ ν x := fun x => by
    rw [hpref]; exact hdom x
  filter_upwards [ae_mergesAlong_seq_of_additive hμ0 hμadd hν0 hνsup hc hdom,
    ae_eventually_sum_condWordSeq_ge hν0 hνsup hc hdomP,
    ae_forall_prefixMassSeq_pos (seqMeasureOf μ)] with ω hmerge hsum hpos ε hε
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  filter_upwards [hmerge (ε / 2) (half_pos hε), hsum δ hδ] with n hn₁ hn₂ k
  set x := seqTake ω n
  have hνx : 0 < ν x := (mul_pos hc (hpos n)).trans_le (hdomP x)
  set S := ∑ y ∈ seqWords α k, condWordSeq ν x y
  have hS_le : S ≤ 1 := sum_condWordSeq_le_one hν0 hνsup x k
  have hS_ge : 1 - δ ≤ S := hn₂ k
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hS_pos : 0 < S := by linarith
  have hZ_eq : ∑ z ∈ seqWords α k, ν (x ++ z) = S * ν x := by
    simp only [S, condWordSeq]
    rw [← Finset.sum_div, div_mul_cancel₀ _ hνx.ne']
  have hZ_pos : 0 < ∑ z ∈ seqWords α k, ν (x ++ z) := by
    rw [hZ_eq]; exact mul_pos hS_pos hνx
  have hnorm_sum : ∑ y ∈ seqWords α k, normCondWordSeq ν x y = 1 := by
    have hcongr : ∀ y ∈ seqWords α k,
        normCondWordSeq ν x y = ν (x ++ y) / ∑ z ∈ seqWords α k, ν (x ++ z) := by
      intro y hy
      rw [normCondWordSeq, mem_seqWords.1 hy]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, div_self hZ_pos.ne']
  have hgap : ∑ y ∈ seqWords α k, |normCondWordSeq ν x y - condWordSeq ν x y| = 1 - S := by
    have hterm : ∀ y ∈ seqWords α k,
        |normCondWordSeq ν x y - condWordSeq ν x y| = normCondWordSeq ν x y * (1 - S) := by
      intro y hy
      have hlen := mem_seqWords.1 hy
      have hrel : condWordSeq ν x y = normCondWordSeq ν x y * S := by
        rw [normCondWordSeq, hlen, hZ_eq, condWordSeq]
        field_simp [hS_pos.ne', hνx.ne']
      have hnn : 0 ≤ normCondWordSeq ν x y := by
        rw [normCondWordSeq, hlen]
        exact div_nonneg (hν0 _) hZ_pos.le
      rw [hrel, show normCondWordSeq ν x y - normCondWordSeq ν x y * S =
          normCondWordSeq ν x y * (1 - S) by ring,
        abs_of_nonneg (mul_nonneg hnn (sub_nonneg.2 hS_le))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hnorm_sum, one_mul]
  have htri : normBlockDistSeq ν μ x k ≤
      (∑ y ∈ seqWords α k, |normCondWordSeq ν x y - condWordSeq ν x y|) +
        blockDistSeq ν μ x k := by
    rw [normBlockDistSeq, blockDistSeq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
  have hbm : blockDistSeq ν μ x k ≤ ε / 2 := hn₁ k
  linarith

end DominatedAlpha

/-! ### Specialisation to `IsSeqMeasure` / `IsSeqSemimeasure`, Solomonoff normalisation, and `L²` summability -/

section SeqTheorems

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- **Uniform `k`-step sequence-semimeasure merging on `ℕ → α`.** For any finite nonempty alphabet
`α`, any sequence measure `μ` (`IsSeqMeasure μ`), and any sequence semimeasure `ν`
(`IsSeqSemimeasure ν`) dominating `c * μ` with `0 < c`, along `seqMeasureOf μ`-almost every
`ω : ℕ → α`, the `k`-step predictions of `ν` merge with `μ` uniformly over all horizons `k : ℕ`. -/
theorem ae_mergesAlong_seq {μ ν : List α → ℝ} (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq ν μ ω :=
  ae_mergesAlong_seq_of_additive hμ.nonneg hμ.additive hν.nonneg hν.superadditive hc hdom

/-- **Uniform `k`-step horizon-renormalised merging on `ℕ → α`.** Under the same hypotheses as
`ae_mergesAlong_seq`, the horizon-renormalised `k`-step predictions `normCondWordSeq ν` also merge
with `μ` uniformly over all horizons `k : ℕ`. -/
theorem ae_normMergesAlong_seq {μ ν : List α → ℝ} (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    ∀ᵐ ω ∂seqMeasureOf μ, NormMergesAlongSeq ν μ ω :=
  ae_normMergesAlong_seq_of_additive hμ.nonneg hμ.additive hν.nonneg hν.superadditive hc hdom

/-- One-step transition probability of the Solomonoff normalisation of `ν : List α → ℝ` (with a
uniform fallback when `∑ b, ν (x ++ [b]) = 0`, so the normalised kernel always sums to `1`). -/
noncomputable def solomonoffStep {β : Type*} [Fintype β]
    (ν : List β → ℝ) (x : List β) (a : β) : ℝ :=
  if ∑ b : β, ν (x ++ [b]) = 0 then (Fintype.card β : ℝ)⁻¹
  else ν (x ++ [a]) / ∑ b : β, ν (x ++ [b])

private noncomputable def solomonoffNormRev {β : Type*} [Fintype β]
    (ν : List β → ℝ) : List β → ℝ
  | [] => 1
  | a :: r => solomonoffNormRev ν r * solomonoffStep ν r.reverse a

/-- Step-by-step **Solomonoff normalisation** of a real-valued sequence semimeasure `ν`:
`solomonoffNormSeq ν [] = 1` and
`solomonoffNormSeq ν (x ++ [a]) = solomonoffNormSeq ν x * solomonoffStep ν x a`. -/
noncomputable def solomonoffNormSeq {β : Type*} [Fintype β]
    (ν : List β → ℝ) (x : List β) : ℝ :=
  solomonoffNormRev ν x.reverse

@[simp] theorem solomonoffNormSeq_nil {β : Type*} [Fintype β] (ν : List β → ℝ) :
    solomonoffNormSeq ν [] = 1 := rfl

theorem solomonoffNormSeq_append_singleton {β : Type*} [Fintype β]
    (ν : List β → ℝ) (x : List β) (a : β) :
    solomonoffNormSeq ν (x ++ [a]) = solomonoffNormSeq ν x * solomonoffStep ν x a := by
  simp only [solomonoffNormSeq, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, solomonoffNormRev, List.reverse_reverse]

omit [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem isSeqMeasure_solomonoffNormSeq {ν : List α → ℝ} (hν0 : ∀ x, 0 ≤ ν x) :
    IsSeqMeasure (solomonoffNormSeq ν) where
  nonneg x := by
    induction x using List.reverseRecOn with
    | nil => simp
    | append_singleton x a ih =>
      rw [solomonoffNormSeq_append_singleton]
      refine mul_nonneg ih ?_
      unfold solomonoffStep
      split_ifs with h0
      · positivity
      · exact div_nonneg (hν0 _) (Finset.sum_nonneg fun _ _ => hν0 _)
  nil := rfl
  additive x := by
    simp only [solomonoffNormSeq_append_singleton, ← Finset.mul_sum]
    suffices ∑ a : α, solomonoffStep ν x a = 1 by rw [this, mul_one]
    unfold solomonoffStep
    split_ifs with h0
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      exact mul_inv_cancel₀ hcard
    · rw [← Finset.sum_div, div_self h0]

omit [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem le_solomonoffNormSeq {ν : List α → ℝ} (hν : IsSeqSemimeasure ν) (x : List α) :
    ν x ≤ solomonoffNormSeq ν x := by
  induction x using List.reverseRecOn with
  | nil => simpa using hν.nil_le
  | append_singleton x a ih =>
    rw [solomonoffNormSeq_append_singleton]
    unfold solomonoffStep
    split_ifs with h0
    · have ha0 : ν (x ++ [a]) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hν.nonneg _).1 h0 a (Finset.mem_univ a)
      rw [ha0]
      exact mul_nonneg ((isSeqMeasure_solomonoffNormSeq hν.nonneg).nonneg x) (by positivity)
    · have hS_pos : 0 < ∑ b : α, ν (x ++ [b]) :=
        (Finset.sum_nonneg fun _ _ => hν.nonneg _).lt_of_ne' h0
      have hS_le : ∑ b : α, ν (x ++ [b]) ≤ solomonoffNormSeq ν x :=
        (hν.superadditive x).trans ih
      calc ν (x ++ [a])
          = (∑ b : α, ν (x ++ [b])) * (ν (x ++ [a]) / ∑ b : α, ν (x ++ [b])) := by
            rw [mul_div_cancel₀ _ hS_pos.ne']
        _ ≤ solomonoffNormSeq ν x * (ν (x ++ [a]) / ∑ b : α, ν (x ++ [b])) :=
            mul_le_mul_of_nonneg_right hS_le (div_nonneg (hν.nonneg _) hS_pos.le)

/-- **Merging of the Solomonoff normalisation on `ℕ → α`.** If a sequence semimeasure `ν` dominates
`c * μ` (`0 < c`) for a sequence measure `μ`, then its Solomonoff normalisation
`solomonoffNormSeq ν` merges with `μ` both uniformly over all `k`-step horizons and in full
conditional total variation along `seqMeasureOf μ`-almost every `ω : ℕ → α`. -/
theorem ae_mergesAlong_solomonoffNormSeq {μ ν : List α → ℝ}
    (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    ∀ᵐ ω ∂seqMeasureOf μ,
      MergesAlongSeq (solomonoffNormSeq ν) μ ω ∧
        Tendsto (fun n => condVariationSeq (seqMeasureOf μ)
          (seqMeasureOf (solomonoffNormSeq ν)) (seqTake ω n)) atTop (𝓝 0) := by
  have hS : IsSeqMeasure (solomonoffNormSeq ν) := isSeqMeasure_solomonoffNormSeq hν.nonneg
  have hdomS : ∀ x, c * μ x ≤ solomonoffNormSeq ν x :=
    fun x => (hdom x).trans (le_solomonoffNormSeq hν x)
  have hle : ENNReal.ofReal c • seqMeasureOf μ ≤ seqMeasureOf (solomonoffNormSeq ν) :=
    smul_le_of_cylSeq_le ENNReal.ofReal_ne_top fun x => by
      rw [hμ.seqMeasureOf_cylSeq x, hS.seqMeasureOf_cylSeq x, ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal (hdomS x)
  have hPQ : seqMeasureOf μ ≪ seqMeasureOf (solomonoffNormSeq ν) :=
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 hc).ne').trans
      (Measure.absolutelyContinuous_of_le hle)
  have hSem : IsSeqSemimeasure (solomonoffNormSeq ν) :=
    ⟨hS.nonneg, hS.nil.le, fun x => (hS.additive x).le⟩
  exact (ae_mergesAlong_seq hμ hSem hc hdomS).and (ae_tendsto_condVariation_alpha hPQ)

/-- **Quantitative almost-sure `L²` summability** from `sum_expectedSqBlockDist_le`: for each fixed
horizon `k : ℕ`, the squared `k`-step `ℓ¹` prediction errors `blockL1Dist μ ν (seqTake ω n) k ^ 2`
are summable over `n` for `seqMeasureOf μ`-almost every `ω : ℕ → α`. -/
theorem ae_summable_sq_blockL1Dist {μ ν : List α → ℝ}
    (hμ : IsSeqMeasure μ) (hν : IsSeqSemimeasure ν)
    {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * μ x ≤ ν x) :
    ∀ᵐ ω ∂seqMeasureOf μ, ∀ k : ℕ, Summable fun n => blockL1Dist μ ν (seqTake ω n) k ^ 2 := by
  rw [ae_all_iff]
  intro k
  set P := seqMeasureOf μ
  set F : ℕ → (ℕ → α) → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (blockL1Dist μ ν (seqTake ω n) k ^ 2)
  have hmeas : ∀ n, Measurable (F n) := fun n =>
    measurable_comp_seqTake (fun x => ENNReal.ofReal (blockL1Dist μ ν x k ^ 2)) n
  have hlin : ∀ n, ∫⁻ ω, F n ω ∂P = ENNReal.ofReal (expectedSqBlockDist μ ν n k) := by
    intro n
    set G : List α → ℝ := fun x => blockL1Dist μ ν x k ^ 2
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_comp_seqTake P G n)
      (ae_of_all _ fun _ => sq_nonneg _), integral_comp_seqTake (Q := P) G n]
    congr 1
    rw [seqWords_eq_words, expectedSqBlockDist]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [P]
    rw [hμ.seqMeasureOf_real_cylSeq x, mul_comm]
  have hnn : ∀ n, 0 ≤ expectedSqBlockDist μ ν n k := fun n =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ.nonneg x) (sq_nonneg _)
  have hint : ∫⁻ ω, ∑' n, F n ω ∂P ≤ ENNReal.ofReal (2 * k * Real.log (1 / c)) := by
    rw [lintegral_tsum fun n => (hmeas n).aemeasurable]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    simp only [hlin]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hnn n]
    exact ENNReal.ofReal_le_ofReal (sum_expectedSqBlockDist_le hμ hν hc hdom N k)
  have hsum_meas : Measurable fun ω => ∑' n, F n ω := by
    simp only [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N => Finset.measurable_fun_sum _ fun n _ => hmeas n
  filter_upwards [ae_lt_top' hsum_meas.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hint)] with ω hω
  refine summable_of_sum_range_le (fun _ => sq_nonneg _) (c := (∑' n, F n ω).toReal) fun N => ?_
  have hle : ∑ n ∈ Finset.range N, F n ω ≤ ∑' n, F n ω := sum_le_tsum (Finset.range N)
  have hfin := ENNReal.toReal_mono hω.ne hle
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hfin

end SeqTheorems

end SOA.Solomonoff

#print axioms SOA.Solomonoff.seqMeasureOf_cylSeq
#print axioms SOA.Solomonoff.seqMeasureOf_real_cylSeq
#print axioms SOA.Solomonoff.IsSeqMeasure.seqMeasureOf_ofFn
#print axioms SOA.Solomonoff.IsSeqMeasure.seqMeasureOf_real_ofFn
#print axioms SOA.Solomonoff.ae_mergesAlong
#print axioms SOA.Solomonoff.ae_mergesAlong_seq
#print axioms SOA.Solomonoff.ae_normMergesAlong_seq
#print axioms SOA.Solomonoff.ae_mergesAlong_solomonoffNormSeq
#print axioms SOA.Solomonoff.ae_summable_sq_blockL1Dist
