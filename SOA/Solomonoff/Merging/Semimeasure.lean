import SOA.Solomonoff.Merging.BlackwellDubins

/-!
# Multi-step predictions of a dominating semimeasure merge with the truth

Let `P` be a probability measure on infinite bit sequences with cylinder function
`μ = prefixMass P`, and let `ν` be a bit semimeasure with `c * μ x ≤ ν x` for all `x` and some
`c > 0`. `SOA.Solomonoff.Muller.AlmostSure` shows that the *one-step* predictions of `ν`
converge to those of `μ` along `P`-almost every sequence. Here the same is proved for
continuations of every length, uniformly in the length:

  `sup_k ∑_{|y| = k} |ν(y | z₁…zₙ) - μ(y | z₁…zₙ)| → 0`  for `P`-almost every `z`

(`ae_mergesAlong`).

## Proof

A semimeasure `ν` splits as `ν = ν' + δ`, where `ν' = measurePart ν` is the largest measure below
`ν` (`ν' x` is the limit of the mass that `ν` still has `k` bits after `x`) and `δ` is the mass
that leaks. A measure dominated by `ν` is dominated by `ν'`.

* `ν'` is the cylinder function of a finite measure `Q` with `P ≪ Q`, so the predictions of `ν'`
  merge with those of `μ` by the Blackwell–Dubins theorem (`ae_tendsto_condVariation`,
  `blockDist_cyl_le`).
* `δ(z₁…zₙ) / μ(z₁…zₙ)` is a nonnegative supermartingale under `P` whose expectation tends to
  `0`, so it tends to `0` almost surely (`ae_tendsto_div_prefixMass`); this bounds the
  difference between the predictions of `ν` and of `ν'` (`blockDist_le_add`).

## Main definitions

* `condWord ν x y = ν (x ++ y) / ν x`: the predicted probability of the continuation `y`.
* `blockDist ν μ x k`: the `ℓ¹` distance between the predictions of `ν` and `μ` for the next `k`
  bits after `x` (twice the total variation distance when both are measures).
* `MergesAlong ν μ z`: `blockDist ν μ (z.take n) k → 0` as `n → ∞`, uniformly in `k`.
* `measurePart ν`: the largest measure below the semimeasure `ν`.

## Main results

* `ae_mergesAlong`: predictions of a dominating semimeasure merge, for all horizons at once.
* `ae_mergesAlong_of_absolutelyContinuous`: the same for two measures with `P ≪ Q`.
* `MergesAlong.tendsto_condWord_sub`: merging gives convergence for each fixed continuation.
* `ae_tendsto_measurePart_div`, `ae_eventually_sum_condWord_ge`: along almost every sequence a
  dominating semimeasure asymptotically leaks no mass, over any horizon.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Multi-step predictions -/

/-- The predicted probability that the word `y` follows `x`. -/
noncomputable def condWord (ν : List Bool → ℝ) (x y : List Bool) : ℝ := ν (x ++ y) / ν x

/-- The `ℓ¹` distance between the predictions of `ν` and of `μ` for the next `k` bits after
`x`. -/
noncomputable def blockDist (ν μ : List Bool → ℝ) (x : List Bool) (k : ℕ) : ℝ :=
  ∑ y ∈ wordsOfLength k, |condWord ν x y - condWord μ x y|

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
    (fun _ _ => abs_nonneg _) (mem_wordsOfLength.2 rfl)

/-- Merging gives convergence of the predicted probability of each fixed continuation. -/
theorem MergesAlong.tendsto_condWord_sub (h : MergesAlong ν μ z) (y : List Bool) :
    Tendsto (fun n => condWord ν (z.take n) y - condWord μ (z.take n) y) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun n hn => ?_
  rw [Real.dist_eq, sub_zero]
  exact ((abs_condWord_sub_le_blockDist ν μ _ y).trans (hn _)).trans_lt (half_lt_self hε)

end Defs

/-! ### Sums over continuations -/

theorem sum_wordsOfLength_zero (f : List Bool → ℝ) : ∑ y ∈ wordsOfLength 0, f y = f [] := by
  simp [wordsOfLength, bitWords]

/-- A superadditive function loses mass along continuations. -/
theorem sum_wordsOfLength_append_le {f : List Bool → ℝ}
    (hf : ∀ x, f (x ++ [false]) + f (x ++ [true]) ≤ f x) (x : List Bool) (k : ℕ) :
    ∑ y ∈ wordsOfLength k, f (x ++ y) ≤ f x := by
  induction k with
  | zero => simp [sum_wordsOfLength_zero]
  | succ k ih =>
    rw [sum_wordsOfLength_succ]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) ih
    rw [← List.append_assoc, ← List.append_assoc]
    exact hf _

/-- An additive function keeps its mass along continuations. -/
theorem sum_wordsOfLength_append_eq {f : List Bool → ℝ}
    (hf : ∀ x, f (x ++ [false]) + f (x ++ [true]) = f x) (x : List Bool) (k : ℕ) :
    ∑ y ∈ wordsOfLength k, f (x ++ y) = f x := by
  induction k with
  | zero => simp [sum_wordsOfLength_zero]
  | succ k ih =>
    rw [sum_wordsOfLength_succ, ← ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact hf _

/-- A sum over words of length `k + 1` is a sum over the first bit and words of length `k`. -/
theorem sum_wordsOfLength_succ_cons (g : List Bool → ℝ) (k : ℕ) :
    ∑ y ∈ wordsOfLength (k + 1), g y =
      ∑ w ∈ wordsOfLength k, (g (false :: w) + g (true :: w)) := by
  induction k generalizing g with
  | zero => simp [sum_wordsOfLength_succ, sum_wordsOfLength_zero]
  | succ k ih =>
    rw [sum_wordsOfLength_succ, ih, sum_wordsOfLength_succ]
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
    (hS : S ⊆ wordsOfLength k) :
    ∑ y ∈ S, P[|cyl x].real (cyl (x ++ y)) = P[|cyl x].real (⋃ y ∈ S, cyl (x ++ y)) := by
  refine (measureReal_biUnion_finset (fun y hy y' hy' hne => ?_)
    (fun y _ => measurableSet_cyl _)).symm
  refine disjoint_cyl_of_length_eq ?_ fun h => hne (List.append_cancel_left h)
  rw [List.length_append, List.length_append, mem_wordsOfLength.1 (hS hy),
    mem_wordsOfLength.1 (hS hy')]

theorem abs_sum_condWord_sub_le (x : List Bool) {k : ℕ} {S : Finset (List Bool)}
    (hS : S ⊆ wordsOfLength k) :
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
  have h₁ : ∑ y ∈ (wordsOfLength k).filter (fun y => 0 ≤ d y), |d y| ≤ condVariation P Q x := by
    rw [Finset.sum_congr rfl fun y hy => abs_of_nonneg (Finset.mem_filter.1 hy).2]
    exact (le_abs_self _).trans (abs_sum_condWord_sub_le P Q x (Finset.filter_subset _ _))
  have h₂ : ∑ y ∈ (wordsOfLength k).filter (fun y => ¬ 0 ≤ d y), |d y| ≤
      condVariation P Q x := by
    rw [Finset.sum_congr rfl fun y hy => abs_of_neg (not_le.1 (Finset.mem_filter.1 hy).2),
      Finset.sum_neg_distrib]
    exact (neg_le_abs _).trans (abs_sum_condWord_sub_le P Q x (Finset.filter_subset _ _))
  have := Finset.sum_filter_add_sum_filter_not (wordsOfLength k) (fun y => 0 ≤ d y)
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
  ⨅ k, ∑ y ∈ wordsOfLength k, ν (x ++ y)

section MeasurePart

variable {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
include hν

theorem IsBitSemimeasure.antitone_sum_append (x : List Bool) :
    Antitone fun k => ∑ y ∈ wordsOfLength k, ν (x ++ y) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [sum_wordsOfLength_succ]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact hν.superadditive _

theorem IsBitSemimeasure.bddBelow_sum_append (x : List Bool) :
    BddBelow (Set.range fun k => ∑ y ∈ wordsOfLength k, ν (x ++ y)) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact Finset.sum_nonneg fun _ _ => hν.nonneg _⟩

theorem IsBitSemimeasure.tendsto_sum_append (x : List Bool) :
    Tendsto (fun k => ∑ y ∈ wordsOfLength k, ν (x ++ y)) atTop (𝓝 (measurePart ν x)) :=
  tendsto_atTop_ciInf (hν.antitone_sum_append x) (hν.bddBelow_sum_append x)

theorem IsBitSemimeasure.measurePart_nonneg (x : List Bool) : 0 ≤ measurePart ν x :=
  le_ciInf fun _ => Finset.sum_nonneg fun _ _ => hν.nonneg _

theorem IsBitSemimeasure.measurePart_le (x : List Bool) : measurePart ν x ≤ ν x := by
  refine (ciInf_le (hν.bddBelow_sum_append x) 0).trans_eq ?_
  rw [sum_wordsOfLength_zero fun y => ν (x ++ y), List.append_nil]

/-- The measure part is additive. -/
theorem IsBitSemimeasure.measurePart_additive (x : List Bool) :
    measurePart ν (x ++ [false]) + measurePart ν (x ++ [true]) = measurePart ν x := by
  refine tendsto_nhds_unique
    ((hν.tendsto_sum_append (x ++ [false])).add (hν.tendsto_sum_append (x ++ [true]))) ?_
  refine ((tendsto_add_atTop_iff_nat 1).2 (hν.tendsto_sum_append x)).congr fun k => ?_
  rw [sum_wordsOfLength_succ_cons, Finset.sum_add_distrib]
  simp only [List.append_assoc, List.singleton_append]

omit hν in
/-- A measure dominated by `ν` is dominated by the measure part of `ν`. -/
theorem le_measurePart {μ : List Bool → ℝ} (hμ : IsBitMeasure μ) {c : ℝ}
    (hdom : ∀ x, c * μ x ≤ ν x) (x : List Bool) : c * μ x ≤ measurePart ν x := by
  refine le_ciInf fun k => ?_
  rw [← sum_wordsOfLength_append_eq hμ.additive x k, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hdom _

/-- The total mass that `ν` leaks below the words of length `n` tends to `0`. -/
theorem IsBitSemimeasure.tendsto_sum_sub_measurePart :
    Tendsto (fun n => ∑ x ∈ wordsOfLength n, (ν x - measurePart ν x)) atTop (𝓝 0) := by
  have h := (hν.tendsto_sum_append []).sub_const (measurePart ν [])
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_sub_distrib]
  have := sum_wordsOfLength_append_eq hν.measurePart_additive [] n
  simp only [List.nil_append] at this ⊢
  rw [this]

end MeasurePart

/-- A semimeasure gives the continuations of `x` by `k` bits total probability at most `1`. -/
theorem IsBitSemimeasure.sum_condWord_le_one {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
    (x : List Bool) (k : ℕ) : ∑ y ∈ wordsOfLength k, condWord ν x y ≤ 1 := by
  simp only [condWord]
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (sum_wordsOfLength_append_le hν.superadditive x k) (hν.nonneg x)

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
    (hlim : Tendsto (fun n => ∑ x ∈ wordsOfLength n, δ x) atTop (𝓝 0)) :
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
    rw [setIntegral_comp_take (Q := P) G (i + 1), sum_wordsOfLength_succ]
    refine Finset.sum_le_sum fun x hx => ?_
    have hl := mem_wordsOfLength.1 hx
    simp only [Set.mem_ofPred_eq, List.take_left' hl]
    by_cases hxS : x ∈ S
    · simpa only [hxS, ↓reduceIte, prefixMass_eq] using hcore x
    · simp only [hxS, ↓reduceIte, add_zero, le_refl]
  -- expectations are bounded by the level sums of `δ`
  have hE : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω) ∂P ≤
      ENNReal.ofReal (∑ x ∈ wordsOfLength n, δ x) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun ω => hG0 _)]
    exact ENNReal.ofReal_le_ofReal ((integral_comp_take (Q := P) G n).trans_le
      (Finset.sum_le_sum fun x _ => div_mul_self_le (h0 x) _))
  have hbdd : ⨆ n, eLpNorm ((-X) n) 1 P < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := δ []))
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_eNorm (hint n).1]
    refine (lintegral_congr fun ω : Tape => Real.eNorm_eq_ofReal (hG0 (ω.take n))).le.trans
      ((hE n).trans (ENNReal.ofReal_le_ofReal ?_))
    simpa using sum_wordsOfLength_append_le hsub [] n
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
  have hsum₁ : ∑ y ∈ wordsOfLength k, (ν (x ++ y) - ν' (x ++ y)) / ν x ≤
      (ν x - ν' x) / ν x := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_wordsOfLength_append_eq hadd]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (sum_wordsOfLength_append_le hsup x k) _) hb.le
  have hsum₂ : ∑ y ∈ wordsOfLength k, ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x) =
      (ν x - ν' x) / ν x := by
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_wordsOfLength_append_eq hadd, div_self hx.ne',
      one_mul]
  calc blockDist ν μ x k
      ≤ ∑ y ∈ wordsOfLength k, (|condWord ν' x y - condWord μ x y| +
          ((ν (x ++ y) - ν' (x ++ y)) / ν x + ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x))) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = blockDist ν' μ x k + (∑ y ∈ wordsOfLength k, (ν (x ++ y) - ν' (x ++ y)) / ν x +
          ∑ y ∈ wordsOfLength k, ν' (x ++ y) / ν' x * ((ν x - ν' x) / ν x)) := by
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
      1 - ε ≤ ∑ y ∈ wordsOfLength k, condWord ν (z.take n) y := by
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

end SOA.Solomonoff
