import SOA.Quantum.PinskerFidelity
import SOA.Solomonoff.Merging.Semimeasure
import SOA.Solomonoff.Rat

set_option autoImplicit false

/-!
# Merging of quantum measurement trajectories

An iterated instrument defines a single POVM on fixed-length words. Its Born
probabilities are the cylinder probabilities of the measurement stream. The
quantum relative entropy therefore controls every finite-prefix divergence.
Summing the KL chain rule bounds the expected squared conditional ℓ¹ errors
by `2 * log 2 * k * quantumRelEntropyReal ρ σ`, for every prediction horizon `k`.

Inclusion of the initial supports gives a single Loewner domination constant
for all cylinders, hence Blackwell–Dubins merging. For a selective instrument
the additive part of its cylinder law describes trajectories surviving forever.
On that measure the normalized predictors merge uniformly over future horizons.

With Gaussian-rational density and Kraus entries the matrix recursion can be
evaluated in exact rational arithmetic. Levin's representation theorem then
gives domination by every universal monotone machine and almost-sure merging
of its predictions with the instrument law.

## Main definitions

* `iterPOVM` pulls finite-word effects back through the Kraus operators.
* `GaussianRat` represents amplitudes with rational real and imaginary parts.

## Main results

* `hasDominatedSupport_iff_exists_loewner` turns support inclusion into cylinder domination.
* `sum_expectedSqBlockDist_quantum_le` bounds cumulative prediction error by input entropy.
* `ae_mergesAlong_solomonoffNorm_universal_quantumInstrument` gives merging of the normalized
  universal predictor, including convergence in conditional total variation.

## References

* A. K. Zvonkin and L. A. Levin, *The complexity of finite objects and the development of the
  concepts of information and randomness by means of the theory of algorithms*,
  Russian Math. Surveys 25 (1970), 83–124. [DOI](https://doi.org/10.1070/RM1970v025n06ABEH001269)
* M. Hutter, *Convergence and loss bounds for Bayesian sequence prediction*,
  IEEE Trans. Inform. Theory 49 (2003), 2061–2067. [arXiv](https://arxiv.org/abs/cs/0301014)
* D. Blackwell and L. Dubins, *Merging of opinions with increasing information*,
  Ann. Math. Statist. 33 (1962), 882–886.
* M. P. Müller, *Law without law: from observer states to physics via algorithmic
  information theory*, Quantum 4 (2020), 301, Appendix A.
-/

namespace SOA.Quantum

open Matrix Finset SOA.Solomonoff MeasureTheory Filter
open scoped Kronecker MatrixOrder ComplexOrder ENNReal _root_.Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [Fintype α] [DecidableEq α]

/-- The least upper bound of the eigenvalues of a density matrix is at most one. -/
private theorem density_le_one (ρ : DensityOp n) : ρ.mat ≤ 1 := by
  rw [← sub_nonneg, ← cfc_const_one ℝ ρ.mat ρ.isHermitian.isSelfAdjoint]
  nth_rw 2 [← cfc_id' ℝ ρ.mat ρ.isHermitian.isSelfAdjoint]
  rw [← cfc_sub ..]
  apply cfc_nonneg
  intro x hx
  obtain ⟨i, rfl⟩ := ρ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
  apply sub_nonneg.mpr
  exact (single_le_sum (fun j _ => ρ.spectralDist.nonneg j) (mem_univ i)).trans_eq
    ρ.spectralDist.sum_eq_one

/-- In finite dimension, inclusion of supports gives a uniform positive
Loewner domination constant, including when the reference is singular. -/
theorem hasDominatedSupport_iff_exists_loewner (ρ σ : DensityOp n) :
    HasDominatedSupport ρ σ ↔ ∃ c : ℝ, 0 < c ∧ (σ.mat - c • ρ.mat).PosSemidef := by
  classical
  rw [hasDominatedSupport_iff_mulVec]
  constructor
  · intro hker
    let f (x : ℝ) : ℝ := if x = 0 then 0 else 1
    let P := cfc f σ.mat
    have hc := σ.mat.finite_real_spectrum.continuousOn (f := f)
    have hP : P.IsHermitian := (cfc_nonneg (a := σ.mat) (f := f)
      fun x _ => by simp [f]; split <;> norm_num).posSemidef.isHermitian
    have hPP : P * P = P := by
      rw [show P = cfc f σ.mat from rfl, ← cfc_mul f f _ hc hc]
      exact cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [f, hx]
    have hsP : σ.mat * P = σ.mat := by
      calc σ.mat * P = cfc (fun x => x * f x) σ.mat := by
              rw [cfc_mul (fun x : ℝ => x) f _ (by fun_prop) hc,
                cfc_id' ℝ _ σ.isHermitian.isSelfAdjoint]
           _ = cfc (fun x : ℝ => x) σ.mat := cfc_congr fun x _ => by
              by_cases hx : x = 0 <;> simp [f, hx]
           _ = _ := cfc_id' ℝ _ σ.isHermitian.isSelfAdjoint
    have hrP : ρ.mat * P = ρ.mat := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      have hz := hker (P *ᵥ v - v) (by rw [mulVec_sub, mulVec_mulVec, hsP, sub_self])
      simpa only [mulVec_sub, mulVec_mulVec, sub_eq_zero] using hz
    have hPr : P * ρ.mat = ρ.mat := by
      simpa only [conjTranspose_mul, hP.eq, ρ.isHermitian.eq] using congrArg conjTranspose hrP
    have hrle : ρ.mat ≤ P := by
      have hh := (sub_nonneg.mpr (density_le_one ρ)).posSemidef.mul_mul_conjTranspose_same P
      rwa [hP.eq, mul_sub, mul_one, hPr, sub_mul, hPP, hrP, ← nonneg_iff_posSemidef,
        sub_nonneg] at hh
    let S := insert (1 : ℝ) ((univ.image σ.isHermitian.eigenvalues).filter (0 < ·))
    have hS : S.Nonempty := ⟨1, mem_insert_self ..⟩
    let c := S.min' hS
    have hpos : 0 < c := by
      have hm := S.min'_mem hS
      rcases mem_insert.mp hm with he | he
      · change 0 < S.min' hS
        rw [he]
        norm_num
      · exact (mem_filter.mp he).2
    refine ⟨c, hpos,
      (sub_nonneg.mpr ((smul_le_smul_of_nonneg_left hrle hpos.le).trans ?_)).posSemidef⟩
    change c • cfc f σ.mat ≤ σ.mat
    rw [← cfc_const_mul c f σ.mat hc]
    conv_rhs => rw [← cfc_id' ℝ σ.mat σ.isHermitian.isSelfAdjoint]
    refine cfc_mono ?_ (continuousOn_const.mul hc) continuous_id.continuousOn
    intro x hx
    obtain ⟨i, rfl⟩ := σ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    by_cases hz : σ.isHermitian.eigenvalues i = 0
    · simp [f, hz]
    · simp only [f, hz, ↓reduceIte, mul_one]
      exact S.min'_le _ <| mem_insert_of_mem <| mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_univ i),
          lt_of_le_of_ne (σ.posSemidef.eigenvalues_nonneg i) (Ne.symm hz)⟩
  · rintro ⟨c, hc, hh⟩ v hv
    apply ρ.posSemidef.dotProduct_mulVec_zero_iff.mp
    have hl := hh.dotProduct_mulVec_nonneg v
    simp only [sub_mulVec, hv, zero_sub, smul_mulVec, dotProduct_neg, dotProduct_smul,
      Complex.real_smul, neg_nonneg] at hl
    exact (mul_eq_zero.mp (le_antisymm hl (mul_nonneg (by exact_mod_cast hc.le)
      (ρ.posSemidef.dotProduct_mulVec_nonneg _)))).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')

/-- Pull back an effect through the completely positive map for a single outcome. -/
noncomputable def SelectiveInstrument.pullEffect (I : SelectiveInstrument n α) (a : α)
    (B : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ j, (I.kraus a j)ᴴ * B * I.kraus a j

omit [DecidableEq α] in
private theorem pullEffect_trace (I : SelectiveInstrument n α) (a : α) (A B : Matrix n n ℂ) :
    (A * I.pullEffect a B).trace = (I.applyMat A a * B).trace := by
  simp only [SelectiveInstrument.pullEffect, SelectiveInstrument.applyMat, Finset.mul_sum,
    Finset.sum_mul, trace_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc (I.kraus a j * A), Matrix.mul_assoc (I.kraus a j),
    Matrix.trace_mul_comm (I.kraus a j)]
  simp only [Matrix.mul_assoc]

/-- The Heisenberg effect of reading an entire word. -/
noncomputable def SelectiveInstrument.wordEffect (I : SelectiveInstrument n α) :
    List α → Matrix n n ℂ
  | [] => 1
  | a :: w => I.pullEffect a (I.wordEffect w)

omit [DecidableEq α] in
@[simp] theorem SelectiveInstrument.wordEffect_nil (I : SelectiveInstrument n α) :
    I.wordEffect [] = 1 := rfl

omit [DecidableEq α] in
@[simp] theorem SelectiveInstrument.wordEffect_cons (I : SelectiveInstrument n α)
    (a : α) (w : List α) : I.wordEffect (a :: w) = I.pullEffect a (I.wordEffect w) := rfl

omit [DecidableEq α] in
private theorem wordEffect_pos (I : SelectiveInstrument n α) (w : List α) :
    (I.wordEffect w).PosSemidef := by
  induction w with
  | nil => exact PosSemidef.one
  | cons a w ih => exact posSemidef_sum univ fun j _ => ih.conjTranspose_mul_mul_same _

omit [DecidableEq α] in
private theorem wordEffect_trace (I : SelectiveInstrument n α) (w : List α) (A : Matrix n n ℂ) :
    (A * I.wordEffect w).trace = (I.applyList A w).trace := by
  induction w generalizing A with
  | nil => simp [SelectiveInstrument.wordEffect]
  | cons a w ih => exact (pullEffect_trace ..).trans (ih _)

/-- The instrument observed for a fixed number of consecutive time steps. -/
noncomputable def iterPOVM (I : QuantumInstrument n α) (N : ℕ) : POVM n (Fin N → α) where
  effect w := I.wordEffect (List.ofFn w)
  posSemidef w := wordEffect_pos _ _
  sum_eq_one := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (N+1) => α)).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        SelectiveInstrument.wordEffect, SelectiveInstrument.pullEffect]
      refine Eq.trans (sum_congr rfl fun a _ => ?_) I.sum_kraus
      rw [sum_comm]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ih, mul_one]

omit [DecidableEq α] in
/-- The Born probability of a word effect equals its Kraus cylinder mass. -/
theorem bornProb_iterPOVM_eq_streamProb (ρ : DensityOp n) (I : QuantumInstrument n α)
    (N : ℕ) (w : Fin N → α) :
    bornProb ρ (iterPOVM I N) w = (streamProb ρ I (List.ofFn w)).toReal := by
  rw [streamProb, ENNReal.toReal_ofReal (streamProbReal_nonneg ..)]
  exact congrArg Complex.re (wordEffect_trace ..)

/-- Distribution of the first `N` outcomes, indexed by finite tuples. -/
noncomputable def streamDist (ρ : DensityOp n) (I : QuantumInstrument n α) (N : ℕ) :
    Bounded.Dist (Fin N → α) :=
  bornDist ρ (iterPOVM I N)

omit [DecidableEq α] in
theorem streamDist_pmf (ρ : DensityOp n) (I : QuantumInstrument n α) (N : ℕ) (w : Fin N → α) :
    (streamDist ρ I N).pmf w = (streamProb ρ I.toSelectiveInstrument (List.ofFn w)).toReal :=
  bornProb_iterPOVM_eq_streamProb ρ I N w

omit [DecidableEq α] in
/-- The KL divergence in bits of any finite readout is bounded by the input relative entropy. -/
theorem klDiv2_streamDist_le (ρ σ : DensityOp n) (h : HasDominatedSupport ρ σ)
    (I : QuantumInstrument n α) (N : ℕ) :
    Bounded.klDiv2 (streamDist ρ I N) (streamDist σ I N).pmf ≤ quantumRelEntropyReal ρ σ :=
  (klDiv2_bornDist_le_quantumRelEntropyReal ρ σ h (iterPOVM I N)).2

omit [DecidableEq α] in
/-- A Loewner lower bound persists through every finite sequence of Kraus updates. -/
theorem streamProbReal_dominates (ρ σ : DensityOp n) (I : SelectiveInstrument n α)
    {c : ℝ} (h : (σ.mat - c • ρ.mat).PosSemidef) (w : List α) :
    c * streamProbReal ρ I w ≤ streamProbReal σ I w := by
  have hh := trace_mul_posSemidef_re_nonneg h (wordEffect_pos I w)
  simp only [sub_mul, smul_mul_assoc, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    wordEffect_trace] at hh
  exact sub_nonneg.mp hh

omit [DecidableEq α] in
/-- Support inclusion implies absolute continuity of the induced infinite-stream measures. -/
theorem absolutelyContinuous_quantumInstrument [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ)
    (I : QuantumInstrument n α) : seqMeasureOf (streamProbReal ρ I.toSelectiveInstrument) ≪
      seqMeasureOf (streamProbReal σ I.toSelectiveInstrument) := by
  obtain ⟨c, hc, h⟩ := (hasDominatedSupport_iff_exists_loewner ρ σ).mp hs
  have hle : ENNReal.ofReal c • seqMeasureOf (streamProbReal ρ I.toSelectiveInstrument) ≤
      seqMeasureOf (streamProbReal σ I.toSelectiveInstrument) :=
    smul_le_of_cylSeq_le ENNReal.ofReal_ne_top fun w => by
      rw [seqMeasureOf_cylSeq (streamProbReal_nonneg ρ _)
          (sum_streamProbReal_append_singleton_eq ρ I),
        seqMeasureOf_cylSeq (streamProbReal_nonneg σ _)
          (sum_streamProbReal_append_singleton_eq σ I),
        ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal (streamProbReal_dominates ρ σ I.toSelectiveInstrument h w)
  exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hc).ne').trans
    (Measure.absolutelyContinuous_of_le hle)

/-- The two conditional trajectory measures converge in total variation almost surely. -/
theorem ae_condVariation_quantumInstrument [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) (I : QuantumInstrument n α) :
    ∀ᵐ ω ∂seqMeasureOf (streamProbReal ρ I.toSelectiveInstrument),
      Tendsto (fun t => condVariationSeq (seqMeasureOf (streamProbReal ρ I.toSelectiveInstrument))
        (seqMeasureOf (streamProbReal σ I.toSelectiveInstrument)) (seqTake ω t)) atTop (𝓝 0) :=
  ae_tendsto_condVariation_alpha (absolutelyContinuous_quantumInstrument ρ σ hs I)

/-- Blackwell–Dubins merging of the two output laws on every finite alphabet. -/
theorem ae_mergesAlong_quantumInstrument [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) (I : QuantumInstrument n α) :
    ∀ᵐ ω ∂seqMeasureOf (streamProbReal ρ I.toSelectiveInstrument),
      MergesAlongSeq (streamProbReal σ I.toSelectiveInstrument)
        (streamProbReal ρ I.toSelectiveInstrument) ω := by
  obtain ⟨c, hc, h⟩ := (hasDominatedSupport_iff_exists_loewner ρ σ).mp hs
  exact ae_mergesAlong_seq_of_additive (streamProbReal_nonneg ρ _)
    (sum_streamProbReal_append_singleton_eq ρ I) (streamProbReal_nonneg σ _)
    (sum_streamProbReal_append_singleton_le σ _)
    hc (streamProbReal_dominates _ _ _ h)

omit [DecidableEq α] in
/-- At each history of positive one-step survival mass, the normalized transition
is the post-selected prediction of the stream death model. -/
theorem solomonoffStep_eq_normPred (ρ : DensityOp n) (I : SelectiveInstrument n α) (w : List α)
    (h : 0 < ∑ a, streamProbReal ρ I (w ++ [a])) (a : α) :
    solomonoffStep (streamProbReal ρ I) w a = (Stream.normPred (streamProb ρ I) w a).toReal := by
  rw [solomonoffStep, ite_eq_right h.ne', Stream.normPred_eq_div (isSemimeasure_streamProb ρ I),
    ENNReal.toReal_div, ENNReal.toReal_sum (fun b _ => (isSemimeasure_streamProb ρ I).ne_top _)]
  simp only [streamProb, ENNReal.toReal_ofReal (streamProbReal_nonneg ..)]

/-- The measure of eternally surviving paths is nonzero exactly when their root mass is
positive. The root cylinder is the whole trajectory space. -/
theorem seqMeasureOf_measurePartSeq_ne_zero_iff [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ρ : DensityOp n) (I : SelectiveInstrument n α) :
    seqMeasureOf (measurePartSeq (streamProbReal ρ I)) ≠ 0 ↔
      0 < measurePartSeq (streamProbReal ρ I) [] := by
  have h := seqMeasureOf_cylSeq (measurePartSeq_nonneg (streamProbReal_nonneg ρ I))
    (measurePartSeq_additive (streamProbReal_nonneg ρ I)
      (sum_streamProbReal_append_singleton_le ρ I)) []
  rw [cylSeq_nil] at h
  rw [← Measure.measure_univ_pos, h, ENNReal.ofReal_pos]

omit [DecidableEq α] in
private theorem normalized_stream_bounds [Nonempty α] (ρ : DensityOp n)
    (I : SelectiveInstrument n α) :
    let μ := streamProbReal ρ I
    let ν := solomonoffNormSeq μ
    (∀ w, μ w ≤ ν w) ∧ ∀ w, ∑ a, ν (w ++ [a]) = ν w := by
  intro μ ν
  have h0 : ∀ w, 0 ≤ μ w := streamProbReal_nonneg ρ I
  have hsup := sum_streamProbReal_append_singleton_le ρ I
  constructor
  · intro w
    induction w using List.reverseRecOn with
    | nil => exact (streamProbReal_nil ..).le
    | append_singleton w a ih =>
      set S := ∑ b, μ (w ++ [b])
      have hs : 0 ≤ S := sum_nonneg fun b _ => h0 _
      have hl : S ≤ ν w := (hsup w).trans ih
      change _ ≤ solomonoffNormSeq μ (w ++ [a])
      rw [solomonoffNormSeq_append_singleton, solomonoffStep]
      by_cases hz : S = 0
      · have ha := (sum_eq_zero_iff_of_nonneg fun b _ => h0 (w ++ [b])).mp hz a (mem_univ a)
        rw [ite_eq_left hz, ha]
        exact mul_nonneg ((h0 w).trans ih) (by positivity)
      · rw [ite_eq_right hz]
        calc μ (w ++ [a]) = S * (μ (w ++ [a]) / S) := (mul_div_cancel₀ _ hz).symm
             _ ≤ _ := mul_le_mul_of_nonneg_right hl (div_nonneg (h0 _) hs)
  · intro w
    change ∑ a, solomonoffNormSeq μ (w ++ [a]) = _
    simp only [solomonoffNormSeq_append_singleton, ← Finset.mul_sum]
    suffices ∑ a, solomonoffStep μ w a = 1 by rw [this, mul_one]
    unfold solomonoffStep
    split_ifs with hz
    · simp [Fintype.card_ne_zero]
    · rw [← Finset.sum_div, div_self hz]

/-- Along trajectories that survive indefinitely, the normalized selective predictor
merges with the law of the surviving trajectories, including when the instrument
has genuine probability loss. The reference measure is nonzero exactly when
`0 < measurePartSeq (streamProbReal ρ I) []`. -/
theorem ae_mergesAlong_surviving_selectiveInstrument [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ)
    (I : SelectiveInstrument n α) :
    let μ := measurePartSeq (streamProbReal ρ I)
    let ν := solomonoffNormSeq (streamProbReal σ I)
    ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq ν μ ω ∧ Tendsto
      (fun t => condVariationSeq (seqMeasureOf μ) (seqMeasureOf ν) (seqTake ω t)) atTop (𝓝 0) := by
  let μ := measurePartSeq (streamProbReal ρ I)
  let ν := solomonoffNormSeq (streamProbReal σ I)
  have hρ := streamProbReal_nonneg ρ I
  obtain ⟨hσ, hadd⟩ := normalized_stream_bounds σ I
  have hν (w) : 0 ≤ ν w := (streamProbReal_nonneg σ I w).trans (hσ w)
  have h0 := measurePartSeq_nonneg hρ
  have ha := measurePartSeq_additive hρ (sum_streamProbReal_append_singleton_le ρ I)
  obtain ⟨c, hc, h⟩ := (hasDominatedSupport_iff_exists_loewner ρ σ).mp hs
  have hdom (w : List α) : c * μ w ≤ ν w := (mul_le_mul_of_nonneg_left
    (measurePartSeq_le hρ w) hc.le).trans ((streamProbReal_dominates ρ σ I h w).trans
      (hσ w))
  have hle : ENNReal.ofReal c • seqMeasureOf μ ≤ seqMeasureOf ν :=
    smul_le_of_cylSeq_le ENNReal.ofReal_ne_top fun w => by
      rw [seqMeasureOf_cylSeq h0 ha, seqMeasureOf_cylSeq hν hadd, ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal (hdom w)
  exact (ae_mergesAlong_seq_of_additive h0 ha hν (fun w => (hadd w).le) hc hdom).and
    (ae_tendsto_condVariation_alpha
      ((Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hc).ne').trans
      (Measure.absolutelyContinuous_of_le hle)))

/-- On surviving paths, the one-step-normalized predictors from the two initial
states also merge with each other, uniformly over the prediction horizon. This law is nonzero
exactly when `0 < measurePartSeq (streamProbReal ρ I) []`. -/
theorem ae_mergesAlong_normalized_selectiveInstrument [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ)
    (I : SelectiveInstrument n α) :
    ∀ᵐ ω ∂seqMeasureOf (measurePartSeq (streamProbReal ρ I)),
      MergesAlongSeq (solomonoffNormSeq (streamProbReal σ I))
        (solomonoffNormSeq (streamProbReal ρ I)) ω := by
  let μ := measurePartSeq (streamProbReal ρ I)
  let P := solomonoffNormSeq (streamProbReal ρ I)
  let Q := solomonoffNormSeq (streamProbReal σ I)
  filter_upwards [ae_mergesAlong_surviving_selectiveInstrument ρ σ hs I,
    ae_mergesAlong_surviving_selectiveInstrument ρ ρ le_rfl I] with ω hσ hρ
  intro ε hε
  filter_upwards [hσ.1 (ε / 2) (half_pos hε), hρ.1 (ε / 2) (half_pos hε)] with t hQ hP
  intro k
  let x := seqTake ω t
  have ht : blockDistSeq Q P x k ≤ blockDistSeq Q μ x k + blockDistSeq P μ x k := by
    unfold blockDistSeq
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    simpa only [abs_sub_comm (condWordSeq P x w) (condWordSeq μ x w)] using
      abs_sub_le (condWordSeq Q x w) (condWordSeq μ x w) (condWordSeq P x w)
  exact ht.trans ((add_le_add (hQ k) (hP k)).trans_eq (add_halves ε))

variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Classical law of the cylinder probabilities of a normalized instrument. -/
theorem isSeqMeasure_streamProbReal (ρ : DensityOp n) (I : QuantumInstrument n α) :
    IsSeqMeasure (streamProbReal ρ I.toSelectiveInstrument) :=
  ⟨streamProbReal_nonneg ρ _, streamProbReal_nil .., sum_streamProbReal_append_singleton_eq ρ I⟩

omit [DecidableEq α] in
/-- Selective cylinder masses form a semimeasure, allowing loss at any step. -/
theorem isSeqSemimeasure_streamProbReal (ρ : DensityOp n) (I : SelectiveInstrument n α) :
    IsSeqSemimeasure (streamProbReal ρ I) :=
  ⟨streamProbReal_nonneg ρ I, (streamProbReal_nil ..).le,
    sum_streamProbReal_append_singleton_le ρ I⟩

/-- If the true state survives every step almost surely, support inclusion suffices
for pathwise merging of the normalized post-selection predictor. -/
theorem ae_mergesAlong_selectiveInstrument [Nonempty α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) (I : SelectiveInstrument n α)
    (hsurv : IsSeqMeasure (streamProbReal ρ I)) :
    ∀ᵐ ω ∂seqMeasureOf (streamProbReal ρ I),
      MergesAlongSeq (solomonoffNormSeq (streamProbReal σ I)) (streamProbReal ρ I) ω ∧
        Tendsto (fun t => condVariationSeq (seqMeasureOf (streamProbReal ρ I))
          (seqMeasureOf (solomonoffNormSeq (streamProbReal σ I))) (seqTake ω t)) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := (hasDominatedSupport_iff_exists_loewner ρ σ).mp hs
  exact ae_mergesAlong_solomonoffNormSeq hsurv (isSeqSemimeasure_streamProbReal ..) hc
    (streamProbReal_dominates _ _ _ h)

private theorem sum_words_ofFn (N : ℕ) (g : List α → ℝ) :
    ∑ w ∈ words α N, g w = ∑ w : Fin N → α, g (List.ofFn w) := by
  symm
  apply sum_nbij List.ofFn
  · intro w _
    simp
  · exact fun _ _ _ _ h => List.ofFn_injective h
  · intro l hl
    have he := mem_words.mp hl
    subst N
    exact ⟨l.get, mem_univ _, List.ofFn_get l⟩
  · intro _ _
    rfl

/-- At each prefix length the divergence in nats is at most the input divergence in bits
times the natural logarithm of two. -/
theorem relEntropy_streamProbReal_le (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ)
    (I : QuantumInstrument n α) (N : ℕ) :
    relEntropy (streamProbReal ρ I.toSelectiveInstrument)
        (streamProbReal σ I.toSelectiveInstrument) N ≤
      Real.log 2 * quantumRelEntropyReal ρ σ := by
  have h := mul_le_mul_of_nonneg_left (klDiv2_streamDist_le ρ σ hs I N)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply le_trans (le_of_eq ?_) h
  rw [relEntropy, sum_words_ofFn, Bounded.klDiv2, Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  change _ = _ * (bornProb _ _ _ * Real.logb _ (bornProb _ _ _ / bornProb _ _ _))
  simp only [bornProb_iterPOVM_eq_streamProb, streamProb,
    ENNReal.toReal_ofReal (streamProbReal_nonneg ..),
    Real.logb]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]

private theorem sum_expectedSqBlockDist_of_entropy_bound {μ ν : List α → ℝ}
    (hm : IsSeqMeasure μ) (hn : IsSeqSemimeasure ν) (hac : ∀ w, 0 < μ w → 0 < ν w)
    {D : ℝ} (hd : ∀ j, relEntropy μ ν j ≤ D) (N k : ℕ) :
    ∑ t ∈ range N, expectedSqBlockDist μ ν t k ≤ 2 * k * D := by
  calc ∑ t ∈ range N, expectedSqBlockDist μ ν t k
      ≤ ∑ t ∈ range N, 2 * expectedBlockKL μ ν t k :=
        sum_le_sum fun t _ => expectedSqBlockDist_le hm hn hac t k
    _ = 2 * ∑ j ∈ range k, (relEntropy μ ν (N+j) - relEntropy μ ν j) := by
      rw [← Finset.mul_sum, sum_expectedBlockKL_eq hm hac]
    _ ≤ 2 * ∑ _j ∈ range k, D :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        (sub_le_self _ (relEntropy_nonneg hm hn hac j)).trans (hd _)) (by norm_num)
    _ = _ := by simp [mul_assoc]

/-- Cumulative expected squared conditional ℓ¹ error over all starting times below `N`,
with prediction horizon `k`. -/
theorem sum_expectedSqBlockDist_quantum_le (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ)
    (I : QuantumInstrument n α) (N k : ℕ) :
    ∑ t ∈ range N, expectedSqBlockDist (streamProbReal ρ I.toSelectiveInstrument)
        (streamProbReal σ I.toSelectiveInstrument) t k ≤
      (2 * Real.log 2) * k * quantumRelEntropyReal ρ σ := by
  have hm := isSeqMeasure_streamProbReal ρ I
  have hn := isSeqSemimeasure_streamProbReal σ I.toSelectiveInstrument
  obtain ⟨c, hc, h⟩ := (hasDominatedSupport_iff_exists_loewner ρ σ).mp hs
  have hac := pos_of_dominates hm hc (streamProbReal_dominates ρ σ I.toSelectiveInstrument h)
  exact (sum_expectedSqBlockDist_of_entropy_bound hm hn hac
    (relEntropy_streamProbReal_le ρ σ hs I) N k).trans_eq (by ring)

/-- Gaussian rationals are coded by the reduced rational real and imaginary coordinates. -/
abbrev GaussianRat := ℚ × ℚ

namespace GaussianRat

/-- Additive embedding of the exact coordinates into the complex plane. -/
noncomputable def value : GaussianRat →+ ℂ where
  toFun z := ⟨z.1, z.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

def times (x y : GaussianRat) : GaussianRat :=
  (x.1*y.1 + -(x.2*y.2), x.1*y.2 + x.2*y.1)

def conjugate (x : GaussianRat) : GaussianRat := (x.1, -x.2)

@[simp] theorem value_times (x y : GaussianRat) : value (times x y) = value x * value y := by
  apply Complex.ext <;> simp [value, times, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

@[simp] theorem value_conjugate (x : GaussianRat) : value (conjugate x) = star (value x) := by
  apply Complex.ext <;> simp [value, conjugate]

theorem computable_times : Computable₂ times := by
  unfold times
  computable_tac [Fraction.computable_mul, Fraction.computable_neg, Fraction.computable_add]

theorem computable_add : Computable₂ ((· + ·) : GaussianRat → GaussianRat → GaussianRat) := by
  change Computable fun p : GaussianRat × GaussianRat => (p.1.1 + p.2.1, p.1.2 + p.2.2)
  computable_tac [Fraction.computable_add]

end GaussianRat

/-- Every entry of the density matrix is Gaussian rational. -/
def IsGaussianRatDensityOp (ρ : DensityOp n) : Prop :=
  ∀ i j, ∃ q : GaussianRat, GaussianRat.value q = ρ.mat i j

/-- Every entry of every Kraus operator is Gaussian rational. -/
def IsGaussianRatInstrument (I : QuantumInstrument n α) : Prop :=
  ∀ a k i j, ∃ q : GaussianRat, GaussianRat.value q = I.kraus a k i j

private theorem computable_sum_fixed {ι β γ : Type*} [Primcodable β] [Primcodable γ]
    [AddCommMonoid γ] (hadd : Computable₂ ((· + ·) : γ → γ → γ)) (s : Finset ι)
    (f : ι → β → γ) (h : ∀ i, Computable (f i)) : Computable fun b => ∑ i ∈ s, f i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Computable.const (0 : γ) : Computable fun _ : β => (0 : γ))
  | insert a s ha ih => simpa [ha] using hadd.comp (h a) ih

private theorem computable_tuple {d : ℕ} {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → Fin d → γ} (h : ∀ i, Computable (fun b => f b i)) : Computable f :=
  (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn h)).of_eq fun _ => by
    funext i
    simp

private theorem computable_foldl_fixed {β γ : Type*} [Primcodable β] [Primcodable γ]
    (step : β → γ → β) (hs : Computable₂ step) (init : β) :
    Computable (fun w : List γ => w.foldl step init) := by
  computable_tac [hs]

section Computation

open GaussianRat SOA.Solomonoff.Tactic

omit [DecidableEq α] in
/-- Exact rational evaluation of all cylinder probabilities by iterated Kraus updates.
The entries need only be rational pointwise since each matrix table is finite. -/
theorem exists_computable_rat_streamProb [Primcodable α] (ρ : DensityOp n)
    (I : QuantumInstrument n α)
    (hρ : IsGaussianRatDensityOp ρ) (hI : IsGaussianRatInstrument I) :
    ∃ q : List α → ℚ, Computable q ∧
        ∀ w, (q w : ℝ) = streamProbReal ρ I.toSelectiveInstrument w := by
  classical
  choose R hR using hρ
  choose K hK using hI
  let d := Fintype.card (n × n)
  let e : n × n ≃ Fin d := Fintype.equivFin _
  let initial (u : Fin d) := R (e.symm u).1 (e.symm u).2
  let read (v : Fin d → GaussianRat) : Matrix n n ℂ := fun i j => value (v (e (i,j)))
  let step (v : Fin d → GaussianRat) (a : α) (u : Fin d) :=
    ∑ k, ∑ j : n, times (∑ i : n, times (K a k (e.symm u).1 i) (v (e (i,j))))
      (conjugate (K a k (e.symm u).2 j))
  have hstep : Computable₂ step := by
    apply computable_tuple
    intro u
    apply computable_sum_fixed GaussianRat.computable_add
    intro k
    apply computable_sum_fixed GaussianRat.computable_add
    intro j
    apply computable_times.comp
    · apply computable_sum_fixed GaussianRat.computable_add
      intro i
      exact computable_times.comp
        ((computable_of_fintype fun a => K a k (e.symm u).1 i).comp Computable.snd)
        (Computable.fin_app.comp Computable.fst (Computable.const _))
    · exact (computable_of_fintype fun a => conjugate (K a k (e.symm u).2 j)).comp Computable.snd
  have hread (v : Fin d → GaussianRat) (a : α) :
      read (step v a) = I.applyMat (read v) a := by
    ext i j
    simp [read, step, SelectiveInstrument.applyMat, Matrix.sum_apply, Matrix.mul_apply,
      map_sum, hK, conjTranspose_apply]
    rfl
  have htraj (w : List α) (v : Fin d → GaussianRat) :
      read (w.foldl step v) = I.applyList (read v) w := by
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => rw [List.foldl_cons, ih, hread, SelectiveInstrument.applyList_cons]
  let tr (v : Fin d → GaussianRat) : ℚ := ∑ i : n, (v (e (i,i))).1
  have htr : Computable tr := computable_sum_fixed Fraction.computable_add univ _
    fun i => Computable.fst.comp (Computable.fin_app.comp Computable.id
      (Computable.const (e (i,i))))
  have hfold : Computable (fun w : List α => w.foldl step initial) :=
    computable_foldl_fixed step hstep initial
  refine ⟨fun w => tr (w.foldl step initial), htr.comp hfold, fun w => ?_⟩
  have hi : read initial = ρ.mat := by ext i j; simp [read, initial, hR]
  have he := congrArg (fun B : Matrix n n ℂ => B.trace.re) (htraj w initial)
  rw [hi] at he
  change (↑(∑ i, (w.foldl step initial (e (i,i))).1) : ℝ) = _
  push_cast
  refine Eq.trans ?_ he
  simp only [Matrix.trace, Complex.re_sum]
  rfl

omit [DecidableEq α] in
/-- Rational cylinders admit constant computable lower approximations. -/
theorem lowerSemicomputable_streamProb [Primcodable α] (ρ : DensityOp n) (I : QuantumInstrument n α)
    (hρ : IsGaussianRatDensityOp ρ) (hI : IsGaussianRatInstrument I) :
    LowerSemicomputable (streamProb ρ I.toSelectiveInstrument) := by
  obtain ⟨q, hq, he⟩ := exists_computable_rat_streamProb ρ I hρ hI
  let f (w : List α) := Fraction.ofRat (q w)
  have hf : Computable f := Fraction.primrec_ofRat.to_comp.comp hq
  let g (w : List α) := ((f w).1, (f w).2.2 + 1)
  have hg : Computable g := by
    exact (Computable.fst.comp hf).pair
      (Computable.succ.comp (Computable.snd.comp (Computable.snd.comp hf)))
  have h : LowerSemicomputable (fun w => ((g w).1 : ℝ≥0∞) / (g w).2) :=
    ⟨fun w _ => g w, hg.comp Computable.fst, fun _ => monotone_const, fun _ => iSup_const.symm⟩
  convert h using 1
  funext w
  have hp : 0 ≤ q w := by
    exact_mod_cast (he w ▸ streamProbReal_nonneg ρ I.toSelectiveInstrument w : 0 ≤ (q w : ℝ))
  have hd := (q w).den_pos
  have hv : (((q w).num.toNat : ℕ) : ℝ) / ((q w).den : ℝ) = (q w : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)]
    exact_mod_cast (q w).num_div_den
  rw [streamProb, ← he, ← hv, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [g, f, Fraction.ofRat, Nat.sub_add_cancel hd]

omit [DecidableEq α] in
/-- Every universal monotone machine dominates the complete rational instrument law. -/
theorem universal_dominates_quantumInstrument [Primcodable α] {U : MonoMachine α}
    (hU : Universal U) (ρ : DensityOp n) (I : QuantumInstrument n α)
    (hρ : IsGaussianRatDensityOp ρ) (hI : IsGaussianRatInstrument I) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, c * streamProbReal ρ I.toSelectiveInstrument w ≤ (M U w).toReal := by
  have hμ := isMeasure_streamProb ρ I
  obtain ⟨T, hT⟩ := exists_monoMachine_M_eq_of_sum_le (lowerSemicomputable_streamProb ρ I hρ hI)
    hμ.nil fun w => (hμ.additive w).le
  obtain ⟨p, hp⟩ := hU T
  refine ⟨(2⁻¹ : ℝ) ^ p.length, by positivity, fun w => ?_⟩
  have h := hp.dominates w
  rw [hT] at h
  have hr := ENNReal.toReal_mono ((M_le_one U w).trans_lt ENNReal.one_lt_top).ne h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, streamProb,
    ENNReal.toReal_ofReal (streamProbReal_nonneg ..)] using hr

/-- Universal Solomonoff predictions merge uniformly over future block lengths along
almost every trajectory of a finite Gaussian-rational quantum instrument. -/
theorem ae_mergesAlong_universal_quantumInstrument [Primcodable α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {U : MonoMachine α} (hU : Universal U)
    (ρ : DensityOp n) (I : QuantumInstrument n α)
    (hρ : IsGaussianRatDensityOp ρ) (hI : IsGaussianRatInstrument I) :
    ∀ᵐ ω ∂seqMeasureOf (streamProbReal ρ I.toSelectiveInstrument),
      MergesAlongSeq (fun w => (M U w).toReal) (streamProbReal ρ I.toSelectiveInstrument) ω := by
  obtain ⟨c, hc, h⟩ := universal_dominates_quantumInstrument hU ρ I hρ hI
  exact ae_mergesAlong_seq (isSeqMeasure_streamProbReal ..) (isSeqSemimeasure_M U) hc h

/-- The step-normalized universal prior merges both on finite blocks and in total variation. -/
theorem ae_mergesAlong_solomonoffNorm_universal_quantumInstrument [Primcodable α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {U : MonoMachine α} (hU : Universal U)
    (ρ : DensityOp n) (I : QuantumInstrument n α)
    (hρ : IsGaussianRatDensityOp ρ) (hI : IsGaussianRatInstrument I) :
    let μ := streamProbReal ρ I.toSelectiveInstrument
    let ν := solomonoffNormSeq fun w => (M U w).toReal
    ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq ν μ ω ∧
      Tendsto (fun t => condVariationSeq (seqMeasureOf μ) (seqMeasureOf ν) (seqTake ω t))
        atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := universal_dominates_quantumInstrument hU ρ I hρ hI
  exact ae_mergesAlong_solomonoffNormSeq (isSeqMeasure_streamProbReal ..)
    (isSeqSemimeasure_M U) hc h

/-- A single universal domination constant controls every finite prediction horizon. -/
theorem sum_expectedSqBlockDist_universal_quantum_le [Primcodable α] {U : MonoMachine α}
    (hU : Universal U) (ρ : DensityOp n) (I : QuantumInstrument n α)
    (hρ : IsGaussianRatDensityOp ρ) (hI : IsGaussianRatInstrument I) :
    let μ := streamProbReal ρ I.toSelectiveInstrument
    ∃ c : ℝ, 0 < c ∧ (∀ w, c * μ w ≤ (M U w).toReal) ∧ ∀ N k,
      ∑ t ∈ range N, expectedSqBlockDist μ (fun w => (M U w).toReal) t k ≤
        2 * k * Real.log c⁻¹ := by
  obtain ⟨c, hc, h⟩ := universal_dominates_quantumInstrument hU ρ I hρ hI
  refine ⟨c, hc, h, fun N k => ?_⟩
  simpa only [one_div] using
    sum_expectedSqBlockDist_le (isSeqMeasure_streamProbReal ρ I) (isSeqSemimeasure_M U) hc h N k

/-- Measuring the output register after a Gaussian-rational unitary preserves
Gaussian rationality of every Lüders Kraus entry. -/
theorem isGaussianRat_ludersInstrument (V : Matrix (n × α) (n × α) ℂ) (hv : V * Vᴴ = 1)
    (hV : ∀ i j, ∃ q : GaussianRat, GaussianRat.value q = V i j) :
    IsGaussianRatInstrument (ludersInstrument V hv) := by
  intro a _ i j
  change ∃ q : GaussianRat, value q = (ludersProj n a * V) i j
  have hd : ludersProj n a = diagonal (fun p => if p.2 = a then 1 else 0) := by
    change diagonal (fun _ : n => (1 : ℂ)) ⊗ₖ diagonal _ = _
    simp only [diagonal_kronecker_diagonal, one_mul, id_eq]
  rw [hd, Matrix.diagonal_mul]
  by_cases h : i.2 = a
  · simpa [h] using hV i j
  · exact ⟨0, by simp [h]⟩

/-- Universal prediction for the finite-register, Gaussian-rational instance of
Müller's repeated unitary evolution and computational-basis output readout. -/
theorem ae_mergesAlong_universal_ludersInstrument [Primcodable α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {U : MonoMachine α} (hU : Universal U)
    (ρ : DensityOp (n × α)) (hρ : IsGaussianRatDensityOp ρ)
    (V : Matrix (n × α) (n × α) ℂ) (hv : V * Vᴴ = 1)
    (hV : ∀ i j, ∃ q : GaussianRat, GaussianRat.value q = V i j) :
    let μ := streamProbReal ρ (ludersInstrument V hv).toSelectiveInstrument
    ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq (fun w => (M U w).toReal) μ ω :=
  ae_mergesAlong_universal_quantumInstrument hU ρ _ hρ (isGaussianRat_ludersInstrument V hv hV)


/-- Conditional total-variation convergence for the normalized universal Lüders predictor. -/
theorem ae_mergesAlong_solomonoffNorm_universal_ludersInstrument [Primcodable α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {U : MonoMachine α} (hU : Universal U)
    (ρ : DensityOp (n × α)) (hρ : IsGaussianRatDensityOp ρ)
    (V : Matrix (n × α) (n × α) ℂ) (hv : V * Vᴴ = 1)
    (hV : ∀ i j, ∃ q : GaussianRat, GaussianRat.value q = V i j) :
    let μ := streamProbReal ρ (ludersInstrument V hv).toSelectiveInstrument
    let ν := solomonoffNormSeq fun w => (M U w).toReal
    ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq ν μ ω ∧
      Tendsto (fun t => condVariationSeq (seqMeasureOf μ) (seqMeasureOf ν) (seqTake ω t))
        atTop (𝓝 0) :=
  ae_mergesAlong_solomonoffNorm_universal_quantumInstrument hU ρ _ hρ
    (isGaussianRat_ludersInstrument V hv hV)

end Computation

section Witnesses

/-- Every computational basis projector has entries in the Gaussian rationals. -/
theorem isGaussianRat_basisState (i : n) : IsGaussianRatDensityOp (DensityOp.basisState i) := by
  intro j k
  rw [DensityOp.basisState_mat_apply]
  split
  · exact ⟨(1, 0), by simp [GaussianRat.value, Complex.ext_iff]⟩
  · exact ⟨0, map_zero _⟩

/-- Equal mixture of the two computational basis states. -/
noncomputable def halfQubit : DensityOp (Fin 2) :=
  DensityOp.mix (p := 1/2) (q := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (DensityOp.basisState 0) (DensityOp.basisState 1)

private noncomputable def qubitDiag (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(x : ℂ), (y : ℂ)]

private theorem halfQubit_mat : halfQubit.mat = qubitDiag (1/2) (1/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [halfQubit, qubitDiag, DensityOp.mix_mat, Matrix.smul_apply, Complex.real_smul]

private theorem basisOne_mat : (DensityOp.basisState (1 : Fin 2)).mat = qubitDiag 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [qubitDiag]

private theorem qubitDiag_trace (x y : ℝ) : (qubitDiag x y).trace.re = x + y := by
  simp [qubitDiag, trace, Fin.sum_univ_two]

private theorem absorbing_apply (x y : ℝ) :
    absorbingQubitInstrument.applyMat (qubitDiag x y) () = qubitDiag x 0 := by
  change (∑ _ : Fin 1, diagonal ![1, 0] * qubitDiag x y * (diagonal ![1, 0])ᴴ) = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitDiag, Matrix.mul_apply, Fin.sum_univ_two]

private theorem absorbing_tail (x : ℝ) (w : List Unit) :
    absorbingQubitInstrument.applyList (qubitDiag x 0) w = qubitDiag x 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    simpa only [SelectiveInstrument.applyList_cons, absorbing_apply] using ih

/-- Half the mixed qubit is lost at the first step. The other half survives forever. -/
theorem absorbingQubit_surviving_mass :
    streamProbReal halfQubit absorbingQubitInstrument [()] = 1/2 ∧
    measurePartSeq (streamProbReal halfQubit absorbingQubitInstrument) [] = 1/2 := by
  let μ := streamProbReal halfQubit absorbingQubitInstrument
  have h (a : Unit) (w : List Unit) : μ (a :: w) = 1/2 := by
    cases a
    simp [μ, streamProbReal, halfQubit_mat, absorbing_apply, absorbing_tail, qubitDiag_trace]
  refine ⟨h () [], ?_⟩
  have he (k : ℕ) : ∑ w ∈ seqWords Unit (k+1), μ ([] ++ w) = 1/2 := by
    rw [sum_seqWords_succ_cons]
    simp only [List.nil_append, Finset.univ_unique, h, sum_const]
    have hu : seqWords Unit k = {List.replicate k ()} := by
      ext w
      simp only [mem_seqWords, mem_singleton]
      exact ⟨fun hw => List.ext_get (by simp [hw]) (fun _ _ _ => Subsingleton.elim ..),
        fun hw => by simp [hw]⟩
    simp [hu]
  have ht := tendsto_sum_seqWords_append (streamProbReal_nonneg halfQubit absorbingQubitInstrument)
    (sum_streamProbReal_append_singleton_le halfQubit absorbingQubitInstrument) []
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 ht)
    (tendsto_const_nhds.congr fun k => (he k).symm)

/-- The absorbing instrument has a nonzero reference measure for surviving-path merging. -/
theorem absorbingQubit_surviving_merges (σ : DensityOp (Fin 2))
    (hs : HasDominatedSupport halfQubit σ) :
    let I := absorbingQubitInstrument
    let μ := measurePartSeq (streamProbReal halfQubit I)
    let ν := solomonoffNormSeq (streamProbReal σ I)
    seqMeasureOf μ ≠ 0 ∧ ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq ν μ ω ∧ Tendsto
      (fun t => condVariationSeq (seqMeasureOf μ) (seqMeasureOf ν) (seqTake ω t)) atTop (𝓝 0) := by
  refine ⟨(seqMeasureOf_measurePartSeq_ne_zero_iff ..).2 ?_,
    ae_mergesAlong_surviving_selectiveInstrument halfQubit σ hs absorbingQubitInstrument⟩
  rw [absorbingQubit_surviving_mass.2]
  norm_num

/-- Diagonal Kraus operators with attenuations `(1/2,1/4)` and `(1/2,0)`. -/
noncomputable def attenuatingQubitInstrument : SelectiveInstrument (Fin 2) Bool where
  krausRank := 1
  kraus a _ := qubitDiag (1/2) (if a then 1/4 else 0)
  posSemidef_defect := by
    have hd : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ∑ a : Bool, ∑ _ : Fin 1, (qubitDiag (1/2) (if a then 1/4 else 0))ᴴ *
          qubitDiag (1/2) (if a then 1/4 else 0) = qubitDiag (1/2) (15/16) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Fintype.sum_bool, qubitDiag, Matrix.mul_apply, Fin.sum_univ_two,
          conjTranspose_apply, Matrix.one_apply, map_ofNat]
    rw [hd]
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.le_def]

private theorem attenuating_apply (x y : ℝ) (a : Bool) :
    attenuatingQubitInstrument.applyMat (qubitDiag x y) a =
      qubitDiag (x / 4) (if a then y / 16 else 0) := by
  change (∑ _ : Fin 1, qubitDiag (1/2) (if a then 1/4 else 0) * qubitDiag x y *
    (qubitDiag (1/2) (if a then 1/4 else 0))ᴴ) = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  ext i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [qubitDiag, Matrix.mul_apply, map_ofNat,
      Fin.sum_univ_two, conjTranspose_apply] <;> ring

private noncomputable def allTrueWeight (w : List Bool) : ℝ :=
  if w = List.replicate w.length true then (1/16 : ℝ)^w.length else 0

private theorem trueWeight_append (w : List Bool) (a : Bool) :
    allTrueWeight (w ++ [a]) = if a then allTrueWeight w / 16 else 0 := by
  unfold allTrueWeight
  simp only [append_singleton_eq_replicate_iff]
  simp only [List.length_append, List.length_singleton, pow_succ]
  cases a
  · simp
  · simp only [and_true, ite_true]
    split <;> ring

private theorem attenuating_word (x y : ℝ) (w : List Bool) :
    attenuatingQubitInstrument.applyList (qubitDiag x y) w =
      qubitDiag (x * (1/4 : ℝ)^w.length) (y * allTrueWeight w) := by
  induction w using List.reverseRecOn with
  | nil => simp [allTrueWeight]
  | append_singleton w a ih =>
    rw [SelectiveInstrument.applyList_append_singleton, ih, attenuating_apply, trueWeight_append]
    simp only [List.length_append, List.length_singleton, pow_succ]
    congr 1
    · ring
    · cases a <;> simp
      ring

private theorem attenuating_basis_law (w : List Bool) :
    streamProbReal (DensityOp.basisState 1) attenuatingQubitInstrument w = allTrueWeight w := by
  simp [streamProbReal, basisOne_mat, attenuating_word, qubitDiag_trace]

private theorem attenuating_mixed_law (w : List Bool) :
    streamProbReal halfQubit attenuatingQubitInstrument w =
      (1/2) * (1/4 : ℝ)^w.length + (1/2) * allTrueWeight w := by
  simp only [streamProbReal, halfQubit_mat, attenuating_word, qubitDiag_trace]

/-- Eternal survival has mass zero for the attenuating instrument started at `|1⟩`. -/
theorem attenuatingQubit_surviving_mass_zero :
    measurePartSeq (streamProbReal (DensityOp.basisState 1) attenuatingQubitInstrument) [] = 0 := by
  have ht := tendsto_sum_seqWords_append
    (streamProbReal_nonneg (DensityOp.basisState 1) attenuatingQubitInstrument)
    (sum_streamProbReal_append_singleton_le (DensityOp.basisState 1) attenuatingQubitInstrument) []
  have he (k : ℕ) : ∑ w ∈ seqWords Bool k, allTrueWeight w = (1/16 : ℝ)^k := by
    rw [sum_eq_single (List.replicate k true)]
    · simp [allTrueWeight]
    · intro w hw hne
      simp [allTrueWeight, mem_seqWords.mp hw, hne]
    · simp
  simp only [List.nil_append, attenuating_basis_law, he] at ht
  exact tendsto_nhds_unique ht (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private theorem normalized_basis_law :
    solomonoffNormSeq allTrueWeight = constSeq true := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp [constSeq]
  | append_singleton w a ih =>
    rw [solomonoffNormSeq_append_singleton, ih, solomonoffStep, Fintype.sum_bool]
    simp only [trueWeight_append, Bool.false_eq_true, ↓reduceIte, add_zero]
    simp only [constSeq, append_singleton_eq_replicate_iff]
    by_cases hw : w = List.replicate w.length true
    · have hp : 0 < allTrueWeight w / 16 := by
        simp only [allTrueWeight, ite_eq_left hw]
        positivity
      cases a <;> simp only [ite_eq_left hw, ite_eq_right hp.ne', Bool.false_eq_true, and_false,
        and_true, ↓reduceIte, one_mul, zero_div, div_self hp.ne']
    · cases a <;> simp only [ite_eq_right hw, zero_mul, Bool.false_eq_true, and_false,
        and_true, ↓reduceIte]

private theorem attenuating_false_prediction (w : List Bool) :
    let μ := streamProbReal halfQubit attenuatingQubitInstrument
    1/4 ≤ condWordSeq (solomonoffNormSeq μ) w [false] := by
  intro μ
  have ha : 0 < (1/4 : ℝ)^w.length := by positivity
  have hb : 0 ≤ allTrueWeight w := by unfold allTrueWeight; split <;> positivity
  have hba : allTrueWeight w ≤ (1/4 : ℝ)^w.length := by
    unfold allTrueWeight
    split
    · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    · exact ha.le
  have hm : 0 < μ w := by rw [show μ w = _ from attenuating_mixed_law w]; linarith
  have hn := hm.trans_le (le_solomonoffNormSeq (isSeqSemimeasure_streamProbReal ..) w)
  rw [condWordSeq, solomonoffNormSeq_append_singleton, mul_div_cancel_left₀ _ hn.ne']
  unfold solomonoffStep
  simp only [Fintype.sum_bool, μ, attenuating_mixed_law, trueWeight_append, List.length_append,
    List.length_singleton, pow_succ, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  split_ifs with h
  · linarith
  · apply (le_div_iff₀ (by positivity)).2
    linarith

/-- Step normalization can change the reference law enough to destroy merging. With the same
diagonal instrument, `|1⟩` predicts only true, while the mixed state's normalized probability
of false stays at least `1/4` at every history. -/
theorem attenuatingQubit_normalized_fails :
    let ρ := DensityOp.basisState (1 : Fin 2)
    let I := attenuatingQubitInstrument
    let P := solomonoffNormSeq (streamProbReal ρ I)
    let Q := solomonoffNormSeq (streamProbReal halfQubit I)
    HasDominatedSupport ρ halfQubit ∧
      (∀ᵐ ω ∂seqMeasureOf P, ¬ MergesAlongSeq Q P ω) ∧
      ¬ (∀ᵐ ω ∂seqMeasureOf P, MergesAlongSeq Q P ω) := by
  intro ρ I P Q
  constructor
  · apply (hasDominatedSupport_iff_exists_loewner ..).2
    refine ⟨1/2, by norm_num, ?_⟩
    change (halfQubit.mat - (1/2 : ℝ) • (DensityOp.basisState 1).mat).PosSemidef
    rw [halfQubit, DensityOp.mix_mat, add_sub_cancel_right]
    exact (DensityOp.basisState (0 : Fin 2)).posSemidef.smul (by norm_num)
  · have he : P = constSeq true := by
      change solomonoffNormSeq
        (streamProbReal (DensityOp.basisState 1) attenuatingQubitInstrument) = _
      rw [funext attenuating_basis_law, normalized_basis_law]
    have hfalse (w : List Bool) : condWordSeq P w [false] = 0 := by
      simp only [condWordSeq, he, constSeq, append_singleton_eq_replicate_iff,
        Bool.false_eq_true, and_false, ite_false, zero_div]
    let _ : IsProbabilityMeasure (seqMeasureOf P) := isProbabilityMeasure_seqMeasureOf (by rfl)
    have hfail (ω : ℕ → Bool) : ¬ MergesAlongSeq Q P ω := by
      intro hω
      obtain ⟨t, ht⟩ := (hω (1/8) (by norm_num)).exists
      let w := seqTake ω t
      have h := (abs_condWordSeq_sub_le_blockDistSeq Q P w [false]).trans (ht 1)
      rw [hfalse, sub_zero] at h
      have hl : 1/4 ≤ condWordSeq Q w [false] := attenuating_false_prediction w
      linarith [le_abs_self (condWordSeq Q w [false])]
    exact ⟨ae_of_all _ hfail, fun hm => hm.exists.elim fun ω hω => hfail ω hω⟩

/-- The rational rotation with columns `(3,4)/5` and `(-4,3)/5` on the output qubit. -/
private def rotationEntry (i j : Bool) : ℚ :=
  if i = j then 3/5 else if i then 4/5 else -4/5

/-- Rotation of a qubit through an angle with cosine `3/5` and sine `4/5`. -/
noncomputable def pythagoreanUnitary : Matrix (Unit × Bool) (Unit × Bool) ℂ :=
  Matrix.of fun i j => (rotationEntry i.2 j.2 : ℂ)

/-- The Pythagorean identity makes the rational rotation unitary. -/
theorem pythagoreanUnitary_mul_adjoint : pythagoreanUnitary * pythagoreanUnitaryᴴ = 1 := by
  ext ⟨_, i⟩ ⟨_, j⟩
  cases i <;> cases j <;>
    norm_num [pythagoreanUnitary, rotationEntry, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.one_apply, conjTranspose_apply, map_ofNat]

/-- Universal prediction merges for repeated readout of the rational qubit rotation. -/
theorem ae_mergesAlong_pythagorean_ludersInstrument {U : MonoMachine Bool} (hU : Universal U) :
    let ρ := DensityOp.basisState ((), false)
    let I := ludersInstrument pythagoreanUnitary pythagoreanUnitary_mul_adjoint
    let μ := streamProbReal ρ I.toSelectiveInstrument
    ∀ᵐ ω ∂seqMeasureOf μ, MergesAlongSeq (fun w => (M U w).toReal) μ ω := by
  apply ae_mergesAlong_universal_ludersInstrument hU _ (isGaussianRat_basisState ((), false))
  intro i j
  exact ⟨(rotationEntry i.2 j.2, 0), by simp [GaussianRat.value, pythagoreanUnitary,
    Complex.ext_iff]⟩

end Witnesses
end SOA.Quantum

#print axioms SOA.Quantum.hasDominatedSupport_iff_exists_loewner
#print axioms SOA.Quantum.absolutelyContinuous_quantumInstrument
#print axioms SOA.Quantum.ae_condVariation_quantumInstrument
#print axioms SOA.Quantum.ae_mergesAlong_quantumInstrument
#print axioms SOA.Quantum.ae_mergesAlong_surviving_selectiveInstrument
#print axioms SOA.Quantum.ae_mergesAlong_normalized_selectiveInstrument
#print axioms SOA.Quantum.bornProb_iterPOVM_eq_streamProb
#print axioms SOA.Quantum.klDiv2_streamDist_le
#print axioms SOA.Quantum.sum_expectedSqBlockDist_quantum_le
#print axioms SOA.Quantum.exists_computable_rat_streamProb
#print axioms SOA.Quantum.lowerSemicomputable_streamProb
#print axioms SOA.Quantum.universal_dominates_quantumInstrument
#print axioms SOA.Quantum.ae_mergesAlong_universal_quantumInstrument
#print axioms SOA.Quantum.ae_mergesAlong_universal_ludersInstrument
#print axioms SOA.Quantum.ae_mergesAlong_selectiveInstrument
#print axioms SOA.Quantum.solomonoffStep_eq_normPred
#print axioms SOA.Quantum.seqMeasureOf_measurePartSeq_ne_zero_iff
#print axioms SOA.Quantum.relEntropy_streamProbReal_le
#print axioms SOA.Quantum.isGaussianRat_ludersInstrument
#print axioms SOA.Quantum.ae_mergesAlong_solomonoffNorm_universal_quantumInstrument
#print axioms SOA.Quantum.ae_mergesAlong_solomonoffNorm_universal_ludersInstrument
#print axioms SOA.Quantum.sum_expectedSqBlockDist_universal_quantum_le
#print axioms SOA.Quantum.isGaussianRat_basisState
#print axioms SOA.Quantum.absorbingQubit_surviving_mass
#print axioms SOA.Quantum.attenuatingQubit_surviving_mass_zero
#print axioms SOA.Quantum.attenuatingQubit_normalized_fails
#print axioms SOA.Quantum.pythagoreanUnitary_mul_adjoint
#print axioms SOA.Quantum.ae_mergesAlong_pythagorean_ludersInstrument
#print axioms SOA.Quantum.absorbingQubit_surviving_merges
