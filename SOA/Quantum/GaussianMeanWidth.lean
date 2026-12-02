import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Euclidean Gaussian Mean Width, Flat Record Rigidity, and Convex-Hull Duplication

Pure Euclidean integral geometry and convex analysis on `EuclideanSpace ℝ (Fin D)`, decoupled from
matrices and multipartite tensors, following §§5.1–5.2 of:

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* (November 24, 2026).

## Main Definitions and Theorems

* `stdGaussian D`: standard isotropic Gaussian measure $\mathcal{N}(0, I_D)$ on
  `EuclideanSpace ℝ (Fin D)`, defined directly as Mathlib's
  `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin D))`.
* `supportFun`, `projWidth`, `meanWidth`: Gaussian mean width
  $W(S) = \sqrt{2\pi}\,\mathbb{E}_{g \sim \mathcal{N}(0, I_D)}[\max_{x \in S}\langle g, x\rangle]$,
  with symmetric projection-width integral (`meanWidth_eq_projWidth_integral`), translation
  invariance (`meanWidth_translate`), positive homogeneity (`meanWidth_smul_nonneg`), singleton
  vanishing (`meanWidth_singleton`), segment exactness (`meanWidth_pair`:
  $W(\{a, b\}) = \|a - b\|$), and **Triangle Half-Perimeter** (`meanWidth_triangle`:
  $W(\{a, b, c\}) = (\|a - b\| + \|b - c\| + \|c - a\|) / 2$), strictly sandwiched between the
  longest edge and the perimeter on any non-collinear triangle (`meanWidth_triangle_strict`).
* `IsFlatRecordCost`: axiomatization of homogeneous translation-invariant shared-record costs on
  $\mathbb{R}^D$ (satisfied by `meanWidth` via `meanWidth_isFlatRecordCost`), proving Minkowski
  segment additivity (`flatRecordCost_add_segment`: $\delta(K + \{0, v\}) = \delta(K) + \|v\|$)
  and triangle half-perimeter rigidity (`flatRecordCost_triangle_eq_half_perim`).
* **Convex-Hull Observer-Duplication Dichotomy (`meanWidth_insert_eq_iff_mem_convexHull`)**:
  appending a redundant classical record copy at site $z$ incurs zero additional mean-width cost
  if and only if $z \in \operatorname{conv}(I)$.
-/

namespace SOA.Quantum

open Finset MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

/-! ## Section 1: Gaussian Mean Width and Triangle Half-Perimeter on Euclidean Space -/

section GaussianMeanWidth

/-- Support function $s_S(u) = \max_{x \in S} \langle u, x\rangle$ of a finite nonempty set
$S \subset \mathbb{R}^D$. -/
noncomputable def supportFun {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (u : EuclideanSpace ℝ (Fin D)) : ℝ :=
  S.sup' hS fun x => ⟪u, x⟫

/-- Directional projection width $w_S(u) = s_S(u) + s_S(-u) = \max_{x \in S}\langle u, x\rangle -
\min_{x \in S}\langle u, x\rangle$. -/
noncomputable def projWidth {D : ℕ} (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (u : EuclideanSpace ℝ (Fin D)) : ℝ :=
  supportFun S hS u + supportFun S hS (-u)

/-- Standard $D$-dimensional isotropic Gaussian measure $\mathcal{N}(0, I_D)$ on
`EuclideanSpace ℝ (Fin D)`. -/
noncomputable abbrev stdGaussian (D : ℕ) : Measure (EuclideanSpace ℝ (Fin D)) :=
  ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin D))

/-- Gaussian mean width $W(S) = \sqrt{2\pi}\,\mathbb{E}_{g \sim \mathcal{N}(0, I_D)}[s_S(g)]$,
normalized so that a Euclidean segment has mean width equal to its length. -/
noncomputable def meanWidth {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, supportFun S hS g ∂(stdGaussian D)

instance isOpenPosMeasure_stdGaussian (D : ℕ) : Measure.IsOpenPosMeasure (stdGaussian D) := by
  have h1 : Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have heq : ((EuclideanSpace.equiv (Fin D) ℝ).symm : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) =
      WithLp.toLp 2 := rfl
  rw [stdGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian, ← heq]
  exact (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.isOpenPosMeasure_map
    (EuclideanSpace.equiv (Fin D) ℝ).symm.surjective

theorem continuous_supportFun {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Continuous (supportFun S hS) :=
  Continuous.finset_sup'_apply hS fun _ _ => continuous_id.inner continuous_const

theorem continuous_projWidth {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Continuous (projWidth S hS) :=
  (continuous_supportFun S hS).add ((continuous_supportFun S hS).comp continuous_neg)

lemma abs_supportFun_le {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (u : EuclideanSpace ℝ (Fin D)) :
    |supportFun S hS u| ≤ (S.sup' hS fun x => ‖x‖) * ‖u‖ := by
  set M := S.sup' hS fun x => ‖x‖
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hS
    have hxM : ‖x₀‖ ≤ M := Finset.le_sup' (fun x => ‖x‖) hx₀
    have h1 : -(M * ‖u‖) ≤ -‖u‖ * ‖x₀‖ := by
      nlinarith [norm_nonneg u]
    have h2 : -‖u‖ * ‖x₀‖ ≤ ⟪u, x₀⟫ := by
      have h := abs_real_inner_le_norm u x₀
      linarith [(abs_le.mp h).1]
    exact h1.trans (h2.trans (Finset.le_sup' (fun x => ⟪u, x⟫) hx₀))
  · unfold supportFun
    rw [Finset.sup'_le_iff]
    intro x hx
    have hxM : ‖x‖ ≤ M := Finset.le_sup' (fun y => ‖y‖) hx
    calc ⟪u, x⟫ ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
      _ ≤ ‖u‖ * M := mul_le_mul_of_nonneg_left hxM (norm_nonneg u)
      _ = M * ‖u‖ := mul_comm _ _

theorem integrable_supportFun {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Integrable (supportFun S hS) (stdGaussian D) := by
  have hid : Integrable (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (stdGaussian D) := ProbabilityTheory.IsGaussian.integrable_id
  have hnorm : Integrable (fun g : EuclideanSpace ℝ (Fin D) =>
      (S.sup' hS fun x => ‖x‖) * ‖g‖) (stdGaussian D) :=
    hid.norm.const_mul _
  refine hnorm.mono' (continuous_supportFun S hS).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_eq_abs]
    exact abs_supportFun_le S hS g

theorem integrable_projWidth {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    Integrable (projWidth S hS) (stdGaussian D) := by
  have hneg_map : (stdGaussian D).map (fun g => -g) = stdGaussian D :=
    ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hneg : Integrable (fun g => supportFun S hS (-g)) (stdGaussian D) := by
    have hi : Integrable (supportFun S hS) ((stdGaussian D).map (fun g => -g)) := by
      rw [hneg_map]; exact integrable_supportFun S hS
    exact hi.comp_measurable measurable_neg
  exact (integrable_supportFun S hS).add hneg

/-- **Symmetric projection-width representation of Gaussian mean width**:
by reflection symmetry $g \mapsto -g$ of $\mathcal{N}(0, I_D)$,
$W(S) = \sqrt{\pi / 2}\,\mathbb{E}[w_S(g)]$. -/
theorem meanWidth_eq_projWidth_integral {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty) :
    meanWidth S hS = Real.sqrt (Real.pi / 2) * ∫ g, projWidth S hS g ∂(stdGaussian D) := by
  have hneg_map : (stdGaussian D).map (fun g => -g) = stdGaussian D :=
    ProbabilityTheory.stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hint_neg : ∫ g, supportFun S hS (-g) ∂(stdGaussian D) =
      ∫ g, supportFun S hS g ∂(stdGaussian D) := by
    have hm := integral_map (μ := stdGaussian D) (φ := fun g => -g)
      measurable_neg.aemeasurable
      (by rw [hneg_map]; exact (integrable_supportFun S hS).aestronglyMeasurable)
    rw [hneg_map] at hm
    exact hm.symm
  have hadd : ∫ g, projWidth S hS g ∂(stdGaussian D) =
      2 * ∫ g, supportFun S hS g ∂(stdGaussian D) := by
    unfold projWidth
    have hneg_int : Integrable (fun g => supportFun S hS (-g)) (stdGaussian D) := by
      have hi : Integrable (supportFun S hS) ((stdGaussian D).map (fun g => -g)) := by
        rw [hneg_map]; exact integrable_supportFun S hS
      exact hi.comp_measurable measurable_neg
    rw [integral_add (integrable_supportFun S hS) hneg_int, hint_neg, two_mul]
  unfold meanWidth
  rw [hadd, ← mul_assoc]
  congr 1
  have hsqrt : Real.sqrt (Real.pi / 2) * 2 = Real.sqrt (2 * Real.pi) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (Real.pi / 2) * 2
        = Real.sqrt (Real.pi / 2) * Real.sqrt 4 := by rw [← h4]
      _ = Real.sqrt (Real.pi / 2 * 4) := (Real.sqrt_mul (by positivity) 4).symm
      _ = Real.sqrt (2 * Real.pi) := by congr 1; ring
  exact hsqrt.symm

/-- Pointwise translation invariance of `projWidth`: shifting all sites by `v` adds `⟪u, v⟫` to
`s_S(u)` and `-⟪u, v⟫` to `s_S(-u)`, leaving `projWidth` unchanged. -/
theorem projWidth_translate {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (v u : EuclideanSpace ℝ (Fin D)) :
    projWidth (S.image (· + v)) (hS.image _) u = projWidth S hS u := by
  have hsup : ∀ w : EuclideanSpace ℝ (Fin D),
      supportFun (S.image (· + v)) (hS.image _) w = supportFun S hS w + ⟪w, v⟫ := by
    intro w
    unfold supportFun
    rw [Finset.sup'_image]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x hx
      dsimp only [Function.comp_def]
      rw [inner_add_right]
      linarith [Finset.le_sup' (fun y => ⟪w, y⟫) hx]
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun y => ⟪w, y⟫)
      rw [hmax, ← inner_add_right]
      exact Finset.le_sup' (f := (fun y => ⟪w, y⟫) ∘ (· + v)) hx₀
  unfold projWidth
  rw [hsup u, hsup (-u), inner_neg_left]
  ring

/-- **Translation invariance of Gaussian mean width**: translating a configuration of sites by any
vector $v \in \mathbb{R}^D$ leaves its mean width unchanged. -/
theorem meanWidth_translate {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    (v : EuclideanSpace ℝ (Fin D)) :
    meanWidth (S.image (· + v)) (hS.image _) = meanWidth S hS := by
  rw [meanWidth_eq_projWidth_integral, meanWidth_eq_projWidth_integral]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => projWidth_translate S hS v g)

/-- **Positive homogeneity of Gaussian mean width**: dilating a configuration by $t \ge 0$ scales
its mean width by $t$. -/
theorem meanWidth_smul_nonneg {D : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) :
    meanWidth (S.image (t • ·)) (hS.image _) = t * meanWidth S hS := by
  have hsup : ∀ g : EuclideanSpace ℝ (Fin D),
      supportFun (S.image (t • ·)) (hS.image _) g = t * supportFun S hS g := by
    intro g
    unfold supportFun
    rw [Finset.sup'_image]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x hx
      dsimp only [Function.comp_def]
      rw [inner_smul_right]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y => ⟪g, y⟫) hx) ht
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun y => ⟪g, y⟫)
      rw [hmax, ← inner_smul_right]
      exact Finset.le_sup' (f := (fun y => ⟪g, y⟫) ∘ (t • ·)) hx₀
  unfold meanWidth
  simp_rw [hsup]
  rw [integral_const_mul]
  ring

/-- **Singleton vanishing**: a single observer site has Gaussian mean width zero. -/
@[simp]
theorem meanWidth_singleton {D : ℕ} (a : EuclideanSpace ℝ (Fin D)) :
    meanWidth {a} (Finset.singleton_nonempty a) = 0 := by
  rw [meanWidth_eq_projWidth_integral]
  have h0 : ∀ g : EuclideanSpace ℝ (Fin D),
      projWidth {a} (Finset.singleton_nonempty a) g = 0 := by
    intro g
    simp [projWidth, supportFun]
  simp_rw [h0]
  rw [integral_zero, mul_zero]

/-! ### Exact Gaussian Absolute Moments, Segment Length, and Triangle Half-Perimeter -/

/-- Exact positive-part moment $\int \max(x, 0)\,d\mathcal{N}(0, 1) = (2\pi)^{-1/2}$ via the
fundamental theorem of calculus $\frac{d}{dx}(-e^{-x^2/2}) = x e^{-x^2/2}$ on $(0, \infty)$. -/
theorem integral_posPart_gaussianReal_zero_one :
    ∫ x : ℝ, max x 0 ∂(ProbabilityTheory.gaussianReal 0 1) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hind : (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x * max x 0) =
      (Set.Ioi (0 : ℝ)).indicator (fun x => (Real.sqrt (2 * Real.pi))⁻¹ *
        (x * Real.exp (-x ^ 2 / 2))) := by
    ext x
    by_cases hx : 0 < x
    · have hxmem : x ∈ Set.Ioi (0 : ℝ) := hx
      rw [Set.indicator_of_mem hxmem, max_eq_left hx.le,
        ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
    · have hxmem : x ∉ Set.Ioi (0 : ℝ) := hx
      have hxle : x ≤ 0 := not_lt.mp hx
      rw [Set.indicator_of_notMem hxmem, max_eq_right hxle, mul_zero]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi, integral_const_mul]
  have hftc : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-x ^ 2 / 2) = 1 := by
    let g : ℝ → ℝ := fun x => -Real.exp (-x ^ 2 / 2)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x * Real.exp (-x ^ 2 / 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x :=
          hasDerivAt_pow 2 x
        exact (hp.neg.div_const (2 : ℝ)).congr_deriv (by norm_num; ring)
      exact h1.exp.neg.congr_deriv (by ring)
    have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x ^ 2 / 2) :=
      fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
    have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by omega)
      have hdiv : Filter.Tendsto (fun x : ℝ => -x ^ 2 / 2) Filter.atTop Filter.atBot := by
        have hneg : Filter.Tendsto (fun x : ℝ => -(x ^ 2)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp hsq
        simpa [neg_div] using hneg.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / 2)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hdiv
      simpa [g] using hexp.neg
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
    simpa [g] using hint
  rw [hftc, mul_one]

/-- Exact absolute Gaussian moment $\int |x|\,d\mathcal{N}(0, 1) = \sqrt{2 / \pi}$. -/
theorem integral_abs_gaussianReal_zero_one :
    ∫ x : ℝ, |x| ∂(ProbabilityTheory.gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  have habs : ∀ x : ℝ, |x| = max x 0 + max (-x) 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · simp [_root_.abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [_root_.abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  have hint_id : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.IsGaussian.integrable_id
  have hint_pos : Integrable (fun x : ℝ => max x 0) (ProbabilityTheory.gaussianReal 0 1) := by
    refine hint_id.norm.mono' (continuous_id.max continuous_const).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, id_eq]
      rcases le_total 0 x with hx | hx
      · simp [max_eq_left hx, _root_.abs_of_nonneg hx]
      · simp [max_eq_right hx]
  have hneg_map : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hint_neg : Integrable (fun x : ℝ => max (-x) 0) (ProbabilityTheory.gaussianReal 0 1) := by
    have hi : Integrable (fun x : ℝ => max x 0)
        ((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => -x)) := by
      rw [hneg_map]; exact hint_pos
    exact hi.comp_measurable measurable_neg
  have heq_neg : ∫ x : ℝ, max (-x) 0 ∂(ProbabilityTheory.gaussianReal 0 1) =
      ∫ x : ℝ, max x 0 ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have hm := integral_map (μ := ProbabilityTheory.gaussianReal 0 1) (φ := fun x : ℝ => -x)
      measurable_neg.aemeasurable
      (by rw [hneg_map]; exact hint_pos.aestronglyMeasurable)
    rw [hneg_map] at hm
    exact hm.symm
  simp_rw [habs]
  rw [integral_add hint_pos hint_neg, heq_neg, ← two_mul, integral_posPart_gaussianReal_zero_one]
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc 2 * (Real.sqrt (2 * Real.pi))⁻¹
      = Real.sqrt 4 * Real.sqrt ((2 * Real.pi)⁻¹) := by rw [← h4, Real.sqrt_inv]
    _ = Real.sqrt (4 * (2 * Real.pi)⁻¹) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (2 / Real.pi) := by congr 1; field_simp; ring

/-- Rotational invariance of the first absolute Gaussian moment: for every $v \in \mathbb{R}^D$,
$\mathbb{E}_{g \sim \mathcal{N}(0, I_D)}[|\langle g, v\rangle|] = \|v\|\sqrt{2/\pi}$. -/
theorem integral_abs_inner_stdGaussian {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    ∫ g, |⟪g, v⟫| ∂(stdGaussian D) = ‖v‖ * Real.sqrt (2 / Real.pi) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin D)) := innerSL ℝ v
  have hL_apply : ∀ g : EuclideanSpace ℝ (Fin D), |⟪g, v⟫| = |L g| := by
    intro g; rw [real_inner_comm]; rfl
  have hL_norm : ‖L‖ = ‖v‖ := innerSL_apply_norm ℝ v
  have hmap : (stdGaussian D).map L =
      (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ => ‖v‖ * x) := by
    rw [ProbabilityTheory.IsGaussian.map_eq_gaussianReal L,
      ProbabilityTheory.integral_strongDual_stdGaussian,
      ProbabilityTheory.variance_dual_stdGaussian, hL_norm,
      ProbabilityTheory.gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp [Real.coe_toNNReal']
  have hint_abs1 : Integrable (fun x : ℝ => |x|) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.IsGaussian.integrable_id (μ := ProbabilityTheory.gaussianReal 0 1)).norm
  have hint_abs_map : Integrable (fun y : ℝ => |y|) ((stdGaussian D).map L) := by
    rw [hmap]
    refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
    have hcongr : ((fun y : ℝ => |y|) ∘ fun x : ℝ => ‖v‖ * x) =
        fun x : ℝ => ‖v‖ * |x| := by
      ext x; simp [abs_mul]
    rw [hcongr]
    exact hint_abs1.const_mul ‖v‖
  simp_rw [hL_apply]
  rw [← integral_map L.continuous.aemeasurable hint_abs_map.aestronglyMeasurable, hmap,
    integral_map (by fun_prop) (by rw [← hmap]; exact hint_abs_map.aestronglyMeasurable)]
  have hscale : ∀ x : ℝ, |‖v‖ * x| = ‖v‖ * |x| := fun x => by
    rw [abs_mul, _root_.abs_of_nonneg (norm_nonneg v)]
  simp_rw [hscale]
  rw [integral_const_mul, integral_abs_gaussianReal_zero_one]

theorem integrable_abs_inner_stdGaussian {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun g => |⟪g, v⟫|) (stdGaussian D) := by
  have hid : Integrable (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (stdGaussian D) := ProbabilityTheory.IsGaussian.integrable_id
  refine (hid.norm.const_mul ‖v‖).mono'
    (continuous_id.inner continuous_const).abs.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_eq_abs, abs_abs, mul_comm]
    exact abs_real_inner_le_norm g v

/-- Exact projection width of a two-site pair: $w_{\{a,b\}}(u) = |\langle u, a - b\rangle|$. -/
theorem projWidth_pair {D : ℕ} (a b u : EuclideanSpace ℝ (Fin D)) :
    projWidth {a, b} (by simp) u = |⟪u, a - b⟫| := by
  have hmax : ∀ p q : ℝ, max p q + max (-p) (-q) = |p - q| := by
    intro p q
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  unfold projWidth supportFun
  simp only [Finset.sup'_insert, Finset.singleton_nonempty, Finset.sup'_singleton,
    inner_neg_left, inner_sub_right]
  exact hmax ⟪u, a⟫ ⟪u, b⟫

/-- **Wire / Segment Exactness (`meanWidth_pair`)**: the Gaussian mean width of a two-site set
$\{a, b\} \subset \mathbb{R}^D$ equals the Euclidean distance $\|a - b\|$. -/
theorem meanWidth_pair {D : ℕ} (a b : EuclideanSpace ℝ (Fin D)) :
    meanWidth {a, b} (by simp) = ‖a - b‖ := by
  rw [meanWidth_eq_projWidth_integral]
  simp_rw [projWidth_pair]
  rw [integral_abs_inner_stdGaussian]
  have hprod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  calc Real.sqrt (Real.pi / 2) * (‖a - b‖ * Real.sqrt (2 / Real.pi))
      = ‖a - b‖ * (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) := by ring
    _ = ‖a - b‖ := by rw [hprod, mul_one]

/-- **Pointwise Triangle Projection Identity**: for any three points $a, b, c \in \mathbb{R}^D$ and
any direction $u$, the projection width of $\{a, b, c\}$ equals half the sum of the absolute edge
projections. -/
theorem projWidth_triangle {D : ℕ} (a b c u : EuclideanSpace ℝ (Fin D)) :
    projWidth {a, b, c} (by simp) u =
      (|⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫|) / 2 := by
  have hreal : ∀ p q r : ℝ,
      max p (max q r) + max (-p) (max (-q) (-r)) = (|p - q| + |q - r| + |r - p|) / 2 := by
    intro p q r
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  unfold projWidth supportFun
  simp only [Finset.sup'_insert, Finset.insert_nonempty, Finset.singleton_nonempty,
    Finset.sup'_singleton, inner_neg_left, inner_sub_right]
  exact hreal ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫

/-- **Triangle Half-Perimeter Theorem (`meanWidth_triangle`, OpenAI §5.2 & Fig. 1)**:
for any three sites $a, b, c \in \mathbb{R}^D$, sharing one common bit across $\{a, b, c\}$ has
Gaussian mean width equal to half the perimeter of the triangle:
$W(\{a, b, c\}) = (\|a - b\| + \|b - c\| + \|c - a\|) / 2$. -/
theorem meanWidth_triangle {D : ℕ} (a b c : EuclideanSpace ℝ (Fin D)) :
    meanWidth {a, b, c} (by simp) = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
  rw [meanWidth_eq_projWidth_integral]
  simp_rw [projWidth_triangle]
  have h1 := integrable_abs_inner_stdGaussian (a - b)
  have h2 := integrable_abs_inner_stdGaussian (b - c)
  have h3 := integrable_abs_inner_stdGaussian (c - a)
  have hint_sum : ∫ g, (|⟪g, a - b⟫| + |⟪g, b - c⟫| + |⟪g, c - a⟫|) ∂(stdGaussian D) =
      (∫ g, |⟪g, a - b⟫| ∂(stdGaussian D)) +
      (∫ g, |⟪g, b - c⟫| ∂(stdGaussian D)) +
      (∫ g, |⟪g, c - a⟫| ∂(stdGaussian D)) := by
    rw [integral_add (f := fun g => |⟪g, a - b⟫| + |⟪g, b - c⟫|) (g := fun g => |⟪g, c - a⟫|)
        (h1.add h2) h3,
      integral_add (f := fun g => |⟪g, a - b⟫|) (g := fun g => |⟪g, b - c⟫|) h1 h2]
  rw [integral_div, hint_sum,
    integral_abs_inner_stdGaussian, integral_abs_inner_stdGaussian,
    integral_abs_inner_stdGaussian]
  have hprod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hp : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [hp, Real.sqrt_one]
  calc Real.sqrt (Real.pi / 2) *
        ((‖a - b‖ * Real.sqrt (2 / Real.pi) + ‖b - c‖ * Real.sqrt (2 / Real.pi) +
          ‖c - a‖ * Real.sqrt (2 / Real.pi)) / 2)
      = ((‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2) *
          (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) := by ring
    _ = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by rw [hprod, mul_one]

private lemma not_sameRay_of_not_collinear {D : ℕ}
    {a b c : EuclideanSpace ℝ (Fin D)}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin D)))) :
    ¬ SameRay ℝ (a - b) (b - c) := by
  intro hsr
  apply hnc
  have hb_mem : b ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin D))) := by simp
  rw [collinear_iff_of_mem hb_mem]
  rcases hsr.exists_eq_smul with ⟨v, r₁, r₂, _, _, _, hab, hbc⟩
  refine ⟨v, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hpa | hpb | hpc
  · rw [hpa]
    refine ⟨r₁, ?_⟩
    rw [vadd_eq_add, ← hab, sub_add_cancel]
  · rw [hpb]
    exact ⟨0, by simp⟩
  · rw [hpc]
    refine ⟨-r₂, ?_⟩
    rw [vadd_eq_add, neg_smul, ← hbc]
    abel

/-- **Strict Separation on Non-Collinear Triangles (OpenAI Fig. 1)**:
on any non-collinear triangle $\{a, b, c\} \subset \mathbb{R}^D$, the shared-record cost
$W(\{a, b, c\})$ is strictly greater than every pairwise wire length and strictly less than the sum
of the three independent edge wires $\|a - b\| + \|b - c\| + \|c - a\|$. -/
theorem meanWidth_triangle_strict {D : ℕ} {a b c : EuclideanSpace ℝ (Fin D)}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin D)))) :
    max (max ‖a - b‖ ‖b - c‖) ‖c - a‖ < meanWidth {a, b, c} (by simp) ∧
      meanWidth {a, b, c} (by simp) < ‖a - b‖ + ‖b - c‖ + ‖c - a‖ := by
  have hnc_bca : ¬ Collinear ℝ ({b, c, a} : Set (EuclideanSpace ℝ (Fin D))) := by
    intro h
    apply hnc
    refine h.subset ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have hnc_cab : ¬ Collinear ℝ ({c, a, b} : Set (EuclideanSpace ℝ (Fin D))) := by
    intro h
    apply hnc
    refine h.subset ?_
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have hlt1 : ‖c - a‖ < ‖a - b‖ + ‖b - c‖ := by
    have h := norm_add_lt_of_not_sameRay (not_sameRay_of_not_collinear hnc)
    rwa [sub_add_sub_cancel, norm_sub_rev] at h
  have hlt2 : ‖a - b‖ < ‖b - c‖ + ‖c - a‖ := by
    have h := norm_add_lt_of_not_sameRay (not_sameRay_of_not_collinear hnc_bca)
    rwa [sub_add_sub_cancel, norm_sub_rev] at h
  have hlt3 : ‖b - c‖ < ‖c - a‖ + ‖a - b‖ := by
    have h := norm_add_lt_of_not_sameRay (not_sameRay_of_not_collinear hnc_cab)
    rwa [sub_add_sub_cancel, norm_sub_rev] at h
  rw [meanWidth_triangle]
  refine ⟨?_, by linarith⟩
  rw [max_lt_iff, max_lt_iff]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end GaussianMeanWidth

/-! ## Section 2: Spectral Flat Rigidity and the Convex-Hull Duplication Dichotomy -/

section FlatRigidityAndConvexHull

/-- Minkowski sum $K + L = \{x + y \mid x \in K,\, y \in L\}$ of finite site sets in
$\mathbb{R}^D$. -/
noncomputable def minkowskiSum {D : ℕ}
    (K L : Finset (EuclideanSpace ℝ (Fin D))) : Finset (EuclideanSpace ℝ (Fin D)) :=
  (K ×ˢ L).image fun p => p.1 + p.2

@[simp]
lemma mem_minkowskiSum {D : ℕ}
    {K L : Finset (EuclideanSpace ℝ (Fin D))} {z : EuclideanSpace ℝ (Fin D)} :
    z ∈ minkowskiSum K L ↔ ∃ x ∈ K, ∃ y ∈ L, x + y = z := by
  simp only [minkowskiSum, Finset.mem_image, Finset.mem_product, Prod.exists]
  tauto

lemma minkowskiSum_nonempty {D : ℕ}
    {K L : Finset (EuclideanSpace ℝ (Fin D))} (hK : K.Nonempty) (hL : L.Nonempty) :
    (minkowskiSum K L).Nonempty :=
  (hK.product hL).image _

lemma minkowskiSum_assoc {D : ℕ}
    (A B C : Finset (EuclideanSpace ℝ (Fin D))) :
    minkowskiSum (minkowskiSum A B) C = minkowskiSum A (minkowskiSum B C) := by
  ext z
  simp only [mem_minkowskiSum]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩

/-- Axiomatization of a homogeneous, translation-invariant spectral shared-record cost $\delta$ on
a Euclidean flat $\mathbb{R}^D$ (capturing Lemma 5.1, Proposition 5.2, and §5.2 of OpenAI 2026). -/
structure IsFlatRecordCost {D : ℕ}
    (δ : ∀ S : Finset (EuclideanSpace ℝ (Fin D)), S.Nonempty → ℝ) : Prop where
  /-- Invariance under common translation $S \mapsto S + v$. -/
  translate_inv : ∀ (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
      (v : EuclideanSpace ℝ (Fin D)),
      δ (S.image (· + v)) (hS.image _) = δ S hS
  /-- Positive homogeneity under dilation $S \mapsto t \cdot S$ for $t \ge 0$. -/
  homog_nonneg : ∀ (S : Finset (EuclideanSpace ℝ (Fin D))) (hS : S.Nonempty)
      {t : ℝ}, 0 ≤ t → δ (S.image (t • ·)) (hS.image _) = t * δ S hS
  /-- Wire exactness: a two-site binary wire costs the Euclidean distance between its endpoints. -/
  pair_eq_norm : ∀ a b : EuclideanSpace ℝ (Fin D), δ {a, b} (by simp) = ‖a - b‖
  /-- Monotonicity under subset inclusion (discarding observer copies cannot increase cost). -/
  mono : ∀ {A B : Finset (EuclideanSpace ℝ (Fin D))} (hA : A.Nonempty) (hB : B.Nonempty),
      A ⊆ B → δ A hA ≤ δ B hB
  /-- Intersecting submodularity (Proposition 5.2): $\delta(A \cup B) + \delta(A \cap B) \le
  \delta(A) + \delta(B)$ whenever $A \cap B \neq \emptyset$. -/
  submodular_inter : ∀ {A B : Finset (EuclideanSpace ℝ (Fin D))}
      (hA : A.Nonempty) (hB : B.Nonempty) (hAB : (A ∩ B).Nonempty),
      δ (A ∪ B) (hA.mono Finset.subset_union_left) + δ (A ∩ B) hAB ≤ δ A hA + δ B hB
  /-- Minkowski subadditivity: $\delta(K + L) \le \delta(K) + \delta(L)$. -/
  minkowski_subadd : ∀ (K L : Finset (EuclideanSpace ℝ (Fin D)))
      (hK : K.Nonempty) (hL : L.Nonempty),
      δ (minkowskiSum K L) (minkowskiSum_nonempty hK hL) ≤ δ K hK + δ L hL
  /-- Triangle half-perimeter upper bound (from progression-free corner restriction). -/
  triangle_le : ∀ a b c : EuclideanSpace ℝ (Fin D),
      δ {a, b, c} (by simp) ≤ (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2

/-- `meanWidth` is monotone under subset inclusion. -/
theorem meanWidth_mono {D : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin D))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hsub : A ⊆ B) :
    meanWidth A hA ≤ meanWidth B hB := by
  unfold meanWidth
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine integral_mono (integrable_supportFun A hA) (integrable_supportFun B hB) fun g => ?_
  exact Finset.sup'_mono (fun x => ⟪g, x⟫) hsub hA

/-- `meanWidth` satisfies intersecting submodularity: $W(A \cup B) + W(A \cap B) \le W(A) + W(B)$
whenever $A \cap B \neq \emptyset$. -/
theorem meanWidth_submodular_inter {D : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin D))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : (A ∩ B).Nonempty) :
    meanWidth (A ∪ B) (hA.mono Finset.subset_union_left) + meanWidth (A ∩ B) hAB ≤
      meanWidth A hA + meanWidth B hB := by
  have hpt : ∀ g : EuclideanSpace ℝ (Fin D),
      supportFun (A ∪ B) (hA.mono Finset.subset_union_left) g + supportFun (A ∩ B) hAB g ≤
        supportFun A hA g + supportFun B hB g := by
    intro g
    obtain ⟨x, hx, hxmax⟩ :=
      Finset.exists_mem_eq_sup' (hA.mono Finset.subset_union_left) (fun z => ⟪g, z⟫)
    obtain ⟨y, hy, hymin⟩ := Finset.exists_mem_eq_sup' hAB (fun z => ⟪g, z⟫)
    obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
    rcases Finset.mem_union.mp hx with hxA | hxB
    · have h1 : supportFun (A ∪ B) (hA.mono Finset.subset_union_left) g ≤ supportFun A hA g := by
        rw [supportFun, hxmax]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hxA
      have h2 : supportFun (A ∩ B) hAB g ≤ supportFun B hB g := by
        rw [supportFun, hymin]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hyB
      linarith
    · have h1 : supportFun (A ∪ B) (hA.mono Finset.subset_union_left) g ≤ supportFun B hB g := by
        rw [supportFun, hxmax]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hxB
      have h2 : supportFun (A ∩ B) hAB g ≤ supportFun A hA g := by
        rw [supportFun, hymin]; exact Finset.le_sup' (fun z => ⟪g, z⟫) hyA
      linarith
  unfold meanWidth
  rw [← mul_add, ← mul_add,
    ← integral_add (integrable_supportFun _ _) (integrable_supportFun _ _),
    ← integral_add (integrable_supportFun _ _) (integrable_supportFun _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact integral_mono
    ((integrable_supportFun _ _).add (integrable_supportFun _ _))
    ((integrable_supportFun _ _).add (integrable_supportFun _ _)) hpt

/-- `meanWidth` is exact-additive under Minkowski addition: $W(K + L) = W(K) + W(L)$. -/
theorem meanWidth_minkowskiSum {D : ℕ}
    (K L : Finset (EuclideanSpace ℝ (Fin D))) (hK : K.Nonempty) (hL : L.Nonempty) :
    meanWidth (minkowskiSum K L) (minkowskiSum_nonempty hK hL) =
      meanWidth K hK + meanWidth L hL := by
  have hsup : ∀ g : EuclideanSpace ℝ (Fin D),
      supportFun (minkowskiSum K L) (minkowskiSum_nonempty hK hL) g =
        supportFun K hK g + supportFun L hL g := by
    intro g
    apply le_antisymm
    · unfold supportFun
      rw [Finset.sup'_le_iff]
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_minkowskiSum.mp hz
      rw [inner_add_right]
      exact add_le_add (Finset.le_sup' (fun u => ⟪g, u⟫) hx)
        (Finset.le_sup' (fun u => ⟪g, u⟫) hy)
    · obtain ⟨x₀, hx₀, hx_eq⟩ := Finset.exists_mem_eq_sup' hK (fun u => ⟪g, u⟫)
      obtain ⟨y₀, hy₀, hy_eq⟩ := Finset.exists_mem_eq_sup' hL (fun u => ⟪g, u⟫)
      have hmem : x₀ + y₀ ∈ minkowskiSum K L := mem_minkowskiSum.mpr ⟨x₀, hx₀, y₀, hy₀, rfl⟩
      unfold supportFun
      rw [hx_eq, hy_eq, ← inner_add_right]
      exact Finset.le_sup' (fun u => ⟪g, u⟫) hmem
  unfold meanWidth
  simp_rw [hsup]
  rw [integral_add (integrable_supportFun K hK) (integrable_supportFun L hL), mul_add]

/-- **Model witness (`meanWidth_isFlatRecordCost`)**: Gaussian mean width satisfies every axiom of
`IsFlatRecordCost` in every dimension $D$. -/
theorem meanWidth_isFlatRecordCost (D : ℕ) :
    IsFlatRecordCost (D := D) (fun S hS => meanWidth S hS) where
  translate_inv := meanWidth_translate
  homog_nonneg _ hS _ ht := meanWidth_smul_nonneg _ hS ht
  pair_eq_norm := meanWidth_pair
  mono hA hB hsub := meanWidth_mono hA hB hsub
  submodular_inter hA hB hAB := meanWidth_submodular_inter hA hB hAB
  minkowski_subadd K L hK hL := (meanWidth_minkowskiSum K L hK hL).le
  triangle_le a b c := (meanWidth_triangle a b c).le

/-- **OpenAI §5.2 Segment Additivity (`flatRecordCost_add_segment`)**:
for any `IsFlatRecordCost` $\delta$, any nonempty finite $K \subset \mathbb{R}^D$, and any vector
$v \in \mathbb{R}^D$, Minkowski addition of the segment $\{0, v\}$ increases $\delta$ by $\|v\|$:
$\delta(K + \{0, v\}) = \delta(K) + \|v\|$. -/
theorem flatRecordCost_add_segment {D : ℕ}
    {δ : ∀ S : Finset (EuclideanSpace ℝ (Fin D)), S.Nonempty → ℝ}
    (hδ : IsFlatRecordCost δ)
    (K : Finset (EuclideanSpace ℝ (Fin D))) (hK : K.Nonempty)
    (v : EuclideanSpace ℝ (Fin D)) :
    δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) = δ K hK + ‖v‖ := by
  have hle : δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) ≤ δ K hK + ‖v‖ := by
    calc δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp))
        ≤ δ K hK + δ {0, v} (by simp) := hδ.minkowski_subadd K {0, v} hK (by simp)
      _ = δ K hK + ‖(0 : EuclideanSpace ℝ (Fin D)) - v‖ := by rw [hδ.pair_eq_norm]
      _ = δ K hK + ‖v‖ := by simp
  apply le_antisymm hle
  let chain : ℕ → Finset (EuclideanSpace ℝ (Fin D)) := fun m =>
    (Finset.range (m + 1)).biUnion fun j => K.image (· + (j : ℝ) • v)
  have hchain_ne : ∀ m : ℕ, (chain m).Nonempty := by
    intro m
    obtain ⟨x₀, hx₀⟩ := hK
    refine ⟨x₀, Finset.mem_biUnion.mpr ⟨0, by simp, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨x₀, hx₀, by simp⟩
  have htele : ∀ m : ℕ,
      δ (chain m) (hchain_ne m) ≤
        δ K hK + (m : ℝ) * (δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) - δ K hK) := by
    intro m
    induction m with
    | zero =>
        have hc0 : chain 0 = K := by
          ext z
          simp [chain]
        have heq : δ (chain 0) (hchain_ne 0) = δ K hK := by
          congr 1
        rw [heq]
        simp
    | succ m ih =>
        let Bm := (minkowskiSum K {0, v}).image (· + (m : ℝ) • v)
        have hBm_ne : Bm.Nonempty := (minkowskiSum_nonempty hK (by simp)).image _
        have hBm_cost : δ Bm hBm_ne =
            δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) :=
          hδ.translate_inv _ _ _
        let Km := K.image (· + (m : ℝ) • v)
        have hKm_ne : Km.Nonempty := hK.image _
        have hKm_cost : δ Km hKm_ne = δ K hK := hδ.translate_inv K hK ((m : ℝ) • v)
        have hKm_sub_chain : Km ⊆ chain m := by
          intro z hz
          exact Finset.mem_biUnion.mpr ⟨m, by simp, hz⟩
        have hKm_sub_Bm : Km ⊆ Bm := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          refine Finset.mem_image.mpr ⟨x + 0, ?_, by simp⟩
          exact mem_minkowskiSum.mpr ⟨x, hx, 0, by simp, rfl⟩
        have hKm_sub_inter : Km ⊆ chain m ∩ Bm :=
          Finset.subset_inter hKm_sub_chain hKm_sub_Bm
        have hinter_ne : (chain m ∩ Bm).Nonempty := hKm_ne.mono hKm_sub_inter
        have hunion_eq : chain m ∪ Bm = chain (m + 1) := by
          ext z
          simp only [Finset.mem_union, chain, Bm, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_image, mem_minkowskiSum]
          constructor
          · rintro (⟨j, hj, x, hx, rfl⟩ | ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩)
            · exact ⟨j, by omega, x, hx, rfl⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with hy0 | hyv
              · rw [hy0]; exact ⟨m, by omega, x, hx, by simp⟩
              · rw [hyv]
                refine ⟨m + 1, by omega, x, hx, ?_⟩
                push_cast
                rw [add_smul, one_smul]
                abel
          · rintro ⟨j, hj, x, hx, rfl⟩
            by_cases hjm : j < m + 1
            · exact Or.inl ⟨j, hjm, x, hx, rfl⟩
            · have hj_eq : j = m + 1 := by omega
              subst hj_eq
              refine Or.inr ⟨x + v, ⟨x, hx, v, by simp, rfl⟩, ?_⟩
              push_cast
              rw [add_smul, one_smul]
              abel
        have hsubmod := hδ.submodular_inter (hchain_ne m) hBm_ne hinter_ne
        have hinter_ge : δ K hK ≤ δ (chain m ∩ Bm) hinter_ne := by
          rw [← hKm_cost]
          exact hδ.mono hKm_ne hinter_ne hKm_sub_inter
        have hunion_cost : δ (chain (m + 1)) (hchain_ne (m + 1)) =
            δ (chain m ∪ Bm) ((hchain_ne m).mono Finset.subset_union_left) := by
          congr 1
          exact hunion_eq.symm
        rw [hunion_cost, Nat.cast_add, Nat.cast_one]
        linarith
  have hlower : ∀ m : ℕ, (m : ℝ) * ‖v‖ ≤ δ (chain m) (hchain_ne m) := by
    intro m
    obtain ⟨x₀, hx₀⟩ := hK
    have hsub : ({x₀, x₀ + (m : ℝ) • v} : Finset (EuclideanSpace ℝ (Fin D))) ⊆ chain m := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz1 | hz2
      · rw [hz1]
        exact Finset.mem_biUnion.mpr ⟨0, by simp, Finset.mem_image.mpr ⟨x₀, hx₀, by simp⟩⟩
      · rw [hz2]
        exact Finset.mem_biUnion.mpr ⟨m, by simp, Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩⟩
    calc (m : ℝ) * ‖v‖
        = ‖(m : ℝ) • v‖ := by rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
      _ = ‖x₀ - (x₀ + (m : ℝ) • v)‖ := by rw [sub_add_cancel_left, norm_neg]
      _ = δ {x₀, x₀ + (m : ℝ) • v} (by simp) := (hδ.pair_eq_norm _ _).symm
      _ ≤ δ (chain m) (hchain_ne m) := hδ.mono (by simp) (hchain_ne m) hsub
  set d := δ (minkowskiSum K {0, v}) (minkowskiSum_nonempty hK (by simp)) - δ K hK
  have harch : ∀ m : ℕ, (m : ℝ) * (‖v‖ - d) ≤ δ K hK := by
    intro m
    linarith [hlower m, htele m]
  by_contra hlt
  push Not at hlt
  have hgap : 0 < ‖v‖ - d := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (δ K hK / (‖v‖ - d))
  have hgt : δ K hK < (m : ℝ) * (‖v‖ - d) := (div_lt_iff₀ hgap).mp hm
  linarith [harch m]

private lemma triangle_plus_neg_eq_three_segments {D : ℕ}
    (a b c : EuclideanSpace ℝ (Fin D)) :
    minkowskiSum {a, b, c} {-a, -b, -c} =
      minkowskiSum (minkowskiSum {0, a - b} {0, b - c}) {0, c - a} := by
  ext z
  simp only [mem_minkowskiSum, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hxa | hxb | hxc, y, hya | hyb | hyc, rfl⟩
    · rw [hxa, hya]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxa, hyb]; exact ⟨a - b, ⟨a - b, Or.inr rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxa, hyc]; exact ⟨a - c, ⟨a - b, Or.inr rfl, b - c, Or.inr rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxb, hya]; exact ⟨b - c, ⟨0, Or.inl rfl, b - c, Or.inr rfl, by abel⟩, c - a, Or.inr rfl, by abel⟩
    · rw [hxb, hyb]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxb, hyc]; exact ⟨b - c, ⟨0, Or.inl rfl, b - c, Or.inr rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
    · rw [hxc, hya]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, c - a, Or.inr rfl, by abel⟩
    · rw [hxc, hyb]; exact ⟨a - b, ⟨a - b, Or.inr rfl, 0, Or.inl rfl, by abel⟩, c - a, Or.inr rfl, by abel⟩
    · rw [hxc, hyc]; exact ⟨0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by abel⟩, 0, Or.inl rfl, by abel⟩
  · rintro ⟨_, ⟨u, hu0 | hu1, v, hv0 | hv1, rfl⟩, w, hw0 | hw1, rfl⟩
    · rw [hu0, hv0, hw0]; exact ⟨a, Or.inl rfl, -a, Or.inl rfl, by abel⟩
    · rw [hu0, hv0, hw1]; exact ⟨c, Or.inr (Or.inr rfl), -a, Or.inl rfl, by abel⟩
    · rw [hu0, hv1, hw0]; exact ⟨b, Or.inr (Or.inl rfl), -c, Or.inr (Or.inr rfl), by abel⟩
    · rw [hu0, hv1, hw1]; exact ⟨b, Or.inr (Or.inl rfl), -a, Or.inl rfl, by abel⟩
    · rw [hu1, hv0, hw0]; exact ⟨a, Or.inl rfl, -b, Or.inr (Or.inl rfl), by abel⟩
    · rw [hu1, hv0, hw1]; exact ⟨c, Or.inr (Or.inr rfl), -b, Or.inr (Or.inl rfl), by abel⟩
    · rw [hu1, hv1, hw0]; exact ⟨a, Or.inl rfl, -c, Or.inr (Or.inr rfl), by abel⟩
    · rw [hu1, hv1, hw1]; exact ⟨a, Or.inl rfl, -a, Or.inl rfl, by abel⟩

/-- **OpenAI §5.2 Triangle Half-Perimeter Rigidity (`flatRecordCost_triangle_eq_half_perim`)**:
every `IsFlatRecordCost` $\delta$ is uniquely forced on triangles to equal half the perimeter:
$\delta(\{a, b, c\}) = (\|a - b\| + \|b - c\| + \|c - a\|) / 2$, proved via the Minkowski
zonogon decomposition $T + (-T) = \{0, a - b\} + \{0, b - c\} + \{0, c - a\}$. -/
theorem flatRecordCost_triangle_eq_half_perim {D : ℕ}
    {δ : ∀ S : Finset (EuclideanSpace ℝ (Fin D)), S.Nonempty → ℝ}
    (hδ : IsFlatRecordCost δ)
    (a b c : EuclideanSpace ℝ (Fin D)) :
    δ {a, b, c} (by simp) = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
  let S₁ : Finset (EuclideanSpace ℝ (Fin D)) := {0, a - b}
  let S₂ : Finset (EuclideanSpace ℝ (Fin D)) := minkowskiSum S₁ {0, b - c}
  let S₃ : Finset (EuclideanSpace ℝ (Fin D)) := minkowskiSum S₂ {0, c - a}
  have hS₁ : δ S₁ (by simp [S₁]) = ‖a - b‖ := by
    change δ {0, a - b} _ = ‖a - b‖
    rw [hδ.pair_eq_norm, zero_sub, norm_neg]
  have hS₂ : δ S₂ (minkowskiSum_nonempty (by simp [S₁]) (by simp)) = ‖a - b‖ + ‖b - c‖ := by
    rw [flatRecordCost_add_segment hδ S₁ (by simp [S₁]) (b - c), hS₁]
  have hS₃ : δ S₃ (minkowskiSum_nonempty (minkowskiSum_nonempty (by simp [S₁]) (by simp))
      (by simp)) = ‖a - b‖ + ‖b - c‖ + ‖c - a‖ := by
    rw [flatRecordCost_add_segment hδ S₂ (minkowskiSum_nonempty (by simp [S₁]) (by simp)) (c - a),
      hS₂]
  have hsum_eq : δ (minkowskiSum {a, b, c} {-a, -b, -c})
      (minkowskiSum_nonempty (by simp) (by simp)) = ‖a - b‖ + ‖b - c‖ + ‖c - a‖ := by
    have heq : minkowskiSum {a, b, c} {-a, -b, -c} = S₃ :=
      triangle_plus_neg_eq_three_segments a b c
    have hcongr : δ (minkowskiSum {a, b, c} {-a, -b, -c})
        (minkowskiSum_nonempty (by simp) (by simp)) =
        δ S₃ (minkowskiSum_nonempty (minkowskiSum_nonempty (by simp [S₁]) (by simp)) (by simp)) := by
      congr 1
    rw [hcongr, hS₃]
  have hsub : δ (minkowskiSum {a, b, c} {-a, -b, -c})
      (minkowskiSum_nonempty (by simp) (by simp)) ≤
      δ {a, b, c} (by simp) + δ {-a, -b, -c} (by simp) :=
    hδ.minkowski_subadd {a, b, c} {-a, -b, -c} (by simp) (by simp)
  have ht1 : δ {a, b, c} (by simp) ≤ (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 :=
    hδ.triangle_le a b c
  have ht2 : δ {-a, -b, -c} (by simp) ≤ (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by
    have h := hδ.triangle_le (-a) (-b) (-c)
    have hn1 : ‖-a - -b‖ = ‖a - b‖ := by rw [show -a - -b = -(a - b) by abel, norm_neg]
    have hn2 : ‖-b - -c‖ = ‖b - c‖ := by rw [show -b - -c = -(b - c) by abel, norm_neg]
    have hn3 : ‖-c - -a‖ = ‖c - a‖ := by rw [show -c - -a = -(c - a) by abel, norm_neg]
    rwa [hn1, hn2, hn3] at h
  linarith

/-! ### The Convex-Hull Shared-Record Duplication Dichotomy -/

/-- Adding a new observer site $z \in \mathbb{R}^D$ never decreases the Gaussian mean width of an
existing nonempty observer set $I$. -/
theorem meanWidth_le_meanWidth_insert {D : ℕ}
    (I : Finset (EuclideanSpace ℝ (Fin D))) (hI : I.Nonempty)
    (z : EuclideanSpace ℝ (Fin D)) :
    meanWidth I hI ≤ meanWidth (insert z I) (Finset.insert_nonempty z I) :=
  meanWidth_mono hI (Finset.insert_nonempty z I) (Finset.subset_insert z I)

/-- **Convex-Hull Observer-Duplication Dichotomy (`meanWidth_insert_eq_iff_mem_convexHull`)**:
for every dimension $D$, every nonempty finite set of observer sites $I \subset \mathbb{R}^D$, and
every candidate new observer site $z \in \mathbb{R}^D$, duplicating a shared classical record onto
$z$ incurs zero additional Gaussian mean-width cost if and only if $z$ lies in the convex hull of
$I$:
$$W(I \cup \{z\}) = W(I) \iff z \in \operatorname{conv}(I).$$ -/
theorem meanWidth_insert_eq_iff_mem_convexHull {D : ℕ}
    (I : Finset (EuclideanSpace ℝ (Fin D))) (hI : I.Nonempty)
    (z : EuclideanSpace ℝ (Fin D)) :
    meanWidth (insert z I) (Finset.insert_nonempty z I) = meanWidth I hI ↔
      z ∈ convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D))) := by
  constructor
  · intro heq
    by_contra hz
    have hconv : Convex ℝ (convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D)))) :=
      convex_convexHull ℝ _
    have hclosed : IsClosed (convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D)))) :=
      (I.finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hI_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hz
    let u₀ : EuclideanSpace ℝ (Fin D) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin D))).symm f
    have hu₀_eval : ∀ x : EuclideanSpace ℝ (Fin D), ⟪u₀, x⟫ = f x :=
      fun _ => InnerProductSpace.toDual_symm_apply
    have hsup_lt : supportFun I hI u₀ < u := by
      unfold supportFun
      rw [Finset.sup'_lt_iff]
      intro x hx
      rw [hu₀_eval]
      exact hI_lt x (subset_convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin D))) hx)
    have hz_gt : u < ⟪u₀, z⟫ := by rwa [hu₀_eval]
    have hins_ge : ⟪u₀, z⟫ ≤ supportFun (insert z I) (Finset.insert_nonempty z I) u₀ :=
      Finset.le_sup' (fun x => ⟪u₀, x⟫) (Finset.mem_insert_self z I)
    let φ : EuclideanSpace ℝ (Fin D) → ℝ :=
      fun g => supportFun (insert z I) (Finset.insert_nonempty z I) g - supportFun I hI g
    have hφ_cont : Continuous φ :=
      (continuous_supportFun _ _).sub (continuous_supportFun _ _)
    have hφ_int : Integrable φ (stdGaussian D) :=
      (integrable_supportFun _ _).sub (integrable_supportFun _ _)
    have hφ_nonneg : 0 ≤ φ := fun g =>
      sub_nonneg.mpr (Finset.sup'_mono (fun x => ⟪g, x⟫) (Finset.subset_insert z I) hI)
    have hφ_pos_u₀ : φ u₀ ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le (hsup_lt.trans hz_gt) hins_ge)).ne'
    have hint_pos : 0 < ∫ g, φ g ∂(stdGaussian D) :=
      integral_pos_of_integrable_nonneg_ne_zero hφ_cont hφ_int hφ_nonneg hφ_pos_u₀
    have hdiff : meanWidth (insert z I) (Finset.insert_nonempty z I) - meanWidth I hI =
        Real.sqrt (2 * Real.pi) * ∫ g, φ g ∂(stdGaussian D) := by
      unfold meanWidth φ
      rw [integral_sub (integrable_supportFun _ _) (integrable_supportFun _ _), mul_sub]
    have hpos_mw : 0 < meanWidth (insert z I) (Finset.insert_nonempty z I) - meanWidth I hI := by
      rw [hdiff]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hint_pos
    linarith
  · intro hz
    have hsup_eq : ∀ g : EuclideanSpace ℝ (Fin D),
        supportFun (insert z I) (Finset.insert_nonempty z I) g = supportFun I hI g := by
      intro g
      let H : Set (EuclideanSpace ℝ (Fin D)) := {x | ⟪g, x⟫ ≤ supportFun I hI g}
      have hH_conv : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        change ⟪g, x⟫ ≤ supportFun I hI g at hx
        change ⟪g, y⟫ ≤ supportFun I hI g at hy
        change ⟪g, a • x + b • y⟫ ≤ supportFun I hI g
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * ⟪g, x⟫ + b * ⟪g, y⟫
            ≤ a * supportFun I hI g + b * supportFun I hI g :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
          _ = (a + b) * supportFun I hI g := by ring
          _ = supportFun I hI g := by rw [hab, one_mul]
      have hI_sub : (I : Set (EuclideanSpace ℝ (Fin D))) ⊆ H :=
        fun x hx => Finset.le_sup' (fun y => ⟪g, y⟫) hx
      have hz_le : ⟪g, z⟫ ≤ supportFun I hI g := convexHull_min hI_sub hH_conv hz
      unfold supportFun
      rw [Finset.sup'_insert]
      exact max_eq_right hz_le
    unfold meanWidth
    simp_rw [hsup_eq]

end FlatRigidityAndConvexHull

end SOA.Quantum

#print axioms SOA.Quantum.meanWidth_eq_projWidth_integral
#print axioms SOA.Quantum.meanWidth_translate
#print axioms SOA.Quantum.meanWidth_smul_nonneg
#print axioms SOA.Quantum.meanWidth_singleton
#print axioms SOA.Quantum.meanWidth_pair
#print axioms SOA.Quantum.meanWidth_triangle
#print axioms SOA.Quantum.meanWidth_triangle_strict
#print axioms SOA.Quantum.meanWidth_isFlatRecordCost
#print axioms SOA.Quantum.flatRecordCost_add_segment
#print axioms SOA.Quantum.flatRecordCost_triangle_eq_half_perim
#print axioms SOA.Quantum.meanWidth_le_meanWidth_insert
#print axioms SOA.Quantum.meanWidth_insert_eq_iff_mem_convexHull
