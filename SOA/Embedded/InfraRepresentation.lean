import SOA.Embedded.InfraPhysicalism
import Mathlib.Analysis.LocallyConvex.Separation

set_option autoImplicit false

/-!
# Finite infra-Bayesian representation

Strict separation of the hypograph gives affine majorants arbitrarily close at any
specified payoff. Monotonicity and the bound on positive constant shifts identify their
linear parts with subprobability measures on the finite state space.

## Main definitions

Payoffs are functions on a finite discrete measurable space. The representing carriers use
`InfraPair` and `InfraDist` from `SOA.Embedded.InfraPhysicalism`.

## Main results

* Monotonicity and the positive constant-shift bound imply supremum-norm nonexpansiveness.
* Strict hypograph separation characterizes general, grounded, unit-sum and zero-offset
  probability envelopes. For unit-sum envelopes, homogeneity about one recovers the shift
  bound from the single value at zero.

## References

* V. Kosoy and A. Appel, *Infra-Bayesian physicalism* (2021).
* V. Kosoy, *Infra-Bayesianism unwrapped* (2020).
* P. J. Huber, *Robust Statistics* (1981).
* P. Walley, *Statistical Reasoning with Imprecise Probabilities* (1991).
* R. T. Rockafellar, *Convex Analysis*, §12.
-/

open MeasureTheory Set
open scoped ENNReal

namespace SOA.Embedded

variable {X : Type*} [Fintype X] {E : (X → ℝ) → ℝ}

/-- Positive constant shifts and monotonicity control all differences in the sup norm. -/
theorem lipschitzWith_of_monotone_subshift (hm : Monotone E)
    (hs : ∀ f (c : ℝ), 0 ≤ c → E (fun x => f x + c) ≤ E f + c) : LipschitzWith 1 E := by
  have bound (f g : X → ℝ) : E f ≤ E g + ‖f - g‖ := by
    refine (hm (show f ≤ fun x => g x + ‖f - g‖ from fun x => ?_)).trans
      (hs g _ (norm_nonneg _))
    have h := norm_le_pi_norm (f - g) x
    change |f x - g x| ≤ _ at h
    linarith [le_abs_self (f x - g x)]
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact abs_le.mpr ⟨by linarith [bound g f, norm_sub_rev g f], by linarith [bound f g]⟩

/-- Coordinate form of the Lipschitz bound, with the finite product's supremum norm. -/
theorem abs_sub_le_supNorm_of_monotone_subshift (hm : Monotone E)
    (hs : ∀ f (c : ℝ), 0 ≤ c → E (fun x => f x + c) ≤ E f + c) (f g : X → ℝ) :
    |E f - E g| ≤ ‖f - g‖ := by
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
    (lipschitzWith_of_monotone_subshift hm hs).dist_le_mul f g

/-- A strict hypograph separator, normalized to have vertical coefficient one. -/
theorem exists_affine_majorant_lt (hc : ConcaveOn ℝ univ E) (hcont : Continuous E)
    (f : X → ℝ) {r : ℝ} (hr : E f < r) :
    ∃ (L : (X → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), (∀ g, E g ≤ L g + b) ∧ L f + b < r := by
  let K := {z : (X → ℝ) × ℝ | z.2 ≤ E z.1}
  have hK : Convex ℝ K := by simpa [K] using hc.convex_hypograph
  obtain ⟨A,u,hbelow,habove⟩ := geometric_hahn_banach_closed_point hK
    (isClosed_le continuous_snd (hcont.comp continuous_fst)) (x := (f,r)) (not_le.mpr hr)
  let a := A (0,1)
  let B := A.toLinearMap.comp (LinearMap.inl ℝ (X → ℝ) ℝ)
  have splitA (g : X → ℝ) (s : ℝ) : A (g,s) = B g + s * a := by
    calc A (g,s) = A ((g,0) + s • (0,1)) := by simp
         _ = _ := by rw [map_add, map_smul]; rfl
  have below (g : X → ℝ) := hbelow (g,E g) (show E g ≤ E g from le_rfl)
  have ha : 0 < a := by
    have h := (below f).trans habove
    rw [splitA,splitA] at h
    exact pos_of_mul_pos_left (show 0 < a * (r - E f) by linarith) (sub_pos.mpr hr).le
  refine ⟨(-a⁻¹) • B, u/a, ?_, ?_⟩
  · intro g
    have h := below g
    rw [splitA] at h
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt ha]
    nlinarith
  · rw [splitA] at habove
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt ha]
    nlinarith

/-- A linear inequality holding at every positive scale also holds for its slopes. -/
private theorem slope_le {a b d : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t * a ≤ t * b + d) : a ≤ b := by
  by_contra! hn
  let t := (|d| + 1) / (a - b)
  have ht : 0 ≤ t := div_nonneg (by positivity) (sub_pos.mpr hn).le
  have he : t * (a - b) = |d| + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hn.ne')
  linarith [h t ht, le_abs_self d]

variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

private theorem finite_bounded (g : X → ℝ) : BoundedMeasurable g :=
  ⟨Measurable.of_discrete, ‖g‖, norm_nonneg _, norm_le_pi_norm g⟩

/-- Integrate the coordinate weights of a positive functional as a finite sum of Dirac masses. -/
private theorem measure_of_positive_linear (L : (X → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ g, 0 ≤ g → 0 ≤ L g) (hmass : L 1 ≤ 1) :
    ∃ μ : Measure X, μ univ ≤ 1 ∧ ∀ g, (∫ x, g x ∂μ) = L g := by
  classical
  let w (i : X) := L (Pi.single i 1)
  have hw (i : X) : 0 ≤ w i := hpos _ (fun j => by by_cases h : j = i <;> simp [h])
  have repr (g : X → ℝ) : L g = ∑ i, g i * w i := by
    have he : g = ∑ i, g i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [he, map_sum]
    simp [w]
  let μ : Measure X := ∑ i, ENNReal.ofReal (w i) • Measure.dirac i
  refine ⟨μ, ?_, fun g => ?_⟩
  · have hs : ∑ i, w i ≤ 1 := by simpa [repr] using hmass
    simpa [μ, sum_apply, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
      using (show ENNReal.ofReal (∑ i, w i) ≤ 1 by simpa using hs)
  · rw [repr, show μ = _ from rfl, integral_finsetSum_measure]
    · simp [integral_smul_measure, ENNReal.toReal_ofReal (hw _), smul_eq_mul, mul_comm]
    · intro i _
      exact ((finite_bounded g).integrable (Measure.dirac i)).smul_measure ENNReal.ofReal_ne_top

private theorem exists_pair_lt (hc : ConcaveOn ℝ univ E) (hm : Monotone E)
    (hs : ∀ f (c : ℝ), 0 ≤ c → E (fun x => f x + c) ≤ E f + c) (hz : 0 ≤ E 0)
    (f : X → ℝ) {r : ℝ} (hr : E f < r) :
    ∃ p : InfraPair X, (∀ g, E g ≤ p.eval g) ∧ p.eval f < r := by
  obtain ⟨L,b,hL,hr'⟩ := exists_affine_majorant_lt hc
    (lipschitzWith_of_monotone_subshift hm hs).continuous f hr
  have hb : E 0 ≤ b := by simpa using hL 0
  have positive (g : X → ℝ) (hg : 0 ≤ g) : 0 ≤ L g := by
    apply slope_le (d := b - E 0)
    intro t ht
    have h := (hm (show 0 ≤ t • g from smul_nonneg ht hg)).trans (hL (t • g))
    simpa only [map_smul, smul_eq_mul, mul_zero] using (by linarith [h] :
      t * 0 ≤ L (t • g) + (b - E 0))
  have mass : L 1 ≤ 1 := by
    apply slope_le (d := b - E 0)
    intro t ht
    let g := (-t) • (1 : X → ℝ)
    have h := (hs g t ht).trans (add_le_add_left (hL g) t)
    have hg : (fun x => g x + t) = 0 := by ext; simp [g]
    rw [hg] at h
    dsimp only [g] at h
    rw [map_smul] at h
    change E 0 ≤ -t * L 1 + b + t at h
    linarith
  obtain ⟨μ,hμ,hint⟩ := measure_of_positive_linear L positive mass
  exact ⟨⟨μ,hμ,b,hz.trans hb⟩, fun g => by simpa [hint] using hL g,
    by simpa [hint] using hr'⟩

/-- Take the lower envelope of all majorants satisfying a prescribed carrier condition. -/
private theorem envelope (Q : InfraPair X → Prop)
    (h : ∀ f r, E f < r → ∃ p : InfraPair X, Q p ∧ (∀ g, E g ≤ p.eval g) ∧ p.eval f < r) :
    ∃ H : InfraDist X, (∀ p ∈ H.carrier, Q p) ∧ ∀ f, H.eval f = E f := by
  obtain ⟨p,hp,hp',_⟩ := h 0 (E 0 + 1) (by linarith)
  let H : InfraDist X := ⟨{p | Q p ∧ ∀ g, E g ≤ p.eval g}, ⟨p,hp,hp'⟩⟩
  refine ⟨H, fun _ hp => hp.1, fun f => le_antisymm ?_
    ((H.le_eval_iff (finite_bounded f)).mpr fun _ hp => hp.2 f)⟩
  by_contra! hn
  obtain ⟨q,hq,hq',hbad⟩ := h f _ hn
  exact hbad.not_ge (H.eval_le_of_mem (show q ∈ H.carrier from ⟨hq,hq'⟩) (finite_bounded f))

private theorem eval_properties (H : InfraDist X) :
    ConcaveOn ℝ univ H.eval ∧ Monotone H.eval ∧
    (∀ f (c : ℝ), 0 ≤ c → H.eval (fun x => f x + c) ≤ H.eval f + c) ∧ 0 ≤ H.eval 0 := by
  refine ⟨⟨convex_univ, ?_⟩, fun _ _ h => H.eval_mono (finite_bounded _) (finite_bounded _) h,
    fun _ _ h => H.eval_add_const_le_of_nonneg (finite_bounded _) h, le_ciInf fun p => ?_⟩
  · intro f _ g _ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    exact H.eval_concave ha (by linarith) (finite_bounded f) (finite_bounded g)
  · exact (p.1.eval_zero ▸ p.1.b_nonneg : 0 ≤ p.1.eval (fun _ => 0))

/-- Lower expectations of finite subprobability measures with nonnegative offsets. -/
theorem exists_infraDist_eval_eq_iff (E : (X → ℝ) → ℝ) :
    (∃ H : InfraDist X, ∀ f, H.eval f = E f) ↔
    ConcaveOn ℝ univ E ∧ Monotone E ∧
    (∀ f (c : ℝ), 0 ≤ c → E (fun x => f x + c) ≤ E f + c) ∧ 0 ≤ E 0 := by
  constructor
  · rintro ⟨H,h⟩
    rw [← funext h]
    exact eval_properties H
  · rintro ⟨hc,hm,hs,hz⟩
    obtain ⟨H,_,h⟩ := envelope (E := E) (fun _ => True) (by
      intro f r hr
      obtain ⟨p,hp,hlt⟩ := exists_pair_lt hc hm hs hz f hr
      exact ⟨p,trivial,hp,hlt⟩)
    exact ⟨H,h⟩

/-- Grounding the lower envelope is equivalent to assigning zero to the zero payoff. -/
theorem exists_grounded_infraDist_eval_eq_iff (E : (X → ℝ) → ℝ) :
    (∃ H : InfraDist X, H.IsGrounded ∧ ∀ f, H.eval f = E f) ↔
    ConcaveOn ℝ univ E ∧ Monotone E ∧
    (∀ f (c : ℝ), 0 ≤ c → E (fun x => f x + c) ≤ E f + c) ∧ E 0 = 0 := by
  have ground (H : InfraDist X) : H.IsGrounded ↔ H.eval 0 = 0 := by
    simp only [InfraDist.IsGrounded, InfraDist.eval, show (0 : X → ℝ) = (fun _ => 0) from rfl,
      InfraPair.eval_zero]
  constructor
  · rintro ⟨H,hg,h⟩
    obtain ⟨hc,hm,hs,_⟩ := (exists_infraDist_eval_eq_iff E).mp ⟨H,h⟩
    exact ⟨hc,hm,hs,(h 0).symm.trans ((ground H).mp hg)⟩
  · rintro ⟨hc,hm,hs,hz⟩
    obtain ⟨H,h⟩ := (exists_infraDist_eval_eq_iff E).mpr ⟨hc,hm,hs,hz.ge⟩
    exact ⟨H,(ground H).mpr ((h 0).trans hz),h⟩

/-- Homotheties about a constant payoff commute with infima when each carrier point fixes it. -/
private theorem eval_homothety (H : InfraDist X) (k : ℝ)
    (hk : ∀ p ∈ H.carrier, p.eval (fun _ => k) = k) (f : X → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    H.eval (fun x => t * f x + (1-t) * k) = t * H.eval f + (1-t) * k := by
  let A (z : ℝ) := t*z + (1-t)*k
  have hm : Monotone A := fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h ht) _
  have hc : Continuous A := by fun_prop
  change _ = A _
  rw [InfraDist.eval, InfraDist.eval, hm.map_ciInf_of_continuousAt hc.continuousAt
    (H.bddBelow_eval_range (finite_bounded f))]
  congr 1
  funext p
  rw [p.1.eval_affine (finite_bounded f) (BoundedMeasurable.const k), hk p p.2]

/-- Lower the offset of a separating pair using positive homogeneity about the anchor. -/
private theorem anchored_pair {k : ℝ} (hk : 0 ≤ k)
    (hom : ∀ f (t : ℝ), 0 ≤ t → E (fun x => t * f x + (1-t)*k) = t * E f + (1-t)*k)
    (p : InfraPair X) (hp : ∀ g, E g ≤ p.eval g) (hfix : E (fun _ => k) = k) :
    ∃ q : InfraPair X, q.m = p.m ∧ q.b = (1-p.m.real univ)*k ∧
      (∀ g, E g ≤ q.eval g) ∧ ∀ g, q.eval g ≤ p.eval g := by
  let b := (1-p.m.real univ)*k
  let q : InfraPair X := ⟨p.m,p.subprob,b,mul_nonneg (sub_nonneg.mpr p.real_univ_le_one) hk⟩
  have hpk := hp (fun _ => k)
  rw [hfix, p.eval_const] at hpk
  have hb : b ≤ p.b := by dsimp [b]; linarith
  refine ⟨q,rfl,rfl,fun g => ?_,fun _ => add_le_add_right hb _⟩
  apply slope_le (d := p.eval (fun _ => k) - k)
  intro t ht
  have h := hp (fun x => t * g x + (1-t)*k)
  rw [hom g t ht,p.eval_affine (finite_bounded g) (BoundedMeasurable.const k)] at h
  simp only [InfraPair.eval_const] at h ⊢
  change _ ≤ t * ((∫ x, g x ∂p.m) + (1-p.m.real univ)*k) + _
  unfold InfraPair.eval at h
  linarith only [h]

omit [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] in
/-- With homogeneity about one, midpoint concavity at `f + c` and `1 - c` gives the
positive constant-shift bound as soon as the value at zero is nonnegative. -/
theorem subshift_of_nirvana_homogeneous (hc : ConcaveOn ℝ univ E) (hz : 0 ≤ E 0)
    (hom : ∀ f (t : ℝ), 0 ≤ t → E (fun x => t * f x + (1-t)) = t * E f + (1-t))
    (f : X → ℝ) (c : ℝ) (hc₀ : 0 ≤ c) : E (fun x => f x + c) ≤ E f + c := by
  have h := hc.2 (Set.mem_univ (fun x => f x + c)) (Set.mem_univ (fun _ => 1-c))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hm : (1/2 : ℝ) • (fun x => f x+c) + (1/2 : ℝ) • (fun _ : X => 1-c) =
      fun x => (1/2)*f x + (1-1/2) := by ext; simp [smul_eq_mul]; ring
  rw [hm,hom f _ (by norm_num)] at h
  have hconst := hom 0 c hc₀
  simp only [Pi.zero_apply,mul_zero,zero_add] at hconst
  rw [hconst] at h
  simp only [smul_eq_mul] at h
  linarith [mul_nonneg hc₀ hz]

/-- Kosoy–Appel unit-sum lower expectations are homogeneous about the constant one payoff. -/
theorem exists_unitSum_infraDist_eval_eq_iff (E : (X → ℝ) → ℝ) :
    (∃ H : InfraDist X, H.IsUnitSum ∧ ∀ f, H.eval f = E f) ↔
    ConcaveOn ℝ univ E ∧ Monotone E ∧
    0 ≤ E 0 ∧
    (∀ f (t : ℝ), 0 ≤ t → E (fun x => t * f x + (1-t)) = t * E f + (1-t)) := by
  constructor
  · rintro ⟨H,hU,h⟩
    rw [← funext h]
    obtain ⟨hc,hm,_,hz⟩ := eval_properties H
    refine ⟨hc,hm,hz,fun f t ht => ?_⟩
    simpa using eval_homothety H 1 (fun p hp => by simpa using hU p hp) f t ht
  · rintro ⟨hc,hm,hz,hom⟩
    have hfix : E (fun _ => 1) = 1 := by simpa using hom 0 0 le_rfl
    have hs := subshift_of_nirvana_homogeneous hc hz hom
    apply envelope
    intro f r hr
    obtain ⟨p,hp,hlt⟩ := exists_pair_lt hc hm hs hz f hr
    obtain ⟨q,hq,hb,hq',hle⟩ := anchored_pair zero_le_one (by simpa using hom) p hp hfix
    exact ⟨q,by rw [hq,hb]; ring,hq',(hle f).trans_lt hlt⟩

/-- Huber–Walley coherent lower previsions are lower envelopes of probability expectations. -/
theorem exists_crisp_zeroOffset_infraDist_eval_eq_iff (E : (X → ℝ) → ℝ) :
    (∃ H : InfraDist X, (∀ p ∈ H.carrier, p.m univ = 1 ∧ p.b = 0) ∧ ∀ f, H.eval f = E f) ↔
    ConcaveOn ℝ univ E ∧ Monotone E ∧
    (∀ f (c : ℝ), E (fun x => f x + c) = E f + c) ∧
    (∀ f (t : ℝ), 0 ≤ t → E (t • f) = t * E f) := by
  constructor
  · rintro ⟨H,hC,h⟩
    rw [← funext h]
    obtain ⟨hc,hm,_,_⟩ := eval_properties H
    refine ⟨hc,hm,fun f c => H.eval_add_const_of_isCrisp (fun p hp => (hC p hp).1)
      (finite_bounded f) c,fun f t ht => ?_⟩
    simpa [Pi.smul_def, smul_eq_mul] using eval_homothety H 0
      (fun p hp => by simpa using (hC p hp).2) f t ht
  · rintro ⟨hc,hm,hs,hom⟩
    have hz : E 0 = 0 := by simpa using hom 0 0 le_rfl
    apply envelope
    intro f r hr
    obtain ⟨p,hp,hlt⟩ := exists_pair_lt hc hm (fun g c _ => (hs g c).le) hz.ge f hr
    obtain ⟨q,_,hb,hq,hle⟩ := anchored_pair (k := 0) le_rfl
      (by simpa [Pi.smul_def, smul_eq_mul] using hom) p hp hz
    have hb' : q.b = 0 := by simpa using hb
    have h1 := hq (fun _ => 1)
    have hfix : E (fun _ => 1) = 1 := by simpa [hz] using hs 0 1
    rw [hfix,q.eval_const_one,hb',add_zero] at h1
    refine ⟨q,⟨?_,hb'⟩,hq,(hle f).trans_lt hlt⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top q.m _) ENNReal.one_ne_top).mp
      (by simpa only [measureReal_def, ENNReal.toReal_one] using q.real_univ_le_one.antisymm h1)

/-- On a singleton the capped affine payoff has a general representation and fixes one,
but its kink at one half prevents any unit-sum representation. -/
theorem not_unitSum_of_eval_one_eq_one :
    let E (f : Fin 1 → ℝ) := min 1 (f 0 + 1/2)
    (∃ H : InfraDist (Fin 1), ∀ f, H.eval f = E f) ∧ E 1 = 1 ∧
      ¬ ∃ H : InfraDist (Fin 1), H.IsUnitSum ∧ ∀ f, H.eval f = E f := by
  intro E
  refine ⟨(exists_infraDist_eval_eq_iff E).mpr ⟨?_,?_,?_,by norm_num [E]⟩,
    by norm_num [E],?_⟩
  · apply (concaveOn_const 1 convex_univ).inf
    refine ⟨convex_univ,?_⟩
    intro f _ g _ a b _ _ hab
    change a*(f 0+1/2) + b*(g 0+1/2) ≤ a*f 0 + b*g 0 + 1/2
    linarith
  · exact fun f g h => min_le_min le_rfl (add_le_add_left (h 0) _)
  · intro f c hc
    dsimp [E]
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  · intro h
    have bad := ((exists_unitSum_infraDist_eval_eq_iff E).mp h).2.2.2 0 2 (by norm_num)
    norm_num [E] at bad

#print axioms lipschitzWith_of_monotone_subshift
#print axioms abs_sub_le_supNorm_of_monotone_subshift
#print axioms exists_affine_majorant_lt
#print axioms exists_infraDist_eval_eq_iff
#print axioms exists_grounded_infraDist_eval_eq_iff
#print axioms subshift_of_nirvana_homogeneous
#print axioms exists_unitSum_infraDist_eval_eq_iff
#print axioms exists_crisp_zeroOffset_infraDist_eval_eq_iff
#print axioms not_unitSum_of_eval_one_eq_one

end SOA.Embedded
