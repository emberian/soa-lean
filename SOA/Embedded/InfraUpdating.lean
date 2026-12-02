import SOA.Embedded.InfraPhysicalism
import Mathlib.Probability.ConditionalProbability

set_option autoImplicit false

/-! # Conditioning and semidirect products of infradistributions

## Main definitions

* `InfraDist.upperProb` is the supremum of the carrier measures of an event.
* `InfraDist.update` normalizes the restricted measures and assigns the remaining mass to the offset.
* `InfraDist.semidirect` composes an initial infradistribution with a finite-domain infra-kernel.

## Main results

* Updating restores grounding, preserves unit sum, agrees with Bayesian conditioning on
  singletons, and composes by intersection.
* `InfraDist.eval_semidirect` gives the law of iterated lower expectation, including
  when the component infima are unattained. Conditioning a positive-probability fiber
  of a Bayesian initial law recovers the grounded unit-sum conditional carrier there.

## References

* V. Kosoy, *Infra-Bayesianism unwrapped* (2020).
* V. Kosoy and A. Appel, *Infra-Bayesian physicalism: a formal theory of naturalized
  induction* (2021).
-/

open MeasureTheory Set
open scoped ENNReal

namespace SOA.Embedded

variable {X : Type*} [MeasurableSpace X]

@[ext] theorem InfraPair.ext_measure_offset {p q : InfraPair X} (hm : p.m = q.m) (hb : p.b = q.b) :
    p = q := by cases p; cases q; congr

@[ext] theorem InfraDist.ext_carrier {H G : InfraDist X} (h : H.carrier = G.carrier) : H = G := by
  cases H; cases G; congr

/-- Bayesian probability with zero offset. -/
def InfraPair.ofProb (P : Measure X) [IsProbabilityMeasure P] : InfraPair X :=
  ⟨P, (measure_univ : P univ = 1).le, 0, le_rfl⟩

namespace InfraDist

/-- The largest event mass approached anywhere in the carrier. -/
noncomputable def upperProb (H : InfraDist X) (E : Set X) : ℝ := ⨆ p : H.carrier, p.1.m.real E

theorem upperProb_bdd (H : InfraDist X) (E : Set X) :
    BddAbove (range fun p : H.carrier => p.1.m.real E) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (measureReal_mono (subset_univ E)).trans p.1.real_univ_le_one

theorem le_upperProb {H : InfraDist X} {p : InfraPair X} (hp : p ∈ H.carrier) (E : Set X) :
    p.m.real E ≤ H.upperProb E := le_ciSup (H.upperProb_bdd E) (⟨p, hp⟩ : H.carrier)

/-- On a unit-sum carrier, upper event probability is determined by lower
expectation on its complement, even when the event has upper probability zero. -/
theorem upperProb_eq_one_sub_eval_compl (H : InfraDist X) (hU : H.IsUnitSum)
    {E : Set X} (hE : MeasurableSet E) :
    H.upperProb E = 1 - H.eval (Eᶜ.indicator 1) := by
  have hf : BoundedMeasurable (Eᶜ.indicator (1 : X → ℝ)) :=
    BoundedMeasurable.of_unitInterval (measurable_const.indicator hE.compl)
      (fun x => by by_cases hx : x ∈ E <;> simp [hx]) (fun x => by by_cases hx : x ∈ E <;> simp [hx])
  have pair (p : H.carrier) : p.1.eval (Eᶜ.indicator 1) = 1 - p.1.m.real E := by
    rw [InfraPair.eval,integral_indicator_one hE.compl,measureReal_compl hE]
    linarith [hU p.1 p.2]
  refine le_antisymm (ciSup_le fun p => ?_) ?_
  · linarith [H.eval_le_of_mem p.2 hf,pair p]
  · rw [sub_le_comm]
    exact le_ciInf fun p => (sub_le_sub_left (le_upperProb p.2 E) 1).trans_eq (pair p).symm

theorem upperProb_mono (H : InfraDist X) {E F : Set X} (h : E ⊆ F) :
    H.upperProb E ≤ H.upperProb F :=
  ciSup_le fun p => (measureReal_mono h).trans (le_upperProb p.2 F)

@[simp] theorem upperProb_singleton (p : InfraPair X) (E : Set X) :
    (singleton p).upperProb E = p.m.real E := by
  change (⨆ q : ({p} : Set (InfraPair X)), q.val.m.real E) = _
  rw [ciSup_unique]
  rfl

private noncomputable def updatedPair (p : InfraPair X) (E : Set X) (Z : ℝ) (hZ : 0 < Z)
    (hle : p.m.real E ≤ Z) : InfraPair X where
  m := ENNReal.ofReal Z⁻¹ • p.m.restrict E
  subprob := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← ofReal_measureReal,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rwa [← div_eq_inv_mul, div_le_one hZ])
  b := 1 - p.m.real E / Z
  b_nonneg := sub_nonneg.mpr ((div_le_one hZ).mpr hle)

private theorem updatedPair_mass (p : InfraPair X) (E : Set X) {Z : ℝ} (hZ : 0 < Z)
    (hle : p.m.real E ≤ Z) {F : Set X} (hF : MeasurableSet F) :
    (updatedPair p E Z hZ hle).m.real F = p.m.real (E ∩ F) / Z := by
  simp [updatedPair, measureReal_def, Measure.restrict_apply hF, inter_comm E F,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), div_eq_inv_mul]

/-- Normalize the restricted measures by the common upper probability of the evidence.
The complementary mass is assigned utility one. -/
noncomputable def update (H : InfraDist X) (_hU : H.IsUnitSum) (E : Set X)
    (_hE : MeasurableSet E) (hpos : 0 < H.upperProb E) : InfraDist X where
  carrier := range fun p : H.carrier => updatedPair p.1 E _ hpos (le_upperProb p.2 E)
  nonempty := range_nonempty _

theorem update_isUnitSum (H : InfraDist X) (hU : H.IsUnitSum) (E : Set X)
    (hE : MeasurableSet E) (hpos : 0 < H.upperProb E) : (H.update hU E hE hpos).IsUnitSum := by
  rintro _ ⟨p, rfl⟩
  rw [updatedPair_mass _ _ _ _ MeasurableSet.univ, inter_univ]
  change _ + (1 - _) = 1
  ring

theorem update_isGrounded (H : InfraDist X) (hU : H.IsUnitSum) (E : Set X)
    (hE : MeasurableSet E) (hpos : 0 < H.upperProb E) : (H.update hU E hE hpos).IsGrounded := by
  let G := H.update hU E hE hpos
  change (⨅ q : G.carrier, q.1.b) = 0
  have lower : BddBelow (range fun q : G.carrier => q.1.b) := by
    exact ⟨0, forall_mem_range.mpr fun q => q.1.b_nonneg⟩
  refine le_antisymm ?_ (le_ciInf fun q => q.1.b_nonneg)
  have bound : H.upperProb E ≤ (1 - ⨅ q : G.carrier, q.1.b) * H.upperProb E := by
    refine ciSup_le fun p => (div_le_iff₀ hpos).mp ?_
    have hh := ciInf_le lower (⟨_, ⟨p, rfl⟩⟩ : G.carrier)
    change _ ≤ 1 - p.1.m.real E / H.upperProb E at hh
    linarith
  nlinarith

theorem singleton_ofProb_isUnitSum (P : Measure X) [IsProbabilityMeasure P] :
    (singleton (InfraPair.ofProb P)).IsUnitSum := by
  rintro p (rfl : p = _)
  simp [InfraPair.ofProb]

theorem upperProb_ofProb_pos (P : Measure X) [IsProbabilityMeasure P] {E : Set X} (hP : P E ≠ 0) :
    0 < (singleton (InfraPair.ofProb P)).upperProb E := by
  rw [upperProb_singleton]
  exact ENNReal.toReal_pos hP (measure_ne_top _ _)

theorem update_singleton_eq_cond (P : Measure X) [IsProbabilityMeasure P] {E : Set X}
    (hE : MeasurableSet E) (hP : P E ≠ 0) :
    let _ := ProbabilityTheory.cond_isProbabilityMeasure hP
    (singleton (InfraPair.ofProb P)).update (singleton_ofProb_isUnitSum P) E hE
      (upperProb_ofProb_pos P hP) = singleton (InfraPair.ofProb (ProbabilityTheory.cond P E)) := by
  let _ := ProbabilityTheory.cond_isProbabilityMeasure hP
  apply ext_carrier
  have heq (p : (singleton (InfraPair.ofProb P)).carrier) :
      updatedPair p.1 E _ (upperProb_ofProb_pos P hP) (le_upperProb p.2 E) =
        InfraPair.ofProb (ProbabilityTheory.cond P E) := by
    obtain ⟨p, rfl : p = InfraPair.ofProb P⟩ := p
    apply InfraPair.ext_measure_offset
    · simp only [updatedPair, upperProb_singleton, InfraPair.ofProb, ProbabilityTheory.cond]
      rw [ENNReal.ofReal_inv_of_pos (show 0 < P.real E from ENNReal.toReal_pos hP (measure_ne_top _ _)), ofReal_measureReal]
    · simp [updatedPair, upperProb_singleton, InfraPair.ofProb,
        (ENNReal.toReal_pos hP (measure_ne_top _ _)).ne', measureReal_def]
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact heq p
  · rintro (rfl : q = _)
    exact ⟨⟨_, rfl⟩, heq _⟩

/-- Upper probabilities along a path telescope even if no pair attains the supremum. -/
theorem upperProb_update (H : InfraDist X) (hU : H.IsUnitSum) {E F : Set X}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (he : 0 < H.upperProb E) :
    (H.update hU E hE he).upperProb F = H.upperProb (E ∩ F) / H.upperProb E := by
  let G := H.update hU E hE he
  refine le_antisymm (ciSup_le fun q => ?_) ((div_le_iff₀ he).2 (ciSup_le fun p => ?_))
  · obtain ⟨q, ⟨p, rfl⟩⟩ := q
    exact (updatedPair_mass p.1 E he (le_upperProb p.2 E) hF).le.trans (div_le_div_of_nonneg_right
      (le_upperProb p.2 _) he.le)
  · apply (div_le_iff₀ he).mp
    rw [← updatedPair_mass p.1 E he (le_upperProb p.2 E) hF]
    exact G.le_upperProb (mem_range_self p) F

theorem update_update_eq_inter (H : InfraDist X) (hU : H.IsUnitSum) {E F : Set X}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hef : 0 < H.upperProb (E ∩ F)) :
    let he := hef.trans_le (H.upperProb_mono inter_subset_left)
    let G := H.update hU E hE he
    let hf : 0 < G.upperProb F := (H.upperProb_update hU hE hF he).symm ▸ div_pos hef he
    G.update (H.update_isUnitSum hU E hE he) F hF hf =
      H.update hU (E ∩ F) (hE.inter hF) hef := by
  dsimp only
  let he := hef.trans_le (H.upperProb_mono inter_subset_left)
  let G := H.update hU E hE he
  have hz : G.upperProb F = H.upperProb (E ∩ F) / H.upperProb E := H.upperProb_update hU hE hF he
  have hf := hz.symm ▸ div_pos hef he
  let first (p : H.carrier) := updatedPair p.1 E _ he (le_upperProb p.2 E)
  have compose (p : H.carrier) :
      updatedPair (first p) F _ hf (G.le_upperProb (mem_range_self p) F) =
      updatedPair p.1 (E ∩ F) _ hef (H.le_upperProb p.2 _) := by
    apply InfraPair.ext_measure_offset
    · change ENNReal.ofReal _ • (ENNReal.ofReal _ • p.1.m.restrict E).restrict F = _
      rw [Measure.restrict_smul, smul_smul, Measure.restrict_restrict hF, inter_comm F E,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hf.le)]
      change ENNReal.ofReal _ • _ = ENNReal.ofReal _ • _
      congr 2
      rw [hz]
      field_simp
    · change 1 - (first p).m.real F / G.upperProb F = _
      rw [updatedPair_mass _ _ _ _ hF, hz]
      change _ = 1 - _ / _
      field_simp
  apply ext_carrier
  ext q
  constructor
  · rintro ⟨⟨_, p, rfl⟩, rfl⟩
    exact ⟨p, (compose p).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, mem_range_self p⟩, compose p⟩

/-- Decomposition for a payoff that assigns utility one to the complement of the event. -/
theorem eval_indicator_add_compl (H : InfraDist X) (hU : H.IsUnitSum) {E : Set X}
    (hE : MeasurableSet E) (he : 0 < H.upperProb E) {u : X → ℝ} (hu : BoundedMeasurable u) :
    H.eval (E.indicator u + Eᶜ.indicator 1) =
      (1 - H.upperProb E) + H.upperProb E * (H.update hU E hE he).eval u := by
  let G := H.update hU E hE he
  let f := E.indicator u + Eᶜ.indicator 1
  have bf : BoundedMeasurable f := by
    obtain ⟨hm, M, hM, hb⟩ := hu
    refine ⟨(hm.indicator hE).add (measurable_const.indicator hE.compl), max M 1,
      hM.trans (le_max_left ..), fun x => ?_⟩
    by_cases hx : x ∈ E
    · simpa [f, hx] using (hb x).trans (le_max_left M 1)
    · simp [f, hx, le_max_right M 1]
  have pair (p : H.carrier) :
      p.1.eval f = 1 - H.upperProb E +
        H.upperProb E * (updatedPair p.1 E _ he (le_upperProb p.2 E)).eval u := by
    change (∫ x, (E.indicator u x + Eᶜ.indicator 1 x) ∂p.1.m) + p.1.b = _
    have hi : Integrable (Eᶜ.indicator (1 : X → ℝ)) p.1.m := (integrable_const _).indicator hE.compl
    rw [integral_add ((hu.integrable _).indicator hE) hi,
      integral_indicator hE, integral_indicator_one hE.compl, measureReal_compl hE]
    simp only [updatedPair, InfraPair.eval_mk, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr he.le)]
    have h := hU p.1 p.2
    field_simp
    linear_combination h
  change H.eval f = (1 - H.upperProb E) + H.upperProb E * G.eval u
  apply le_antisymm
  · apply (sub_le_iff_le_add').mp
    apply (div_le_iff₀' he).mp
    apply le_ciInf
    rintro ⟨_, p, rfl⟩
    apply (div_le_iff₀' he).mpr
    apply (sub_le_iff_le_add').mpr
    rw [← pair]
    exact H.eval_le_of_mem p.2 bf
  · apply le_ciInf
    intro p
    rw [pair]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (G.eval_le_of_mem (mem_range_self p) hu) he.le) _

theorem isGrounded_iff_eval_zero {Z : Type*} [MeasurableSpace Z] (G : InfraDist Z) :
      G.IsGrounded ↔ G.eval (fun _ => 0) = 0 := by simp only [IsGrounded, eval, InfraPair.eval_zero]

/-- Push a carrier forward while retaining its offsets. -/
noncomputable def map {Y : Type*} [MeasurableSpace Y] (H : InfraDist X) (f : X → Y)
    (hf : Measurable f) : InfraDist Y :=
  let push (p : InfraPair X) : InfraPair Y :=
    ⟨p.m.map f, by simpa [Measure.map_apply hf MeasurableSet.univ] using p.subprob, p.b, p.b_nonneg⟩
  ⟨push '' H.carrier, H.nonempty.image push⟩

/-- Evaluating a measurable payoff on a pushforward equals evaluating its pullback. -/
theorem eval_map {Y : Type*} [MeasurableSpace Y] (H : InfraDist X) (f : X → Y)
    (hf : Measurable f) (g : Y → ℝ) (hg : Measurable g) :
    (H.map f hf).eval g = H.eval (g ∘ f) := by
  unfold eval
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨⟨_,p,hp,rfl⟩,rfl⟩
    exact ⟨⟨p,hp⟩,by simp [InfraPair.eval,integral_map hf.aemeasurable hg.aestronglyMeasurable]⟩
  · rintro ⟨⟨p,hp⟩,rfl⟩
    exact ⟨⟨_,p,hp,rfl⟩,by simp [InfraPair.eval,integral_map hf.aemeasurable hg.aestronglyMeasurable]⟩

section Semidirect

variable [Fintype X] [MeasurableSingletonClass X] {Y : Type*} [MeasurableSpace Y]

theorem _root_.SOA.Embedded.BoundedMeasurable.of_fintype (f : X → ℝ) : BoundedMeasurable f :=
  ⟨measurable_of_finite _, ∑ x, |f x|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun x => Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ x)⟩

private noncomputable def jointPair (p : InfraPair X) (q : X → InfraPair Y) : InfraPair (X × Y) where
  m := ∑ x, p.m {x} • (q x).m.map (Prod.mk x)
  subprob := by
    rw [sum_apply]
    calc _ ≤ ∑ x : X, p.m {x} := by
           apply Finset.sum_le_sum
           intro x _
           simp only [smul_apply, smul_eq_mul, Measure.map_apply measurable_prodMk_left
             MeasurableSet.univ, preimage_univ]
           simpa using mul_le_mul_right (q x).subprob (p.m {x})
         _ = p.m univ := by simp
         _ ≤ 1 := p.subprob
  b := p.b + ∑ x, p.m.real {x} * (q x).b
  b_nonneg := add_nonneg p.b_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg measureReal_nonneg (q x).b_nonneg)

/-- The first marginal and the conditional carrier at each observed state can be chosen
independently. All choices are retained as individual joint measures. -/
noncomputable def semidirect (H : InfraDist X) (K : X → InfraDist Y) : InfraDist (X × Y) where
  carrier := {r | ∃ p : H.carrier, ∃ q : ∀ x, (K x).carrier, jointPair p.1 (fun x => (q x).1) = r}
  nonempty := by
    classical
    exact ⟨_, Classical.choice inferInstance, fun _ => Classical.choice inferInstance, rfl⟩

private theorem jointPair_eval (p : InfraPair X) (q : X → InfraPair Y) {f : X × Y → ℝ}
    (hf : BoundedMeasurable f) : (jointPair p q).eval f = p.eval (fun x => (q x).eval (fun y => f (x,y))) := by
  change (∫ z, f z ∂(∑ x, p.m {x} • (q x).m.map (Prod.mk x))) + _ = _
  rw [integral_finsetSum_measure (fun x _ => (hf.integrable _).smul_measure (measure_ne_top p.m {x}))]
  simp only [integral_smul_measure, integral_map measurable_prodMk_left.aemeasurable
    hf.1.aestronglyMeasurable, smul_eq_mul]
  unfold InfraPair.eval
  rw [integral_fintype ((BoundedMeasurable.of_fintype _).integrable _)]
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, jointPair, measureReal_def]
  ring

omit [Fintype X] [MeasurableSingletonClass X] in
private theorem bounded_slice {f : X × Y → ℝ} (hf : BoundedMeasurable f) (x : X) :
    BoundedMeasurable (fun y => f (x,y)) := by
  obtain ⟨hm,M,hM,hb⟩ := hf
  exact ⟨hm.comp measurable_prodMk_left,M,hM,fun y => hb (x,y)⟩

/-- Iterated lower expectation for bounded measurable payoffs. Conditional infima need
not be attained. -/
theorem eval_semidirect (H : InfraDist X) (K : X → InfraDist Y) {f : X × Y → ℝ}
    (hf : BoundedMeasurable f) :
    (H.semidirect K).eval f = H.eval (fun x => (K x).eval (fun y => f (x,y))) := by
  let g x := (K x).eval (fun y => f (x,y))
  refine le_antisymm (le_ciInf fun p => ?_) (le_ciInf fun r => ?_)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have close (x : X) : ∃ q : (K x).carrier, q.1.eval (fun y => f (x,y)) < g x + ε :=
      exists_lt_of_ciInf_lt (show g x < g x + ε by linarith)
    choose q hq using close
    have hj := (H.semidirect K).eval_le_of_mem ⟨p, q, rfl⟩ hf
    rw [jointPair_eval _ _ hf] at hj
    refine hj.trans ((p.1.eval_mono (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _)
      (fun x => (hq x).le)).trans ?_)
    have hs := (singleton p.1).eval_add_const_le_of_nonneg (BoundedMeasurable.of_fintype g) hε.le
    simpa only [eval_singleton] using hs
  · obtain ⟨r, p, q, rfl⟩ := r
    rw [jointPair_eval _ _ hf]
    exact (H.eval_le_of_mem p.2 (BoundedMeasurable.of_fintype g)).trans
      (p.1.eval_mono (BoundedMeasurable.of_fintype _) (BoundedMeasurable.of_fintype _)
        (fun x => (K x).eval_le_of_mem (q x).2 (bounded_slice hf x)))

theorem semidirect_isCrisp {H : InfraDist X} {K : X → InfraDist Y}
    (hH : H.IsCrisp) (hK : ∀ x, (K x).IsCrisp) : (H.semidirect K).IsCrisp := by
  rintro _ ⟨p,q,rfl⟩
  change (∑ x, p.1.m {x} • (q x).1.m.map (Prod.mk x)) univ = 1
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    preimage_univ, fun x => hK x _ (q x).2, mul_one]
  simpa using hH _ p.2

theorem semidirect_isUnitSum {H : InfraDist X} {K : X → InfraDist Y}
    (hH : H.IsUnitSum) (hK : ∀ x, (K x).IsUnitSum) : (H.semidirect K).IsUnitSum := by
  rintro _ ⟨p,q,rfl⟩
  rw [← InfraPair.eval_const_one, jointPair_eval _ _ BoundedMeasurable.one]
  simp only [InfraPair.eval_const_one, fun x => hK x _ (q x).2, hH _ p.2]

theorem semidirect_isGrounded {H : InfraDist X} {K : X → InfraDist Y}
    (hH : H.IsGrounded) (hK : ∀ x, (K x).IsGrounded) : (H.semidirect K).IsGrounded := by
  rw [isGrounded_iff_eval_zero, eval_semidirect H K BoundedMeasurable.zero]
  simp only [fun x => (isGrounded_iff_eval_zero _).mp (hK x)]
  exact (isGrounded_iff_eval_zero _).mp hH

private theorem jointPair_restrict_fiber (p : InfraPair X) (q : X → InfraPair Y) (x : X) :
    (jointPair p q).m.restrict ({x} ×ˢ (univ : Set Y)) = p.m {x} • (q x).m.map (Prod.mk x) := by
  classical
  ext B hB
  rw [Measure.restrict_apply hB]
  change (∑ i, p.m {i} • (q i).m.map (Prod.mk i)) _ = _
  rw [sum_apply, Finset.sum_eq_single x]
  · rw [smul_apply, smul_apply, Measure.map_apply measurable_prodMk_left
        (hB.inter ((measurableSet_singleton _).prod MeasurableSet.univ)),
        Measure.map_apply measurable_prodMk_left hB]
    simp
  · intro i _ hi
    rw [smul_apply, Measure.map_apply measurable_prodMk_left
      (hB.inter ((measurableSet_singleton _).prod MeasurableSet.univ))]
    simp [hi]
  · simp

private theorem jointPair_fiber_mass (p : InfraPair X) (q : X → InfraPair Y) (x : X) :
    (jointPair p q).m.real ({x} ×ˢ (univ : Set Y)) = p.m.real {x} * (q x).m.real univ := by
  rw [← measureReal_restrict_apply_univ, jointPair_restrict_fiber]
  simp [measureReal_def, Measure.map_apply measurable_prodMk_left MeasurableSet.univ]

theorem upperProb_semidirect_fiber (P : Measure X) [IsProbabilityMeasure P] (K : X → InfraDist Y)
    (x : X) (hU : (K x).IsUnitSum) (hG : (K x).IsGrounded) :
    ((singleton (InfraPair.ofProb P)).semidirect K).upperProb ({x} ×ˢ univ) = P.real {x} := by
  classical
  let H := (singleton (InfraPair.ofProb P)).semidirect K
  refine le_antisymm (ciSup_le fun r => ?_) ?_
  · obtain ⟨_,⟨p,rfl : p = _⟩,q,rfl⟩ := r
    rw [jointPair_fiber_mass]
    exact mul_le_of_le_one_right measureReal_nonneg (q x).1.real_univ_le_one
  · by_cases h0 : P.real {x} = 0
    · rw [h0]
      exact (measureReal_nonneg (μ := (Classical.choice (inferInstance : Nonempty H.carrier)).1.m)).trans
        (le_upperProb (Classical.choice (inferInstance : Nonempty H.carrier)).2 _)
    have hx : 0 < P.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    suffices hh : 1 - H.upperProb ({x} ×ˢ univ) / P.real {x} ≤ ⨅ p : (K x).carrier, p.1.b by
      rw [hG] at hh
      exact (by linarith [(le_div_iff₀ hx).mp (show 1 ≤ H.upperProb ({x} ×ˢ univ) / P.real {x} by linarith)] :
        P.real {x} ≤ H.upperProb ({x} ×ˢ univ))
    apply le_ciInf
    intro r
    let q := Function.update (fun i => Classical.choice (inferInstance : Nonempty (K i).carrier)) x r
    have hj : jointPair (InfraPair.ofProb P) (fun i => (q i).1) ∈ H.carrier := ⟨⟨_,rfl⟩,q,rfl⟩
    have hb := le_upperProb hj ({x} ×ˢ univ)
    rw [jointPair_fiber_mass, show q x = r from Function.update_self ..] at hb
    change P.real {x} * r.1.m.real univ ≤ _ at hb
    have hr := hU r.1 r.2
    linarith [(le_div_iff₀ hx).mpr (by simpa [mul_comm] using hb :
      r.1.m.real univ * P.real {x} ≤ H.upperProb ({x} ×ˢ univ))]

/-- With a Bayesian first marginal, conditioning on a positive-mass state recovers the
grounded unit-sum conditional carrier embedded in its fiber. -/
theorem update_semidirect_fiber (P : Measure X) [IsProbabilityMeasure P] (K : X → InfraDist Y)
    (x : X) (hx : 0 < P.real {x}) (hU : ∀ i, (K i).IsUnitSum) (hG : (K x).IsGrounded) :
    let H := (singleton (InfraPair.ofProb P)).semidirect K
    H.update (semidirect_isUnitSum (singleton_ofProb_isUnitSum P) hU) ({x} ×ˢ univ)
      ((measurableSet_singleton x).prod MeasurableSet.univ)
      ((upperProb_semidirect_fiber P K x (hU x) hG).symm ▸ hx) =
      (K x).map (Prod.mk x) measurable_prodMk_left := by
  classical
  let H := (singleton (InfraPair.ofProb P)).semidirect K
  let E := ({x} ×ˢ (univ : Set Y))
  have hZ : H.upperProb E = P.real {x} := upperProb_semidirect_fiber P K x (hU x) hG
  have comp (q : ∀ i, (K i).carrier) :
      let r := jointPair (InfraPair.ofProb P) (fun i => (q i).1)
      let hr : r ∈ H.carrier := ⟨⟨_,rfl⟩,q,rfl⟩
      updatedPair r E _ (hZ.symm ▸ hx) (le_upperProb hr E) =
        (⟨(q x).1.m.map (Prod.mk x), by simpa [Measure.map_apply measurable_prodMk_left MeasurableSet.univ] using (q x).1.subprob, (q x).1.b, (q x).1.b_nonneg⟩ : InfraPair (X × Y)) := by
    dsimp only
    apply InfraPair.ext_measure_offset
    · change ENNReal.ofReal _ • (jointPair _ _).m.restrict _ = _
      rw [jointPair_restrict_fiber, smul_smul, hZ, ENNReal.ofReal_inv_of_pos hx, ofReal_measureReal]
      change ((P {x})⁻¹ * P {x}) • _ = _
      rw [ENNReal.inv_mul_cancel (fun h => hx.ne' (by simp [measureReal_def,h])) (measure_ne_top _ _), one_smul]
    · change 1 - (jointPair _ _).m.real _ / _ = _
      rw [jointPair_fiber_mass, hZ]
      change 1 - P.real {x} * _ / P.real {x} = _
      rw [mul_div_cancel_left₀ _ hx.ne']
      linarith [hU x _ (q x).2]
  apply ext_carrier
  ext r
  constructor
  · rintro ⟨⟨_,⟨p,rfl : p = _⟩,q,rfl⟩,rfl⟩
    exact ⟨_,(q x).2,(comp q).symm⟩
  · rintro ⟨r,hr,rfl⟩
    let q := Function.update (fun i => Classical.choice (inferInstance : Nonempty (K i).carrier)) x
      (⟨r,hr⟩ : (K x).carrier)
    refine ⟨⟨_,⟨_,rfl⟩,q,rfl⟩, ?_⟩
    simpa [q] using comp q

end Semidirect

end InfraDist
end SOA.Embedded

#print axioms SOA.Embedded.InfraDist.upperProb_eq_one_sub_eval_compl
#print axioms SOA.Embedded.InfraDist.update_isUnitSum
#print axioms SOA.Embedded.InfraDist.update_isGrounded
#print axioms SOA.Embedded.InfraDist.update_singleton_eq_cond
#print axioms SOA.Embedded.InfraDist.upperProb_update
#print axioms SOA.Embedded.InfraDist.update_update_eq_inter
#print axioms SOA.Embedded.InfraDist.eval_indicator_add_compl
#print axioms SOA.Embedded.InfraDist.eval_map
#print axioms SOA.Embedded.InfraDist.eval_semidirect
#print axioms SOA.Embedded.InfraDist.semidirect_isCrisp
#print axioms SOA.Embedded.InfraDist.semidirect_isUnitSum
#print axioms SOA.Embedded.InfraDist.semidirect_isGrounded
#print axioms SOA.Embedded.InfraDist.upperProb_semidirect_fiber
#print axioms SOA.Embedded.InfraDist.update_semidirect_fiber
