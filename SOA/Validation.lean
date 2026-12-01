import SOA.General

/-!
# Validation of the world model cancels

`SOA.General.postDep_eq_labelPost_of_exclusive` lets the life kernel depend on the world, but
only through a weight that is the *same constant* in every world. That excludes what Stuart
calls validating a world model (`source/post.md`, §1.4 and the Sailor's Child discussion):
the observer's history has different likelihoods under different physics, "crazy, magical, or
bizarre worlds" lose their counterfactual probability (weight `0`), and so on. This file shows
that this kind of validation cancels as well, exactly, provided the experiment and the
environment are independent.

## Setting

Worlds are pairs `(x, v) : X × V`.

* `X`: the experimental variables (the coin, Stuart's auxiliary variable, …);
* `V`: the environment or world model (physics, weather, magic worlds, …), any measurable
  space;
* the prior is a product `μX.prod μV` (both s-finite, as Mathlib's product measure requires;
  `μV` may be infinite, e.g. Lebesgue measure on a physical constant);
* the life kernel `K : V → O → H → ℝ≥0∞` depends arbitrarily on the environment;
* the bridge depends on the experiment only: `Bridge.liftEnv bX`. The theorem with a general
  bridge needs only that the bridge weight of the observer `o` *factorises*:
  `b.sel (x, v) o = bX.sel x o * β v` (the environment may make `o` cheaper or dearer to
  locate, but not differently in different experimental outcomes). The weights of other
  observers are unconstrained, since an `o`-exclusive history gives them life weight `0`.

## Main results

* `jointDep_prod_eq_of_factor`: on a rectangle `E ×ˢ F` the `P_L`-weight factorises as
  `(∫⁻ x in E, bX.sel x o ∂μX) * ∫⁻ v in F, β v * K v o h ∂μV` (Tonelli).
* `postDep_prod_eq_labelPost_of_factor` and its special case `postDep_liftEnv_eq_labelPost`:
  for a history that only `o` can have, the posterior on any experimental event `E ×ˢ univ`
  is `labelPost μX bX o E`. All environment-dependent validation of the history cancels,
  including worlds where it has weight `0`.
* `postDep_liftEnv_univ_prod`: the environment is updated as in ordinary Bayes,
  `bayesPost μV (K · o h)`; validation is real, it just does not touch the experiment.
* `postDep_liftEnv_physicsLife`, `postDep_liftEnv_magicWorlds`: a non-vacuous instance with
  an improper Lebesgue prior on a physical constant, a life weight that varies across
  physics (`physicsLife_nonconst`, so `postDep_eq_labelPost_of_exclusive` does not apply) and
  is `0` on the magic worlds, which have infinite prior weight (`volume_magicWorlds`), and a
  census-style bridge. The experimental posterior is the label posterior `2/3`, and the magic
  worlds end with posterior `0`.

## What it does not cover

The hypothesis is the formal content of "the coin does not affect your life except through
who exists": the experiment and the environment are independent under the prior, the
environment does not interact with the experiment in the life weight, and the bridge does
not couple them. Each part is needed:

* `postDep_correlatedPrior_ne_labelPost`: correlated prior with uniform marginals; bridge
  depends on `X` only, life depends on `V` only; posterior `2/3`, label posterior `1/2`.
* `postDep_lifeOnCoin_ne_labelPost`: product prior, but the life depends on the experiment;
  again `2/3` against `1/2`.

The result says nothing about how `μV` is obtained (Stuart's point that validation does not
validate the prior over counterfactual worlds) and nothing about histories that are not
`o`-exclusive.

Reference: S. Armstrong, *The Stream of Observations Assumption* (`source/post.md`).
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.General

variable {X V O H : Type*} [MeasurableSpace X] [MeasurableSpace V]

/-- A bridge on the experimental variables, used on worlds `X × V`: it ignores the
environment. -/
def Bridge.liftEnv (b : Bridge X O) : Bridge (X × V) O := ⟨fun w o => b.sel w.1 o⟩

/-- The ordinary Bayesian posterior of `F` under prior `μ` and likelihood `L`. -/
noncomputable def bayesPost (μ : Measure V) (L : V → ℝ≥0∞) (F : Set V) : ℝ≥0∞ :=
  (∫⁻ v in F, L v ∂μ) / ∫⁻ v, L v ∂μ

section Factorised

variable [Fintype O] (μX : Measure X) (μV : Measure V) [SFinite μX] [SFinite μV]
  (b : Bridge (X × V) O) (bX : Bridge X O) (β : V → ℝ≥0∞) (K : V → O → H → ℝ≥0∞) (o : O) (h : H)

/-- **Tonelli for the `P_L`-weight.** Under a product prior, a bridge whose weight for `o`
factorises, and a history only `o` can have, the weight of a rectangle is a product. -/
theorem jointDep_prod_eq_of_factor
    (hsel : ∀ x v, b.sel (x, v) o = bX.sel x o * β v)
    (hother : ∀ v o', o' ≠ o → K v o' h = 0)
    (hbX : AEMeasurable (fun x => bX.sel x o) μX) (hK : AEMeasurable (fun v => β v * K v o h) μV)
    (E : Set X) (F : Set V) :
    jointDep (μX.prod μV) b (fun w => K w.2) h (E ×ˢ F) =
      (∫⁻ x in E, bX.sel x o ∂μX) * ∫⁻ v in F, β v * K v o h ∂μV := by
  have hsum : ∀ w : X × V,
      ∑ o', b.sel w o' * K w.2 o' h = bX.sel w.1 o * (β w.2 * K w.2 o h) := by
    rintro ⟨x, v⟩
    rw [Finset.sum_eq_single o (fun o' _ ho' => by rw [hother v o' ho', mul_zero])
      (fun h' => absurd (Finset.mem_univ o) h'), hsel, mul_assoc]
  rw [jointDep, ← Measure.prod_restrict]
  simp_rw [hsum]
  exact lintegral_prod_mul hbX.restrict hK.restrict

/-- **Validation cancels (factorised bridge).** For a history only `o` can have, whose
environment-dependent weight `β v * K v o h` has a total that is neither `0` nor `∞`, the
posterior on an experimental event is the label posterior of the experimental bridge. -/
theorem postDep_prod_eq_labelPost_of_factor
    (hsel : ∀ x v, b.sel (x, v) o = bX.sel x o * β v)
    (hother : ∀ v o', o' ≠ o → K v o' h = 0)
    (hbX : AEMeasurable (fun x => bX.sel x o) μX) (hK : AEMeasurable (fun v => β v * K v o h) μV)
    (hZ0 : ∫⁻ v, β v * K v o h ∂μV ≠ 0) (hZt : ∫⁻ v, β v * K v o h ∂μV ≠ ∞) (E : Set X) :
    postDep (μX.prod μV) b (fun w => K w.2) h (E ×ˢ Set.univ) = labelPost μX bX o E := by
  rw [postDep, ← Set.univ_prod_univ,
    jointDep_prod_eq_of_factor μX μV b bX β K o h hsel hother hbX hK,
    jointDep_prod_eq_of_factor μX μV b bX β K o h hsel hother hbX hK, Measure.restrict_univ,
    Measure.restrict_univ, ENNReal.mul_div_mul_right _ _ hZ0 hZt, labelPost]

/-- **Validation cancels.** Worlds `X × V` with a product prior, a bridge on the experiment
`X` only, and a life kernel that depends arbitrarily on the environment `V`. For a history
only `o` can have, with `0 < ∫⁻ v, K v o h ∂μV < ∞`, the posterior on any experimental event
is the label posterior: however differently the environments validate the history, it
cancels. -/
theorem postDep_liftEnv_eq_labelPost
    (hother : ∀ v o', o' ≠ o → K v o' h = 0)
    (hbX : AEMeasurable (fun x => bX.sel x o) μX) (hK : AEMeasurable (fun v => K v o h) μV)
    (hZ0 : ∫⁻ v, K v o h ∂μV ≠ 0) (hZt : ∫⁻ v, K v o h ∂μV ≠ ∞) (E : Set X) :
    postDep (μX.prod μV) bX.liftEnv (fun w => K w.2) h (E ×ˢ Set.univ) = labelPost μX bX o E :=
  postDep_prod_eq_labelPost_of_factor μX μV _ bX 1 K o h (fun _ _ => (mul_one _).symm) hother
    hbX (by simpa using hK) (by simpa using hZ0) (by simpa using hZt) E

/-- **The environment is updated by ordinary Bayes.** Under the hypotheses of
`postDep_liftEnv_eq_labelPost`, with the label normaliser `∫⁻ x, bX.sel x o ∂μX` neither `0`
nor `∞`, the posterior on an environment event `univ ×ˢ F` is the Bayesian posterior with
likelihood `K · o h`. -/
theorem postDep_liftEnv_univ_prod
    (hother : ∀ v o', o' ≠ o → K v o' h = 0)
    (hbX : AEMeasurable (fun x => bX.sel x o) μX) (hK : AEMeasurable (fun v => K v o h) μV)
    (hZ0 : ∫⁻ x, bX.sel x o ∂μX ≠ 0) (hZt : ∫⁻ x, bX.sel x o ∂μX ≠ ∞) (F : Set V) :
    postDep (μX.prod μV) bX.liftEnv (fun w => K w.2) h (Set.univ ×ˢ F) =
      bayesPost μV (fun v => K v o h) F := by
  have j := jointDep_prod_eq_of_factor μX μV bX.liftEnv bX 1 K o h
    (fun _ _ => (mul_one _).symm) hother hbX (by simpa using hK)
  rw [postDep, ← Set.univ_prod_univ, j, j, Measure.restrict_univ, Measure.restrict_univ,
    ENNReal.mul_div_mul_left _ _ hZ0 hZt, bayesPost]
  simp only [Pi.one_apply, one_mul]

end Factorised

/-! ## Two-outcome experiments -/

/-- The fair coin on `Bool` (`true` is heads), as counting measure. -/
noncomputable def fairBool : Measure Bool := Measure.dirac true + Measure.dirac false

/-- On `Bool`, the label posterior of heads is `sel true / (sel true + sel false)`. -/
theorem labelPost_fairBool (b : Bridge Bool O) (o : O) :
    labelPost fairBool b o {true} = b.sel true o / (b.sel true o + b.sel false o) := by
  simp [labelPost, fairBool]

lemma inv_one_add_inv_two_ne_inv_two : ((1 : ℝ≥0∞) + 2⁻¹)⁻¹ ≠ 2⁻¹ := by
  intro h
  have h' := congrArg (·⁻¹) h
  simp only [inv_inv] at h'
  have hlt : (1 : ℝ≥0∞) + 2⁻¹ < 1 + 1 :=
    ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  rw [one_add_one_eq_two] at hlt
  exact hlt.ne h'

/-! ### A non-vacuous instance: validated physics, magic worlds, improper prior

Experiment `X = Bool` (fair coin, `true` = heads). Observers `O = Bool`: `true` is the subject,
`false` a second observer who exists on tails only. Census bridge: the subject has weight `1`
on heads and `1/2` on tails. Environment `V = ℝ`, a physical constant with the (improper)
Lebesgue prior. The subject's history has weight `2` when the constant lies in `[0, 1]`,
`1` when it lies in `(1, 2]`, and `0` otherwise: outside `[0, 2]` are the magic worlds in
which this history could not have happened. -/

/-- The census bridge of the two-outcome experiment (tails has a second observer). -/
noncomputable def censusBool : Bridge Bool Bool :=
  ⟨fun x o => bif o then (bif x then 1 else 2⁻¹) else (bif x then 0 else 2⁻¹)⟩

/-- The subject's life weight: depends on physics, vanishes on magic worlds; the other
observer never has this history. -/
noncomputable def physicsLife : ℝ → Bool → Unit → ℝ≥0∞ := fun v o _ =>
  bif o then (Set.Icc (0 : ℝ) 1).indicator 1 v + (Set.Icc (0 : ℝ) 2).indicator 1 v else 0

/-- The magic worlds: physics in which the subject's history has weight `0`. -/
def magicWorlds : Set ℝ := (Set.Icc 0 2)ᶜ

/-- Under the improper prior the magic worlds have infinite prior weight. -/
theorem volume_magicWorlds : volume magicWorlds = ∞ :=
  measure_mono_top (s₁ := Set.Ioi 2) (fun v (hv : 2 < v) (h : v ∈ Set.Icc 0 2) => (not_le.2 hv) h.2)
    Real.volume_Ioi

theorem physicsLife_other (v : ℝ) (o' : Bool) (ho : o' ≠ true) : physicsLife v o' () = 0 := by
  simp [physicsLife, Bool.eq_false_iff.2 ho]

theorem measurable_physicsLife : Measurable fun v => physicsLife v true () :=
  (measurable_const.indicator measurableSet_Icc).add (measurable_const.indicator measurableSet_Icc)

theorem lintegral_physicsLife : ∫⁻ v, physicsLife v true () = 3 := by
  simp only [physicsLife, Bool.cond_true]
  rw [lintegral_add_left (measurable_one.indicator measurableSet_Icc),
    lintegral_indicator_one measurableSet_Icc, lintegral_indicator_one measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc]
  norm_num

theorem physicsLife_nonconst : physicsLife 0 true () ≠ physicsLife 2 true () := by
  simp [physicsLife]

/-- **The instance.** The posterior on heads is the label posterior of the census bridge,
`(1 + 1/2)⁻¹ = 2/3`, although the history's likelihood varies with the physics. -/
theorem postDep_liftEnv_physicsLife :
    postDep (fairBool.prod volume) censusBool.liftEnv (fun w => physicsLife w.2) ()
      ({true} ×ˢ Set.univ) = (1 + 2⁻¹)⁻¹ := by
  rw [postDep_liftEnv_eq_labelPost fairBool volume censusBool physicsLife true ()
    physicsLife_other (by fun_prop) measurable_physicsLife.aemeasurable
    (by rw [lintegral_physicsLife]; norm_num) (by rw [lintegral_physicsLife]; norm_num),
    labelPost_fairBool]
  simp [censusBool]

/-- In the same instance, the magic worlds have posterior `0`: validation did shed them. -/
theorem postDep_liftEnv_magicWorlds :
    postDep (fairBool.prod volume) censusBool.liftEnv (fun w => physicsLife w.2) ()
      (Set.univ ×ˢ magicWorlds) = 0 := by
  rw [postDep_liftEnv_univ_prod fairBool volume censusBool physicsLife true ()
    physicsLife_other (by fun_prop) measurable_physicsLife.aemeasurable
    (by simp [fairBool, censusBool]) (by simp [fairBool, censusBool]), bayesPost]
  rw [magicWorlds, setLIntegral_congr_fun measurableSet_Icc.compl (g := fun _ => 0)
    fun v hv => ?_, lintegral_zero, ENNReal.zero_div]
  have h1 : v ∉ Set.Icc (0 : ℝ) 1 := fun h => hv ⟨h.1, h.2.trans (by norm_num)⟩
  simp [physicsLife, Set.indicator_of_notMem h1, Set.indicator_of_notMem hv]

/-! ### Without independence the cancellation fails -/

/-- A prior on `coin × environment` with fair marginals (`map_fst_correlatedPrior`,
`map_snd_correlatedPrior`) under which the environment equals the coin. -/
noncomputable def correlatedPrior : Measure (Bool × Bool) :=
  Measure.dirac (true, true) + Measure.dirac (false, false)

theorem map_fst_correlatedPrior : correlatedPrior.map Prod.fst = fairBool := by
  simp [correlatedPrior, fairBool, Measure.map_add _ _ measurable_fst,
    Measure.map_dirac' measurable_fst]

theorem map_snd_correlatedPrior : correlatedPrior.map Prod.snd = fairBool := by
  simp [correlatedPrior, fairBool, Measure.map_add _ _ measurable_snd,
    Measure.map_dirac' measurable_snd]

/-- The single-observer bridge with weight `1`. -/
def unitBridge (X : Type*) : Bridge X Unit := ⟨fun _ _ => 1⟩

/-- A life weight that is twice as large in environment `true` as in environment `false`. -/
noncomputable def boolLife : Bool → Unit → Unit → ℝ≥0∞ := fun v _ _ => bif v then 1 else 2⁻¹

/-- **A correlated prior breaks the cancellation.** The bridge depends on the coin only, the
life on the environment only, the marginals are fair, and the history is exclusive; but
since the environment is correlated with the coin, the posterior on heads is `2/3`, not the
label posterior `1/2`. -/
theorem postDep_correlatedPrior_ne_labelPost :
    postDep correlatedPrior (unitBridge Bool).liftEnv (fun w => boolLife w.2) ()
        ({true} ×ˢ Set.univ) = (1 + 2⁻¹)⁻¹ ∧
      labelPost (correlatedPrior.map Prod.fst) (unitBridge Bool) () {true} = 2⁻¹ ∧
      (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ 2⁻¹ := by
  refine ⟨?_, ?_, inv_one_add_inv_two_ne_inv_two⟩
  · rw [postDep, jointDep, jointDep, lintegral_restrict_fintype, Measure.restrict_univ,
      lintegral_fintype]
    simp [correlatedPrior, Fintype.sum_prod_type, boolLife, Bridge.liftEnv, unitBridge]
  · rw [map_fst_correlatedPrior, labelPost_fairBool]
    simp [unitBridge, one_add_one_eq_two]

/-- **A life that depends on the experiment breaks the cancellation**, even under a product
prior (trivial environment `Unit`). -/
theorem postDep_lifeOnCoin_ne_labelPost :
    postDep (fairBool.prod (Measure.dirac ())) (unitBridge Bool).liftEnv
        (fun w => boolLife w.1) () ({true} ×ˢ Set.univ) = (1 + 2⁻¹)⁻¹ ∧
      labelPost fairBool (unitBridge Bool) () {true} = 2⁻¹ ∧
      (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ 2⁻¹ := by
  refine ⟨?_, ?_, inv_one_add_inv_two_ne_inv_two⟩
  · rw [postDep, jointDep, jointDep, Measure.restrict_univ, ← Measure.prod_restrict,
      Measure.restrict_univ, lintegral_prod _ (measurable_of_countable _).aemeasurable,
      lintegral_prod _ (measurable_of_countable _).aemeasurable]
    simp [fairBool, boolLife, Bridge.liftEnv, unitBridge]
  · rw [labelPost_fairBool]
    simp [unitBridge, one_add_one_eq_two]

end SOA.General
