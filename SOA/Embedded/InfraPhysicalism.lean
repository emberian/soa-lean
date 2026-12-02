import SOA.Papers.Mariven.MultiplicityPumping
import SOA.Solomonoff.BridgeMixture
import SOA.Solomonoff.Complexity

set_option autoImplicit false

/-!
# Infra-Bayesian physicalism, the bridge transform, and multiplicity invariance

Kosoy and Appel (*Infra-Bayesian physicalism: a formal theory of naturalized induction*, 2021)
reformulate embedded agency without Cartesian agent–environment boundaries or anthropic
observer-locator priors. Instead of pairing a world description with an explicit index selecting one
physical subsystem among `2^L` candidates, a physical hypothesis is an **infra-measure**
(`InfraDist` / `InfraMeasure`): a nonempty family of subprobability-measure and Nirvāṇa-offset pairs
`(m, b)` evaluated by a concave lower-envelope expectation functional
`H.eval f = ⨅ (m, b) ∈ H, (∫ f dm + b)`.

Conditioning on an agent policy `π : Inp → Out` implemented by physical computation `G` is performed
by the **bridge transform** (`Bridge.transform` / `bridgeTransform`): every world `w` in which `G`
physically executes an input–output pair `(inp, out)` violating `π inp = out` is logically refuted
and mapped to Nirvāṇa utility `1`, shifting its measure mass `m(Cᶜ)` into the offset `b + m(Cᶜ)` so
that unit-sum normalization `m(univ) + b = 1` is preserved identically.

## Main definitions

* `BoundedMeasurable`: bounded measurable real-valued payoffs `X → ℝ`.
* `InfraPair X`, `InfraDist X` (`InfraMeasure X`): subprobability-plus-offset pairs `(m, b)` with
  `m(univ) ≤ 1`, `0 ≤ b`, and concave lower-envelope expectation `InfraDist.eval`.
* `InfraDist.IsCrisp`, `InfraDist.IsGrounded`, `InfraDist.IsUnitSum`: crisp probability-mass
  infradistributions (`m(univ) = 1`), grounded penalties (`⨅ b = 0`), and Nirvāṇa-normalized
  `a`-infradistributions (`m.real univ + b = 1`).
* `InfraDist.dualPenalty`: Legendre–Fenchel conjugate penalty `c*(μ) = ⨆_f (H.eval f - ∫ f dμ)` over
  bounded measurable payoffs.
* `InfraDist.mix`, `universalInfraPrior`: binary convex mixtures and countable `PrefixMachine`
  universal infra-priors weighting law `i` by `2^{-KP(i)}` with Kraft slack routed to Nirvāṇa.
* `Bridge`, `Bridge.Consistent`, `Bridge.payoff`, `Bridge.transform` (`bridgeTransform`): physical
  computation execution relations and the updateless logical bridge transform `Bridge → InfraMeasure`.
* `NewcombProblem`, `newcombBridge`, `newcombInfraDist`: physicalist Newcomb decision problem with
  predictor simulation of `G`.

## Main results

* `InfraDist.eval_mono`, `InfraDist.eval_concave`, `InfraDist.eval_add_const_of_isCrisp`,
  `InfraDist.eval_const_one_of_unitSum`, `nirvana_not_shift_equivariant`: monotonicity, concavity,
  crisp constant-shift equivariance, Nirvāṇa invariance `H.eval (const 1) = 1`, and sharpness test
  showing non-crisp Nirvāṇa states violate full constant-shift equivariance.
* `InfraDist.eval_eq_iInf_dualPenalty`, `InfraDist.dualPenalty_singleton_eq`,
  `InfraDist.dualPenalty_closed_epigraph`: exact Legendre–Fenchel biconjugate representation
  `H.eval f = ⨅ p ∈ H, (∫ f dp.m + H.dualPenalty p.m)`, exact offset recovery on singletons, and
  lower-semicontinuous epigraph closedness under bounded-measurable convergence.
* `Bridge.transform_isUnitSum`, `Bridge.nirvana_invariant`, `Bridge.eval_transform_eq`: unit-sum
  preservation, Nirvāṇa invariance, and the fundamental identity
  `(B.transform H G π).eval u = H.eval (B.payoff G π u)`.
* `dominance_without_locator_cost`, `loss_bridgeTransform_universalInfraPrior`,
  `cartesian_locator_penalty_contrast`: universal infra-prior dominance with **zero bridge/locator
  complexity penalty** (`2^{-KP(i_true)}` independent of subsystem count `2^L`), contrasted with the
  inevitable `≤ 2^{-L}` Kraft pigeonhole penalty of Cartesian `(law, locator)` codes.
* `zero_copies_zero_leverage`, `existence_weighted_leverage`, `pumping_zero_leverage`,
  `stochastic_spam_leverage_decay`: decision leverage scales
  with the probability that `G` exists rather than copy multiplicity; exhaustive Bubble-Chamber copy
  pumping collapses to Nirvāṇa `1` with zero strategic distortion; independent noisy copy spam
  decays exponentially as `≤ 2^{-N}`.
* `newcomb_cdt_pointwise_twoBox`, `newcomb_udt_oneBox_optimal`: in `NewcombProblem`, two-boxing
  strictly dominates one-boxing holding the prediction fixed, whereas updateless `bridgeTransform`
  evaluation strictly selects one-boxing as globally optimal over all policies `π : Unit → Bool`.

## References

* Vanessa Kosoy and Alexander Appel, *Infra-Bayesian physicalism: a formal theory of naturalized
  induction*, Alignment Forum / MIRI Technical Report (2021).
* Vanessa Kosoy, *Infra-Bayesianism unwrapped* (2020).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Embedded

open SOA.Solomonoff (PrefixMachine twoPowNeg twoPowNeg_antitone twoPowNeg_ne_top
  tsum_twoPowNeg_KU_le_one)

/-! ### Bounded measurable payoffs and infra-measures -/

/-- A payoff `f : X → ℝ` is bounded and measurable if it is measurable and uniformly bounded in
absolute value by some `M ≥ 0`. -/
def BoundedMeasurable {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M

namespace BoundedMeasurable

variable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}

theorem const (c : ℝ) : BoundedMeasurable (fun _ : X => c) :=
  ⟨measurable_const, |c|, abs_nonneg c, fun _ => le_rfl⟩

theorem zero : BoundedMeasurable (fun _ : X => (0 : ℝ)) := const 0

theorem one : BoundedMeasurable (fun _ : X => (1 : ℝ)) := const 1

theorem add (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x + g x) := by
  obtain ⟨hmf, M₁, hM₁, hb₁⟩ := hf
  obtain ⟨hmg, M₂, hM₂, hb₂⟩ := hg
  exact ⟨hmf.add hmg, M₁ + M₂, add_nonneg hM₁ hM₂,
    fun x => (abs_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))⟩

theorem sub (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x - g x) := by
  obtain ⟨hmf, M₁, hM₁, hb₁⟩ := hf
  obtain ⟨hmg, M₂, hM₂, hb₂⟩ := hg
  exact ⟨hmf.sub hmg, M₁ + M₂, add_nonneg hM₁ hM₂,
    fun x => (abs_sub _ _).trans (add_le_add (hb₁ x) (hb₂ x))⟩

theorem const_mul (c : ℝ) (hf : BoundedMeasurable f) :
    BoundedMeasurable (fun x => c * f x) := by
  obtain ⟨hmf, M, hM, hb⟩ := hf
  refine ⟨measurable_const.mul hmf, |c| * M, mul_nonneg (abs_nonneg c) hM, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)

theorem of_unitInterval (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    BoundedMeasurable f :=
  ⟨hf_meas, 1, zero_le_one, fun x => abs_le.2 ⟨by linarith [hf0 x], hf1 x⟩⟩

theorem integrable (hf : BoundedMeasurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨hmf, M, _, hb⟩ := hf
  refine Integrable.of_bound hmf.aestronglyMeasurable M (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hb x

end BoundedMeasurable

/-- A single credal point `(m, b)` of an infra-measure: a finite subprobability measure `m`
(`m(univ) ≤ 1`) paired with a nonnegative Nirvāṇa offset `b ≥ 0`. -/
structure InfraPair (X : Type*) [MeasurableSpace X] where
  /-- Subprobability measure component. -/
  m : Measure X
  /-- Finiteness witness for `m`. -/
  finite : IsFiniteMeasure m := by infer_instance
  /-- Subprobability bound `m(univ) ≤ 1`. -/
  subprob : m Set.univ ≤ 1
  /-- Nonnegative Nirvāṇa utility offset. -/
  b : ℝ
  /-- Nonnegativity of `b`. -/
  b_nonneg : 0 ≤ b

attribute [instance] InfraPair.finite

namespace InfraPair

variable {X : Type*} [MeasurableSpace X]

/-- Affine expectation of `f` at a single `(m, b)` pair: `∫ f dm + b`. -/
noncomputable def eval (p : InfraPair X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂p.m + p.b

@[simp] theorem eval_mk (m : Measure X) (hfin : IsFiniteMeasure m) (hsub : m Set.univ ≤ 1)
    (b : ℝ) (hb : 0 ≤ b) (f : X → ℝ) :
    (⟨m, hfin, hsub, b, hb⟩ : InfraPair X).eval f = ∫ x, f x ∂m + b := rfl

theorem real_univ_le_one (p : InfraPair X) : p.m.real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top p.subprob).trans_eq ENNReal.toReal_one

theorem real_univ_nonneg (p : InfraPair X) : 0 ≤ p.m.real Set.univ :=
  measureReal_nonneg

@[simp] theorem eval_const (p : InfraPair X) (c : ℝ) :
    p.eval (fun _ => c) = p.m.real Set.univ * c + p.b := by
  simp [eval, smul_eq_mul]

@[simp] theorem eval_const_one (p : InfraPair X) :
    p.eval (fun _ => 1) = p.m.real Set.univ + p.b := by
  simp [eval]

@[simp] theorem eval_zero (p : InfraPair X) :
    p.eval (fun _ => 0) = p.b := by
  simp [eval]

theorem eval_mono (p : InfraPair X) {f g : X → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (hfg : ∀ x, f x ≤ g x) :
    p.eval f ≤ p.eval g :=
  add_le_add_left (integral_mono (hf.integrable p.m) (hg.integrable p.m) hfg) p.b

theorem eval_affine (p : InfraPair X) {f g : X → ℝ} {t : ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    p.eval (fun x => t * f x + (1 - t) * g x) = t * p.eval f + (1 - t) * p.eval g := by
  have h1 : Integrable (fun x => t * f x) p.m := (hf.integrable p.m).const_mul t
  have h2 : Integrable (fun x => (1 - t) * g x) p.m := (hg.integrable p.m).const_mul (1 - t)
  have hint : ∫ x, (t * f x + (1 - t) * g x) ∂p.m =
      t * ∫ x, f x ∂p.m + (1 - t) * ∫ x, g x ∂p.m := by
    calc ∫ x, (t * f x + (1 - t) * g x) ∂p.m
        = ∫ x, t * f x ∂p.m + ∫ x, (1 - t) * g x ∂p.m := integral_add h1 h2
      _ = t * ∫ x, f x ∂p.m + (1 - t) * ∫ x, g x ∂p.m := by
          rw [integral_const_mul, integral_const_mul]
  rw [eval, eval, eval, hint]
  ring

/-- Pure Nirvāṇa pair `(0, 1)`: zero measure mass, offset `1`. -/
noncomputable def nirvana (X : Type*) [MeasurableSpace X] : InfraPair X where
  m := 0
  finite := inferInstance
  subprob := by simp
  b := 1
  b_nonneg := zero_le_one

@[simp] theorem nirvana_eval {X : Type*} [MeasurableSpace X] (f : X → ℝ) :
    (nirvana X).eval f = 1 := by
  simp [nirvana]

/-- Crisp Dirac point-mass pair `(δ_x, 0)` at `x : X`. -/
noncomputable def dirac {X : Type*} [MeasurableSpace X] (x : X) : InfraPair X where
  m := Measure.dirac x
  finite := inferInstance
  subprob := by simp
  b := 0
  b_nonneg := le_rfl

@[simp] theorem dirac_m {X : Type*} [MeasurableSpace X] (x : X) :
    (dirac x).m = Measure.dirac x := rfl

@[simp] theorem dirac_b {X : Type*} [MeasurableSpace X] (x : X) :
    (dirac x).b = 0 := rfl

@[simp] theorem eval_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) (f : X → ℝ) :
    (dirac x).eval f = f x := by
  simp [dirac]

end InfraPair

/-- An **infra-distribution** (or **infra-measure**, Kosoy & Appel 2021) on a measurable space `X`:
a nonempty carrier of `(m, b)` subprobability-offset pairs evaluated via their concave lower
envelope `⨅ p ∈ carrier, (∫ f dp.m + p.b)`. -/
structure InfraDist (X : Type*) [MeasurableSpace X] where
  /-- Nonempty credal carrier of `(m, b)` pairs. -/
  carrier : Set (InfraPair X)
  /-- Nonemptiness of the carrier. -/
  nonempty : carrier.Nonempty

/-- Alias matching Kosoy–Appel's `InfraMeasure` terminology. -/
abbrev InfraMeasure (X : Type*) [MeasurableSpace X] := InfraDist X

namespace InfraDist

variable {X : Type*} [MeasurableSpace X]

instance (H : InfraDist X) : Nonempty H.carrier := H.nonempty.to_subtype

/-- Concave lower-envelope expectation functional `H.eval f = ⨅ p ∈ H.carrier, (∫ f dp.m + p.b)`. -/
noncomputable def eval (H : InfraDist X) (f : X → ℝ) : ℝ :=
  ⨅ p : H.carrier, p.1.eval f

/-- Singleton infra-measure generated by one `InfraPair`. -/
def singleton (p : InfraPair X) : InfraDist X where
  carrier := {p}
  nonempty := ⟨p, rfl⟩

@[simp] theorem eval_singleton (p : InfraPair X) (f : X → ℝ) :
    (singleton p).eval f = p.eval f := by
  unfold eval singleton
  have hbdd : BddBelow (Set.range fun q : ({p} : Set (InfraPair X)) => q.1.eval f) := by
    refine ⟨p.eval f, ?_⟩
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact le_rfl
  refine le_antisymm (ciInf_le hbdd ⟨p, rfl⟩) (le_ciInf fun ⟨q, hq⟩ => ?_)
  rw [Set.mem_singleton_iff] at hq
  subst hq
  exact le_rfl

/-- Pure Nirvāṇa infra-measure `{(0, 1)}`, evaluating every payoff identically to `1`. -/
noncomputable def pureNirvana (X : Type*) [MeasurableSpace X] : InfraDist X :=
  singleton (InfraPair.nirvana X)

@[simp] theorem eval_pureNirvana (f : X → ℝ) :
    (pureNirvana X).eval f = 1 := by
  simp [pureNirvana]

theorem bddBelow_eval_range (H : InfraDist X) {f : X → ℝ} (hf : BoundedMeasurable f) :
    BddBelow (Set.range fun p : H.carrier => p.1.eval f) := by
  have ⟨_, M, hM0, hb⟩ := hf
  refine ⟨-M, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h1 : -M ≤ p.1.m.real Set.univ * (-M) := by
    nlinarith [p.1.real_univ_le_one, p.1.real_univ_nonneg]
  have h2 : p.1.m.real Set.univ * (-M) ≤ ∫ x, f x ∂p.1.m := by
    have hconst : ∫ _ : X, (-M) ∂p.1.m = p.1.m.real Set.univ * (-M) := by
      simp [smul_eq_mul]
    rw [← hconst]
    exact integral_mono (integrable_const _) (hf.integrable p.1.m) fun x => neg_le_of_abs_le (hb x)
  exact h1.trans (h2.trans (le_add_of_nonneg_right p.1.b_nonneg))

theorem eval_le_of_mem (H : InfraDist X) {p : InfraPair X} (hp : p ∈ H.carrier)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    H.eval f ≤ p.eval f :=
  ciInf_le (H.bddBelow_eval_range hf) ⟨p, hp⟩

theorem le_eval_iff (H : InfraDist X) {c : ℝ} {f : X → ℝ} (hf : BoundedMeasurable f) :
    c ≤ H.eval f ↔ ∀ p ∈ H.carrier, c ≤ p.eval f :=
  ⟨fun hc _ hp => hc.trans (H.eval_le_of_mem hp hf), fun h => le_ciInf fun p => h p.1 p.2⟩

/-- **Monotonicity**: pointwise dominance `f ≤ g` implies `H.eval f ≤ H.eval g`. -/
theorem eval_mono (H : InfraDist X) {f g : X → ℝ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) (hfg : ∀ x, f x ≤ g x) :
    H.eval f ≤ H.eval g :=
  le_ciInf fun p => (H.eval_le_of_mem p.2 hf).trans (p.1.eval_mono hf hg hfg)

/-- **Concavity**: `H.eval` is concave on bounded measurable payoffs. -/
theorem eval_concave (H : InfraDist X) {f g : X → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    t * H.eval f + (1 - t) * H.eval g ≤ H.eval (fun x => t * f x + (1 - t) * g x) := by
  refine le_ciInf fun p => ?_
  rw [p.1.eval_affine hf hg]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (H.eval_le_of_mem p.2 hf) ht0)
    (mul_le_mul_of_nonneg_left (H.eval_le_of_mem p.2 hg) (sub_nonneg.2 ht1))

/-! ### Crispness, unit-sum normalization, and Nirvāṇa invariance -/

/-- An infra-measure is **crisp** if every `(m, b)` in its carrier is a full probability measure
(`m(univ) = 1`). -/
def IsCrisp (H : InfraDist X) : Prop :=
  ∀ p ∈ H.carrier, p.m Set.univ = 1

/-- An infra-measure is **grounded** if `⨅ p ∈ H.carrier, p.b = 0`. -/
def IsGrounded (H : InfraDist X) : Prop :=
  ⨅ p : H.carrier, p.1.b = 0

/-- An infra-measure is **unit-sum normalized** (Kosoy–Appel `a`-infradistribution with `a = 1`)
if every `(m, b)` in its carrier satisfies `m.real univ + b = 1`, equivalently `p.eval 1 = 1`. -/
def IsUnitSum (H : InfraDist X) : Prop :=
  ∀ p ∈ H.carrier, p.m.real Set.univ + p.b = 1

theorem offset_le_one_of_unitSum {H : InfraDist X} (hU : H.IsUnitSum)
    {p : InfraPair X} (hp : p ∈ H.carrier) : p.b ≤ 1 := by
  linarith [hU p hp, p.real_univ_nonneg]

/-- **Crisp Shift Equivariance**: if `H.IsCrisp`, `H.eval (f + c) = H.eval f + c` for every real
constant `c : ℝ`. -/
theorem eval_add_const_of_isCrisp (H : InfraDist X) (hCrisp : H.IsCrisp)
    {f : X → ℝ} (hf : BoundedMeasurable f) (c : ℝ) :
    H.eval (fun x => f x + c) = H.eval f + c := by
  have hp_shift : ∀ p : H.carrier, p.1.eval (fun x => f x + c) = p.1.eval f + c := by
    intro p
    have huniv : p.1.m.real Set.univ = 1 := by
      rw [measureReal_def, hCrisp p.1 p.2, ENNReal.toReal_one]
    rw [InfraPair.eval, InfraPair.eval, integral_add (hf.integrable p.1.m) (integrable_const c)]
    simp [smul_eq_mul, huniv]
    ring
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun p => ?_
    rw [sub_le_iff_le_add, ← hp_shift p]
    exact H.eval_le_of_mem p.2 (hf.add (BoundedMeasurable.const c))
  · refine le_ciInf fun p => ?_
    rw [hp_shift p]
    exact add_le_add_left (H.eval_le_of_mem p.2 hf) c

theorem eval_const_of_isCrisp_isGrounded (H : InfraDist X)
    (hCrisp : H.IsCrisp) (hGround : H.IsGrounded) (c : ℝ) :
    H.eval (fun _ => c) = c := by
  have hzero : H.eval (fun _ => (0 : ℝ)) = 0 := by
    simpa [eval, IsGrounded] using hGround
  have := H.eval_add_const_of_isCrisp hCrisp BoundedMeasurable.zero c
  simpa [hzero] using this

/-- **Nirvāṇa Invariance (`eval_const_one_of_unitSum`)**: every unit-sum infra-measure assigns
exact expectation `1` to the constant Nirvāṇa payoff `1`. -/
theorem eval_const_one_of_unitSum (H : InfraDist X) (hU : H.IsUnitSum) :
    H.eval (fun _ => 1) = 1 := by
  have h1 : ∀ p : H.carrier, p.1.eval (fun _ => 1) = 1 := fun p => by
    rw [InfraPair.eval_const_one, hU p.1 p.2]
  simp_rw [eval, h1]
  exact ciInf_const

/-- Subadditivity under nonnegative constant shifts on arbitrary subprobability infra-measures. -/
theorem eval_add_const_le_of_nonneg (H : InfraDist X) {f : X → ℝ} (hf : BoundedMeasurable f)
    {c : ℝ} (hc : 0 ≤ c) :
    H.eval (fun x => f x + c) ≤ H.eval f + c := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun p => ?_
  rw [sub_le_iff_le_add]
  refine (H.eval_le_of_mem p.2 (hf.add (BoundedMeasurable.const c))).trans ?_
  rw [InfraPair.eval, InfraPair.eval, integral_add (hf.integrable p.1.m) (integrable_const c)]
  simp only [integral_const, smul_eq_mul]
  nlinarith [p.1.real_univ_le_one]

/-- **Sharpness / Negative Test (`nirvana_not_shift_equivariant`)**: `pureNirvana` is unit-sum
normalized (`m(univ) + b = 0 + 1 = 1`) and Nirvāṇa-invariant (`eval 1 = 1`), yet violates crisp
constant-shift equivariance: `eval (0 + 2) = 1 ≠ eval 0 + 2 = 3`. -/
theorem nirvana_not_shift_equivariant (X : Type*) [MeasurableSpace X] :
    (pureNirvana X).IsUnitSum ∧
    (pureNirvana X).eval (fun _ => 1) = 1 ∧
    (pureNirvana X).eval (fun _ => (0 : ℝ) + 2) ≠
      (pureNirvana X).eval (fun _ => (0 : ℝ)) + 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [pureNirvana, singleton] at hp
    subst hp
    simp [InfraPair.nirvana]
  · simp
  · simp

/-! ### Lower-semicontinuous Legendre–Fenchel representation over credal `(m, b)` pairs -/

/-- **Legendre–Fenchel Dual Penalty (`dualPenalty`)**: for an infra-measure `H` and measure `μ`,
`H.dualPenalty μ = ⨆ f : BoundedMeasurable, (H.eval f - ∫ f dμ)` is the minimal offset `b`
compatible with `(μ, b)` dominating `H.eval`. -/
noncomputable def dualPenalty (H : InfraDist X) (μ : Measure X) : ℝ :=
  ⨆ f : {f : X → ℝ // BoundedMeasurable f}, (H.eval f.1 - ∫ x, f.1 x ∂μ)

instance : Nonempty {f : X → ℝ // BoundedMeasurable f} :=
  ⟨⟨fun _ => 0, BoundedMeasurable.zero⟩⟩

theorem bddAbove_dualPenalty_range (H : InfraDist X) {p : InfraPair X} (hp : p ∈ H.carrier) :
    BddAbove (Set.range fun f : {f : X → ℝ // BoundedMeasurable f} =>
      H.eval f.1 - ∫ x, f.1 x ∂p.m) := by
  refine ⟨p.b, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hle := H.eval_le_of_mem hp f.2
  rw [InfraPair.eval] at hle
  linarith

/-- **Weak Fenchel Duality**: for every `(m, b) ∈ H.carrier`, `H.dualPenalty m ≤ b`. -/
theorem dualPenalty_le_offset (H : InfraDist X) {p : InfraPair X} (hp : p ∈ H.carrier) :
    H.dualPenalty p.m ≤ p.b := by
  refine ciSup_le fun f => ?_
  have hle := H.eval_le_of_mem hp f.2
  rw [InfraPair.eval] at hle
  linarith

theorem eval_sub_integral_le_dualPenalty (H : InfraDist X) {p : InfraPair X} (hp : p ∈ H.carrier)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    H.eval f - ∫ x, f x ∂p.m ≤ H.dualPenalty p.m :=
  le_ciSup (H.bddAbove_dualPenalty_range hp) ⟨f, hf⟩

/-- **Exact Legendre–Fenchel Biconjugation (`eval_eq_iInf_dualPenalty`)**: every bounded measurable
payoff `f` satisfies `H.eval f = ⨅ p ∈ H.carrier, (∫ f dp.m + H.dualPenalty p.m)`. -/
theorem eval_eq_iInf_dualPenalty (H : InfraDist X) {f : X → ℝ} (hf : BoundedMeasurable f) :
    H.eval f = ⨅ p : H.carrier, (∫ x, f x ∂p.1.m + H.dualPenalty p.1.m) := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p => ?_
    linarith [H.eval_sub_integral_le_dualPenalty p.2 hf]
  · have hbdd : BddBelow (Set.range fun p : H.carrier =>
        ∫ x, f x ∂p.1.m + H.dualPenalty p.1.m) := by
      refine ⟨H.eval f, ?_⟩
      rintro _ ⟨p, rfl⟩
      linarith [H.eval_sub_integral_le_dualPenalty p.2 hf]
    refine le_ciInf fun p => ?_
    exact (ciInf_le hbdd p).trans (add_le_add_right (H.dualPenalty_le_offset p.2) _)

/-- Exact offset recovery on singleton infra-measures: `(singleton p).dualPenalty p.m = p.b`. -/
theorem dualPenalty_singleton_eq (p : InfraPair X) :
    (singleton p).dualPenalty p.m = p.b := by
  refine le_antisymm ((singleton p).dualPenalty_le_offset rfl) ?_
  have h0 := (singleton p).eval_sub_integral_le_dualPenalty (p := p) rfl BoundedMeasurable.zero
  simpa using h0

/-- **Lower Semicontinuity / Closed Epigraph of `dualPenalty`**: as a pointwise supremum of affine
functionals `μ ↦ H.eval f - ∫ f dμ`, the sublevel sets `{μ | H.dualPenalty μ ≤ C}` are closed under
bounded-measurable convergence of integrals. -/
theorem dualPenalty_closed_epigraph (H : InfraDist X) (μ_seq : ℕ → Measure X) (μ : Measure X)
    {C : ℝ}
    (hlevel : ∀ n (f : {f : X → ℝ // BoundedMeasurable f}),
      H.eval f.1 - ∫ x, f.1 x ∂(μ_seq n) ≤ C)
    (hconv : ∀ f : {f : X → ℝ // BoundedMeasurable f},
      Tendsto (fun n => ∫ x, f.1 x ∂(μ_seq n)) atTop (𝓝 (∫ x, f.1 x ∂μ))) :
    H.dualPenalty μ ≤ C := by
  refine ciSup_le fun f => ?_
  have ht : Tendsto (fun n => H.eval f.1 - ∫ x, f.1 x ∂(μ_seq n))
      atTop (𝓝 (H.eval f.1 - ∫ x, f.1 x ∂μ)) :=
    (tendsto_const_nhds (x := H.eval f.1)).sub (hconv f)
  exact le_of_tendsto ht (Eventually.of_forall fun n => hlevel n f)

/-! ### Binary convex mixtures and countable prefix-machine mixtures -/

/-- Binary convex combination of two `InfraPair`s with weight `t ∈ [0, 1]`. -/
noncomputable def mixPair (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p₁ p₂ : InfraPair X) : InfraPair X :=
  let m' : Measure X := ENNReal.ofReal t • p₁.m + ENNReal.ofReal (1 - t) • p₂.m
  have hsub : m' Set.univ ≤ 1 := by
    dsimp only [m']
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    calc ENNReal.ofReal t * p₁.m Set.univ + ENNReal.ofReal (1 - t) * p₂.m Set.univ
        ≤ ENNReal.ofReal t * 1 + ENNReal.ofReal (1 - t) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left p₁.subprob zero_le)
            (mul_le_mul_of_nonneg_left p₂.subprob zero_le)
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add ht0 (sub_nonneg.2 ht1),
            add_sub_cancel, ENNReal.ofReal_one]
  { m := m'
    finite := ⟨lt_of_le_of_lt hsub ENNReal.one_lt_top⟩
    subprob := hsub
    b := t * p₁.b + (1 - t) * p₂.b
    b_nonneg := add_nonneg (mul_nonneg ht0 p₁.b_nonneg)
      (mul_nonneg (sub_nonneg.2 ht1) p₂.b_nonneg) }

theorem eval_mixPair (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p₁ p₂ : InfraPair X) {f : X → ℝ} (hf : BoundedMeasurable f) :
    (mixPair t ht0 ht1 p₁ p₂).eval f = t * p₁.eval f + (1 - t) * p₂.eval f := by
  have hfin₁ : IsFiniteMeasure (ENNReal.ofReal t • p₁.m) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hfin₂ : IsFiniteMeasure (ENNReal.ofReal (1 - t) • p₂.m) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [mixPair, InfraPair.eval_mk, InfraPair.eval, InfraPair.eval,
    integral_add_measure (hf.integrable _) (hf.integrable _),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.2 ht1),
    smul_eq_mul, smul_eq_mul]
  ring

/-- Binary convex mixture `t H₁ + (1 - t) H₂` of two infra-measures. -/
noncomputable def mix (H₁ H₂ : InfraDist X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InfraDist X where
  carrier := Set.image2 (mixPair t ht0 ht1) H₁.carrier H₂.carrier
  nonempty := H₁.nonempty.image2 H₂.nonempty

theorem mix_isUnitSum {H₁ H₂ : InfraDist X} (h₁ : H₁.IsUnitSum) (h₂ : H₂.IsUnitSum)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (H₁.mix H₂ t ht0 ht1).IsUnitSum := by
  rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
  rw [← InfraPair.eval_const_one, eval_mixPair t ht0 ht1 p₁ p₂ BoundedMeasurable.one,
    InfraPair.eval_const_one, InfraPair.eval_const_one, h₁ p₁ hp₁, h₂ p₂ hp₂]
  ring

/-- **Exact Binary Mixture Expectation**: `(H₁.mix H₂ t).eval f = t * H₁.eval f + (1 - t) * H₂.eval f`. -/
theorem eval_mix (H₁ H₂ : InfraDist X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    (H₁.mix H₂ t ht0 ht1).eval f = t * H₁.eval f + (1 - t) * H₂.eval f := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨⟨p₁, hp₁⟩, hp₁_lt⟩ :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right (H₁.eval f) (half_pos hε))
    obtain ⟨⟨p₂, hp₂⟩, hp₂_lt⟩ :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right (H₂.eval f) (half_pos hε))
    have hmem : mixPair t ht0 ht1 p₁ p₂ ∈ (H₁.mix H₂ t ht0 ht1).carrier :=
      ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    calc (H₁.mix H₂ t ht0 ht1).eval f
        ≤ (mixPair t ht0 ht1 p₁ p₂).eval f :=
          (H₁.mix H₂ t ht0 ht1).eval_le_of_mem hmem hf
      _ = t * p₁.eval f + (1 - t) * p₂.eval f := eval_mixPair t ht0 ht1 p₁ p₂ hf
      _ ≤ t * (H₁.eval f + ε / 2) + (1 - t) * (H₂.eval f + ε / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁_lt.le ht0)
            (mul_le_mul_of_nonneg_left hp₂_lt.le (sub_nonneg.2 ht1))
      _ < t * H₁.eval f + (1 - t) * H₂.eval f + ε := by linarith
  · refine le_ciInf fun q => ?_
    obtain ⟨p₁, hp₁, p₂, hp₂, hq⟩ := q.2
    rw [← hq, eval_mixPair t ht0 ht1 p₁ p₂ hf]
    exact add_le_add (mul_le_mul_of_nonneg_left (H₁.eval_le_of_mem hp₁ hf) ht0)
      (mul_le_mul_of_nonneg_left (H₂.eval_le_of_mem hp₂ hf) (sub_nonneg.2 ht1))

end InfraDist

/-! ### Countable prefix-machine universal infra-prior -/

section UniversalInfraPrior

/-- **Kraft's Inequality for `PrefixMachine`**: `∑' i, 2^{-KP_V(i)} ≤ 1`. -/
theorem tsum_twoPowNeg_KP_le_one {α : Type} [Primcodable α] (V : PrefixMachine α) :
    ∑' i, twoPowNeg (V.KP i) ≤ 1 :=
  (tsum_le_tsum fun i => twoPowNeg_antitone (V.KU_toMono_le i)).trans
    (tsum_twoPowNeg_KU_le_one V.toMono)

/-- Real prefix-complexity weight `2^{-KP_V(i)} ∈ [0, 1]`. -/
noncomputable def kpWeight {α : Type} [Primcodable α] (V : PrefixMachine α) (i : α) : ℝ :=
  (twoPowNeg (V.KP i)).toReal

/-- Nonnegative Kraft slack `1 - ∑' i, 2^{-KP_V(i)} ≥ 0` routed to Nirvāṇa in a universal
infra-prior so that unit-sum normalization `m(univ) + b = 1` holds identically. -/
noncomputable def kraftSlack {α : Type} [Primcodable α] (V : PrefixMachine α) : ℝ :=
  1 - (∑' i, twoPowNeg (V.KP i)).toReal

theorem kpWeight_nonneg {α : Type} [Primcodable α] (V : PrefixMachine α) (i : α) :
    0 ≤ kpWeight V i :=
  ENNReal.toReal_nonneg

theorem summable_kpWeight {α : Type} [Primcodable α] (V : PrefixMachine α) :
    Summable (kpWeight V) :=
  ENNReal.summable_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_twoPowNeg_KP_le_one V))

theorem tsum_kpWeight_eq {α : Type} [Primcodable α] (V : PrefixMachine α) :
    ∑' i, kpWeight V i = (∑' i, twoPowNeg (V.KP i)).toReal :=
  (ENNReal.tsum_toReal_eq fun i => twoPowNeg_ne_top (V.KP i)).symm

theorem tsum_kpWeight_le_one {α : Type} [Primcodable α] (V : PrefixMachine α) :
    ∑' i, kpWeight V i ≤ 1 := by
  rw [tsum_kpWeight_eq]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (tsum_twoPowNeg_KP_le_one V)).trans_eq
    ENNReal.toReal_one

theorem kraftSlack_nonneg {α : Type} [Primcodable α] (V : PrefixMachine α) :
    0 ≤ kraftSlack V := by
  unfold kraftSlack
  linarith [tsum_kpWeight_le_one V, tsum_kpWeight_eq V]

theorem tsum_kpWeight_add_kraftSlack {α : Type} [Primcodable α] (V : PrefixMachine α) :
    (∑' i, kpWeight V i) + kraftSlack V = 1 := by
  rw [tsum_kpWeight_eq, kraftSlack]
  ring

/-- Countable prefix-weighted mixture of a family of `InfraPair`s with Kraft slack routed to `b`. -/
noncomputable def countableMixPair {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) (p : LawIdx → InfraPair X) : InfraPair X :=
  let m' : Measure X := Measure.sum (fun i => twoPowNeg (V.KP i) • (p i).m)
  have hsub : m' Set.univ ≤ 1 := by
    dsimp only [m']
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc ∑' i, (twoPowNeg (V.KP i) • (p i).m) Set.univ
        = ∑' i, twoPowNeg (V.KP i) * (p i).m Set.univ := by simp [smul_apply]
      _ ≤ ∑' i, twoPowNeg (V.KP i) * 1 :=
          tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (p i).subprob zero_le
      _ ≤ 1 := by simpa using tsum_twoPowNeg_KP_le_one V
  { m := m'
    finite := ⟨lt_of_le_of_lt hsub ENNReal.one_lt_top⟩
    subprob := hsub
    b := (∑' i, kpWeight V i * (p i).b) + kraftSlack V
    b_nonneg := add_nonneg
      (tsum_nonneg fun i => mul_nonneg (kpWeight_nonneg V i) (p i).b_nonneg)
      (kraftSlack_nonneg V) }

theorem eval_countableMixPair {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) (p : LawIdx → InfraPair X)
    (hb_le : ∀ i, (p i).b ≤ 1)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    (countableMixPair V p).eval f =
      (∑' i, kpWeight V i * (p i).eval f) + kraftSlack V := by
  have hint_sum : Integrable f (Measure.sum fun i => twoPowNeg (V.KP i) • (p i).m) :=
    have : IsFiniteMeasure (Measure.sum fun i => twoPowNeg (V.KP i) • (p i).m) :=
      (countableMixPair V p).finite
    hf.integrable _
  have hsum_int : Summable (fun i => ∫ x, f x ∂(twoPowNeg (V.KP i) • (p i).m)) :=
    (hasSum_integral_measure hint_sum).summable
  have hterm_eq : (fun i => ∫ x, f x ∂(twoPowNeg (V.KP i) • (p i).m)) =
      fun i => kpWeight V i * ∫ x, f x ∂(p i).m := by
    funext i
    rw [integral_smul_measure, smul_eq_mul, kpWeight]
  have hsum_int' : Summable (fun i => kpWeight V i * ∫ x, f x ∂(p i).m) :=
    hterm_eq ▸ hsum_int
  have hsum_b : Summable (fun i => kpWeight V i * (p i).b) :=
    (summable_kpWeight V).of_nonneg_of_le
      (fun i => mul_nonneg (kpWeight_nonneg V i) (p i).b_nonneg)
      (fun i => mul_le_of_le_one_right (kpWeight_nonneg V i) (hb_le i))
  rw [countableMixPair, InfraPair.eval_mk, integral_sum_measure hint_sum, hterm_eq, ← add_assoc,
    ← hsum_int'.tsum_add hsum_b]
  congr 1
  refine tsum_congr fun i => ?_
  rw [InfraPair.eval]
  ring

/-- **Universal Infra-Prior (`universalInfraPrior V Φ`)**: countable prefix-complexity mixture over
an indexed family of physical infra-hypotheses `Φ : LawIdx → InfraDist X`. -/
noncomputable def universalInfraPrior {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) (Φ : LawIdx → InfraDist X) : InfraDist X where
  carrier := {q | ∃ p : LawIdx → InfraPair X, (∀ i, p i ∈ (Φ i).carrier) ∧ q = countableMixPair V p}
  nonempty :=
    let p₀ : LawIdx → InfraPair X := fun i => Classical.choose (Φ i).nonempty
    ⟨countableMixPair V p₀, p₀, fun i => Classical.choose_spec (Φ i).nonempty, rfl⟩

theorem universalInfraPrior_isUnitSum {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraDist X} (hU : ∀ i, (Φ i).IsUnitSum) :
    (universalInfraPrior V Φ).IsUnitSum := by
  rintro _ ⟨p, hp, rfl⟩
  rw [← InfraPair.eval_const_one,
    eval_countableMixPair V p (fun i => (Φ i).offset_le_one_of_unitSum (hU i) (hp i))
      BoundedMeasurable.one]
  have h1 : (fun i => kpWeight V i * (p i).eval (fun _ => 1)) = kpWeight V := by
    funext i
    rw [InfraPair.eval_const_one, hU i (p i) (hp i), mul_one]
  rw [h1, tsum_kpWeight_add_kraftSlack]

theorem summable_kpWeight_mul_eval {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraDist X} (hU : ∀ i, (Φ i).IsUnitSum)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    Summable (fun i => kpWeight V i * (Φ i).eval f) := by
  have ⟨_, M, hM0, hb⟩ := hf
  refine Summable.of_norm_bounded ((summable_kpWeight V).mul_right (M + 1)) fun i => ?_
  let pᵢ := Classical.choose (Φ i).nonempty
  have hpᵢ : pᵢ ∈ (Φ i).carrier := Classical.choose_spec (Φ i).nonempty
  have hupper : (Φ i).eval f ≤ M + 1 := by
    refine ((Φ i).eval_le_of_mem hpᵢ hf).trans ?_
    rw [InfraPair.eval]
    have hint_le : ∫ x, f x ∂pᵢ.m ≤ pᵢ.m.real Set.univ * M := by
      have hconst : ∫ _ : X, M ∂pᵢ.m = pᵢ.m.real Set.univ * M := by simp [smul_eq_mul]
      rw [← hconst]
      exact integral_mono (hf.integrable pᵢ.m) (integrable_const M) fun x => (le_abs_self _).trans (hb x)
    have hmul : pᵢ.m.real Set.univ * M ≤ M := by
      nlinarith [pᵢ.real_univ_le_one]
    linarith [(Φ i).offset_le_one_of_unitSum (hU i) hpᵢ]
  have hlower : -(M + 1) ≤ (Φ i).eval f := by
    refine le_ciInf fun p => ?_
    rw [InfraPair.eval]
    have h1 : -M ≤ p.1.m.real Set.univ * (-M) := by
      nlinarith [p.1.real_univ_le_one, p.1.real_univ_nonneg]
    have h2 : p.1.m.real Set.univ * (-M) ≤ ∫ x, f x ∂p.1.m := by
      have hconst : ∫ _ : X, (-M) ∂p.1.m = p.1.m.real Set.univ * (-M) := by simp [smul_eq_mul]
      rw [← hconst]
      exact integral_mono (integrable_const _) (hf.integrable p.1.m) fun x => neg_le_of_abs_le (hb x)
    linarith [p.1.b_nonneg]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kpWeight_nonneg V i)]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hlower, hupper⟩) (kpWeight_nonneg V i)

theorem summable_kpWeight_mul_pair_eval {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) (p : LawIdx → InfraPair X)
    (hb_le : ∀ i, (p i).b ≤ 1) {f : X → ℝ} (hf : BoundedMeasurable f) :
    Summable (fun i => kpWeight V i * (p i).eval f) := by
  have hint_sum : Integrable f (Measure.sum fun i => twoPowNeg (V.KP i) • (p i).m) :=
    have : IsFiniteMeasure (Measure.sum fun i => twoPowNeg (V.KP i) • (p i).m) :=
      (countableMixPair V p).finite
    hf.integrable _
  have h1 : Summable (fun i => kpWeight V i * ∫ x, f x ∂(p i).m) := by
    refine (hasSum_integral_measure hint_sum).summable.congr fun i => ?_
    rw [integral_smul_measure, smul_eq_mul, kpWeight]
  have h2 : Summable (fun i => kpWeight V i * (p i).b) :=
    (summable_kpWeight V).of_nonneg_of_le
      (fun i => mul_nonneg (kpWeight_nonneg V i) (p i).b_nonneg)
      (fun i => mul_le_of_le_one_right (kpWeight_nonneg V i) (hb_le i))
  exact (h1.add h2).congr fun i => by rw [InfraPair.eval]; ring

/-- **Exact Countable Mixture Evaluation**: because choice profiles vary independently across
`i : LawIdx`, the lower envelope of the countable sum equals the countable sum of lower envelopes:
`(universalInfraPrior V Φ).eval f = (∑' i, kpWeight V i * (Φ i).eval f) + kraftSlack V`. -/
theorem eval_universalInfraPrior {LawIdx : Type} [Primcodable LawIdx]
    {X : Type*} [MeasurableSpace X]
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraDist X} (hU : ∀ i, (Φ i).IsUnitSum)
    {f : X → ℝ} (hf : BoundedMeasurable f) :
    (universalInfraPrior V Φ).eval f =
      (∑' i, kpWeight V i * (Φ i).eval f) + kraftSlack V := by
  have hsum_eval : Summable (fun i => kpWeight V i * (Φ i).eval f) :=
    summable_kpWeight_mul_eval V hU hf
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hex : ∀ i, ∃ p : InfraPair X, p ∈ (Φ i).carrier ∧ p.eval f < (Φ i).eval f + ε / 2 := by
      intro i
      obtain ⟨⟨p, hp⟩, hlt⟩ :=
        exists_lt_of_ciInf_lt (lt_add_of_pos_right ((Φ i).eval f) (half_pos hε))
      exact ⟨p, hp, hlt⟩
    choose p hp hp_lt using hex
    have hmem : countableMixPair V p ∈ (universalInfraPrior V Φ).carrier := ⟨p, hp, rfl⟩
    have hb_le : ∀ i, (p i).b ≤ 1 := fun i => (Φ i).offset_le_one_of_unitSum (hU i) (hp i)
    have hsum_p := summable_kpWeight_mul_pair_eval V p hb_le hf
    calc (universalInfraPrior V Φ).eval f
        ≤ (countableMixPair V p).eval f := (universalInfraPrior V Φ).eval_le_of_mem hmem hf
      _ = (∑' i, kpWeight V i * (p i).eval f) + kraftSlack V :=
          eval_countableMixPair V p hb_le hf
      _ ≤ (∑' i, (kpWeight V i * (Φ i).eval f + kpWeight V i * (ε / 2))) + kraftSlack V := by
          refine add_le_add_left (hsum_p.tsum_le_tsum (fun i => ?_)
            (hsum_eval.add ((summable_kpWeight V).mul_right (ε / 2)))) _
          nlinarith [hp_lt i, kpWeight_nonneg V i]
      _ = (∑' i, kpWeight V i * (Φ i).eval f) + (∑' i, kpWeight V i) * (ε / 2) + kraftSlack V := by
          rw [hsum_eval.tsum_add ((summable_kpWeight V).mul_right (ε / 2)), tsum_mul_right]
      _ < (∑' i, kpWeight V i * (Φ i).eval f) + kraftSlack V + ε := by
          nlinarith [tsum_kpWeight_le_one V]
  · refine le_ciInf fun q => ?_
    obtain ⟨p, hp, hq⟩ := q.2
    have hb_le : ∀ i, (p i).b ≤ 1 := fun i => (Φ i).offset_le_one_of_unitSum (hU i) (hp i)
    rw [hq, eval_countableMixPair V p hb_le hf]
    have hsum_p := summable_kpWeight_mul_pair_eval V p hb_le hf
    exact add_le_add_left
      (hsum_eval.tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_left ((Φ i).eval_le_of_mem (hp i) hf) (kpWeight_nonneg V i))
        hsum_p) _

end UniversalInfraPrior

/-! ### Physical computation bridges (`Bridge → InfraMeasure`) -/

/-- A **physicalist computation bridge** (Kosoy & Appel 2021) specifying when a physical universe
state `w : PhysState` runs computation `G : Comp` on input `inp : Inp` with output `out : Out`,
together with measurability of logical consistency `{w | ∀ inp out, executes w G inp out → π inp = out}`. -/
structure Bridge (PhysState Comp Inp Out : Type*) [MeasurableSpace PhysState] where
  /-- Physical execution relation: `executes w G inp out` holds when world `w` physically realizes
  an instance of program `G` taking input `inp` to output `out`. -/
  executes : PhysState → Comp → Inp → Out → Prop
  /-- Measurability of the event that all physical executions of `G` in world `w` agree with `π`. -/
  measurable_consistent : ∀ (G : Comp) (π : Inp → Out),
    MeasurableSet {w : PhysState | ∀ inp out, executes w G inp out → π inp = out}

namespace Bridge

variable {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]
  (B : Bridge PhysState Comp Inp Out)

/-- World `w` is logically consistent with `(G, π)` iff every physical execution of `G` in `w`
produces the output prescribed by `π`. -/
def Consistent (w : PhysState) (G : Comp) (π : Inp → Out) : Prop :=
  ∀ inp out, B.executes w G inp out → π inp = out

/-- Measurable event of worlds logically consistent with `(G, π)`. -/
def consistentSet (G : Comp) (π : Inp → Out) : Set PhysState :=
  {w | B.Consistent w G π}

theorem measurableSet_consistent (G : Comp) (π : Inp → Out) :
    MeasurableSet (B.consistentSet G π) :=
  B.measurable_consistent G π

open Classical in
/-- Updateless counterfactual bridge payoff: worlds consistent with `(G, π)` receive world utility
`u w`, whereas logically refuted worlds receive Nirvāṇa utility `1`. -/
noncomputable def payoff (G : Comp) (π : Inp → Out) (u : PhysState → ℝ) (w : PhysState) : ℝ :=
  if w ∈ B.consistentSet G π then u w else 1

@[simp] theorem payoff_of_mem (G : Comp) (π : Inp → Out) (u : PhysState → ℝ) {w : PhysState}
    (hw : w ∈ B.consistentSet G π) :
    B.payoff G π u w = u w := by
  simp [payoff, hw]

@[simp] theorem payoff_of_notMem (G : Comp) (π : Inp → Out) (u : PhysState → ℝ) {w : PhysState}
    (hw : w ∉ B.consistentSet G π) :
    B.payoff G π u w = 1 := by
  simp [payoff, hw]

@[simp] theorem payoff_const_one (G : Comp) (π : Inp → Out) :
    B.payoff G π (fun _ => 1) = fun _ => 1 := by
  funext w
  by_cases hw : w ∈ B.consistentSet G π <;> simp [hw]

theorem boundedMeasurable_payoff (G : Comp) (π : Inp → Out) {u : PhysState → ℝ}
    (hu : BoundedMeasurable u) :
    BoundedMeasurable (B.payoff G π u) := by
  obtain ⟨hmu, M, hM0, hb⟩ := hu
  have hC := B.measurableSet_consistent G π
  have heq : B.payoff G π u =
      (B.consistentSet G π).indicator u + (B.consistentSet G π)ᶜ.indicator (1 : PhysState → ℝ) := by
    funext w
    by_cases hw : w ∈ B.consistentSet G π <;> simp [hw]
  refine ⟨by rw [heq]; exact (hmu.indicator hC).add (measurable_const.indicator hC.compl),
    max M 1, le_max_of_le_right zero_le_one, fun w => ?_⟩
  by_cases hw : w ∈ B.consistentSet G π
  · simp [hw, (hb w).trans (le_max_left M 1)]
  · simp [hw, le_max_right M 1]

/-- Action of the bridge transform on a single `(m, b)` pair: restrict `m` to logically consistent
worlds `C` and shift the refuted world mass `m.real Cᶜ` into Nirvāṇa offset `b + m.real Cᶜ`. -/
noncomputable def transformPair (G : Comp) (π : Inp → Out) (p : InfraPair PhysState) :
    InfraPair PhysState :=
  let C := B.consistentSet G π
  have hsub : (p.m.restrict C) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (Set.subset_univ C)).trans p.subprob
  { m := p.m.restrict C
    finite := ⟨lt_of_le_of_lt hsub ENNReal.one_lt_top⟩
    subprob := hsub
    b := p.b + p.m.real Cᶜ
    b_nonneg := add_nonneg p.b_nonneg measureReal_nonneg }

/-- **The Kosoy–Appel Bridge Transform (`Bridge → InfraMeasure`)**: maps a physical infra-measure
`H` and policy `(G, π)` to the counterfactual infra-measure `B.transform H G π`. -/
noncomputable def transform (H : InfraMeasure PhysState) (G : Comp) (π : Inp → Out) :
    InfraMeasure PhysState where
  carrier := B.transformPair G π '' H.carrier
  nonempty := H.nonempty.image _

theorem transformPair_unitSum (G : Comp) (π : Inp → Out) (p : InfraPair PhysState) :
    (B.transformPair G π p).m.real Set.univ + (B.transformPair G π p).b =
      p.m.real Set.univ + p.b := by
  unfold transformPair
  dsimp only
  have hC := B.measurableSet_consistent G π
  have hadd : p.m.real (B.consistentSet G π) + p.m.real (B.consistentSet G π)ᶜ =
      p.m.real Set.univ := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hC]
  have hrest : (p.m.restrict (B.consistentSet G π)).real Set.univ =
      p.m.real (B.consistentSet G π) := by
    simp [measureReal_def]
  rw [hrest]
  linarith

/-- **Unit-Sum Preservation**: the bridge transform preserves `m.real univ + b = 1` identically. -/
theorem transform_isUnitSum {H : InfraMeasure PhysState} (hU : H.IsUnitSum)
    (G : Comp) (π : Inp → Out) :
    (B.transform H G π).IsUnitSum := by
  rintro _ ⟨p, hp, rfl⟩
  rw [B.transformPair_unitSum, hU p hp]

theorem eval_transformPair_eq (G : Comp) (π : Inp → Out) (p : InfraPair PhysState)
    {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transformPair G π p).eval u = p.eval (B.payoff G π u) := by
  have hC := B.measurableSet_consistent G π
  have heq : B.payoff G π u =
      fun w => (B.consistentSet G π).indicator u w +
        (B.consistentSet G π)ᶜ.indicator (1 : PhysState → ℝ) w := by
    funext w
    by_cases hw : w ∈ B.consistentSet G π <;> simp [hw]
  have hint1 : Integrable ((B.consistentSet G π).indicator u) p.m :=
    (hu.integrable p.m).indicator hC
  have hint2 : Integrable ((B.consistentSet G π)ᶜ.indicator (1 : PhysState → ℝ)) p.m :=
    (integrable_const (1 : ℝ)).indicator hC.compl
  rw [transformPair, InfraPair.eval_mk, InfraPair.eval, heq, integral_add hint1 hint2,
    integral_indicator hC, integral_indicator_one hC.compl]
  ring

/-- **Fundamental Updateless Bridge Identity (`eval_transform_eq`)**: evaluating `u` under the
bridge-transformed infra-measure `B.transform H G π` equals evaluating the Nirvāṇa-clamped payoff
`B.payoff G π u` under `H`. -/
theorem eval_transform_eq (H : InfraMeasure PhysState) (G : Comp) (π : Inp → Out)
    {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform H G π).eval u = H.eval (B.payoff G π u) := by
  have hbu := B.boundedMeasurable_payoff G π hu
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p => ?_
    rw [← B.eval_transformPair_eq G π p.1 hu]
    exact (B.transform H G π).eval_le_of_mem ⟨p.1, p.2, rfl⟩ hu
  · refine le_ciInf fun q => ?_
    obtain ⟨p, hp, hq⟩ := q.2
    rw [← hq, B.eval_transformPair_eq G π p hu]
    exact H.eval_le_of_mem hp hbu

/-- **Nirvāṇa Invariance of the Bridge Transform**: constant utility `1` is fixed by both
`B.payoff` and `B.transform`. -/
theorem nirvana_invariant {H : InfraMeasure PhysState} (hU : H.IsUnitSum)
    (G : Comp) (π : Inp → Out) :
    B.payoff G π (fun _ => 1) = (fun _ => 1) ∧
    (B.transform H G π).eval (fun _ => 1) = 1 :=
  ⟨B.payoff_const_one G π,
   (B.transform H G π).eval_const_one_of_unitSum (B.transform_isUnitSum hU G π)⟩

end Bridge

/-- Top-level alias for `Bridge.transform`. -/
noncomputable abbrev bridgeTransform {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]
    (B : Bridge PhysState Comp Inp Out) (H : InfraMeasure PhysState) (G : Comp) (π : Inp → Out) :
    InfraMeasure PhysState :=
  B.transform H G π

/-! ### Headline Theorem 1: Zero Bridge-Complexity Penalty vs. Cartesian Locator Tax -/

section ZeroBridgeComplexityPenalty

variable {LawIdx : Type} [Primcodable LawIdx]
  {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]

/-- **Zero Bridge-Complexity Penalty (`dominance_without_locator_cost`)**:
For any `[0, 1]`-valued world utility `u`, prefix machine `V : PrefixMachine LawIdx`, and family of
unit-sum physical infra-hypotheses `Φ : LawIdx → InfraMeasure PhysState`, the universal infra-prior
`universalInfraPrior V Φ` dominates every candidate law `i_true` after `bridgeTransform` with weight
`(twoPowNeg (V.KP i_true)).toReal = 2^{-KP(i_true)}` — **paying zero bits to locate the agent inside
the world**, regardless of how many `2^L` physical subsystems `PhysState` contains! -/
theorem dominance_without_locator_cost
    (B : Bridge PhysState Comp Inp Out)
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraMeasure PhysState}
    (hU : ∀ i, (Φ i).IsUnitSum)
    (i_true : LawIdx) (G : Comp) (π : Inp → Out)
    {u : PhysState → ℝ} (hu_meas : Measurable u)
    (hu0 : ∀ w, 0 ≤ u w) (hu1 : ∀ w, u w ≤ 1) :
    (twoPowNeg (V.KP i_true)).toReal * (B.transform (Φ i_true) G π).eval u ≤
      (B.transform (universalInfraPrior V Φ) G π).eval u := by
  have hu : BoundedMeasurable u := BoundedMeasurable.of_unitInterval hu_meas hu0 hu1
  have hpay_bm : BoundedMeasurable (B.payoff G π u) := B.boundedMeasurable_payoff G π hu
  have hpay_nonneg : ∀ i, 0 ≤ (Φ i).eval (B.payoff G π u) := by
    intro i
    have h0_le : (0 : ℝ) ≤ (Φ i).eval (fun _ => 0) :=
      le_ciInf fun p => by simp [p.1.b_nonneg]
    refine h0_le.trans ((Φ i).eval_mono BoundedMeasurable.zero hpay_bm fun w => ?_)
    by_cases hw : w ∈ B.consistentSet G π
    · simp [hw, hu0 w]
    · simp [hw]
  rw [B.eval_transform_eq (universalInfraPrior V Φ) G π hu,
    B.eval_transform_eq (Φ i_true) G π hu,
    eval_universalInfraPrior V hU hpay_bm]
  have hsum := summable_kpWeight_mul_eval V hU hpay_bm
  have hterm : kpWeight V i_true * (Φ i_true).eval (B.payoff G π u) ≤
      ∑' i, kpWeight V i * (Φ i).eval (B.payoff G π u) :=
    hsum.le_tsum i_true fun i _ => mul_nonneg (kpWeight_nonneg V i) (hpay_nonneg i)
  have hslack := kraftSlack_nonneg V
  change kpWeight V i_true * (Φ i_true).eval (B.payoff G π u) ≤ _
  linarith

/-- **Exact Loss Decomposition Under `universalInfraPrior`**:
Because Nirvāṇa utility is `1`, Kraft slack cancels out of `1 - eval`, giving exact countable loss
decomposition `1 - eval_prior = ∑' i, 2^{-KP(i)} * (1 - eval_i)` and single-law regret bound. -/
theorem loss_bridgeTransform_universalInfraPrior
    (B : Bridge PhysState Comp Inp Out)
    (V : PrefixMachine LawIdx) {Φ : LawIdx → InfraMeasure PhysState}
    (hU : ∀ i, (Φ i).IsUnitSum)
    (i_true : LawIdx) (G : Comp) (π : Inp → Out)
    {u : PhysState → ℝ} (hu_meas : Measurable u)
    (hu0 : ∀ w, 0 ≤ u w) (hu1 : ∀ w, u w ≤ 1) :
    1 - (B.transform (universalInfraPrior V Φ) G π).eval u =
      ∑' i, (twoPowNeg (V.KP i)).toReal * (1 - (B.transform (Φ i) G π).eval u) ∧
    (twoPowNeg (V.KP i_true)).toReal * (1 - (B.transform (Φ i_true) G π).eval u) ≤
      1 - (B.transform (universalInfraPrior V Φ) G π).eval u := by
  have hu : BoundedMeasurable u := BoundedMeasurable.of_unitInterval hu_meas hu0 hu1
  have hpay_bm : BoundedMeasurable (B.payoff G π u) := B.boundedMeasurable_payoff G π hu
  have hsum_eval := summable_kpWeight_mul_eval V hU hpay_bm
  have hsum_loss : Summable (fun i => kpWeight V i * (1 - (B.transform (Φ i) G π).eval u)) := by
    refine ((summable_kpWeight V).sub hsum_eval).congr fun i => ?_
    rw [B.eval_transform_eq (Φ i) G π hu]
    ring
  have heq : 1 - (B.transform (universalInfraPrior V Φ) G π).eval u =
      ∑' i, kpWeight V i * (1 - (B.transform (Φ i) G π).eval u) := by
    calc 1 - (B.transform (universalInfraPrior V Φ) G π).eval u
        = ((∑' i, kpWeight V i) + kraftSlack V) -
            ((∑' i, kpWeight V i * (Φ i).eval (B.payoff G π u)) + kraftSlack V) := by
          rw [B.eval_transform_eq (universalInfraPrior V Φ) G π hu,
            eval_universalInfraPrior V hU hpay_bm, tsum_kpWeight_add_kraftSlack V]
      _ = (∑' i, kpWeight V i) - ∑' i, kpWeight V i * (Φ i).eval (B.payoff G π u) := by ring
      _ = ∑' i, (kpWeight V i - kpWeight V i * (Φ i).eval (B.payoff G π u)) :=
          ((summable_kpWeight V).tsum_sub hsum_eval).symm
      _ = ∑' i, kpWeight V i * (1 - (B.transform (Φ i) G π).eval u) := by
          refine tsum_congr fun i => ?_
          rw [B.eval_transform_eq (Φ i) G π hu]
          ring
  have hloss_nonneg : ∀ i, 0 ≤ 1 - (B.transform (Φ i) G π).eval u := by
    intro i
    rw [B.eval_transform_eq (Φ i) G π hu]
    have hle1 : (Φ i).eval (B.payoff G π u) ≤ 1 := by
      rw [← (Φ i).eval_const_one_of_unitSum (hU i)]
      refine (Φ i).eval_mono hpay_bm BoundedMeasurable.one fun w => ?_
      by_cases hw : w ∈ B.consistentSet G π
      · simp [hw, hu1 w]
      · simp [hw]
    linarith
  refine ⟨heq, ?_⟩
  change kpWeight V i_true * (1 - (B.transform (Φ i_true) G π).eval u) ≤ _
  rw [heq]
  exact hsum_loss.le_tsum i_true fun i _ =>
    mul_nonneg (kpWeight_nonneg V i) (hloss_nonneg i)

/-- **Contrast Theorem (`cartesian_locator_penalty_contrast`)**:
Any Cartesian hypothesis prior `V_cart : PrefixMachine (LawIdx × Fin (2 ^ L))` that must jointly
encode the physical law `i_true` AND an explicit observer/subsystem locator `loc ∈ Fin (2 ^ L)` is
forced by Kraft's inequality to assign weight `≤ 2^{-L}` to at least one physical location, whereas
`dominance_without_locator_cost` achieves `L`-independent weight `2^{-KP(i_true)}`. -/
theorem cartesian_locator_penalty_contrast
    (L : ℕ) (V_cart : PrefixMachine (LawIdx × Fin (2 ^ L))) (i_true : LawIdx) :
    ∃ loc : Fin (2 ^ L), (twoPowNeg (V_cart.KP (i_true, loc))).toReal ≤ (2⁻¹ : ℝ) ^ L := by
  by_contra h
  push Not at h
  have hsum_le : ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) ≤ 1 := by
    classical
    have himg : ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) =
        ∑ p ∈ Finset.univ.image (fun loc : Fin (2 ^ L) => (i_true, loc)), kpWeight V_cart p :=
      (Finset.sum_image fun _ _ _ _ heq => (Prod.mk.inj heq).2).symm
    rw [himg]
    exact ((summable_kpWeight V_cart).sum_le_tsum _
      (fun p _ => kpWeight_nonneg V_cart p)).trans (tsum_kpWeight_le_one V_cart)
  have hgt : 1 < ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) := by
    have hcard : (Finset.univ : Finset (Fin (2 ^ L))).Nonempty :=
      ⟨⟨0, Nat.two_pow_pos L⟩, Finset.mem_univ _⟩
    calc (1 : ℝ)
        = (2 : ℝ) ^ L * (2⁻¹ : ℝ) ^ L := by
          rw [← mul_pow]
          norm_num
      _ = ∑ _loc : Fin (2 ^ L), (2⁻¹ : ℝ) ^ L := by
          simp
      _ < ∑ loc : Fin (2 ^ L), kpWeight V_cart (i_true, loc) :=
          Finset.sum_lt_sum_of_nonempty hcard fun loc _ => h loc
  linarith

end ZeroBridgeComplexityPenalty

/-! ### Headline Theorem 2: Automatic Suppression of Multiplicity Pumping -/

section MultiplicityInvariance

/-- **Zero Copies = Zero Leverage (`zero_copies_zero_leverage`)**:
If `G` never executes on any world in `H` (so every world is vacuously consistent with every policy),
`B.transform H G π₁` and `B.transform H G π₂` assign identical expectations to every payoff `u`. -/
theorem zero_copies_zero_leverage {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]
    (B : Bridge PhysState Comp Inp Out) (H : InfraMeasure PhysState) (G : Comp)
    (hnever : ∀ w inp out, ¬ B.executes w G inp out)
    (π₁ π₂ : Inp → Out) {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform H G π₁).eval u = (B.transform H G π₂).eval u := by
  rw [B.eval_transform_eq H G π₁ hu, B.eval_transform_eq H G π₂ hu]
  have h1 : ∀ π, B.payoff G π u = u := fun π => by
    funext w
    have hw : w ∈ B.consistentSet G π := fun inp out hex => absurd hex (hnever w inp out)
    simp [hw]
  rw [h1 π₁, h1 π₂]

/-- Canonical single-input causal world space `Bool × Out`: `(false, _)` means no copy of `G`
exists in the universe; `(true, out)` means `G` executes at `inp₀` with output `out`. -/
def causalExistenceBridge (Inp Out : Type*) [MeasurableSpace Out] [MeasurableSingletonClass Out]
    (inp₀ : Inp) :
    Bridge (Bool × Out) Unit Inp Out where
  executes w _ inp out := w.1 = true ∧ inp = inp₀ ∧ w.2 = out
  measurable_consistent _ π := by
    have heq : {w : Bool × Out | ∀ inp out, (w.1 = true ∧ inp = inp₀ ∧ w.2 = out) → π inp = out} =
        (Prod.fst ⁻¹' ({false} : Set Bool)) ∪ (({true} : Set Bool) ×ˢ ({π inp₀} : Set Out)) := by
      ext ⟨b, o⟩
      cases b with
      | false =>
        simp
      | true =>
        simp only [Set.mem_ofPred_eq, true_and, Set.mem_union, Set.mem_preimage,
          Set.mem_singleton_iff, Bool.true_eq_false, Set.mem_prod, true_and, false_or]
        exact ⟨fun h => (h inp₀ o ⟨rfl, rfl⟩).symm, by rintro rfl _ _ ⟨rfl, rfl⟩; rfl⟩
    rw [heq]
    exact (measurable_fst (measurableSet_singleton false)).union
      ((measurableSet_singleton true).prod (measurableSet_singleton (π inp₀)))

/-- Causal infra-hypothesis with existence probability `p_exist ∈ [0, 1]` and logical uncertainty
over `G`'s functional behavior `g : Inp → Out`. Whether `(true, g inp₀)` physically corresponds to
one copy or `10^{500}` identical deterministic copies of `G`, the induced execution relation and
infra-measure are identical. -/
noncomputable def causalExistenceInfra (Inp Out : Type*) [MeasurableSpace Out]
    (inp₀ : Inp) (o_abs : Out) (p_exist : ℝ) (hp0 : 0 ≤ p_exist) (hp1 : p_exist ≤ 1) :
    InfraMeasure (Bool × Out) where
  carrier := Set.range fun g : Inp → Out =>
    InfraDist.mixPair p_exist hp0 hp1
      (InfraPair.dirac (true, g inp₀))
      (InfraPair.dirac (false, o_abs))
  nonempty := ⟨_, ⟨fun _ => o_abs, rfl⟩⟩

theorem causalExistenceInfra_isUnitSum (Inp Out : Type*) [MeasurableSpace Out]
    (inp₀ : Inp) (o_abs : Out) (p_exist : ℝ) (hp0 : 0 ≤ p_exist) (hp1 : p_exist ≤ 1) :
    (causalExistenceInfra Inp Out inp₀ o_abs p_exist hp0 hp1).IsUnitSum := by
  rintro _ ⟨g, rfl⟩
  rw [← InfraPair.eval_const_one, InfraDist.eval_mixPair p_exist hp0 hp1 _ _ BoundedMeasurable.one]
  simp

/-- **Existence-Weighted Leverage (`existence_weighted_leverage`)**:
Under `causalExistenceInfra`, logical refutation sends every `g` with `g inp₀ ≠ π inp₀` to Nirvāṇa
`1 ≥ payoff (π inp₀)`, pinning the concave `⨅` at `g = π`. Thus:
1. `(B.transform H_causal () π).eval u = (1 - p_exist) * u_abs + p_exist * payoff (π inp₀)`, and
2. strategic leverage between `π₁` and `π₂` equals `p_exist * (payoff (π₁ inp₀) - payoff (π₂ inp₀))`
   — proportional to the **probability `p_exist` that `G` exists**, NOT copy count! -/
theorem existence_weighted_leverage {Inp Out : Type*} [MeasurableSpace Out]
    [MeasurableSingletonClass Out]
    (inp₀ : Inp) (o_abs : Out) {p_exist : ℝ} (hp0 : 0 ≤ p_exist) (hp1 : p_exist ≤ 1)
    {u_abs : ℝ} (hu_abs0 : 0 ≤ u_abs) (hu_abs1 : u_abs ≤ 1)
    {payoff : Out → ℝ} (hpay_meas : Measurable payoff)
    (hpay0 : ∀ o, 0 ≤ payoff o) (hpay1 : ∀ o, payoff o ≤ 1) :
    let B := causalExistenceBridge Inp Out inp₀
    let H := causalExistenceInfra Inp Out inp₀ o_abs p_exist hp0 hp1
    let u : Bool × Out → ℝ := fun w => if w.1 then payoff w.2 else u_abs
    (∀ π : Inp → Out,
      (B.transform H () π).eval u = (1 - p_exist) * u_abs + p_exist * payoff (π inp₀)) ∧
    (∀ π₁ π₂ : Inp → Out,
      (B.transform H () π₁).eval u - (B.transform H () π₂).eval u =
        p_exist * (payoff (π₁ inp₀) - payoff (π₂ inp₀))) := by
  classical
  intro B H u
  have hu_meas : Measurable u :=
    Measurable.ite (measurable_fst (measurableSet_singleton true))
      (hpay_meas.comp measurable_snd) measurable_const
  have hu : BoundedMeasurable u :=
    BoundedMeasurable.of_unitInterval hu_meas
      (fun ⟨b, o⟩ => by cases b <;> simp [u, hu_abs0, hpay0 o])
      (fun ⟨b, o⟩ => by cases b <;> simp [u, hu_abs1, hpay1 o])
  have heval : ∀ π : Inp → Out,
      (B.transform H () π).eval u = (1 - p_exist) * u_abs + p_exist * payoff (π inp₀) := by
    intro π
    have hbp : BoundedMeasurable (B.payoff () π u) := B.boundedMeasurable_payoff () π hu
    rw [B.eval_transform_eq H () π hu]
    have hfalse_cons : (false, o_abs) ∈ B.consistentSet () π := by
      rintro inp out ⟨h, _, _⟩
      cases h
    have htrue_cons : ∀ o : Out, (true, o) ∈ B.consistentSet () π ↔ π inp₀ = o := by
      intro o
      constructor
      · intro h
        exact h inp₀ o ⟨rfl, rfl, rfl⟩
      · rintro rfl inp out ⟨_, rfl, rfl⟩
        rfl
    have hpair_val : ∀ g : Inp → Out,
        (InfraDist.mixPair p_exist hp0 hp1
          (InfraPair.dirac (true, g inp₀)) (InfraPair.dirac (false, o_abs))).eval
            (B.payoff () π u) =
        (1 - p_exist) * u_abs +
          p_exist * (if π inp₀ = g inp₀ then payoff (g inp₀) else 1) := by
      intro g
      rw [InfraDist.eval_mixPair p_exist hp0 hp1 _ _ hbp,
        InfraPair.eval_dirac, InfraPair.eval_dirac]
      have h1 : B.payoff () π u (false, o_abs) = u_abs := by
        simp [hfalse_cons, u]
      have h2 : B.payoff () π u (true, g inp₀) =
          if π inp₀ = g inp₀ then payoff (g inp₀) else 1 := by
        by_cases h : π inp₀ = g inp₀
        · have hc : (true, g inp₀) ∈ B.consistentSet () π := (htrue_cons _).2 h
          simp [hc, h, u]
        · have hc : (true, g inp₀) ∉ B.consistentSet () π :=
            fun hm => h ((htrue_cons _).1 hm)
          simp [hc, h]
      rw [h1, h2]
      ring
    refine le_antisymm ?_ ?_
    · have hmem : InfraDist.mixPair p_exist hp0 hp1
          (InfraPair.dirac (true, π inp₀)) (InfraPair.dirac (false, o_abs)) ∈ H.carrier :=
        ⟨π, rfl⟩
      refine (H.eval_le_of_mem hmem hbp).trans ?_
      rw [hpair_val π, ite_eq_left rfl]
    · refine le_ciInf fun q => ?_
      obtain ⟨g, hg⟩ := q.2
      rw [← hg, hpair_val g]
      split_ifs with h
      · rw [h]
      · nlinarith [hpay1 (π inp₀)]
  refine ⟨heval, fun π₁ π₂ => ?_⟩
  rw [heval π₁, heval π₂]
  ring

/-- Any world `w_spam` realizing every output of `G` at `inp₀` is logically inconsistent with
every policy `π`. -/
theorem Bridge.notMem_consistentSet_of_exhaustive {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out) (π : Inp → Out) :
    w_spam ∉ B.consistentSet G π := by
  intro hcons
  obtain ⟨o₁, o₂, hne⟩ := exists_pair_ne Out
  have h1 : π inp₀ = o₁ := hcons inp₀ o₁ (hspam o₁)
  have h2 : π inp₀ = o₂ := hcons inp₀ o₂ (hspam o₂)
  exact hne (h1.symm.trans h2)

/-- Under the bridge transform, a Dirac world realizing every output of `G` at `inp₀` collapses to
Nirvāṇa expectation `1` for every bounded measurable utility `u`. -/
theorem Bridge.eval_transform_dirac_of_exhaustive {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out) (π : Inp → Out)
    {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform (InfraDist.singleton (InfraPair.dirac w_spam)) G π).eval u = 1 := by
  have hnot_cons := B.notMem_consistentSet_of_exhaustive G inp₀ w_spam hspam π
  rw [B.eval_transform_eq _ G π hu, InfraDist.eval_singleton,
    ← B.eval_transformPair_eq G π (InfraPair.dirac w_spam) hu,
    Bridge.transformPair, InfraPair.eval_mk]
  have hC := B.measurableSet_consistent G π
  have hC0 : Measure.dirac w_spam (B.consistentSet G π) = 0 := by
    rw [Measure.dirac_apply' w_spam hC, Set.indicator_of_notMem hnot_cons]
  have hCc1 : (Measure.dirac w_spam).real (B.consistentSet G π)ᶜ = 1 := by
    rw [measureReal_def, Measure.dirac_apply' w_spam hC.compl,
      Set.indicator_of_mem hnot_cons, Pi.one_apply, ENNReal.toReal_one]
  have hrest0 : (Measure.dirac w_spam).restrict (B.consistentSet G π) = 0 :=
    Measure.restrict_eq_zero.2 hC0
  simp [hrest0, hCc1]

/-- Mixing any physical infra-hypothesis `H` with an exhaustive copy-pumped world `w_spam` shifts
every bridge-transformed expectation linearly toward Nirvāṇa `1` by `+ p_spam`. -/
theorem Bridge.eval_transform_pumped_eq {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out)
    (H : InfraMeasure PhysState) {p_spam : ℝ} (hp0 : 0 ≤ p_spam) (hp1 : p_spam ≤ 1)
    (π : Inp → Out) {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform
        (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
          (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π).eval u =
      (1 - p_spam) * (B.transform H G π).eval u + p_spam := by
  let H_spam := InfraDist.singleton (InfraPair.dirac w_spam)
  have hbp := B.boundedMeasurable_payoff G π hu
  rw [B.eval_transform_eq _ G π hu,
    InfraDist.eval_mix H H_spam (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0) hbp,
    ← B.eval_transform_eq H G π hu,
    ← B.eval_transform_eq H_spam G π hu,
    B.eval_transform_dirac_of_exhaustive G inp₀ w_spam hspam π hu]
  ring

/-- Mixing `H` with an exhaustive copy-pumped world `w_spam` scales strategic policy differences by
`1 - p_spam` with zero distortion. -/
theorem Bridge.eval_transform_pumped_sub_eq {PhysState Comp Inp Out : Type*}
    [MeasurableSpace PhysState] [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out)
    (H : InfraMeasure PhysState) {p_spam : ℝ} (hp0 : 0 ≤ p_spam) (hp1 : p_spam ≤ 1)
    (π₁ π₂ : Inp → Out) {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    (B.transform
        (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
          (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π₁).eval u -
      (B.transform
        (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
          (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π₂).eval u =
      (1 - p_spam) * ((B.transform H G π₁).eval u - (B.transform H G π₂).eval u) := by
  rw [B.eval_transform_pumped_eq G inp₀ w_spam hspam H hp0 hp1 π₁ hu,
    B.eval_transform_pumped_eq G inp₀ w_spam hspam H hp0 hp1 π₂ hu]
  ring

/-- **Exhaustive Multiplicity Pumping Has Zero Leverage (`pumping_zero_leverage`)**:
If an adversarial or Bubble-Chamber world `w_spam` executes copies of `G` at `inp₀` realizing *every*
possible output `out : Out` (`[Nontrivial Out]`), then `w_spam` is logically inconsistent with
*every* policy `π`, evaluates identically to Nirvāṇa `1`, and imparts **zero** strategic distortion
when mixed with any physical hypothesis `H`. -/
theorem pumping_zero_leverage {PhysState Comp Inp Out : Type*} [MeasurableSpace PhysState]
    [Nontrivial Out]
    (B : Bridge PhysState Comp Inp Out) (G : Comp) (inp₀ : Inp) (w_spam : PhysState)
    (hspam : ∀ out : Out, B.executes w_spam G inp₀ out) :
    (∀ π : Inp → Out, w_spam ∉ B.consistentSet G π) ∧
    (∀ (π : Inp → Out) {u : PhysState → ℝ}, BoundedMeasurable u →
      (B.transform (InfraDist.singleton (InfraPair.dirac w_spam)) G π).eval u = 1) ∧
    (∀ (H : InfraMeasure PhysState) {p_spam : ℝ} (hp0 : 0 ≤ p_spam) (hp1 : p_spam ≤ 1)
      (π₁ π₂ : Inp → Out) {u : PhysState → ℝ}, BoundedMeasurable u →
      (B.transform
          (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
            (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π₁).eval u -
        (B.transform
          (H.mix (InfraDist.singleton (InfraPair.dirac w_spam))
            (1 - p_spam) (sub_nonneg.2 hp1) (sub_le_self 1 hp0)) G π₂).eval u =
      (1 - p_spam) * ((B.transform H G π₁).eval u - (B.transform H G π₂).eval u)) :=
  ⟨B.notMem_consistentSet_of_exhaustive G inp₀ w_spam hspam,
   fun π {_} hu => B.eval_transform_dirac_of_exhaustive G inp₀ w_spam hspam π hu,
   fun H {_} hp0 hp1 π₁ π₂ {_} hu =>
     B.eval_transform_pumped_sub_eq G inp₀ w_spam hspam H hp0 hp1 π₁ π₂ hu⟩

theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s' hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, add_apply, ih]

/-- Uniform probability measure on a nonempty finite type `α` built as a finite sum of scaled Dirac
masses. -/
noncomputable def finUniformMeasure (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure α :=
  ∑ a : α, (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.dirac a

theorem finUniformMeasure_univ (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    finUniformMeasure α Set.univ = 1 := by
  unfold finUniformMeasure
  rw [finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

theorem isFiniteMeasure_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    (s : Finset α) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteMeasure (∑ a ∈ s, c • Measure.dirac a) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  exact ENNReal.sum_lt_top.2 fun a _ => by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)

theorem integral_finset_sum_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : α → ℝ} (hf : BoundedMeasurable f) :
    ∫ x, f x ∂(∑ a ∈ s, c • Measure.dirac a) = ∑ a ∈ s, c.toReal * f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a₀ s' ha₀ ih =>
    rw [Finset.sum_insert ha₀, Finset.sum_insert ha₀]
    have hfin1 : IsFiniteMeasure (c • Measure.dirac a₀) :=
      ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
    have hfin2 : IsFiniteMeasure (∑ a ∈ s', c • Measure.dirac a) :=
      isFiniteMeasure_finset_sum_dirac s' hc
    rw [integral_add_measure (hf.integrable _) (hf.integrable _),
      integral_smul_measure, integral_dirac, smul_eq_mul, ih]

/-- Bridge for `N` independent noisy copies `(Fin N → Out)` running at `inp₀`. -/
def noisyCopiesBridge (N : ℕ) (Inp Out : Type*) [Fintype Out]
    [MeasurableSpace (Fin N → Out)] [MeasurableSingletonClass (Fin N → Out)] (inp₀ : Inp) :
    Bridge (Fin N → Out) Unit Inp Out where
  executes ω _ inp out := inp = inp₀ ∧ ∃ k : Fin N, ω k = out
  measurable_consistent _ _ := (Set.toFinite _).measurableSet

/-- Crisp uniform infra-hypothesis over `N` independent noisy copies `(Fin N → Out)`. -/
noncomputable def noisyCopiesInfra (N : ℕ) (Out : Type*) [Fintype Out] [Nonempty Out]
    [MeasurableSpace (Fin N → Out)] :
    InfraMeasure (Fin N → Out) :=
  let m := finUniformMeasure (Fin N → Out)
  have hsub : m Set.univ ≤ 1 := (finUniformMeasure_univ (Fin N → Out)).le
  InfraDist.singleton
    { m := m
      finite := ⟨lt_of_le_of_lt hsub ENNReal.one_lt_top⟩
      subprob := hsub
      b := 0
      b_nonneg := le_rfl }

/-- **Exponential Leverage Decay of Stochastic Copy Spam (`stochastic_spam_leverage_decay`)**:
In a world running `N` independent uniformly noisy copies of `G` (`2 ≤ Fintype.card Out`), only the
single unanimous configuration `fun _ => π inp₀` (probability `|Out|^{-N}`) is logically consistent
with `π`. Consequently:
1. `(B.transform H () π).eval u = 1 - |Out|^{-N} * (1 - u (fun _ => π inp₀))`,
2. outcome-blind world utilities `u = const u₀` have **zero** policy leverage, and
3. for *any* `[0, 1]`-valued world utility `u`, policy leverage decays exponentially:
   `|(B.transform H () π₁).eval u - (B.transform H () π₂).eval u| ≤ (2⁻¹ : ℝ) ^ N`. -/
theorem stochastic_spam_leverage_decay (N : ℕ) {Inp Out : Type*} [Fintype Out] [Nonempty Out]
    [DecidableEq Out] [MeasurableSpace (Fin N → Out)] [DiscreteMeasurableSpace (Fin N → Out)]
    (hcard : 2 ≤ Fintype.card Out) (inp₀ : Inp)
    {u : (Fin N → Out) → ℝ} (hu0 : ∀ ω, 0 ≤ u ω) (hu1 : ∀ ω, u ω ≤ 1) :
    let B := noisyCopiesBridge N Inp Out inp₀
    let H := noisyCopiesInfra N Out
    (∀ π : Inp → Out,
      (B.transform H () π).eval u =
        1 - (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - u (fun _ => π inp₀))) ∧
    (∀ (u₀ : ℝ) (π₁ π₂ : Inp → Out),
      (B.transform H () π₁).eval (fun _ => u₀) = (B.transform H () π₂).eval (fun _ => u₀)) ∧
    (∀ π₁ π₂ : Inp → Out,
      |(B.transform H () π₁).eval u - (B.transform H () π₂).eval u| ≤ (2⁻¹ : ℝ) ^ N) := by
  intro B H
  have hcons_iff : ∀ (π : Inp → Out) (ω : Fin N → Out),
      ω ∈ B.consistentSet () π ↔ ω = fun _ => π inp₀ := by
    intro π ω
    constructor
    · intro h
      funext k
      exact (h inp₀ (ω k) ⟨rfl, k, rfl⟩).symm
    · rintro rfl inp out ⟨rfl, k, rfl⟩
      rfl
  have hc_ne_top : (Fintype.card (Fin N → Out) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hc_toReal : ((Fintype.card (Fin N → Out) : ℝ≥0∞)⁻¹).toReal =
      (Fintype.card Out : ℝ)⁻¹ ^ N := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, inv_pow]
  have heval_any : ∀ (f : (Fin N → Out) → ℝ) (π : Inp → Out),
      BoundedMeasurable f →
      (B.transform H () π).eval f =
        1 - (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - f (fun _ => π inp₀)) := by
    intro f π hf
    have hbp := B.boundedMeasurable_payoff () π hf
    rw [B.eval_transform_eq H () π hf]
    rw [show H = noisyCopiesInfra N Out from rfl, noisyCopiesInfra, InfraDist.eval_singleton,
      InfraPair.eval_mk, finUniformMeasure, add_zero,
      integral_finset_sum_dirac Finset.univ hc_ne_top hbp, hc_toReal]
    have hsum_one : ∑ _ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_pow,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_pow]
    have hdiff : 1 - ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω =
        ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - B.payoff () π f ω) := by
      calc 1 - ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω
          = (∑ _ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N) -
              ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω := by
            rw [hsum_one]
        _ = ∑ ω : Fin N → Out,
              ((Fintype.card Out : ℝ)⁻¹ ^ N - (Fintype.card Out : ℝ)⁻¹ ^ N * B.payoff () π f ω) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - B.payoff () π f ω) :=
            Finset.sum_congr rfl fun ω _ => by ring
    have hsingle : ∑ ω : Fin N → Out, (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - B.payoff () π f ω) =
        (Fintype.card Out : ℝ)⁻¹ ^ N * (1 - f (fun _ => π inp₀)) := by
      rw [Finset.sum_eq_single (fun _ => π inp₀)]
      · have hc : (fun _ : Fin N => π inp₀) ∈ B.consistentSet () π := (hcons_iff π _).2 rfl
        simp [hc]
      · intro ω _ hne
        have hnc : ω ∉ B.consistentSet () π := fun hm => hne ((hcons_iff π ω).1 hm)
        simp [hnc]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    linarith
  have hu : BoundedMeasurable u :=
    BoundedMeasurable.of_unitInterval
      (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _) hu0 hu1
  refine ⟨fun π => heval_any u π hu, fun u₀ π₁ π₂ => ?_, fun π₁ π₂ => ?_⟩
  · rw [heval_any _ π₁ (BoundedMeasurable.const u₀),
      heval_any _ π₂ (BoundedMeasurable.const u₀)]
  · rw [heval_any u π₁ hu, heval_any u π₂ hu]
    set c : ℝ := (Fintype.card Out : ℝ)⁻¹ ^ N
    have hc0 : 0 ≤ c := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) N
    have hc_le : c ≤ (2⁻¹ : ℝ) ^ N := by
      refine pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) ?_ N
      have h2 : (2 : ℝ) ≤ (Fintype.card Out : ℝ) := by exact_mod_cast hcard
      exact inv_anti₀ (by norm_num) h2
    have hdiff_abs : |(1 - c * (1 - u (fun _ => π₁ inp₀))) -
        (1 - c * (1 - u (fun _ => π₂ inp₀)))| ≤ c := by
      have ha0 := hu0 (fun _ => π₁ inp₀)
      have ha1 := hu1 (fun _ => π₁ inp₀)
      have hb0 := hu0 (fun _ => π₂ inp₀)
      have hb1 := hu1 (fun _ => π₂ inp₀)
      rw [abs_le]
      constructor <;> nlinarith
    exact hdiff_abs.trans hc_le

end MultiplicityInvariance

/-! ### Headline Theorem 3: `NewcombLike` Counterfactual (CDT) vs. Physicalist (`UDT`) Optimality -/

section NewcombLike

/-- A **Newcomb-like decision problem** normalized into `[0, 1]`:
* `boxB` is the opaque predictor box payoff (`$1M`), placed iff the predictor forecasts one-boxing
  (`pred = true`);
* `bonus` is the transparent two-boxing bonus (`$1K`), received iff the agent two-boxes
  (`act = false`), with `0 ≤ bonus < boxB` and `boxB + bonus ≤ 1`. -/
structure NewcombProblem where
  /-- Payoff of the predicted opaque box. -/
  boxB : ℝ
  /-- Payoff of taking the extra transparent box. -/
  bonus : ℝ
  /-- Nonnegativity of the two-boxing bonus. -/
  bonus_nonneg : 0 ≤ bonus
  /-- Predicting full opaque box strictly exceeds taking only the transparent bonus. -/
  bonus_lt_boxB : bonus < boxB
  /-- Normalization into `[0, 1]`. -/
  sum_le_one : boxB + bonus ≤ 1

/-- World payoff `N.payoff pred act` (`act = true` is one-boxing; `act = false` is two-boxing). -/
def NewcombProblem.payoff (N : NewcombProblem) (pred act : Bool) : ℝ :=
  (if pred then N.boxB else 0) + (if act then 0 else N.bonus)

theorem NewcombProblem.payoff_bounds (N : NewcombProblem) (pred act : Bool) :
    0 ≤ N.payoff pred act ∧ N.payoff pred act ≤ 1 := by
  have hbox0 : 0 ≤ N.boxB := le_trans N.bonus_nonneg N.bonus_lt_boxB.le
  cases pred <;> cases act <;> constructor <;>
    (simp only [NewcombProblem.payoff, Bool.false_eq_true, ite_true, ite_false];
     linarith [N.bonus_nonneg, N.sum_le_one, hbox0])

/-- Concrete non-vacuous `NewcombProblem` instance (`boxB = 2 / 3`, `bonus = 1 / 6`). -/
noncomputable def canonicalNewcomb : NewcombProblem where
  boxB := 2 / 3
  bonus := 1 / 6
  bonus_nonneg := by norm_num
  bonus_lt_boxB := by norm_num
  sum_le_one := by norm_num

/-- Holding the predictor's state `pred` fixed, two-boxing strictly beats one-boxing whenever
`0 < N.bonus`. -/
theorem newcomb_cdt_oneBox_lt_twoBox (N : NewcombProblem) (pred : Bool) (hpos : 0 < N.bonus) :
    N.payoff pred true < N.payoff pred false := by
  cases pred <;> (simp [NewcombProblem.payoff]; linarith)

/-- **Naive Fixed-Prediction / CDT Dominance (`newcomb_cdt_pointwise_twoBox`)**:
Holding the predictor's state `pred : Bool` fixed, two-boxing (`act = false`) beats one-boxing
(`act = true`) by `+ N.bonus` in **every** state `pred ∈ {true, false}`. -/
theorem newcomb_cdt_pointwise_twoBox (N : NewcombProblem) (pred : Bool) :
    N.payoff pred false - N.payoff pred true = N.bonus ∧
    (0 < N.bonus → N.payoff pred true < N.payoff pred false) :=
  ⟨by cases pred <;> simp [NewcombProblem.payoff], newcomb_cdt_oneBox_lt_twoBox N pred⟩

/-- Physicalist Newcomb bridge on `Bool × Bool`: world state `(pred, act)` runs `G` both inside the
predictor (output `pred`) and inside the agent (output `act`). -/
def newcombBridge : Bridge (Bool × Bool) Unit Unit Bool where
  executes w _ _ out := out = w.1 ∨ out = w.2
  measurable_consistent _ _ := (Set.toFinite _).measurableSet

/-- Physicalist Newcomb infra-measure: Knightian/logical uncertainty over `G`'s deterministic output
`g : Bool`, represented by the two crisp correlated diagonal worlds `(true, true)` and
`(false, false)`. -/
noncomputable def newcombInfraDist : InfraMeasure (Bool × Bool) where
  carrier := {InfraPair.dirac (true, true), InfraPair.dirac (false, false)}
  nonempty := ⟨InfraPair.dirac (true, true), Set.mem_insert _ _⟩

theorem newcombInfraDist_isUnitSum : newcombInfraDist.IsUnitSum := by
  intro p hp
  rcases hp with rfl | hp
  · simp
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    simp

theorem eval_pair_eq_min {X : Type*} [MeasurableSpace X] (p₁ p₂ : InfraPair X) (f : X → ℝ) :
    (⟨{p₁, p₂}, ⟨p₁, Set.mem_insert _ _⟩⟩ : InfraDist X).eval f =
      min (p₁.eval f) (p₂.eval f) := by
  have hbdd : BddBelow (Set.range fun q : ({p₁, p₂} : Set (InfraPair X)) => q.1.eval f) := by
    refine ⟨min (p₁.eval f) (p₂.eval f), ?_⟩
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    rcases hq with rfl | hq
    · exact min_le_left _ _
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact min_le_right _ _
  refine le_antisymm ?_ ?_
  · exact le_min (ciInf_le hbdd ⟨p₁, Set.mem_insert _ _⟩)
      (ciInf_le hbdd ⟨p₂, Set.mem_insert_of_mem _ rfl⟩)
  · refine le_ciInf fun ⟨q, hq⟩ => ?_
    rcases hq with rfl | hq
    · exact min_le_left _ _
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact min_le_right _ _

private theorem mem_newcombBridge_consistentSet_diag (b : Bool) (π : Unit → Bool) :
    (b, b) ∈ newcombBridge.consistentSet () π ↔ π () = b := by
  constructor
  · intro h
    exact h () b (Or.inl rfl)
  · intro h inp out hout
    cases inp
    rcases hout with rfl | rfl <;> exact h

private theorem boundedMeasurable_newcombPayoff (N : NewcombProblem) :
    BoundedMeasurable (fun w : Bool × Bool => N.payoff w.1 w.2) :=
  BoundedMeasurable.of_unitInterval
    (fun _ _ => (Set.toFinite _).measurableSet)
    (fun w => (N.payoff_bounds w.1 w.2).1)
    (fun w => (N.payoff_bounds w.1 w.2).2)

/-- Updateless physicalist bridge evaluation of one-boxing (`fun _ => true`) equals `N.boxB`. -/
theorem newcomb_udt_eval_oneBox (N : NewcombProblem) :
    (newcombBridge.transform newcombInfraDist () (fun _ => true)).eval
        (fun w => N.payoff w.1 w.2) = N.boxB := by
  rw [newcombBridge.eval_transform_eq newcombInfraDist () _ (boundedMeasurable_newcombPayoff N),
    newcombInfraDist, eval_pair_eq_min]
  have hc1 : (true, true) ∈ newcombBridge.consistentSet () (fun _ => true) :=
    (mem_newcombBridge_consistentSet_diag true _).2 rfl
  have hc2 : (false, false) ∉ newcombBridge.consistentSet () (fun _ => true) := by
    rw [mem_newcombBridge_consistentSet_diag]; decide
  simp only [InfraPair.eval_dirac, Bridge.payoff_of_mem _ _ _ _ hc1,
    Bridge.payoff_of_notMem _ _ _ _ hc2, NewcombProblem.payoff, ite_true, add_zero]
  have hle : N.boxB ≤ 1 := by linarith [N.bonus_nonneg, N.sum_le_one]
  exact min_eq_left hle

/-- Updateless physicalist bridge evaluation of two-boxing (`fun _ => false`) equals `N.bonus`. -/
theorem newcomb_udt_eval_twoBox (N : NewcombProblem) :
    (newcombBridge.transform newcombInfraDist () (fun _ => false)).eval
        (fun w => N.payoff w.1 w.2) = N.bonus := by
  rw [newcombBridge.eval_transform_eq newcombInfraDist () _ (boundedMeasurable_newcombPayoff N),
    newcombInfraDist, eval_pair_eq_min]
  have hc1 : (true, true) ∉ newcombBridge.consistentSet () (fun _ => false) := by
    rw [mem_newcombBridge_consistentSet_diag]; decide
  have hc2 : (false, false) ∈ newcombBridge.consistentSet () (fun _ => false) :=
    (mem_newcombBridge_consistentSet_diag false _).2 rfl
  simp only [InfraPair.eval_dirac, Bridge.payoff_of_notMem _ _ _ _ hc1,
    Bridge.payoff_of_mem _ _ _ _ hc2, NewcombProblem.payoff, Bool.false_eq_true, ite_false,
    zero_add]
  have hbox0 : 0 ≤ N.boxB := le_trans N.bonus_nonneg N.bonus_lt_boxB.le
  have hle : N.bonus ≤ 1 := by linarith [N.sum_le_one, hbox0]
  exact min_eq_right hle

/-- Under `newcombBridge`, one-boxing strictly beats two-boxing. -/
theorem newcomb_udt_twoBox_lt_oneBox (N : NewcombProblem) :
    (newcombBridge.transform newcombInfraDist () (fun _ => false)).eval
        (fun w => N.payoff w.1 w.2) <
      (newcombBridge.transform newcombInfraDist () (fun _ => true)).eval
        (fun w => N.payoff w.1 w.2) := by
  rw [newcomb_udt_eval_twoBox, newcomb_udt_eval_oneBox]
  exact N.bonus_lt_boxB

/-- Under `newcombBridge`, one-boxing globally maximizes expected utility over all policies. -/
theorem newcomb_udt_le_oneBox (N : NewcombProblem) (π : Unit → Bool) :
    (newcombBridge.transform newcombInfraDist () π).eval (fun w => N.payoff w.1 w.2) ≤
      (newcombBridge.transform newcombInfraDist () (fun _ => true)).eval
        (fun w => N.payoff w.1 w.2) := by
  cases hπ : π ()
  · have hπ_eq : π = fun _ => false := by funext x; cases x; exact hπ
    rw [hπ_eq]
    exact (newcomb_udt_twoBox_lt_oneBox N).le
  · have hπ_eq : π = fun _ => true := by funext x; cases x; exact hπ
    rw [hπ_eq]

/-- **Updateless Physicalist (`UDT`) Optimality (`newcomb_udt_oneBox_optimal`)**:
Under `newcombBridge.transform newcombInfraDist`, off-diagonal counterfactuals are logically refuted
and receive Nirvāṇa `1`, evaluating one-boxing (`fun _ => true`) to `N.boxB` and two-boxing
(`fun _ => false`) to `N.bonus`. Consequently, `bridgeTransform` **strictly prefers one-boxing** and
one-boxing globally maximizes expected utility across **all** policies `π : Unit → Bool`. -/
theorem newcomb_udt_oneBox_optimal (N : NewcombProblem) :
    let u : Bool × Bool → ℝ := fun w => N.payoff w.1 w.2
    (newcombBridge.transform newcombInfraDist () (fun _ => true)).eval u = N.boxB ∧
    (newcombBridge.transform newcombInfraDist () (fun _ => false)).eval u = N.bonus ∧
    (newcombBridge.transform newcombInfraDist () (fun _ => false)).eval u <
      (newcombBridge.transform newcombInfraDist () (fun _ => true)).eval u ∧
    (∀ π : Unit → Bool,
      (newcombBridge.transform newcombInfraDist () π).eval u ≤
        (newcombBridge.transform newcombInfraDist () (fun _ => true)).eval u) :=
  ⟨newcomb_udt_eval_oneBox N, newcomb_udt_eval_twoBox N,
   newcomb_udt_twoBox_lt_oneBox N, newcomb_udt_le_oneBox N⟩

/-- Non-vacuous concrete numerical check on `canonicalNewcomb`: CDT strictly prefers two-boxing in
every state (`+1/6`), whereas `bridgeTransform` strictly prefers one-boxing (`2/3 > 1/6`). -/
theorem canonicalNewcomb_nonvacuous :
    (∀ pred : Bool, canonicalNewcomb.payoff pred true < canonicalNewcomb.payoff pred false) ∧
    (newcombBridge.transform newcombInfraDist ()
        (fun _ => false)).eval (fun w => canonicalNewcomb.payoff w.1 w.2) = 1 / 6 ∧
    (newcombBridge.transform newcombInfraDist ()
        (fun _ => true)).eval (fun w => canonicalNewcomb.payoff w.1 w.2) = 2 / 3 :=
  ⟨fun pred => newcomb_cdt_oneBox_lt_twoBox canonicalNewcomb pred (by simp [canonicalNewcomb]),
   newcomb_udt_eval_twoBox canonicalNewcomb,
   newcomb_udt_eval_oneBox canonicalNewcomb⟩

end NewcombLike

/-! ### Cross-Module Unification: `SOA.Solomonoff.Bridge` & `MultiplicityPumping` vs. `bridgeTransform` -/

section AnthropicBridgeComparison

/-- Extract an updateless physical execution `Bridge` from the logical support `{o | b.sel w o ≠ 0}`
of an anthropic `SOA.Solomonoff.Bridge W O` (`SOA.Solomonoff.BridgeMixture`) paired with an observer
input–output relation `runs : W → O → Inp → Out → Prop`. -/
def Bridge.ofSolomonoffSupport {W O Inp Out : Type*} [MeasurableSpace W]
    (b : SOA.Solomonoff.Bridge W O)
    (runs : W → O → Inp → Out → Prop)
    (hmeas : ∀ π : Inp → Out,
      MeasurableSet {w : W | ∀ inp out, (∃ o, b.sel w o ≠ 0 ∧ runs w o inp out) → π inp = out}) :
    Bridge W Unit Inp Out where
  executes w _ inp out := ∃ o, b.sel w o ≠ 0 ∧ runs w o inp out
  measurable_consistent _ π := hmeas π

/-- **Multiplicity-Scaling Invariance (`ofSolomonoffSupport_scale_invariant`)**:
Whereas `SOA.Solomonoff.Bridge.post` size-biases world posteriors whenever observer weights `b.sel w o`
are rescaled by positive multiplicity factors `mult w o ≠ 0`, `Bridge.ofSolomonoffSupport` depends
exclusively on the logical support `{o | b.sel w o ≠ 0}` and is strictly invariant under arbitrary
positive multiplicity rescaling. -/
theorem ofSolomonoffSupport_scale_invariant {W O Inp Out : Type*} [MeasurableSpace W]
    (b : SOA.Solomonoff.Bridge W O)
    (mult : W → O → ℝ≥0∞) (hmult : ∀ w o, mult w o ≠ 0)
    (runs : W → O → Inp → Out → Prop)
    (hmeas : ∀ π : Inp → Out,
      MeasurableSet {w : W | ∀ inp out, (∃ o, b.sel w o ≠ 0 ∧ runs w o inp out) → π inp = out})
    (H : InfraMeasure W) (π : Inp → Out) {u : W → ℝ} (hu : BoundedMeasurable u) :
    let b_scaled : SOA.Solomonoff.Bridge W O := ⟨fun w o => mult w o * b.sel w o⟩
    have hmeas_scaled : ∀ π' : Inp → Out,
        MeasurableSet {w : W | ∀ inp out,
          (∃ o, b_scaled.sel w o ≠ 0 ∧ runs w o inp out) → π' inp = out} := by
      intro π'
      convert hmeas π' using 1
      ext w
      simp [b_scaled, hmult w]
    ((Bridge.ofSolomonoffSupport b_scaled runs hmeas_scaled).transform H () π).eval u =
      ((Bridge.ofSolomonoffSupport b runs hmeas).transform H () π).eval u := by
  intro b_scaled hmeas_scaled
  rw [(Bridge.ofSolomonoffSupport b_scaled runs hmeas_scaled).eval_transform_eq H () π hu,
    (Bridge.ofSolomonoffSupport b runs hmeas).eval_transform_eq H () π hu]
  congr 1
  funext w
  have hcons : w ∈ (Bridge.ofSolomonoffSupport b_scaled runs hmeas_scaled).consistentSet () π ↔
      w ∈ (Bridge.ofSolomonoffSupport b runs hmeas).consistentSet () π := by
    simp [Bridge.consistentSet, Bridge.Consistent, Bridge.ofSolomonoffSupport, b_scaled, hmult w]
  by_cases hw : w ∈ (Bridge.ofSolomonoffSupport b runs hmeas).consistentSet () π
  · simp [hw, hcons.2 hw]
  · have hnw : w ∉ (Bridge.ofSolomonoffSupport b_scaled runs hmeas_scaled).consistentSet () π :=
      fun hm => hw (hcons.1 hm)
    simp [hw, hnw]

/-- Crisp infra-measure on `Bool × Bool` (`(attractive, duplicated)`) induced directly by the world
prior `SOA.Stream.Example.pumped.priorMeasure` from `SOA.Papers.Mariven.MultiplicityPumping`. -/
noncomputable def marivenPumpedInfra : InfraMeasure (Bool × Bool) :=
  InfraDist.singleton
    { m := SOA.Stream.Example.pumped.priorMeasure
      finite := inferInstance
      subprob := by simp
      b := 0
      b_nonneg := le_rfl }

/-- Physical execution bridge on `Bool × Bool` where `duplicated = true` worlds pump exhaustive
copies realizing every `Bool` action (`executes w () () out ↔ w.2 = true`). -/
def marivenPumpedSpamBridge : Bridge (Bool × Bool) Unit Unit Bool where
  executes w _ _ _ := w.2 = true
  measurable_consistent _ _ := (Set.toFinite _).measurableSet

/-- **SIA Multiplicity Pumping (`SOA.Papers.Mariven.MultiplicityPumping`) vs. Infra-Bayesian
`bridgeTransform` Immunity (`sia_pumping_vs_infra_immunity`)**:
On the exact world space `Bool × Bool` and prior `SOA.Stream.Example.pumped` from
`SOA.Papers.Mariven.MultiplicityPumping` (where `address_shift` shifts posterior credence by
`cov[1_X, count | e] / E[count | e]`):
1. **SIA / Address Bridge Pumping**: duplication strictly inflates posterior credence in
   `SOA.Stream.Example.X` from `1 / 2` to `6 / 11`;
2. **Updateless `bridgeTransform` Immunity**: under `marivenPumpedSpamBridge`, every duplicated
   exhaustive-copy world `(attr, true)` is logically refuted for all `π` (by `pumping_zero_leverage`)
   and routed to Nirvāṇa, yielding **zero** strategic policy difference across all payoffs `u`. -/
theorem sia_pumping_vs_infra_immunity :
    (SOA.Stream.Example.pumped.priorMeasure.real SOA.Stream.Example.X = 1 / 2 ∧
      (SOA.Stream.Example.pumped.addressBridge.worldPosterior ()).real SOA.Stream.Example.X =
        6 / 11 ∧
      SOA.Stream.Example.pumped.priorMeasure.real SOA.Stream.Example.X <
        (SOA.Stream.Example.pumped.addressBridge.worldPosterior ()).real SOA.Stream.Example.X) ∧
    (∀ (attr : Bool) (π : Unit → Bool),
      (attr, true) ∉ marivenPumpedSpamBridge.consistentSet () π) ∧
    (∀ (π₁ π₂ : Unit → Bool) (u : Bool × Bool → ℝ),
      (marivenPumpedSpamBridge.transform marivenPumpedInfra () π₁).eval u =
        (marivenPumpedSpamBridge.transform marivenPumpedInfra () π₂).eval u) := by
  refine ⟨⟨SOA.Stream.Example.prior_real, SOA.Stream.Example.address_real, ?_⟩,
    fun attr π => ?_, fun π₁ π₂ u => ?_⟩
  · rw [SOA.Stream.Example.prior_real, SOA.Stream.Example.address_real]
    norm_num
  · exact marivenPumpedSpamBridge.notMem_consistentSet_of_exhaustive () () (attr, true)
      (fun _ => rfl) π
  · have hu : BoundedMeasurable u := by
      refine ⟨fun _ _ => (Set.toFinite _).measurableSet,
        Finset.univ.sup' Finset.univ_nonempty (fun w => |u w|),
        le_trans (abs_nonneg (u (false, false)))
          (Finset.le_sup' (fun w => |u w|) (Finset.mem_univ (false, false))),
        fun w => Finset.le_sup' (fun w' => |u w'|) (Finset.mem_univ w)⟩
    have hcons_iff : ∀ (π : Unit → Bool) (w : Bool × Bool),
        w ∈ marivenPumpedSpamBridge.consistentSet () π ↔ w.2 = false := by
      intro π ⟨attr, dup⟩
      cases dup
      · exact ⟨fun _ => rfl, fun _ _ _ hex => by cases hex⟩
      · refine ⟨fun hc => absurd hc ?_, fun h => by cases h⟩
        exact marivenPumpedSpamBridge.notMem_consistentSet_of_exhaustive () () (attr, true)
          (fun _ => rfl) π
    rw [marivenPumpedSpamBridge.eval_transform_eq marivenPumpedInfra () π₁ hu,
      marivenPumpedSpamBridge.eval_transform_eq marivenPumpedInfra () π₂ hu]
    congr 1
    funext w
    by_cases hw : w.2 = false
    · simp [(hcons_iff π₁ w).2 hw, (hcons_iff π₂ w).2 hw]
    · simp [mt (hcons_iff π₁ w).1 hw, mt (hcons_iff π₂ w).1 hw]

end AnthropicBridgeComparison

end SOA.Embedded

#print axioms SOA.Embedded.InfraDist.eval_mono
#print axioms SOA.Embedded.InfraDist.eval_concave
#print axioms SOA.Embedded.InfraDist.eval_add_const_of_isCrisp
#print axioms SOA.Embedded.InfraDist.eval_const_one_of_unitSum
#print axioms SOA.Embedded.InfraDist.nirvana_not_shift_equivariant
#print axioms SOA.Embedded.InfraDist.eval_eq_iInf_dualPenalty
#print axioms SOA.Embedded.InfraDist.dualPenalty_singleton_eq
#print axioms SOA.Embedded.InfraDist.dualPenalty_closed_epigraph
#print axioms SOA.Embedded.InfraDist.eval_mix
#print axioms SOA.Embedded.eval_universalInfraPrior
#print axioms SOA.Embedded.Bridge.transform_isUnitSum
#print axioms SOA.Embedded.Bridge.eval_transform_eq
#print axioms SOA.Embedded.Bridge.nirvana_invariant
#print axioms SOA.Embedded.dominance_without_locator_cost
#print axioms SOA.Embedded.loss_bridgeTransform_universalInfraPrior
#print axioms SOA.Embedded.cartesian_locator_penalty_contrast
#print axioms SOA.Embedded.zero_copies_zero_leverage
#print axioms SOA.Embedded.existence_weighted_leverage
#print axioms SOA.Embedded.pumping_zero_leverage
#print axioms SOA.Embedded.stochastic_spam_leverage_decay
#print axioms SOA.Embedded.newcomb_cdt_pointwise_twoBox
#print axioms SOA.Embedded.newcomb_udt_oneBox_optimal
#print axioms SOA.Embedded.canonicalNewcomb_nonvacuous
#print axioms SOA.Embedded.ofSolomonoffSupport_scale_invariant
#print axioms SOA.Embedded.sia_pumping_vs_infra_immunity

