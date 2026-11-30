import Mathlib

/-!
# SOA as a mixture of bridge rules: the general statement

`SOA.lean` handles Stuart's two four-world problems. This file covers any world space.

* worlds `W`: any measurable space with any measure `μ` (continuous cosmological
  parameters, unbounded populations, …). This is the world part of the programs;
* observers `O`: a finite set of candidate observers (who exists is up to the world);
* a **bridge** `b.sel w o : ℝ≥0∞`: the program weight that, given world `w`, sends
  observer `o`'s stream to the output tape;
* a life kernel `K o h`: weight of history `h` for observer `o`. **It depends on the
  observer, not on the rest of the world.** This is the modelling assumption of the whole
  file (in Stuart's problems: the coin decides whether the other observer exists and does not
  otherwise affect your life). `postDep` allows a world-dependent kernel `K w o h`;
  `postDep_eq_labelPost_of_exclusive` states the cancellation under the exact condition it
  needs (on `o`'s history the kernel is the same in every world), and
  `postDep_ne_labelPost_example` shows that it fails without that condition: an exclusive
  history whose likelihood depends on the world is evidence about the world beyond existence.

`joint μ b K h E = ∫⁻ w in E, Σ_o b.sel w o * K o h ∂μ` is the `P_L`-weight of
"world in `E`, and the output begins with `h`".

Results:

* `post_eq_labelPost_of_exclusive`: given a history that only `o` can have, the posterior on any
  event
  `E` is `∫⁻_E sel(·, o) / ∫⁻ sel(·, o)`. The life history drops out entirely.
* `post_eq_post_of_exclusive`: so any two such histories, under any two kernels, agree.
* `labelPost_addressBridge`: a bridge that gives every existing observer the same fixed weight
  (fixed addresses; halts on empty ones) yields **exactly SIA**.
* `labelPost_censusBridge` (a definitional characterisation): the census bridge on a reference
  class `R`
  is **exactly SSA with reference class `R`**, for every `R`; `sum_censusBridge_sel` is the
  substantive fact behind it (the census hands out total weight one in every world).
* `post_mix_of_exclusive`: `P_L` sums over bridges, so the SOA answer is
  `Σ aᵢ ∫⁻_E selᵢ / Σ aᵢ Zᵢ`, with `Zᵢ = ∫⁻ selᵢ(·, o)`. That is an average of the SSA and SIA
  answers, weighted by description length (`aᵢ`) times an evidence factor `Zᵢ` that is the
  same for every `o`-only history. Experience after one becomes distinguishable cannot
  move the weights.
* `tendsto_labelPost_dilutedBy`: SSA with a reference class diluted by bystanders tends to SIA as
  the bystander counts grow, when the counts in different worlds differ by amounts that stay
  bounded (count `a k + d w`); `tendsto_labelPost_diluted` is the case of equal counts.
  `tendsto_labelPost_dilutedBy_headsOnly` and `labelPost_dilutedBy_proportional` show that the
  condition
  cannot be dropped: bystanders in heads worlds only give limit `0`, and counts `k` versus
  `2k + 1` (both tending to infinity uniformly) give `2/3`, while SIA gives `1/2`.

Reference: `P_L` is from Armstrong's post (`source/post.md`).
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.General

variable {W O H : Type*}

/-- A bridge rule: program weight for "given world `w`, output observer `o`'s stream". -/
structure Bridge (W O : Type*) where
  /-- `sel w o`: program weight for "in world `w`, output observer `o`'s stream". -/
  sel : W → O → ℝ≥0∞

/-- `P_L`-weight of: the world lies in `E`, and the output stream begins with `h`. -/
noncomputable def joint [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑ o, b.sel w o * K o h ∂μ

/-- `P(world ∈ E | h)`. -/
noncomputable def post [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  joint μ b K h E / joint μ b K h Set.univ

/-- The posterior from the bare fact "I am observer `o`", with no life history. -/
noncomputable def labelPost [MeasurableSpace W]
    (μ : Measure W) (b : Bridge W O) (o : O) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, b.sel w o ∂μ) / ∫⁻ w, b.sel w o ∂μ

/-- `h` is a history that only `o` can have. -/
def Exclusive (K : O → H → ℝ≥0∞) (o : O) (h : H) : Prop :=
  (∀ o', o' ≠ o → K o' h = 0) ∧ K o h ≠ 0 ∧ K o h ≠ ∞

theorem joint_eq_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞)
    (o : O) (h : H) (hx : Exclusive K o h) (E : Set W) :
    joint μ b K h E = (∫⁻ w in E, b.sel w o ∂μ) * K o h := by
  unfold joint
  have : ∀ w, ∑ o', b.sel w o' * K o' h = b.sel w o * K o h := fun w =>
    Finset.sum_eq_single o (fun o' _ ho' => by rw [hx.1 o' ho', mul_zero])
      (fun h' => absurd (Finset.mem_univ o) h')
  simp_rw [this]
  exact lintegral_mul_const' _ _ hx.2.2

/-- **Life history cancels.** This uses that the life kernel `K o h` does not depend on the
world; see `postDep_eq_labelPost_of_exclusive` for the condition with a world-dependent kernel
and `postDep_ne_labelPost_example` for the failure without it. -/
theorem post_eq_labelPost_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞)
    (o : O) (h : H) (hx : Exclusive K o h) (E : Set W) :
    post μ b K h E = labelPost μ b o E := by
  rw [post, joint_eq_of_exclusive μ b K o h hx, joint_eq_of_exclusive μ b K o h hx,
    ENNReal.mul_div_mul_right _ _ hx.2.1 hx.2.2, Measure.restrict_univ, labelPost]

/-- **Timing of validation, divergence of lives: irrelevant.** -/
theorem post_eq_post_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) {H₁ H₂ : Type*}
    (K₁ : O → H₁ → ℝ≥0∞) (K₂ : O → H₂ → ℝ≥0∞) (o : O) (h₁ : H₁) (h₂ : H₂)
    (hx₁ : Exclusive K₁ o h₁) (hx₂ : Exclusive K₂ o h₂) (E : Set W) :
    post μ b K₁ h₁ E = post μ b K₂ h₂ E := by
  rw [post_eq_labelPost_of_exclusive μ b K₁ o h₁ hx₁, post_eq_labelPost_of_exclusive μ b K₂ o h₂
      hx₂]

/-! ## Finite world spaces -/

/-- The uniform law on a finite world space (`Ω = |W|` equiprobable worlds). -/
noncomputable def uniform (W : Type*) [Fintype W] [MeasurableSpace W] : Measure W :=
  (Fintype.card W : ℝ≥0∞)⁻¹ • Measure.count

theorem uniform_singleton [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Nonempty W] (w : W) : uniform W {w} = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  simp [uniform]

/-- On a finite world space, integrals over an event are finite sums. -/
theorem lintegral_restrict_fintype [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure W) (S : Set W) (g : W → ℝ≥0∞) :
    ∫⁻ w in S, g w ∂μ = ∑ w, S.indicator g w * μ {w} := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.restrict_apply (measurableSet_singleton w)]
  by_cases hw : w ∈ S
  · rw [Set.indicator_of_mem hw, Set.singleton_inter_of_mem hw]
  · rw [Set.indicator_of_notMem hw, Set.singleton_inter_of_notMem hw, measure_empty, zero_mul,
      mul_zero]

/-! ### World-dependent life kernels -/

/-- `P_L`-weight of "world in `E`, output begins with `h`" when the life kernel may depend on
the world: `K w o h`. -/
noncomputable def jointDep [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : W → O → H → ℝ≥0∞) (h : H) (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑ o, b.sel w o * K w o h ∂μ

/-- `P(world ∈ E | h)` with a world-dependent life kernel. -/
noncomputable def postDep [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : W → O → H → ℝ≥0∞) (h : H) (E : Set W) : ℝ≥0∞ :=
  jointDep μ b K h E / jointDep μ b K h Set.univ

theorem postDep_const [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    postDep μ b (fun _ => K) h E = post μ b K h E := rfl

/-- **Life history cancels, under the exact condition it needs.** If in every world only `o`
can have the history `h`, and `o`'s weight for `h` is the same number `k` in every world, the
posterior is the label posterior. -/
theorem postDep_eq_labelPost_of_exclusive [MeasurableSpace W] [Fintype O]
    (μ : Measure W) (b : Bridge W O) (K : W → O → H → ℝ≥0∞) (o : O) (h : H)
    (hother : ∀ w o', o' ≠ o → K w o' h = 0) {k : ℝ≥0∞} (hk : ∀ w, K w o h = k)
    (hk0 : k ≠ 0) (hkt : k ≠ ∞) (E : Set W) :
    postDep μ b K h E = labelPost μ b o E := by
  classical
  have e : ∀ S, jointDep μ b K h S = joint μ b (fun o' h' => if o' = o then k else 0) h S := by
    intro S
    unfold jointDep joint
    congr 1
    funext w
    refine Finset.sum_congr rfl fun o' _ => ?_
    by_cases ho : o' = o
    · subst ho; simp [hk]
    · simp [ho, hother w o' ho]
  rw [postDep, e, e]
  exact post_eq_labelPost_of_exclusive μ b _ o h
    ⟨fun o' ho => by simp [ho], by simpa using hk0, by simpa using hkt⟩ E

/-- **Without that condition the cancellation fails.** Two equiprobable worlds, one observer
who exists in both with the same bridge weight, so the label posterior on `true` is `1/2`; but
her history is twice as likely in world `true`, so the posterior is `2/3`. -/
theorem postDep_ne_labelPost_example :
    postDep Measure.count (⟨fun _ _ => 1⟩ : Bridge Bool Unit)
        (fun w _ _ => bif w then 1 else 2⁻¹) () {true} = (1 + 2⁻¹)⁻¹ ∧
      labelPost Measure.count (⟨fun _ _ => 1⟩ : Bridge Bool Unit) () {true} = 2⁻¹ ∧
      (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ 2⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [postDep, jointDep, jointDep, lintegral_restrict_fintype, Measure.restrict_univ,
      lintegral_fintype]
    simp
  · rw [labelPost, lintegral_restrict_fintype, lintegral_fintype]
    simp [one_add_one_eq_two]
  · intro h
    have h' := congrArg (·⁻¹) h
    simp only [inv_inv] at h'
    have hlt : (1 : ℝ≥0∞) + 2⁻¹ < 1 + 1 :=
      ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
    rw [one_add_one_eq_two] at hlt
    exact hlt.ne h'

/-! ## Classical anthropic theories are bridges -/

/-- SIA for an exclusive history: weight each world by the number of observers with that
history, i.e. by whether `o` exists. -/
noncomputable def siaPost [MeasurableSpace W]
    (μ : Measure W) (alive : W → O → Prop) (o : O) (E : Set W) :
    ℝ≥0∞ :=
  μ (E ∩ {w | alive w o}) / μ {w | alive w o}

/-- Fixed-address bridge: weight `c` on every observer who exists (halt on empty addresses). -/
noncomputable def addressBridge (alive : W → O → Prop) [∀ w o, Decidable (alive w o)]
    (c : ℝ≥0∞) : Bridge W O :=
  ⟨fun w o => if alive w o then c else 0⟩

theorem labelPost_addressBridge [MeasurableSpace W]
    (μ : Measure W) (alive : W → O → Prop) [∀ w o, Decidable (alive w o)]
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hc : c ≠ ∞) (o : O) (hm : MeasurableSet {w | alive w o})
    (E : Set W) (hE : MeasurableSet E) :
    labelPost μ (addressBridge alive c) o E = siaPost μ alive o E := by
  have key : ∀ S : Set W, MeasurableSet S →
      ∫⁻ w in S, (addressBridge alive c).sel w o ∂μ = c * μ (S ∩ {w | alive w o}) := by
    intro S hS
    have : (fun w => (addressBridge alive c).sel w o) = {w | alive w o}.indicator (fun _ => c) := by
      funext w; simp [addressBridge, Set.indicator]
    rw [this, lintegral_indicator_const hm, Measure.restrict_apply hm, Set.inter_comm]
  rw [labelPost, key E hE, ← Measure.restrict_univ (μ := μ), key _ MeasurableSet.univ,
    Measure.restrict_univ, Set.univ_inter, ENNReal.mul_div_mul_left _ _ hc0 hc, siaPost]

/-- SSA with reference class `R` for an exclusive history: within each world, split the
world's weight evenly over `R w`. -/
noncomputable def ssaPost [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) (R : W → Finset O) (o : O) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, (if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0) ∂μ) /
    ∫⁻ w, (if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0) ∂μ

/-- Census bridge on reference class `R`: list `R w`, choose a member uniformly. -/
noncomputable def censusBridge [DecidableEq O] (R : W → Finset O) : Bridge W O :=
  ⟨fun w o => if o ∈ R w then ((R w).card : ℝ≥0∞)⁻¹ else 0⟩

/-- Every SSA reference class is a bridge: the census bridge on `R` *is* SSA(`R`).
Together with `labelPost_addressBridge`: each bridge program inside `P_L` implements one classical
theory, so choosing the bridge is choosing the theory. -/
theorem labelPost_censusBridge [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) (R : W → Finset O) (o : O) (E : Set W) :
    labelPost μ (censusBridge R) o E = ssaPost μ R o E := rfl

/-- A bridge census over `R` gives the census-bridge weight `1/|R w|` only to members, and the
total weight it hands out in each world is exactly one whenever `R w` is nonempty. That
normalisation is what makes it SSA, and it is the only difference from `addressBridge`. -/
theorem sum_censusBridge_sel [Fintype O] [DecidableEq O] (R : W → Finset O) (w : W) (hne : (R
    w).Nonempty) :
    ∑ o, (censusBridge R).sel w o = 1 := by
  simp only [censusBridge]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simpa using hne.ne_empty) (by simp)

/-! ## `P_L` is a mixture of bridges -/

/-- The mixture of bridges with program weights `a i` (`≈ 2^{-K(bridge i)}`). -/
noncomputable def mix {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) (b : ι → Bridge W O) :
    Bridge W O :=
  ⟨fun w o => ∑ i, a i * (b i).sel w o⟩

/-- **SOA's answer is a description-length-weighted average of SSA/SIA answers.** For any
history only `o` can have, the posterior is `Σ aᵢ·∫⁻_E selᵢ / Σ aᵢ·Zᵢ`. The bridge weights
`aᵢ·Zᵢ` do not depend on the history: no experience after it becomes distinguishable,
validation included, can shift them. -/
theorem post_mix_of_exclusive [MeasurableSpace W] [Fintype O] {ι : Type*} [Fintype ι]
    (μ : Measure W) (a : ι → ℝ≥0∞)
    (b : ι → Bridge W O) (o : O) (hb : ∀ i, Measurable fun w => (b i).sel w o)
    (K : O → H → ℝ≥0∞) (h : H) (hx : Exclusive K o h) (E : Set W) :
    post μ (mix a b) K h E =
      (∑ i, a i * ∫⁻ w in E, (b i).sel w o ∂μ) / ∑ i, a i * ∫⁻ w, (b i).sel w o ∂μ := by
  rw [post_eq_labelPost_of_exclusive μ _ K o h hx, labelPost]
  simp only [mix]
  rw [lintegral_finsetSum _ (fun i _ => (hb i).const_mul (a i)),
    lintegral_finsetSum _ (fun i _ => (hb i).const_mul (a i))]
  simp_rw [lintegral_const_mul _ (hb _)]

/-! ## Dilution: SSA with a large reference class is SIA -/

/-- Census over the subjects `S w` plus `n` bystanders who never share their history. -/
noncomputable def diluted [DecidableEq O] (S : W → Finset O) (n : ℕ) : Bridge W O :=
  ⟨fun w o => if o ∈ S w then (((S w).card + n : ℕ) : ℝ≥0∞)⁻¹ else 0⟩

lemma nat_mul_inv_add (c n : ℕ) (hn : n ≠ 0) :
    (n : ℝ≥0∞) * ((c + n : ℕ) : ℝ≥0∞)⁻¹ = (1 + (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)⁻¹ := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [← inv_inv ((n : ℝ≥0∞) * _)]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hn') (Or.inl (ENNReal.natCast_ne_top n)), inv_inv, Nat.cast_add,
    mul_add, ENNReal.inv_mul_cancel hn' (ENNReal.natCast_ne_top n), add_comm, mul_comm]

lemma tendsto_nat_mul_inv_add (c : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ≥0∞) * ((c + n : ℕ) : ℝ≥0∞)⁻¹) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ => (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (by simp))
  have h1 : Filter.Tendsto (fun n : ℕ => (1 + (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹)⁻¹) Filter.atTop
      (nhds 1) := by
    have h2 : Filter.Tendsto (fun n : ℕ => 1 + (c : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) Filter.atTop
        (nhds 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add h0
    have h3 := tendsto_inv_iff.2 h2
    rwa [inv_one] at h3
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn
  rw [nat_mul_inv_add c n hn]

/-- Census over the subjects `S w` plus `n w` bystanders who never share their history; the
number of bystanders may depend on the world. -/
noncomputable def dilutedBy [DecidableEq O] (S : W → Finset O) (n : W → ℕ) : Bridge W O :=
  ⟨fun w o => if o ∈ S w then (((S w).card + n w : ℕ) : ℝ≥0∞)⁻¹ else 0⟩

theorem diluted_eq_dilutedBy [DecidableEq O] (S : W → Finset O) (n : ℕ) :
    diluted S n = dilutedBy S fun _ => n := rfl

/-- **SSA → SIA under dilution, with world-dependent bystander counts.** In world `w` at stage
`k` there are `a k + d w` bystanders: a common count `a k → ∞` plus an arbitrary
world-dependent offset `d w` that does not grow with `k`. Then the SSA answer for an exclusive
history tends to the SIA answer, for every finite world measure.

The condition is that the counts become *relatively* equal across worlds, not merely large:
`labelPost_dilutedBy_proportional` has bystander counts `k` and `2k + 1` (both `→ ∞` uniformly)
and limit `2/3 ≠ 1/2`, and `tendsto_labelPost_dilutedBy_headsOnly` puts bystanders in heads worlds
only (limit `0`). -/
theorem tendsto_labelPost_dilutedBy [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) [IsFiniteMeasure μ] (S : W → Finset O) (o : O)
    (hm : MeasurableSet {w | o ∈ S w}) (hcard : Measurable fun w => (S w).card)
    (a : ℕ → ℕ) (ha : Filter.Tendsto a Filter.atTop Filter.atTop) (d : W → ℕ) (hd : Measurable d)
    (E : Set W) (hpos : μ {w | o ∈ S w} ≠ 0) :
    Filter.Tendsto (fun k => labelPost μ (dilutedBy S fun w => a k + d w) o E) Filter.atTop
      (nhds (siaPost μ (fun w o => o ∈ S w) o E)) := by
  -- scaled integrand `a k * sel_k`: tends to the indicator of `o ∈ S w`, dominated by it
  set g : ℕ → W → ℝ≥0∞ := fun k w => (a k : ℝ≥0∞) * (dilutedBy S fun w => a k + d w).sel w o
    with hg
  have hsel : ∀ k w, o ∈ S w → (dilutedBy S fun w => a k + d w).sel w o =
      ((((S w).card + d w) + a k : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k w hw
    simp only [dilutedBy, hw, ite_true]
    rw [show (S w).card + (a k + d w) = (S w).card + d w + a k by omega]
  have hgm : ∀ k, Measurable (g k) := by
    intro k
    refine Measurable.const_mul ?_ _
    refine Measurable.ite hm ?_ measurable_const
    exact (measurable_from_nat.comp (hcard.add (measurable_const.add hd))).inv
  have hlim : ∀ w, Filter.Tendsto (fun k => g k w) Filter.atTop
      (nhds ({w | o ∈ S w}.indicator (fun _ => (1 : ℝ≥0∞)) w)) := by
    intro w
    by_cases hw : o ∈ S w
    · rw [Set.indicator_of_mem (show w ∈ {w | o ∈ S w} from hw)]
      refine ((tendsto_nat_mul_inv_add ((S w).card + d w)).comp ha).congr fun k => ?_
      simp only [Function.comp_apply, hg, hsel k w hw]
    · simp [hg, dilutedBy, hw]
  have hbound : ∀ k w, g k w ≤ {w | o ∈ S w}.indicator (fun _ => (1 : ℝ≥0∞)) w := by
    intro k w
    by_cases hw : o ∈ S w
    · rw [Set.indicator_of_mem (show w ∈ {w | o ∈ S w} from hw), hg]
      dsimp only
      rw [hsel k w hw]
      rcases Nat.eq_zero_or_pos (a k) with h0 | hk
      · simp [h0]
      · rw [nat_mul_inv_add _ _ hk.ne']
        exact ENNReal.inv_le_one.mpr le_self_add
    · simp [hg, dilutedBy, hw]
  have hint : ∀ ν : Measure W, IsFiniteMeasure ν →
      Filter.Tendsto (fun k => ∫⁻ w, g k w ∂ν) Filter.atTop (nhds (ν {w | o ∈ S w})) := by
    intro ν _
    have e : ν {w | o ∈ S w} = ∫⁻ w, {w | o ∈ S w}.indicator (fun _ => (1 : ℝ≥0∞)) w ∂ν := by
      rw [lintegral_indicator_const hm, one_mul]
    rw [e]
    refine tendsto_lintegral_of_dominated_convergence _ (fun k => hgm k)
      (fun k => Filter.Eventually.of_forall (hbound k)) ?_ (Filter.Eventually.of_forall hlim)
    rw [← e]; exact measure_ne_top _ _
  have hE' := hint (μ.restrict E) inferInstance
  have hU := hint μ inferInstance
  rw [Measure.restrict_apply hm, Set.inter_comm] at hE'
  have hdiv := ENNReal.Tendsto.div hE' (Or.inr hpos) hU (Or.inl (measure_ne_top _ _))
  refine hdiv.congr' ?_
  filter_upwards [ha.eventually_ne_atTop 0] with k hk
  simp only [hg, labelPost]
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hk) (ENNReal.natCast_ne_top _)]

/-- **SSA → SIA under dilution.** Put any number of subjects per world (`S w`) among `n`
bystanders whose histories differ from theirs. As `n → ∞` the SSA answer for an exclusive
history tends to the SIA answer, for every world measure. This is why an experiment that
programs cannot pick out more cheaply than "an observer somewhere in the cosmos" gives
thirder answers, whatever the history graph looks like. The bystander count may also depend
on the world: `tendsto_labelPost_dilutedBy`. -/
theorem tendsto_labelPost_diluted [MeasurableSpace W] [DecidableEq O]
    (μ : Measure W) [IsFiniteMeasure μ] (S : W → Finset O) (o : O)
    (hm : MeasurableSet {w | o ∈ S w}) (hcard : Measurable fun w => (S w).card)
    (E : Set W) (hpos : μ {w | o ∈ S w} ≠ 0) :
    Filter.Tendsto (fun n => labelPost μ (diluted S n) o E) Filter.atTop
      (nhds (siaPost μ (fun w o => o ∈ S w) o E)) :=
  tendsto_labelPost_dilutedBy μ S o hm hcard id Filter.tendsto_id (fun _ => 0) measurable_const E
      hpos

/-! ### Dilution that is not uniform across worlds does not give SIA

Two worlds `true` (heads) and `false` (tails) with counting measure, one subject who exists in
both, so SIA gives `P(heads) = 1/2`. -/

/-- The SIA answer in the two-world model is `1/2`. -/
theorem siaPost_bool :
    siaPost Measure.count (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) ()
      {true} = 2⁻¹ := by
  simp [siaPost, Measure.count_apply_finite _ (Set.toFinite _)]

/-- In the two-world model the posterior on heads is `sel true / (sel true + sel false)`. -/
theorem labelPost_bool (b : Bridge Bool Unit) :
    labelPost Measure.count b () {true} = b.sel true () / (b.sel true () + b.sel false ()) := by
  rw [labelPost, lintegral_singleton, lintegral_fintype, Fintype.sum_bool]
  simp only [Measure.count_singleton, mul_one]

/-- Bystanders in heads worlds only (`k` of them): the SSA answer tends to `0`, not to SIA's
`1/2`. -/
theorem tendsto_labelPost_dilutedBy_headsOnly :
    Filter.Tendsto (fun k : ℕ => labelPost Measure.count
        (dilutedBy (fun _ : Bool => (Finset.univ : Finset Unit)) fun w => bif w then k else 0)
        () {true}) Filter.atTop (nhds 0) ∧
      siaPost Measure.count (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) ()
        {true} ≠ 0 := by
  refine ⟨?_, by rw [siaPost_bool]; simp⟩
  have hx : Filter.Tendsto (fun k : ℕ => (((1 + k : ℕ)) : ℝ≥0∞)⁻¹) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp
      (Filter.tendsto_atTop_mono (fun k => Nat.le_add_left k 1) Filter.tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => zero_le)
    fun k => ?_
  simp only [labelPost_bool, dilutedBy, Finset.mem_univ, ite_true, Finset.card_univ,
    Fintype.card_unit, Bool.cond_true, Bool.cond_false, Nat.add_zero, Nat.cast_one, inv_one]
  exact (ENNReal.div_le_div_left (le_add_self : (1 : ℝ≥0∞) ≤ _ + 1) _).trans (div_one _).le

/-- Bystander counts `k` in heads worlds and `2k + 1` in tails worlds: both go to infinity
uniformly, yet the SSA answer is `(1 + 2⁻¹)⁻¹ = 2/3` at every stage, not SIA's `1/2`. -/
theorem labelPost_dilutedBy_proportional (k : ℕ) :
    labelPost Measure.count
        (dilutedBy (fun _ : Bool => (Finset.univ : Finset Unit))
          fun w => bif w then k else 2 * k + 1) () {true} = (1 + 2⁻¹)⁻¹ ∧
      (1 + 2⁻¹ : ℝ≥0∞)⁻¹ ≠ siaPost Measure.count
        (fun (_ : Bool) (o : Unit) => o ∈ (Finset.univ : Finset Unit)) () {true} := by
  constructor
  · simp only [labelPost_bool, dilutedBy, Finset.mem_univ, ite_true, Finset.card_univ,
      Fintype.card_unit, Bool.cond_true, Bool.cond_false]
    set x : ℝ≥0∞ := ((1 + k : ℕ) : ℝ≥0∞)⁻¹
    have hx0 : x ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    have hxt : x ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega))
    have h2 : (((1 + (2 * k + 1)) : ℕ) : ℝ≥0∞)⁻¹ = 2⁻¹ * x := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      congr 1
      push_cast
      ring
    rw [h2, show x + 2⁻¹ * x = (1 + 2⁻¹) * x by ring]
    calc x / ((1 + 2⁻¹) * x) = 1 * x / ((1 + 2⁻¹) * x) := by rw [one_mul]
      _ = 1 / (1 + 2⁻¹) := ENNReal.mul_div_mul_right _ _ hx0 hxt
      _ = (1 + 2⁻¹)⁻¹ := one_div _
  · rw [siaPost_bool]
    intro h
    have h' := congrArg (·⁻¹) h
    simp only [inv_inv] at h'
    have hlt : (1 : ℝ≥0∞) + 2⁻¹ < 1 + 1 :=
      ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
    rw [one_add_one_eq_two] at hlt
    exact hlt.ne h'


/-! ### Deprecated names -/

@[deprecated joint_eq_of_exclusive (since := "2026-11-30")]
alias joint_exclusive := joint_eq_of_exclusive
@[deprecated post_eq_labelPost_of_exclusive (since := "2026-11-30")]
alias post_exclusive := post_eq_labelPost_of_exclusive
@[deprecated post_eq_post_of_exclusive (since := "2026-11-30")]
alias history_irrelevant := post_eq_post_of_exclusive
@[deprecated labelPost_addressBridge (since := "2026-11-30")]
alias sia_bridge := labelPost_addressBridge
@[deprecated labelPost_censusBridge (since := "2026-11-30")]
alias ssa_bridge := labelPost_censusBridge
@[deprecated sum_censusBridge_sel (since := "2026-11-30")]
alias census_total := sum_censusBridge_sel
@[deprecated post_mix_of_exclusive (since := "2026-11-30")]
alias mixture_exclusive := post_mix_of_exclusive
@[deprecated tendsto_labelPost_dilutedBy (since := "2026-11-30")]
alias dilutedBy_tendsto_sia := tendsto_labelPost_dilutedBy
@[deprecated tendsto_labelPost_diluted (since := "2026-11-30")]
alias diluted_tendsto_sia := tendsto_labelPost_diluted
@[deprecated tendsto_labelPost_dilutedBy_headsOnly (since := "2026-11-30")]
alias dilutedBy_heads_only_not_sia := tendsto_labelPost_dilutedBy_headsOnly
@[deprecated labelPost_dilutedBy_proportional (since := "2026-11-30")]
alias dilutedBy_proportional_not_sia := labelPost_dilutedBy_proportional

end SOA.General
