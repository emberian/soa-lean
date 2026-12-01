import SOA.FNC
import SOA.Papers.Armstrong.DSIA

/-!
# Infinite worlds: FNC, SIA, SSA, D-SIA and SOA

Sources (read): Neal 2006 (`source/neal/neal2006.txt`) §6 opening and §7.2; Armstrong, "III.
Anthropic reasoning has issues with infinite worlds; D-SIA can fix this"
(`source/armstrong/wZFxgrQmA8Gfmw7AG.md`); Armstrong's SOA post §3.1-3.2 (`source/post.md`).
D-SIA on finitely many worlds is in `SOA/Papers/Armstrong/DSIA.lean` (adopted from lane I's draft).

An infinite world is handled two ways: exactly (`ℕ∞` populations, `Measure.infinitePi`), and as
the limit of finite truncations (counts `a k w → n w`).

## Main results

* Tools: `tendsto_ratio_of_dominated` (normalised weights converge under domination),
  `tendsto_ratio_zero` (Fatou: if the limiting total is infinite, every event of bounded weight
  loses all its probability).
* **FNC** (Neal §7.2). `infinitePi_someMatch`: with infinitely many independent candidates,
  somebody has my exact memories with probability `1`. `fncPostE_top`: if every world is
  infinite, FNC is the prior; `fnc_infiniteBeauty`: Infinite Sleeping Beauty gives `1/2`.
  `matchProbE ε ⊤ = 1` is stipulated (for every `ε`, including `ε = 0`), so `fncPostE_top` needs
  no `ε ≠ 0` hypothesis; the convergence results do. `tendsto_fncPostOf_trunc`: every truncation
  converges to the same value, so FNC's verdict *in the limit* is truncation-independent. At a
  finite truncation it is not: on `(k, 2k)` truncations of Infinite Sleeping Beauty heads gets
  `1/(2 + (1-ε)^k)` (`fncPostOf_trunc_beauty`), which is `≈ 1/3` when `εk ≪ 1` (Neal's regime)
  and tends to `1/2` as `k → ∞`; the limits `ε → 0` and `k → ∞` do not commute. `fncPostE_ge` (Neal §6): an event with a candidate in every world keeps
  at least `ε` times its prior, whatever the populations elsewhere; FNC's preference for big or
  infinite worlds is bounded. `tendsto_fncPostOf_zero`, `fncPostOf_fourPow_tendsto_zero`: if the
  expected population is infinite, the limit `ε → 0` sends every bounded hypothesis to `0`.
* **SIA and SSA** (post III, problems 1 and 2). `tendsto_countPost_trunc_zero`,
  `countPost_fourPowTrunc_tendsto_zero`: with infinite expected population SIA loses every
  bounded hypothesis along every truncation (no limit distribution; Armstrong's `4ⁿ`/`2⁻ⁿ`
  example). `countPost_window`, `ssaPost_window`, `window_answers_differ`,
  `countPost_window_scale`, `mem_window_eventually`: on exhausting windows of Infinite Sleeping
  Beauty SIA gives heads `α/(2α+β)` and SSA (room 1) `(α+β)/(2α+β)`, so the same infinite world
  gives different answers depending on the exhaustion. The dependence appears only for windows
  that split galaxies (`α ≠ β`): any exhaustion by whole galaxies (`α = β`) gives SIA `1/3`
  (Armstrong's Question 1 versus Question 2).
* **D-SIA** (post III). `errorsQ_window`: a reparametrisation, writing a window's room
  frequencies in the tails world in the form of Armstrong's "errors" distribution. Armstrong
  aggregates by density, which on the error-free world gives `ε = 0` uniquely.
  `dsiaPost_errors_mem`: D-SIA's answer for Infinite Sleeping Beauty lies in `[1/2, 2/3]` and is
  `2/3` exactly at `ε = 0`; values below `2/3` come from genuine errors (Armstrong's
  `ε = 10⁻¹²`) or from non-density windows, which he excludes. `lintegral_dsiaW_le`: modal control bounds the total
  by `1/λ²`. `lamStar_sum`, `lamStar_mode_ge`, `lamStar_of_le`, `simpson_le_lamStar`: Armstrong's
  `λ ⋆ q` is a modally controlled distribution, equal to `q` for small `λ`, and approximates
  from below. `tendsto_dsiaPostC_lamStar`: the approximations converge when D-SIA is finite;
  `tendsto_dsiaPostC_lamStar_zero` with `dsia_fourPow`: when it is not (Armstrong's example has
  infinite D-SIA weight too), every world's probability tends to `0`.
* **Complete per-world codes = census, by construction** (cf. post §3.2). `tjoint_le`: a bridge
  obeys Kraft's inequality, so no population, finite or infinite, gives a world more than its
  prior. `tjoint_copied`, `tjoint_copied_same`: with a *complete* code for the copy index in
  each world (`∑ c = 1`), one world, `n` copies and infinitely many copies get the same weight;
  this is the census, assumed through the choice of code, not a confirmation of Stuart's §3.2.
  Kraft alone does not give it: one shared prefix code for addresses (`2^-(o+1)`) obeys Kraft in
  every world and gives an infinite world `2/3` against a one-observer world from a `1/2` prior
  (`sharedAddr_post`). `tjoint_copied_one_eq_top`: SIA's weight-one-per-copy bridge breaks Kraft
  and gives infinite weight.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Infinite

open SOA.FNC

variable {W : Type*} [MeasurableSpace W]

/-! ## Ratios of integrals along approximations from below -/

/-- **Ratios of integrals converge under domination.** If `F i → f` pointwise, `F i ≤ g` with
`∫ g < ∞`, and `∫ f ≠ 0`, the normalised weights converge. -/
theorem tendsto_ratio_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [l.NeBot] (μ : Measure W) {F : ι → W → ℝ≥0∞} {f g : W → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    (hle : ∀ i w, F i w ≤ g w) (hlim : ∀ w, Tendsto (fun i => F i w) l (𝓝 (f w)))
    (hg : ∫⁻ w, g w ∂μ ≠ ∞) (hpos : ∫⁻ w, f w ∂μ ≠ 0) (E : Set W) :
    Tendsto (fun i => (∫⁻ w in E, F i w ∂μ) / ∫⁻ w, F i w ∂μ) l
      (𝓝 ((∫⁻ w in E, f w ∂μ) / ∫⁻ w, f w ∂μ)) := by
  have hnum := tendsto_lintegral_filter_of_dominated_convergence (μ := μ.restrict E) g
    (.of_forall hF) (.of_forall fun i => .of_forall (hle i))
    (ne_top_of_le_ne_top hg (setLIntegral_le_lintegral _ _)) (.of_forall hlim)
  have hden := tendsto_lintegral_filter_of_dominated_convergence (μ := μ) g
    (.of_forall hF) (.of_forall fun i => .of_forall (hle i)) hg (.of_forall hlim)
  have hfin : ∫⁻ w, f w ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hg (lintegral_mono fun w => ?_)
    exact le_of_tendsto' (hlim w) fun i => hle i w
  exact ENNReal.Tendsto.div hnum (Or.inr hpos) hden (Or.inl hfin)

/-- **Mass escapes when the approximated total is infinite.** If `f i → f` pointwise,
`∫ f = ∞`, and the event `E` has `∫_E F i ≤ C < ∞` throughout, then the normalised weight of
`E` tends to `0`: every such event loses all its probability in the limit. (Fatou.) -/
theorem tendsto_ratio_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    (μ : Measure W) {F : ι → W → ℝ≥0∞} {f : W → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    (hlim : ∀ w, Tendsto (fun i => F i w) l (𝓝 (f w))) (hinf : ∫⁻ w, f w ∂μ = ∞) {E : Set W}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hE : ∀ i, ∫⁻ w in E, F i w ∂μ ≤ C) :
    Tendsto (fun i => (∫⁻ w in E, F i w ∂μ) / ∫⁻ w, F i w ∂μ) l (𝓝 0) := by
  have hden : Tendsto (fun i => ∫⁻ w, F i w ∂μ) l (𝓝 ∞) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
    calc ∞ = ∫⁻ w, f w ∂μ := hinf.symm
      _ = ∫⁻ w, liminf (fun i => F i w) l ∂μ := by
          congr 1; ext w; exact ((hlim w).liminf_eq).symm
      _ ≤ liminf (fun i => ∫⁻ w, F i w ∂μ) l := lintegral_liminf_le hF
  have hbound : Tendsto (fun i => C / ∫⁻ w, F i w ∂μ) l (𝓝 0) := by
    have := ENNReal.Tendsto.div (tendsto_const_nhds (x := C)) (Or.inr ENNReal.top_ne_zero) hden
      (Or.inr hC)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => zero_le) fun i => ENNReal.div_le_div_right (hE i) _

/-! ## FNC in infinite worlds (Neal 2006, §6 and §7.2) -/

/-- With infinitely many independent chances, a detail of positive probability is certain to
occur: **somebody with my exact memories exists with probability one** (Neal §7.2). -/
theorem infinitePi_someMatch {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    Measure.infinitePi (fun _ : ℕ => ν) {d | ∃ i, d i = x} = 1 := by
  have hm : MeasurableSet {d : ℕ → D | ∃ i, d i = x} := by
    have : {d : ℕ → D | ∃ i, d i = x} = ⋃ i, {d | d i = x} := by ext; simp
    rw [this]; exact MeasurableSet.iUnion fun i => measurableSet_coord i x
  have hq : 1 - ν {x} < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hx
  have hc : Measure.infinitePi (fun _ : ℕ => ν) {d | ∃ i, d i = x}ᶜ = 0 := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      fun N => ?_) zero_le
    calc Measure.infinitePi (fun _ : ℕ => ν) {d | ∃ i, d i = x}ᶜ
        ≤ Measure.infinitePi (fun _ : ℕ => ν) (Set.pi (range N : Finset ℕ) fun _ => {x}ᶜ) := by
          refine measure_mono fun d hd => ?_
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hd
          exact fun i _ => hd i
      _ = (1 - ν {x}) ^ N := by
          rw [Measure.infinitePi_pi _ fun _ _ => (measurableSet_singleton x).compl,
            prod_const, card_range, prob_compl_eq_one_sub (measurableSet_singleton x)]
  rw [prob_compl_eq_one_sub hm] at hc
  have h1 := prob_le_one (μ := Measure.infinitePi fun _ : ℕ => ν) (s := {d | ∃ i, d i = x})
  exact le_antisymm h1 (by
    by_contra h
    push Not at h
    exact absurd hc (ne_of_gt (tsub_pos_of_lt h)))

/-- The chance that somebody among `n ≤ ∞` independent candidates matches. For infinitely many
it is **stipulated** to be `1` for every `ε`, including `ε = 0` (where no candidate can match);
for `ε ≠ 0` this agrees with `infinitePi_someMatch` and with the limit of finite truncations
(`tendsto_matchProbE`). -/
noncomputable def matchProbE (ε : ℝ≥0∞) (n : ℕ∞) : ℝ≥0∞ :=
  if n = ⊤ then 1 else matchProb ε n.toNat

theorem tendsto_matchProb_atTop {ε : ℝ≥0∞} (h0 : ε ≠ 0) :
    Tendsto (fun n : ℕ => matchProb ε n) atTop (𝓝 1) := by
  have hq : 1 - ε < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  have := ENNReal.Tendsto.sub tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inl ENNReal.one_ne_top) (a := 1)
  simpa [matchProb] using this

/-- Truncations converge: if finite counts `n k` tend to `n ≤ ∞` (eventually equal when `n` is
finite, unbounded when it is infinite), the match probabilities converge to `matchProbE`. -/
theorem tendsto_matchProbE {ε : ℝ≥0∞} (h0 : ε ≠ 0) {a : ℕ → ℕ} {n : ℕ∞}
    (ha : Tendsto (fun k => (a k : ℕ∞)) atTop (𝓝 n)) :
    Tendsto (fun k => matchProb ε (a k)) atTop (𝓝 (matchProbE ε n)) := by
  induction n using ENat.recTopCoe with
  | top =>
    simp only [matchProbE, ↓reduceIte]
    refine (tendsto_matchProb_atTop h0).comp (tendsto_atTop.mpr fun N => ?_)
    filter_upwards [ENat.tendsto_nhds_top_iff_natCast_lt.mp ha N] with k hk
    exact (Nat.cast_lt.mp hk).le
  | coe m =>
    simp only [matchProbE, ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast]
    have : ∀ᶠ k in atTop, a k = m := by
      rw [ENat.nhds_natCast] at ha
      filter_upwards [tendsto_pure.mp ha] with k hk
      exact_mod_cast hk
    exact tendsto_const_nhds.congr' (this.mono fun k hk => by simp only [hk])


/-- FNC with populations that may be infinite: a world with infinitely many candidates who
share my coarse history has match probability `1`. -/
noncomputable def fncPostE (μ : Measure W) (n : W → ℕ∞) (ε : ℝ≥0∞) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, matchProbE ε (n w) ∂μ) / ∫⁻ w, matchProbE ε (n w) ∂μ

theorem matchProb_le_one (ε : ℝ≥0∞) (n : ℕ) : matchProb ε n ≤ 1 := tsub_le_self

theorem matchProbE_le_one (ε : ℝ≥0∞) (n : ℕ∞) : matchProbE ε n ≤ 1 := by
  unfold matchProbE; split_ifs
  · exact le_rfl
  · exact matchProb_le_one _ _

/-- One candidate already gives match probability `ε`. -/
theorem le_matchProbE {ε : ℝ≥0∞} (h1 : ε ≤ 1) {n : ℕ∞} (hn : 1 ≤ n) : ε ≤ matchProbE ε n := by
  unfold matchProbE; split_ifs with h
  · exact h1
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp h
    have hk : 1 ≤ k := by exact_mod_cast hn
    rw [ENat.toNat_natCast, matchProb_eq_mul h1]
    calc ε = ε * (1 - ε) ^ 0 := by simp
      _ ≤ ε * ∑ j ∈ range k, (1 - ε) ^ j := by
          gcongr
          exact single_le_sum (f := fun j => (1 - ε) ^ j) (fun _ _ => zero_le)
            (mem_range.mpr hk)

/-- **FNC in an infinite world is the limit of every truncation.** If finite counts `a k w`
converge to the (possibly infinite) population `n w` in every world, the FNC posteriors of the
truncations converge to `fncPostE`: the *limit* does not depend on how the infinite worlds are
truncated. The value at a finite truncation does (`fncPostOf_trunc_beauty`). -/
theorem tendsto_fncPostOf_trunc (μ : Measure W) [IsFiniteMeasure μ] {n : W → ℕ∞}
    {a : ℕ → W → ℕ} (ha : ∀ k, Measurable (a k))
    (hlim : ∀ w, Tendsto (fun k => (a k w : ℕ∞)) atTop (𝓝 (n w))) {ε : ℝ≥0∞} (h0 : ε ≠ 0)
    (hpos : ∫⁻ w, matchProbE ε (n w) ∂μ ≠ 0) (E : Set W) :
    Tendsto (fun k => fncPostOf μ (a k) (fun _ => ε) E) atTop (𝓝 (fncPostE μ n ε E)) :=
  tendsto_ratio_of_dominated μ (g := fun _ => 1)
    (fun k => (measurable_of_countable (fun m : ℕ => matchProb ε m)).comp (ha k))
    (fun _ _ => matchProb_le_one _ _) (fun w => tendsto_matchProbE h0 (hlim w))
    (by simp [measure_ne_top]) hpos E

/-- **Neal §7.2: if every world is infinite, FNC is the prior.** Somebody with my memories
exists with probability one whatever else is true, so conditioning on it changes nothing. There
is no `ε ≠ 0` hypothesis because `matchProbE ε ⊤ = 1` is stipulated, even for `ε = 0`. -/
theorem fncPostE_top (μ : Measure W) {ε : ℝ≥0∞} (E : Set W) :
    fncPostE μ (fun _ => ⊤) ε E = μ E / μ Set.univ := by
  simp [fncPostE, matchProbE]

/-- **Neal §6: FNC's preference for bigger worlds is bounded.** Any event on which some
candidate shares my coarse history keeps at least `ε` times its prior probability, however
large (even infinite) the populations elsewhere. -/
theorem fncPostE_ge (μ : Measure W) [IsFiniteMeasure μ] {n : W → ℕ∞} (hn : Measurable n)
    {ε : ℝ≥0∞} (h1 : ε ≤ 1) {E : Set W} (hnE : ∀ w ∈ E, 1 ≤ n w) :
    ε * (μ E / μ Set.univ) ≤ fncPostE μ n ε E := by
  have hm : Measurable fun w => matchProbE ε (n w) :=
    (measurable_of_countable (matchProbE ε)).comp hn
  rw [fncPostE, ← mul_div_assoc]
  refine ENNReal.div_le_div ?_ ?_
  · calc ε * μ E = ∫⁻ _ in E, ε ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ w in E, matchProbE ε (n w) ∂μ :=
          setLIntegral_mono hm fun w hw => le_matchProbE h1 (hnE w hw)
  · calc ∫⁻ w, matchProbE ε (n w) ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun w => matchProbE_le_one _ _
      _ = μ Set.univ := by simp

/-- **SIA, by contrast, loses every hypothesis whose population stays bounded.** If the
truncated counts `a k` converge to populations with infinite expected size (`∫ n = ∞`: an
infinite world of positive prior, or Armstrong's finite worlds with `4ⁿ` people and prior
`2⁻ⁿ`), every event whose truncated SIA weight stays bounded gets SIA probability `→ 0`, for
every truncation scheme. -/
theorem tendsto_countPost_trunc_zero (μ : Measure W) {n : W → ℕ∞} {a : ℕ → W → ℕ}
    (ha : ∀ k, Measurable (a k)) (hlim : ∀ w, Tendsto (fun k => (a k w : ℕ∞)) atTop (𝓝 (n w)))
    (hinf : ∫⁻ w, (n w : ℝ≥0∞) ∂μ = ∞) {E : Set W} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hE : ∀ k, ∫⁻ w in E, (a k w : ℝ≥0∞) ∂μ ≤ C) :
    Tendsto (fun k => countPost μ (a k) E) atTop (𝓝 0) := by
  refine tendsto_ratio_zero μ (F := fun k w => (a k w : ℝ≥0∞)) (f := fun w => (n w : ℝ≥0∞))
    (fun k => (measurable_of_countable (fun m : ℕ => (m : ℝ≥0∞))).comp (ha k)) (fun w => ?_)
    hinf hC hE
  have := (ENat.continuous_toENNReal.tendsto _).comp (hlim w)
  simpa [Function.comp_def] using this

/-- **FNC with an infinite expected population: as the detail sharpens, every hypothesis of
bounded expected population loses all its probability.** This is SIA's divergence
(`tendsto_countPost_trunc_zero`) reappearing as the limit `ε → 0`; at every fixed `ε > 0` the
FNC posterior is still a probability. -/
theorem tendsto_fncPostOf_zero (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hinf : ∫⁻ w, (n w : ℝ≥0∞) ∂μ = ∞) {E : Set W} (hE : ∫⁻ w in E, (n w : ℝ≥0∞) ∂μ ≠ ∞)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {t : ι → ℝ≥0∞}
    (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) :
    Tendsto (fun i => fncPostOf μ n (fun _ => t i) E) l (𝓝 0) := by
  have hev : ∀ᶠ i in l, t i ≤ 1 := ht.eventually (ge_mem_nhds zero_lt_one)
  have heq : ∀ᶠ i in l, (∫⁻ w in E, fncDensity (t i) 1 (n w) ∂μ) /
      ∫⁻ w, fncDensity (t i) 1 (n w) ∂μ = fncPostOf μ n (fun _ => t i) E := by
    filter_upwards [hev, ht0] with i hi1 hi0
    have hit : t i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hi1
    have hm : ∀ w, matchProb (t i) (n w) = t i * fncDensity (t i) 1 (n w) := fun w => by
      rw [← matchProb_mul_eq (by rwa [mul_one]), mul_one]
    simp only [fncPostOf, hm, lintegral_const_mul' _ _ hit]
    exact (ENNReal.mul_div_mul_left _ _ hi0 hit).symm
  refine Tendsto.congr' heq (tendsto_ratio_zero μ (f := fun w => (n w : ℝ≥0∞))
    (fun i => measurable_fncDensity _ measurable_const hn) (fun w => ?_) hinf hE fun i => ?_)
  · simpa using tendsto_fncDensity ht ENNReal.one_ne_top (n w)
  · exact lintegral_mono fun w => by simpa using fncDensity_le (t i) 1 (n w)

/-! ### Armstrong's divergent example (post III, problem 1) -/

/-- Armstrong's prior on worlds `m : ℕ`: weight `2⁻ᵐ`. -/
noncomputable def halvingPrior : Measure ℕ := Measure.count.withDensity fun m => 2⁻¹ ^ m

/-- World `m` has `4ᵐ` copies of the agent. -/
def fourPow (m : ℕ) : ℕ := 4 ^ m

theorem lintegral_halvingPrior (f : ℕ → ℝ≥0∞) :
    ∫⁻ m, f m ∂halvingPrior = ∑' m, 2⁻¹ ^ m * f m := by
  rw [halvingPrior, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count]
  rfl

theorem halvingPrior_univ : halvingPrior Set.univ = 2 := by
  rw [← setLIntegral_one, Measure.restrict_univ, lintegral_halvingPrior]
  simp only [mul_one]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

instance : IsFiniteMeasure halvingPrior := ⟨by rw [halvingPrior_univ]; simp⟩

/-- The expected population is infinite: `∑ 2⁻ᵐ 4ᵐ = ∑ 2ᵐ = ∞`. -/
theorem lintegral_fourPow : ∫⁻ m, (fourPow m : ℝ≥0∞) ∂halvingPrior = ∞ := by
  rw [lintegral_halvingPrior]
  have : ∀ m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m * (fourPow m : ℕ) = 2 ^ m := fun m => by
    rw [fourPow, Nat.cast_pow, show ((4 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow, ← mul_assoc,
      ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  simp only [this]
  rw [ENNReal.tsum_geometric, tsub_eq_zero_of_le one_le_two, ENNReal.inv_zero]

/-- Truncation of Armstrong's example at world `k`: worlds beyond `k` are dropped. -/
def fourPowTrunc (k m : ℕ) : ℕ := if m ≤ k then 4 ^ m else 0

/-- **Armstrong's divergent reweighting, for SIA**: along the truncations, every world's SIA
probability tends to `0`, so SIA has no limit distribution although every world is finite. -/
theorem countPost_fourPowTrunc_tendsto_zero (m₀ : ℕ) :
    Tendsto (fun k => countPost halvingPrior (fourPowTrunc k) {m₀}) atTop (𝓝 0) := by
  refine tendsto_countPost_trunc_zero halvingPrior (n := fun m => (fourPow m : ℕ∞))
    (fun _ => measurable_of_countable _) (fun m => ?_) (by simpa using lintegral_fourPow)
    (C := 4 ^ m₀ * halvingPrior {m₀})
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) fun k => ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    simp [fourPowTrunc, hk, fourPow]
  · rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun m hm => ?_
    rw [Set.mem_singleton_iff] at hm
    subst hm
    unfold fourPowTrunc; split_ifs <;> simp

/-- **The same example under FNC**: at every `ε > 0` the posterior is a probability, but as the
detail sharpens every world's probability tends to `0`. -/
theorem fncPostOf_fourPow_tendsto_zero (m₀ : ℕ) :
    Tendsto (fun k : ℕ => fncPostOf halvingPrior fourPow (fun _ => 2⁻¹ ^ k) {m₀}) atTop
      (𝓝 0) := by
  refine tendsto_fncPostOf_zero halvingPrior (measurable_of_countable _) lintegral_fourPow ?_
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    (.of_forall fun _ => pow_ne_zero _ (by norm_num))
  rw [lintegral_singleton]
  exact ENNReal.mul_ne_top (by simp [fourPow]) (measure_ne_top _ _)

/-- **Infinite Sleeping Beauty under FNC is the prior `1/2`** (Neal §7.2), and every
truncation (here `k` heads-Beauties against `2k` tails-Beauties) converges to it. The finite
problem gives `1/(3 - ε)` (`FNC.fncPostOf_beauty`). -/
theorem fnc_infiniteBeauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) :
    fncPostE (General.uniform Bool) (fun _ => ⊤) ε {true} = 2⁻¹ ∧
      Tendsto (fun k : ℕ => fncPostOf (General.uniform Bool) (fun w => bif w then k else 2 * k)
        (fun _ => ε) {true}) atTop (𝓝 2⁻¹) := by
  have hval : fncPostE (General.uniform Bool) (fun _ => ⊤) ε {true} = 2⁻¹ := by
    rw [fncPostE_top, measure_univ, div_one, General.uniform_singleton, Fintype.card_bool,
      Nat.cast_ofNat]
  refine ⟨hval, hval ▸ tendsto_fncPostOf_trunc _ (fun _ => measurable_of_countable _)
    (fun w => ?_) h0
    (by simp only [matchProbE, ↓reduceIte, lintegral_const, measure_univ]; simp) _⟩
  cases w
  · have := (ENat.tendsto_natCast_nhds_top).comp
      (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
    simpa [Function.comp_def] using this
  · simpa using ENat.tendsto_natCast_nhds_top

/-- **A finite truncation of Infinite Sleeping Beauty is not the limit.** With `k` heads- and
`2k` tails-candidates and detail probability `ε ≠ 0`, heads gets `1/(2 + (1-ε)^k)`. This is close
to `1/3` when `εk ≪ 1` (Neal's regime) and tends to the limit `1/2` only as `k → ∞`: the limits
`ε → 0` and `k → ∞` do not commute. (Fable audit, 2026-11-30.) -/
theorem fncPostOf_trunc_beauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    fncPostOf (General.uniform Bool) (fun w => bif w then k else 2 * k) (fun _ => ε) {true} =
      (2 + (1 - ε) ^ k)⁻¹ := by
  set x := (1 - ε) ^ k with hx
  have hx1 : x < 1 := pow_lt_one₀ zero_le
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0) hk
  have hxt : x ≠ ⊤ := ne_top_of_lt hx1
  have hsub : (1 : ℝ≥0∞) - x ≠ 0 := (tsub_pos_of_lt hx1).ne'
  have hsubt : (1 : ℝ≥0∞) - x ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have h2 : matchProb ε (2 * k) = (1 - x) * (1 + x) := by
    rw [matchProb, mul_comm 2 k, pow_mul, ← hx,
      ← ENNReal.toReal_eq_toReal_iff' (ENNReal.sub_ne_top ENNReal.one_ne_top)
        (ENNReal.mul_ne_top hsubt (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hxt⟩)),
      ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le hx1.le) ENNReal.one_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hx1.le ENNReal.one_ne_top,
      ENNReal.toReal_add ENNReal.one_ne_top hxt, ENNReal.toReal_pow, ENNReal.toReal_one]
    ring
  rw [fncPostOf_bool]
  simp only [Bool.cond_true, Bool.cond_false]
  rw [h2, matchProb, ← hx]
  calc (1 - x) / ((1 - x) + (1 - x) * (1 + x)) = ((1 - x) * 1) / ((1 - x) * (2 + x)) := by
        congr 1
        · ring
        · rw [show (2 : ℝ≥0∞) + x = 1 + (1 + x) by rw [← add_assoc, one_add_one_eq_two]]; ring
    _ = (2 + x)⁻¹ := by rw [ENNReal.mul_div_mul_left _ _ hsub hsubt, one_div]

/-! ## SIA, SSA and D-SIA in Infinite Sleeping Beauty (Armstrong, post III) -/

section InfiniteBeauty

/-- An agent of Infinite Sleeping Beauty: `(galaxy, room)`, with room `false` = room 1. -/
abbrev Agent := ℕ × Bool

/-- Heads (`true`): every galaxy has a Beauty in room 1 only; tails: in both rooms. -/
def isbAlive (w : Bool) (x : Agent) : Prop := w = false ∨ x.2 = false

instance (w : Bool) (x : Agent) : Decidable (isbAlive w x) := by unfold isbAlive; infer_instance

/-- A finite window of the infinite world: room 1 of the first `a` galaxies and room 2 of the
first `b`. Every agent lies in all large enough windows of the family `a = α(k+1)`,
`b = β(k+1)` (`mem_window_eventually`). -/
def window (a b : ℕ) : Finset Agent := range a ×ˢ {false} ∪ range b ×ˢ {true}

/-- The Beauties of world `w` inside the window. -/
def isbRef (a b : ℕ) (w : Bool) : Finset Agent := (window a b).filter (isbAlive w)

theorem isbRef_true (a b : ℕ) : isbRef a b true = range a ×ˢ {false} := by
  ext x; rcases x with ⟨g, r⟩; cases r <;> simp [isbRef, window, isbAlive]

theorem isbRef_false (a b : ℕ) : isbRef a b false = window a b := by
  ext x; simp [isbRef, isbAlive]

theorem card_isbRef_true (a b : ℕ) : (isbRef a b true).card = a := by
  simp [isbRef_true]

theorem card_isbRef_false (a b : ℕ) : (isbRef a b false).card = a + b := by
  rw [isbRef_false, window, card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; rintro ⟨g, r⟩ h1 h2; simp_all

/-- The windows `α(k+1) × β(k+1)` exhaust the infinite population. -/
theorem mem_window_eventually {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) (x : Agent) :
    ∀ᶠ k in atTop, x ∈ window (α * (k + 1)) (β * (k + 1)) := by
  filter_upwards [eventually_ge_atTop x.1] with k hk
  rcases x with ⟨g, r⟩
  have h1 : g < α * (k + 1) := by nlinarith
  have h2 : g < β * (k + 1) := by nlinarith
  cases r <;> simp [window, h1, h2]

theorem inv_div_inv_add {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ∞) (hy0 : y ≠ 0) (hyt : y ≠ ∞) :
    x⁻¹ / (x⁻¹ + y⁻¹) = y / (x + y) := by
  have hxy0 : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have hxyt : x * y ≠ ∞ := ENNReal.mul_ne_top hxt hyt
  rw [← ENNReal.mul_div_mul_left _ _ hxy0 hxyt, mul_add, mul_comm x y, mul_assoc,
    ENNReal.mul_inv_cancel hx0 hxt, mul_one, mul_comm y x, mul_assoc,
    ENNReal.mul_inv_cancel hy0 hyt, mul_one, add_comm]

/-- **SIA on a window**: `a` heads-Beauties against `a + b` tails-Beauties give heads
`a/(2a + b)`. Along the exhausting windows `α(k+1) × β(k+1)` this is the constant
`α/(2α + β)`: every rational in `(0, 1/2)` is the SIA "answer" for the *same* infinite world,
depending only on how it is exhausted (post III, problem 2). The dependence needs windows that
split galaxies (`α ≠ β`); exhausting by whole galaxies (`α = β`) always gives `1/3`. -/
theorem countPost_window (a b : ℕ) :
    countPost (General.uniform Bool) (fun w => (isbRef a b w).card) {true} =
      (a : ℝ≥0∞) / (2 * a + b) := by
  rw [countPost_bool, card_isbRef_true, card_isbRef_false]
  push_cast; ring_nf

/-- **SSA on a window**, reference class "the Beauties", for "I am the Beauty in room 1 of
galaxy 0": heads `(a + b)/(2a + b)`; along exhausting windows any rational in `(1/2, 1)`.
SSA's `|D|/|C|` ratios are `1/∞` in the infinite world, and their truncations depend on the
exhaustion. -/
theorem ssaPost_window {a : ℕ} (ha : 0 < a) (b : ℕ) :
    General.ssaPost (General.uniform Bool) (isbRef a b) ((0 : ℕ), false) {true} =
      ((a + b : ℕ) : ℝ≥0∞) / (2 * a + b) := by
  have hmem : ∀ w, ((0 : ℕ), false) ∈ isbRef a b w := fun w => by
    cases w
    · rw [isbRef_false]; simp [window, ha]
    · rw [isbRef_true]; simp [ha]
  rw [General.ssaPost, lintegral_singleton, lintegral_fintype]
  simp only [hmem, ↓reduceIte, Fintype.sum_bool, General.uniform_singleton, Fintype.card_bool,
    card_isbRef_true, card_isbRef_false, ← add_mul]
  rw [ENNReal.mul_div_mul_right _ _ (by simp) (by simp),
    inv_div_inv_add (by exact_mod_cast ha.ne') (by simp) (by simp; omega) (by simp)]
  push_cast; ring_nf

/-- The galaxy pairing `α = β` gives SIA `1/3` and SSA (room 1) `2/3`; `α = 2β` gives `2/5` and
`3/5`. The infinite world alone does not determine either theory's answer once windows that split
galaxies are allowed; every exhaustion by whole galaxies gives the `α = β` values. -/
theorem window_answers_differ :
    countPost (General.uniform Bool) (fun w => (isbRef 1 1 w).card) {true} = 3⁻¹ ∧
      countPost (General.uniform Bool) (fun w => (isbRef 2 1 w).card) {true} = 2 / 5 ∧
      General.ssaPost (General.uniform Bool) (isbRef 1 1) ((0 : ℕ), false) {true} = 2 / 3 ∧
      General.ssaPost (General.uniform Bool) (isbRef 2 1) ((0 : ℕ), false) {true} = 3 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [countPost_window]; norm_num
  · rw [countPost_window]; norm_num
  · rw [ssaPost_window one_pos]; norm_num
  · rw [ssaPost_window two_pos]; norm_num

/-- The scaled windows give the same answer at every stage `k`, so each scale is an
exhaustion with its own SIA limit. -/
theorem countPost_window_scale (α β k : ℕ) :
    countPost (General.uniform Bool) (fun w => (isbRef (α * (k + 1)) (β * (k + 1)) w).card)
      {true} = countPost (General.uniform Bool) (fun w => (isbRef α β w).card) {true} := by
  rw [countPost_window, countPost_window]
  push_cast
  rw [show (2 : ℝ≥0∞) * (α * (k + 1)) + β * (k + 1) = (k + 1) * (2 * α + β) by ring,
    show (α : ℝ≥0∞) * (k + 1) = (k + 1) * α by ring]
  exact ENNReal.mul_div_mul_left _ _ (by positivity) (by simp)

end InfiniteBeauty

/-! ## D-SIA (Armstrong, post III) in infinite worlds

`SOA/Papers/Armstrong/DSIA.lean` (adopted from lane I's draft) has D-SIA on finitely many worlds: weight
`p(w)/q_w²`, with `q_w² = ∑ₐ q_w(a)²` the Simpson index. Here: what it does with the infinite
world of Infinite Sleeping Beauty, and the modal-control approximation. -/

section DSIA

open SOA.DSIA

/-- **Window frequencies in the form of the "errors" distribution** (a reparametrisation). The
room frequencies of `window a b` in the tails world, `(a/(a+b), b/(a+b))`, are `errorsQ ε true`
with `ε = (a - b)/(a + b)`. Armstrong aggregates by density, which on the error-free world gives
`a = b`, i.e. `ε = 0`, uniquely; windows with `a ≠ b` split galaxies and are not density
aggregations. -/
theorem errorsQ_window {a b : ℕ} (h : 0 < a + b) :
    errorsQ (((a : ℝ) - b) / (a + b)) true = ![(a : ℝ) / (a + b), (b : ℝ) / (a + b)] := by
  have hab : (a : ℝ) + b ≠ 0 := by exact_mod_cast h.ne'
  ext i; fin_cases i <;> simp [errorsQ] <;> field_simp <;> ring

/-- **D-SIA on Infinite Sleeping Beauty with room-1 frequency `(1 + ε)/2` lies in
`[1/2, 2/3]`**: tails gets `2/(3 + ε²)` (`DSIA.dsiaPost_errors`), at least `1/2` and at most
`2/3`, with `2/3` exactly at `ε = 0`. Armstrong's density aggregation of the error-free world is
`ε = 0`; values below `2/3` arise only from genuine errors or from non-density windows
(`errorsQ_window` with `a ≠ b`); the latter he excludes. C-SIA's window answers range over all of
`(1/2, 1)` for tails (`countPost_window`), again only for windows splitting galaxies. -/
theorem dsiaPost_errors_mem {ε : ℝ} (h : ε ^ 2 ≤ 1) :
    1 / 2 ≤ dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} ∧
      dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} ≤ 2 / 3 ∧
      (dsiaPost (fun _ => 1 / 2) (errorsQ ε) {true} = 2 / 3 ↔ ε = 0) := by
  rw [dsiaPost_errors]
  have h0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · constructor
    · intro h2
      rw [div_eq_div_iff (by positivity) (by norm_num)] at h2
      have : ε ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · rintro rfl; norm_num

/-! ### Modal control -/

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

/-- A modal (most probable) type of `q`. -/
noncomputable def mode (q : A → ℝ) : A := (exists_max_image univ q univ_nonempty).choose

omit [DecidableEq A] in
theorem le_mode (q : A → ℝ) (a : A) : q a ≤ q (mode q) :=
  (exists_max_image univ q univ_nonempty).choose_spec.2 a (mem_univ a)

/-- Armstrong's `λ ⋆ q`: if the modal type has probability below `λ`, raise it to `λ` and scale
the others by `C = (1 - λ)/(1 - q(mode))`. -/
noncomputable def lamStar (lam : ℝ) (q : A → ℝ) : A → ℝ :=
  if lam ≤ q (mode q) then q
  else fun a => if a = mode q then lam else (1 - lam) / (1 - q (mode q)) * q a

omit [Nonempty A] in
theorem simpson_eq_mode_add (f : A → ℝ) (m : A) :
    simpson f = f m ^ 2 + ∑ a ∈ univ.erase m, f a ^ 2 := by
  rw [simpson, ← add_sum_erase _ _ (mem_univ m)]

/-- `λ ⋆ q` is modally controlled: its modal value is at least `λ` (when `λ ≤ 1`... and in
fact whenever it changes `q`). -/
theorem lamStar_mode_ge (lam : ℝ) (q : A → ℝ) : lam ≤ lamStar lam q (mode q) := by
  unfold lamStar; split_ifs with h
  · exact h
  · simp

/-- `λ ⋆ q = q` once `λ` is below the modal probability: the approximation is eventually exact
in every world as `λ → 0`. -/
theorem lamStar_of_le {lam : ℝ} {q : A → ℝ} (h : lam ≤ q (mode q)) : lamStar lam q = q := by
  simp [lamStar, h]

theorem lamStar_of_lt {lam : ℝ} {q : A → ℝ} (h : q (mode q) < lam) :
    lamStar lam q = fun a => if a = mode q then lam else (1 - lam) / (1 - q (mode q)) * q a := by
  simp [lamStar, not_le.mpr h]

theorem sum_lamStar_of_lt {lam : ℝ} {q : A → ℝ} (h : q (mode q) < lam) (g : ℝ → ℝ) :
    ∑ a, g (lamStar lam q a) =
      g lam + ∑ a ∈ univ.erase (mode q), g ((1 - lam) / (1 - q (mode q)) * q a) := by
  rw [← add_sum_erase _ _ (mem_univ (mode q)), lamStar_of_lt h]
  congr 1
  · simp
  · exact sum_congr rfl fun a ha => by simp [ne_of_mem_erase ha]

/-- `λ ⋆ q` is a probability distribution. -/
theorem lamStar_sum {lam : ℝ} (hl : lam ≤ 1) {q : A → ℝ} (hq1 : ∑ a, q a = 1) :
    ∑ a, lamStar lam q a = 1 := by
  by_cases h : lam ≤ q (mode q)
  · rw [lamStar_of_le h, hq1]
  push Not at h
  have hm1 : q (mode q) < 1 := h.trans_le hl
  have hrest : ∑ a ∈ univ.erase (mode q), q a = 1 - q (mode q) := by
    rw [← hq1, ← add_sum_erase _ _ (mem_univ (mode q))]; ring
  have := sum_lamStar_of_lt h id
  simp only [id] at this
  rw [this]
  simp only [← mul_sum, hrest, div_mul_cancel₀ _ (show 1 - q (mode q) ≠ 0 by linarith)]
  ring

/-- **`λ ⋆ q` approximates from below**: its D-SIA reweighting `1/(λ⋆q)²` never exceeds
`1/q²`, because `(λ⋆q)² ≥ q²`. -/
theorem simpson_le_lamStar {lam : ℝ} (hl : lam ≤ 1) {q : A → ℝ} (hq : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) : simpson q ≤ simpson (lamStar lam q) := by
  by_cases h : lam ≤ q (mode q)
  · rw [lamStar_of_le h]
  push Not at h
  have hlam : simpson (lamStar lam q) =
      lam ^ 2 + ((1 - lam) / (1 - q (mode q))) ^ 2 * ∑ a ∈ univ.erase (mode q), q a ^ 2 := by
    rw [simpson, sum_lamStar_of_lt h (· ^ 2)]
    simp only [mul_pow, ← mul_sum]
  rw [hlam]
  set m := q (mode q) with hm
  have hm1 : m < 1 := h.trans_le hl
  have hm0 : 0 ≤ m := hq _
  set S := ∑ a ∈ univ.erase (mode q), q a ^ 2
  have hT : ∑ a ∈ univ.erase (mode q), q a = 1 - m := by
    rw [← hq1, ← add_sum_erase _ _ (mem_univ (mode q))]; ring
  have hS : S ≤ m * (1 - m) := by
    calc S ≤ ∑ a ∈ univ.erase (mode q), m * q a :=
          sum_le_sum fun a _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (le_mode q a) (hq a)
      _ = m * (1 - m) := by rw [← mul_sum, hT]
  set C := (1 - lam) / (1 - m) with hC
  rw [simpson_eq_mode_add _ (mode q)]
  have h1m : 0 < 1 - m := by linarith
  have hC0 : 0 ≤ C := div_nonneg (by linarith) h1m.le
  have hC1 : C ≤ 1 := (div_le_one h1m).mpr (by linarith)
  -- `(1 - C²) S ≤ (1 - C²) m (1 - m) ≤ λ² - m²`
  have key : (1 - C ^ 2) * (m * (1 - m)) ≤ lam ^ 2 - m ^ 2 := by
    have hCm : C * (1 - m) = 1 - lam := by rw [hC, div_mul_cancel₀ _ h1m.ne']
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr h.le), hCm]
  have hCC : 0 ≤ 1 - C ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hS hCC]

omit [DecidableEq A] in
theorem mode_pos {q : A → ℝ} (hq1 : ∑ a, q a = 1) : 0 < q (mode q) := by
  by_contra h
  push Not at h
  have : ∑ a, q a ≤ 0 := sum_nonpos fun a _ => (le_mode q a).trans h
  linarith

omit [DecidableEq A] in
theorem simpson_pos {q : A → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) : 0 < simpson q :=
  lt_of_lt_of_le (pow_pos (mode_pos hq1) 2) (sq_le_simpson_of_le q (hq _) le_rfl)

/-! ### D-SIA over countably many worlds -/

variable [MeasurableSingletonClass W] [Countable W] {B : W → Type*} [∀ w, Fintype (B w)]
  [∀ w, Nonempty (B w)] [∀ w, DecidableEq (B w)]

/-- D-SIA's weight of world `w` (world `w` has its own finite set of agent types `B w`):
prior `p w` times `1/q_w²`. -/
noncomputable def dsiaW (p : W → ℝ≥0∞) (q : (w : W) → B w → ℝ) (w : W) : ℝ≥0∞ :=
  p w * ENNReal.ofReal (simpson (q w))⁻¹

/-- D-SIA's posterior over countably many worlds, `Σ_{w ∈ E} p(w)/q_w² / Σ_w p(w)/q_w²`
(integrals against counting measure are sums, `lintegral_count`). -/
noncomputable def dsiaPostC (p : W → ℝ≥0∞) (q : (w : W) → B w → ℝ) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, dsiaW p q w ∂Measure.count) / ∫⁻ w, dsiaW p q w ∂Measure.count

omit [∀ w, Nonempty (B w)] [∀ w, DecidableEq (B w)] [MeasurableSingletonClass W]
  [Countable W] in
/-- **Modal control makes D-SIA well defined for every prior** (Armstrong): if every world has
a type of probability at least `λ > 0`, the total D-SIA weight is at most `1/λ²` times the
total prior. -/
theorem lintegral_dsiaW_le {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ} {lam : ℝ} (hl : 0 < lam)
    (hmod : ∀ w, ∃ a, lam ≤ q w a) :
    ∫⁻ w, dsiaW p q w ∂Measure.count ≤ (∫⁻ w, p w ∂Measure.count) * ENNReal.ofReal (lam ^ 2)⁻¹ := by
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  unfold dsiaW
  gcongr p w * ENNReal.ofReal ?_
  obtain ⟨a, ha⟩ := hmod w
  exact inv_anti₀ (by positivity) (sq_le_simpson_of_le _ hl.le ha)

omit [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W] in
/-- The `λ ⋆ q` weights are below the D-SIA weights and eventually equal to them as `λ → 0`. -/
theorem dsiaW_lamStar_le {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ} (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) {lam : ℝ} (hl : lam ≤ 1) (w : W) :
    dsiaW p (fun w => lamStar lam (q w)) w ≤ dsiaW p q w := by
  unfold dsiaW
  gcongr p w * ENNReal.ofReal ?_
  exact inv_anti₀ (simpson_pos (hq w) (hq1 w)) (simpson_le_lamStar hl (hq w) (hq1 w))

/-- **Armstrong's approximation from below.** Replace every `q_w` by `λ ⋆ q_w` (each stage is
modally controlled, so well defined by `lintegral_dsiaW_le`) and let `λ → 0⁺`. If D-SIA is
well defined for the original `q` (finite nonzero total), the approximations converge to it. -/
theorem tendsto_dsiaPostC_lamStar {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ}
    (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) (hfin : ∫⁻ w, dsiaW p q w ∂Measure.count ≠ ∞)
    (hpos : ∫⁻ w, dsiaW p q w ∂Measure.count ≠ 0) (E : Set W) :
    Tendsto (fun lam => dsiaPostC p (fun w => lamStar lam (q w)) E) (𝓝[>] 0)
      (𝓝 (dsiaPostC p q E)) := by
  have hev1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ 1 :=
    nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  refine tendsto_ratio_of_dominated (l := 𝓝[>] (0 : ℝ)) Measure.count
    (F := fun lam w => if lam ≤ 1 then dsiaW p (fun w => lamStar lam (q w)) w else dsiaW p q w)
    (fun _ => measurable_of_countable _) (fun lam w => ?_) (fun w => ?_) hfin hpos E
    |>.congr' ?_
  · split_ifs with h
    · exact dsiaW_lamStar_le hq hq1 h w
    · exact le_rfl
  · refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ q w (mode (q w)) :=
      nhdsWithin_le_nhds (ge_mem_nhds (mode_pos (hq1 w)))
    filter_upwards [this, hev1] with lam h h1
    simp only [h1, ↓reduceIte, dsiaW, lamStar_of_le h]
  · filter_upwards [hev1] with lam h1
    simp only [dsiaPostC, h1, ↓reduceIte]

/-- **When D-SIA itself diverges, the approximations do not converge to a distribution**:
every set of worlds with finite D-SIA weight loses all its probability as `λ → 0⁺`. -/
theorem tendsto_dsiaPostC_lamStar_zero {p : W → ℝ≥0∞} {q : (w : W) → B w → ℝ}
    (hq : ∀ w (a : B w), 0 ≤ q w a)
    (hq1 : ∀ w, ∑ a, q w a = 1) (hinf : ∫⁻ w, dsiaW p q w ∂Measure.count = ∞) {E : Set W}
    (hE : ∫⁻ w in E, dsiaW p q w ∂Measure.count ≠ ∞) :
    Tendsto (fun lam => dsiaPostC p (fun w => lamStar lam (q w)) E) (𝓝[>] 0) (𝓝 0) := by
  have hev1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ 1 :=
    nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  refine tendsto_ratio_zero (l := 𝓝[>] (0 : ℝ)) Measure.count
    (F := fun lam w => if lam ≤ 1 then dsiaW p (fun w => lamStar lam (q w)) w else dsiaW p q w)
    (fun _ => measurable_of_countable _) (fun w => ?_) hinf (E := E) hE (fun lam => ?_)
    |>.congr' ?_
  · refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ lam in 𝓝[>] (0 : ℝ), lam ≤ q w (mode (q w)) :=
      nhdsWithin_le_nhds (ge_mem_nhds (mode_pos (hq1 w)))
    filter_upwards [this, hev1] with lam h h1
    simp only [h1, ↓reduceIte, dsiaW, lamStar_of_le h]
  · refine lintegral_mono fun w => ?_
    split_ifs with h
    · exact dsiaW_lamStar_le hq hq1 h w
    · exact le_rfl
  · filter_upwards [hev1] with lam h1
    simp only [dsiaPostC, h1, ↓reduceIte]

/-- **Armstrong's divergent example defeats D-SIA too** (he says so: uniform `q_w` is C-SIA).
World `m` (prior `2⁻ᵐ`) has `4ᵐ` equiprobable types, so its D-SIA weight is `2ᵐ`; the total
is infinite, and the modally controlled approximations `λ ⋆ q` lose every world's probability
as `λ → 0⁺`. This is the non-vacuity instance for `tendsto_dsiaPostC_lamStar_zero`. -/
theorem dsia_fourPow :
    ∫⁻ m, dsiaW (fun m : ℕ => 2⁻¹ ^ m) (fun m => unif (univ : Finset (Fin (4 ^ m)))) m
        ∂Measure.count = ∞ ∧
      ∀ m₀ : ℕ, Tendsto (fun lam => dsiaPostC (fun m : ℕ => 2⁻¹ ^ m)
        (fun m => lamStar lam (unif (univ : Finset (Fin (4 ^ m))))) {m₀}) (𝓝[>] 0) (𝓝 0) := by
  have hw : ∀ m : ℕ, dsiaW (fun m : ℕ => 2⁻¹ ^ m) (fun m => unif (univ : Finset (Fin (4 ^ m)))) m
      = 2 ^ m := fun m => by
    rw [dsiaW, simpson_uniform univ_nonempty, card_univ, Fintype.card_fin, one_div, inv_inv,
      Nat.cast_pow, ENNReal.ofReal_pow (by norm_num), Nat.cast_ofNat, ENNReal.ofReal_ofNat,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow, one_mul]
  have hinf : ∫⁻ m, dsiaW (fun m : ℕ => 2⁻¹ ^ m) (fun m => unif (univ : Finset (Fin (4 ^ m)))) m
      ∂Measure.count = ∞ := by
    simp only [lintegral_count, hw]
    rw [ENNReal.tsum_geometric, tsub_eq_zero_of_le one_le_two, ENNReal.inv_zero]
  have hq : ∀ (m : ℕ) (a : Fin (4 ^ m)), 0 ≤ unif (univ : Finset (Fin (4 ^ m))) a :=
    fun m a => by simp [unif]
  have hq1 : ∀ m : ℕ, ∑ a, unif (univ : Finset (Fin (4 ^ m))) a = 1 := fun m => by
    simp [unif]
  refine ⟨hinf, fun m₀ => tendsto_dsiaPostC_lamStar_zero hq hq1 hinf ?_⟩
  rw [lintegral_singleton, hw]
  simp

end DSIA

/-! ## Complete per-world codes = census, by construction (cf. post §3.2)

With a complete code for the copy index in each world, copies cash out only through what they
observe (`tjoint_copied_same`). This is the census bridge, chosen through the code; it is not
derived from Kraft's inequality and does not confirm Stuart's §3.2: a single prefix code for
addresses shared by all worlds obeys Kraft and favours the infinite world (`sharedAddr_post`).
-/

section SOA

variable {O H : Type*}

/-- `P_L`-weight of "world in `E`, output stream begins with `h`" for a bridge over countably
many candidate observers (`General.joint` with a sum over all observers). -/
noncomputable def tjoint (μ : Measure W) (b : General.Bridge W O) (K : O → H → ℝ≥0∞) (h : H)
    (E : Set W) : ℝ≥0∞ :=
  ∫⁻ w in E, ∑' o, b.sel w o * K o h ∂μ

theorem tjoint_eq_joint [Fintype O] (μ : Measure W) (b : General.Bridge W O)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set W) : tjoint μ b K h E = General.joint μ b K h E := by
  simp only [tjoint, General.joint, tsum_fintype]

/-- **No population, finite or infinite, gives a world more than its prior.** A bridge is a set
of programs reading the world, so its weights on the observers of one world obey Kraft's
inequality, `∑ₒ sel w o ≤ 1`; with life weights at most `1` the `P_L`-weight of any event is at
most its prior. This is an upper bound only; it does not make population irrelevant
(`sharedAddr_post`). -/
theorem tjoint_le (μ : Measure W) (b : General.Bridge W O) (hb : ∀ w, ∑' o, b.sel w o ≤ 1)
    (K : O → H → ℝ≥0∞) (h : H) (hK : ∀ o, K o h ≤ 1) (E : Set W) : tjoint μ b K h E ≤ μ E := by
  calc tjoint μ b K h E ≤ ∫⁻ _ in E, 1 ∂μ := lintegral_mono fun w =>
        (tsum_le_tsum fun o => mul_le_of_le_one_right' (hK o)).trans (hb w)
    _ = μ E := setLIntegral_one E

/-- The world copied once for each index `i : I` (`I` finite or countably infinite), with a
code of weight `c i` for the copy index. -/
noncomputable def copied {I : Type*} (c : I → ℝ≥0∞) (b : General.Bridge W O) :
    General.Bridge W (I × O) :=
  ⟨fun w io => c io.1 * b.sel w io.2⟩

/-- **Copies cash out only through observations.** If copy `i`'s observers live `K i`, the
copied world's weight is the code-weighted average of the single world's weights: the
population enters only through what the copies observe. -/
theorem tjoint_copied {I : Type*} [Countable I] [Countable O] (μ : Measure W)
    (c : I → ℝ≥0∞) (b : General.Bridge W O) (hb : ∀ o, Measurable fun w => b.sel w o)
    (K : I → O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied c b) (fun io => K io.1 io.2) h E = ∑' i, c i * tjoint μ b (K i) h E := by
  have hm : ∀ i, Measurable fun w => ∑' o, b.sel w o * K i o h := fun i =>
    Measurable.tsum fun o => (hb o).mul_const _
  have hsplit : ∀ w, ∑' io : I × O, c io.1 * b.sel w io.2 * K io.1 io.2 h =
      ∑' i, c i * ∑' o, b.sel w o * K i o h := fun w => by
    rw [tsum_prod (f := fun i o => c i * b.sel w o * K i o h)]
    exact tsum_congr fun i => by rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun o => by ring
  simp only [tjoint, copied, hsplit]
  rw [lintegral_tsum fun i => ((hm i).const_mul _).aemeasurable]
  exact tsum_congr fun i => lintegral_const_mul _ (hm i)

/-- **Complete copy codes give the single world's weight (census by construction)**, when
the copies observe alike: with any complete code for the copy index (`∑ c = 1`; e.g. `1/n` for
`n` copies, `2^{-(i+1)}` for infinitely many) the weight equals the single world's, for every
event and history. This is `tjoint_copied` with `∑ c = 1`; it is assumed through the code, not
derived from Kraft (`sharedAddr_post`). -/
theorem tjoint_copied_same {I : Type*} [Countable I] [Countable O] (μ : Measure W)
    {c : I → ℝ≥0∞} (hc : ∑' i, c i = 1) (b : General.Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied c b) (fun io => K io.2) h E = tjoint μ b K h E := by
  rw [tjoint_copied μ c b hb (fun _ => K), ENNReal.tsum_mul_right, hc, one_mul]

/-- A complete code for infinitely many copies: `2^{-(i+1)}`. -/
theorem tsum_halves : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  simp only [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **SIA's bridge is not a program**: weight `1` on every one of infinitely many copies breaks
Kraft's inequality and gives the copied world infinite weight whenever the single world has
positive weight. -/
theorem tjoint_copied_one_eq_top {I : Type*} [Countable I] [Infinite I] [Countable O]
    (μ : Measure W) (b : General.Bridge W O) (hb : ∀ o, Measurable fun w => b.sel w o)
    (K : O → H → ℝ≥0∞) (h : H) (E : Set W) (hpos : tjoint μ b K h E ≠ 0) :
    tjoint μ (copied (fun _ : I => 1) b) (fun io => K io.2) h E = ∞ := by
  rw [tjoint_copied μ _ b hb (fun _ => K), ENNReal.tsum_mul_right,
    ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
    ENNReal.top_mul hpos]

example {I : Type*} [Countable I] [Countable O] (μ : Measure W) (b : General.Bridge W O)
    (hb : ∀ o, Measurable fun w => b.sel w o) (K : O → H → ℝ≥0∞) (h : H) (E : Set W) :
    tjoint μ (copied (fun i : ℕ => 2⁻¹ ^ (i + 1)) b) (fun io => K io.2) h E = tjoint μ b K h E :=
  tjoint_copied_same μ tsum_halves b hb K h E

/-! ### A Kraft bridge that is not a census (Fable audit, 2026-11-30) -/

/-- One prefix code for observer addresses (address `o` costs `o + 1` bits), shared by both
worlds. World `false` has one observer (address `0`), world `true` infinitely many. -/
noncomputable def sharedAddr : General.Bridge Bool ℕ :=
  ⟨fun w o => if w = true ∨ o = 0 then 2⁻¹ ^ (o + 1) else 0⟩

theorem tsum_sharedAddr_true : ∑' o, sharedAddr.sel true o = 1 := by
  simpa [sharedAddr] using tsum_halves

theorem tsum_sharedAddr_false : ∑' o, sharedAddr.sel false o = 2⁻¹ := by
  have : ∀ o : ℕ, sharedAddr.sel false o = if o = 0 then 2⁻¹ else 0 := fun o => by
    by_cases h : o = 0 <;> simp [sharedAddr, h]
  simp only [this, tsum_ite_eq]

/-- `sharedAddr` obeys Kraft's inequality in every world (`tjoint_le`'s hypothesis). -/
theorem tsum_sharedAddr_le_one (w : Bool) : ∑' o, sharedAddr.sel w o ≤ 1 := by
  cases w
  · rw [tsum_sharedAddr_false]; exact ENNReal.inv_le_one.mpr one_le_two
  · rw [tsum_sharedAddr_true]

/-- **Kraft does not make population irrelevant**: with all observers observing alike and equal
priors, the shared address code gives the infinite world weight `1` and the one-observer world
`1/2`, so the infinite world has posterior `2/3`. -/
theorem sharedAddr_post :
    tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} = 1 ∧
      tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false} = 2⁻¹ ∧
      tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} /
        (tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} +
          tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false}) = 2 / 3 := by
  have ht : tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {true} = 1 := by
    simp only [tjoint, mul_one, lintegral_singleton, tsum_sharedAddr_true, Measure.count_singleton]
  have hf : tjoint Measure.count sharedAddr (fun _ (_ : Unit) => 1) () {false} = 2⁻¹ := by
    simp only [tjoint, mul_one, lintegral_singleton, tsum_sharedAddr_false,
      Measure.count_singleton]
  refine ⟨ht, hf, ?_⟩
  rw [ht, hf, ← ENNReal.toReal_eq_toReal_iff' (by simp)
    (by simp [ENNReal.div_eq_top])]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_add]

end SOA

/-- Non-vacuity of `fncPostE_ge`: a finite world against an infinite one keeps at least `ε/2`. -/
example {ε : ℝ≥0∞} (h1 : ε ≤ 1) :
    ε * 2⁻¹ ≤ fncPostE (General.uniform Bool) (fun w => bif w then ⊤ else 1) ε {false} := by
  have := fncPostE_ge (General.uniform Bool) (n := fun w => bif w then ⊤ else 1)
    (measurable_of_countable _) h1 (E := {false}) (by simp)
  rwa [measure_univ, div_one, General.uniform_singleton, Fintype.card_bool, Nat.cast_ofNat]
    at this

end SOA.Infinite
