import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Instances.ENat
import SOA.Papers.Neal.FNC

set_option autoImplicit false

/-!
# Full non-indexical conditioning with infinite populations (Neal 2006, §6 and §7.2)

Radford M. Neal, *Puzzles of Anthropic Reasoning Resolved Using Full Non-indexical
Conditioning*, arXiv:math/0608592 (2006), read at `source/neal/neal2006.txt`, §6 ("the
possibility of an infinite universe") and §7.2 ("if the universe is infinite [...] someone with
my exact memories will exist with probability one").

The finite theory (worlds, detail law `ν`, memory set `A`, `matchProb`, `fncPostOf`,
`countPost`) is `SOA.Papers.Neal.FNC`. Here a world may hold infinitely many candidates who
share my coarse history. Their details are drawn independently from `ν`
(`Measure.infinitePi`), so the chance that one of them has my memories is a genuine probability,
`matchProbInf ν A`, not a stipulation.

## Main results

* Tools: `tendsto_ratio_of_dominated` (normalised weights converge under domination) and
  `tendsto_ratio_zero` (Fatou: if the approximated total is infinite, every event of bounded
  weight loses all its probability). `SOA.Papers.Armstrong.InfiniteWorlds` uses both.
* `infinitePi_someMatch_lt`, `matchProbInf_eq_iSup`: in the infinite product, the first `n`
  candidates match with probability `matchProb (ν A) n`, and the infinite match probability is
  the supremum of these. **`infinitePi_someMatch`** (Neal §7.2): if `ν A ≠ 0`, somebody among
  infinitely many candidates has my memories with probability one.
  `matchProbInf_of_measure_eq_zero`: if `ν A = 0` the probability is `0`, so the hypothesis is
  necessary.
* `tendsto_fncPostOf_trunc`: if finite counts converge to the possibly infinite populations,
  the FNC posteriors of the truncations converge to `fncPostE`, for every `ν` and `A`: FNC's
  verdict in the limit does not depend on how the infinite worlds are truncated.
  `fncPostOf_trunc_beauty`: at a finite truncation it does; on `(k, 2k)` truncations of
  Infinite Sleeping Beauty heads gets `1/(2 + (1-ε)^k)`, `≈ 1/3` when `εk ≪ 1` and `→ 1/2` as
  `k → ∞`. The limits `ε → 0` and `k → ∞` do not commute.
* **`fncPostE_top`** (Neal §7.2): if every world is infinite and `ν A ≠ 0`, FNC is the prior.
  It is a corollary of `infinitePi_someMatch`. `fncPostE_top_of_measure_eq_zero`: at `ν A = 0`
  the posterior is `0/0 = 0`, not the prior. `fnc_infiniteBeauty`: Infinite Sleeping Beauty
  gives `1/2`, and so does the limit of its truncations.
* `fncPostE_ge` (Neal §6): an event on which some candidate shares my coarse history keeps at
  least `ν A` times its prior, however large (even infinite) the populations elsewhere.
* `tendsto_fncPostOf_zero`, `fncPostOf_fourPow_tendsto_zero`: if the expected population is
  infinite, the limit `ε → 0` sends every hypothesis of bounded expected population to `0`
  (Armstrong's `4ᵐ` copies with prior `2⁻ᵐ`).

## Fidelity

* Neal §7.2: "if the universe is infinite [...] the probability that someone with your exact
  memories exists is one, regardless of which theory is true, so FNC gives no information".
  Proved as `fncPostE_top` with the hypothesis Neal leaves implicit, `ν A ≠ 0` (memories of
  positive probability). Negative test: `fncPostE_top_of_measure_eq_zero`. Non-vacuity: the
  example after `fncPostE_top` (`ν` uniform on `Bool`, `A = {true}`).
* Neal §6 says FNC favours big universes only up to a bounded factor; `fncPostE_ge` is the
  quantitative form. Its hypothesis (a candidate in every world of `E`) is necessary: an event
  with no candidates has posterior `0`.
* Assumed: details are independent across candidates and of the world (Neal's own model).
  Excluded: dependent details, uncountably many candidates.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Papers.Neal.FNC

variable {W D : Type*} [MeasurableSpace W]

/-! ## Ratios of integrals along approximations -/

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

/-- **Mass escapes when the approximated total is infinite.** If `F i → f` pointwise,
`∫ f = ∞`, and the event `E` has `∫_E F i ≤ C < ∞` throughout, then the normalised weight of
`E` tends to `0`. (Fatou.) -/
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

/-! ## Infinitely many candidates -/

theorem matchProb_le_one (p : ℝ≥0∞) (n : ℕ) : matchProb p n ≤ 1 := tsub_le_self

theorem matchProb_mono_right (p : ℝ≥0∞) : Monotone (matchProb p) := fun _ _ hmn =>
  tsub_le_tsub_left (pow_le_pow_of_le_one zero_le tsub_le_self hmn) 1

theorem tendsto_matchProb_atTop {p : ℝ≥0∞} (h0 : p ≠ 0) :
    Tendsto (fun n : ℕ => matchProb p n) atTop (𝓝 1) := by
  have hq : 1 - p < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  have := ENNReal.Tendsto.sub tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inl ENNReal.one_ne_top) (a := 1)
  simpa [matchProb] using this

section Infinite

variable [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]

/-- **The first `n` of infinitely many independent candidates**: somebody among them has a
detail in `A` with probability `matchProb (ν A) n`, as in the finite model (`pi_someMatch`). -/
theorem infinitePi_someMatch_lt {A : Set D} (hA : MeasurableSet A) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ν) {d | ∃ i < n, d i ∈ A} = matchProb (ν A) n := by
  have hm : MeasurableSet {d : ℕ → D | ∃ i < n, d i ∈ A} := by
    have : {d : ℕ → D | ∃ i < n, d i ∈ A} = ⋃ i ∈ range n, {d | d i ∈ A} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun i _ => measurableSet_coord i hA
  have hc : {d : ℕ → D | ∃ i < n, d i ∈ A}ᶜ = Set.pi (range n : Finset ℕ) fun _ => Aᶜ := by
    ext d; simp
  have hpi : Measure.infinitePi (fun _ : ℕ => ν) {d | ∃ i < n, d i ∈ A}ᶜ = (1 - ν A) ^ n := by
    rw [hc, Measure.infinitePi_pi _ fun _ _ => hA.compl, prod_const, card_range,
      prob_compl_eq_one_sub hA]
  rw [matchProb, ← hpi, prob_compl_eq_one_sub hm, ENNReal.sub_sub_cancel ENNReal.one_ne_top
    prob_le_one]

/-- The probability that somebody among countably many independent candidates, each with
detail law `ν`, has a detail in `A`. -/
noncomputable def matchProbInf (A : Set D) : ℝ≥0∞ :=
  Measure.infinitePi (fun _ : ℕ => ν) {d | ∃ i, d i ∈ A}

/-- **The infinite match probability is the limit of the finite ones** (continuity from below
of the product measure). -/
theorem tendsto_matchProb_matchProbInf {A : Set D} (hA : MeasurableSet A) :
    Tendsto (fun n : ℕ => matchProb (ν A) n) atTop (𝓝 (matchProbInf ν A)) := by
  have hmono : Monotone fun n : ℕ => {d : ℕ → D | ∃ i < n, d i ∈ A} :=
    fun m n hmn d ⟨i, hi, hd⟩ => ⟨i, hi.trans_le hmn, hd⟩
  have hU : ⋃ n : ℕ, {d : ℕ → D | ∃ i < n, d i ∈ A} = {d | ∃ i, d i ∈ A} := by
    ext d; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, i, _, hd⟩ => ⟨i, hd⟩, fun ⟨i, hd⟩ => ⟨i + 1, i, Nat.lt_succ_self i, hd⟩⟩
  have := tendsto_measure_iUnion_atTop (μ := Measure.infinitePi fun _ : ℕ => ν) hmono
  rw [hU] at this
  exact this.congr fun n => infinitePi_someMatch_lt ν hA n

theorem matchProbInf_eq_iSup {A : Set D} (hA : MeasurableSet A) :
    matchProbInf ν A = ⨆ n : ℕ, matchProb (ν A) n :=
  tendsto_nhds_unique (tendsto_matchProb_matchProbInf ν hA)
    (tendsto_atTop_iSup (matchProb_mono_right _))

/-- **Neal §7.2: with infinitely many independent candidates, somebody with my exact memories
exists with probability one**, provided my memories have positive probability. -/
theorem infinitePi_someMatch {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    matchProbInf ν A = 1 :=
  tendsto_nhds_unique (tendsto_matchProb_matchProbInf ν hA) (tendsto_matchProb_atTop h0)

/-- The hypothesis `ν A ≠ 0` of `infinitePi_someMatch` is necessary: memories of probability
zero are matched with probability zero, however many candidates there are. -/
theorem matchProbInf_of_measure_eq_zero {A : Set D} (hA : MeasurableSet A) (h0 : ν A = 0) :
    matchProbInf ν A = 0 := by
  rw [matchProbInf_eq_iSup ν hA, h0]
  simp [matchProb]

theorem matchProbInf_le_one (A : Set D) : matchProbInf ν A ≤ 1 := prob_le_one

/-- The match probability for `n ≤ ∞` candidates. -/
noncomputable def matchProbE (A : Set D) (n : ℕ∞) : ℝ≥0∞ :=
  if n = ⊤ then matchProbInf ν A else matchProb (ν A) n.toNat

omit [IsProbabilityMeasure ν] in
theorem matchProbE_top (A : Set D) : matchProbE ν A ⊤ = matchProbInf ν A := by
  simp [matchProbE]

omit [IsProbabilityMeasure ν] in
theorem matchProbE_coe (A : Set D) (n : ℕ) : matchProbE ν A n = matchProb (ν A) n := by
  simp [matchProbE]

theorem matchProbE_le_one (A : Set D) (n : ℕ∞) : matchProbE ν A n ≤ 1 := by
  unfold matchProbE; split_ifs
  · exact matchProbInf_le_one ν A
  · exact matchProb_le_one _ _

/-- One candidate already matches with probability `ν A`. -/
theorem le_matchProbE {A : Set D} (hA : MeasurableSet A) {n : ℕ∞} (hn : 1 ≤ n) :
    ν A ≤ matchProbE ν A n := by
  induction n using ENat.recTopCoe with
  | top =>
    rw [matchProbE_top, matchProbInf_eq_iSup ν hA]
    exact (matchProb_one_right prob_le_one).symm.trans_le
      (le_iSup (fun n : ℕ => matchProb (ν A) n) 1)
  | coe k =>
    rw [matchProbE_coe]
    exact (matchProb_one_right prob_le_one).symm.trans_le
      (matchProb_mono_right _ (by exact_mod_cast hn))

/-- **Truncations converge**, for every detail law and memory set: if finite counts `a k`
tend to `n ≤ ∞`, the match probabilities tend to `matchProbE`. -/
theorem tendsto_matchProbE {A : Set D} (hA : MeasurableSet A) {a : ℕ → ℕ} {n : ℕ∞}
    (ha : Tendsto (fun k => (a k : ℕ∞)) atTop (𝓝 n)) :
    Tendsto (fun k => matchProb (ν A) (a k)) atTop (𝓝 (matchProbE ν A n)) := by
  induction n using ENat.recTopCoe with
  | top =>
    rw [matchProbE_top]
    refine (tendsto_matchProb_matchProbInf ν hA).comp (tendsto_atTop.mpr fun N => ?_)
    filter_upwards [ENat.tendsto_nhds_top_iff_natCast_lt.mp ha N] with k hk
    exact (Nat.cast_lt.mp hk).le
  | coe m =>
    rw [matchProbE_coe]
    have : ∀ᶠ k in atTop, a k = m := by
      rw [ENat.nhds_natCast] at ha
      filter_upwards [tendsto_pure.mp ha] with k hk
      exact_mod_cast hk
    exact tendsto_const_nhds.congr' (this.mono fun k hk => by simp only [hk])

/-- FNC with populations that may be infinite: world `w` has `n w ≤ ∞` candidates who share my
coarse history, each with detail law `ν`; my memories are `A`. -/
noncomputable def fncPostE (μ : Measure W) (A : Set D) (n : W → ℕ∞) (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, matchProbE ν A (n w) ∂μ) / ∫⁻ w, matchProbE ν A (n w) ∂μ

/-- **FNC in an infinite world is the limit of every truncation.** If finite counts `a k w`
converge to the possibly infinite populations `n w`, the FNC posteriors of the truncations
converge to `fncPostE`. The value at a finite truncation does depend on the truncation
(`fncPostOf_trunc_beauty`). -/
theorem tendsto_fncPostOf_trunc (μ : Measure W) [IsFiniteMeasure μ] {A : Set D}
    (hA : MeasurableSet A) {n : W → ℕ∞} {a : ℕ → W → ℕ} (ha : ∀ k, Measurable (a k))
    (hlim : ∀ w, Tendsto (fun k => (a k w : ℕ∞)) atTop (𝓝 (n w)))
    (hpos : ∫⁻ w, matchProbE ν A (n w) ∂μ ≠ 0) (E : Set W) :
    Tendsto (fun k => fncPostOf μ (a k) (fun _ => ν A) E) atTop (𝓝 (fncPostE ν μ A n E)) :=
  tendsto_ratio_of_dominated μ (g := fun _ => 1)
    (fun k => (measurable_of_countable (fun m : ℕ => matchProb (ν A) m)).comp (ha k))
    (fun _ _ => matchProb_le_one _ _) (fun w => tendsto_matchProbE ν hA (hlim w))
    (by simp [measure_ne_top]) hpos E

/-- **Neal §7.2: if every world is infinite, FNC is the prior.** By `infinitePi_someMatch`
somebody with my memories exists with probability one in every world, so conditioning on it
changes nothing. -/
theorem fncPostE_top (μ : Measure W) {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0)
    (E : Set W) : fncPostE ν μ A (fun _ => ⊤) E = μ E / μ Set.univ := by
  simp [fncPostE, matchProbE_top, infinitePi_someMatch ν hA h0]

/-- Negative test for `fncPostE_top`: with memories of probability zero nobody matches, and the
posterior is `0/0 = 0` for every event, not the prior. -/
theorem fncPostE_top_of_measure_eq_zero (μ : Measure W) {A : Set D} (hA : MeasurableSet A)
    (h0 : ν A = 0) (E : Set W) : fncPostE ν μ A (fun _ => ⊤) E = 0 := by
  simp [fncPostE, matchProbE_top, matchProbInf_of_measure_eq_zero ν hA h0]

/-- **Neal §6: FNC's preference for bigger worlds is bounded.** Any event on which some
candidate shares my coarse history keeps at least `ν A` times its prior probability, however
large (even infinite) the populations elsewhere. -/
theorem fncPostE_ge (μ : Measure W) [IsFiniteMeasure μ] {A : Set D} (hA : MeasurableSet A)
    {n : W → ℕ∞} (hn : Measurable n) {E : Set W} (hnE : ∀ w ∈ E, 1 ≤ n w) :
    ν A * (μ E / μ Set.univ) ≤ fncPostE ν μ A n E := by
  have hm : Measurable fun w => matchProbE ν A (n w) :=
    (measurable_of_countable (matchProbE ν A)).comp hn
  rw [fncPostE, ← mul_div_assoc]
  refine ENNReal.div_le_div ?_ ?_
  · calc ν A * μ E = ∫⁻ _ in E, ν A ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ w in E, matchProbE ν A (n w) ∂μ :=
          setLIntegral_mono hm fun w hw => le_matchProbE ν hA (hnE w hw)
  · calc ∫⁻ w, matchProbE ν A (n w) ∂μ ≤ ∫⁻ _, 1 ∂μ :=
          lintegral_mono fun w => matchProbE_le_one ν A _
      _ = μ Set.univ := by simp

end Infinite

/-- Non-vacuity of `fncPostE_top`: a fair binary detail, remembered (`ν {true} = 1/2`). -/
example (μ : Measure W) (E : Set W) :
    fncPostE (uniform Bool) μ {true} (fun _ => ⊤) E = μ E / μ Set.univ :=
  fncPostE_top _ μ (measurableSet_singleton _) (by simp [uniform_singleton]) E

/-- Non-vacuity of `fncPostE_ge`: a one-candidate world against an infinite one keeps at least
half of `ν A` times its prior `1/2`. -/
example : 2⁻¹ * 2⁻¹ ≤
    fncPostE (uniform Bool) (uniform Bool) {true} (fun w => bif w then ⊤ else 1) {false} := by
  have := fncPostE_ge (uniform Bool) (uniform Bool) (measurableSet_singleton true)
    (n := fun w => bif w then ⊤ else 1) (measurable_of_countable _) (E := {false}) (by simp)
  rw [measure_univ, div_one] at this
  simpa [uniform_singleton] using this

/-! ## Infinite expected population: the limit of sharp detail -/

/-- **FNC with an infinite expected population: as the detail sharpens, every hypothesis of
bounded expected population loses all its probability.** SIA's divergence
(`SOA.Papers.Armstrong.InfiniteWorlds.tendsto_countPost_trunc_zero`) reappears as the limit
`ε → 0`; at every fixed `ε > 0` the FNC posterior is still a probability. -/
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

/-- Armstrong's prior on worlds `m : ℕ` (post III, problem 1): weight `2⁻ᵐ`. -/
noncomputable def halvingPrior : Measure ℕ := Measure.count.withDensity fun m => 2⁻¹ ^ m

/-- World `m` of Armstrong's example has `4ᵐ` copies of the agent. -/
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

/-- **Armstrong's example under FNC**: at every `ε > 0` the posterior is a probability, but as
the detail sharpens every world's probability tends to `0`. -/
theorem fncPostOf_fourPow_tendsto_zero (m₀ : ℕ) :
    Tendsto (fun k : ℕ => fncPostOf halvingPrior fourPow (fun _ => 2⁻¹ ^ k) {m₀}) atTop
      (𝓝 0) := by
  refine tendsto_fncPostOf_zero halvingPrior (measurable_of_countable _) lintegral_fourPow ?_
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    (.of_forall fun _ => pow_ne_zero _ (by norm_num))
  rw [lintegral_singleton]
  exact ENNReal.mul_ne_top (by simp [fourPow]) (measure_ne_top _ _)

/-! ## Infinite Sleeping Beauty -/

/-- **Infinite Sleeping Beauty under FNC is the prior `1/2`** (Neal §7.2), and every
truncation (`k` heads-Beauties against `2k` tails-Beauties) converges to it. The finite
problem gives `1/(3 - ε)` (`fncPostOf_beauty`). -/
theorem fnc_infiniteBeauty {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] {A : Set D} (hA : MeasurableSet A) (h0 : ν A ≠ 0) :
    fncPostE ν (uniform Bool) A (fun _ => ⊤) {true} = 2⁻¹ ∧
      Tendsto (fun k : ℕ => fncPostOf (uniform Bool) (fun w => bif w then k else 2 * k)
        (fun _ => ν A) {true}) atTop (𝓝 2⁻¹) := by
  have hval : fncPostE ν (uniform Bool) A (fun _ => ⊤) {true} = 2⁻¹ := by
    rw [fncPostE_top ν _ hA h0, measure_univ, div_one, uniform_singleton, Fintype.card_bool,
      Nat.cast_ofNat]
  have hpos : ∫⁻ _, matchProbE ν A ⊤ ∂(uniform Bool) ≠ 0 := by
    simp only [matchProbE_top, infinitePi_someMatch ν hA h0, lintegral_const, measure_univ,
      one_mul]
    exact one_ne_zero
  refine ⟨hval, hval ▸ tendsto_fncPostOf_trunc ν _ hA (fun _ => measurable_of_countable _)
    (fun w => ?_) hpos _⟩
  cases w
  · have := (ENat.tendsto_natCast_nhds_top).comp
      (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
    simpa [Function.comp_def] using this
  · simpa using ENat.tendsto_natCast_nhds_top

/-- **A finite truncation of Infinite Sleeping Beauty is not the limit.** With `k` heads- and
`2k` tails-candidates and detail probability `ε ≠ 0`, heads gets `1/(2 + (1-ε)^k)`: close to
`1/3` when `εk ≪ 1` (Neal's regime), tending to the limit `1/2` only as `k → ∞`. The limits
`ε → 0` and `k → ∞` do not commute. -/
theorem fncPostOf_trunc_beauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    fncPostOf (uniform Bool) (fun w => bif w then k else 2 * k) (fun _ => ε) {true} =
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

#print axioms infinitePi_someMatch
#print axioms fncPostE_top
#print axioms tendsto_fncPostOf_trunc
#print axioms fncPostE_ge
#print axioms fnc_infiniteBeauty
#print axioms fncPostOf_trunc_beauty

end SOA.Papers.Neal.FNC
