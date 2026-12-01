import SOA.ContentAddressed

/-!
# Full non-indexical conditioning (Neal 2006)

Radford M. Neal, *Puzzles of Anthropic Reasoning Resolved Using Full Non-indexical
Conditioning*, arXiv:math/0608592 (2006). Neal's rule (§2.3): condition on everything you
remember, but only non-indexically, on the event "somebody in the universe has exactly my
memories". Memories carry fine random detail ("a fly on the wall may crawl upwards; on
Tuesday, it may crawl downwards", §3.2), so a given observer has my exact memories only with
some small probability `ε`.

## The model

* worlds `W` with any measure `μ`; finitely many candidate observers `O`; `S w` the observers
  who share my *coarse* history in world `w`;
* every observer's fine detail is drawn independently from a probability law `ν` on `D`
  (`detailLaw μ ν = μ ⊗ ν^O`); my detail is `x`, so `ε = ν{x}`;
* `someMatch S x`: somebody in `S w` has detail `x`; `fncPost μ ν S x E` is the conditional
  probability of `E` given that event, a genuine conditional probability in `detailLaw μ ν`.

## Main results

* `pi_someMatch`, `fncJoint_eq`, `fncPost_eq_fncPostOf`: given the world, somebody matches with
  probability `matchProb ε n = 1 - (1 - ε)^n`, `n = |S w|`; `fncPostOf` is this closed form,
  for any world-dependent per-observer probability (Neal's `ε_A`, `ε_B`).
* `fncPost_eq_existPost`: **FNC is our existential conditioning** (`ContentAddressed.existPost`)
  on the population whose world includes everyone's fine detail (`detailPop`).
* Endpoints. `fncPostOf_one`, `fncPostOf_one_eq_existPost`, `fncPostOf_one_eq_post_firstTarget`:
  with no detail randomness (`ε = 1`) FNC is existential conditioning, i.e. the first-match
  bridge. `tendsto_fncPostOf`: as the detail gets finer (`ε = t·e w`, `t → 0`), FNC tends to
  Neal's eq. (12) ("SSA+SIA"), `∫_E e·n / ∫ e·n`, provided `0 < ∫ e·n < ∞`;
  `tendsto_fncPostOf_countPost` is SIA (`e = 1`); `tendsto_fncPostOf_pow` is OMN's form,
  "conditioning on more observations" (`ε = ε₀^m`, `m → ∞`).
* Bridges. `tendsto_fncPostOf_post_predHalt`: the limit is the halting bridge
  `ContentAddressed.predHalt` (SIA). `fncPostOf_eq_labelPost_addressBridge`: for a history only
  one observer can have, FNC *equals* the fixed-address bridge (`General.addressBridge`, SIA) at
  every `ε ∈ (0, 1]`.
* Sleeping Beauty (§3.2): `fncPostOf_beauty`, `fncPost_beauty`: `P(heads) = 1/(3 - ε)` exactly;
  `tendsto_fncPostOf_beauty`: `→ 1/3`; `fncPostOf_beauty_one`: `1/2` with identical
  experiences; `fncPostOf_beauty_ne_third`: never exactly `1/3` at `ε > 0`.
* The Sailor's Child (§3.4): `fncPost_sailor`: `1/3` for every detail law; after reading the
  Guide, `fncPost_sailor_told`: `1/2`.
* Inconsistency (Armstrong; OMN, LessWrong 2026-11-30). `existPost_beauty_coarse`,
  `existPost_beauty_detail_lt`, `beauty_not_lawOfTotalProbability`: on one population,
  Beauty's credence is `1/2` on her coarse history and `< 1/2` after *every* possible further
  observation, so no distribution over her next observation satisfies the law of total
  probability (unless the detail is deterministic). `beauty_predictive_mass`,
  `one_lt_beauty_predictive_mass`: the FNC "probabilities" of her next observation sum to
  `3/2 - (1/2)Σ ν{x}² > 1`. Each FNC posterior is a conditional probability, but the events
  "somebody has detail `x`" overlap, so they do not partition anything.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.FNC

variable {W O D α : Type*}

/-! ## The match probability -/

/-- The probability that at least one of `n` observers, each matching independently with
probability `p`, matches: `1 - (1 - p)^n`. -/
noncomputable def matchProb (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := 1 - (1 - p) ^ n

theorem pow_add_mul_geom {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n + p * ∑ k ∈ range n, (1 - p) ^ k = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 - p + p = 1 := tsub_add_cancel_of_le hp
    calc (1 - p) ^ (n + 1) + p * ∑ k ∈ range (n + 1), (1 - p) ^ k
        = (1 - p) ^ n * (1 - p + p) + p * ∑ k ∈ range n, (1 - p) ^ k := by
          rw [sum_range_succ]; ring
      _ = 1 := by rw [h1, mul_one, ih]

/-- `1 - (1 - p)^n = p · Σ_{k<n} (1 - p)^k`. -/
theorem matchProb_eq_mul {p : ℝ≥0∞} (hp : p ≤ 1) (n : ℕ) :
    matchProb p n = p * ∑ k ∈ range n, (1 - p) ^ k :=
  ENNReal.sub_eq_of_eq_add (ENNReal.pow_ne_top (by simp))
    (by rw [add_comm, pow_add_mul_geom hp])

@[simp] theorem matchProb_zero_right (p : ℝ≥0∞) : matchProb p 0 = 0 := by simp [matchProb]

theorem matchProb_one_right {p : ℝ≥0∞} (hp : p ≤ 1) : matchProb p 1 = p := by
  rw [matchProb_eq_mul hp]; simp

theorem matchProb_one_left (n : ℕ) : matchProb 1 n = if n = 0 then 0 else 1 := by
  rcases n with _ | n <;> simp [matchProb]


/-! ## Neal's model: fine-grained random detail -/

theorem measurableSet_coord [MeasurableSpace D] [MeasurableSingletonClass D] (o : O) (x : D) :
    MeasurableSet {d : O → D | d o = x} :=
  (measurable_pi_apply (X := fun _ : O => D) o) (measurableSet_singleton x)

/-- **The chance that somebody among `S` has exactly my detailed experience `x`**, when every
observer's detail is drawn independently from `ν`. -/
theorem pi_someMatch [Fintype O] [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (S : Finset O) (x : D) :
    Measure.pi (fun _ : O => ν) {d | ∃ o ∈ S, d o = x} = matchProb (ν {x}) S.card := by
  classical
  have hm : MeasurableSet {d : O → D | ∃ o ∈ S, d o = x} := by
    have : {d : O → D | ∃ o ∈ S, d o = x} = ⋃ o ∈ S, {d | d o = x} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun o _ => measurableSet_coord o x
  have hc : {d : O → D | ∃ o ∈ S, d o = x}ᶜ =
      Set.univ.pi fun o => if o ∈ S then ({x}ᶜ : Set D) else Set.univ := by
    ext d
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_pi,
      Set.mem_univ, true_implies]
    refine ⟨fun h o => ?_, fun h o ho => ?_⟩
    · split_ifs with ho
      · exact h o ho
      · exact Set.mem_univ _
    · simpa [ho] using h o
  have hpi : Measure.pi (fun _ : O => ν) {d | ∃ o ∈ S, d o = x}ᶜ = (1 - ν {x}) ^ S.card := by
    rw [hc, Measure.pi_pi]
    simp only [apply_ite (ν ·), measure_univ, prob_compl_eq_one_sub (measurableSet_singleton x)]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [matchProb, ← hpi, prob_compl_eq_one_sub hm, ENNReal.sub_sub_cancel ENNReal.one_ne_top
    prob_le_one]

/-- Neal's non-indexical event: somebody, among the observers `S w` who share my coarse
history in world `w`, has exactly my detailed experience `x`. -/
def someMatch (S : W → Finset O) (x : D) : Set (W × (O → D)) :=
  {p | ∃ o ∈ S p.1, p.2 o = x}

theorem measurableSet_someMatch [MeasurableSpace W] [Countable O] [MeasurableSpace D]
    [MeasurableSingletonClass D] {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w})
    (x : D) : MeasurableSet (someMatch S x) := by
  have : someMatch S x = ⋃ o, {w | o ∈ S w} ×ˢ {d : O → D | d o = x} := by
    ext; simp [someMatch]
  rw [this]
  exact MeasurableSet.iUnion fun o =>
    (hS o).prod (measurableSet_coord o x)

/-- The joint law of the world and of everyone's detail: `μ` for the world, independent
detail `ν` for every candidate observer. -/
noncomputable def detailLaw [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) : Measure (W × (O → D)) :=
  μ.prod (Measure.pi fun _ : O => ν)

/-- `P(world ∈ E ∧ somebody has my detailed experience x)`. -/
noncomputable def fncJoint [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (x : D) (E : Set W) : ℝ≥0∞ :=
  detailLaw (O := O) μ ν (E ×ˢ Set.univ ∩ someMatch S x)

/-- **Full non-indexical conditioning** (Neal 2006, §2.3): `P(world ∈ E | somebody in the
world has exactly my memories)`, the memories being my coarse history (shared by the
observers `S w`) together with my fine detail `x`. -/
noncomputable def fncPost [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (x : D) (E : Set W) : ℝ≥0∞ :=
  fncJoint μ ν S x E / fncJoint μ ν S x Set.univ

/-- The FNC weight of the world, closed form: `∫⁻_E 1 - (1 - ν{x})^{|S w|}`. -/
theorem fncJoint_eq [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) (x : D) {E : Set W}
    (hE : MeasurableSet E) :
    fncJoint μ ν S x E = ∫⁻ w in E, matchProb (ν {x}) (S w).card ∂μ := by
  rw [fncJoint, detailLaw, Measure.prod_apply ((hE.prod MeasurableSet.univ).inter
    (measurableSet_someMatch hS x)), ← lintegral_indicator hE]
  congr 1
  ext w
  by_cases hw : w ∈ E
  · rw [Set.indicator_of_mem hw, ← pi_someMatch]
    congr 1
    ext d
    simp [someMatch, hw]
  · rw [Set.indicator_of_notMem hw]
    convert measure_empty (μ := Measure.pi fun _ : O => ν)
    ext d
    simp [hw]


/-- The FNC posterior in closed form, for any per-observer match probability `p w` (which may
depend on the world, as Neal's `ε_A`, `ε_B` do) and any count `n w` of observers sharing my
coarse history: worlds are weighted by `1 - (1 - p w)^{n w}`. -/
noncomputable def fncPostOf [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (p : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, matchProb (p w) (n w) ∂μ) / ∫⁻ w, matchProb (p w) (n w) ∂μ

/-- The FNC posterior of the detail model is the closed form with `p = ν{x}`, `n = |S w|`. -/
theorem fncPost_eq_fncPostOf [MeasurableSpace W] [Fintype O] [MeasurableSpace D]
    [MeasurableSingletonClass D] (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν]
    {S : W → Finset O} (hS : ∀ o, MeasurableSet {w | o ∈ S w}) (x : D) {E : Set W}
    (hE : MeasurableSet E) :
    fncPost μ ν S x E = fncPostOf μ (fun w => (S w).card) (fun _ => ν {x}) E := by
  rw [fncPost, fncJoint_eq μ ν hS x hE, fncJoint_eq μ ν hS x MeasurableSet.univ,
    Measure.restrict_univ, fncPostOf]

/-! ## FNC is existential conditioning on a world that contains the detail -/

section Exist

open SOA.ContentAddressed

/-- The population of the detail model: in `(w, d)` the observers `S w` are alive and observer
`o`'s stream is its detail `d o`. -/
def detailPop [DecidableEq O] (S : W → Finset O) : Population (W × (O → D)) O D where
  alive p o := decide (o ∈ S p.1)
  stream p o := [p.2 o]

theorem matching_detailPop_nonempty_iff [Fintype O] [DecidableEq O] [DecidableEq D]
    (S : W → Finset O) (x : D) (p : W × (O → D)) : (matching (detailPop S) [x] p).Nonempty ↔ p ∈ someMatch S x := by
  simp only [Finset.Nonempty, mem_matching, detailPop, decide_eq_true_eq,
    List.singleton_prefix_cons_iff, someMatch, Set.mem_ofPred_eq]
  exact ⟨fun ⟨o, ho, hx⟩ => ⟨o, ho, hx.symm⟩, fun ⟨o, ho, hx⟩ => ⟨o, ho, hx.symm⟩⟩

/-- **FNC is `existPost` on a world that includes the fine detail.** Neal's conditioning is
exactly our existential (first-match) conditioning, `ContentAddressed.existPost`, once each
observer's random fine detail is part of the world. -/
theorem fncPost_eq_existPost [MeasurableSpace W] [Fintype O] [DecidableEq O] [MeasurableSpace D]
    [DecidableEq D]
    (μ : Measure W) (ν : Measure D) (S : W → Finset O) (x : D) (E : Set W) :
    fncPost μ ν S x E = existPost (detailLaw μ ν) (detailPop S) [x] (E ×ˢ Set.univ) := by
  have h : {p | (matching (detailPop (D := D) S) [x] p).Nonempty} = someMatch S x :=
    Set.ext (matching_detailPop_nonempty_iff S x)
  rw [fncPost, existPost, h, fncJoint, fncJoint, Set.univ_prod_univ, Set.univ_inter]

/-- The same population read with only the coarse history (the empty detail history): FNC
without detail is conditioning on "somebody shares my coarse history". -/
theorem existPost_detailPop_nil [MeasurableSpace W] [Fintype O] [DecidableEq O] [MeasurableSpace D]
    [DecidableEq D] (μ : Measure W) (ν : Measure D) [IsProbabilityMeasure ν] (S : W → Finset O)
    (E : Set W) :
    existPost (detailLaw μ ν) (detailPop S) [] (E ×ˢ Set.univ) =
      μ (E ∩ {w | (S w).Nonempty}) / μ {w | (S w).Nonempty} := by
  have h : {p | (matching (detailPop (D := D) S) [] p).Nonempty} =
      {w | (S w).Nonempty} ×ˢ Set.univ := by
    ext p
    simp only [Finset.Nonempty, mem_matching, detailPop, decide_eq_true_eq, List.nil_prefix,
      and_true, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ]
  rw [existPost, h, Set.prod_inter_prod, Set.inter_univ, detailLaw, Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one, mul_one]

end Exist


/-! ## The two endpoints: `ε = 1` is existential, small `ε` is SSA+SIA -/

/-- Neal's eq. (12) (his "SSA+SIA"): weight world `w` by `e w · n w`, the relative chance
`e w` that a given observer has my memories times the number `n w` who might. With `e = 1` it
is SIA by counting (`countPost`). -/
noncomputable def ssaSiaPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (e : W → ℝ≥0∞)
    (E : Set W) : ℝ≥0∞ :=
  (∫⁻ w in E, e w * n w ∂μ) / ∫⁻ w, e w * n w ∂μ

/-- SIA by counting: weight each world by the number of observers who share my history. -/
noncomputable def countPost [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ℝ≥0∞ :=
  (∫⁻ w in E, (n w : ℝ≥0∞) ∂μ) / ∫⁻ w, (n w : ℝ≥0∞) ∂μ

theorem ssaSiaPost_one [MeasurableSpace W] (μ : Measure W) (n : W → ℕ) (E : Set W) :
    ssaSiaPost μ n (fun _ => 1) E = countPost μ n E := by
  simp only [ssaSiaPost, one_mul, countPost]

/-- With `n w = #{observers with history h}`, `countPost` is `ContentAddressed.siaPost`. -/
theorem countPost_matching [MeasurableSpace W] [Fintype O] [DecidableEq α]
    (μ : Measure W) (P : ContentAddressed.Population W O α) (h : List α) (E : Set W) :
    countPost μ (fun w => (ContentAddressed.matching P h w).card) E =
      ContentAddressed.siaPost μ P h E := rfl

/-- **Without detail randomness (`p = 1`) FNC is existential conditioning**: a world counts
once if anybody shares my history, however many do. -/
theorem fncPostOf_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (E : Set W) :
    fncPostOf μ n (fun _ => 1) E = μ (E ∩ {w | n w ≠ 0}) / μ {w | n w ≠ 0} := by
  have hs : MeasurableSet {w | n w ≠ 0} := hn (measurableSet_singleton 0).compl
  have h : (fun w => matchProb 1 (n w)) = {w | n w ≠ 0}.indicator 1 := by
    ext w; by_cases hw : n w = 0 <;> simp [matchProb_one_left, hw]
  rw [fncPostOf, h, lintegral_indicator_one hs, lintegral_indicator_one hs,
    Measure.restrict_apply hs, Set.inter_comm]

/-- `p = 1` FNC with the content-addressed count is `ContentAddressed.existPost`. -/
theorem fncPostOf_one_eq_existPost [MeasurableSpace W] [Fintype O] [DecidableEq α]
    (μ : Measure W) (P : ContentAddressed.Population W O α) (h : List α)
    (hn : Measurable fun w => (ContentAddressed.matching P h w).card) (E : Set W) :
    fncPostOf μ (fun w => (ContentAddressed.matching P h w).card) (fun _ => 1) E =
      ContentAddressed.existPost μ P h E := by
  rw [fncPostOf_one μ hn, ContentAddressed.existPost]
  simp only [ne_eq, Finset.card_eq_zero, ← Finset.nonempty_iff_ne_empty]

/-- **If at most one observer can share my history, FNC is SIA for every `ε > 0`**: the
detail probability cancels exactly. -/
theorem fncPostOf_of_le_one [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn1 : ∀ w, n w ≤ 1)
    {ε : ℝ≥0∞} (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) (E : Set W) :
    fncPostOf μ n (fun _ => ε) E = countPost μ n E := by
  have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
  have h : ∀ w, matchProb ε (n w) = ε * n w := fun w => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hn1 w) with h | h <;>
      simp [h, matchProb_one_right hε1]
  simp only [fncPostOf, h, lintegral_const_mul' _ _ hεt, countPost]
  exact ENNReal.mul_div_mul_left _ _ hε0 hεt


/-! ## Convergence to SSA+SIA and to SIA -/

/-- The detail-normalised FNC weight: `matchProb (t·e) n = t · fncDensity t e n`. -/
noncomputable def fncDensity (t e : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  e * ∑ k ∈ range n, (1 - t * e) ^ k

theorem matchProb_mul_eq {t e : ℝ≥0∞} (h : t * e ≤ 1) (n : ℕ) :
    matchProb (t * e) n = t * fncDensity t e n := by
  rw [matchProb_eq_mul h, fncDensity, mul_assoc]

theorem fncDensity_le (t e : ℝ≥0∞) (n : ℕ) : fncDensity t e n ≤ e * n := by
  rw [fncDensity]
  gcongr
  calc ∑ k ∈ range n, (1 - t * e) ^ k ≤ ∑ _k ∈ range n, (1 : ℝ≥0∞) :=
        sum_le_sum fun k _ => pow_le_one₀ zero_le tsub_le_self
    _ = n := by simp

theorem measurable_fncDensity [MeasurableSpace W] (t : ℝ≥0∞) {e : W → ℝ≥0∞} (he : Measurable e)
    {n : W → ℕ} (hn : Measurable n) : Measurable fun w => fncDensity t (e w) (n w) := by
  have hF : Measurable fun q : ℝ≥0∞ × ℕ => fncDensity t q.1 q.2 :=
    measurable_from_prod_countable_left fun m => by
      simp only [fncDensity]
      exact measurable_id.mul (Finset.measurable_sum _ fun k _ =>
        ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const k))
  exact hF.comp (he.prodMk hn)

theorem tendsto_fncDensity {ι : Type*} {l : Filter ι} {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0))
    {e : ℝ≥0∞} (he : e ≠ ∞) (n : ℕ) :
    Tendsto (fun i => fncDensity (t i) e n) l (𝓝 (e * n)) := by
  have h1 : Tendsto (fun i => 1 - t i * e) l (𝓝 1) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.Tendsto.mul_const ht (Or.inr he))
      (Or.inl ENNReal.one_ne_top) (a := 1)
    simpa using this
  have h2 : Tendsto (fun i => ∑ k ∈ range n, (1 - t i * e) ^ k) l (𝓝 n) := by
    have := tendsto_finsetSum (range n) fun k _ => ENNReal.Tendsto.pow (n := k) h1
    simpa using this
  exact ENNReal.Tendsto.const_mul h2 (Or.inr he)

/-- **FNC tends to Neal's SSA+SIA formula (12)** as the chance of a detailed match goes to
zero. The per-observer match probability in world `w` is `t · e w`: `e w ≤ 1` is the relative
rarity of my memories in world `w` (Neal's `ε_A`, `ε_B` up to a common factor), `t → 0` is
"more detail". The hypotheses: the expected number of would-be matches `∫ e·n` is finite and
nonzero (Neal: "the universe is not excessively huge"). The limit is taken along any
countably generated filter on which `t → 0` with `t ≠ 0` eventually (`ε → 0⁺`, or `ε₀^m` as
`m → ∞`, see `tendsto_fncPostOf_pow`). -/
theorem tendsto_fncPostOf [MeasurableSpace W] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure W) {n : W → ℕ} (hn : Measurable n) {e : W → ℝ≥0∞} (he : Measurable e)
    (he1 : ∀ w, e w ≤ 1) (hfin : ∫⁻ w, e w * n w ∂μ ≠ ∞) (hpos : ∫⁻ w, e w * n w ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun w => t i * e w) E) l (𝓝 (ssaSiaPost μ n e E)) := by
  have hev : ∀ᶠ i in l, t i ≤ 1 := ht.eventually (ge_mem_nhds zero_lt_one)
  -- eventually the posterior is a ratio of integrals of `fncDensity`
  have heq : ∀ᶠ i in l, (∫⁻ w in E, fncDensity (t i) (e w) (n w) ∂μ) /
      ∫⁻ w, fncDensity (t i) (e w) (n w) ∂μ = fncPostOf μ n (fun w => t i * e w) E := by
    filter_upwards [hev, ht0] with i hi1 hi0
    have hit : t i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hi1
    have hm : ∀ w, matchProb (t i * e w) (n w) = t i * fncDensity (t i) (e w) (n w) :=
      fun w => matchProb_mul_eq (mul_le_one' hi1 (he1 w)) _
    simp only [fncPostOf, hm, lintegral_const_mul' _ _ hit]
    exact (ENNReal.mul_div_mul_left _ _ hi0 hit).symm
  refine Tendsto.congr' heq ?_
  have hmeas : ∀ i, Measurable fun w => fncDensity (t i) (e w) (n w) :=
    fun i => measurable_fncDensity _ he hn
  have hbound : ∀ i, ∀ w, fncDensity (t i) (e w) (n w) ≤ e w * n w :=
    fun i w => fncDensity_le _ _ _
  have hlim : ∀ w, Tendsto (fun i => fncDensity (t i) (e w) (n w)) l (𝓝 (e w * n w)) :=
    fun w => tendsto_fncDensity ht (ne_top_of_le_ne_top ENNReal.one_ne_top (he1 w)) _
  have hnum : Tendsto (fun i => ∫⁻ w in E, fncDensity (t i) (e w) (n w) ∂μ) l
      (𝓝 (∫⁻ w in E, e w * n w ∂μ)) :=
    tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall hmeas)
      (.of_forall fun i => .of_forall (hbound i))
      (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)) (.of_forall hlim)
  have hden : Tendsto (fun i => ∫⁻ w, fncDensity (t i) (e w) (n w) ∂μ) l
      (𝓝 (∫⁻ w, e w * n w ∂μ)) :=
    tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall hmeas)
      (.of_forall fun i => .of_forall (hbound i)) hfin (.of_forall hlim)
  exact ENNReal.Tendsto.div hnum (Or.inr hpos) hden (Or.inl hfin)

/-- **FNC tends to SIA** (constant detail probability `ε → 0`): OMN's claim, at full
generality for finite nonzero expected population. -/
theorem tendsto_fncPostOf_countPost [MeasurableSpace W] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ n (fun _ => t i) E) l (𝓝 (countPost μ n E)) := by
  have := tendsto_fncPostOf μ hn measurable_const (fun _ => le_rfl) (by simpa using hfin)
    (by simpa using hpos) ht ht0 E
  simpa [ssaSiaPost_one] using this

/-- **Conditioning on more observations converges to SIA.** If each further independent
detailed observation matches a given observer with probability `ε₀ ∈ (0, 1)`, then after `m`
of them the match probability is `ε₀^m`, and the FNC posterior tends to SIA as `m → ∞`. -/
theorem tendsto_fncPostOf_pow [MeasurableSpace W] (μ : Measure W) {n : W → ℕ} (hn : Measurable n)
    (hfin : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ ∞) (hpos : ∫⁻ w, (n w : ℝ≥0∞) ∂μ ≠ 0) {ε₀ : ℝ≥0∞}
    (h0 : ε₀ ≠ 0) (h1 : ε₀ < 1) (E : Set W) :
    Tendsto (fun m : ℕ => fncPostOf μ n (fun _ => ε₀ ^ m) E) atTop (𝓝 (countPost μ n E)) :=
  tendsto_fncPostOf_countPost μ hn hfin hpos (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1)
    (.of_forall fun _ => pow_ne_zero _ h0) E


/-! ## Bridges: FNC runs from the first-match bridge to the halting (address) bridge -/

section Bridges

open SOA.ContentAddressed

variable [MeasurableSpace W] [Fintype O] [DecidableEq O] [DecidableEq α]

/-- **At `ε = 1` FNC is the first-match bridge** (`ContentAddressed.firstTarget`). -/
theorem fncPostOf_one_eq_post_firstTarget [LinearOrder O] (μ : Measure W)
    (P : Population W O α) (h : List α) (hn : Measurable fun w => (matching P h w).card)
    (E : Set W) :
    fncPostOf μ (fun w => (matching P h w).card) (fun _ => 1) E =
      post μ P (firstTarget P h) h E := by
  have hS : MeasurableSet {w | (matching P h w).Nonempty} := by
    have : {w | (matching P h w).Nonempty} = (fun w => (matching P h w).card) ⁻¹' {0}ᶜ := by
      ext w; simp [Finset.nonempty_iff_ne_empty]
    rw [this]; exact hn (measurableSet_singleton 0).compl
  rw [fncPostOf_one_eq_existPost μ P h hn, post_firstTarget_self μ P h E hS]

/-- **As `ε → 0` FNC tends to the halting bridge** "name an observer, output its stream if it
begins with `h`, else halt" (`ContentAddressed.predHalt`), which is SIA. -/
theorem tendsto_fncPostOf_post_predHalt {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : Measure W) (P : Population W O α) (h : List α)
    (hn : Measurable fun w => (matching P h w).card)
    (hfin : ∫⁻ w, ((matching P h w).card : ℝ≥0∞) ∂μ ≠ ∞)
    (hpos : ∫⁻ w, ((matching P h w).card : ℝ≥0∞) ∂μ ≠ 0)
    {t : ι → ℝ≥0∞} (ht : Tendsto t l (𝓝 0)) (ht0 : ∀ᶠ i in l, t i ≠ 0) (E : Set W) :
    Tendsto (fun i => fncPostOf μ (fun w => (matching P h w).card) (fun _ => t i) E) l
      (𝓝 (post μ P (predHalt P (startsWith h)) h E)) := by
  rw [post_haltTarget μ P (List.prefix_refl h), ← countPost_matching]
  exact tendsto_fncPostOf_countPost μ hn hfin hpos ht ht0 E

end Bridges

/-- **For a history only `o` can have, FNC is the fixed-address bridge (SIA) at every
`ε ∈ (0, 1]`**: `General.labelPost` of `General.addressBridge`. The count of matching
observers is `0` or `1`, so the detail probability cancels and nothing needs a limit. -/
theorem fncPostOf_eq_labelPost_addressBridge [MeasurableSpace W] (μ : Measure W)
    (alive : W → O → Prop) [∀ w o, Decidable (alive w o)] (o : O)
    (hm : MeasurableSet {w | alive w o}) {E : Set W} (hE : MeasurableSet E) {ε : ℝ≥0∞}
    (hε0 : ε ≠ 0) (hε1 : ε ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    fncPostOf μ (fun w => if alive w o then 1 else 0) (fun _ => ε) E =
      General.labelPost μ (General.addressBridge alive c) o E := by
  rw [fncPostOf_of_le_one μ (fun w => by split_ifs <;> simp) hε0 hε1,
    General.labelPost_addressBridge μ alive c hc0 hc o hm E hE, countPost, General.siaPost]
  have h : (fun w => (((if alive w o then 1 else 0 : ℕ)) : ℝ≥0∞)) =
      {w | alive w o}.indicator 1 := by
    ext w; by_cases hw : alive w o <;> simp [hw]
  rw [h, lintegral_indicator_one hm, lintegral_indicator_one hm, Measure.restrict_apply hm,
    Set.inter_comm]

/-! ## Sleeping Beauty (Neal 2006, §3.2) -/

section Beauty

/-- On the two-world space with the uniform prior, the posterior on `true` is
`m_true / (m_true + m_false)`. -/
theorem fncPostOf_bool (n : Bool → ℕ) (p : Bool → ℝ≥0∞) :
    fncPostOf (General.uniform Bool) n p {true} =
      matchProb (p true) (n true) / (matchProb (p true) (n true) + matchProb (p false) (n false))
    := by
  rw [fncPostOf, lintegral_singleton, lintegral_fintype, Fintype.sum_bool,
    General.uniform_singleton, General.uniform_singleton, Fintype.card_bool, ← add_mul]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2))
    (ENNReal.inv_ne_top.mpr (by norm_num))

theorem countPost_bool (n : Bool → ℕ) :
    countPost (General.uniform Bool) n {true} = (n true : ℝ≥0∞) / (n true + n false) := by
  rw [countPost, lintegral_singleton, lintegral_fintype, Fintype.sum_bool,
    General.uniform_singleton, General.uniform_singleton, Fintype.card_bool, ← add_mul]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2))
    (ENNReal.inv_ne_top.mpr (by norm_num))

/-- Beauty's awakenings that share her coarse history (`true` = heads): Monday (`0`) only if
heads, Monday and Tuesday if tails. -/
def awake : Bool → Finset (Fin 2)
  | true => {0}
  | false => Finset.univ

theorem card_awake_true : (awake true).card = 1 := rfl
theorem card_awake_false : (awake false).card = 2 := rfl

theorem three_sub_eq {ε : ℝ≥0∞} (h : ε ≤ 1) : 3 - ε = 1 + (1 + (1 - ε)) := by
  refine ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top h) ?_
  rw [add_assoc, add_assoc, tsub_add_cancel_of_le h]; norm_num

/-- **Sleeping Beauty under FNC, exactly**: if each awakening independently has probability
`ε` of producing exactly the detailed experience Beauty now has, `P(heads) = 1/(3 - ε)`. -/
theorem fncPostOf_beauty {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} =
      (3 - ε)⁻¹ := by
  have hεt : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  rw [fncPostOf_bool, card_awake_true, card_awake_false, matchProb_one_right h1,
    matchProb_eq_mul h1, three_sub_eq h1]
  simp only [sum_range_succ, range_one, sum_singleton, pow_zero, pow_one]
  calc ε / (ε + ε * (1 + (1 - ε))) = (ε * 1) / (ε * (1 + (1 + (1 - ε)))) := by ring_nf
    _ = (1 + (1 + (1 - ε)))⁻¹ := by rw [ENNReal.mul_div_mul_left _ _ h0 hεt, one_div]

/-- The same in Neal's detail model: Beauty's detail is drawn from any law `ν`, and she
conditions on "some awakening has exactly my detail `x`". -/
theorem fncPost_beauty {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    fncPost (General.uniform Bool) ν awake x {true} = (3 - ν {x})⁻¹ := by
  rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) x
    (measurableSet_singleton _), fncPostOf_beauty hx prob_le_one]

/-- **`P(heads) → 1/3`** as the detail becomes fine (`ε → 0⁺`), via the general limit theorem. -/
theorem tendsto_fncPostOf_beauty :
    Tendsto (fun ε => fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => ε)
      {true}) (𝓝[>] 0) (𝓝 3⁻¹) := by
  have hcp : countPost (General.uniform Bool) (fun w => (awake w).card) {true} = 3⁻¹ := by
    rw [countPost_bool, card_awake_true, card_awake_false]; norm_num
  have hint : ∫⁻ w, ((awake w).card : ℝ≥0∞) ∂General.uniform Bool = 3 * 2⁻¹ := by
    simp only [lintegral_fintype, Fintype.sum_bool, General.uniform_singleton, Fintype.card_bool,
      card_awake_true, card_awake_false, ← add_mul]; norm_num
  rw [← hcp]
  refine tendsto_fncPostOf_countPost _ (measurable_of_countable _)
    (by rw [hint]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by simp))
    (by rw [hint]; simp) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ _
  filter_upwards [self_mem_nhdsWithin] with ε hε using ne_of_gt hε

/-- **Identical experiences (`ε = 1`) give the halfer answer**: FNC without fine detail is
existential conditioning, and somebody is awake whatever the coin. -/
theorem fncPostOf_beauty_one :
    fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => 1) {true} = 2⁻¹ := by
  rw [fncPostOf_bool, card_awake_true, card_awake_false, matchProb_one_left,
    matchProb_one_left]
  norm_num

/-- A false variant refuted: at any `ε > 0` FNC is **not** exactly SIA's `1/3` in Sleeping
Beauty; the agreement with SIA is only in the limit. -/
theorem fncPostOf_beauty_ne_third {ε : ℝ≥0∞} (h0 : ε ≠ 0) (h1 : ε ≤ 1) :
    fncPostOf (General.uniform Bool) (fun w => (awake w).card) (fun _ => ε) {true} ≠ 3⁻¹ := by
  rw [fncPostOf_beauty h0 h1, Ne, inv_inj]
  intro h
  have : (3 : ℝ≥0∞) - ε + ε = 3 + ε := by rw [h]
  rw [tsub_add_cancel_of_le (h1.trans (by norm_num))] at this
  exact h0 ((ENNReal.add_right_inj ENNReal.ofNat_ne_top).mp ((add_zero 3).trans this)).symm

/-- Non-vacuity of `tendsto_fncPostOf` with a world-dependent rarity (Neal's `ε_A ≠ ε_B`):
if a tails awakening is half as likely to produce my exact memories, the limit is `1/2`. -/
example : Tendsto (fun t => fncPostOf (General.uniform Bool) (fun w => (awake w).card)
    (fun w => t * bif w then 1 else 2⁻¹) {true}) (𝓝[>] 0) (𝓝 2⁻¹) := by
  have hint : ∫⁻ w, (bif w then 1 else 2⁻¹ : ℝ≥0∞) * ((awake w).card : ℝ≥0∞)
      ∂General.uniform Bool = 2 * 2⁻¹ := by
    simp only [lintegral_fintype, Fintype.sum_bool, General.uniform_singleton, Fintype.card_bool,
      card_awake_true, card_awake_false, Bool.cond_true, Bool.cond_false, ← add_mul]
    simp only [Nat.cast_ofNat]
    rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, Nat.cast_one, mul_one,
      one_add_one_eq_two]
  have hlim : ssaSiaPost (General.uniform Bool) (fun w => (awake w).card)
      (fun w => bif w then 1 else 2⁻¹) {true} = 2⁻¹ := by
    rw [ssaSiaPost, hint, lintegral_singleton, General.uniform_singleton, Fintype.card_bool,
      card_awake_true]
    simp only [Bool.cond_true, Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have ht0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0∞), id ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using ne_of_gt hε
  have := tendsto_fncPostOf (e := fun w => bif w then 1 else 2⁻¹) (General.uniform Bool)
    (measurable_of_countable _) (measurable_of_countable _) (fun w => by cases w <;> simp)
    (by rw [hint]; simp) (by rw [hint]; simp) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ht0
    {true}
  rwa [hlim] at this

/-- Non-vacuity of `tendsto_fncPostOf_pow`: each further observation halves the chance of a
match, and Beauty's FNC credence tends to `1/3`. -/
example : Tendsto (fun m : ℕ => fncPostOf (General.uniform Bool) (fun w => (awake w).card)
    (fun _ => (2⁻¹ : ℝ≥0∞) ^ m) {true}) atTop (𝓝 3⁻¹) := by
  have hcp : countPost (General.uniform Bool) (fun w => (awake w).card) {true} = 3⁻¹ := by
    rw [countPost_bool, card_awake_true, card_awake_false]; norm_num
  have hint : ∫⁻ w, ((awake w).card : ℝ≥0∞) ∂General.uniform Bool = 3 * 2⁻¹ := by
    simp only [lintegral_fintype, Fintype.sum_bool, General.uniform_singleton, Fintype.card_bool,
      card_awake_true, card_awake_false, ← add_mul]; norm_num
  rw [← hcp]
  exact tendsto_fncPostOf_pow _ (measurable_of_countable _)
    (by rw [hint]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (by simp)) (by rw [hint]; simp)
    (by simp) (by norm_num) _

end Beauty

/-! ## The Sailor's Child (Neal 2006, §3.4) -/

section Sailor

/-- Worlds `(coin is heads, my mother's port is listed first in the Guide)`. -/
abbrev SailorWorld := Bool × Bool

/-- Observers who share my coarse history (the child of my mother, `0`; the other woman's
child `1` never does). I exist unless the coin lands heads and the other port is listed
first. -/
def sailorShared (w : SailorWorld) : Finset (Fin 2) :=
  if w.1 = true ∧ w.2 = false then ∅ else {0}

/-- After reading the Guide and finding my port listed first, my history is shared only in
worlds where it is listed first. -/
def sailorTold (w : SailorWorld) : Finset (Fin 2) :=
  if w.2 = true then {0} else ∅

/-- The event "the coin landed heads". -/
def sailorHeads : Set SailorWorld := {w | w.1 = true}

theorem countPost_sailor (S : SailorWorld → Finset (Fin 2)) :
    countPost (General.uniform SailorWorld) (fun w => (S w).card) sailorHeads =
      ((S (true, true)).card + (S (true, false)).card : ℝ≥0∞) /
        ((S (true, true)).card + (S (true, false)).card + (S (false, true)).card +
          (S (false, false)).card) := by
  rw [countPost, General.lintegral_restrict_fintype, lintegral_fintype]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, General.uniform_singleton,
    sailorHeads, Set.indicator, Set.mem_ofPred_eq, ite_true, Bool.false_eq_true, ite_false,
    zero_mul, add_zero, ← add_mul, Fintype.card_prod, Fintype.card_bool]
  rw [← add_assoc]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (by norm_num))
    (ENNReal.inv_ne_top.mpr (by norm_num))

/-- **The Sailor's Child: `P(heads) = 1/3`** under FNC, for every detail law `ν` and every
detailed experience `x` of positive probability. No limit is needed: only one child can share
my history, so the detail probability cancels. -/
theorem fncPost_sailor {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    fncPost (General.uniform SailorWorld) ν sailorShared x sailorHeads = 3⁻¹ := by
  rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) x
      (Set.toFinite _).measurableSet,
    fncPostOf_of_le_one _ (fun w => by unfold sailorShared; split_ifs <;> simp) hx prob_le_one,
    countPost_sailor]
  simp [sailorShared]
  norm_num

/-- **After reading the Guide** (my port is listed first): `P(heads) = 1/2`, Neal's analogue
of Beauty being told it is Monday. -/
theorem fncPost_sailor_told {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    (ν : Measure D) [IsProbabilityMeasure ν] (x : D) (hx : ν {x} ≠ 0) :
    fncPost (General.uniform SailorWorld) ν sailorTold x sailorHeads = 2⁻¹ := by
  rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) x
      (Set.toFinite _).measurableSet,
    fncPostOf_of_le_one _ (fun w => by unfold sailorTold; split_ifs <;> simp) hx prob_le_one,
    countPost_sailor]
  simp [sailorTold]
  norm_num

end Sailor

/-! ## FNC is not a consistent probability over observations -/

instance isProbabilityMeasure_uniform {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] :
    IsProbabilityMeasure (General.uniform V) :=
  ⟨by simp [General.uniform, Measure.count_univ, ENNReal.inv_mul_cancel]⟩

/-- A strict inequality between finite sums of extended reals, from termwise `≤` and one `<`. -/
theorem sum_lt_sum_of_lt {ι : Type*} {s : Finset ι} {f g : ι → ℝ≥0∞} (hf : ∑ i ∈ s, f i ≠ ∞)
    (hle : ∀ i ∈ s, f i ≤ g i) {i : ι} (hi : i ∈ s) (hlt : f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  rw [← Finset.add_sum_erase s f hi, ← Finset.add_sum_erase s g hi]
  refine ENNReal.add_lt_add_of_lt_of_le ?_ hlt (Finset.sum_le_sum fun j hj => hle j
    (Finset.mem_of_mem_erase hj))
  exact ne_top_of_le_ne_top hf (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))

section Inconsistent

open SOA.ContentAddressed

variable {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]

/-- Beauty's FNC credence on the coarse history alone ("somebody is awake") is `1/2`: as
existential conditioning on the detail-model population. -/
theorem existPost_beauty_coarse [DecidableEq D] :
    existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) []
      ({true} ×ˢ Set.univ) = 2⁻¹ := by
  have hne : {w : Bool | (awake w).Nonempty} = Set.univ := by
    ext w; cases w <;> simp [awake]
  rw [existPost_detailPop_nil, hne, Set.inter_univ, measure_univ, div_one,
    General.uniform_singleton, Fintype.card_bool, Nat.cast_ofNat]

/-- Beauty's FNC credence after noticing her detail `x`, as existential conditioning on the
same population: `1/(3 - ν{x})`, or `0` if `ν{x} = 0`. Every value is below `1/2` unless the
detail is certain. -/
theorem existPost_beauty_detail_lt [MeasurableSingletonClass D] [DecidableEq D] (x : D)
    (hx : ν {x} ≠ 1) :
    existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) [x] ({true} ×ˢ Set.univ) <
      2⁻¹ := by
  rw [← fncPost_eq_existPost]
  by_cases h0 : ν {x} = 0
  · rw [fncPost_eq_fncPostOf _ ν (fun _ => (Set.toFinite _).measurableSet) x
      (measurableSet_singleton _), fncPostOf_bool, h0]
    simp [matchProb]
  · rw [fncPost_beauty ν x h0, ENNReal.inv_lt_inv, three_sub_eq prob_le_one]
    calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ < 1 + (1 + (1 - ν {x})) := by
        refine ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.lt_add_right
          ENNReal.one_ne_top ?_)
        exact (tsub_pos_of_lt (lt_of_le_of_ne prob_le_one hx)).ne'

/-- **FNC violates the law of total probability (Armstrong; OMN).** On one population with
detail in the world, Beauty's credence in heads on her coarse history is `1/2`
(`existPost_beauty_coarse`), but after *any* further observation `x` it is below `1/2`
(`existPost_beauty_detail_lt`). So no probability distribution `q` over her next observation
averages the updated credences back to the current one: she can predict the direction of her
update. Detail-free existential conditioning (`ContentAddressed.existPost`) has the same
defect, since this *is* `existPost`. The only escape is a detail that is certain (`ν{x} = 1`
for some `x`), i.e. no detail randomness at all. -/
theorem beauty_not_lawOfTotalProbability [MeasurableSingletonClass D] [DecidableEq D]
    [Fintype D] (hν : ∀ x, ν {x} ≠ 1) (q : D → ℝ≥0∞) (hq : ∑ x, q x = 1) :
    ∑ x, q x * existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) [x]
        ({true} ×ˢ Set.univ) ≠
      existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) [] ({true} ×ˢ Set.univ)
    := by
  rw [existPost_beauty_coarse]
  refine ne_of_lt ?_
  obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ (Finset.univ : Finset D), q x ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hq
    exact zero_ne_one hq
  have hqt : ∀ x, q x ≠ ∞ := fun x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hq ▸ Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ x))
  have hhalf : ∑ x, q x * 2⁻¹ = 2⁻¹ := by rw [← Finset.sum_mul, hq, one_mul]
  calc ∑ x, q x * existPost (detailLaw (General.uniform Bool) ν) (detailPop awake) [x]
        ({true} ×ˢ Set.univ)
      < ∑ x, q x * 2⁻¹ := by
        refine sum_lt_sum_of_lt ?_ (fun x _ => ?_) (Finset.mem_univ x₀)
          (ENNReal.mul_lt_mul_right hx₀ (hqt x₀) (existPost_beauty_detail_lt ν x₀ (hν x₀)))
        · refine ne_top_of_le_ne_top (b := ∑ x, q x * 2⁻¹) (by rw [hhalf]; simp)
            (Finset.sum_le_sum fun x _ => ?_)
          gcongr
          exact (existPost_beauty_detail_lt ν x (hν x)).le
        · gcongr
          exact (existPost_beauty_detail_lt ν x (hν x)).le
    _ = 2⁻¹ := hhalf

/-- **FNC's "probability of my next observation" sums to more than one.** The events "somebody
has detail `x`" overlap (two awakenings can see different details), so
`Σ_x P(somebody has detail x) = 3/2 - (1/2)·Σ_x ν{x}²`. -/
theorem beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D] :
    ∑ x, fncJoint (General.uniform Bool) ν awake x Set.univ + 2⁻¹ * ∑ x, ν {x} ^ 2 = 1 + 2⁻¹ := by
  have hx : ∀ x, fncJoint (General.uniform Bool) ν awake x Set.univ + 2⁻¹ * ν {x} ^ 2 =
      (1 + 2⁻¹) * ν {x} := fun x => by
    have hp : ν {x} ≤ 1 := prob_le_one
    rw [fncJoint_eq _ ν (fun _ => (Set.toFinite _).measurableSet) x MeasurableSet.univ,
      Measure.restrict_univ, lintegral_fintype, Fintype.sum_bool, General.uniform_singleton,
      General.uniform_singleton, Fintype.card_bool, card_awake_true, card_awake_false,
      matchProb_one_right hp, matchProb_eq_mul hp]
    simp only [sum_range_succ, range_one, sum_singleton, pow_zero, pow_one, Nat.cast_ofNat]
    have hs : ν {x} * (1 - ν {x}) + ν {x} ^ 2 = ν {x} := by
      rw [sq, ← mul_add, tsub_add_cancel_of_le hp, mul_one]
    calc ν {x} * 2⁻¹ + ν {x} * (1 + (1 - ν {x})) * 2⁻¹ + 2⁻¹ * ν {x} ^ 2
        = 2⁻¹ * (ν {x} + ν {x} + (ν {x} * (1 - ν {x}) + ν {x} ^ 2)) := by ring
      _ = 2⁻¹ * (ν {x} + ν {x} + ν {x}) := by rw [hs]
      _ = (1 + 2⁻¹) * ν {x} := by
        rw [show ν {x} + ν {x} + ν {x} = 3 * ν {x} by ring, ← mul_assoc]
        congr 1
        rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, mul_add, ENNReal.inv_mul_cancel two_ne_zero
          ENNReal.ofNat_ne_top, mul_one]
  have hsum : ∑ x, ν {x} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hx x,
    ← Finset.mul_sum, hsum, mul_one]

/-- Unless the detail is certain, those "probabilities" of Beauty's next observation sum to
strictly more than one. -/
theorem one_lt_beauty_predictive_mass [MeasurableSingletonClass D] [Fintype D] (hν : ∀ x, ν {x} ≠ 1) :
    1 < ∑ x, fncJoint (General.uniform Bool) ν awake x Set.univ := by
  have hsum : ∑ x, ν {x} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  obtain ⟨x₀, -, hx₀⟩ : ∃ x ∈ (Finset.univ : Finset D), ν {x} ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero h] at hsum
    exact zero_ne_one hsum
  have hsq : ∑ x, ν {x} ^ 2 < 1 := by
    rw [← hsum]
    have hle : ∀ x, ν {x} ^ 2 ≤ ν {x} := fun x => by
      calc ν {x} ^ 2 = ν {x} * ν {x} := sq _
        _ ≤ ν {x} * 1 := by gcongr; exact prob_le_one
        _ = ν {x} := mul_one _
    refine sum_lt_sum_of_lt ?_ (fun x _ => hle x) (Finset.mem_univ x₀) ?_
    · exact ne_top_of_le_ne_top (b := ∑ x, ν {x}) (by rw [hsum]; simp)
        (Finset.sum_le_sum fun x _ => hle x)
    · calc ν {x₀} ^ 2 = ν {x₀} * ν {x₀} := sq _
        _ < ν {x₀} * 1 := ENNReal.mul_lt_mul_right hx₀ (measure_ne_top _ _)
            (lt_of_le_of_ne prob_le_one (hν x₀))
        _ = ν {x₀} := mul_one _
  by_contra hle
  push Not at hle
  have := beauty_predictive_mass ν
  have hlt : ∑ x, fncJoint (General.uniform Bool) ν awake x Set.univ + 2⁻¹ * ∑ x, ν {x} ^ 2 <
      1 + 2⁻¹ := by
    refine ENNReal.add_lt_add_of_le_of_lt ?_ hle ?_
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    calc 2⁻¹ * ∑ x, ν {x} ^ 2 < 2⁻¹ * 1 :=
          ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hsq
      _ = 2⁻¹ := mul_one _
  exact absurd this hlt.ne

/-- Non-vacuity of the hypothesis `∀ x, ν{x} ≠ 1`: a fair binary detail (a fly crawling up or
down) satisfies it, so `beauty_not_lawOfTotalProbability` and
`one_lt_beauty_predictive_mass` apply to it. -/
theorem uniform_bool_singleton_ne_one (x : Bool) : General.uniform Bool {x} ≠ 1 := by
  rw [General.uniform_singleton, Fintype.card_bool, Nat.cast_ofNat]
  exact fun h => absurd (ENNReal.inv_eq_one.mp h) (by norm_num)

example : 1 < ∑ x, fncJoint (General.uniform Bool) (General.uniform Bool) awake x Set.univ :=
  one_lt_beauty_predictive_mass _ uniform_bool_singleton_ne_one

end Inconsistent

end SOA.FNC
