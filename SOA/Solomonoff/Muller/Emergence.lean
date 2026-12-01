import SOA.Solomonoff.Muller.AlmostSure
import SOA.Solomonoff.Muller.Persistence

/-!
# Solomonoff induction along output streams; emergence of objective reality (Müller 2020, §4–5)

Müller, *Law without law* (Quantum 4, 301 (2020)): Lemma 4.3 (Solomonoff induction),
Theorem 4.4 (asymptotic computability of statistics), Assumption 5.1 and Theorem 5.2 (emergence
of objective reality).

A machine `T` whose semimeasure `M T` is a measure (`IsBitMeasure fun x => (M T x).toReal`)
almost surely writes an infinite output stream `T.outSeq ω` on a fair-coin tape `ω`, and the law
`T.law` of that stream is the probability measure on sequences with cylinder function `M T`
(`prefixMass_law`). These machine-generated measures play the role of Müller's computable
measures `μ`; `isBitMeasure_M_copy` (fair coin flips) and `testMachine` are instances.

## Main definitions

* `MonoMachine.outSeq T ω`: the output stream of `T` on the tape `ω`.
* `MonoMachine.OutputsForever T ω`: the output of `T` on `ω` grows without bound.
* `MonoMachine.law T`: the distribution of the output stream.
* `PredictsAlong ν μ z`: the one-step predictions of `ν` and `μ` merge along the sequence `z`.

## Main results

* `ae_law_predictsAlong`, `ae_law_tendsto_sum_condBit`: Lemma 4.3 for any semimeasure dominating
  `M T`; `Universal.ae_law_predictsAlong_M`, `Universal.ae_law_predictsAlong_algPrior`: for
  `M U` and for the algorithmic prior of a universal `U`.
* `Simulates.exists_measurableSet_predictsAlong`, `Universal.exists_measure_predictsAlong_ge`:
  the analogue of Theorem 4.4 for the fair-coin measure: with probability at least `2^{-K}`,
  where `K` is the length of a program making `U` emulate `T`, the universal machine `U` writes
  an infinite stream along which its own predictions converge to those of `M T`.
* `isBitMeasure_of_outputsForever`: Assumption 5.1 (the locator always yields a growing observer
  state) implies that the third-person process computes a measure.
* `emergence_of_objective_reality`: Theorem 5.2.
* `Universal.ae_tendsto_cond_copy`: an instance: on almost every fair-coin sequence, a universal
  `M` comes to predict each next bit with probability `1/2`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Output streams -/

/-- Outputs of the same length produced on one tape are equal. -/
theorem Produces.eq_of_length_eq {α : Type} [Primcodable α] {U : MonoMachine α} {x y : List α}
    {ω : Tape} (hx : ω ∈ Produces U x) (hy : ω ∈ Produces U y) (hl : x.length = y.length) :
    x = y := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  have hn' := hn.trans (U.run_take_prefix ω (le_max_left n m))
  have hm' := hm.trans (U.run_take_prefix ω (le_max_right n m))
  exact (List.prefix_of_prefix_length_le hn' hm' hl.le).eq_of_length hl

open Classical in
/-- The output stream of `T` on the tape `ω`: its `i`-th bit is the `i`-th bit that `T` ever
writes (and `false` if `T` writes at most `i` bits; see `MonoMachine.OutputsForever`). -/
noncomputable def MonoMachine.outSeq (T : MonoMachine Bool) (ω : Tape) : Tape := fun i =>
  if h : ∃ n, i < (T.run (ω.take n)).length then
    (T.run (ω.take (Nat.find h)))[i]'(Nat.find_spec h)
  else false

/-- The output of `T` on `ω` grows without bound. -/
def MonoMachine.OutputsForever (T : MonoMachine Bool) (ω : Tape) : Prop :=
  ∀ n, ∃ m, n ≤ (T.run (ω.take m)).length

variable {T U : MonoMachine Bool} {ω : Tape} {x : List Bool}

theorem outSeq_eq_getElem (h : ω ∈ Produces T x) {i : ℕ} (hi : i < x.length) :
    T.outSeq ω i = x[i] := by
  obtain ⟨n, hn⟩ := h
  have hin : i < (T.run (ω.take n)).length := hi.trans_le hn.length_le
  have hex : ∃ n, i < (T.run (ω.take n)).length := ⟨n, hin⟩
  have hp := T.run_take_prefix ω (Nat.find_min' hex hin)
  simp only [MonoMachine.outSeq, dite_eq_left hex]
  exact (hp.getElem _).trans (hn.getElem hi).symm

/-- Whatever `T` produces is a prefix of its output stream. -/
theorem take_outSeq_of_mem_produces (h : ω ∈ Produces T x) : (T.outSeq ω).take x.length = x :=
  Tape.take_eq_iff.2 ⟨rfl, fun _ hi => outSeq_eq_getElem h hi⟩

theorem exists_mem_produces_of_le {n m : ℕ} (h : n ≤ (T.run (ω.take m)).length) :
    ∃ x, x.length = n ∧ ω ∈ Produces T x :=
  ⟨(T.run (ω.take m)).take n, by simpa using h, m, List.take_prefix _ _⟩

theorem MonoMachine.OutputsForever.exists_mem_produces (h : T.OutputsForever ω) (n : ℕ) :
    ∃ x, x.length = n ∧ ω ∈ Produces T x :=
  let ⟨_, hm⟩ := h n
  exists_mem_produces_of_le hm

/-- Conversely, a prefix of the output stream is produced, once the output is long enough. -/
theorem mem_produces_of_take_outSeq {m : ℕ} (hm : x.length ≤ (T.run (ω.take m)).length)
    (h : (T.outSeq ω).take x.length = x) : ω ∈ Produces T x := by
  obtain ⟨y, hyl, hy⟩ := exists_mem_produces_of_le hm
  have := take_outSeq_of_mem_produces hy
  rw [hyl, h] at this
  rwa [this]

theorem measurable_outSeq (T : MonoMachine Bool) : Measurable T.outSeq := by
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have : (fun ω => T.outSeq ω i) ⁻¹' {true} =
      ⋃ x ∈ {x : List Bool | ∃ h : i < x.length, x[i] = true}, Produces T x := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · intro h
      by_cases hex : ∃ n, i < (T.run (ω.take n)).length
      · obtain ⟨m, hm⟩ := hex
        obtain ⟨x, hxl, hx⟩ := exists_mem_produces_of_le (n := i + 1) hm
        have hi : i < x.length := by omega
        exact ⟨x, ⟨hi, (outSeq_eq_getElem hx hi).symm.trans h⟩, hx⟩
      · simp [MonoMachine.outSeq, hex] at h
    · rintro ⟨x, ⟨hi, hxi⟩, hx⟩
      exact (outSeq_eq_getElem hx hi).trans hxi
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => measurableSet_produces T x

/-- The distribution of the output stream of `T` on a fair-coin tape. -/
noncomputable def MonoMachine.law (T : MonoMachine Bool) : Measure Tape :=
  tapeMeasure.map T.outSeq

instance (T : MonoMachine Bool) : IsProbabilityMeasure T.law := by
  unfold MonoMachine.law
  infer_instance

/-! ### Machines that compute measures -/

/-- If `M T` is a measure, then `T` almost surely writes an infinite stream. -/
theorem ae_outputsForever (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ ω ∂tapeMeasure, T.OutputsForever ω := by
  refine ae_all_iff.2 fun n => ?_
  have hA : MeasurableSet (⋃ x ∈ wordsOfLength n, Produces T x) :=
    Finset.measurableSet_biUnion _ fun x _ => measurableSet_produces T x
  have hd : (wordsOfLength n : Set (List Bool)).PairwiseDisjoint (Produces T) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun ω h₁ h₂ => hxy (Produces.eq_of_length_eq h₁ h₂ ?_)
    rw [mem_wordsOfLength.1 hx, mem_wordsOfLength.1 hy]
  have h1 : tapeMeasure (⋃ x ∈ wordsOfLength n, Produces T x) = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def,
      measureReal_biUnion_finset hd fun x _ => measurableSet_produces T x]
    exact sum_wordsOfLength_measure hT n
  have h0 : tapeMeasure (⋃ x ∈ wordsOfLength n, Produces T x)ᶜ = 0 := by
    rw [measure_compl hA (measure_ne_top _ _), h1, measure_univ, tsub_self]
  filter_upwards [compl_mem_ae_iff.2 h0] with ω hω
  rw [compl_compl] at hω
  obtain ⟨x, hx, m, hm⟩ := Set.mem_iUnion₂.1 hω
  exact ⟨m, (mem_wordsOfLength.1 hx).symm.le.trans hm.length_le⟩

/-- The law of the output stream of a measure-computing machine has cylinder function `M T`. -/
theorem prefixMass_law (hT : IsBitMeasure fun x => (M T x).toReal) (x : List Bool) :
    prefixMass T.law x = (M T x).toReal := by
  rw [prefixMass, measureReal_def, MonoMachine.law,
    Measure.map_apply (measurable_outSeq T) (measurableSet_take_eq _ _), M]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_outputsForever hT] with ω hω
  obtain ⟨m, hm⟩ := hω x.length
  exact ⟨mem_produces_of_take_outSeq hm, take_outSeq_of_mem_produces⟩

/-- A machine whose output grows without bound on *every* tape computes a measure. This is the
sure form of the requirement in Müller's Assumption 5.1 that the locator function "always yields
valid sequences of observer states". -/
theorem isBitMeasure_of_outputsForever (h : ∀ ω, T.OutputsForever ω) :
    IsBitMeasure fun x => (M T x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil := by simp
  additive x := by
    have hunion : Produces T x = Produces T (x ++ [false]) ∪ Produces T (x ++ [true]) := by
      refine Set.Subset.antisymm (fun ω hω => ?_)
        (Set.union_subset (Produces.mono (List.prefix_append _ _))
          (Produces.mono (List.prefix_append _ _)))
      obtain ⟨y, hyl, hy⟩ := (h ω).exists_mem_produces (x.length + 1)
      have hne : y ≠ [] := by
        rintro rfl
        simp at hyl
      have hx : x = y.dropLast :=
        Produces.eq_of_length_eq hω (Produces.mono (List.dropLast_prefix y) hy) (by simp [hyl])
      rw [← List.dropLast_append_getLast hne, ← hx] at hy
      rcases hb : y.getLast hne with _ | _
      · exact Or.inl (hb ▸ hy)
      · exact Or.inr (hb ▸ hy)
    have hadd : M T x = M T (x ++ [false]) + M T (x ++ [true]) := by
      rw [M, hunion, measure_union (Produces.disjoint_singleton T x (by decide))
        (measurableSet_produces T _)]
      rfl
    rw [hadd, ENNReal.toReal_add (M_ne_top T _) (M_ne_top T _)]

/-! ### Solomonoff induction along the output stream (Lemma 4.3) -/

/-- The one-step predictions of `ν` and `μ` merge along the sequence `z`: for each bit `b`,
`ν(b | z₁…zₙ) - μ(b | z₁…zₙ) → 0`. As in Müller's Lemma 4.3, neither side need converge. -/
def PredictsAlong (ν μ : List Bool → ℝ) (z : Tape) : Prop :=
  ∀ b, Tendsto (fun n => condBit ν (z.take n) b - condBit μ (z.take n) b) atTop (𝓝 0)

section Law

variable {ν : List Bool → ℝ} (hT : IsBitMeasure fun x => (M T x).toReal)
  (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c) (hdom : ∀ x, c * (M T x).toReal ≤ ν x)
include hT hν hc hdom

/-- **Solomonoff induction** (Müller, Lemma 4.3), general form. If the semimeasure `ν` dominates
the measure `M T`, then along almost every output stream of `T` the predictions of `ν` merge
with the true conditional probabilities. -/
theorem ae_law_predictsAlong :
    ∀ᵐ z ∂T.law, PredictsAlong ν (fun x => (M T x).toReal) z := by
  have hdom' : ∀ x, c * prefixMass T.law x ≤ ν x := fun x => by
    rw [prefixMass_law hT]
    exact hdom x
  have e : prefixMass T.law = fun x => (M T x).toReal := funext (prefixMass_law hT)
  filter_upwards [ae_tendsto_condBit_sub hν hc hdom' false,
    ae_tendsto_condBit_sub hν hc hdom' true] with z h₀ h₁ b
  rw [e] at h₀ h₁
  cases b
  · exact h₀
  · exact h₁

/-- **Asymptotic normalisation** (Müller, Lemma 4.3): along almost every output stream of `T`, a
dominating semimeasure asymptotically loses no mass in its one-step predictions. -/
theorem ae_law_tendsto_sum_condBit :
    ∀ᵐ z ∂T.law, Tendsto (fun n => condBit ν (z.take n) false + condBit ν (z.take n) true)
      atTop (𝓝 1) :=
  ae_tendsto_sum_condBit hν hc fun x => by
    rw [prefixMass_law hT]
    exact hdom x

end Law

/-- If `U` simulates `T` after `w`, then `M U` dominates `M T` with constant `2^{-|w|}`, as
real numbers. -/
theorem Simulates.toReal_dominates {w : List Bool} (hs : Simulates U T w) (x : List Bool) :
    (2⁻¹ : ℝ) ^ w.length * (M T x).toReal ≤ (M U x).toReal := by
  have := ENNReal.toReal_mono (M_ne_top U x) (hs.dominates x)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this

/-- Solomonoff induction for a universal `M`: its predictions merge with those of every
machine-computed measure, along almost every stream of that measure. -/
theorem Universal.ae_law_predictsAlong_M (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, PredictsAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z := by
  obtain ⟨w, hw⟩ := hU T
  exact ae_law_predictsAlong hT (isBitSemimeasure_M U) (c := 2⁻¹ ^ w.length) (by positivity)
    hw.toReal_dominates

/-- Asymptotic normalisation for a universal `M`. -/
theorem Universal.ae_law_tendsto_sum_condBit_M (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law, Tendsto (fun n => condBit (fun x => (M U x).toReal) (z.take n) false +
      condBit (fun x => (M U x).toReal) (z.take n) true) atTop (𝓝 1) := by
  obtain ⟨w, hw⟩ := hU T
  exact ae_law_tendsto_sum_condBit hT (isBitSemimeasure_M U) (c := 2⁻¹ ^ w.length)
    (by positivity) hw.toReal_dominates

/-- Solomonoff induction for the algorithmic prior `P` (the Solomonoff normalisation of a
universal `M`): the transition probabilities `P(b | z₁…zₙ)` merge with those of every
machine-computed measure, along almost every stream of that measure. -/
theorem Universal.ae_law_predictsAlong_algPrior (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∀ᵐ z ∂T.law,
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z := by
  obtain ⟨w, hw⟩ := hU T
  exact ae_law_predictsAlong hT (isBitSemimeasure_algPrior U) (c := 2⁻¹ ^ w.length)
    (by positivity) fun x => (hw.toReal_dominates x).trans (toReal_M_le_algPrior U x)

/-! ### Asymptotic computability of statistics (Theorem 4.4, for the fair-coin measure) -/

/-- If `U` simulates `T` after `w`, then on a tape `w ++ ω` on which `T` writes forever, `U`
writes forever, and writes the same stream. -/
theorem Simulates.outSeq_prepend {w : List Bool} (hs : Simulates U T w)
    (hω : T.OutputsForever ω) :
    U.OutputsForever (Tape.prepend w ω) ∧ U.outSeq (Tape.prepend w ω) = T.outSeq ω := by
  have key : ∀ x, ω ∈ Produces T x → Tape.prepend w ω ∈ Produces U x := fun x hx =>
    (hs ω x).2 hx
  constructor
  · intro n
    obtain ⟨x, hxl, hx⟩ := hω.exists_mem_produces n
    obtain ⟨m, hm⟩ := key x hx
    exact ⟨m, hxl.symm.le.trans hm.length_le⟩
  · funext i
    obtain ⟨x, hxl, hx⟩ := hω.exists_mem_produces (i + 1)
    have hi : i < x.length := by omega
    rw [outSeq_eq_getElem (key x hx) hi, outSeq_eq_getElem hx hi]

/-- **Asymptotic computability of statistics** (the analogue of Müller's Theorem 4.4 for the
fair-coin input measure). Let `U` simulate after the program `w` a machine `T` that computes a
measure, and let `ν` be a semimeasure dominating `M U`. Then there is an event of probability at
least `2^{-|w|}` on which `U` writes an infinite stream along which the predictions of `ν` merge
with those of the simple law `M T`. -/
theorem Simulates.exists_measurableSet_predictsAlong {w : List Bool} (hs : Simulates U T w)
    (hT : IsBitMeasure fun x => (M T x).toReal) {ν : List Bool → ℝ} (hν : IsBitSemimeasure ν)
    (hM : ∀ x, (M U x).toReal ≤ ν x) :
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ w.length ≤ tapeMeasure S ∧
      ∀ ω ∈ S, U.OutputsForever ω ∧
        PredictsAlong ν (fun x => (M T x).toReal) (U.outSeq ω) := by
  have hae : ∀ᵐ ω ∂tapeMeasure, T.OutputsForever ω ∧
      PredictsAlong ν (fun x => (M T x).toReal) (T.outSeq ω) :=
    (ae_outputsForever hT).and (ae_of_ae_map (measurable_outSeq T).aemeasurable
      (ae_law_predictsAlong hT hν (c := 2⁻¹ ^ w.length) (by positivity)
        fun x => (hs.toReal_dominates x).trans (hM x)))
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨Tape.prepend w '' Nᶜ, ?_, ?_, ?_⟩
  · rw [Tape.image_prepend]
    exact (measurableSet_take_eq _ _).inter (measurable_shift _ hNm.compl)
  · rw [tapeMeasure_image_prepend w hNm.compl, measure_compl hNm (measure_ne_top _ _), hN0,
      measure_univ, tsub_zero, mul_one]
  · rintro _ ⟨ω, hω, rfl⟩
    have hg : T.OutputsForever ω ∧ PredictsAlong ν (fun x => (M T x).toReal) (T.outSeq ω) :=
      not_not.1 fun h => hω (hN h)
    obtain ⟨h₁, h₂⟩ := hs.outSeq_prepend hg.1
    exact ⟨h₁, h₂ ▸ hg.2⟩

/-- Theorem 4.4 for a universal machine, as a lower bound on the probability of the event that
`U` writes forever and the algorithmic prior's transition probabilities converge to those of
`M T`. The constant `K` is the length of a program making `U` emulate `T`. -/
theorem Universal.exists_measure_predictsAlong_ge (hU : Universal U)
    (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∃ K : ℕ, 2⁻¹ ^ K ≤ tapeMeasure {ω | U.OutputsForever ω ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) (U.outSeq ω) ∧
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) (U.outSeq ω)} := by
  obtain ⟨w, hw⟩ := hU T
  have hae : ∀ᵐ ω ∂tapeMeasure, T.OutputsForever ω ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) (T.outSeq ω) ∧
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) (T.outSeq ω) :=
    (ae_outputsForever hT).and
      ((ae_of_ae_map (measurable_outSeq T).aemeasurable (hU.ae_law_predictsAlong_M hT)).and
        (ae_of_ae_map (measurable_outSeq T).aemeasurable (hU.ae_law_predictsAlong_algPrior hT)))
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨w.length, le_trans ?_ (measure_mono (s := Tape.prepend w '' Nᶜ) ?_)⟩
  · rw [tapeMeasure_image_prepend w hNm.compl, measure_compl hNm (measure_ne_top _ _), hN0,
      measure_univ, tsub_zero, mul_one]
  · rintro _ ⟨ω, hω, rfl⟩
    have hg := not_not.1 fun h => hω (hN h)
    obtain ⟨h₁, h₂⟩ := hw.outSeq_prepend hg.1
    exact ⟨h₁, h₂ ▸ hg.2.1, h₂ ▸ hg.2.2⟩

/-! ### Emergence of objective reality (Theorem 5.2) -/

/-- **Emergence of objective reality** (Müller, Theorem 5.2). Assumption 5.1 is made precise as
follows. Bob's third-person description, the computational process of Alice's world followed by
the locator function `f_B`, is a monotone machine `B` driven by fair coin flips whose output
(Bob's observer state) keeps growing: `M B` is a measure, which holds in particular if the
output grows on every tape (`isBitMeasure_of_outputsForever`). `P₃ʳᵈ` is `M B`, the law of
Bob's stream is `B.law`, and `P₁ˢᵗ` is the algorithmic prior `algPrior U` of a universal `U`.

Then with `P₃ʳᵈ`-probability one, `P₁ˢᵗ(b | z₁…zₙ) - P₃ʳᵈ(b | z₁…zₙ) → 0` for both bits `b`;
and the same holds for the unnormalised `M U` in place of the algorithmic prior. -/
theorem emergence_of_objective_reality {B : MonoMachine Bool} (hU : Universal U)
    (hB : IsBitMeasure fun x => (M B x).toReal) :
    ∀ᵐ z ∂B.law,
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M B x).toReal) z ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => (M B x).toReal) z :=
  (hU.ae_law_predictsAlong_algPrior hB).and (hU.ae_law_predictsAlong_M hB)

/-! ### An instance: fair coin flips -/

theorem outSeq_copyMachine (ω : Tape) : copyMachine.outSeq ω = ω := by
  funext i
  have h : ω ∈ Produces copyMachine (ω.take (i + 1)) := ⟨i + 1, List.prefix_rfl⟩
  rw [outSeq_eq_getElem h (by simp), Tape.getElem_take]

theorem law_copyMachine : copyMachine.law = tapeMeasure := by
  rw [MonoMachine.law, funext outSeq_copyMachine]
  exact Measure.map_id

theorem condBit_copyMachine (x : List Bool) (b : Bool) :
    condBit (fun x => (M copyMachine x).toReal) x b = 1 / 2 := by
  simp only [condBit, M_copyMachine, List.length_append, List.length_singleton, pow_succ,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  field_simp

theorem condBit_toReal_M (U : MonoMachine Bool) (x : List Bool) (b : Bool) :
    condBit (fun x => (M U x).toReal) x b = (cond U x [b]).toReal := by
  rw [condBit, cond, ENNReal.toReal_div]

/-- A universal `M` learns the fair coin: on almost every sequence of fair coin flips, its
predicted probability for each value of the next bit tends to `1/2`. -/
theorem Universal.ae_tendsto_cond_copy (hU : Universal U) :
    ∀ᵐ ω ∂tapeMeasure, ∀ b,
      Tendsto (fun n => (cond U (ω.take n) [b]).toReal) atTop (𝓝 (1 / 2)) := by
  have h := hU.ae_law_predictsAlong_M isBitMeasure_M_copy
  rw [law_copyMachine] at h
  filter_upwards [h] with ω hω b
  have := (hω b).add_const (1 / 2)
  simpa only [condBit_copyMachine, condBit_toReal_M, sub_add_cancel, zero_add] using this

/-- Theorem 4.4 is not vacuous: a universal machine fed fair coins has positive probability of
writing an infinite stream along which its own predictions tend to those of a fair coin. -/
example : ∃ K : ℕ, 2⁻¹ ^ K ≤ tapeMeasure {ω | (universalMachine Bool).OutputsForever ω ∧
    ∀ b, Tendsto (fun n => (cond (universalMachine Bool)
      (((universalMachine Bool).outSeq ω).take n) [b]).toReal) atTop (𝓝 (1 / 2))} := by
  obtain ⟨K, hK⟩ :=
    (universalMachine_universal Bool).exists_measure_predictsAlong_ge isBitMeasure_M_copy
  refine ⟨K, hK.trans (measure_mono fun ω hω => ⟨hω.1, fun b => ?_⟩)⟩
  have := (hω.2.1 b).add_const (1 / 2)
  simpa only [condBit_copyMachine, condBit_toReal_M, sub_add_cancel, zero_add] using this

end SOA.Solomonoff
