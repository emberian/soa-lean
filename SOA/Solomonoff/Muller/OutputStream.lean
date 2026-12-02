import SOA.Solomonoff.Muller.AlmostSure
import SOA.Solomonoff.Muller.Persistence

set_option autoImplicit false

/-!
# Output streams of monotone machines and their laws (Müller 2020, §4–5)

A machine `T` whose semimeasure `M T` is a measure (`IsBitMeasure fun x => (M T x).toReal`)
almost surely writes an infinite output stream `T.outSeq ω` on a fair-coin tape `ω`, and the law
`T.law` of that stream is the probability measure on sequences with cylinder function `M T`
(`prefixMass_law`). These machine-generated measures play the role of the computable measures `μ`
of Müller, *Law without law* (Quantum 4, 301 (2020)); `isBitMeasure_M_copy` (fair coin flips) and
`testMachine` are instances. His Lemma 4.3 and Theorems 4.4, 5.2 are proved on top of this in
`SOA.Solomonoff.Muller.Emergence`.

## Main definitions

* `MonoMachine.outSeq T ω`: the output stream of `T` on the tape `ω`.
* `MonoMachine.OutputsForever T ω`: the output of `T` on `ω` grows without bound.
* `MonoMachine.law T`: the distribution of the output stream.

## Main results

* `ae_outputsForever`, `prefixMass_law`: a measure-computing machine writes forever almost
  surely, and its law has cylinder function `M T`.
* `isBitMeasure_of_outputsForever`: Müller's Assumption 5.1 (the locator always yields a growing
  observer state) implies that the third-person process computes a measure.
* `Simulates.exists_tapeMeasure_ge_of_ae_law`: if `U` simulates `T` after `w`, every event that is
  almost sure for `T.law` happens to the output stream of `U` on fair coins with probability at
  least `2^{-|w|}`, on tapes where `U` writes forever.
* `law_copyMachine`: the law of the copying machine is the fair-coin measure.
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
  have hA : MeasurableSet (⋃ x ∈ words Bool n, Produces T x) :=
    Finset.measurableSet_biUnion _ fun x _ => measurableSet_produces T x
  have hd : (words Bool n : Set (List Bool)).PairwiseDisjoint (Produces T) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun ω h₁ h₂ => hxy (Produces.eq_of_length_eq h₁ h₂ ?_)
    rw [mem_words.1 hx, mem_words.1 hy]
  have h1 : tapeMeasure (⋃ x ∈ words Bool n, Produces T x) = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def,
      measureReal_biUnion_finset hd fun x _ => measurableSet_produces T x]
    exact (isSeqMeasure_iff_isBitMeasure.2 hT).sum_words n
  have h0 : tapeMeasure (⋃ x ∈ words Bool n, Produces T x)ᶜ = 0 := by
    rw [measure_compl hA (measure_ne_top _ _), h1, measure_univ, tsub_self]
  filter_upwards [compl_mem_ae_iff.2 h0] with ω hω
  rw [compl_compl] at hω
  obtain ⟨x, hx, m, hm⟩ := Set.mem_iUnion₂.1 hω
  exact ⟨m, (mem_words.1 hx).symm.le.trans hm.length_le⟩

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

/-- If `U` simulates `T` after `w`, then `M U` dominates `M T` with constant `2^{-|w|}`, as
real numbers. -/
theorem Simulates.toReal_dominates {w : List Bool} (hs : Simulates U T w) (x : List Bool) :
    (2⁻¹ : ℝ) ^ w.length * (M T x).toReal ≤ (M U x).toReal := by
  have := ENNReal.toReal_mono (M_ne_top U x) (hs.dominates x)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this

/-! ### Simulation transfers almost-sure events -/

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

/-- **Simulation transfers almost-sure events to the fair-coin tape.** Let `U` simulate after
the program `w` a machine `T` that computes a measure. Every property `p` of sequences that holds
`T.law`-almost surely holds, with probability at least `2^{-|w|}` on a fair-coin tape, of the
infinite output stream of `U`. This is the tape-measure form of Müller's Theorem 4.4 (with `p` a
merging statement, `SOA.Solomonoff.Muller.Emergence`). -/
theorem Simulates.exists_tapeMeasure_ge_of_ae_law {w : List Bool} (hs : Simulates U T w)
    (hT : IsBitMeasure fun x => (M T x).toReal) {p : Tape → Prop} (hp : ∀ᵐ z ∂T.law, p z) :
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ w.length ≤ tapeMeasure S ∧
      ∀ ω ∈ S, U.OutputsForever ω ∧ p (U.outSeq ω) := by
  have hae : ∀ᵐ ω ∂tapeMeasure, T.OutputsForever ω ∧ p (T.outSeq ω) :=
    (ae_outputsForever hT).and (ae_of_ae_map (measurable_outSeq T).aemeasurable hp)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨Tape.prepend w '' Nᶜ, ?_, ?_, ?_⟩
  · rw [Tape.image_prepend]
    exact (measurableSet_take_eq _ _).inter (measurable_shift _ hNm.compl)
  · rw [tapeMeasure_image_prepend w hNm.compl, measure_compl hNm (measure_ne_top _ _), hN0,
      measure_univ, tsub_zero, mul_one]
  · rintro _ ⟨ω, hω, rfl⟩
    have hg : T.OutputsForever ω ∧ p (T.outSeq ω) := not_not.1 fun h => hω (hN h)
    obtain ⟨h₁, h₂⟩ := hs.outSeq_prepend hg.1
    exact ⟨h₁, h₂ ▸ hg.2⟩

/-! ### An instance: fair coin flips -/

theorem outSeq_copyMachine (ω : Tape) : copyMachine.outSeq ω = ω := by
  funext i
  have h : ω ∈ Produces copyMachine (ω.take (i + 1)) := ⟨i + 1, List.prefix_rfl⟩
  rw [outSeq_eq_getElem h (by simp), Tape.getElem_take]

theorem law_copyMachine : copyMachine.law = tapeMeasure := by
  rw [MonoMachine.law, funext outSeq_copyMachine]
  exact Measure.map_id

/-- For any monotone machine `T : MonoMachine Bool`, the infinite-output event
`{ω | T.OutputsForever ω}` equals `⋂ m, ⋃ x ∈ words Bool m, Produces T x` and is measurable. -/
theorem measurableSet_outputsForever (T : MonoMachine Bool) :
    MeasurableSet {ω : Tape | T.OutputsForever ω} := by
  have heq : {ω : Tape | T.OutputsForever ω} =
      ⋂ m : ℕ, ⋃ x ∈ words Bool m, Produces T x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro h m
      obtain ⟨x, hxl, hx⟩ := h.exists_mem_produces m
      exact ⟨x, mem_words.2 hxl, hx⟩
    · intro h m
      obtain ⟨x, hx, k, hk⟩ := h m
      exact ⟨k, (mem_words.1 hx).symm.le.trans hk.length_le⟩
  rw [heq]
  exact MeasurableSet.iInter fun m =>
    Finset.measurableSet_biUnion _ fun x _ => measurableSet_produces T x

theorem outSeq_eq_of_forall_run_take {T₁ T₂ : MonoMachine Bool} {ω : Tape}
    (hrun : ∀ n, T₁.run (ω.take n) = T₂.run (ω.take n)) :
    T₁.outSeq ω = T₂.outSeq ω := by
  funext k
  unfold MonoMachine.outSeq
  have hex : (∃ n, k < (T₁.run (ω.take n)).length) ↔ (∃ n, k < (T₂.run (ω.take n)).length) :=
    exists_congr fun n => by rw [hrun n]
  split_ifs with h₁ h₂ h₂
  · have hfind : Nat.find h₁ = Nat.find h₂ := by
      refine le_antisymm (Nat.find_min' h₁ ?_) (Nat.find_min' h₂ ?_)
      · rw [hrun]; exact Nat.find_spec h₂
      · rw [← hrun]; exact Nat.find_spec h₁
    have hp₁ := Nat.find_spec h₁
    change (T₁.run (ω.take (Nat.find h₁)))[k]'hp₁ = _
    revert hp₁
    rw [hfind, hrun]
    intro _
    rfl
  · exact absurd (hex.1 h₁) h₂
  · exact absurd (hex.2 h₂) h₁
  · rfl

end SOA.Solomonoff
