import SOA.Solomonoff.KmStandard
import SOA.Solomonoff.Muller.SeqMeasure

/-!
# Martin-Löf tests and Martin-Löf randomness

A *Martin-Löf test* for a measure `μ` on infinite binary sequences is a uniformly enumerable
sequence of open sets `U₀, U₁, …` with `μ Uₙ ≤ 2⁻ⁿ`. A sequence *fails* the test if it lies in
every `Uₙ`, and is *Martin-Löf random* for `μ` if it fails no test (Martin-Löf 1966).

An effectively open set is given by an enumerable set `A` of words: it is the union
`cover A` of the cylinders of the words in `A`. Uniformity is the enumerability of the set of
pairs `(n, σ)` with `σ ∈ Sₙ`.

## Main definitions

* `cover A`: the open set of the tapes that begin with a word of `A`.
* `minimalWords P`: the words satisfying `P` none of whose proper prefixes do. They form a
  prefix-free set with the same cover (`isPrefixFree_minimalWords`, `cover_minimalWords`).
* `MLTest μ`, `MLTest.failSet`, `IsMLRandom μ ω`.
* `reStage`: a primitive recursive, monotone stage approximation of an enumerable predicate.
* `MLTest.hit`: a decidable (primitive recursive) family of words with the same covers as the
  test, so that every test is, up to its covers, given by a decidable prefix-free family
  `MLTest.minHit` (`MLTest.cover_minHit`).

## Main results

* `measure_cover_of_isPrefixFree`: `μ (cover A) = ∑' σ : A, μ (cyl σ)` for prefix-free `A`.
* `MLTest.measure_failSet`: the sequences failing a test form a null set.
* `not_isMLRandom_of_measure_cyl_eq_zero`: a sequence with a `μ`-null cylinder is not random.
* `not_isMLRandom_const`: the constant sequences are not random for the fair coin (a negative
  test of the definition).

## References

* A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, AMS (2017), §3.3 "Effectively null sets" and §3.4
  "Properties of Martin-Löf randomness".
* L. Bienvenu, P. Gács, M. Hoyrup, C. Rojas, A. Shen, *Algorithmic tests and randomness with
  respect to a class of measures*, arXiv:1103.1529 (2011), §2.
* P. Gács, *Lecture notes on descriptional complexity and randomness*, arXiv:2105.04704 (2021),
  §2.1.
* P. Martin-Löf, *The definition of random sequences*, Information and Control 9 (1966),
  602–619, is the original source. It was not consulted; the definition is taken from the
  sources above.

## Fidelity

* **Source.** Shen–Uspensky–Vereshchagin, §3.3: "A set `A ⊂ Ω` is called an effectively null set
  (with respect to a given measure) if there exists a computable function `x(·,·)` whose first
  argument is a positive rational number, its second argument is a natural number and values are
  binary strings, such that (1) `A ⊂ Ω_{x(ε,0)} ∪ Ω_{x(ε,1)} ∪ …`, (2)
  `p(x(ε,0)) + p(x(ε,1)) + … ≤ ε` for any rational `ε > 0`", `x` possibly partial; a sequence is
  Martin-Löf random if it lies in no effectively null set.
* **Here.** `ε` ranges over `2⁻ⁿ`; the family of level `n` is an enumerable set of words (the
  range of a partial computable function, uniformly in `n`); and the bound is on the measure of
  the *union* of the cylinders rather than on the sum of their measures. The last is the usual
  variant (Σ⁰₁ classes of measure at most `2⁻ⁿ`; the book's exercises 68 and 69 state the
  equivalence of both changes) and defines the same random sequences: a sum
  bound implies the union bound, and `MLTest.cover_minHit` replaces any family by a disjoint
  (prefix-free, even decidable) one with the same union, for which the two coincide
  (`MLTest.tsum_measure_minHit_le`). This is the book's Lemma 2 of §5.6 ("Every enumerable set
  of strings can be transformed into an enumerable set of incompatible strings with the same
  union"), in a form that needs no splitting of intervals: a word is kept when it is a shortest
  word, of its own length, extending something enumerated within that many steps.
* **Negative test.** The definition is not vacuous in either direction: computable sequences are
  not random (`not_isMLRandom_of_computable`), while random sequences exist and have measure one
  (`SOA.Solomonoff.measure_setOf_isMLRandom` in `Randomness/LevinSchnorr.lean`).
-/

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Enumerable predicates -/

section RE

variable {β : Type} [Primcodable β]

/-- A predicate with a computable family of witnesses is enumerable. -/
theorem rePred_exists_nat {f : β → ℕ → Bool} (hf : Computable₂ f) :
    REPred fun b => ∃ n, f b n = true := by
  have h : Partrec fun b => Nat.rfind (fun n => Part.some (f b n) : ℕ →. Bool) :=
    Partrec.rfind hf.partrec₂
  refine h.dom_re.of_eq fun b => ?_
  refine (Nat.rfind_dom (p := fun n => Part.some (f b n))).trans ?_
  simp

/-- Stage `s` of the enumeration of an enumerable predicate. -/
noncomputable def reStage {p : β → Prop} (hp : REPred p) (s : ℕ) (b : β) : Bool :=
  (stageEval (f := fun a : β => Part.assert (p a) fun _ => Part.some ()) hp s b).isSome

variable {p : β → Prop} {hp : REPred p}

theorem of_reStage {s : ℕ} {b : β} (h : reStage hp s b = true) : p b := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  exact (Part.mem_assert_iff.1 (stageEval_sound
    (f := fun a : β => Part.assert (p a) fun _ => Part.some ()) (hf := hp) hu)).1

theorem exists_reStage {b : β} (h : p b) : ∃ s, reStage hp s b = true := by
  obtain ⟨s, hs⟩ := stageEval_complete (hf := hp) (a := b) (b := ())
    (Part.mem_assert_iff.2 ⟨h, Part.mem_some _⟩)
  exact ⟨s, by rw [reStage, hs]; rfl⟩

theorem reStage_mono {s s' : ℕ} {b : β} (hss : s ≤ s') (h : reStage hp s b = true) :
    reStage hp s' b = true := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  rw [reStage, stageEval_mono hss hu]; rfl

theorem exists_reStage_iff {b : β} : (∃ s, reStage hp s b = true) ↔ p b :=
  ⟨fun ⟨_, h⟩ => of_reStage h, exists_reStage⟩

variable (hp) in
theorem primrec_reStage : Primrec₂ (reStage hp) :=
  Primrec.option_isSome.comp (primrec_stageEval hp)

end RE

/-- A quantity below every `2⁻ⁿ` is zero. -/
theorem eq_zero_of_forall_le_inv_two_pow {x : ℝ≥0∞} (h : ∀ n : ℕ, x ≤ 2⁻¹ ^ n) : x = 0 :=
  le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)) h) zero_le

/-! ### Covers -/

/-- The effectively open set generated by a set `A` of words: the tapes beginning with a word
of `A`. -/
def cover (A : Set (List Bool)) : Set Tape := ⋃ σ ∈ A, cyl σ

theorem mem_cover {A : Set (List Bool)} {ω : Tape} :
    ω ∈ cover A ↔ ∃ σ ∈ A, ω.take σ.length = σ := by
  simp [cover, cyl]

theorem mem_cover_iff_take {A : Set (List Bool)} {ω : Tape} : ω ∈ cover A ↔ ∃ n, ω.take n ∈ A := by
  rw [mem_cover]
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨σ.length, h.symm ▸ hσ⟩
  · rintro ⟨n, hn⟩
    exact ⟨ω.take n, hn, by rw [Tape.length_take]⟩

theorem Tape.mem_cyl_take (ω : Tape) (n : ℕ) : ω ∈ cyl (ω.take n) := by
  change ω.take (ω.take n).length = ω.take n
  rw [Tape.length_take]

theorem cover_mono {A B : Set (List Bool)} (h : A ⊆ B) : cover A ⊆ cover B :=
  biUnion_subset_biUnion_left h

theorem cyl_subset_cover {A : Set (List Bool)} {σ : List Bool} (h : σ ∈ A) : cyl σ ⊆ cover A :=
  subset_biUnion_of_mem (u := cyl) h

theorem isOpen_cyl (σ : List Bool) : IsOpen (cyl σ) :=
  isOpen_setOf_take_mem σ.length {σ}

theorem isOpen_cover (A : Set (List Bool)) : IsOpen (cover A) :=
  isOpen_biUnion fun σ _ => isOpen_cyl σ

theorem measurableSet_cover (A : Set (List Bool)) : MeasurableSet (cover A) :=
  .biUnion A.to_countable fun σ _ => measurableSet_cyl σ

/-- Cylinders of incomparable words are disjoint. -/
theorem disjoint_cyl {σ τ : List Bool} (h₁ : ¬σ <+: τ) (h₂ : ¬τ <+: σ) :
    Disjoint (cyl σ) (cyl τ) := by
  rw [Set.disjoint_left]
  intro ω hσ hτ
  rcases Tape.take_eq_take_prefix hσ hτ with h | h
  exacts [h₁ h, h₂ h]

/-- **Additivity on prefix-free sets.** The measure of the open set generated by a prefix-free set
of words is the sum of the measures of their cylinders. -/
theorem measure_cover_of_isPrefixFree (μ : Measure Tape) {A : Set (List Bool)}
    (hA : IsPrefixFree A) : μ (cover A) = ∑' σ : A, μ (cyl σ) := by
  refine measure_biUnion A.to_countable (fun σ hσ τ hτ hne => ?_) fun σ _ => measurableSet_cyl σ
  exact disjoint_cyl (fun h => hne (hA σ hσ τ hτ h)) fun h => hne (hA τ hτ σ hσ h).symm

/-! ### Minimal words -/

/-- The words satisfying `P` none of whose proper prefixes satisfy `P`. -/
def minimalWords (P : List Bool → Prop) : Set (List Bool) :=
  {τ | P τ ∧ ∀ j < τ.length, ¬P (τ.take j)}

theorem isPrefixFree_minimalWords (P : List Bool → Prop) : IsPrefixFree (minimalWords P) := by
  intro σ hσ τ hτ hpre
  by_contra hne
  have hlt : σ.length < τ.length :=
    lt_of_le_of_ne hpre.length_le fun h => hne (hpre.eq_of_length h)
  exact hτ.2 σ.length hlt (by rw [← List.prefix_iff_eq_take.1 hpre]; exact hσ.1)

/-- Passing to the minimal words does not change the open set. -/
theorem cover_minimalWords (P : List Bool → Prop) : cover (minimalWords P) = cover {τ | P τ} := by
  classical
  refine Subset.antisymm (cover_mono fun τ hτ => hτ.1) fun ω hω => ?_
  rw [mem_cover_iff_take] at hω ⊢
  refine ⟨Nat.find hω, Nat.find_spec hω, fun j hj => ?_⟩
  rw [Tape.length_take] at hj
  rw [Tape.take_take ω hj.le]
  exact Nat.find_min hω hj

/-! ### Martin-Löf tests -/

/-- A **Martin-Löf test** for the measure `μ`: a uniformly enumerable sequence `S n` of sets of
words whose open sets `cover (S n)` have measure at most `2⁻ⁿ`. -/
structure MLTest (μ : Measure Tape) where
  /-- The words generating the `n`-th open set. -/
  S : ℕ → Set (List Bool)
  /-- The sets are uniformly enumerable. -/
  re : REPred fun a : ℕ × List Bool => a.2 ∈ S a.1
  /-- The `n`-th open set has measure at most `2⁻ⁿ`. -/
  measure_le : ∀ n, μ (cover (S n)) ≤ 2⁻¹ ^ n

namespace MLTest

variable {μ : Measure Tape} (T : MLTest μ)

/-- The sequences that fail the test: those in every one of its open sets. -/
def failSet : Set Tape := ⋂ n, cover (T.S n)

theorem mem_failSet {ω : Tape} : ω ∈ T.failSet ↔ ∀ n, ω ∈ cover (T.S n) := mem_iInter

theorem measurableSet_failSet : MeasurableSet T.failSet :=
  .iInter fun _ => measurableSet_cover _

/-- The sequences failing a test form a null set. -/
theorem measure_failSet : μ T.failSet = 0 := by
  exact eq_zero_of_forall_le_inv_two_pow fun n =>
    (measure_mono (iInter_subset _ n)).trans (T.measure_le n)

/-! #### A decidable, prefix-free presentation -/

/-- `T.hit n τ`: within `|τ|` steps, a prefix of `τ` has been enumerated into `S n`. -/
noncomputable def hit (n : ℕ) (τ : List Bool) : Bool :=
  (List.range (τ.length + 1)).any fun j => reStage T.re τ.length (n, τ.take j)

theorem hit_iff {n : ℕ} {τ : List Bool} :
    T.hit n τ = true ↔ ∃ j ≤ τ.length, reStage T.re τ.length (n, τ.take j) = true := by
  simp [hit]

theorem primrec_hit : Primrec₂ T.hit := by
  refine Primrec.list_any
    (f := fun a : ℕ × List Bool => List.range (a.2.length + 1))
    (p := fun a j => reStage T.re a.2.length (a.1, a.2.take j))
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))) ?_
  exact ((primrec_reStage T.re).comp
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
    ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂

/-- The decidable family `T.hit n` generates the same open set as `T.S n`. -/
theorem cover_hit (n : ℕ) : cover {τ | T.hit n τ = true} = cover (T.S n) := by
  ext ω
  constructor
  · rw [mem_cover]
    rintro ⟨τ, hτ, hω⟩
    obtain ⟨j, hj, hs⟩ := T.hit_iff.1 hτ
    have hmem : τ.take j ∈ T.S n := of_reStage (hp := T.re) hs
    refine cyl_subset_cover hmem ?_
    change ω.take (τ.take j).length = τ.take j
    rw [List.length_take, min_eq_left hj]
    conv_rhs => rw [← hω]
    exact (Tape.take_take ω hj).symm
  · rw [mem_cover, mem_cover_iff_take]
    rintro ⟨σ, hσ, hω⟩
    obtain ⟨s, hs⟩ := exists_reStage (hp := T.re) (b := (n, σ)) hσ
    refine ⟨max s σ.length, T.hit_iff.2 ⟨σ.length, ?_, ?_⟩⟩
    · rw [Tape.length_take]; exact le_max_right _ _
    · rw [Tape.length_take, Tape.take_take ω (le_max_right _ _), hω]
      exact reStage_mono (le_max_left _ _) hs

/-- `T.minHit n τ`: `τ` is a shortest word with `T.hit n τ`. -/
noncomputable def minHit (n : ℕ) (τ : List Bool) : Bool :=
  T.hit n τ && (List.range τ.length).all fun j => !T.hit n (τ.take j)

theorem minHit_iff {n : ℕ} {τ : List Bool} :
    T.minHit n τ = true ↔ τ ∈ minimalWords fun τ => T.hit n τ = true := by
  simp [minHit, minimalWords]

theorem primrec_minHit : Primrec₂ T.minHit := by
  refine Primrec.and.comp₂ T.primrec_hit ?_
  refine Primrec.list_all
    (f := fun a : ℕ × List Bool => List.range a.2.length)
    (p := fun a j => !T.hit a.1 (a.2.take j))
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) ?_
  exact (Primrec.not.comp (T.primrec_hit.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂

theorem isPrefixFree_minHit (n : ℕ) : IsPrefixFree {τ | T.minHit n τ = true} := by
  simp only [minHit_iff]
  exact isPrefixFree_minimalWords _

/-- **Every test has a decidable prefix-free presentation**: the words `τ` with `T.minHit n τ`
form a prefix-free set, uniformly decidable in `n`, that generates the same open set as
`T.S n`. -/
theorem cover_minHit (n : ℕ) : cover {τ | T.minHit n τ = true} = cover (T.S n) := by
  simp only [minHit_iff]
  exact (cover_minimalWords _).trans (T.cover_hit n)

theorem tsum_measure_minHit_le (n : ℕ) :
    ∑' τ : {τ | T.minHit n τ = true}, μ (cyl τ) ≤ 2⁻¹ ^ n := by
  rw [← measure_cover_of_isPrefixFree μ (T.isPrefixFree_minHit n), T.cover_minHit]
  exact T.measure_le n

end MLTest

/-- `ω` is **Martin-Löf random** for `μ`: it fails no Martin-Löf test for `μ`. -/
def IsMLRandom (μ : Measure Tape) (ω : Tape) : Prop := ∀ T : MLTest μ, ω ∉ T.failSet

theorem isMLRandom_iff {μ : Measure Tape} {ω : Tape} :
    IsMLRandom μ ω ↔ ∀ T : MLTest μ, ∃ n, ω ∉ cover (T.S n) := by
  simp [IsMLRandom, MLTest.mem_failSet]

/-! ### Sequences that are not random -/

/-- The test whose `n`-th level is the single word `σ n`, for a computable sequence of words
whose cylinders have measure at most `2⁻ⁿ`. -/
def MLTest.ofWords {μ : Measure Tape} (σ : ℕ → List Bool) (hσ : Computable σ)
    (hμ : ∀ n, μ (cyl (σ n)) ≤ 2⁻¹ ^ n) : MLTest μ where
  S n := {σ n}
  re := by
    have hf : Computable₂ fun (a : ℕ × List Bool) (_ : ℕ) => decide (a.2 = σ a.1) :=
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.fst)
        (hσ.comp (Computable.fst.comp Computable.fst))).to₂
    exact (rePred_exists_nat hf).of_eq fun a => by simp
  measure_le n := by simpa [cover] using hμ n

/-- A sequence lying in a `μ`-null cylinder is not `μ`-random. -/
theorem not_isMLRandom_of_measure_cyl_eq_zero {μ : Measure Tape} {ω : Tape} {k : ℕ}
    (h : μ (cyl (ω.take k)) = 0) : ¬IsMLRandom μ ω := fun hr =>
  hr (MLTest.ofWords (fun _ => ω.take k) (Computable.const _) fun n => by simp [h])
    (mem_iInter.2 fun _ => cyl_subset_cover rfl (Tape.mem_cyl_take ω k))

theorem Tape.take_eq_map_range (ω : Tape) (n : ℕ) : ω.take n = (List.range n).map ω := by
  refine List.ext_getElem (by simp [Tape.length_take]) fun i h₁ h₂ => ?_
  rw [Tape.getElem_take]
  simp

theorem Tape.computable_take {ω : Tape} (hω : Computable ω) : Computable ω.take :=
  ((computable_list_map hω).comp Primrec.list_range.to_comp).of_eq fun n =>
    (Tape.take_eq_map_range ω n).symm

theorem tapeMeasure_cyl (σ : List Bool) : tapeMeasure (cyl σ) = 2⁻¹ ^ σ.length :=
  tapeMeasure_take_eq rfl

/-- **No computable sequence is Martin-Löf random for the fair coin**: its initial segments
form a test. -/
theorem not_isMLRandom_of_computable {ω : Tape} (hω : Computable ω) :
    ¬IsMLRandom tapeMeasure ω := fun hr =>
  hr (MLTest.ofWords ω.take (Tape.computable_take hω) fun n => by
      rw [tapeMeasure_cyl, Tape.length_take])
    (mem_iInter.2 fun n => cyl_subset_cover rfl (Tape.mem_cyl_take ω n))

/-- The constant sequences are not Martin-Löf random for the fair coin. -/
theorem not_isMLRandom_const (b : Bool) : ¬IsMLRandom tapeMeasure fun _ => b :=
  not_isMLRandom_of_computable (Computable.const b)

end SOA.Solomonoff
