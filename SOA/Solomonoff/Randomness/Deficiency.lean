import SOA.Solomonoff.Randomness.Test
import SOA.Solomonoff.SemicomputableStandard

/-!
# Computable measures and deficiency tests

For a measure `μ` whose cylinder function is upper semicomputable and a lower semicomputable
`g : List Bool → ℝ≥0∞` whose sum over every prefix-free set of words is at most `1`, the sets

`Uₙ = {ω | ∃ k, 2ⁿ * μ [ω₁…ₖ] < g (ω₁…ₖ)}`

form a Martin-Löf test for `μ` (`deficiencyTest`). So along every `μ`-random sequence `g` is
bounded by a constant multiple of `μ` (`IsMLRandom.exists_forall_le`). The two instances used
for the Levin–Schnorr theorem are `g = M U`, Solomonoff's semimeasure of a monotone machine
(`antichainBounded_M`), and `g = 2^{-K}` for a prefix machine (`antichainBounded_twoPowNeg_KP`).

## Main definitions

* `UpperSemicomputable f`: `f` is the pointwise infimum of a computable family of rationals.
* `IsComputableMeasure μ`: the cylinder function `σ ↦ μ [σ]` is lower and upper semicomputable.
* `AntichainBounded g`: `∑ σ ∈ A, g σ ≤ 1` for every prefix-free `A`.
* `deficiencyTest`: the test above.

## Main results

* `rePred_two_pow_mul_lt`: `{(c, a) | 2^c * g a < f a}` is enumerable for `f` lower and `g` upper
  semicomputable.
* `measure_cover_two_pow_mul_lt_le`: the maximal inequality
  `μ {ω | ∃ k, 2^c * μ [ω₁…ₖ] < g (ω₁…ₖ)} ≤ 2^{-c}` for antichain-bounded `g` (Ville's inequality
  for the supermartingale `g / μ`; no computability is involved).
* `isComputableMeasure_tapeMeasure`: the fair coin is a computable measure.

## References

* L. Bienvenu, P. Gács, M. Hoyrup, C. Rojas, A. Shen, *Algorithmic tests and randomness with
  respect to a class of measures*, arXiv:1103.1529 (2011), Definition 2.8 (computable measure).
* A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, AMS (2017), §5.6, proof of Theorem 90 (the set `D_c`
  of words of deficiency above `c`, and its Lemma 1) and exercise 142.

## Fidelity

* **Computable measures.** Bienvenu et al., Definition 2.8: "Measure `P` over `Ω` is said to be
  computable if the function `P : {0,1}* → [0,1]` is computable", a function being computable
  when it can be approximated to any `ε` uniformly in its argument. That is the conjunction of
  lower and upper semicomputability taken as the definition here. (For a probability measure
  lower semicomputability alone implies it; that reduction is not formalised.)
* **Which half needs what.** Shen–Uspensky–Vereshchagin, exercise 142: "in the first part of the
  proof (if a difference is unbounded, the sequence belongs to an effectively null set) it is
  enough to have `P` upper semicomputable, while in the second part it is enough to have `P`
  lower semicomputable." `deficiencyTest` uses exactly upper semicomputability.
* **Negative test.** The maximal inequality needs antichain-boundedness: for the constant
  function `g = 1` it fails for the fair coin (`not_antichainBounded_one`).
-/

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Upper semicomputability and computable measures -/

/-- `f : β → ℝ≥0∞` is *upper semicomputable*: it is the pointwise infimum of a computable family
of nonnegative rationals `num / den` with `den ≠ 0`. -/
def UpperSemicomputable {β : Type} [Primcodable β] (f : β → ℝ≥0∞) : Prop :=
  ∃ q : β → ℕ → ℕ × ℕ, Computable₂ q ∧ (∀ b n, (q b n).2 ≠ 0) ∧
    ∀ b, f b = ⨅ n, ((q b n).1 : ℝ≥0∞) / (q b n).2

/-- A **computable measure** on infinite binary sequences: the measure of the cylinder of `σ` is
a computable real, uniformly in `σ`. -/
structure IsComputableMeasure (μ : Measure Tape) : Prop where
  /-- The cylinder function is lower semicomputable. -/
  lower : LowerSemicomputable fun σ : List Bool => μ (cyl σ)
  /-- The cylinder function is upper semicomputable. -/
  upper : UpperSemicomputable fun σ : List Bool => μ (cyl σ)

/-- The fair coin is a computable measure. -/
theorem isComputableMeasure_tapeMeasure : IsComputableMeasure tapeMeasure := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hq : Computable₂ fun (σ : List Bool) (_ : ℕ) => ((1 : ℕ), 2 ^ σ.length) :=
    ((Primrec.const 1).pair (hpow.comp (Primrec.const 2)
      (Primrec.list_length.comp Primrec.fst))).to_comp.to₂
  have hval : ∀ σ : List Bool,
      tapeMeasure (cyl σ) = ((1 : ℕ) : ℝ≥0∞) / ((2 ^ σ.length : ℕ) : ℝ≥0∞) := fun σ => by
    rw [tapeMeasure_cyl, ← ENNReal.inv_pow]; simp
  refine ⟨⟨_, hq, fun σ => monotone_const, fun σ => ?_⟩, ⟨_, hq, fun σ n => by simp, fun σ => ?_⟩⟩
  · change tapeMeasure (cyl σ) = _
    rw [hval, iSup_const]
  · change tapeMeasure (cyl σ) = _
    rw [hval, iInf_const]

/-! ### Comparing a lower with an upper semicomputable function -/

theorem natCast_div_lt_div_iff {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : ℝ≥0∞) / b < (c : ℝ≥0∞) / d ↔ a * d < c * b := by
  rw [ENNReal.div_lt_iff (.inl (by exact_mod_cast hb)) (.inl (by simp)),
    ← ENNReal.mul_div_right_comm,
    ENNReal.lt_div_iff_mul_lt (.inl (by exact_mod_cast hd)) (.inl (by simp))]
  exact_mod_cast Iff.rfl

/-- **Strict domination is enumerable.** If `f` is lower and `g` upper semicomputable, the set of
pairs `(c, a)` with `2 ^ c * g a < f a` is enumerable. -/
theorem rePred_two_pow_mul_lt {β : Type} [Primcodable β] {f g : β → ℝ≥0∞}
    (hf : LowerSemicomputable f) (hg : UpperSemicomputable g) :
    REPred fun a : ℕ × β => 2 ^ a.1 * g a.2 < f a.2 := by
  obtain ⟨qf, hqf, hfpos, -, hfsup⟩ := hf.standard
  obtain ⟨qg, hqg, hgpos, hginf⟩ := hg
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hQf : Computable fun x : (ℕ × β) × ℕ => qf x.1.2 x.2.unpair.1 :=
    hqf.comp (Computable.snd.comp Computable.fst)
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))
  have hQg : Computable fun x : (ℕ × β) × ℕ => qg x.1.2 x.2.unpair.2 :=
    hqg.comp (Computable.snd.comp Computable.fst)
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have hF : Computable₂ fun (a : ℕ × β) (k : ℕ) =>
      decide (2 ^ a.1 * (qg a.2 k.unpair.2).1 * (qf a.2 k.unpair.1).2 <
        (qf a.2 k.unpair.1).1 * (qg a.2 k.unpair.2).2) :=
    (Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp
        (hpow.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.fst))
        (Computable.fst.comp hQg)) (Computable.snd.comp hQf))
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hQf) (Computable.snd.comp hQg))).to₂
  have key : ∀ (c : ℕ) (b : β) (s t : ℕ),
      2 ^ c * (qg b t).1 * (qf b s).2 < (qf b s).1 * (qg b t).2 ↔
        (2 : ℝ≥0∞) ^ c * (((qg b t).1 : ℝ≥0∞) / (qg b t).2) < ((qf b s).1 : ℝ≥0∞) / (qf b s).2 := by
    intro c b s t
    rw [← natCast_div_lt_div_iff (hgpos b t) (hfpos b s), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_div_assoc]
  refine (rePred_exists_nat hF).of_eq fun a => ?_
  obtain ⟨c, b⟩ := a
  simp only [decide_eq_true_eq, key]
  constructor
  · rintro ⟨k, hk⟩
    calc (2 : ℝ≥0∞) ^ c * g b
        ≤ 2 ^ c * (((qg b k.unpair.2).1 : ℝ≥0∞) / (qg b k.unpair.2).2) :=
          by gcongr; rw [hginf]; exact iInf_le _ _
      _ < _ := hk
      _ ≤ f b := by rw [hfsup]; exact le_iSup (fun n => ((qf b n).1 : ℝ≥0∞) / (qf b n).2) _
  · intro h
    rw [hfsup, lt_iSup_iff] at h
    obtain ⟨s, hs⟩ := h
    have h2 : g b < ((qf b s).1 : ℝ≥0∞) / (qf b s).2 / 2 ^ c := by
      rw [ENNReal.lt_div_iff_mul_lt (.inl (by simp)) (.inl (by simp)), mul_comm]
      exact hs
    rw [hginf, iInf_lt_iff] at h2
    obtain ⟨t, ht⟩ := h2
    refine ⟨Nat.pair s t, ?_⟩
    rw [Nat.unpair_pair]
    rw [ENNReal.lt_div_iff_mul_lt (.inl (by simp)) (.inl (by simp)), mul_comm] at ht
    exact ht

/-! ### The maximal inequality -/

/-- `g` is *antichain-bounded*: its sum over every prefix-free set of words is at most `1`.
Semimeasures with `g [] ≤ 1` and summable functions with `∑ g ≤ 1` have this property. -/
def AntichainBounded (g : List Bool → ℝ≥0∞) : Prop :=
  ∀ A : Set (List Bool), IsPrefixFree A → ∑' σ : A, g σ ≤ 1

/-- The sets `Produces U σ` of incomparable words `σ` are disjoint, so Solomonoff's semimeasure
of a monotone machine is antichain-bounded. -/
theorem antichainBounded_M (U : MonoMachine Bool) : AntichainBounded (M U) := by
  intro A hA
  have hdisj : Pairwise (Function.onFun Disjoint fun σ : A => Produces U (σ : List Bool)) := by
    intro σ τ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨n, hn⟩ ⟨m, hm⟩
    have h₁ := hn.trans (U.run_take_prefix ω (le_max_left n m))
    have h₂ := hm.trans (U.run_take_prefix ω (le_max_right n m))
    rcases List.prefix_or_prefix_of_prefix h₁ h₂ with h | h
    · exact hne (Subtype.ext (hA _ σ.2 _ τ.2 h))
    · exact hne (Subtype.ext (hA _ τ.2 _ σ.2 h).symm)
  calc ∑' σ : A, M U σ = tapeMeasure (⋃ σ : A, Produces U (σ : List Bool)) :=
        (measure_iUnion hdisj fun σ => measurableSet_produces U _).symm
    _ ≤ 1 := prob_le_one

/-- `2^{-K}` is antichain-bounded, for the complexity of any prefix machine (Kraft). -/
theorem antichainBounded_twoPowNeg_KP (V : PrefixMachine (List Bool)) :
    AntichainBounded fun σ => twoPowNeg (V.KP σ) := fun _ _ =>
  (tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans
    V.tsum_twoPowNeg_KP_le_one

/-- **Maximal inequality.** For an antichain-bounded `g`, the sequences having an initial segment
`σ` with `2 ^ c * μ [σ] < g σ` have `μ`-measure at most `2^{-c}`. -/
theorem measure_cover_two_pow_mul_lt_le (μ : Measure Tape) {g : List Bool → ℝ≥0∞}
    (hg : AntichainBounded g) (c : ℕ) :
    μ (cover {σ | 2 ^ c * μ (cyl σ) < g σ}) ≤ 2⁻¹ ^ c := by
  rw [← cover_minimalWords, measure_cover_of_isPrefixFree μ (isPrefixFree_minimalWords _),
    ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le, mul_comm, ← ENNReal.tsum_mul_left]
  exact (tsum_le_tsum fun σ => σ.2.1.le).trans (hg _ (isPrefixFree_minimalWords _))

/-- **Antichain-boundedness cannot be dropped.** The constant function `1` is not
antichain-bounded, and for it the maximal inequality fails at `c = 1`: every sequence has an
initial segment `σ` (of length `2`) with `2¹ * λ[σ] = 1/2 < 1`, so the set has measure `1 > 2⁻¹`. -/
theorem not_antichainBounded_one :
    ¬AntichainBounded (fun _ => 1) ∧
      ¬tapeMeasure (cover {σ | 2 ^ 1 * tapeMeasure (cyl σ) < (fun _ => (1 : ℝ≥0∞)) σ}) ≤
        2⁻¹ ^ 1 := by
  have hcov : cover {σ | 2 ^ 1 * tapeMeasure (cyl σ) < (fun _ => (1 : ℝ≥0∞)) σ} = univ := by
    refine eq_univ_of_forall fun ω => mem_cover_iff_take.2 ⟨2, ?_⟩
    change (2 : ℝ≥0∞) ^ 1 * tapeMeasure (cyl (ω.take 2)) < 1
    rw [tapeMeasure_cyl, Tape.length_take, pow_one, pow_two, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  have hmeas : ¬tapeMeasure (cover {σ | 2 ^ 1 * tapeMeasure (cyl σ) <
      (fun _ => (1 : ℝ≥0∞)) σ}) ≤ 2⁻¹ ^ 1 := by
    rw [hcov, measure_univ, pow_one, not_le]
    exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  exact ⟨fun h => hmeas (measure_cover_two_pow_mul_lt_le tapeMeasure h 1), hmeas⟩

/-! ### Deficiency tests -/

/-- The **deficiency test** of a lower semicomputable, antichain-bounded `g` against a measure
`μ` with upper semicomputable cylinder function: level `c` consists of the words `σ` with
`2 ^ c * μ [σ] < g σ`. -/
def deficiencyTest {μ : Measure Tape} {g : List Bool → ℝ≥0∞}
    (hμ : UpperSemicomputable fun σ : List Bool => μ (cyl σ)) (hg : LowerSemicomputable g)
    (hb : AntichainBounded g) : MLTest μ where
  S c := {σ | 2 ^ c * μ (cyl σ) < g σ}
  re := rePred_two_pow_mul_lt hg hμ
  measure_le := measure_cover_two_pow_mul_lt_le μ hb

theorem not_mem_failSet_deficiencyTest_iff {μ : Measure Tape} {g : List Bool → ℝ≥0∞}
    {hμ : UpperSemicomputable fun σ : List Bool => μ (cyl σ)} {hg : LowerSemicomputable g}
    {hb : AntichainBounded g} {ω : Tape} :
    ω ∉ (deficiencyTest hμ hg hb).failSet ↔
      ∃ c : ℕ, ∀ n, g (ω.take n) ≤ 2 ^ c * μ (cyl (ω.take n)) := by
  simp [MLTest.mem_failSet, mem_cover_iff_take, deficiencyTest]

/-- Along a `μ`-random sequence, every lower semicomputable antichain-bounded function is at most
a constant multiple of `μ`. -/
theorem IsMLRandom.exists_forall_le {μ : Measure Tape} {g : List Bool → ℝ≥0∞} {ω : Tape}
    (h : IsMLRandom μ ω) (hμ : UpperSemicomputable fun σ : List Bool => μ (cyl σ))
    (hg : LowerSemicomputable g) (hb : AntichainBounded g) :
    ∃ c : ℕ, ∀ n, g (ω.take n) ≤ 2 ^ c * μ (cyl (ω.take n)) :=
  not_mem_failSet_deficiencyTest_iff.1 (h (deficiencyTest hμ hg hb))

end SOA.Solomonoff
