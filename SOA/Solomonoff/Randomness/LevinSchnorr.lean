import SOA.Solomonoff.Randomness.Deficiency
import SOA.Solomonoff.Convergence

/-!
# The Levin–Schnorr theorem

For a computable finite measure `μ` on infinite binary sequences (in particular a computable
probability measure), a universal monotone
machine `U` and an optimal prefix machine `V`, the following are equivalent for every sequence
`ω` (`levin_schnorr`):

1. `ω` is Martin-Löf random for `μ`;
2. `M U (ω₁…ₙ) ≤ 2^c * μ [ω₁…ₙ]` for some `c` and all `n` (Levin's a priori probability form);
3. `2^{-Km U (ω₁…ₙ)} ≤ 2^c * μ [ω₁…ₙ]` for some `c` and all `n` (monotone complexity);
4. `2^{-K (ω₁…ₙ)} ≤ 2^c * μ [ω₁…ₙ]` for some `c` and all `n` (prefix complexity).

For the fair coin these read `K (ω₁…ₙ) ≥ n - c`, `Km (ω₁…ₙ) ≥ n - c` and
`M (ω₁…ₙ) ≤ 2^c * 2⁻ⁿ` (`isMLRandom_iff_KP`, `isMLRandom_iff_Km`, `isMLRandom_iff_M`).

## Main results

* `MLTest.exists_forall_failSet`: every test yields short prefix descriptions of initial segments
  of the sequences that fail it (the coding half; Kraft–Chaitin via the coding theorem).
* `levin_schnorr`: the four-way equivalence above.
* `universalTest`, `MLTest.failSet_subset_universalTest`: a **universal Martin-Löf test**, whose
  failing set contains the failing set of every test.
* `ae_isMLRandom`, `measure_setOf_isMLRandom`, `exists_isMLRandom`: random sequences have
  measure one; in particular they exist.
* `isMLRandom_iff_KP`, `isMLRandom_iff_Km`, `isMLRandom_iff_M`: the fair coin.
* `Universal.Km_take_le`, `Universal.exists_le_M_take`: the trivial converse bounds
  `Km U σ ≤ |σ| + c` and `2^{-|σ| - c} ≤ M U σ`, so that along a random sequence
  `Km (ω₁…ₙ) = n + O(1)` (`isMLRandom_iff_Km_two_sided`).
* `PrefixMachine.bind`, `PrefixMachine.Optimal.KP_le_of_partrec`: a partial computable map
  increases prefix complexity by at most a constant.
* `eventually_Km_take_add_le`, `eventually_two_pow_mul_le_M_take`: the strengthening by monotone
  complexity (Shen–Uspensky–Vereshchagin, Theorem 93, fair coin): if `ω` is not random then
  `n - Km (ω₁…ₙ) → ∞` and `M (ω₁…ₙ) / 2⁻ⁿ → ∞`. With `isMLRandom_iff_Km_two_sided` this is a
  dichotomy. Its coding half is `MLTest.exists_forall_Km_take_add_le`, through the machine
  `PrefixMachine.thenCopy` that reads a prefix program, writes its output and then copies its
  input.

## References

* A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, AMS (2017), §5.6 "Levin–Schnorr theorem":
  Theorem 90 (monotone complexity `KM`), Theorem 91 (a priori complexity `KA = -log M`),
  Theorem 92 (prefix complexity `K`), and the proof with its Lemmas 1 and 2, which is the proof
  formalised here.
* M. Hutter, A. Muchnik, *On semimeasures predicting Martin-Löf random sequences*, Theoretical
  Computer Science 382 (2007), 247–261, arXiv:0708.2319, Definition 5, which takes condition 2
  as the *definition* of `μ`-randomness, citing Levin 1973.
* L. Bienvenu, P. Gács, M. Hoyrup, C. Rojas, A. Shen, *Algorithmic tests and randomness with
  respect to a class of measures*, arXiv:1103.1529 (2011), Theorem 2.10 (existence of a
  universal test, there in the formalism of average-bounded tests).
* L. A. Levin, *On the notion of a random sequence*, Soviet Math. Dokl. 14 (1973), and
  C. P. Schnorr, *Process complexity and effective random tests*, J. Comput. System Sci. 7
  (1973), are the original sources as cited by the books above. Neither was consulted, nor were
  Li–Vitányi, Downey–Hirschfeldt or Nies, which could not be obtained.

## Fidelity

* **Source.** Shen–Uspensky–Vereshchagin, Theorem 90: "A sequence `ω ∈ Ω` is ML-random with
  respect to a computable probability distribution `μ` if and only if
  `-log p(x) - KM(x) ≤ c` for some `c` and for every prefix `x` of `ω`", where `p(x)` is the
  measure of the cylinder of `x`. Theorem 91: "We may replace the monotone complexity `KM(x)` by
  the a priori complexity `KA(x)`". Theorem 92: "We can also replace the monotone complexity
  `KM(x)` by the prefix complexity `K(x)`."
* **Proved.** The four conditions are equivalent, for every computable finite measure (in the
  sense of `IsComputableMeasure`), every universal monotone machine `U` and every optimal prefix
  machine `V`. The bound is written multiplicatively, `2^{-K} ≤ 2^c * μ`. Where `μ[ω₁…ₙ] > 0`
  this is the additive bound of the source; where an initial segment is `μ`-null, the source's
  `-log p(x)` is infinite and the condition is read as failing, as here (such sequences are
  never random: `not_isMLRandom_of_measure_cyl_eq_zero`). As the source remarks (exercise 142),
  the half "random ⇒ bounded" uses only upper semicomputability of `μ`
  (`IsMLRandom.exists_forall_le`) and the half "bounded ⇒ random" only lower semicomputability
  (`isMLRandom_of_twoPowNeg_KP_le`).
* **The complexities.** `Km U` is the cylinder-program complexity of
  `SOA.Solomonoff.Complexity`, which agrees with the textbook monotone complexity up to an
  additive constant (`Universal.Km_le_and_le` in `KmStandard`). `V.KP` is the prefix complexity
  of words on a prefix machine. `M U` is Solomonoff's a priori semimeasure. Plain complexity is
  not treated: the analogous statement for it is false.
* **Negative test.** Optimality of `V` cannot be dropped: on the one-program machine the
  constant sequence satisfies condition 4 with `c = 0` and is not random
  (`not_levin_schnorr_of_not_optimal`; there the complexities are infinite). Universality of `U`
  cannot be dropped either: for the copying machine `M (ω₁…ₙ) = 2⁻ⁿ` along every sequence, so
  condition 2 holds with `c = 0` for the constant sequence
  (`not_levin_schnorr_of_not_universal`).
* **A second measure.** The point mass at the constant sequence is computable
  (`isComputableMeasure_dirac`) and its only random sequence is that constant sequence
  (`isMLRandom_dirac_iff`), which is not random for the fair coin.
* **Theorem 93.** "If a sequence `ω` is not random with respect to measure `μ`, then the
  difference `-log p(x) - KM(x)` for prefixes `x` (of `ω`) is not only unbounded but also tends
  to infinity." Proved for the fair coin (`-log p(x) = |x|`) with the source's proof: a word in
  the cover has a short prefix-free description, and every extension of it is described by that
  description followed by the extension itself. The general computable `μ`, which needs the
  extension coded arithmetically against `μ`, is not proved. No such strengthening holds for
  prefix complexity (the source: "the difference in the Levin–Schnorr theorem can become
  negative"), and none is claimed.
* **Non-vacuity.** Universal `U` and optimal `V` exist (`exists_universal`,
  `PrefixMachine.exists_optimal`), the fair coin is computable
  (`isComputableMeasure_tapeMeasure`), and random sequences exist
  (`exists_isMLRandom_tapeMeasure`); an explicit one is the Hutter–Muchnik sequence of
  `Randomness/Prediction.lean`.
-/

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Machines -/

namespace PrefixMachine

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- Post-compose a prefix machine with a partial computable map. -/
def bind (V : PrefixMachine α) (F : α →. β) (hF : Partrec F) : PrefixMachine β where
  run q := (V.run q).bind F
  prefixFree x hx y hy hxy := V.prefixFree x (Part.bind_dom.1 hx).fst y (Part.bind_dom.1 hy).fst hxy
  comp := V.comp.bind (hF.comp Computable.snd).to₂

/-- **Information non-increase.** A partial computable map does not increase prefix complexity
on the composed machine. -/
theorem KP_bind_le (V : PrefixMachine α) {F : α →. β} (hF : Partrec F) {x : α} {y : β}
    (hy : y ∈ F x) : (V.bind F hF).KP y ≤ V.KP x := by
  by_cases hK : V.KP x = ⊤
  · rw [hK]; exact le_top
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hK
  rw [← hql]
  exact KP_le _ (Part.mem_bind hq hy)

/-- For an optimal machine, a partial computable map increases prefix complexity by at most a
constant. -/
theorem Optimal.KP_le_of_partrec {V : PrefixMachine α} {W : PrefixMachine β} (hW : W.Optimal)
    {F : α →. β} (hF : Partrec F) : ∃ c : ℕ, ∀ x, ∀ y ∈ F x, W.KP y ≤ V.KP x + c := by
  obtain ⟨c, hc⟩ := hW (V.bind F hF)
  exact ⟨c, fun x y hy => (hc y).trans (add_le_add_left (V.KP_bind_le hF hy) _)⟩

/-- A prefix machine on words as a monotone machine on bits: once a program has been read, write
its output. -/
noncomputable def toMonoBool (V : PrefixMachine (List Bool)) : MonoMachine Bool where
  run p := (V.toMonoRun p).flatten
  mono p q h := by
    obtain ⟨t, ht⟩ := V.toMonoRun_mono p q h
    rw [← ht, List.flatten_append]
    exact List.prefix_append _ _
  comp := (Primrec.list_flatten.comp V.toMonoRun_primrec).to_comp

theorem describes_toMonoBool (V : PrefixMachine (List Bool)) {q σ : List Bool}
    (h : σ ∈ V.run q) : Describes V.toMonoBool q σ := fun ω hω => by
  obtain ⟨n, t, ht⟩ := V.describes_toMono h ω hω
  refine ⟨n, ?_⟩
  change σ <+: (V.toMonoRun (ω.take n)).flatten
  rw [show V.toMonoRun (ω.take n) = [σ] ++ t from ht.symm]
  simp

theorem Km_toMonoBool_le (V : PrefixMachine (List Bool)) (σ : List Bool) :
    Km V.toMonoBool σ ≤ V.KP σ := by
  by_cases hK : V.KP σ = ⊤
  · rw [hK]; exact le_top
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hK
  rw [← hql]
  exact Km_le_of_describes (V.describes_toMonoBool hq)

end PrefixMachine

/-- **Monotone complexity is at most prefix complexity**, for words, up to an additive
constant. -/
theorem Universal.Km_le_KP {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (List Bool)) : ∃ c : ℕ, ∀ σ, Km U σ ≤ V.KP σ + c := by
  obtain ⟨c, hc⟩ := hU.Km_le V.toMonoBool
  exact ⟨c, fun σ => (hc σ).trans (add_le_add_left (V.Km_toMonoBool_le σ) _)⟩

/-- **Monotone complexity is at most the length**, up to an additive constant. -/
theorem Universal.Km_take_le {U : MonoMachine Bool} (hU : Universal U) :
    ∃ c : ℕ, ∀ σ : List Bool, Km U σ ≤ σ.length + c := by
  obtain ⟨c, hc⟩ := hU.Km_le copyMachine
  refine ⟨c, fun σ => (hc σ).trans (add_le_add_left ?_ _)⟩
  exact Km_le_of_describes fun ω hω => ⟨σ.length, by rw [hω]; exact List.prefix_rfl⟩

/-- **The a priori probability of a word is at least `2^{-|σ| - c}`.** -/
theorem Universal.exists_le_M_take {U : MonoMachine Bool} (hU : Universal U) :
    ∃ c : ℕ, ∀ σ : List Bool, 2⁻¹ ^ (σ.length + c) ≤ M U σ := by
  obtain ⟨c, hc⟩ := hU copyMachine
  refine ⟨c.length, fun σ => ?_⟩
  have := hc.dominates σ
  rwa [M_copyMachine, ← pow_add, add_comm] at this

/-! ### Arithmetic of `2^{-k}` -/

theorem twoPowNeg_le_two_pow_mul_of_le_add {a b : ℕ∞} {c : ℕ} (h : a ≤ b + c) :
    twoPowNeg b ≤ 2 ^ c * twoPowNeg a := by
  rw [← two_pow_mul_twoPowNeg_add b c]
  exact mul_le_mul_right (twoPowNeg_antitone h) _

theorem two_pow_mul_inv_two_pow_mul (k : ℕ) (x : ℝ≥0∞) : 2 ^ k * (2⁻¹ ^ k * x) = x := by
  rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]

theorem two_pow_mul_inv_two_pow_add (m c : ℕ) : (2 : ℝ≥0∞) ^ c * 2⁻¹ ^ (m + c) = 2⁻¹ ^ m := by
  rw [add_comm, pow_add, two_pow_mul_inv_two_pow_mul]

/-- `2^{-k} ≤ 2^c * 2^{-n}` says `n ≤ k + c`. -/
theorem twoPowNeg_le_two_pow_mul_iff {k : ℕ∞} {c n : ℕ} :
    twoPowNeg k ≤ 2 ^ c * 2⁻¹ ^ n ↔ (n : ℕ∞) ≤ k + c := by
  induction k using ENat.recTopCoe with
  | top => simp [twoPowNeg_top]
  | coe m =>
    rw [twoPowNeg_coe, ← Nat.cast_add, Nat.cast_le]
    constructor
    · intro h
      by_contra hlt
      have h1 : (2 : ℝ≥0∞) ^ c * 2⁻¹ ^ n ≤ 2⁻¹ ^ (m + 1) := by
        rw [← two_pow_mul_inv_two_pow_add (m + 1) c]
        exact mul_le_mul_right
          (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (by omega)) _
      have h2 := mul_le_mul_right (h.trans h1) ((2 : ℝ≥0∞) ^ (m + 1))
      rw [← mul_one ((2⁻¹ : ℝ≥0∞) ^ (m + 1)), two_pow_mul_inv_two_pow_mul, pow_succ', mul_assoc,
        ← mul_one ((2⁻¹ : ℝ≥0∞) ^ m), two_pow_mul_inv_two_pow_mul, mul_one] at h2
      exact absurd h2 (by norm_num)
    · intro h
      rw [← two_pow_mul_inv_two_pow_add m c]
      exact mul_le_mul_right (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) h) _

/-! ### The coding half -/

namespace MLTest

variable {μ : Measure Tape} (T : MLTest μ)

/-- The weight `2ⁿ * μ [τ]` given to the word `τ` at level `2n + 1` of the prefix-free
presentation of the test, as a function on pairs `(n, τ)`. -/
noncomputable def weight (a : ℕ × List Bool) : ℝ≥0∞ :=
  bif T.minHit (2 * a.1 + 1) a.2 then 2 ^ a.1 * μ (cyl a.2) else 0

theorem lowerSemicomputable_weight (hμ : LowerSemicomputable fun σ : List Bool => μ (cyl σ)) :
    LowerSemicomputable T.weight := by
  obtain ⟨q, hq, hmono, hsup⟩ := hμ
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hQ : Computable fun x : (ℕ × List Bool) × ℕ => q x.1.2 x.2 :=
    hq.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hq' : Computable₂ fun (a : ℕ × List Bool) (s : ℕ) =>
      bif T.minHit (2 * a.1 + 1) a.2 then (2 ^ a.1 * (q a.2 s).1, (q a.2 s).2) else (0, 1) :=
    (Computable.cond
      (T.primrec_minHit.to_comp.comp
        (Primrec.nat_double_succ.to_comp.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst))
      (Computable.pair (Primrec.nat_mul.to_comp.comp
        (hpow.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.fst))
        (Computable.fst.comp hQ)) (Computable.snd.comp hQ))
      (Computable.const (0, 1))).to₂
  have hval : ∀ (n : ℕ) (τ : List Bool) (s : ℕ),
      ((2 ^ n * (q τ s).1 : ℕ) : ℝ≥0∞) / (q τ s).2 = 2 ^ n * (((q τ s).1 : ℝ≥0∞) / (q τ s).2) := by
    intro n τ s
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
  refine ⟨_, hq', fun a => ?_, fun a => ?_⟩
  · rcases h : T.minHit (2 * a.1 + 1) a.2 with - | -
    · simp only [Bool.cond_false]; exact monotone_const
    · simp only [Bool.cond_true, hval]
      exact fun s s' hss => mul_le_mul_right (hmono a.2 hss) _
  · rcases h : T.minHit (2 * a.1 + 1) a.2 with - | -
    · simp [weight, h]
    · simp only [weight, h, Bool.cond_true, hval, ← ENNReal.mul_iSup]
      rw [← hsup]

theorem tsum_weight_le_one : ∑' a, T.weight a ≤ 1 := by
  have hlevel : ∀ n : ℕ, ∑' τ : List Bool, T.weight (n, τ) ≤ 2⁻¹ ^ (n + 1) := by
    intro n
    have h1 : ∑' τ : List Bool, T.weight (n, τ) =
        2 ^ n * ∑' τ : {τ | T.minHit (2 * n + 1) τ = true}, μ (cyl τ) := by
      rw [tsum_subtype {τ | T.minHit (2 * n + 1) τ = true} fun τ => μ (cyl τ),
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun τ => ?_
      rcases h : T.minHit (2 * n + 1) τ with - | - <;> simp [weight, h, Set.indicator]
    rw [h1]
    calc 2 ^ n * ∑' τ : {τ | T.minHit (2 * n + 1) τ = true}, μ (cyl τ)
        ≤ 2 ^ n * 2⁻¹ ^ (2 * n + 1) := mul_le_mul_right (T.tsum_measure_minHit_le _) _
      _ = 2⁻¹ ^ (n + 1) := by
        rw [show 2 * n + 1 = n + (n + 1) by ring, pow_add, two_pow_mul_inv_two_pow_mul]
  calc ∑' a, T.weight a = ∑' (n : ℕ) (τ : List Bool), T.weight (n, τ) := tsum_prod'
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := tsum_le_tsum hlevel
    _ = 1 := by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- **The coding half of the Levin–Schnorr theorem.** For every Martin-Löf test for a measure
`μ` with lower semicomputable cylinder function and every optimal prefix machine `V` there is a
constant `d` such that every sequence `ω` failing the test has, for each `n`, an initial segment
`σ` with `2ⁿ * μ [σ] ≤ 2^d * 2^{-K σ}`. -/
theorem exists_forall_failSet (hμ : LowerSemicomputable fun σ : List Bool => μ (cyl σ))
    {V : PrefixMachine (List Bool)} (hV : V.Optimal) :
    ∃ d : ℕ, ∀ ω ∈ T.failSet, ∀ n : ℕ, ∃ k,
      2 ^ n * μ (cyl (ω.take k)) ≤ 2 ^ d * twoPowNeg (V.KP (ω.take k)) := by
  obtain ⟨c, hc⟩ := hV.KP_le_of_partrec
    (V := PrefixMachine.ofSemimeasure (T.lowerSemicomputable_weight hμ))
    (F := ((Prod.snd : ℕ × List Bool → List Bool) : ℕ × List Bool →. List Bool)) Computable.snd
  refine ⟨c + 2, fun ω hω n => ?_⟩
  have hmem : ω ∈ cover {τ | T.minHit (2 * n + 1) τ = true} := by
    rw [T.cover_minHit]; exact T.mem_failSet.1 hω _
  obtain ⟨τ, hτ, hωτ⟩ := mem_cover.1 hmem
  refine ⟨τ.length, ?_⟩
  rw [hωτ]
  have hw : T.weight (n, τ) = 2 ^ n * μ (cyl τ) := by
    have : T.minHit (2 * n + 1) τ = true := hτ
    simp [weight, this]
  have h1 := PrefixMachine.le_twoPowNeg_KP_ofSemimeasure (T.lowerSemicomputable_weight hμ)
    T.tsum_weight_le_one (n, τ)
  have h2 := twoPowNeg_le_two_pow_mul_of_le_add (hc (n, τ) τ (Part.mem_some _))
  calc 2 ^ n * μ (cyl τ) = T.weight (n, τ) := hw.symm
    _ ≤ 4 * twoPowNeg ((PrefixMachine.ofSemimeasure (T.lowerSemicomputable_weight hμ)).KP (n, τ)) :=
      h1
    _ ≤ 4 * (2 ^ c * twoPowNeg (V.KP τ)) := mul_le_mul_right h2 _
    _ = 2 ^ (c + 2) * twoPowNeg (V.KP τ) := by
      rw [← mul_assoc, pow_add]; congr 1; rw [mul_comm]; norm_num

end MLTest

/-! ### The theorem -/

section Main

variable {μ : Measure Tape} {U : MonoMachine Bool} {V : PrefixMachine (List Bool)} {ω : Tape}

/-- Bounded prefix-complexity deficiency implies randomness. -/
theorem isMLRandom_of_twoPowNeg_KP_le [IsFiniteMeasure μ]
    (hμ : LowerSemicomputable fun σ : List Bool => μ (cyl σ)) (hV : V.Optimal)
    (h : ∃ c : ℕ, ∀ n, twoPowNeg (V.KP (ω.take n)) ≤ 2 ^ c * μ (cyl (ω.take n))) :
    IsMLRandom μ ω := by
  obtain ⟨c, hc⟩ := h
  intro T hω
  obtain ⟨d, hd⟩ := T.exists_forall_failSet hμ hV
  obtain ⟨k, hk⟩ := hd ω hω (c + d + 1)
  have hx0 : μ (cyl (ω.take k)) ≠ 0 := by
    intro h0
    have := hc k
    rw [h0, mul_zero, nonpos_iff_eq_zero, twoPowNeg_eq_zero_iff] at this
    exact (hV.KP_lt_top _).ne this
  have hxT : μ (cyl (ω.take k)) ≠ ⊤ := measure_ne_top _ _
  have h1 : (2 : ℝ≥0∞) ^ (c + d + 1) * μ (cyl (ω.take k)) ≤ 2 ^ (c + d) * μ (cyl (ω.take k)) :=
    hk.trans (by
      rw [pow_add, mul_comm ((2 : ℝ≥0∞) ^ c), mul_assoc]
      exact mul_le_mul_right (hc k) _)
  have h2 : (2 : ℝ≥0∞) ^ (c + d + 1) ≤ 2 ^ (c + d) := (ENNReal.mul_le_mul_iff_left hx0 hxT).1 h1
  have h3 : ((2 ^ (c + d + 1) : ℕ) : ℝ≥0∞) ≤ ((2 ^ (c + d) : ℕ) : ℝ≥0∞) := by
    push_cast; exact h2
  have h4 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (Nat.cast_le.1 h3)
  omega

/-- **The Levin–Schnorr theorem** for a computable finite measure `μ` (the source's case is a
probability measure), a universal monotone machine `U` and an optimal prefix machine `V`. The
following are equivalent:

1. `ω` is Martin-Löf random for `μ`;
2. the a priori probability `M U` of the initial segments of `ω` is at most a constant multiple
   of their `μ`-measure (Levin);
3. the same for `2^{-Km}`, monotone complexity (Levin, Schnorr);
4. the same for `2^{-K}`, prefix complexity. -/
theorem levin_schnorr [IsFiniteMeasure μ] (hμ : IsComputableMeasure μ) (hU : Universal U)
    (hV : V.Optimal) (ω : Tape) :
    List.TFAE [IsMLRandom μ ω,
      ∃ c : ℕ, ∀ n, M U (ω.take n) ≤ 2 ^ c * μ (cyl (ω.take n)),
      ∃ c : ℕ, ∀ n, twoPowNeg (Km U (ω.take n)) ≤ 2 ^ c * μ (cyl (ω.take n)),
      ∃ c : ℕ, ∀ n, twoPowNeg (V.KP (ω.take n)) ≤ 2 ^ c * μ (cyl (ω.take n))] := by
  tfae_have 1 → 2 := fun h =>
    h.exists_forall_le hμ.upper (lowerSemicomputable_M U) (antichainBounded_M U)
  tfae_have 2 → 3 := fun ⟨c, hc⟩ => ⟨c, fun n => (twoPowNeg_Km_le_M U _).trans (hc n)⟩
  tfae_have 3 → 4 := by
    rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := hU.Km_le_KP V
    refine ⟨c' + c, fun n => (twoPowNeg_le_two_pow_mul_of_le_add (hc' (ω.take n))).trans ?_⟩
    rw [pow_add, mul_assoc]
    exact mul_le_mul_right (hc n) _
  tfae_have 4 → 1 := isMLRandom_of_twoPowNeg_KP_le hμ.lower hV
  tfae_finish

/-! ### A universal test -/

/-- The **universal Martin-Löf test** for a computable measure `μ`, from a prefix machine `V`:
level `c` consists of the words `σ` with `2^c * μ [σ] < 2^{-K σ}`. It is universal when `V` is
optimal (`MLTest.failSet_subset_universalTest`). -/
noncomputable def universalTest (hμ : IsComputableMeasure μ) (V : PrefixMachine (List Bool)) :
    MLTest μ :=
  deficiencyTest hμ.upper V.lowerSemicomputable_twoPowNeg_KP (antichainBounded_twoPowNeg_KP V)

/-- A sequence is random iff it passes the universal test. -/
theorem isMLRandom_iff_not_mem_failSet_universalTest [IsFiniteMeasure μ]
    (hμ : IsComputableMeasure μ) (hV : V.Optimal) :
    IsMLRandom μ ω ↔ ω ∉ (universalTest hμ V).failSet :=
  ⟨fun h => h _, fun h => isMLRandom_of_twoPowNeg_KP_le hμ.lower hV
    (not_mem_failSet_deficiencyTest_iff.1 h)⟩

/-- **Universality.** Every sequence failing some Martin-Löf test fails the universal test. -/
theorem MLTest.failSet_subset_universalTest [IsFiniteMeasure μ] (hμ : IsComputableMeasure μ)
    (hV : V.Optimal) (T : MLTest μ) : T.failSet ⊆ (universalTest hμ V).failSet := by
  intro ω hω
  by_contra h
  exact (isMLRandom_iff_not_mem_failSet_universalTest hμ hV).2 h T hω

/-- The non-random sequences are exactly those failing the universal test. -/
theorem setOf_not_isMLRandom [IsFiniteMeasure μ] (hμ : IsComputableMeasure μ) (hV : V.Optimal) :
    {ω | ¬IsMLRandom μ ω} = (universalTest hμ V).failSet := by
  ext ω
  simp [isMLRandom_iff_not_mem_failSet_universalTest hμ hV]

/-- **Almost every sequence is Martin-Löf random**, for a computable measure. -/
theorem ae_isMLRandom [IsFiniteMeasure μ] (hμ : IsComputableMeasure μ) :
    ∀ᵐ ω ∂μ, IsMLRandom μ ω := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  rw [ae_iff, setOf_not_isMLRandom hμ hV]
  exact MLTest.measure_failSet _

theorem measurableSet_setOf_isMLRandom [IsFiniteMeasure μ] (hμ : IsComputableMeasure μ) :
    MeasurableSet {ω | IsMLRandom μ ω} := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  have : {ω | IsMLRandom μ ω} = (universalTest hμ V).failSetᶜ := by
    rw [← setOf_not_isMLRandom hμ hV]; ext ω; simp
  rw [this]
  exact (MLTest.measurableSet_failSet _).compl

/-- The random sequences of a computable probability measure have measure one. -/
theorem measure_setOf_isMLRandom [IsProbabilityMeasure μ] (hμ : IsComputableMeasure μ) :
    μ {ω | IsMLRandom μ ω} = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_setOf_isMLRandom hμ)]
  exact ae_iff.1 (ae_isMLRandom hμ)

/-- **Martin-Löf random sequences exist**, for every computable probability measure. -/
theorem exists_isMLRandom [IsProbabilityMeasure μ] (hμ : IsComputableMeasure μ) :
    ∃ ω, IsMLRandom μ ω := by
  by_contra h
  have : {ω | IsMLRandom μ ω} = ∅ := by
    ext ω; simpa using fun hω => h ⟨ω, hω⟩
  have h1 := measure_setOf_isMLRandom hμ
  rw [this, measure_empty] at h1
  exact zero_ne_one h1

end Main

/-! ### The fair coin -/

section FairCoin

variable {U : MonoMachine Bool} {V : PrefixMachine (List Bool)} {ω : Tape}

theorem tapeMeasure_cyl_take (ω : Tape) (n : ℕ) : tapeMeasure (cyl (ω.take n)) = 2⁻¹ ^ n := by
  rw [tapeMeasure_cyl, Tape.length_take]

/-- **Levin–Schnorr, prefix complexity.** A sequence is Martin-Löf random for the fair coin iff
`K (ω₁…ₙ) ≥ n - c` for some `c` and all `n`. -/
theorem isMLRandom_iff_KP (hV : V.Optimal) :
    IsMLRandom tapeMeasure ω ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ V.KP (ω.take n) + c := by
  have := (levin_schnorr isComputableMeasure_tapeMeasure (universalMachine_universal Bool) hV
    ω).out 1 4
  simpa only [tapeMeasure_cyl_take, twoPowNeg_le_two_pow_mul_iff] using this

/-- **Levin–Schnorr, monotone complexity.** A sequence is Martin-Löf random for the fair coin iff
`Km (ω₁…ₙ) ≥ n - c` for some `c` and all `n`. -/
theorem isMLRandom_iff_Km (hU : Universal U) :
    IsMLRandom tapeMeasure ω ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ Km U (ω.take n) + c := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  have := (levin_schnorr isComputableMeasure_tapeMeasure hU hV ω).out 1 3
  simpa only [tapeMeasure_cyl_take, twoPowNeg_le_two_pow_mul_iff] using this

/-- **Levin–Schnorr, a priori probability** (Levin). A sequence is Martin-Löf random for the
fair coin iff `M (ω₁…ₙ) ≤ 2^c * 2⁻ⁿ` for some `c` and all `n`. -/
theorem isMLRandom_iff_M (hU : Universal U) :
    IsMLRandom tapeMeasure ω ↔ ∃ c : ℕ, ∀ n : ℕ, M U (ω.take n) ≤ 2 ^ c * 2⁻¹ ^ n := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  have := (levin_schnorr isComputableMeasure_tapeMeasure hU hV ω).out 1 2
  simpa only [tapeMeasure_cyl_take] using this

/-- Along a random sequence monotone complexity is the length up to an additive constant, and
this characterises randomness. -/
theorem isMLRandom_iff_Km_two_sided (hU : Universal U) :
    IsMLRandom tapeMeasure ω ↔
      ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ Km U (ω.take n) + c ∧ Km U (ω.take n) ≤ n + c := by
  rw [isMLRandom_iff_Km hU]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := hU.Km_take_le
    refine ⟨max c c', fun n => ⟨(hc n).trans (add_le_add_right ?_ _), ?_⟩⟩
    · exact_mod_cast le_max_left c c'
    · have := hc' (ω.take n)
      rw [Tape.length_take] at this
      exact this.trans (add_le_add_right (by exact_mod_cast le_max_right c c') _)
  · rintro ⟨c, hc⟩
    exact ⟨c, fun n => (hc n).1⟩

/-- On the machine whose only program is the empty one, with output `a`, every other object has
infinite complexity. -/
theorem PrefixMachine.KP_pure_of_ne {α : Type} [Primcodable α] {a x : α} (h : x ≠ a) :
    (PrefixMachine.pure a).KP x = ⊤ := by
  rw [PrefixMachine.KP]
  convert sInf_empty
  rw [Set.image_eq_empty]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, PrefixMachine.pure]
  split_ifs <;> simp [h]

/-- Random sequences for the fair coin exist. -/
theorem exists_isMLRandom_tapeMeasure : ∃ ω, IsMLRandom tapeMeasure ω :=
  exists_isMLRandom isComputableMeasure_tapeMeasure

/-- **Optimality of the prefix machine cannot be dropped.** On the machine whose only program is
the empty one, the constant sequence satisfies the complexity bound with `c = 0`, but it is not
random. -/
theorem not_levin_schnorr_of_not_optimal :
    (∀ n : ℕ, (n : ℕ∞) ≤
        (PrefixMachine.pure ([] : List Bool)).KP (Tape.take (fun _ => false) n) + (0 : ℕ)) ∧
      ¬IsMLRandom tapeMeasure fun _ => false := by
  refine ⟨fun n => ?_, not_isMLRandom_const false⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hne : Tape.take (fun _ => false) n ≠ [] := fun h => by
      have := congrArg List.length h
      rw [Tape.length_take] at this
      simp at this
      omega
    have := PrefixMachine.KP_pure_of_ne hne
    rw [this]
    simp

/-- **Universality of the monotone machine cannot be dropped.** The copying machine has
`M (ω₁…ₙ) = 2⁻ⁿ` along every sequence, so the constant sequence satisfies Levin's bound with
`c = 0`, but it is not random. -/
theorem not_levin_schnorr_of_not_universal :
    (∀ n : ℕ, M copyMachine (Tape.take (fun _ => false) n) ≤
        2 ^ 0 * tapeMeasure (cyl (Tape.take (fun _ => false) n))) ∧
      ¬IsMLRandom tapeMeasure fun _ => false :=
  ⟨fun n => by rw [M_copyMachine, tapeMeasure_cyl, pow_zero, one_mul], not_isMLRandom_const false⟩

end FairCoin

/-! ### A computable measure that is not the fair coin -/

section Dirac

theorem Tape.take_const_false (n : ℕ) : Tape.take (fun _ => false) n = List.replicate n false := by
  rw [Tape.take_eq_map_range]
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp

theorem dirac_cyl (σ : List Bool) :
    Measure.dirac (fun _ => false : Tape) (cyl σ) =
      if σ = List.replicate σ.length false then 1 else 0 := by
  have hmem : (fun _ => false : Tape) ∈ cyl σ ↔ σ = List.replicate σ.length false := by
    change Tape.take (fun _ => false) σ.length = σ ↔ _
    rw [Tape.take_const_false, eq_comm]
  by_cases h : σ = List.replicate σ.length false
  · rw [ite_eq_left h, Measure.dirac_apply_of_mem (hmem.2 h)]
  · rw [ite_eq_right h, Measure.dirac_apply' _ (measurableSet_cyl σ),
      Set.indicator_of_notMem (mt hmem.1 h)]

/-- The point mass at the constant sequence is a computable measure. -/
theorem isComputableMeasure_dirac : IsComputableMeasure (Measure.dirac fun _ => false) := by
  have hq : Computable₂ fun (σ : List Bool) (_ : ℕ) =>
      (bif decide (σ = List.replicate σ.length false) then 1 else 0, (1 : ℕ)) :=
    ((Primrec.cond (Primrec.eq.decide.comp Primrec.id
      (KraftChaitin.primrec_replicate_false.comp Primrec.list_length))
      (Primrec.const 1) (Primrec.const 0)).pair (Primrec.const 1)).comp Primrec.fst
      |>.to_comp.to₂
  have hval : ∀ σ : List Bool, Measure.dirac (fun _ => false : Tape) (cyl σ) =
      ((bif decide (σ = List.replicate σ.length false) then 1 else 0 : ℕ) : ℝ≥0∞) /
        ((1 : ℕ) : ℝ≥0∞) := fun σ => by
    rw [dirac_cyl]
    by_cases h : σ = List.replicate σ.length false
    · rw [ite_eq_left h, decide_eq_true h]; simp
    · rw [ite_eq_right h, decide_eq_false h]; simp
  refine ⟨⟨_, hq, fun σ => monotone_const, fun σ => ?_⟩,
    ⟨_, hq, fun σ n => one_ne_zero, fun σ => ?_⟩⟩
  · change Measure.dirac (fun _ => false : Tape) (cyl σ) = _
    rw [hval, iSup_const]
  · change Measure.dirac (fun _ => false : Tape) (cyl σ) = _
    rw [hval, iInf_const]

/-- **Randomness depends on the measure.** For the point mass at the constant sequence, that
sequence, which is computable and so not random for the fair coin (`not_isMLRandom_const`), is
the only random one. -/
theorem isMLRandom_dirac_iff {ω : Tape} :
    IsMLRandom (Measure.dirac fun _ => false) ω ↔ ω = fun _ => false := by
  have key : ∀ ω' : Tape, IsMLRandom (Measure.dirac fun _ => false) ω' → ω' = fun _ => false := by
    intro ω' hr
    by_contra hne
    obtain ⟨n, hn⟩ : ∃ n, ω' n ≠ false := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    refine not_isMLRandom_of_measure_cyl_eq_zero (k := n + 1) ?_ hr
    rw [dirac_cyl]
    refine ite_eq_right fun heq => ?_
    rw [Tape.length_take] at heq
    have := congrArg (fun l : List Bool => l.getI n) heq
    simp only [Tape.take_succ, List.replicate_succ'] at this
    rw [List.getI_eq_getElem _ (by simp [Tape.length_take]),
      List.getI_eq_getElem _ (by simp)] at this
    simp [Tape.length_take] at this
    exact hn this
  refine ⟨key ω, fun h => ?_⟩
  obtain ⟨ω', hω'⟩ := exists_isMLRandom isComputableMeasure_dirac
  obtain rfl := key ω' hω'
  rw [h]
  exact hω'

end Dirac

/-! ### Non-random sequences are eventually compressible (monotone complexity)

For the fair coin there is no middle ground: along a Martin-Löf random sequence
`Km (ω₁…ₙ) = n + O(1)` (`isMLRandom_iff_Km_two_sided`), and along a sequence that is not random
`n - Km (ω₁…ₙ) → ∞`, not merely `sup = ∞` (`eventually_Km_take_add_le`;
Shen–Uspensky–Vereshchagin, Theorem 93). -/

section Dichotomy

open Filter Encodable

/-! ### A prefix program followed by a literal copy -/

namespace PrefixMachine

variable (V : PrefixMachine (List Bool))

/-- Read a program of `V`, write its output, then copy the rest of the input. -/
noncomputable def thenCopyRun (p : List Bool) : List Bool :=
  (V.cand p (V.idx p)).elim [] fun y => y ++ p.drop (V.idx p)

theorem thenCopyRun_of_cand {p : List Bool} {j : ℕ} {y : List Bool} (hj : j ≤ p.length)
    (h : V.cand p j = some y) : V.thenCopyRun p = y ++ p.drop j := by
  have hs : (V.cand p (V.idx p)).isSome := Nat.findGreatest_spec (P := fun j =>
    (V.cand p j).isSome) hj (by simp [h])
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hs
  have hidx : V.idx p = j := V.cand_unique (Nat.findGreatest_le _) hj hy' h
  rw [thenCopyRun, hidx, h]
  rfl

theorem thenCopyRun_mono (p p' : List Bool) (hpp : p <+: p') :
    V.thenCopyRun p <+: V.thenCopyRun p' := by
  rcases h : V.cand p (V.idx p) with - | y
  · rw [thenCopyRun, h]; exact List.nil_prefix
  · have hj : V.idx p ≤ p.length := Nat.findGreatest_le _
    rw [V.thenCopyRun_of_cand hj h,
      V.thenCopyRun_of_cand (hj.trans hpp.length_le) (V.cand_mono hj hpp h)]
    obtain ⟨t, rfl⟩ := hpp
    rw [List.drop_append_of_le_length hj, ← List.append_assoc]
    exact List.prefix_append _ _

theorem thenCopyRun_primrec : Primrec V.thenCopyRun := by
  have hidx : Primrec V.idx :=
    Primrec.nat_findGreatest Primrec.list_length
      (Primrec.primrecPred ((Primrec.option_isSome.comp V.cand_primrec).of_eq fun _ => by simp))
  refine (Primrec.option_casesOn (V.cand_primrec.comp (Primrec.id.pair hidx)) (Primrec.const [])
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_drop.comp (hidx.comp Primrec.fst) Primrec.fst)).to₂).of_eq fun p => ?_
  rw [thenCopyRun]
  dsimp only [id]
  rcases V.cand p (V.idx p) <;> rfl

/-- The monotone machine that reads a program of `V`, writes its output and then copies its
input. -/
noncomputable def thenCopy : MonoMachine Bool where
  run := V.thenCopyRun
  mono := V.thenCopyRun_mono
  comp := V.thenCopyRun_primrec.to_comp

/-- A program for `x` followed by `z` is a cylinder program for `x ++ z`. -/
theorem describes_thenCopy {q x : List Bool} (h : x ∈ V.run q) (z : List Bool) :
    Describes V.thenCopy (q ++ z) (x ++ z) := by
  intro ω hω
  have hmem : encode x ∈ Nat.Partrec.Code.eval V.code (encode q) := by
    rw [eval_code]; exact Part.mem_map _ h
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hmem
  rw [List.length_append] at hω
  set N := max s (q.length + z.length) with hN
  refine ⟨N, ?_⟩
  have hpl : (ω.take N).length = N := Tape.length_take _ _
  have hqz : (ω.take N).take (q.length + z.length) = q ++ z := by
    rw [Tape.take_take _ (le_max_right _ _), hω]
  have htake : (ω.take N).take q.length = q := by
    have := congrArg (List.take q.length) hqz
    rwa [List.take_take, min_eq_left (Nat.le_add_right _ _), List.take_left' rfl] at this
  have hc : V.cand (ω.take N) q.length = some x := by
    rw [cand, hpl, htake, Option.bind_eq_some_iff]
    exact ⟨_, Nat.Partrec.Code.evaln_mono (le_max_left _ _) hs, encodek _⟩
  have hqN : q.length ≤ N := (Nat.le_add_right _ _).trans (le_max_right _ _)
  change x ++ z <+: V.thenCopyRun _
  rw [V.thenCopyRun_of_cand (by rw [hpl]; exact hqN) hc]
  refine (List.prefix_append_right_inj x).2 ?_
  have hz : ((ω.take N).drop q.length).take z.length = z := by
    rw [List.take_drop, hqz, List.drop_left' rfl]
  rw [← hz]
  exact List.take_prefix _ _

theorem Km_thenCopy_le {q x : List Bool} (h : x ∈ V.run q) (z : List Bool) :
    Km V.thenCopy (x ++ z) ≤ ((q.length + z.length : ℕ) : ℕ∞) := by
  have := Km_le_of_describes (V.describes_thenCopy h z)
  rwa [List.length_append] at this

end PrefixMachine

/-! ### Non-random sequences have unbounded deficiency, eventually -/

theorem add_le_of_two_pow_mul_le {n L c : ℕ} {k : ℕ∞}
    (h : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ L ≤ 2 ^ c * twoPowNeg k) : k + n ≤ L + c := by
  induction k using ENat.recTopCoe with
  | top => simp [twoPowNeg_top] at h
  | coe j =>
    rw [twoPowNeg_coe] at h
    have hcancel : ∀ x : ℝ≥0∞, 2⁻¹ ^ n * (2 ^ n * x) = x := fun x => by
      rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]
    have h' := mul_le_mul_right h ((2⁻¹ : ℝ≥0∞) ^ n)
    rw [hcancel, mul_left_comm, ← pow_add, add_comm n j] at h'
    have := (twoPowNeg_le_two_pow_mul_iff (k := (L : ℕ∞)) (c := c) (n := j + n)).1
      (by rwa [twoPowNeg_coe])
    exact_mod_cast this

variable {U : MonoMachine Bool} {ω : Tape}

/-- **The coding half for monotone complexity, with a tail.** For every Martin-Löf test for the
fair coin there is a constant `d` such that every sequence `ω` failing the test has, for each `n`,
a position from which on `Km (ω₁…ₖ) ≤ k - n + d`. -/
theorem MLTest.exists_forall_Km_take_add_le (T : MLTest tapeMeasure) (hU : Universal U) :
    ∃ d : ℕ, ∀ ω ∈ T.failSet, ∀ n : ℕ, ∃ k₀, ∀ k, k₀ ≤ k →
      Km U (ω.take k) + n ≤ ((k + d : ℕ) : ℕ∞) := by
  have hlsc := T.lowerSemicomputable_weight isComputableMeasure_tapeMeasure.lower
  set W := (PrefixMachine.ofSemimeasure hlsc).bind
    ((Prod.snd : ℕ × List Bool → List Bool) : ℕ × List Bool →. List Bool) Computable.snd with hW
  obtain ⟨c, hc⟩ := hU.Km_le W.thenCopy
  refine ⟨c + 2, fun ω hω n => ?_⟩
  have hmem : ω ∈ cover {τ | T.minHit (2 * n + 1) τ = true} := by
    rw [T.cover_minHit]; exact T.mem_failSet.1 hω _
  obtain ⟨τ, hτ, hωτ⟩ := mem_cover.1 hmem
  have hw : T.weight (n, τ) = 2 ^ n * 2⁻¹ ^ τ.length := by
    have : T.minHit (2 * n + 1) τ = true := hτ
    simp [MLTest.weight, this, tapeMeasure_cyl]
  have h1 := PrefixMachine.le_twoPowNeg_KP_ofSemimeasure hlsc T.tsum_weight_le_one (n, τ)
  rw [hw, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num] at h1
  have h2 : W.KP τ + n ≤ τ.length + (2 : ℕ) :=
    (add_le_add_left ((PrefixMachine.ofSemimeasure hlsc).KP_bind_le Computable.snd
      (Part.mem_some _)) _).trans (add_le_of_two_pow_mul_le h1)
  have hfin : W.KP τ ≠ ⊤ := by
    intro htop
    rw [htop] at h2
    simp at h2
  obtain ⟨q, hq, hql⟩ := W.exists_eq_KP hfin
  rw [← hql] at h2
  have h2' : q.length + n ≤ τ.length + 2 := by exact_mod_cast h2
  refine ⟨τ.length, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Tape.take_add, hωτ]
  have h3 := (hc (τ ++ (Tape.shift τ.length ω).take m)).trans
    (add_le_add_left (W.Km_thenCopy_le hq _) _)
  rw [Tape.length_take] at h3
  calc Km U (τ ++ (Tape.shift τ.length ω).take m) + n
      ≤ ((q.length + m : ℕ) : ℕ∞) + c + n := add_le_add_left h3 _
    _ ≤ ((τ.length + m + (c + 2) : ℕ) : ℕ∞) := by
        have : q.length + m + c + n ≤ τ.length + m + (c + 2) := by omega
        exact_mod_cast this

/-- **Non-random sequences are eventually compressible by any amount** (monotone complexity;
Shen–Uspensky–Vereshchagin, Theorem 93, for the fair coin). If `ω` is not Martin-Löf random then
`k - Km (ω₁…ₖ) → ∞`. -/
theorem eventually_Km_take_add_le (hU : Universal U) (h : ¬IsMLRandom tapeMeasure ω) (n : ℕ) :
    ∀ᶠ k in atTop, Km U (ω.take k) + n ≤ k := by
  rw [IsMLRandom] at h
  push Not at h
  obtain ⟨T, hT⟩ := h
  obtain ⟨d, hd⟩ := T.exists_forall_Km_take_add_le hU
  obtain ⟨k₀, hk₀⟩ := hd ω hT (n + d)
  refine eventually_atTop.2 ⟨k₀, fun k hk => ?_⟩
  have := hk₀ k hk
  rw [Nat.cast_add, Nat.cast_add, ← add_assoc] at this
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top d)).1 this

/-- The same for the a priori probability: if `ω` is not random then
`M (ω₁…ₖ) / 2⁻ᵏ → ∞`. -/
theorem eventually_two_pow_mul_le_M_take (hU : Universal U) (h : ¬IsMLRandom tapeMeasure ω)
    (n : ℕ) : ∀ᶠ k in atTop, 2 ^ n * 2⁻¹ ^ k ≤ M U (ω.take k) := by
  filter_upwards [eventually_Km_take_add_le hU h n] with k hk
  calc (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ k = 2 ^ n * twoPowNeg (k : ℕ∞) := by rw [twoPowNeg_coe]
    _ ≤ 2 ^ n * twoPowNeg (Km U (ω.take k) + n) := mul_le_mul_right (twoPowNeg_antitone hk) _
    _ = twoPowNeg (Km U (ω.take k)) := two_pow_mul_twoPowNeg_add _ _
    _ ≤ M U (ω.take k) := twoPowNeg_Km_le_M U _

end Dichotomy

end SOA.Solomonoff

#print axioms SOA.Solomonoff.levin_schnorr
#print axioms SOA.Solomonoff.isMLRandom_iff_KP
#print axioms SOA.Solomonoff.isMLRandom_iff_Km
#print axioms SOA.Solomonoff.isMLRandom_iff_M
#print axioms SOA.Solomonoff.MLTest.failSet_subset_universalTest
#print axioms SOA.Solomonoff.measure_setOf_isMLRandom
#print axioms SOA.Solomonoff.isMLRandom_dirac_iff
#print axioms SOA.Solomonoff.eventually_Km_take_add_le
