import SOA.Solomonoff.Randomness.LevinSchnorr
import SOA.Solomonoff.Muller.Emergence

/-!
# Solomonoff prediction on Martin-Löf random sequences

Solomonoff's theorem says that the predictions of a universal `M` converge to those of a
computable measure `μ` on a set of sequences of `μ`-measure one. Does it hold on *every*
`μ`-random sequence? Hutter and Muchnik showed that it does not, for some universal semimeasure;
Lattimore and Hutter, that it does not for any universal mixture. This file proves the positive
half on a measure-one set of random sequences, and the negative half, in the form of
Lattimore–Hutter's Theorem 3, for the semimeasure `M U` of *every* universal monotone machine.

## Main definitions

* `hmSeq U`: the Hutter–Muchnik sequence of `U`, defined by `αₙ = 0` iff
  `M U (α₁…αₙ₋₁0) ≤ 2⁻ⁿ`.
* `residualAfter U c`: the part of `M U` not due to the tapes beginning with `c`.
* `hmNu U`: `M U` restricted to the words that follow the rule of the sequence.

## Main results

* `Universal.ae_isMLRandom_and_mergesAlong`: **positive half**. For a computable probability
  measure `P`, `P`-almost every sequence is `P`-random and has the predictions of `M U` for the
  next `k` bits merge with those of `P`, uniformly in `k`. `Universal.ae_isMLRandom_and_tendsto`
  is the fair-coin instance.
* `M_hmWord_le`, `Universal.isMLRandom_hmSeq`: Hutter–Muchnik's eq. (5), `M U (α₁…αₙ) ≤ 2⁻ⁿ`;
  hence `α` is Martin-Löf random for the fair coin.
* `Simulates.M_eq_add`: `M U = 2^{-|c|} * M T + residualAfter U c` when `U` simulates `T`
  after `c`.
* `Universal.exists_M_hmWord_add_le`, `Universal.frequently_cond_add_le`: **negative half**. At
  each of the infinitely many zeros of `α` the predictions of `M U` for the two possible next
  bits sum to at most `1 - 2⁻ᵏ`, for a `k` depending only on `U`.
* `Universal.exists_isMLRandom_not_tendsto_bit`: for every universal `U` there is a Martin-Löf
  random sequence along which the one-bit predictions of `M U` do not both converge to `1/2`
  (`Universal.exists_isMLRandom_not_tendsto` is the consequence for continuations of all lengths).

## References

* M. Hutter, A. Muchnik, *On semimeasures predicting Martin-Löf random sequences*, Theoretical
  Computer Science 382 (2007), 247–261, arXiv:0708.2319. (Conference version: *Universal
  convergence of semimeasures on individual random sequences*, ALT 2004, arXiv:cs/0407057.)
* T. Lattimore, M. Hutter, *On Martin-Löf convergence of Solomonoff's mixture*, TAMC 2013, LNCS
  7876, 212–223.
* I. Wood, P. Sunehag, M. Hutter, *(Non-)equivalence of universal priors*, arXiv:1111.3854
  (2011), Theorem 14.

## Fidelity: what is and is not known, and what is proved here

* **Hutter–Muchnik, Theorem 6.** "There exists a universal semimeasure `M` and a computable
  measure `μ` and a `μ`.M.L.-random sequence `α`, such that
  `M(αₙ|α₍<n₎) ↛ μ(αₙ|α₍<n₎)` for `n → ∞`." This is on-sequence non-convergence, for *some*
  universal lower semicomputable semimeasure; they add "We do not know whether Theorem 6 holds
  for all universal semimeasures." **Proved** in `SOA.Solomonoff.Randomness.OnSequence`
  (`Universal.exists_universal_isMLRandom_not_tendsto_cond`), by their constructive proof, with
  `μ = λ` and for a universal semimeasure that is `M U'` of a universal monotone machine `U'`
  dominating any given universal `U` up to the factor `8`.
* **Hutter–Muchnik, eq. (4)–(5).** The sequence `αₙ = 0` if `M(α₍<n₎0) ≤ 2⁻ⁿ`, `αₙ = 1` else,
  satisfies `M(α₁…ₙ) ≤ 2⁻ⁿ` for all `n`, "i.e. `α` is `λ`.M.L.-random". **Proved**:
  `M_hmWord_le`, `Universal.isMLRandom_hmSeq` (with randomness in the sense of Martin-Löf tests,
  through `isMLRandom_iff_M`).
* **Lattimore–Hutter, Theorem 3.** "Let `M` be a universal mixture. Then there exists a
  `λ`-random `α` such that `lim ∑_b (M(b|α₍<n₎) - 1/2)² ≠ 0`." **Proved** for `M U` with `U` any
  universal monotone machine in the sense of this development (`Universal`: `U` simulates every
  monotone machine after some prefix): `Universal.exists_isMLRandom_not_tendsto_bit` (the two
  one-bit predictions do not both tend to `1/2`, which is the source's `lim ∑_b (…)² ≠ 0` read,
  as in its proof, as "does not converge to `0`"), with the
  quantitative form `Universal.frequently_cond_add_le` (`M(0|α₍<n₎) + M(1|α₍<n₎) ≤ 1 - 2⁻ᵏ` at
  every zero of `α`; this is their inequality (4) together with the lower bound on
  `M(1|α₍<n₎)`). Their proof uses that `M = ∑ wᵢ νᵢ` is a mixture containing the restricted
  semimeasure `ν`; here the mixture is replaced by the decomposition
  `M U = 2^{-|c|} * M T + residualAfter U c` for a machine `T` with `M T = ν`, which is all the
  argument needs. Wood–Sunehag–Hutter, Theorem 14, show that the semimeasures of universal monotone
  machines (in their sense, with a prefix code of machine indices) are exactly the universal
  mixtures.
* **Lattimore–Hutter, Theorem 4** (on-sequence: "there exists a `λ`-random `α` such that
  `lim M(αₙ|α₍<n₎) ≠ 1/2`", for every universal mixture). **Not formalised.** What is proved here
  is off-sequence: the predictive distribution fails to converge because it leaks mass at the
  zeros of `α`; whether the probability given to the bit that actually occurs converges is not
  decided by this argument. The on-sequence failure for *some* universal machine (Hutter–Muchnik,
  Theorem 6) is `SOA.Solomonoff.Randomness.OnSequence`; for *every* universal machine it is open
  here.
* **Open** (Lattimore–Hutter, "Open Problems"): whether some universal lower semicomputable
  semimeasure that is not a mixture converges on all `λ`-random sequences. Known positive
  results that are **not formalised**: Hutter–Muchnik, Theorem 11 (a non-universal enumerable
  semimeasure `W` that converges on every `μ`-random sequence, for every computable `μ`).
* **The positive half.** Solomonoff's theorem with probability one, in the strong form of
  merging for all horizons from `SOA.Solomonoff.Muller.Emergence`, holds on a set of random
  sequences of measure one, because the random sequences themselves have measure one
  (`ae_isMLRandom`). So convergence can fail only on a null set of random sequences, and the
  negative half shows that this null set is never empty.
* **Negative test and non-vacuity.** The two halves are each other's negative test: the
  statement "for all random `ω`, the predictions converge" is refuted for every universal `U`,
  and universal machines exist (`exists_universal_isMLRandom_not_tendsto`).
-/

open MeasureTheory Set Filter Topology InformationTheory
open scoped ENNReal

namespace SOA.Solomonoff

variable {U T : MonoMachine Bool}

/-! ### A universal machine as a mixture with a residual -/

/-- The part of `M U h` not due to the tapes beginning with `c`. (The one-code case of
`SOA.Stream.residual`, which lives in a layer above this one.) -/
noncomputable def residualAfter (U : MonoMachine Bool) (c h : List Bool) : ℝ≥0∞ :=
  tapeMeasure (Produces U h \ cyl c)

/-- If `U` simulates `T` after `c`, then `M U = 2^{-|c|} * M T + residualAfter U c`. -/
theorem Simulates.M_eq_add {c : List Bool} (hs : Simulates U T c) (h : List Bool) :
    M U h = 2⁻¹ ^ c.length * M T h + residualAfter U c h := by
  have hset : Produces U h ∩ cyl c =
      {ω | ω.take c.length = c ∧ Tape.shift c.length ω ∈ Produces T h} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, (hs (Tape.shift c.length ω) h).1 ?_⟩
      rwa [Tape.prepend_shift_of_take_eq h2]
    · rintro ⟨h1, h2⟩
      have := (hs (Tape.shift c.length ω) h).2 h2
      rw [Tape.prepend_shift_of_take_eq h1] at this
      exact ⟨this, h1⟩
  rw [M, M, residualAfter, ← measure_inter_add_sdiff (Produces U h) (measurableSet_cyl c), hset,
    tapeMeasure_take_eq_shift_mem rfl (measurableSet_produces T h)]

theorem residualAfter_add_le (U : MonoMachine Bool) (c x : List Bool) :
    residualAfter U c (x ++ [false]) + residualAfter U c (x ++ [true]) ≤
      residualAfter U c x := by
  rw [residualAfter, residualAfter, residualAfter, ← measure_union
    ((Produces.disjoint_singleton U x Bool.false_ne_true).mono sdiff_subset sdiff_subset)
    ((measurableSet_produces U _).diff (measurableSet_cyl c))]
  refine measure_mono (union_subset ?_ ?_) <;>
    exact sdiff_subset_sdiff_left (Produces.mono (List.prefix_append _ _))

theorem M_append_false_add_true_le (U : MonoMachine Bool) (x : List Bool) :
    M U (x ++ [false]) + M U (x ++ [true]) ≤ M U x := by
  have := sum_M_append_singleton_le U x Finset.univ
  rwa [Fintype.sum_bool, add_comm] at this

/-! ### The sequence of Hutter and Muchnik -/

/-- The initial segments of the Hutter–Muchnik sequence of `U`: the next bit is `1` exactly when
appending `0` would give a word whose a priori probability exceeds its fair-coin measure. -/
noncomputable def hmWord (U : MonoMachine Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    open Classical in hmWord U n ++ [decide (2⁻¹ ^ (n + 1) < M U (hmWord U n ++ [false]))]

/-- **The Hutter–Muchnik sequence** of `U`, "the lexicographically first" sequence along which
`M U (α₁…αₙ) ≤ 2⁻ⁿ`: `αₙ = 0` if `M U (α₁…αₙ₋₁0) ≤ 2⁻ⁿ`, and `αₙ = 1` otherwise. -/
noncomputable def hmSeq (U : MonoMachine Bool) : Tape := fun n =>
  open Classical in decide (2⁻¹ ^ (n + 1) < M U (hmWord U n ++ [false]))

theorem hmWord_succ (U : MonoMachine Bool) (n : ℕ) :
    hmWord U (n + 1) = hmWord U n ++ [hmSeq U n] := rfl

theorem hmSeq_take (U : MonoMachine Bool) (n : ℕ) : (hmSeq U).take n = hmWord U n := by
  induction n with
  | zero => simp [Tape.take, hmWord]
  | succ n ih => rw [Tape.take_succ, ih, hmWord_succ]

theorem length_hmWord (U : MonoMachine Bool) (n : ℕ) : (hmWord U n).length = n := by
  rw [← hmSeq_take, Tape.length_take]

theorem hmSeq_eq_true_iff {n : ℕ} :
    hmSeq U n = true ↔ 2⁻¹ ^ (n + 1) < M U (hmWord U n ++ [false]) := by
  simp [hmSeq]

/-- Hutter–Muchnik, eq. (5): `M U (α₁…αₙ) ≤ 2⁻ⁿ` for all `n`. -/
theorem M_hmWord_le (U : MonoMachine Bool) (n : ℕ) : M U (hmWord U n) ≤ 2⁻¹ ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact M_le_one U _
  | succ n ih =>
    rw [hmWord_succ]
    rcases hb : hmSeq U n with - | -
    · exact not_lt.1 fun h => by simp [hmSeq_eq_true_iff.2 h] at hb
    · have hlt := hmSeq_eq_true_iff.1 hb
      have hsum := (M_append_false_add_true_le U (hmWord U n)).trans ih
      rw [← KraftChaitin.inv_two_pow_succ_add_self n] at hsum
      by_contra hgt
      rw [not_le] at hgt
      exact absurd hsum (not_le.2 (ENNReal.add_lt_add hlt hgt))

/-- **The Hutter–Muchnik sequence of a universal machine is Martin-Löf random** (with
randomness deficiency `0` in Levin's form). -/
theorem Universal.isMLRandom_hmSeq (hU : Universal U) : IsMLRandom tapeMeasure (hmSeq U) :=
  (isMLRandom_iff_M hU).2 ⟨0, fun n => by simpa [hmSeq_take] using M_hmWord_le U n⟩

/-- A sequence that is eventually constantly `true` is not random. -/
theorem not_isMLRandom_of_eventually_true {ω : Tape} {N : ℕ} (h : ∀ n, N ≤ n → ω n = true) :
    ¬IsMLRandom tapeMeasure ω := by
  have htake : ∀ n, ω.take (N + n) = ω.take N ++ List.replicate n true := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, Tape.take_succ, ih, h _ (Nat.le_add_right N n), List.replicate_succ',
        List.append_assoc]
  have hcomp : Computable fun n => ω.take N ++ List.replicate n true := by
    have hrep : Primrec fun n : ℕ => List.replicate n true :=
      (Primrec.list_map KraftChaitin.primrec_replicate_false
        (Primrec.not.comp Primrec.snd).to₂).of_eq fun n => by simp
    exact (Primrec.list_append.comp (Primrec.const _) hrep).to_comp
  intro hr
  refine hr (MLTest.ofWords _ hcomp fun n => ?_) (mem_iInter.2 fun n => ?_)
  · rw [tapeMeasure_cyl, List.length_append, Tape.length_take, List.length_replicate]
    exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (Nat.le_add_left n N)
  · refine cyl_subset_cover rfl ?_
    change ω ∈ cyl (ω.take N ++ List.replicate n true)
    rw [← htake]
    exact Tape.mem_cyl_take ω _

/-- The Hutter–Muchnik sequence of a universal machine has infinitely many zeros. -/
theorem Universal.frequently_hmSeq_eq_false (hU : Universal U) :
    ∃ᶠ n in atTop, hmSeq U n = false := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra hno
  push Not at hno
  exact not_isMLRandom_of_eventually_true (fun n hn => by simpa using hno n hn)
    hU.isMLRandom_hmSeq

/-! ### The semimeasure that follows the sequence -/

/-- The stage-`s` approximation of `M U z` exceeds `2^{-|z|}`. -/
def stageBig (U : MonoMachine Bool) (s : ℕ) (z : List Bool) : Bool :=
  decide (2 ^ s < prefixCount U z s * 2 ^ z.length)

theorem stageBig_iff {s : ℕ} {z : List Bool} :
    stageBig U s z = true ↔ (2⁻¹ : ℝ≥0∞) ^ z.length < prefixCount U z s * 2⁻¹ ^ s := by
  have h1 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k * 2⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  have e1 : (2 : ℝ≥0∞) ^ z.length * 2 ^ s * 2⁻¹ ^ z.length = ((2 ^ s : ℕ) : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) ^ z.length * 2 ^ s * 2⁻¹ ^ z.length =
      2 ^ s * ((2 : ℝ≥0∞) ^ z.length * 2⁻¹ ^ z.length) by ring, h1]
    push_cast; ring
  have e2 : (2 : ℝ≥0∞) ^ z.length * 2 ^ s * ((prefixCount U z s : ℝ≥0∞) * 2⁻¹ ^ s) =
      ((prefixCount U z s * 2 ^ z.length : ℕ) : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) ^ z.length * 2 ^ s * ((prefixCount U z s : ℝ≥0∞) * 2⁻¹ ^ s) =
      (prefixCount U z s : ℝ≥0∞) * 2 ^ z.length * ((2 : ℝ≥0∞) ^ s * 2⁻¹ ^ s) by ring, h1]
    push_cast; ring
  rw [stageBig, decide_eq_true_eq,
    ← ENNReal.mul_lt_mul_iff_right (a := (2 : ℝ≥0∞) ^ z.length * 2 ^ s) (by simp)
      (ENNReal.mul_ne_top (by simp) (by simp)),
    e1, e2, Nat.cast_lt]

theorem exists_stageBig_iff {z : List Bool} :
    (∃ s, stageBig U s z = true) ↔ (2⁻¹ : ℝ≥0∞) ^ z.length < M U z := by
  simp only [stageBig_iff, M_eq_iSup_prefixCount, lt_iSup_iff]

theorem stageBig_mono {s s' : ℕ} {z : List Bool} (hss : s ≤ s') (h : stageBig U s z = true) :
    stageBig U s' z = true :=
  stageBig_iff.2 ((stageBig_iff.1 h).trans_le (monotone_prefixCount_mul U z hss))

/-- A word *follows the rule* of the Hutter–Muchnik sequence: wherever it has a `1`, appending a
`0` instead would have given a word of a priori probability above its fair-coin measure. -/
def HMGood (U : MonoMachine Bool) (x : List Bool) : Prop :=
  ∀ n < x.length, x.getI n = true → (2⁻¹ : ℝ≥0∞) ^ (n + 1) < M U (x.take n ++ [false])

/-- The stage-`s` approximation of `HMGood`. -/
def goodAt (U : MonoMachine Bool) (s : ℕ) (x : List Bool) : Bool :=
  (List.range x.length).all fun n => !x.getI n || stageBig U s (x.take n ++ [false])

theorem goodAt_iff {s : ℕ} {x : List Bool} :
    goodAt U s x = true ↔
      ∀ n < x.length, x.getI n = true → stageBig U s (x.take n ++ [false]) = true := by
  simp only [goodAt, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine forall₂_congr fun n _ => ?_
  rcases x.getI n with - | - <;> simp

theorem goodAt_mono {s s' : ℕ} {x : List Bool} (hss : s ≤ s') (h : goodAt U s x = true) :
    goodAt U s' x = true :=
  goodAt_iff.2 fun n hn hb => stageBig_mono hss (goodAt_iff.1 h n hn hb)

theorem length_take_append_singleton {x : List Bool} {n : ℕ} (hn : n < x.length) (b : Bool) :
    (x.take n ++ [b]).length = n + 1 := by
  rw [List.length_append, List.length_take, min_eq_left hn.le, List.length_singleton]

theorem hmGood_of_goodAt {s : ℕ} {x : List Bool} (h : goodAt U s x = true) : HMGood U x :=
  fun n hn hb => by
    have := exists_stageBig_iff.1 ⟨s, goodAt_iff.1 h n hn hb⟩
    rwa [length_take_append_singleton hn] at this

theorem HMGood.exists_goodAt {x : List Bool} (h : HMGood U x) : ∃ s, goodAt U s x = true := by
  have hex : ∀ n, n < x.length → x.getI n = true →
      ∃ s, stageBig U s (x.take n ++ [false]) = true := fun n hn hb =>
    exists_stageBig_iff.2 (by rw [length_take_append_singleton hn]; exact h n hn hb)
  classical
  choose! st hst using hex
  refine ⟨(Finset.range x.length).sup st, goodAt_iff.2 fun n hn hb => ?_⟩
  exact stageBig_mono (Finset.le_sup (Finset.mem_range.2 hn)) (hst n hn hb)

theorem hmGood_nil (U : MonoMachine Bool) : HMGood U [] := fun n hn => by simp at hn

theorem hmGood_append_singleton {x : List Bool} {b : Bool} :
    HMGood U (x ++ [b]) ↔
      HMGood U x ∧ (b = true → (2⁻¹ : ℝ≥0∞) ^ (x.length + 1) < M U (x ++ [false])) := by
  have hget : ∀ n, n < x.length → (x ++ [b]).getI n = x.getI n := fun n hn => by
    rw [List.getI_eq_getElem _ (by simp; omega), List.getI_eq_getElem _ hn,
      List.getElem_append_left hn]
  have htake : ∀ n, n ≤ x.length → (x ++ [b]).take n = x.take n := fun n hn => by
    rw [List.take_append_of_le_length hn]
  constructor
  · intro h
    refine ⟨fun n hn hb => ?_, fun hb => ?_⟩
    · have := h n (by simp; omega) (by rwa [hget n hn])
      rwa [htake n hn.le] at this
    · have := h x.length (by simp) (by simp [List.getI_eq_getElem, hb])
      rwa [htake _ le_rfl, List.take_length] at this
  · rintro ⟨h1, h2⟩ n hn hb
    rw [List.length_append, List.length_singleton] at hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hlt | rfl
    · rw [htake n hlt.le]
      exact h1 n hlt (by rwa [← hget n hlt])
    · rw [htake _ le_rfl, List.take_length]
      exact h2 (by simpa [List.getI_eq_getElem] using hb)

/-- The initial segments of the Hutter–Muchnik sequence follow its rule. -/
theorem hmGood_hmWord (U : MonoMachine Bool) (n : ℕ) : HMGood U (hmWord U n) := by
  induction n with
  | zero => exact hmGood_nil U
  | succ n ih =>
    rw [hmWord_succ, hmGood_append_singleton, length_hmWord]
    exact ⟨ih, hmSeq_eq_true_iff.1⟩

/-- Where the sequence has a `0`, the word with a `1` instead breaks the rule. -/
theorem not_hmGood_hmWord_append_true {n : ℕ} (h : hmSeq U n = false) :
    ¬HMGood U (hmWord U n ++ [true]) := fun hg => by
  have := (hmGood_append_singleton.1 hg).2 rfl
  rw [length_hmWord] at this
  rw [hmSeq_eq_true_iff.2 this] at h
  exact absurd h (by simp)

/-- `M U` restricted to the words that follow the rule of the Hutter–Muchnik sequence
(Lattimore–Hutter, proof of Theorem 3). -/
noncomputable def hmNu (U : MonoMachine Bool) (x : List Bool) : ℝ≥0∞ :=
  open Classical in if HMGood U x then M U x else 0

theorem hmNu_of_good {x : List Bool} (h : HMGood U x) : hmNu U x = M U x := ite_eq_left h

theorem hmNu_of_not_good {x : List Bool} (h : ¬HMGood U x) : hmNu U x = 0 := ite_eq_right h

theorem hmNu_le (U : MonoMachine Bool) (x : List Bool) : hmNu U x ≤ M U x := by
  rw [hmNu]; split_ifs <;> simp

theorem hmNu_semimeasure (U : MonoMachine Bool) (x : List Bool) :
    hmNu U (x ++ [false]) + hmNu U (x ++ [true]) ≤ hmNu U x := by
  by_cases h : HMGood U x
  · rw [hmNu_of_good h]
    exact (add_le_add (hmNu_le U _) (hmNu_le U _)).trans (M_append_false_add_true_le U x)
  · rw [hmNu_of_not_good fun hg => h (hmGood_append_singleton.1 hg).1,
      hmNu_of_not_good fun hg => h (hmGood_append_singleton.1 hg).1]
    simp

/-- A computable test that every element of a computable list passes a computable check. -/
theorem computable_list_all {β γ : Type} [Primcodable β] [Primcodable γ] [Inhabited γ]
    {f : β → List γ} {p : β → γ → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun b => (f b).all (p b) :=
  (Primrec.eq.decide.to_comp.comp (Computable.list_countP hf hp)
    (Computable.list_length.comp hf)).of_eq fun b => by
      rw [Bool.eq_iff_iff]; simp [List.countP_eq_length]

theorem computable_stageBig (U : MonoMachine Bool) :
    Computable fun a : ℕ × List Bool => stageBig U a.1 a.2 := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_lt.decide.to_comp.comp
    (hpow.to_comp.comp (Computable.const 2) Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      ((computable_prefixCount U).comp Computable.snd Computable.fst)
      (hpow.to_comp.comp (Computable.const 2) (Computable.list_length.comp Computable.snd)))

theorem computable_goodAt (U : MonoMachine Bool) :
    Computable fun a : ℕ × List Bool => goodAt U a.1 a.2 := by
  refine computable_list_all (f := fun a : ℕ × List Bool => List.range a.2.length)
    (p := fun a n => !a.2.getI n || stageBig U a.1 (a.2.take n ++ [false]))
    (Primrec.list_range.to_comp.comp (Computable.list_length.comp Computable.snd)) ?_
  have hget : Computable fun x : (ℕ × List Bool) × ℕ => x.1.2.getI x.2 :=
    Primrec.list_getI.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
  have htake : Computable fun x : (ℕ × List Bool) × ℕ => x.1.2.take x.2 ++ [false] :=
    Computable.list_append.comp
      (Primrec.list_take.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst))
      (Computable.const [false])
  exact (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hget)
    ((computable_stageBig U).comp
      (Computable.pair (Computable.fst.comp Computable.fst) htake))).to₂

/-- The restricted semimeasure is lower semicomputable. -/
theorem lowerSemicomputable_hmNu (U : MonoMachine Bool) : LowerSemicomputable (hmNu U) := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hq : Computable₂ fun (x : List Bool) (s : ℕ) =>
      bif goodAt U s x then (prefixCount U x s, 2 ^ s) else (0, 1) :=
    (Computable.cond ((computable_goodAt U).comp (Computable.pair Computable.snd Computable.fst))
      (Computable.pair (computable_prefixCount U)
        (hpow.to_comp.comp (Computable.const 2) Computable.snd))
      (Computable.const (0, 1))).to₂
  have hval : ∀ (x : List Bool) (s : ℕ),
      ((prefixCount U x s : ℕ) : ℝ≥0∞) / ((2 ^ s : ℕ) : ℝ≥0∞) = prefixCount U x s * 2⁻¹ ^ s := by
    intro x s
    rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  have hle : ∀ (x : List Bool) (s : ℕ),
      (((bif goodAt U s x then (prefixCount U x s, 2 ^ s) else (0, 1) : ℕ × ℕ).1 : ℕ) : ℝ≥0∞) /
        ((bif goodAt U s x then (prefixCount U x s, 2 ^ s) else (0, 1) : ℕ × ℕ).2 : ℕ) ≤
      prefixCount U x s * 2⁻¹ ^ s := by
    intro x s
    rcases goodAt U s x with - | -
    · simp
    · simp only [Bool.cond_true, hval, le_refl]
  refine ⟨_, hq, fun x s s' hss => ?_, fun x => ?_⟩
  · change (((bif goodAt U s x then (prefixCount U x s, 2 ^ s) else (0, 1) : ℕ × ℕ).1 : ℕ) :
        ℝ≥0∞) / ((bif goodAt U s x then (prefixCount U x s, 2 ^ s) else (0, 1) : ℕ × ℕ).2 : ℕ) ≤
      (((bif goodAt U s' x then (prefixCount U x s', 2 ^ s') else (0, 1) : ℕ × ℕ).1 : ℕ) :
        ℝ≥0∞) / ((bif goodAt U s' x then (prefixCount U x s', 2 ^ s') else (0, 1) : ℕ × ℕ).2 : ℕ)
    rcases h : goodAt U s x with - | -
    · simp
    · simp only [goodAt_mono hss h, Bool.cond_true, hval]
      exact monotone_prefixCount_mul U x hss
  · by_cases hg : HMGood U x
    · obtain ⟨s₀, hs₀⟩ := hg.exists_goodAt
      rw [hmNu_of_good hg, M_eq_iSup_prefixCount]
      refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun s => (hle x s).trans
        (le_iSup (fun n => (prefixCount U x n : ℝ≥0∞) * 2⁻¹ ^ n) s))
      refine le_trans ?_ (le_iSup _ (max s s₀))
      simp only [goodAt_mono (le_max_right s s₀) hs₀, Bool.cond_true, hval]
      exact monotone_prefixCount_mul U x (le_max_left s s₀)
    · rw [hmNu_of_not_good hg]
      refine (ENNReal.iSup_eq_zero.2 fun s => ?_).symm
      rcases h : goodAt U s x with - | -
      · simp
      · exact absurd (hmGood_of_goodAt h) hg

/-- A monotone machine whose semimeasure is `M U` restricted to the words that follow the rule
(Levin's theorem). -/
theorem exists_monoMachine_M_eq_hmNu (U : MonoMachine Bool) :
    ∃ T : MonoMachine Bool, M T = hmNu U :=
  exists_monoMachine_M_eq (lowerSemicomputable_hmNu U)
    (by rw [hmNu_of_good (hmGood_nil U), M_nil]) (hmNu_semimeasure U)

/-! ### Failure of convergence on the Hutter–Muchnik sequence -/

/-- **The leak at the zeros.** If `U` simulates, after `c`, a machine for the restricted
semimeasure, then at every zero of the Hutter–Muchnik sequence the two continuations lose at
least the fraction `2^{-|c|}` of the mass of the continuation `1`. -/
theorem Simulates.M_hmWord_add_le {c : List Bool} (hs : Simulates U T c) (hT : M T = hmNu U)
    {n : ℕ} (hn : hmSeq U n = false) :
    M U (hmWord U n ++ [false]) + M U (hmWord U n ++ [true]) +
      2⁻¹ ^ c.length * M U (hmWord U n ++ [true]) ≤ M U (hmWord U n) := by
  have h0 := hs.M_eq_add (hmWord U n ++ [false])
  have h1 := hs.M_eq_add (hmWord U n ++ [true])
  have hx := hs.M_eq_add (hmWord U n)
  have hgood0 : HMGood U (hmWord U n ++ [false]) := by
    have := hmGood_hmWord U (n + 1)
    rwa [hmWord_succ, hn] at this
  rw [hT, hmNu_of_good hgood0] at h0
  rw [hT, hmNu_of_not_good (not_hmGood_hmWord_append_true hn), mul_zero, zero_add] at h1
  rw [hT, hmNu_of_good (hmGood_hmWord U n)] at hx
  have hr := residualAfter_add_le U c (hmWord U n)
  have hab := M_append_false_add_true_le U (hmWord U n)
  generalize M U (hmWord U n ++ [false]) = a at *
  generalize M U (hmWord U n ++ [true]) = b at *
  generalize M U (hmWord U n) = m at *
  generalize residualAfter U c (hmWord U n ++ [false]) = r0 at *
  generalize residualAfter U c (hmWord U n) = r at *
  calc a + b + 2⁻¹ ^ c.length * b
      = 2⁻¹ ^ c.length * (a + b) + (r0 + b) := by
        conv_lhs => rw [h0]
        ring
    _ ≤ 2⁻¹ ^ c.length * m + r := add_le_add (mul_le_mul_right hab _) (h1 ▸ hr)
    _ = m := hx.symm

/-- **Lattimore–Hutter, Theorem 3, for universal monotone machines.** For every universal
machine `U` there is a `k` such that at every zero of its Hutter–Muchnik sequence `α` the
predictions for the two continuations leak at least the fraction `2^{-k}`:
`M U (α₁…αₙ0) + M U (α₁…αₙ1) + 2^{-k} * M U (α₁…αₙ) ≤ M U (α₁…αₙ)`. -/
theorem Universal.exists_M_hmWord_add_le (hU : Universal U) :
    ∃ k : ℕ, ∀ n, hmSeq U n = false →
      M U (hmWord U n ++ [false]) + M U (hmWord U n ++ [true]) + 2⁻¹ ^ k * M U (hmWord U n) ≤
        M U (hmWord U n) := by
  obtain ⟨T, hT⟩ := exists_monoMachine_M_eq_hmNu U
  obtain ⟨c, hc⟩ := hU T
  obtain ⟨c', hc'⟩ := hU.exists_le_M_take
  refine ⟨c.length + (c' + 1), fun n hn => le_trans ?_ (hc.M_hmWord_add_le hT hn)⟩
  refine add_le_add le_rfl ?_
  rw [pow_add, mul_assoc]
  refine mul_le_mul_right ?_ _
  calc (2⁻¹ : ℝ≥0∞) ^ (c' + 1) * M U (hmWord U n) ≤ 2⁻¹ ^ (c' + 1) * 2⁻¹ ^ n :=
        mul_le_mul_right (M_hmWord_le U n) _
    _ = 2⁻¹ ^ ((hmWord U n ++ [true]).length + c') := by
        rw [List.length_append, length_hmWord, List.length_singleton, ← pow_add]; congr 1; ring
    _ ≤ M U (hmWord U n ++ [true]) := hc' _

theorem M_hmWord_ne_zero (hU : Universal U) (n : ℕ) : M U (hmWord U n) ≠ 0 := by
  obtain ⟨c, hc⟩ := hU.exists_le_M_take
  exact fun h => absurd (h ▸ hc (hmWord U n)) (by simp)

/-- The same in terms of the predictive probabilities: infinitely often the predictions of `M U`
for the next bit of the Hutter–Muchnik sequence sum to at most `1 - 2^{-k}`. -/
theorem Universal.frequently_cond_add_le (hU : Universal U) :
    ∃ k : ℕ, ∃ᶠ n in atTop,
      cond U ((hmSeq U).take n) [false] + cond U ((hmSeq U).take n) [true] + 2⁻¹ ^ k ≤ 1 := by
  obtain ⟨k, hk⟩ := hU.exists_M_hmWord_add_le
  refine ⟨k, hU.frequently_hmSeq_eq_false.mono fun n hn => ?_⟩
  have h0 := M_hmWord_ne_zero hU n
  have hT : M U (hmWord U n) ≠ ⊤ := M_ne_top U _
  rw [hmSeq_take, cond, cond]
  calc M U (hmWord U n ++ [false]) / M U (hmWord U n) +
        M U (hmWord U n ++ [true]) / M U (hmWord U n) + 2⁻¹ ^ k
      = (M U (hmWord U n ++ [false]) + M U (hmWord U n ++ [true]) +
          2⁻¹ ^ k * M U (hmWord U n)) / M U (hmWord U n) := by
        rw [ENNReal.add_div, ENNReal.add_div, mul_div_assoc, ENNReal.div_self h0 hT, mul_one]
    _ ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hk n hn)

/-- **Lattimore–Hutter, Theorem 3, in the one-bit form of the source.** For every universal
monotone machine `U`, its Hutter–Muchnik sequence `α` is Martin-Löf random for the fair coin, yet
the predictions `M U (b | α₁…αₙ)` for the next bit do not both converge to `1/2`; equivalently
`∑_b (M U (b | α₁…αₙ) - 1/2)²` does not tend to `0`. -/
theorem Universal.exists_isMLRandom_not_tendsto_bit (hU : Universal U) :
    ∃ α : Tape, IsMLRandom tapeMeasure α ∧
      ¬∀ b : Bool, Tendsto (fun n => (cond U (α.take n) [b]).toReal) atTop (𝓝 2⁻¹) := by
  refine ⟨hmSeq U, hU.isMLRandom_hmSeq, fun hconv => ?_⟩
  obtain ⟨k, hk⟩ := hU.frequently_cond_add_le
  have hsum := (hconv false).add (hconv true)
  have hlim : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  rw [hlim] at hsum
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
  have hev := hsum.eventually (lt_mem_nhds (sub_lt_self 1 hpos))
  obtain ⟨n, hle, hgt⟩ := (hk.and_eventually hev).exists
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U ((hmSeq U).take n) [false])
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U ((hmSeq U).take n) [true])
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hf, ht⟩) (by simp), ENNReal.toReal_add hf ht,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_one] at h1
  norm_num at h1 hgt
  linarith

/-- **`M U` does not converge on every Martin-Löf random sequence.** For every universal
monotone machine `U`, its Hutter–Muchnik sequence is Martin-Löf random for the fair coin, yet the
predictions of `M U` along it do not converge to those of the fair coin. This is the negation of
the conclusion of `Universal.ae_isMLRandom_and_tendsto` (all continuations `y`); it is weaker than
the one-bit form `Universal.exists_isMLRandom_not_tendsto_bit`, from which it follows. -/
theorem Universal.exists_isMLRandom_not_tendsto (hU : Universal U) :
    ∃ α : Tape, IsMLRandom tapeMeasure α ∧
      ¬∀ y : List Bool,
        Tendsto (fun n => (cond U (α.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length)) := by
  obtain ⟨α, hα, h⟩ := hU.exists_isMLRandom_not_tendsto_bit
  exact ⟨α, hα, fun hconv => h fun b => by simpa using hconv [b]⟩

/-! ### The positive half: convergence on almost every random sequence -/

/-- **Solomonoff's theorem on a set of random sequences of measure one.** For a computable
probability measure `P` and a universal `U`, `P`-almost every sequence is Martin-Löf random for
`P` and has the predictions of `M U` for the next `k` bits merge with those of `P`, uniformly in
`k`. -/
theorem Universal.ae_isMLRandom_and_mergesAlong (hU : Universal U) {P : Measure Tape}
    [IsProbabilityMeasure P] (hP : IsComputableMeasure P) :
    ∀ᵐ z ∂P, IsMLRandom P z ∧
      MergesAlong (fun x => (M U x).toReal) (fun x => (P (cyl x)).toReal) z := by
  have h := Universal.ae_seqMeasure_mergesAlong hP.lower (by simp) (measure_cyl_add P)
    (isBitSemimeasure_M U) (fun _ => le_rfl) hU
  rw [seqMeasure_measure_cyl P] at h
  filter_upwards [h, ae_isMLRandom hP] with z hz hr
  exact ⟨hr, hz.1⟩

/-- For the fair coin: on almost every sequence, which is in particular Martin-Löf random, a
universal `M` comes to give every continuation `y` probability `2^{-|y|}`. -/
theorem Universal.ae_isMLRandom_and_tendsto (hU : Universal U) :
    ∀ᵐ ω ∂tapeMeasure, IsMLRandom tapeMeasure ω ∧ ∀ y : List Bool,
      Tendsto (fun n => (cond U (ω.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length)) := by
  filter_upwards [hU.ae_tendsto_cond_copy_word, ae_isMLRandom isComputableMeasure_tapeMeasure]
    with ω hω hr
  exact ⟨hr, hω⟩

/-- **Non-vacuity**: there is a universal machine, and with it a Martin-Löf random sequence on
which its predictions do not converge, while they converge on almost every sequence. -/
theorem exists_universal_isMLRandom_not_tendsto :
    ∃ U : MonoMachine Bool, Universal U ∧
      (∃ α : Tape, IsMLRandom tapeMeasure α ∧ ¬∀ y : List Bool,
        Tendsto (fun n => (cond U (α.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length))) ∧
      ∀ᵐ ω ∂tapeMeasure, IsMLRandom tapeMeasure ω ∧ ∀ y : List Bool,
        Tendsto (fun n => (cond U (ω.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length)) :=
  ⟨universalMachine Bool, universalMachine_universal Bool,
    (universalMachine_universal Bool).exists_isMLRandom_not_tendsto,
    (universalMachine_universal Bool).ae_isMLRandom_and_tendsto⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.Universal.isMLRandom_hmSeq
#print axioms SOA.Solomonoff.Universal.exists_M_hmWord_add_le
#print axioms SOA.Solomonoff.Universal.exists_isMLRandom_not_tendsto
#print axioms SOA.Solomonoff.Universal.exists_isMLRandom_not_tendsto_bit
#print axioms SOA.Solomonoff.Universal.ae_isMLRandom_and_mergesAlong
#print axioms SOA.Solomonoff.Universal.frequently_cond_add_le
