import SOA.Solomonoff.Randomness.Prediction
import SOA.Solomonoff.Randomness.Omega
import SOA.Solomonoff.Combinators

/-!
# On-sequence non-convergence of a universal semimeasure (Hutter–Muchnik, Theorem 6)

`SOA.Solomonoff.Randomness.Prediction` shows that along the Hutter–Muchnik sequence `α` of a
universal machine `U` the predictive *distribution* of `M U` leaks mass, so the predictions for
the two possible next bits cannot both tend to `1/2` (off-sequence non-convergence). This file
proves the on-sequence statement of Hutter and Muchnik: there is a universal semimeasure whose
prediction of the bit that *actually occurs* does not converge to `1/2` along a Martin-Löf random
sequence. The construction is their constructive proof, carried out for an arbitrary universal
monotone machine `U`: mixing `M U`, with weight `1/8`, with the measure `ν` of the part of the
unit interval to the left of `α` gives the semimeasure `M U'` of another universal machine `U'`,
whose prediction of `αₙ` is at least `7/11` infinitely often.

## Main definitions

* `leftMass α x`: the length of the dyadic interval of `x` lying to the left of the binary real
  `0.α₀α₁…`, i.e. `min (2^{-|x|}) (0.α - 0.x)`. For every `α` it is a measure on words
  (`leftMass_append_false_add_true`).
* `ruleWord P n`: the word of length `n` built by the rule "the next bit is `P (w ++ [0])`"; the
  Hutter–Muchnik words are `ruleWord` of the predicate `2^{-|z|} < M U z` (`hmWord_eq_ruleWord`),
  and their stage approximations are `ruleWord (stageBig U s)` (Hutter–Muchnik's `αᵗ`).
* `mixEighth U V`: the machine that runs `U` after the prefix `000` and `V` after any other
  three bits, so `M (mixEighth U V) = M U / 8 + 7 M V / 8` (`M_mixEighth`).

## Main results

* `lowerSemicomputable_leftMass_hmSeq`: the binary real of the Hutter–Muchnik sequence is
  left-c.e. (the stage words increase lexicographically, `wordNum_ruleWord_le`), so `ν` is lower
  semicomputable, and Levin's theorem gives a machine `V` with `M V = ν` off the empty word.
* `leftMass_take_append_true`, `le_leftMass_take_succ`: at a `0` of `α` followed by a `1`, `ν`
  gives the continuation `1` mass `0` while keeping mass at least `2^{-(n+2)}` on `α₁…αₙ₊₁`.
* `Universal.exists_universal_frequently_le_cond`: for every universal `U` there is a universal
  `U'` with `M U' ≥ M U / 8` such that `M U' (αₙ | α₍<n₎) ≥ 7/11` for infinitely many `n`, along
  the Hutter–Muchnik sequence `α` of `U`.
* `Universal.exists_universal_isMLRandom_not_tendsto_cond`: **Hutter–Muchnik, Theorem 6**, with
  the uniform measure: there is a universal `U'` and a Martin-Löf random `α` such that
  `M U' (αₙ | α₍<n₎) ↛ 1/2`.

## References

* M. Hutter, A. Muchnik, *On semimeasures predicting Martin-Löf random sequences*, Theoretical
  Computer Science 382 (2007), 247–261, arXiv:0708.2319, Theorem 6 and its constructive proof
  (eq. (6)), Lemma 9 (the stage sequences `αᵗ`).
* T. Lattimore, M. Hutter, *On Martin-Löf convergence of Solomonoff's mixture*, TAMC 2013, LNCS
  7876, 212–223, Theorem 4 and Definition 5.

## Fidelity

* **Source.** Hutter–Muchnik, Theorem 6: "There exists a universal semimeasure `M` and a
  computable measure `μ` and a `μ`.M.L.-random sequence `α`, such that
  `M(αₙ|α₍<n₎) ↛ μ(αₙ|α₍<n₎)` for `n → ∞`." Their constructive proof takes `μ = λ`, the
  Hutter–Muchnik sequence `α` of a universal `M`, the semimeasure `ν = limₜ νᵗ` of eq. (6), and
  `M' = (1-γ)ν + γM` with `γ = 1/9`, obtaining `M'(αₙ|α₍<n₎) ≥ 2/3` "for a non-vanishing
  fraction of `n`'s".
* **Proved.** The theorem with `μ = λ` (`tapeMeasure`), for a universal semimeasure that is the
  semimeasure `M U'` of a universal *monotone machine* (`Universal U'`), built from an arbitrary
  universal `U`. The mixture weight is `γ = 1/8` (realised by the prefix `000`), giving the bound
  `(1-γ)/(1+3γ) = 7/11` (the source's computation, with its `γ`). The semimeasure `ν` is defined
  directly as the mass to the left of the real `0.α` (`leftMass`), which is the limit of the
  source's `νᵗ`; the source's `αᵗ` appear in the proof of lower semicomputability.
* **Not proved.** The "non-vanishing fraction" (positive lower density) refinement: the result is
  for infinitely many `n`. Lattimore–Hutter's Theorem 4 (the same failure for *every* universal
  mixture, not only for a suitable one) is not formalised: its proof goes through normality of
  random sequences and the bound `Km(χ₁…ₙ) + K(ψ₁…ₙ) ≥ n - O(1)` for an encoding of `α`.
* **Negative test.** The same universal `U'` *does* converge on almost every sequence, and almost
  every sequence is random (`exists_universal_isMLRandom_not_tendsto_cond_and_ae`): the failure is
  on a nonempty null set of random sequences, not a defect of `U'` everywhere. Also, `ν` alone
  is far from universal: it vanishes to the right of `α` (`leftMass_take_append_true`).
* **Non-vacuity.** `exists_universal_isMLRandom_not_tendsto_cond_and_ae` instantiates `U` with
  `universalMachine Bool`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Mixtures by a switch -/

section Switch

variable {α : Type} [Primcodable α]

/-- The switch machine simulates `D` after every other prefix of length `k`. -/
theorem switch_simulates_of_ne (k : ℕ) (U D : MonoMachine α) {c : List Bool}
    (hc : c.length = k) (hne : c ≠ List.replicate k false) : Simulates (switch k U D) D c := by
  intro ω h
  constructor
  · rintro ⟨n, hn⟩
    by_cases hnk : n < k
    · rw [Tape.take_prepend_of_le _ _ (by omega), switch_run_of_lt _ _ _ _
        (by simp; omega)] at hn
      rw [List.prefix_nil.1 hn]
      exact ⟨0, List.nil_prefix⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
      have := Tape.take_prepend_add c ω m
      rw [hc] at this
      rw [this, switch_run_append _ _ _ _ _ hc, ite_eq_right hne] at hn
      exact ⟨m, hn⟩
  · rintro ⟨m, hm⟩
    refine ⟨k + m, ?_⟩
    have := Tape.take_prepend_add c ω m
    rw [hc] at this
    rw [this, switch_run_append _ _ _ _ _ hc, ite_eq_right hne]
    exact hm

end Switch

variable {U T V : MonoMachine Bool}

/-- If `U` simulates `T` after `c`, the tapes beginning with `c` contribute `2^{-|c|} * M T` to
`M U`. -/
theorem Simulates.measure_produces_inter_cyl {c : List Bool} (hs : Simulates U T c)
    (h : List Bool) : tapeMeasure (Produces U h ∩ cyl c) = 2⁻¹ ^ c.length * M T h := by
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
  rw [hset, M, tapeMeasure_take_eq_shift_mem rfl (measurableSet_produces T h)]

/-- The one-bit switch is the half-half mixture: `M (switch 1 X Y) = M X / 2 + M Y / 2`. -/
theorem M_switch_one (X Y : MonoMachine Bool) (h : List Bool) :
    M (switch 1 X Y) h = 2⁻¹ * M X h + 2⁻¹ * M Y h := by
  have h0 := (switch_simulates 1 X Y).measure_produces_inter_cyl h
  have h1 := (switch_simulates_of_ne 1 X Y (c := [true]) rfl (by decide)).measure_produces_inter_cyl h
  have hc : Produces (switch 1 X Y) h \ cyl [false] = Produces (switch 1 X Y) h ∩ cyl [true] := by
    ext ω
    simp [cyl, Tape.take]
  simp only [List.replicate_one, List.length_singleton, pow_one] at h0 h1
  rw [M, ← measure_inter_add_sdiff (Produces _ h) (measurableSet_cyl [false]), hc, h0, h1]

/-- `U` with weight `1/8` (after the prefix `000`), `V` with weight `7/8`. -/
def mixEighth (U V : MonoMachine Bool) : MonoMachine Bool :=
  switch 1 (switch 1 (switch 1 U V) V) V

theorem M_mixEighth (U V : MonoMachine Bool) (h : List Bool) :
    M (mixEighth U V) h =
      2⁻¹ * (2⁻¹ * (2⁻¹ * M U h + 2⁻¹ * M V h) + 2⁻¹ * M V h) + 2⁻¹ * M V h := by
  rw [mixEighth, M_switch_one, M_switch_one, M_switch_one]

theorem universal_mixEighth (hU : Universal U) (V : MonoMachine Bool) :
    Universal (mixEighth U V) :=
  switch_universal 1 V (switch_universal 1 V (switch_universal 1 V hU))

theorem le_M_mixEighth (U V : MonoMachine Bool) (h : List Bool) :
    2⁻¹ ^ 3 * M U h ≤ M (mixEighth U V) h := by
  rw [M_mixEighth]
  calc 2⁻¹ ^ 3 * M U h = 2⁻¹ * (2⁻¹ * (2⁻¹ * M U h)) := by ring
    _ ≤ _ := by
        refine le_trans ?_ le_self_add
        refine mul_le_mul_right ?_ _
        refine le_trans ?_ le_self_add
        exact mul_le_mul_right le_self_add _

/-! ### Words built by a rule, and their binary values -/

/-- The word of length `n` built by the rule: the next bit is `P (w ++ [false])`. -/
def ruleWord (P : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => ruleWord P n ++ [P (ruleWord P n ++ [false])]

theorem ruleWord_succ (P : List Bool → Bool) (n : ℕ) :
    ruleWord P (n + 1) = ruleWord P n ++ [P (ruleWord P n ++ [false])] := rfl

theorem length_ruleWord (P : List Bool → Bool) (n : ℕ) : (ruleWord P n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ruleWord_succ, ih]

/-- **A weaker rule gives a lexicographically smaller word**: if `P` implies `Q`, the rule words
of `P` and `Q` agree or that of `P` has the smaller binary value. -/
theorem ruleWord_eq_or_wordNum_lt {P Q : List Bool → Bool} (hPQ : ∀ z, P z = true → Q z = true)
    (n : ℕ) :
    ruleWord P n = ruleWord Q n ∨ wordNum (ruleWord P n) < wordNum (ruleWord Q n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [ruleWord_succ, ruleWord_succ]
    rcases ih with heq | hlt
    · rw [heq]
      rcases hq : Q (ruleWord Q n ++ [false]) with - | -
      · have hp : P (ruleWord Q n ++ [false]) = false := by
          by_contra hp
          exact absurd (hPQ _ (by simpa using hp)) (by simp [hq])
        exact Or.inl (by rw [hp])
      · rcases hp : P (ruleWord Q n ++ [false]) with - | -
        · exact Or.inr (by simp [wordNum_append_singleton])
        · exact Or.inl rfl
    · refine Or.inr ?_
      rw [wordNum_append_singleton, wordNum_append_singleton]
      rcases P (ruleWord P n ++ [false]) with - | - <;> rcases Q (ruleWord Q n ++ [false]) with - | -
        <;> simp <;> omega

theorem wordNum_ruleWord_le {P Q : List Bool → Bool} (hPQ : ∀ z, P z = true → Q z = true)
    (n : ℕ) : wordNum (ruleWord P n) ≤ wordNum (ruleWord Q n) := by
  rcases ruleWord_eq_or_wordNum_lt hPQ n with h | h
  · rw [h]
  · exact h.le

theorem two_mul_inv_two_pow_succ (n : ℕ) : (2 : ℝ≥0∞) * 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := by
  rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- Appending a bit does not decrease the binary value `0.w`. -/
theorem wordNum_mul_le_append (w : List Bool) (b : Bool) (n : ℕ) :
    (wordNum w : ℝ≥0∞) * 2⁻¹ ^ n ≤ wordNum (w ++ [b]) * 2⁻¹ ^ (n + 1) := by
  rw [wordNum_append_singleton]
  calc (wordNum w : ℝ≥0∞) * 2⁻¹ ^ n = ((2 * wordNum w : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (n + 1) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞), mul_assoc,
          two_mul_inv_two_pow_succ]
    _ ≤ _ := by gcongr; exact Nat.le_add_right _ _

theorem monotone_wordNum_ruleWord (P : List Bool → Bool) :
    Monotone fun n => (wordNum (ruleWord P n) : ℝ≥0∞) * 2⁻¹ ^ n :=
  monotone_nat_of_le_succ fun n => by
    simp only [ruleWord_succ]
    exact wordNum_mul_le_append _ _ n

theorem computable_ruleWord {P : ℕ → List Bool → Bool} (hP : Computable₂ P) :
    Computable₂ fun s n => ruleWord (P s) n := by
  have hh : Computable₂ fun (a : ℕ × ℕ) (p : ℕ × List Bool) =>
      p.2 ++ [P a.1 (p.2 ++ [false])] :=
    (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp (hP.comp (Computable.fst.comp Computable.fst)
        (Computable.list_append.comp (Computable.snd.comp Computable.snd)
          (Computable.const [false]))) (Computable.const []))).to₂
  refine (Computable.nat_rec Computable.snd (Computable.const []) hh).of_eq ?_
  rintro ⟨s, n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ ++ _ = _
    rw [ih]
    rfl

/-! ### The mass to the left of a binary real -/

/-- The part of the dyadic interval of `x` to the left of the real `0.α₀α₁…`:
`min (2^{-|x|}) (0.α - 0.x)`, truncated at `0`. -/
noncomputable def leftMass (α : Tape) (x : List Bool) : ℝ≥0∞ :=
  min (2⁻¹ ^ x.length) (binVal α - wordNum x * 2⁻¹ ^ x.length)

theorem leftMass_le (α : Tape) (x : List Bool) : leftMass α x ≤ 2⁻¹ ^ x.length := min_le_left _ _

theorem min_add_min_tsub {h : ℝ≥0∞} (hh : h ≠ ⊤) (y : ℝ≥0∞) :
    min h y + min h (y - h) = min (2 * h) y := by
  rcases le_total y h with hy | hy
  · rw [min_eq_right hy, tsub_eq_zero_of_le hy, min_eq_right zero_le, add_zero,
      min_eq_right (hy.trans (by rw [two_mul]; exact le_self_add))]
  · rw [min_eq_left hy]
    rcases le_total (y - h) h with hy' | hy'
    · rw [min_eq_right hy', add_tsub_cancel_of_le hy, min_eq_right]
      rw [two_mul]
      exact tsub_le_iff_left.1 hy'
    · rw [min_eq_left hy', min_eq_left, two_mul]
      rw [two_mul]
      exact (ENNReal.le_sub_iff_add_le_right hh hy).1 hy'

/-- **`leftMass α` is a measure on words**: the two continuations of `x` share its mass. -/
theorem leftMass_append_false_add_true (α : Tape) (x : List Bool) :
    leftMass α (x ++ [false]) + leftMass α (x ++ [true]) = leftMass α x := by
  simp only [leftMass, List.length_append, List.length_singleton, wordNum_append_singleton,
    Bool.cond_false, Bool.cond_true, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, add_mul, one_mul]
  have hv : (2 : ℝ≥0∞) * wordNum x * 2⁻¹ ^ (x.length + 1) = wordNum x * 2⁻¹ ^ x.length := by
    rw [mul_comm (2 : ℝ≥0∞), mul_assoc, two_mul_inv_two_pow_succ]
  rw [hv, ← tsub_tsub, min_add_min_tsub (by simp), two_mul_inv_two_pow_succ]

theorem leftMass_nil_le_one (α : Tape) : leftMass α [] ≤ 1 := by
  simpa using leftMass_le α []

/-- At a `0` of `α`, the continuation `1` of `α₁…αₙ` has no mass. -/
theorem leftMass_take_append_true {α : Tape} {n : ℕ} (hn : α n = false) :
    leftMass α (α.take n ++ [true]) = 0 := by
  have hb := binVal_le_wordNum_add α (n + 1)
  rw [Tape.take_succ, hn, wordNum_append_singleton] at hb
  rw [leftMass, List.length_append, Tape.length_take, List.length_singleton,
    wordNum_append_singleton]
  rw [tsub_eq_zero_of_le (hb.trans_eq ?_)]
  · simp
  · simp only [Bool.cond_false, Bool.cond_true, add_zero]
    push_cast
    ring

/-- If `αₙ₊₁ = 1`, the word `α₁…αₙ₊₁` keeps mass at least `2^{-(n+2)}`. -/
theorem le_leftMass_take_succ {α : Tape} {n : ℕ} (hn : α (n + 1) = true) :
    2⁻¹ ^ (n + 2) ≤ leftMass α (α.take (n + 1)) := by
  have hb := wordNum_le_binVal α (n + 2)
  rw [Tape.take_succ α (n + 1), hn, wordNum_append_singleton] at hb
  refine le_min ?_ ?_
  · rw [Tape.length_take]
    exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (Nat.le_succ _)
  · rw [Tape.length_take]
    refine ENNReal.le_sub_of_add_le_left
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)) (hb.trans_eq' ?_)
    simp only [Bool.cond_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_mul,
      one_mul]
    rw [mul_comm (2 : ℝ≥0∞), mul_assoc, two_mul_inv_two_pow_succ]

/-- `leftMass α` is lower semicomputable as soon as the real `0.α` is left-c.e. -/
theorem lowerSemicomputable_leftMass {α : Tape} {A : ℕ → ℕ} (hA : Computable A)
    (hmono : Monotone fun t => (A t : ℝ≥0∞) * 2⁻¹ ^ t)
    (hsup : ⨆ t, (A t : ℝ≥0∞) * 2⁻¹ ^ t = binVal α) : LowerSemicomputable (leftMass α) := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let q : List Bool → ℕ → ℕ × ℕ := fun x t =>
    (min (2 ^ t) (A t * 2 ^ x.length - wordNum x * 2 ^ t), 2 ^ (t + x.length))
  have hq : Computable₂ q := by
    have h2t : Computable fun p : List Bool × ℕ => 2 ^ p.2 :=
      hpow.to_comp.comp (Computable.const 2) Computable.snd
    have h2x : Computable fun p : List Bool × ℕ => 2 ^ p.1.length :=
      hpow.to_comp.comp (Computable.const 2) (Computable.list_length.comp Computable.fst)
    refine Computable.pair (Primrec.nat_min.to_comp.comp h2t
      (Primrec.nat_sub.to_comp.comp (Primrec.nat_mul.to_comp.comp (hA.comp Computable.snd) h2x)
        (Primrec.nat_mul.to_comp.comp (primrec_wordNum.to_comp.comp Computable.fst) h2t)))
      (hpow.to_comp.comp (Computable.const 2)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.list_length.comp Computable.fst)))
  have hcancel : ∀ a b : ℕ, (2 : ℝ≥0∞) ^ a * 2⁻¹ ^ (a + b) = 2⁻¹ ^ b := fun a b => by
    rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow,
      one_mul]
  have hval : ∀ x t, ((q x t).1 : ℝ≥0∞) / (q x t).2 =
      min ((2 : ℝ≥0∞)⁻¹ ^ x.length) ((A t : ℝ≥0∞) * 2⁻¹ ^ t - wordNum x * 2⁻¹ ^ x.length) := by
    intro x t
    have hc' : ∀ a b : ℕ, ((2 ^ a : ℕ) : ℝ≥0∞) * ((2 ^ (a + b) : ℕ) : ℝ≥0∞)⁻¹ = 2⁻¹ ^ b := by
      intro a b
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
      exact hcancel a b
    have e2 : ((A t * 2 ^ x.length : ℕ) : ℝ≥0∞) * ((2 ^ (t + x.length) : ℕ) : ℝ≥0∞)⁻¹ =
        A t * 2⁻¹ ^ t := by
      rw [Nat.cast_mul, mul_assoc, add_comm, hc']
    have e3 : ((wordNum x * 2 ^ t : ℕ) : ℝ≥0∞) * ((2 ^ (t + x.length) : ℕ) : ℝ≥0∞)⁻¹ =
        wordNum x * 2⁻¹ ^ x.length := by
      rw [Nat.cast_mul, mul_assoc, hc']
    have hmon : Monotone fun y : ℝ≥0∞ => y * ((2 ^ (t + x.length) : ℕ) : ℝ≥0∞)⁻¹ :=
      fun a b hab => mul_le_mul_left hab _
    dsimp only [q]
    rw [div_eq_mul_inv, (Nat.mono_cast (α := ℝ≥0∞)).map_min, hmon.map_min, ENNReal.natCast_sub,
      ENNReal.sub_mul fun _ _ => by simp, hc', e2, e3]
  refine ⟨q, hq, fun x => ?_, fun x => ?_⟩
  · intro s s' hss
    simp only [hval]
    exact min_le_min le_rfl (tsub_le_tsub_right (hmono hss) _)
  · simp only [hval, leftMass, ← hsup, ENNReal.iSup_sub, inf_iSup_eq]

/-! ### The Hutter–Muchnik sequence is left-c.e. -/

variable (U) in
/-- The rule of the Hutter–Muchnik sequence: `M U z > 2^{-|z|}`. -/
noncomputable def hmRule (z : List Bool) : Bool :=
  open Classical in decide (2⁻¹ ^ z.length < M U z)

theorem hmRule_eq_true {z : List Bool} : hmRule U z = true ↔ 2⁻¹ ^ z.length < M U z := by
  simp [hmRule]

theorem hmWord_eq_ruleWord (n : ℕ) : hmWord U n = ruleWord (hmRule U) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hmWord_succ, ruleWord_succ, ← ih]
    congr 2
    rw [Bool.eq_iff_iff, hmSeq_eq_true_iff, hmRule_eq_true, List.length_append, length_hmWord,
      List.length_singleton]

theorem hmRule_of_stageBig {s : ℕ} {z : List Bool} (h : stageBig U s z = true) :
    hmRule U z = true :=
  hmRule_eq_true.2 (exists_stageBig_iff.1 ⟨s, h⟩)

/-- The stage words reach every initial segment of the Hutter–Muchnik sequence (Hutter–Muchnik,
Lemma 9: `αᵗ₁:ₙ = α₁:ₙ` for all large `t`). -/
theorem exists_forall_ruleWord_stageBig_eq (n : ℕ) :
    ∃ t₀, ∀ t, t₀ ≤ t → ruleWord (stageBig U t) n = hmWord U n := by
  induction n with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t₀, ht₀⟩ := ih
    rw [hmWord_eq_ruleWord] at ht₀ ⊢
    rcases hb : hmRule U (ruleWord (hmRule U) n ++ [false]) with - | -
    · refine ⟨t₀, fun t ht => ?_⟩
      rw [ruleWord_succ, ruleWord_succ, ht₀ t ht, hb]
      congr 2
      rcases hs : stageBig U t (ruleWord (hmRule U) n ++ [false]) with - | -
      · rfl
      · exact absurd (hmRule_of_stageBig hs) (by simp [hb])
    · obtain ⟨s, hs⟩ := exists_stageBig_iff.2 (hmRule_eq_true.1 hb)
      refine ⟨max t₀ s, fun t ht => ?_⟩
      rw [ruleWord_succ, ruleWord_succ, ht₀ t (le_of_max_le_left ht), hb,
        stageBig_mono (le_of_max_le_right ht) hs]

variable (U) in
/-- Numerators of the dyadic approximations `hmNum U t / 2^t` of the real `0.α`. -/
noncomputable def hmNum (t : ℕ) : ℕ := wordNum (ruleWord (stageBig U t) t)

theorem computable_hmNum : Computable (hmNum U) :=
  primrec_wordNum.to_comp.comp ((computable_ruleWord (computable_stageBig U).to₂).comp
    Computable.id Computable.id)

theorem monotone_hmNum : Monotone fun t => (hmNum U t : ℝ≥0∞) * 2⁻¹ ^ t :=
  monotone_nat_of_le_succ fun t => by
    refine le_trans ?_ (monotone_wordNum_ruleWord (stageBig U (t + 1)) (Nat.le_succ t))
    exact mul_le_mul_left (Nat.cast_le.2
      (wordNum_ruleWord_le (fun z => stageBig_mono (Nat.le_succ t)) t)) _

/-- **The binary real of the Hutter–Muchnik sequence is left-c.e.** -/
theorem iSup_hmNum : ⨆ t, (hmNum U t : ℝ≥0∞) * 2⁻¹ ^ t = binVal (hmSeq U) := by
  refine le_antisymm (iSup_le fun t => ?_) ?_
  · refine le_trans ?_ (wordNum_le_binVal (hmSeq U) t)
    rw [hmSeq_take, hmWord_eq_ruleWord]
    gcongr
    exact wordNum_ruleWord_le (fun z => hmRule_of_stageBig) t
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.coe_ne_zero.2 hε.ne')
    obtain ⟨t₀, ht₀⟩ := exists_forall_ruleWord_stageBig_eq (U := U) n
    refine (binVal_le_wordNum_add (hmSeq U) n).trans (add_le_add ?_ hn.le)
    rw [hmSeq_take, ← ht₀ (max t₀ n) (le_max_left _ _)]
    exact (monotone_wordNum_ruleWord _ (le_max_right t₀ n)).trans
      (le_iSup (fun t => (hmNum U t : ℝ≥0∞) * 2⁻¹ ^ t) (max t₀ n))

theorem lowerSemicomputable_leftMass_hmSeq : LowerSemicomputable (leftMass (hmSeq U)) :=
  lowerSemicomputable_leftMass computable_hmNum monotone_hmNum iSup_hmNum

/-- **Levin's theorem applied to `ν`**: a monotone machine whose semimeasure is the mass to the
left of the Hutter–Muchnik sequence (off the empty word). -/
theorem exists_monoMachine_M_eq_leftMass (U : MonoMachine Bool) :
    ∃ V : MonoMachine Bool, ∀ x, x ≠ [] → M V x = leftMass (hmSeq U) x :=
  exists_monoMachine_M_eq_of_ne_nil lowerSemicomputable_leftMass_hmSeq
    (leftMass_nil_le_one _) fun x => (leftMass_append_false_add_true _ x).le

/-! ### Random sequences contain `01` infinitely often -/

/-- A sequence that is eventually constant is not random. -/
theorem not_isMLRandom_of_eventually_eq {ω : Tape} {N : ℕ} (b : Bool) (h : ∀ n, N ≤ n → ω n = b) :
    ¬IsMLRandom tapeMeasure ω := by
  have htake : ∀ n, ω.take (N + n) = ω.take N ++ List.replicate n b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, Tape.take_succ, ih, h _ (Nat.le_add_right N n), List.replicate_succ',
        List.append_assoc]
  have hcomp : Computable fun n => ω.take N ++ List.replicate n b := by
    have hrep : Primrec fun n : ℕ => List.replicate n b :=
      (Primrec.list_map Primrec.list_range (Primrec.const b).to₂).of_eq fun j => by simp
    exact (Primrec.list_append.comp (Primrec.const _) hrep).to_comp
  intro hr
  refine hr (MLTest.ofWords _ hcomp fun n => ?_) (mem_iInter.2 fun n => ?_)
  · rw [tapeMeasure_cyl, List.length_append, Tape.length_take, List.length_replicate]
    exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (Nat.le_add_left n N)
  · refine cyl_subset_cover rfl ?_
    change ω ∈ cyl (ω.take N ++ List.replicate n b)
    rw [← htake]
    exact Tape.mem_cyl_take ω _

theorem IsMLRandom.frequently_eq {ω : Tape} (hω : IsMLRandom tapeMeasure ω) (b : Bool) :
    ∃ᶠ n in atTop, ω n = b := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra hno
  push Not at hno
  exact not_isMLRandom_of_eventually_eq (!b) (fun n hn => by
    have := hno n hn
    cases b <;> simpa using this) hω

/-- A random sequence has infinitely many `0`s followed by a `1`. -/
theorem IsMLRandom.frequently_false_true {ω : Tape} (hω : IsMLRandom tapeMeasure ω) :
    ∃ᶠ n in atTop, ω n = false ∧ ω (n + 1) = true := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨m, hm, hm0⟩ := Filter.frequently_atTop.1 (hω.frequently_eq false) N
  obtain ⟨j, hj, hj1⟩ := Filter.frequently_atTop.1 (hω.frequently_eq true) m
  classical
  have hex : ∃ k, ω (m + k) = true := ⟨j - m, by rwa [Nat.add_sub_cancel' hj]⟩
  have hk0 : Nat.find hex ≠ 0 := fun h0 => by
    have := Nat.find_spec hex
    rw [h0, add_zero, hm0] at this
    exact absurd this (by simp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨m + k, hm.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · have := Nat.find_min hex (show k < Nat.find hex by omega)
    simpa using this
  · have := Nat.find_spec hex
    rwa [hk] at this

/-! ### Non-convergence on the sequence -/

/-- **The key estimate.** At a `0` of the Hutter–Muchnik sequence `α` followed by a `1`, the
mixture `M U / 8 + 7ν / 8` predicts the bit `αₙ = 0` with probability at least `7/11`. -/
theorem cond_mixEighth_ge (hV : ∀ x, x ≠ [] → M V x = leftMass (hmSeq U) x) {n : ℕ}
    (hpos : 0 < n) (h0 : hmSeq U n = false) (h1 : hmSeq U (n + 1) = true) :
    (7 / 11 : ℝ) ≤ (cond (mixEighth U V) ((hmSeq U).take n) [hmSeq U n]).toReal := by
  set α := hmSeq U
  set x := α.take n
  have hx : x ≠ [] := fun h => by
    have := congrArg List.length h
    rw [Tape.length_take] at this
    simp at this; omega
  have hx0 : x ++ [false] = α.take (n + 1) := by rw [Tape.take_succ, h0]
  -- the masses of `ν`
  have hν : M V x = M V (x ++ [false]) := by
    rw [hV _ hx, hV (x ++ [false]) (by simp), ← leftMass_append_false_add_true,
      leftMass_take_append_true h0, add_zero]
  have hνlow : 2⁻¹ ^ (n + 2) ≤ M V (x ++ [false]) := by
    rw [hV _ (by simp), hx0]; exact le_leftMass_take_succ h1
  have hu : M U x ≤ 2⁻¹ ^ n := by
    rw [show x = hmWord U n from hmSeq_take U n]; exact M_hmWord_le U n
  -- pass to real numbers
  rw [h0, cond, ENNReal.toReal_div, M_mixEighth, M_mixEighth, hν]
  have hfin : ∀ y, M U y ≠ ⊤ ∧ M V y ≠ ⊤ := fun y => ⟨M_ne_top U y, M_ne_top V y⟩
  simp only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ne_eq, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.inv_eq_top, ENNReal.inv_eq_zero,
    (hfin _).1, (hfin _).2, OfNat.ofNat_ne_zero, ENNReal.ofNat_ne_top, false_and, and_false,
    or_self, not_false_eq_true]
  have hu' : (M U x).toReal ≤ (2⁻¹ : ℝ) ^ n := by
    have := ENNReal.toReal_mono (by simp) hu
    simpa using this
  have hν' : (2⁻¹ : ℝ) ^ (n + 2) ≤ (M V (x ++ [false])).toReal := by
    have := ENNReal.toReal_mono (M_ne_top V _) hνlow
    simpa using this
  have hu0 : 0 ≤ (M U (x ++ [false])).toReal := ENNReal.toReal_nonneg
  have hux : 0 ≤ (M U x).toReal := ENNReal.toReal_nonneg
  have hpow : (2⁻¹ : ℝ) ^ (n + 2) = (2⁻¹ : ℝ) ^ n / 4 := by
    rw [pow_add]; norm_num; ring
  have hp : (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 2) := by positivity
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Quantitative form of Hutter–Muchnik's Theorem 6.** For every universal monotone machine `U`
there is a universal monotone machine `U'`, with `M U' ≥ M U / 8`, whose prediction of the next
bit of the Hutter–Muchnik sequence `α` of `U` is at least `7/11` for infinitely many `n`. -/
theorem Universal.exists_universal_frequently_le_cond (hU : Universal U) :
    ∃ U' : MonoMachine Bool, Universal U' ∧ (∀ h, 2⁻¹ ^ 3 * M U h ≤ M U' h) ∧
      ∃ᶠ n in atTop, (7 / 11 : ℝ) ≤ (cond U' ((hmSeq U).take n) [hmSeq U n]).toReal := by
  obtain ⟨V, hV⟩ := exists_monoMachine_M_eq_leftMass U
  refine ⟨mixEighth U V, universal_mixEighth hU V, le_M_mixEighth U V, ?_⟩
  refine (hU.isMLRandom_hmSeq.frequently_false_true.and_eventually
    (eventually_gt_atTop 0)).mono fun n hn => ?_
  exact cond_mixEighth_ge hV hn.2 hn.1.1 hn.1.2

/-- **Hutter–Muchnik, Theorem 6** (universal semimeasure non-convergence), for the uniform
measure: there is a universal monotone machine `U'` and a Martin-Löf random sequence `α` such that
`M U' (αₙ | α₍<n₎) ↛ λ(αₙ | α₍<n₎) = 1/2`. Here `U'` can be taken to dominate any given universal
machine `U` up to the factor `8`. -/
theorem Universal.exists_universal_isMLRandom_not_tendsto_cond (hU : Universal U) :
    ∃ U' : MonoMachine Bool, Universal U' ∧ (∀ h, 2⁻¹ ^ 3 * M U h ≤ M U' h) ∧
      ∃ α : Tape, IsMLRandom tapeMeasure α ∧
        ¬Tendsto (fun n => (cond U' (α.take n) [α n]).toReal) atTop (𝓝 2⁻¹) := by
  obtain ⟨U', hU', hdom, hfreq⟩ := hU.exists_universal_frequently_le_cond
  refine ⟨U', hU', hdom, hmSeq U, hU.isMLRandom_hmSeq, fun hconv => ?_⟩
  have hev := hconv.eventually (gt_mem_nhds (show (2⁻¹ : ℝ) < 7 / 11 by norm_num))
  obtain ⟨n, hle, hlt⟩ := (hfreq.and_eventually hev).exists
  exact absurd (hle.trans_lt hlt) (lt_irrefl _)

/-- **Non-vacuity and negative test**: a universal machine `U'` that fails to converge on-sequence
along some Martin-Löf random sequence, while converging (in all horizons) on almost every
sequence, almost all of which are random. So the failure set is a nonempty null set. -/
theorem exists_universal_isMLRandom_not_tendsto_cond_and_ae :
    ∃ U' : MonoMachine Bool, Universal U' ∧
      (∃ α : Tape, IsMLRandom tapeMeasure α ∧
        ¬Tendsto (fun n => (cond U' (α.take n) [α n]).toReal) atTop (𝓝 2⁻¹)) ∧
      ∀ᵐ ω ∂tapeMeasure, IsMLRandom tapeMeasure ω ∧ ∀ y : List Bool,
        Tendsto (fun n => (cond U' (ω.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length)) := by
  obtain ⟨U', hU', -, hα⟩ :=
    (universalMachine_universal Bool).exists_universal_isMLRandom_not_tendsto_cond
  exact ⟨U', hU', hα, hU'.ae_isMLRandom_and_tendsto⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.Universal.exists_universal_isMLRandom_not_tendsto_cond
#print axioms SOA.Solomonoff.Universal.exists_universal_frequently_le_cond
#print axioms SOA.Solomonoff.exists_universal_isMLRandom_not_tendsto_cond_and_ae
