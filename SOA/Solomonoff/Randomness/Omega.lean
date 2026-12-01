import SOA.Solomonoff.Randomness.LevinSchnorr

/-!
# Chaitin's Ω

The halting probability of a prefix machine `V` is `Ω_V = ∑ {2^{-|q|} | V halts on q}`
(`PrefixMachine.Omega`). For an optimal prefix machine it is a left-c.e. real whose binary
expansion is Martin-Löf random.

## Main definitions

* `binVal ω`: the real number `0.ω₀ω₁ω₂…` in binary, as an element of `[0, 1] ⊆ ℝ≥0∞`.
* `PrefixMachine.Omega`: the halting probability.
* `PrefixMachine.omegaNum`: the numerators of a computable sequence of dyadic rationals
  `omegaNum s / 2 ^ s` increasing to `Ω`.

## Main results

* `PrefixMachine.Omega_le_one`: Kraft's inequality.
* `PrefixMachine.lowerSemicomputable_Omega`: **Ω is left-c.e.**, for every prefix machine.
* `PrefixMachine.Optimal.exists_le_KP_take_Omega`: `K (Ω₁…ₙ) ≥ n - c` for an optimal machine.
* `PrefixMachine.Optimal.isMLRandom_of_binVal_eq_Omega`: **Ω is Martin-Löf random**: every
  binary expansion of the halting probability of an optimal prefix machine is random for the
  fair coin (by the Levin–Schnorr theorem, `isMLRandom_iff_KP`).
* `PrefixMachine.Optimal.not_computable_of_binVal_eq_Omega`: its digits are not computable.
* `exists_binVal_eq`: every number in `[0, 1]` has a binary expansion; so the statements are
  not vacuous (`exists_isMLRandom_binVal_eq_Omega`).

## References

* A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, AMS (2017), §5.7 "The random number Ω", Theorem 100.
* G. J. Chaitin, *The Limits of Mathematics*, arXiv:chao-dyn/9407003 (1994), and *The halting
  probability Omega: irreducible complexity in pure mathematics*, arXiv:math/0611740 (2006),
  for the definition of Ω as a halting probability. Chaitin's original paper (*A theory of
  program size formally identical to information theory*, J. ACM 22 (1975)) was not consulted.

## Fidelity

* **Source.** Shen–Uspensky–Vereshchagin define `Ω = ∑ₙ m(n)` for a maximal lower semicomputable
  semimeasure `m` on the natural numbers ("the halting probability for the universal
  probabilistic machine") and state, Theorem 100: "The binary representation of `Ω` is ML-random
  with respect to the uniform distribution", adding that "the value of `Ω` depends of the choice
  of a maximal lower semicomputable semimeasure, but the statement remains true for every
  choice".
* **Proved.** The theorem for Chaitin's own definition: the halting probability of a prefix
  machine `V` that is *optimal* (`PrefixMachine.Optimal`: its complexity is minimal up to an
  additive constant among all prefix machines), and for *every* binary expansion of it (a
  dyadic rational has two; the theorem shows in particular that `Ω` is not one). The proof is
  the source's: from the first `n` digits find a stage at which the approximation is within
  `2 · 2⁻ⁿ` of `Ω`; a word produced only by programs that have not halted by that stage has
  complexity at least `n`. The witness word is chosen with a code larger than the stage, and a
  program is counted as halted at a stage only once its output has a code below the stage,
  which replaces the source's "minimal integer that is not in the list".
* **Elsewhere.** The source's version for an arbitrary maximal semimeasure `m`
  (`IsUniversalSemimeasure`) is `IsUniversalSemimeasure.isMLRandom_of_binVal_eq_tsum` in
  `SOA.Solomonoff.Randomness.OmegaSemimeasure`. (The halting probability of an optimal machine
  is `∑ₓ m x` for `m x = ∑ {2^{-|q|} | V q = x}`, which is within a constant factor of `2^{-K}`
  by `PrefixMachine.Optimal.tsum_programs_le`.)
* **Negative test.** Optimality cannot be dropped: the one-program machine has `Ω = 1 = 0.111…`,
  which is not random (`not_isMLRandom_Omega_pure`).
* **Non-vacuity.** `exists_isMLRandom_binVal_eq_Omega`.
-/

open MeasureTheory Set InformationTheory Encodable
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Binary expansions -/

/-- The real number `0.ω₀ω₁ω₂…` in binary. -/
noncomputable def binVal (ω : Tape) : ℝ≥0∞ := ∑' i, bif ω i then 2⁻¹ ^ (i + 1) else 0

/-- The number with binary digits `σ`, most significant first. -/
def wordNum (σ : List Bool) : ℕ := σ.foldl (fun a b => 2 * a + bif b then 1 else 0) 0

theorem wordNum_append_singleton (σ : List Bool) (b : Bool) :
    wordNum (σ ++ [b]) = 2 * wordNum σ + bif b then 1 else 0 := by
  simp [wordNum, List.foldl_append]

theorem primrec_wordNum : Primrec wordNum :=
  Primrec.list_foldl (f := fun σ : List Bool => σ) (g := fun _ => 0)
    (h := fun _ (p : ℕ × Bool) => 2 * p.1 + bif p.2 then 1 else 0) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_double.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))).to₂

theorem sum_range_binVal (ω : Tape) (n : ℕ) :
    ∑ i ∈ Finset.range n, (bif ω i then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) =
      wordNum (ω.take n) * 2⁻¹ ^ n := by
  induction n with
  | zero => simp [Tape.take, wordNum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Tape.take_succ, wordNum_append_singleton]
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := by
      rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rcases ω n with - | -
    · simp only [Bool.cond_false, add_zero, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_comm (2 : ℝ≥0∞), mul_assoc, h2]
    · simp only [Bool.cond_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_mul,
        one_mul]
      rw [mul_comm (2 : ℝ≥0∞), mul_assoc, h2]

theorem tsum_inv_two_pow_succ : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The first `n` binary digits determine the number up to `2⁻ⁿ`. -/
theorem wordNum_le_binVal (ω : Tape) (n : ℕ) :
    (wordNum (ω.take n) : ℝ≥0∞) * 2⁻¹ ^ n ≤ binVal ω := by
  rw [← sum_range_binVal]
  exact sum_le_tsum _

theorem binVal_le_wordNum_add (ω : Tape) (n : ℕ) :
    binVal ω ≤ wordNum (ω.take n) * 2⁻¹ ^ n + 2⁻¹ ^ n := by
  rw [binVal, ← Summable.sum_add_tsum_nat_add' (k := n) CompleteLattice.summable, sum_range_binVal]
  gcongr
  calc ∑' i, (bif ω (i + n) then (2⁻¹ : ℝ≥0∞) ^ (i + n + 1) else 0)
      ≤ ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ ^ (i + 1) := by
        refine tsum_le_tsum fun i => ?_
        rcases ω (i + n) with - | -
        · simp
        · simp only [Bool.cond_true]
          rw [← pow_add, show n + (i + 1) = i + n + 1 by ring]
    _ = 2⁻¹ ^ n := by rw [ENNReal.tsum_mul_left, tsum_inv_two_pow_succ, mul_one]

theorem binVal_le_one (ω : Tape) : binVal ω ≤ 1 := by
  simpa [Tape.take, wordNum] using binVal_le_wordNum_add ω 0

/-! ### The halting probability and its stage approximations -/

namespace PrefixMachine

variable {α : Type} [Primcodable α] (V : PrefixMachine α)

/-- **Chaitin's Ω**: the halting probability `∑ {2^{-|q|} | V halts on q}` of a prefix
machine. -/
noncomputable def Omega : ℝ≥0∞ :=
  open Classical in ∑' q : List Bool, if (V.run q).Dom then (2⁻¹ : ℝ≥0∞) ^ q.length else 0

/-- `V` is seen to halt on `q` within `s` steps, with an output whose code is at most `s`. -/
noncomputable def haltsBy (s : ℕ) (q : List Bool) : Bool :=
  (stageEval V.comp s q).elim false fun x => decide (encode x ≤ s)

theorem haltsBy_iff {s : ℕ} {q : List Bool} :
    V.haltsBy s q = true ↔ ∃ x, stageEval V.comp s q = some x ∧ encode x ≤ s := by
  rw [haltsBy]
  rcases stageEval V.comp s q with - | x <;> simp

theorem dom_of_haltsBy {s : ℕ} {q : List Bool} (h : V.haltsBy s q = true) : (V.run q).Dom := by
  obtain ⟨x, hx, -⟩ := V.haltsBy_iff.1 h
  exact Part.dom_iff_mem.2 ⟨x, stageEval_sound hx⟩

/-- A program whose output has a code larger than `s` is not seen to halt by stage `s`. -/
theorem not_haltsBy_of_lt_encode {s : ℕ} {q : List Bool} {x : α} (hx : x ∈ V.run q)
    (hs : s < encode x) : V.haltsBy s q = false := by
  by_contra h
  obtain ⟨y, hy, hle⟩ := V.haltsBy_iff.1 (by simpa using h)
  rw [Part.mem_unique (stageEval_sound hy) hx] at hle
  omega

theorem exists_forall_haltsBy {q : List Bool} (h : (V.run q).Dom) :
    ∃ s₀, ∀ s, s₀ ≤ s → V.haltsBy s q = true ∧ q.length < s := by
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
  obtain ⟨s₁, hs₁⟩ := stageEval_complete (hf := V.comp) hx
  refine ⟨max s₁ (max (encode x) (q.length + 1)), fun s hs => ⟨V.haltsBy_iff.2 ⟨x, ?_, ?_⟩, ?_⟩⟩
  · exact stageEval_mono (le_trans (le_max_left _ _) hs) hs₁
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  · exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs)

theorem primrec_haltsBy : Primrec₂ V.haltsBy := by
  refine (Primrec.option_casesOn (primrec_stageEval V.comp) (Primrec.const false)
    (Primrec.nat_le.decide.comp (Primrec.encode.comp Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).to₂).of_eq fun p => ?_
  rw [haltsBy]
  rcases stageEval V.comp p.1 p.2 with - | x <;> rfl

/-- All words of length less than `s`. -/
def wordsBelow (s : ℕ) : List (List Bool) := (List.range s).flatMap bitWords

theorem mem_wordsBelow {s : ℕ} {q : List Bool} : q ∈ wordsBelow s ↔ q.length < s := by
  simp [wordsBelow, mem_bitWords]

theorem nodup_wordsBelow (s : ℕ) : (wordsBelow s).Nodup := by
  rw [wordsBelow, List.nodup_flatMap]
  refine ⟨fun n _ => nodup_bitWords n, ?_⟩
  refine (List.nodup_range (n := s)).imp fun {a b} hab => ?_
  rw [Function.onFun, List.disjoint_left]
  intro q ha hb
  exact hab ((mem_bitWords.1 ha).symm.trans (mem_bitWords.1 hb))

theorem primrec_wordsBelow : Primrec wordsBelow :=
  Primrec.list_flatMap Primrec.list_range (primrec_bitWords.comp Primrec.snd).to₂

/-- The numerator of the stage-`s` approximation of `Ω`, over the denominator `2 ^ s`. -/
noncomputable def omegaNum (s : ℕ) : ℕ :=
  ((wordsBelow s).map fun q => bif V.haltsBy s q then 2 ^ (s - q.length) else 0).sum

theorem primrec_omegaNum : Primrec V.omegaNum := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine Primrec.list_sum (Primrec.list_map primrec_wordsBelow ?_)
  exact (Primrec.cond V.primrec_haltsBy
    (hpow.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst
      (Primrec.list_length.comp Primrec.snd))) (Primrec.const 0)).to₂

/-- The programs of length less than `s` seen to halt by stage `s`. -/
noncomputable def haltedBy (s : ℕ) : Finset (List Bool) :=
  (wordsBelow s).toFinset.filter fun q => V.haltsBy s q = true

theorem mem_haltedBy {s : ℕ} {q : List Bool} :
    q ∈ V.haltedBy s ↔ q.length < s ∧ V.haltsBy s q = true := by
  simp [haltedBy, mem_wordsBelow]

/-- The stage-`s` approximation is the weight of the programs seen to halt by stage `s`. -/
theorem omegaNum_div (s : ℕ) :
    (V.omegaNum s : ℝ≥0∞) * 2⁻¹ ^ s = ∑ q ∈ V.haltedBy s, (2⁻¹ : ℝ≥0∞) ^ q.length := by
  rw [omegaNum, ← List.sum_toFinset _ (nodup_wordsBelow s), Nat.cast_sum, Finset.sum_mul, haltedBy,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hlt : q.length < s := mem_wordsBelow.1 (List.mem_toFinset.1 hq)
  rcases V.haltsBy s q with - | -
  · simp
  · simp only [Bool.cond_true, ite_true, Nat.cast_pow, Nat.cast_ofNat]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show q.length + d + 1 - q.length = d + 1 by omega,
      show q.length + d + 1 = (d + 1) + q.length by ring, pow_add (2⁻¹ : ℝ≥0∞),
      two_pow_mul_inv_two_pow_mul]

theorem sum_haltedBy_le (s : ℕ) : ∑ q ∈ V.haltedBy s, (2⁻¹ : ℝ≥0∞) ^ q.length ≤ V.Omega := by
  classical
  rw [Omega]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) (sum_le_tsum _)
  rw [ite_eq_left (V.dom_of_haltsBy (V.mem_haltedBy.1 hq).2)]

/-- A halting program not yet seen to halt at stage `s` is missing from the stage-`s`
approximation. -/
theorem sum_haltedBy_add_le {s : ℕ} {q : List Bool} (hq : (V.run q).Dom)
    (hs : V.haltsBy s q = false) :
    ∑ p ∈ V.haltedBy s, (2⁻¹ : ℝ≥0∞) ^ p.length + 2⁻¹ ^ q.length ≤ V.Omega := by
  classical
  have hnot : q ∉ V.haltedBy s := fun h => by simp [(V.mem_haltedBy.1 h).2] at hs
  rw [add_comm, ← Finset.sum_insert (f := fun p : List Bool => (2⁻¹ : ℝ≥0∞) ^ p.length) hnot, Omega]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)) (sum_le_tsum _)
  rcases Finset.mem_insert.1 hp with rfl | hp
  · rw [ite_eq_left hq]
  · rw [ite_eq_left (V.dom_of_haltsBy (V.mem_haltedBy.1 hp).2)]

/-- The stage approximations exhaust `Ω`. -/
theorem exists_lt_sum_haltedBy {r : ℝ≥0∞} (hr : r < V.Omega) :
    ∃ s, r < ∑ q ∈ V.haltedBy s, (2⁻¹ : ℝ≥0∞) ^ q.length := by
  classical
  rw [Omega, tsum_eq_iSup_sum, lt_iSup_iff] at hr
  obtain ⟨G, hG⟩ := hr
  choose! s₀ hs₀ using fun q (h : (V.run q).Dom) => V.exists_forall_haltsBy h
  refine ⟨G.sup s₀, hG.trans_le ?_⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset fun q hq => ?_
  rw [Finset.mem_filter] at hq
  have := hs₀ q hq.2 (G.sup s₀) (Finset.le_sup hq.1)
  exact V.mem_haltedBy.2 ⟨this.2, this.1⟩

theorem iSup_omegaNum : ⨆ s, (V.omegaNum s : ℝ≥0∞) / (2 ^ s : ℕ) = V.Omega := by
  have h : ∀ s, (V.omegaNum s : ℝ≥0∞) / (2 ^ s : ℕ) = ∑ q ∈ V.haltedBy s, (2⁻¹ : ℝ≥0∞) ^ q.length :=
    fun s => by rw [← omegaNum_div, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  simp only [h]
  refine le_antisymm (iSup_le V.sum_haltedBy_le) (le_of_forall_lt fun r hr => ?_)
  obtain ⟨s, hs⟩ := V.exists_lt_sum_haltedBy hr
  exact hs.trans_le (le_iSup (fun s => ∑ q ∈ V.haltedBy s, (2⁻¹ : ℝ≥0∞) ^ q.length) s)

/-- **Ω is left-c.e.** (lower semicomputable): it is the supremum of a computable sequence of
rationals. -/
theorem lowerSemicomputable_Omega : LowerSemicomputable fun _ : Unit => V.Omega := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine LowerSemicomputable.of_iSup (g := fun _ s => (V.omegaNum s, 2 ^ s)) ?_
    (fun _ s => by positivity) fun _ => V.iSup_omegaNum.symm
  exact ((V.primrec_omegaNum.comp Primrec.snd).pair
    (hpow.comp (Primrec.const 2) Primrec.snd)).to_comp.to₂

/-- **Kraft's inequality**: the halting probability is at most `1`. -/
theorem Omega_le_one : V.Omega ≤ 1 := by
  classical
  have h := tapeMeasure_exists_prefix_mem V.prefixFree fun _ => True
  simp only [ite_true] at h
  calc V.Omega = ∑' q : {q | (V.run q).Dom}, (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length := by
        rw [Omega, tsum_subtype {q | (V.run q).Dom} fun q => (2⁻¹ : ℝ≥0∞) ^ q.length]
        exact tsum_congr fun q => by simp [Set.indicator]
    _ = tapeMeasure _ := h.symm
    _ ≤ 1 := prob_le_one

end PrefixMachine

/-! ### Ω is random -/

theorem le_encode_replicate_false (k : ℕ) : k ≤ encode (List.replicate k false) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [List.replicate_succ, encode_list_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))

namespace PrefixMachine

variable (V : PrefixMachine (List Bool))

/-- The stage-`s` approximation of `Ω` is within `2^{-|σ|}` of the number `0.σ` from below:
`0.σ < Ω_s + 2^{-|σ|}`, as a decidable comparison of integers. -/
noncomputable def closeAt (σ : List Bool) (s : ℕ) : Bool :=
  decide (wordNum σ * 2 ^ s < V.omegaNum s * 2 ^ σ.length + 2 ^ s)

theorem closeAt_iff {σ : List Bool} {s : ℕ} :
    V.closeAt σ s = true ↔
      (wordNum σ : ℝ≥0∞) * 2⁻¹ ^ σ.length < V.omegaNum s * 2⁻¹ ^ s + 2⁻¹ ^ σ.length := by
  have h1 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k * 2⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  have e1 : (2 : ℝ≥0∞) ^ σ.length * 2 ^ s * ((wordNum σ : ℝ≥0∞) * 2⁻¹ ^ σ.length) =
      ((wordNum σ * 2 ^ s : ℕ) : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) ^ σ.length * 2 ^ s * ((wordNum σ : ℝ≥0∞) * 2⁻¹ ^ σ.length) =
      (wordNum σ : ℝ≥0∞) * 2 ^ s * ((2 : ℝ≥0∞) ^ σ.length * 2⁻¹ ^ σ.length) by ring, h1]
    push_cast; ring
  have e2 : (2 : ℝ≥0∞) ^ σ.length * 2 ^ s *
      ((V.omegaNum s : ℝ≥0∞) * 2⁻¹ ^ s + 2⁻¹ ^ σ.length) =
      ((V.omegaNum s * 2 ^ σ.length + 2 ^ s : ℕ) : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) ^ σ.length * 2 ^ s * ((V.omegaNum s : ℝ≥0∞) * 2⁻¹ ^ s + 2⁻¹ ^ σ.length) =
      (V.omegaNum s : ℝ≥0∞) * 2 ^ σ.length * ((2 : ℝ≥0∞) ^ s * 2⁻¹ ^ s) +
        2 ^ s * ((2 : ℝ≥0∞) ^ σ.length * 2⁻¹ ^ σ.length) by ring, h1, h1]
    push_cast; ring
  rw [closeAt, decide_eq_true_eq,
    ← ENNReal.mul_lt_mul_iff_right (a := (2 : ℝ≥0∞) ^ σ.length * 2 ^ s) (by simp)
      (ENNReal.mul_ne_top (by simp) (by simp)),
    e1, e2, Nat.cast_lt]

theorem primrec_closeAt : Primrec₂ V.closeAt := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h2s : Primrec fun a : List Bool × ℕ => 2 ^ a.2 := hpow.comp (Primrec.const 2) Primrec.snd
  exact Primrec.nat_lt.decide.comp
    (Primrec.nat_mul.comp (primrec_wordNum.comp Primrec.fst) h2s)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (V.primrec_omegaNum.comp Primrec.snd)
      (hpow.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.fst))) h2s)

/-- Some stage approximates `Ω` to within `2⁻ⁿ` of the number given by the first `n` binary
digits of `Ω`. -/
theorem exists_closeAt {ω : Tape} (hω : binVal ω = V.Omega) (n : ℕ) :
    ∃ s, V.closeAt (ω.take n) s = true := by
  have hval : (wordNum (ω.take n) : ℝ≥0∞) * 2⁻¹ ^ n ≤ V.Omega := hω ▸ wordNum_le_binVal ω n
  have key : ∃ s, V.Omega < V.omegaNum s * 2⁻¹ ^ s + 2⁻¹ ^ n := by
    by_cases h : V.Omega < 2⁻¹ ^ n
    · exact ⟨0, h.trans_le le_add_self⟩
    · rw [not_lt] at h
      have h0 : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := by simp
      have hr : V.Omega - 2⁻¹ ^ n < V.Omega :=
        ENNReal.sub_lt_self (ne_top_of_le_ne_top ENNReal.one_ne_top V.Omega_le_one)
          (fun h' => h0 (le_antisymm (h' ▸ h) zero_le)) h0
      obtain ⟨s, hs⟩ := V.exists_lt_sum_haltedBy hr
      rw [← omegaNum_div] at hs
      refine ⟨s, ?_⟩
      calc V.Omega = V.Omega - 2⁻¹ ^ n + 2⁻¹ ^ n := (tsub_add_cancel_of_le h).symm
        _ < _ := ENNReal.add_lt_add_right (by simp) hs
  obtain ⟨s, hs⟩ := key
  refine ⟨s, V.closeAt_iff.2 ?_⟩
  rw [Tape.length_take]
  exact hval.trans_lt hs

/-- If stage `s` is within `2⁻ⁿ` of the first `n` digits of `Ω`, every halting program not seen
to halt by stage `s` has length at least `n`. -/
theorem le_length_of_closeAt {ω : Tape} (hω : binVal ω = V.Omega) {n s : ℕ}
    (hs : V.closeAt (ω.take n) s = true) {q : List Bool} (hq : (V.run q).Dom)
    (hnot : V.haltsBy s q = false) : n ≤ q.length := by
  by_contra hlt
  rw [not_le] at hlt
  have h2 := V.sum_haltedBy_add_le hq hnot
  rw [← omegaNum_div] at h2
  have hfin : (V.omegaNum s : ℝ≥0∞) * 2⁻¹ ^ s ≠ ⊤ := by
    rw [omegaNum_div]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((V.sum_haltedBy_le s).trans V.Omega_le_one)
  have h3 : V.Omega < V.omegaNum s * 2⁻¹ ^ s + (2⁻¹ ^ n + 2⁻¹ ^ n) := by
    have hc := V.closeAt_iff.1 hs
    rw [Tape.length_take] at hc
    calc V.Omega = binVal ω := hω.symm
      _ ≤ wordNum (ω.take n) * 2⁻¹ ^ n + 2⁻¹ ^ n := binVal_le_wordNum_add ω n
      _ < V.omegaNum s * 2⁻¹ ^ s + 2⁻¹ ^ n + 2⁻¹ ^ n := ENNReal.add_lt_add_right (by simp) hc
      _ = _ := add_assoc _ _ _
  have h4 : (2⁻¹ : ℝ≥0∞) ^ q.length < 2⁻¹ ^ n + 2⁻¹ ^ n :=
    (ENNReal.add_lt_add_iff_left hfin).1 (h2.trans_lt h3)
  have h5 : (2⁻¹ : ℝ≥0∞) ^ n ≤ 2⁻¹ ^ (q.length + 1) :=
    pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) hlt
  have h6 := (add_le_add h5 h5).trans_eq (KraftChaitin.inv_two_pow_succ_add_self q.length)
  exact absurd (h4.trans_le h6) (lt_irrefl _)

/-- The partial computable map that, from the first `n` digits of `Ω`, finds a stage that
approximates `Ω` to within `2⁻ⁿ`, and outputs a word whose code exceeds that stage. -/
noncomputable def omegaWitness (σ : List Bool) : Part (List Bool) :=
  (Nat.rfind (fun s => Part.some (V.closeAt σ s) : ℕ →. Bool)).map fun s =>
    List.replicate (s + 1) false

theorem partrec_omegaWitness : Partrec V.omegaWitness :=
  (Partrec.rfind V.primrec_closeAt.to_comp.partrec₂).map
    (KraftChaitin.primrec_replicate_false.comp (Primrec.succ.comp Primrec.snd)).to_comp.to₂

variable {V}

/-- **The initial segments of Ω are incompressible**: `K (Ω₁…ₙ) ≥ n - c`, for the halting
probability of an optimal prefix machine and each of its binary expansions. -/
theorem Optimal.exists_le_KP_take_Omega (hV : V.Optimal) {ω : Tape}
    (hω : binVal ω = V.Omega) : ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ V.KP (ω.take n) + c := by
  obtain ⟨c, hc⟩ := hV.KP_le_of_partrec (V := V) V.partrec_omegaWitness
  refine ⟨c, fun n => ?_⟩
  obtain ⟨s, hs⟩ := V.exists_closeAt hω n
  have hdom : (Nat.rfind (fun s => Part.some (V.closeAt (ω.take n) s) : ℕ →. Bool)).Dom :=
    Nat.rfind_dom.2 ⟨s, by simp [hs], fun _ => trivial⟩
  set s₀ := (Nat.rfind (fun s => Part.some (V.closeAt (ω.take n) s) : ℕ →. Bool)).get hdom
    with hs₀def
  have hs₀ : V.closeAt (ω.take n) s₀ = true := by
    simpa using Nat.rfind_spec (Part.get_mem hdom)
  have hy : List.replicate (s₀ + 1) false ∈ V.omegaWitness (ω.take n) :=
    Part.mem_map _ (Part.get_mem hdom)
  refine le_trans ?_ (hc _ _ hy)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, hp, hpl⟩ := V.exists_eq_KP hlt.ne_top
  rw [← hpl, Nat.cast_lt] at hlt
  have hnot := V.not_haltsBy_of_lt_encode hp
    (Nat.lt_of_succ_le (le_encode_replicate_false (s₀ + 1)))
  exact absurd (V.le_length_of_closeAt hω hs₀ (Part.dom_iff_mem.2 ⟨_, hp⟩) hnot) (not_le.2 hlt)

/-- **Chaitin's Ω is Martin-Löf random**: every binary expansion of the halting probability of
an optimal prefix machine is random for the fair coin. -/
theorem Optimal.isMLRandom_of_binVal_eq_Omega (hV : V.Optimal) {ω : Tape}
    (hω : binVal ω = V.Omega) : IsMLRandom tapeMeasure ω :=
  (isMLRandom_iff_KP hV).2 (hV.exists_le_KP_take_Omega hω)

/-- The binary digits of Ω are not computable. -/
theorem Optimal.not_computable_of_binVal_eq_Omega (hV : V.Optimal) {ω : Tape}
    (hω : binVal ω = V.Omega) : ¬Computable ω := fun h =>
  not_isMLRandom_of_computable h (hV.isMLRandom_of_binVal_eq_Omega hω)

end PrefixMachine

/-! ### Existence of binary expansions -/

/-- Every number in `[0, 1]` has a binary expansion. -/
theorem exists_binVal_eq {x : ℝ≥0∞} (hx : x ≤ 1) : ∃ ω : Tape, binVal ω = x := by
  have hxT : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
  have hx' : x.toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx⟩
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 2) one_lt_two hx'
  refine ⟨fun i => decide (d i = 1), ?_⟩
  have hterm : ∀ i, (bif decide (d i = 1) then (2⁻¹ : ℝ≥0∞) ^ (i + 1) else 0) =
      ENNReal.ofReal (Real.ofDigitsTerm d i) := by
    intro i
    rw [Real.ofDigitsTerm]
    generalize d i = t
    fin_cases t
    · simp
    · have : ENNReal.ofReal (((2 : ℕ) : ℝ) ^ (i + 1))⁻¹ = (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.inv_pow]
        simp
      simpa using this.symm
  rw [binVal, tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.ofDigitsTerm_nonneg) Real.summable_ofDigitsTerm]
  change ENNReal.ofReal (Real.ofDigits d) = x
  rw [hd, ENNReal.ofReal_toReal hxT]

/-- **Non-vacuity**: there is an optimal prefix machine, its halting probability has a binary
expansion, and that expansion is Martin-Löf random. -/
theorem exists_isMLRandom_binVal_eq_Omega :
    ∃ (V : PrefixMachine (List Bool)) (ω : Tape),
      V.Optimal ∧ binVal ω = V.Omega ∧ IsMLRandom tapeMeasure ω := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  obtain ⟨ω, hω⟩ := exists_binVal_eq V.Omega_le_one
  exact ⟨V, ω, hV, hω, hV.isMLRandom_of_binVal_eq_Omega hω⟩

/-- **Optimality cannot be dropped.** The machine whose only program is the empty one has
halting probability `1 = 0.111…`, and that binary expansion is not random. -/
theorem not_isMLRandom_Omega_pure (a : List Bool) :
    binVal (fun _ => true) = (PrefixMachine.pure a).Omega ∧
      ¬IsMLRandom tapeMeasure fun _ => true := by
  refine ⟨?_, not_isMLRandom_const true⟩
  have h1 : binVal (fun _ => true) = 1 := by simpa [binVal] using tsum_inv_two_pow_succ
  have h2 : (PrefixMachine.pure a).Omega = 1 := by
    classical
    rw [PrefixMachine.Omega, tsum_eq_single []]
    · simp [PrefixMachine.pure]
    · intro q hq
      simp [PrefixMachine.pure, hq]
  rw [h1, h2]

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.Optimal.isMLRandom_of_binVal_eq_Omega
#print axioms SOA.Solomonoff.PrefixMachine.lowerSemicomputable_Omega
#print axioms SOA.Solomonoff.exists_isMLRandom_binVal_eq_Omega
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.exists_le_KP_take_Omega
