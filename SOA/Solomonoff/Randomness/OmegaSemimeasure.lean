import SOA.Solomonoff.Randomness.Omega
import SOA.Solomonoff.Prefix.ConditionalCoding

/-!
# Ω for an arbitrary maximal semimeasure (Shen–Uspensky–Vereshchagin, Theorem 100)

`SOA.Solomonoff.Randomness.Omega` proves that the halting probability of an optimal prefix machine
is Martin-Löf random. Shen, Uspensky and Vereshchagin define `Ω = ∑ₙ m(n)` for a *maximal* lower
semicomputable semimeasure `m` on the natural numbers and note that "the value of `Ω` depends on
the choice of a maximal lower semicomputable semimeasure, but the statement remains true for
every choice". This file proves the statement for every choice.

## Main definitions

* `SUV.omegaPair q s`: an exact rational `num / den` for the stage-`s` sum
  `∑_{x < s} q(x, s)` of a standard approximation `q` of `m`, computed by one fold.
* `SUV.closeAt q σ s`: the decidable test `0.σ < Ω_s + 2^{-|σ|}`.

## Main results

* `IsUniversalSemimeasure.isMLRandom_of_binVal_eq_tsum`: **SUV, Theorem 100, for every maximal
  semimeasure**: if `m : ℕ → ℝ≥0∞` is a universal lower semicomputable discrete semimeasure, every
  binary expansion of `∑ₙ m(n)` is Martin-Löf random.
* `IsUniversalSemimeasure.exists_le_KP_take`: the quantitative form `K(Ω₁…ₙ) ≥ n - c`.
* `not_isMLRandom_tsum_pure`: universality cannot be dropped.

## References

* A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, AMS (2017), §5.7, Theorem 100 and the remark after
  its statement.

## Fidelity

* **Source.** "The binary representation of `Ω` is ML-random with respect to the uniform
  distribution", for `Ω = ∑ₙ m(n)` with `m` a maximal lower semicomputable semimeasure on `ℕ`.
* **Proved.** Exactly that, for every `m` satisfying `IsUniversalSemimeasure` (lower
  semicomputable, total mass at most `1`, dominating every lower semicomputable semimeasure up to
  a constant factor), and every binary expansion. The proof is the source's: from the first `n`
  digits of `Ω` find a stage `s` with `Ω < Ω_s + 2 · 2⁻ⁿ`; the number `s` is not counted at stage
  `s`, so `m(s) < 2 · 2⁻ⁿ`, while `m(s) ≥ 2^{-K(Ω₁…ₙ) - c}` because `s` is computed from
  `Ω₁…ₙ` and `m` is maximal. The stage sums are exact rationals (one common denominator), not
  dyadic truncations.
* **Negative test.** Maximality cannot be dropped: the point mass at `0` is a lower
  semicomputable semimeasure with sum `1 = 0.111…`, which is not random
  (`not_isMLRandom_tsum_pure`).
* **Non-vacuity.** `exists_isMLRandom_binVal_eq_tsum`: `m = 2^{-K}` for an optimal machine is
  maximal, and its sum has a binary expansion.
-/

open MeasureTheory Set InformationTheory Encodable
open scoped ENNReal

namespace SOA.Solomonoff

namespace SUV

variable (q : ℕ → ℕ → ℕ × ℕ)

/-- One step of the exact rational sum: `n/d + a/b = (n b + a d) / (d b)`. -/
def omegaStep (s : ℕ) (acc : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  (acc.1 * (q x s).2 + (q x s).1 * acc.2, acc.2 * (q x s).2)

/-- The first `k` terms of the stage-`s` sum, as a pair `(numerator, denominator)`. -/
def omegaAux (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => omegaStep q s (omegaAux s k) k

/-- The stage-`s` sum `∑_{x < s} q(x, s)` as a pair `(numerator, denominator)`. -/
def omegaPair (s : ℕ) : ℕ × ℕ := omegaAux q s s

theorem omegaAux_eq_rec (s k : ℕ) :
    omegaAux q s k = Nat.rec (motive := fun _ => ℕ × ℕ) (0, 1) (fun y IH => omegaStep q s IH y) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [omegaAux, ih]

theorem omegaAux_eq_foldl (s k : ℕ) : omegaAux q s k = (List.range k).foldl (omegaStep q s) (0, 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [omegaAux, ih, List.range_succ, List.foldl_append]; rfl

/-- The stage-`s` sum. -/
noncomputable def omegaStage (s : ℕ) : ℝ≥0∞ :=
  ∑ x ∈ Finset.range s, ((q x s).1 : ℝ≥0∞) / (q x s).2

variable {q}

theorem div_add_div_nat {n d a b : ℕ} (hd : d ≠ 0) (hb : b ≠ 0) :
    (((n * b + a * d : ℕ) : ℝ≥0∞) / ((d * b : ℕ) : ℝ≥0∞)) =
      (n : ℝ≥0∞) / d + (a : ℝ≥0∞) / b := by
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  push_cast
  rw [ENNReal.add_div, ENNReal.mul_div_mul_right _ _ hb' (ENNReal.natCast_ne_top b), mul_comm
    (d : ℝ≥0∞) b, ENNReal.mul_div_mul_right _ _ hd' (ENNReal.natCast_ne_top d)]

theorem foldl_omegaStep (hpos : ∀ x s, (q x s).2 ≠ 0) (s : ℕ) (L : List ℕ) (acc : ℕ × ℕ)
    (hacc : acc.2 ≠ 0) :
    (L.foldl (omegaStep q s) acc).2 ≠ 0 ∧
      ((L.foldl (omegaStep q s) acc).1 : ℝ≥0∞) / (L.foldl (omegaStep q s) acc).2 =
        (acc.1 : ℝ≥0∞) / acc.2 + (L.map fun x => ((q x s).1 : ℝ≥0∞) / (q x s).2).sum := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons x L ih =>
    have hacc' : (omegaStep q s acc x).2 ≠ 0 := Nat.mul_ne_zero hacc (hpos x s)
    obtain ⟨h1, h2⟩ := ih _ hacc'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, omegaStep, div_add_div_nat hacc (hpos x s), List.map_cons,
      List.sum_cons, add_assoc]

theorem omegaPair_snd_ne_zero (hpos : ∀ x s, (q x s).2 ≠ 0) (s : ℕ) : (omegaPair q s).2 ≠ 0 :=
  by rw [omegaPair, omegaAux_eq_foldl]; exact (foldl_omegaStep hpos s _ (0, 1) one_ne_zero).1

theorem omegaPair_div (hpos : ∀ x s, (q x s).2 ≠ 0) (s : ℕ) :
    ((omegaPair q s).1 : ℝ≥0∞) / (omegaPair q s).2 = omegaStage q s := by
  rw [omegaPair, omegaAux_eq_foldl, (foldl_omegaStep hpos s _ (0, 1) one_ne_zero).2, omegaStage,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp

theorem primrec_omegaPair (hq : Computable₂ q) : Computable (omegaPair q) := by
  have hstep : Computable₂ fun (s : ℕ) (p : (ℕ × ℕ) × ℕ) => omegaStep q s p.1 p.2 := by
    have hqx : Computable fun a : ℕ × (ℕ × ℕ) × ℕ => q a.2.2 a.1 :=
      hq.comp (Computable.snd.comp Computable.snd) Computable.fst
    exact (Computable.pair
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp hqx))
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hqx)
          (Computable.snd.comp (Computable.fst.comp Computable.snd))))
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp hqx))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const (0, 1))
    ((hstep.comp Computable.fst (Computable.pair (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd))).to₂)).of_eq fun s => ?_
  rw [omegaPair, omegaAux_eq_rec]
  rfl

variable (q) in
/-- `0.σ < Ω_s + 2^{-|σ|}`, as a decidable comparison of integers. -/
def closeAt (σ : List Bool) (s : ℕ) : Bool :=
  decide (wordNum σ * (omegaPair q s).2 < (omegaPair q s).1 * 2 ^ σ.length + (omegaPair q s).2)

theorem closeAt_iff (hpos : ∀ x s, (q x s).2 ≠ 0) {σ : List Bool} {s : ℕ} :
    closeAt q σ s = true ↔
      (wordNum σ : ℝ≥0∞) * 2⁻¹ ^ σ.length < omegaStage q s + 2⁻¹ ^ σ.length := by
  set N := (omegaPair q s).1
  set D := (omegaPair q s).2
  have hD : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast omegaPair_snd_ne_zero hpos s
  have h1 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k * 2⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  have e1 : (D : ℝ≥0∞) * 2 ^ σ.length * ((wordNum σ : ℝ≥0∞) * 2⁻¹ ^ σ.length) =
      ((wordNum σ * D : ℕ) : ℝ≥0∞) := by
    rw [show (D : ℝ≥0∞) * 2 ^ σ.length * ((wordNum σ : ℝ≥0∞) * 2⁻¹ ^ σ.length) =
      (wordNum σ : ℝ≥0∞) * D * ((2 : ℝ≥0∞) ^ σ.length * 2⁻¹ ^ σ.length) by ring, h1]
    push_cast; ring
  have e2 : (D : ℝ≥0∞) * 2 ^ σ.length * (omegaStage q s + 2⁻¹ ^ σ.length) =
      ((N * 2 ^ σ.length + D : ℕ) : ℝ≥0∞) := by
    rw [← omegaPair_div hpos s]
    rw [show (D : ℝ≥0∞) * 2 ^ σ.length * ((N : ℝ≥0∞) / D + 2⁻¹ ^ σ.length) =
      (N : ℝ≥0∞) / D * D * 2 ^ σ.length + D * ((2 : ℝ≥0∞) ^ σ.length * 2⁻¹ ^ σ.length) by ring,
      h1, ENNReal.div_mul_cancel hD (ENNReal.natCast_ne_top D)]
    push_cast; ring
  rw [closeAt, decide_eq_true_eq,
    ← ENNReal.mul_lt_mul_iff_right (a := (D : ℝ≥0∞) * 2 ^ σ.length)
      (mul_ne_zero hD (by simp)) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top D) (by simp)),
    e1, e2, Nat.cast_lt]

theorem computable_closeAt (hq : Computable₂ q) : Computable₂ (closeAt q) := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hp : Computable fun a : List Bool × ℕ => omegaPair q a.2 :=
    (primrec_omegaPair hq).comp Computable.snd
  exact (Primrec.nat_lt.decide.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (primrec_wordNum.to_comp.comp Computable.fst)
      (Computable.snd.comp hp))
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hp)
      (hpow.to_comp.comp (Computable.const 2) (Computable.list_length.comp Computable.fst)))
      (Computable.snd.comp hp)))

variable {m : ℕ → ℝ≥0∞} (hmono : ∀ x, Monotone fun s => ((q x s).1 : ℝ≥0∞) / (q x s).2)
  (hsup : ∀ x, m x = ⨆ s, ((q x s).1 : ℝ≥0∞) / (q x s).2)
include hsup

omit hsup in
theorem le_of_le_iSup {f : ℕ → ℝ≥0∞} {g : ℝ≥0∞} (h : g = ⨆ s, f s) (s : ℕ) : f s ≤ g :=
  h ▸ le_iSup f s

theorem omegaStage_le_sum (s : ℕ) : omegaStage q s ≤ ∑ x ∈ Finset.range s, m x :=
  Finset.sum_le_sum fun x _ => le_of_le_iSup (hsup x) s

theorem omegaStage_add_le {s x : ℕ} (hx : s ≤ x) : omegaStage q s + m x ≤ ∑' y, m y := by
  have hnot : x ∉ Finset.range s := by simpa using hx
  calc omegaStage q s + m x ≤ ∑ y ∈ Finset.range s, m y + m x :=
        add_le_add (omegaStage_le_sum hsup s) le_rfl
    _ = ∑ y ∈ insert x (Finset.range s), m y := by rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑' y, m y := sum_le_tsum _

include hmono in
theorem exists_lt_omegaStage {r : ℝ≥0∞} (hr : r < ∑' y, m y) : ∃ s, r < omegaStage q s := by
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hr
  obtain ⟨G, hG⟩ := hr
  simp only [hsup] at hG
  rw [ENNReal.finsetSum_iSup_of_monotone hmono, lt_iSup_iff] at hG
  obtain ⟨s, hs⟩ := hG
  refine ⟨max s (G.sup id + 1), hs.trans_le ?_⟩
  calc ∑ x ∈ G, ((q x s).1 : ℝ≥0∞) / (q x s).2
      ≤ ∑ x ∈ G, ((q x (max s (G.sup id + 1))).1 : ℝ≥0∞) / (q x (max s (G.sup id + 1))).2 :=
        Finset.sum_le_sum fun x _ => hmono x (le_max_left _ _)
    _ ≤ omegaStage q (max s (G.sup id + 1)) := by
        refine Finset.sum_le_sum_of_subset fun x hx => Finset.mem_range.2 ?_
        exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)) (le_max_right _ _)

include hmono in
theorem exists_closeAt (hpos : ∀ x s, (q x s).2 ≠ 0) (hsum : ∑' y, m y ≤ 1) {ω : Tape}
    (hω : binVal ω = ∑' y, m y) (n : ℕ) : ∃ s, closeAt q (ω.take n) s = true := by
  have hval : (wordNum (ω.take n) : ℝ≥0∞) * 2⁻¹ ^ n ≤ ∑' y, m y := hω ▸ wordNum_le_binVal ω n
  have key : ∃ s, ∑' y, m y < omegaStage q s + 2⁻¹ ^ n := by
    by_cases h : ∑' y, m y < 2⁻¹ ^ n
    · exact ⟨0, h.trans_le le_add_self⟩
    · rw [not_lt] at h
      have h0 : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := by simp
      have hr : ∑' y, m y - 2⁻¹ ^ n < ∑' y, m y :=
        ENNReal.sub_lt_self (ne_top_of_le_ne_top ENNReal.one_ne_top hsum)
          (fun h' => h0 (le_antisymm (h' ▸ h) zero_le)) h0
      obtain ⟨s, hs⟩ := exists_lt_omegaStage hmono hsup hr
      refine ⟨s, ?_⟩
      calc ∑' y, m y = ∑' y, m y - 2⁻¹ ^ n + 2⁻¹ ^ n := (tsub_add_cancel_of_le h).symm
        _ < _ := ENNReal.add_lt_add_right (by simp) hs
  obtain ⟨s, hs⟩ := key
  refine ⟨s, (closeAt_iff hpos).2 ?_⟩
  rw [Tape.length_take]
  exact hval.trans_lt hs

/-- If stage `s` is within `2⁻ⁿ` of the first `n` digits of `Ω`, then `m(s) < 2 · 2⁻ⁿ`. -/
theorem lt_of_closeAt (hpos : ∀ x s, (q x s).2 ≠ 0) (hsum : ∑' y, m y ≤ 1) {ω : Tape}
    (hω : binVal ω = ∑' y, m y) {n s : ℕ} (hs : closeAt q (ω.take n) s = true) :
    m s < 2⁻¹ ^ n + 2⁻¹ ^ n := by
  have h2 := omegaStage_add_le hsup (le_refl s)
  have hfin : omegaStage q s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (((omegaStage_le_sum hsup s).trans (sum_le_tsum _)).trans hsum)
  have h3 : ∑' y, m y < omegaStage q s + (2⁻¹ ^ n + 2⁻¹ ^ n) := by
    have hc := (closeAt_iff hpos).1 hs
    rw [Tape.length_take] at hc
    calc ∑' y, m y = binVal ω := hω.symm
      _ ≤ wordNum (ω.take n) * 2⁻¹ ^ n + 2⁻¹ ^ n := binVal_le_wordNum_add ω n
      _ < omegaStage q s + 2⁻¹ ^ n + 2⁻¹ ^ n := ENNReal.add_lt_add_right (by simp) hc
      _ = _ := add_assoc _ _ _
  exact (ENNReal.add_lt_add_iff_left hfin).1 (h2.trans_lt h3)

end SUV

/-! ### Ω of a maximal semimeasure is random -/

/-- **The initial segments of `Ω = ∑ₙ m(n)` are incompressible**, for every maximal lower
semicomputable semimeasure `m` on `ℕ`: `K(Ω₁…ₙ) ≥ n - c`, with `K` on any prefix machine. -/
theorem IsUniversalSemimeasure.exists_le_KP_take {m : ℕ → ℝ≥0∞} (hm : IsUniversalSemimeasure m)
    (V : PrefixMachine (List Bool)) {ω : Tape} (hω : binVal ω = ∑' y, m y) :
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ V.KP (ω.take n) + c := by
  obtain ⟨q, hq, hpos, hmono, hsup⟩ := (lowerSemicomputable_iff_standard.1 hm.1)
  obtain ⟨N, hN⟩ := PrefixMachine.exists_optimal ℕ
  -- `m` dominates `2^{-K_N}`
  obtain ⟨c₁, hc₁⟩ := hm.2.2 _ N.lowerSemicomputable_twoPowNeg_KP N.tsum_twoPowNeg_KP_le_one
  -- the witness: the first stage close to `0.σ`
  let wit : List Bool →. ℕ := fun σ => Nat.rfind fun s => Part.some (SUV.closeAt q σ s)
  have hwit : Partrec wit := Partrec.rfind (SUV.computable_closeAt hq).partrec₂
  obtain ⟨c₂, hc₂⟩ := hN.KP_le_of_partrec (V := V) hwit
  refine ⟨c₂ + (c₁ + 1), fun n => ?_⟩
  obtain ⟨s, hs⟩ := SUV.exists_closeAt hmono hsup hpos hm.2.1 hω n
  have hdom : (wit (ω.take n)).Dom := Nat.rfind_dom.2 ⟨s, by simp [hs], fun _ => trivial⟩
  set s₀ := (wit (ω.take n)).get hdom
  have hs₀ : SUV.closeAt q (ω.take n) s₀ = true := by simpa using Nat.rfind_spec (Part.get_mem hdom)
  have hlt := SUV.lt_of_closeAt hsup hpos hm.2.1 hω hs₀
  have hK := hc₂ (ω.take n) s₀ (Part.get_mem hdom)
  rw [Nat.cast_add, ← add_assoc]
  refine le_add_of_twoPowNeg_le ?_
  calc twoPowNeg (V.KP (ω.take n) + c₂) ≤ twoPowNeg (N.KP s₀) := twoPowNeg_antitone hK
    _ ≤ 2 ^ c₁ * m s₀ := hc₁ s₀
    _ ≤ 2 ^ c₁ * (2⁻¹ ^ n + 2⁻¹ ^ n) := by gcongr
    _ = 2 ^ (c₁ + 1) * twoPowNeg n := by
        rw [twoPowNeg_coe, ← two_mul, pow_succ, mul_assoc]

/-- **Shen–Uspensky–Vereshchagin, Theorem 100, for every maximal semimeasure.** If `m` is a
universal (maximal) lower semicomputable discrete semimeasure on `ℕ`, every binary expansion of
`Ω = ∑ₙ m(n)` is Martin-Löf random for the fair coin. -/
theorem IsUniversalSemimeasure.isMLRandom_of_binVal_eq_tsum {m : ℕ → ℝ≥0∞}
    (hm : IsUniversalSemimeasure m) {ω : Tape} (hω : binVal ω = ∑' y, m y) :
    IsMLRandom tapeMeasure ω := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  exact (isMLRandom_iff_KP hV).2 (hm.exists_le_KP_take V hω)

/-- **Non-vacuity**: a maximal semimeasure on `ℕ` whose sum has a random binary expansion. -/
theorem exists_isMLRandom_binVal_eq_tsum : ∃ (m : ℕ → ℝ≥0∞) (ω : Tape),
    IsUniversalSemimeasure m ∧ binVal ω = ∑' y, m y ∧ IsMLRandom tapeMeasure ω := by
  obtain ⟨N, hN⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨ω, hω⟩ := exists_binVal_eq N.tsum_twoPowNeg_KP_le_one
  exact ⟨_, ω, hN.isUniversalSemimeasure, hω, hN.isUniversalSemimeasure.isMLRandom_of_binVal_eq_tsum hω⟩

/-- **Maximality cannot be dropped.** The point mass at `0` is a lower semicomputable
semimeasure with sum `1 = 0.111…`, and that binary expansion is not random. -/
theorem not_isMLRandom_tsum_pure :
    LowerSemicomputable (fun y : ℕ => if y = 0 then (1 : ℝ≥0∞) else 0) ∧
      binVal (fun _ => true) = ∑' y : ℕ, (if y = 0 then (1 : ℝ≥0∞) else 0) ∧
      ¬IsMLRandom tapeMeasure fun _ => true := by
  refine ⟨⟨fun y _ => (if y = 0 then 1 else 0, 1),
    ((Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 1)
      (Primrec.const 0)).pair (Primrec.const 1)).to_comp.to₂,
    fun _ => monotone_const, fun y => by by_cases h : y = 0 <;> simp [h]⟩, ?_,
    not_isMLRandom_const true⟩
  rw [tsum_ite_eq]
  simpa [binVal] using tsum_inv_two_pow_succ

end SOA.Solomonoff

#print axioms SOA.Solomonoff.IsUniversalSemimeasure.isMLRandom_of_binVal_eq_tsum
#print axioms SOA.Solomonoff.IsUniversalSemimeasure.exists_le_KP_take
#print axioms SOA.Solomonoff.exists_isMLRandom_binVal_eq_tsum
#print axioms SOA.Solomonoff.not_isMLRandom_tsum_pure
