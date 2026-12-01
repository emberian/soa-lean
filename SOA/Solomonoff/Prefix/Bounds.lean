import SOA.Solomonoff.Prefix.ConditionalCoding
import SOA.Solomonoff.Convergence

/-!
# Upper and lower bounds for prefix complexity

The standard quantitative facts about the prefix complexity `K` of an optimal prefix machine
(`PrefixMachine.Optimal`), for binary strings and natural numbers. All upper bounds are
applications of the coding theorem (`PrefixMachine.Optimal.KP_le_of_le`): exhibit a lower
semicomputable semimeasure. All lower bounds are counting arguments from Kraft's inequality.

## Main results

Upper bounds (each with an unspecified additive constant):

* `PrefixMachine.Optimal.KP_map_le`: computable maps, `K(f x) ≤ K(x) + c`.
* `PrefixMachine.Optimal.KP_pair_le_add`: **subadditivity**, `K(x, y) ≤ K(x) + K(y) + c`.
* `PrefixMachine.Optimal.KP_le_of_tsum_le_one`: `K(x) ≤ f x + c` for every computable `f` with
  `∑ 2^{-f x} ≤ 1`.
* `PrefixMachine.Optimal.KP_le_length_add`: **`K(x) ≤ |x| + K(|x|) + c`**, Gács (1.7.6).
* `PrefixMachine.Optimal.KP_le_length_add_two_mul`: `K(x) ≤ |x| + 2 * size |x| + c`, where
  `Nat.size m = ⌊log₂ m⌋ + 1` for `m ≠ 0`: Gács's `K(x) <⁺ n + 2 log n`.
* `PrefixMachine.Optimal.KP_nat_le`, `KP_nat_le_size_add`, `KP_nat_le_size_add_two_mul`:
  `K(n) ≤ n + c`, `K(n) ≤ size n + K(size n) + c` and `K(n) ≤ size n + 2 * size (size n) + c`
  (`log n + 2 log log n`).

Lower bounds:

* `PrefixMachine.card_le_two_pow_of_KP_le`, `PrefixMachine.finite_setOf_KP_le`: at most `2 ^ k`
  objects have `K ≤ k`. This holds for every prefix machine.
* `PrefixMachine.card_filter_KP_add_lt`, `PrefixMachine.two_pow_lt_card_filter_add`:
  **incompressibility**. Fewer than `2 ^ (n - c)` strings of length `n` have `K < n - c`.
* `PrefixMachine.exists_length_eq_le_KP`: for every `n` some string of length `n` has `K ≥ n`.
* `PrefixMachine.Optimal.card_mul_two_pow_le`: the **counting theorem** (usually attributed to
  Chaitin, whose paper was not consulted; the source here is Gács, after (1.7.6)): at most
  `2 ^ (n - r + c)` strings of length `n` have `K(x) ≤ n + K(n) - r`.
* `PrefixMachine.Optimal.exists_length_add_KP_le`: so `K(x) ≥ n + K(n) - c` for some `x` of
  every length `n`: the bound `KP_le_length_add` is attained up to a constant.
* `PrefixMachine.not_exists_KP_le_length_add`: `K(x) ≤ |x| + c` is false, on every prefix
  machine.
* `PrefixMachine.infinite_setOf_lt_KP`: if `∑ 2^{-f x} = ∞` then `K(x) > f x` infinitely often;
  `PrefixMachine.infinite_setOf_size_lt_KP`, `PrefixMachine.infinite_setOf_size_add_lt_KP`:
  `K(n) > size n + c` for infinitely many `n`, for every `c`.

## Fidelity

* Gács, formula (1.7.6): "`K(x) <⁺ l(x) + K(l(x))`". Proved as `KP_le_length_add`, for an
  optimal machine on strings and *every* prefix machine on lengths (optimality of the second is
  not needed for the upper bound).
* Gács, after (1.7.6): "there is a constant `c` such that `2^{-n} ∑_{l(p) = n} 2^{-K(p)} ≤
  c 2^{-n} m(n)`. From this, Markov's Inequality gives that the number of strings `p ∈ 𝔹ⁿ` with
  `K(p) < n - k` is at most `c 2^{n-k}`." As printed, the first display has a stray factor
  `2^{-n}` on both sides and the threshold reads `n - k`; the Markov step from the display gives
  the threshold `n + K(n) - k`, which is the claim the surrounding text needs ("the estimate
  (1.7.6) is exact for most binary strings"). That is what `card_mul_two_pow_le` proves. The
  literal printed statement, with threshold `n - k`, is also true, with `c = 1`, for every prefix
  machine: `card_filter_KP_add_lt`. So the printed sentence is not false; it is the trivial
  Kraft count, and it does not follow from the display nor say that (1.7.6) is exact.
* Gács, Theorem 1.6.2 and the sentence after it: "`K(x) <⁺ J(n)`" with `J(n) = n + 2 log n`.
  Proved as `KP_le_length_add_two_mul`, with `Nat.size` for the logarithm.
* Negative tests: `not_exists_KP_le_length_add` (the term `K(|x|)` cannot be dropped);
  `infinite_setOf_size_add_lt_KP` (`K(n) ≤ log n + c` fails infinitely often, for every `c`);
  the hypothesis `∑ 2^{-f x} ≤ 1` of `KP_le_of_tsum_le_one` is necessary
  by `PrefixMachine.tsum_twoPowNeg_KP_le_one`.
* Non-vacuity: optimal prefix machines exist on every `Primcodable` type
  (`PrefixMachine.exists_optimal`); the closing `example`s instantiate the bounds there.

## References

* P. Gács, *Lecture notes on descriptional complexity and randomness*, Boston University
  (`source/w3/gacs-ait-notes.pdf`), §1.6 (Theorem 1.6.2) and §1.7 (formula (1.7.6),
  Theorem 1.7.3 and the paragraph before Definition 1.7.4).
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable

variable {α β : Type} [Primcodable α] [Primcodable β]

/-! ### Sums over binary strings by length -/

theorem card_wordsOfLength (n : ℕ) : (wordsOfLength n).card = 2 ^ n := by
  rw [wordsOfLength, List.toFinset_card_of_nodup (nodup_bitWords n), length_bitWords]

/-- A sum over all binary strings is a sum over lengths of the sums over the strings of each
length. -/
theorem tsum_eq_tsum_sum_wordsOfLength (F : List Bool → ℝ≥0∞) :
    ∑' x, F x = ∑' n, ∑ x ∈ wordsOfLength n, F x := by
  rw [← tsum_fiberwise F List.length]
  refine tsum_congr fun n => ?_
  have hset : List.length ⁻¹' {n} = ((wordsOfLength n : Finset (List Bool)) : Set (List Bool)) := by
    ext x
    simp [mem_wordsOfLength]
  rw [tsum_congr_set_coe F hset, Finset.tsum_subtype']

/-- The uniform weights `2^{-|x|}` turn a sum over strings into a sum over lengths. -/
theorem tsum_inv_two_pow_length_mul (g : ℕ → ℝ≥0∞) :
    ∑' x : List Bool, (2⁻¹ : ℝ≥0∞) ^ x.length * g x.length = ∑' n, g n := by
  rw [tsum_eq_tsum_sum_wordsOfLength]
  refine tsum_congr fun n => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [mem_wordsOfLength.1 hx],
    Finset.sum_const, card_wordsOfLength, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]

/-! ### Binary notation -/

/-- The number with the given binary digits, least significant first. -/
def natOfBits (l : List Bool) : ℕ := l.foldr (fun b n => 2 * n + b.toNat) 0

theorem natOfBits_bits (n : ℕ) : natOfBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [natOfBits]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    rw [natOfBits] at ih ⊢
    rw [List.foldr_cons, ih, Nat.bit_val]

theorem primrec_natOfBits : Primrec natOfBits :=
  Primrec.list_foldr (f := fun l : List Bool => l) (g := fun _ => 0)
    (h := fun _ (p : Bool × ℕ) => 2 * p.2 + p.1.toNat) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      ((Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)).of_eq
        fun p => by rcases p.2.1 <;> rfl))

namespace PrefixMachine

/-! ### Upper bounds -/

theorem KP_map_le (V : PrefixMachine α) {f : α → β} (hf : Computable f) (x : α) :
    (V.map f hf).KP (f x) ≤ V.KP x := by
  by_cases hK : V.KP x = ⊤
  · simp [hK]
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hK
  rw [← hql]
  exact KP_le _ (Part.mem_map f hq)

namespace Optimal

/-- **Computable maps cost a constant**: `K(f x) ≤ K(x) + c`. -/
theorem KP_map_le {V : PrefixMachine β} (hV : V.Optimal) (V' : PrefixMachine α) {f : α → β}
    (hf : Computable f) : ∃ c : ℕ, ∀ x, V.KP (f x) ≤ V'.KP x + c := by
  obtain ⟨c, hc⟩ := hV (V'.map f hf)
  exact ⟨c, fun x => (hc (f x)).trans (add_le_add_left (V'.KP_map_le hf x) _)⟩

/-- **Subadditivity of prefix complexity**: `K(x, y) ≤ K(x) + K(y) + c`. -/
theorem KP_pair_le_add {P : PrefixMachine (α × β)} (hP : P.Optimal) (V : PrefixMachine α)
    (V' : PrefixMachine β) : ∃ c : ℕ, ∀ x y, P.KP (x, y) ≤ V.KP x + V'.KP y + c := by
  obtain ⟨c, hc⟩ := hP.KP_pair_le V (V'.toCond (α × List Bool))
  refine ⟨c, fun x y => ?_⟩
  by_cases hK : V.KP x = ⊤
  · simp [hK]
  obtain ⟨p, hp, hpl⟩ := V.exists_eq_KP hK
  rw [← hpl]
  exact hc x y p hp

/-- **Every computable Kraft bound is an upper bound for `K`**: if `f` is computable and
`∑ 2^{-f x} ≤ 1` then `K(x) ≤ f x + c`. -/
theorem KP_le_of_tsum_le_one {V : PrefixMachine α} (hV : V.Optimal) {f : α → ℕ}
    (hf : Computable f) (hsum : ∑' x, (2⁻¹ : ℝ≥0∞) ^ f x ≤ 1) :
    ∃ c : ℕ, ∀ x, V.KP x ≤ f x + c := by
  obtain ⟨c, hc⟩ := hV.KP_le_of_le (LowerSemicomputable.inv_two_pow hf) hsum
  exact ⟨c, fun x => hc x (f x) (by rw [twoPowNeg_coe])⟩

/-- `K(n) ≤ n + c` for natural numbers. -/
theorem KP_nat_le {V : PrefixMachine ℕ} (hV : V.Optimal) : ∃ c : ℕ, ∀ n, V.KP n ≤ n + c := by
  obtain ⟨c, hc⟩ := hV.KP_le_of_tsum_le_one (f := fun n => n + 1) Computable.succ (by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel (by simp) (by simp)])
  refine ⟨c + 1, fun n => (hc n).trans (le_of_eq ?_)⟩
  push_cast
  ring

/-- **`K(x) ≤ |x| + K(|x|) + c`** (Gács, formula (1.7.6)), for an optimal prefix machine `V` on
binary strings and any prefix machine `N` on lengths. -/
theorem KP_le_length_add {V : PrefixMachine (List Bool)} (hV : V.Optimal) (N : PrefixMachine ℕ) :
    ∃ c : ℕ, ∀ x, V.KP x ≤ x.length + N.KP x.length + c := by
  have hμ : LowerSemicomputable fun x : List Bool =>
      (2⁻¹ : ℝ≥0∞) ^ x.length * twoPowNeg (N.KP x.length) :=
    (LowerSemicomputable.inv_two_pow Computable.list_length).mul
      (N.lowerSemicomputable_twoPowNeg_KP.comp Computable.list_length)
  obtain ⟨c, hc⟩ := hV.KP_le_of_le hμ (by
    rw [tsum_inv_two_pow_length_mul fun n => twoPowNeg (N.KP n)]
    exact N.tsum_twoPowNeg_KP_le_one)
  exact ⟨c, fun x => hc x _ (by rw [twoPowNeg_add, twoPowNeg_coe])⟩

/-- `K(n) ≤ size n + K(size n) + c`, where `size n` is the number of binary digits of `n`
(compare Gács, Theorem 1.7.3). -/
theorem KP_nat_le_size_add {V : PrefixMachine ℕ} (hV : V.Optimal) (N : PrefixMachine ℕ) :
    ∃ c : ℕ, ∀ n, V.KP n ≤ n.size + N.KP n.size + c := by
  obtain ⟨S, hS⟩ := exists_optimal (List Bool)
  obtain ⟨c₁, h₁⟩ := hV.KP_map_le S primrec_natOfBits.to_comp
  obtain ⟨c₂, h₂⟩ := hS.KP_le_length_add N
  refine ⟨c₂ + c₁, fun n => ?_⟩
  have h := (h₁ n.bits).trans (add_le_add_left (h₂ n.bits) _)
  rw [natOfBits_bits, Nat.size_eq_bits_len] at h
  rwa [Nat.cast_add, ← add_assoc]

/-- `K(n) ≤ 2 * size n + c`. -/
theorem KP_nat_le_two_mul_size {V : PrefixMachine ℕ} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ n, V.KP n ≤ 2 * n.size + c := by
  obtain ⟨c₁, h₁⟩ := hV.KP_nat_le_size_add V
  obtain ⟨c₂, h₂⟩ := hV.KP_nat_le
  refine ⟨c₂ + c₁, fun n => (h₁ n).trans ?_⟩
  calc (n.size : ℕ∞) + V.KP n.size + c₁ ≤ n.size + (n.size + c₂) + c₁ := by
        gcongr
        exact h₂ _
    _ = 2 * n.size + (c₂ + c₁ : ℕ) := by push_cast; ring

/-- **`K(n) ≤ log n + 2 log log n + c`**, with `Nat.size` for the logarithm. -/
theorem KP_nat_le_size_add_two_mul {V : PrefixMachine ℕ} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ n, V.KP n ≤ n.size + 2 * n.size.size + c := by
  obtain ⟨c₁, h₁⟩ := hV.KP_nat_le_size_add V
  obtain ⟨c₂, h₂⟩ := hV.KP_nat_le_two_mul_size
  refine ⟨c₂ + c₁, fun n => (h₁ n).trans ?_⟩
  calc (n.size : ℕ∞) + V.KP n.size + c₁ ≤ n.size + (2 * n.size.size + c₂) + c₁ := by
        gcongr
        exact h₂ _
    _ = n.size + 2 * n.size.size + (c₂ + c₁ : ℕ) := by push_cast; ring

/-- **`K(x) ≤ |x| + 2 log |x| + c`** (Gács, Theorem 1.6.2 and the remark after it), with
`Nat.size` for the logarithm. -/
theorem KP_le_length_add_two_mul {V : PrefixMachine (List Bool)} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ x, V.KP x ≤ x.length + 2 * x.length.size + c := by
  obtain ⟨N, hN⟩ := exists_optimal ℕ
  obtain ⟨c₁, h₁⟩ := hV.KP_le_length_add N
  obtain ⟨c₂, h₂⟩ := hN.KP_nat_le_two_mul_size
  refine ⟨c₂ + c₁, fun x => (h₁ x).trans ?_⟩
  calc (x.length : ℕ∞) + N.KP x.length + c₁ ≤ x.length + (2 * x.length.size + c₂) + c₁ := by
        gcongr
        exact h₂ _
    _ = x.length + 2 * x.length.size + (c₂ + c₁ : ℕ) := by push_cast; ring

end Optimal

/-! ### Counting: few objects are simple -/

/-- **At most `2 ^ k` objects have prefix complexity at most `k`**, on any prefix machine (by
Kraft's inequality). -/
theorem card_le_two_pow_of_KP_le (V : PrefixMachine α) {k : ℕ} {s : Finset α}
    (hs : ∀ x ∈ s, V.KP x ≤ k) : s.card ≤ 2 ^ k := by
  have h1 : (s.card : ℝ≥0∞) * 2⁻¹ ^ k ≤ 1 :=
    calc (s.card : ℝ≥0∞) * 2⁻¹ ^ k = ∑ _x ∈ s, (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, twoPowNeg (V.KP x) :=
          Finset.sum_le_sum fun x hx => by
            rw [← twoPowNeg_coe]
            exact twoPowNeg_antitone (hs x hx)
      _ ≤ ∑' x, twoPowNeg (V.KP x) := sum_le_tsum s
      _ ≤ 1 := V.tsum_twoPowNeg_KP_le_one
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), one_mul] at h1
  exact_mod_cast h1

theorem finite_setOf_KP_le (V : PrefixMachine α) (k : ℕ) : {x | V.KP x ≤ k}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ k + 1)
  have := V.card_le_two_pow_of_KP_le (s := t) fun x hx => ht hx
  omega

/-- **Incompressibility.** On any prefix machine, fewer than `2 ^ (n - c)` binary strings of
length `n` have complexity less than `n - c`. -/
theorem card_filter_KP_add_lt (V : PrefixMachine (List Bool)) (n c : ℕ) :
    ((wordsOfLength n).filter fun x => V.KP x + c < n).card < 2 ^ (n - c) := by
  classical
  rcases Nat.lt_or_ge c n with hcn | hcn
  · have hle : ((wordsOfLength n).filter fun x => V.KP x + c < n).card ≤ 2 ^ (n - c - 1) := by
      refine V.card_le_two_pow_of_KP_le fun x hx => ?_
      have hx' : V.KP x + c < n := (Finset.mem_filter.1 hx).2
      have hne : V.KP x ≠ ⊤ := by
        rintro h
        simp [h] at hx'
      lift V.KP x to ℕ using hne with K
      have : K + c < n := by exact_mod_cast hx'
      exact_mod_cast (by omega : K ≤ n - c - 1)
    exact hle.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · have hempty : ((wordsOfLength n).filter fun x => V.KP x + c < n) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun x _ hx => ?_
      have h1 : (c : ℕ∞) ≤ V.KP x + c := le_add_self
      have h2 : (n : ℕ∞) ≤ c := by exact_mod_cast hcn
      exact absurd hx (not_lt.2 (h2.trans h1))
    rw [hempty]
    simp

/-- **Most strings are incompressible**: more than `2 ^ n - 2 ^ (n - c)` of the `2 ^ n` strings
of length `n` have `K(x) ≥ n - c`, on any prefix machine. -/
theorem two_pow_lt_card_filter_add (V : PrefixMachine (List Bool)) (n c : ℕ) :
    2 ^ n < ((wordsOfLength n).filter fun x => (n : ℕ∞) ≤ V.KP x + c).card + 2 ^ (n - c) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := wordsOfLength n)
    (p := fun x => (n : ℕ∞) ≤ V.KP x + c)
  rw [card_wordsOfLength] at hsplit
  have hlt := V.card_filter_KP_add_lt n c
  simp only [not_le] at hsplit
  omega

/-- For every length there is an incompressible string: `K(x) ≥ |x|`. -/
theorem exists_length_eq_le_KP (V : PrefixMachine (List Bool)) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ (n : ℕ∞) ≤ V.KP x := by
  classical
  have h := V.two_pow_lt_card_filter_add n 0
  have hpos : 0 < ((wordsOfLength n).filter fun x => (n : ℕ∞) ≤ V.KP x + (0 : ℕ)).card := by
    simp only [Nat.sub_zero] at h
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter, mem_wordsOfLength] at hx
  exact ⟨x, hx.1, by simpa using hx.2⟩

/-- The marginal of `2^{-K}` on lengths. -/
theorem tsum_tsum_ite_length (V : PrefixMachine (List Bool)) :
    ∑' n : ℕ, ∑' x : List Bool, (if x.length = n then twoPowNeg (V.KP x) else 0) ≤ 1 := by
  rw [tsum_comm]
  have h : ∀ x : List Bool,
      ∑' n : ℕ, (if x.length = n then twoPowNeg (V.KP x) else 0) = twoPowNeg (V.KP x) := fun x => by
    rw [tsum_eq_single x.length fun n hn => ite_eq_right fun h => absurd h.symm hn]
    simp
  simpa only [h] using V.tsum_twoPowNeg_KP_le_one

namespace Optimal

/-- The strings of length `n` have total weight at most a constant times `2^{-K(n)}`
(Gács, the display before Definition 1.7.4). -/
theorem sum_wordsOfLength_twoPowNeg_KP_le {N : PrefixMachine ℕ} (hN : N.Optimal)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ n, ∑ x ∈ wordsOfLength n, twoPowNeg (V.KP x) ≤ 2 ^ c * twoPowNeg (N.KP n) := by
  have hite : LowerSemicomputable fun p : ℕ × List Bool =>
      if (p.2.length == p.1) = true then twoPowNeg (V.KP p.2) else 0 :=
    .ite (c := fun p : ℕ × List Bool => p.2.length == p.1)
      (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst).to_comp
      (V.lowerSemicomputable_twoPowNeg_KP.comp Computable.snd) .const_zero
  have hμ := LowerSemicomputable.tsum
    (f := fun (n : ℕ) (x : List Bool) =>
      if (x.length == n) = true then twoPowNeg (V.KP x) else 0) hite
  obtain ⟨c, hc⟩ := hN.le_twoPowNeg_KP hμ (by
    refine le_trans (le_of_eq ?_) V.tsum_tsum_ite_length
    exact tsum_congr fun n => tsum_congr fun x => by simp only [beq_iff_eq])
  refine ⟨c, fun n => le_trans (le_of_eq ?_) (hc n)⟩
  rw [tsum_eq_sum (s := wordsOfLength n) fun x hx => by
    rw [mem_wordsOfLength] at hx
    simp [hx]]
  exact Finset.sum_congr rfl fun x hx => by simp [mem_wordsOfLength.1 hx]

/-- **The counting theorem** (Gács, the paragraph after (1.7.6), read with the threshold
`n + K(n) - k`; usually attributed to Chaitin). For an optimal prefix machine `N` on numbers and
any prefix machine `V` on strings there is a constant `c` such that at most `2 ^ (n - r + c)`
strings of length `n` have `K(x) ≤ n + K(n) - r`. -/
theorem card_mul_two_pow_le {N : PrefixMachine ℕ} (hN : N.Optimal)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ (n r : ℕ) (s : Finset (List Bool)),
      (∀ x ∈ s, x.length = n ∧ V.KP x + r ≤ n + N.KP n) → s.card * 2 ^ r ≤ 2 ^ (n + c) := by
  obtain ⟨c, hc⟩ := hN.sum_wordsOfLength_twoPowNeg_KP_le V
  refine ⟨c, fun n r s hs => ?_⟩
  have hfin : N.KP n ≠ ⊤ := (hN.KP_lt_top n).ne
  lift N.KP n to ℕ using hfin with Kn hKn
  have hsub : s ⊆ wordsOfLength n := fun x hx => mem_wordsOfLength.2 (hs x hx).1
  have h1 : (s.card : ℝ≥0∞) * 2⁻¹ ^ (n + Kn) ≤ 2⁻¹ ^ r * (2 ^ c * 2⁻¹ ^ Kn) :=
    calc (s.card : ℝ≥0∞) * 2⁻¹ ^ (n + Kn) = ∑ _x ∈ s, (2⁻¹ : ℝ≥0∞) ^ (n + Kn) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, 2⁻¹ ^ r * twoPowNeg (V.KP x) :=
          Finset.sum_le_sum fun x hx => by
            have := twoPowNeg_antitone (hs x hx).2
            rwa [← Nat.cast_add, twoPowNeg_coe, twoPowNeg_add, twoPowNeg_coe, mul_comm] at this
      _ = 2⁻¹ ^ r * ∑ x ∈ s, twoPowNeg (V.KP x) := by rw [Finset.mul_sum]
      _ ≤ 2⁻¹ ^ r * ∑ x ∈ wordsOfLength n, twoPowNeg (V.KP x) :=
          mul_le_mul_right (Finset.sum_le_sum_of_subset hsub) _
      _ ≤ 2⁻¹ ^ r * (2 ^ c * 2⁻¹ ^ Kn) := 
            mul_le_mul_right ((hc n).trans (by rw [← hKn, twoPowNeg_coe])) _
  have h2 : (s.card : ℝ≥0∞) * 2 ^ r ≤ 2 ^ (n + c) := by
    have h3 := mul_le_mul_right h1 ((2 : ℝ≥0∞) ^ (n + Kn + r))
    have e1 : (2 : ℝ≥0∞) ^ (n + Kn + r) * ((s.card : ℝ≥0∞) * 2⁻¹ ^ (n + Kn)) =
        s.card * 2 ^ r := by
      rw [pow_add, mul_comm ((2 : ℝ≥0∞) ^ (n + Kn)), mul_assoc, mul_comm (s.card : ℝ≥0∞),
        ← mul_assoc ((2 : ℝ≥0∞) ^ (n + Kn)), ← mul_pow,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul, mul_comm]
    have e2 : (2 : ℝ≥0∞) ^ (n + Kn + r) * (2⁻¹ ^ r * (2 ^ c * 2⁻¹ ^ Kn)) = 2 ^ (n + c) := by
      have hr : (2 : ℝ≥0∞) ^ r * 2⁻¹ ^ r = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
      have hk : (2 : ℝ≥0∞) ^ Kn * 2⁻¹ ^ Kn = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
      calc (2 : ℝ≥0∞) ^ (n + Kn + r) * (2⁻¹ ^ r * (2 ^ c * 2⁻¹ ^ Kn))
          = 2 ^ n * 2 ^ c * (2 ^ r * 2⁻¹ ^ r) * (2 ^ Kn * 2⁻¹ ^ Kn) := by
            rw [pow_add, pow_add]; ring
        _ = 2 ^ (n + c) := by rw [hr, hk, mul_one, mul_one, pow_add]
    rwa [e1, e2] at h3
  exact_mod_cast h2

/-- **The bound `K(x) ≤ |x| + K(|x|) + c` is attained up to a constant** at every length. -/
theorem exists_length_add_KP_le {N : PrefixMachine ℕ} (hN : N.Optimal)
    (V : PrefixMachine (List Bool)) :
    ∃ c : ℕ, ∀ n, ∃ x : List Bool, x.length = n ∧ n + N.KP n ≤ V.KP x + c := by
  classical
  obtain ⟨c, hc⟩ := hN.card_mul_two_pow_le V
  refine ⟨c, fun n => ?_⟩
  set s := (wordsOfLength n).filter fun x => V.KP x + (c + 1 : ℕ) ≤ n + N.KP n with hs
  have hcard := hc n (c + 1) s fun x hx =>
    ⟨mem_wordsOfLength.1 (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩
  have hlt : s.card < (wordsOfLength n).card := by
    rw [card_wordsOfLength]
    have h2 : s.card * 2 ^ (c + 1) < 2 ^ n * 2 ^ (c + 1) := by
      refine hcard.trans_lt ?_
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact Nat.lt_of_mul_lt_mul_right h2
  obtain ⟨x, hxw, hxs⟩ : ∃ x ∈ wordsOfLength n, x ∉ s := by
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.card_le_card hcon) (not_le.2 hlt)
  refine ⟨x, mem_wordsOfLength.1 hxw, ?_⟩
  have hnot : ¬V.KP x + (c + 1 : ℕ) ≤ n + N.KP n := fun h => hxs (Finset.mem_filter.2 ⟨hxw, h⟩)
  rw [not_le] at hnot
  by_cases htop : V.KP x = ⊤
  · simp [htop]
  have hfin : N.KP n ≠ ⊤ := (hN.KP_lt_top n).ne
  lift V.KP x to ℕ using htop with Kx
  lift N.KP n to ℕ using hfin with Kn
  have : n + Kn < Kx + (c + 1) := by exact_mod_cast hnot
  exact_mod_cast (by omega : n + Kn ≤ Kx + c)

/-- **`K(x) ≤ |x| + c` is false** for prefix complexity: the term `K(|x|)` in
`KP_le_length_add` cannot be dropped. This holds on every prefix machine. -/
theorem _root_.SOA.Solomonoff.PrefixMachine.not_exists_KP_le_length_add
    (V : PrefixMachine (List Bool)) :
    ¬∃ c : ℕ, ∀ x : List Bool, V.KP x ≤ x.length + c := by
  rintro ⟨c, hc⟩
  obtain ⟨N, hN⟩ := exists_optimal ℕ
  obtain ⟨c₀, h₀⟩ := hN.exists_length_add_KP_le V
  obtain ⟨n, hn⟩ := N.exists_lt_KP (c + c₀)
  obtain ⟨x, rfl, hx⟩ := h₀ n
  have h := hx.trans (add_le_add_left (hc x) _)
  have hfin : N.KP x.length ≠ ⊤ := (hN.KP_lt_top _).ne
  lift N.KP x.length to ℕ using hfin with Kn
  have h1 : c + c₀ < Kn := by exact_mod_cast hn
  have h2 : x.length + Kn ≤ x.length + c + c₀ := by exact_mod_cast h
  omega

end Optimal

/-! ### Lower bounds that hold infinitely often -/

/-- **`K` exceeds every divergent Kraft bound infinitely often**: if `∑ 2^{-f x} = ∞` then
`K(x) > f x` for infinitely many `x`, on any prefix machine. -/
theorem infinite_setOf_lt_KP (V : PrefixMachine α) {f : α → ℕ}
    (hf : ∑' x, (2⁻¹ : ℝ≥0∞) ^ f x = ⊤) : {x | (f x : ℕ∞) < V.KP x}.Infinite := by
  classical
  intro hfin
  have hle : ∀ x, (2⁻¹ : ℝ≥0∞) ^ f x ≤
      twoPowNeg (V.KP x) + if x ∈ hfin.toFinset then 1 else 0 := by
    intro x
    by_cases hx : (f x : ℕ∞) < V.KP x
    · rw [ite_eq_left (hfin.mem_toFinset.2 hx)]
      exact (pow_le_one₀ (by simp) (by simp)).trans le_add_self
    · rw [← twoPowNeg_coe]
      exact (twoPowNeg_antitone (not_lt.1 hx)).trans le_self_add
  have hsum : ∑' x, (2⁻¹ : ℝ≥0∞) ^ f x ≤ 1 + hfin.toFinset.card :=
    calc ∑' x, (2⁻¹ : ℝ≥0∞) ^ f x
        ≤ ∑' x, (twoPowNeg (V.KP x) + if x ∈ hfin.toFinset then 1 else 0) := tsum_le_tsum hle
      _ = ∑' x, twoPowNeg (V.KP x) + ∑' x, (if x ∈ hfin.toFinset then (1 : ℝ≥0∞) else 0) :=
          tsum_add
      _ ≤ 1 + hfin.toFinset.card := by
          gcongr
          · exact V.tsum_twoPowNeg_KP_le_one
          · rw [tsum_eq_sum (s := hfin.toFinset) fun x hx => ite_eq_right fun h => absurd h hx,
              Finset.sum_congr rfl fun x hx => ite_eq_left hx]
            simp
  rw [hf] at hsum
  exact absurd hsum (by simp)

theorem two_pow_size_le (n : ℕ) (hn : n ≠ 0) : 2 ^ n.size ≤ 2 * n := by
  have h : n.size - 1 < n.size := Nat.sub_lt (Nat.size_pos.2 (Nat.pos_of_ne_zero hn)) one_pos
  have h2 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.1 h
  calc 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.size_pos.2 (Nat.pos_of_ne_zero hn))]
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 h2

theorem tsum_inv_two_pow_size : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n.size = ⊤ := by
  by_contra hne
  have hle : ∀ n : ℕ, (((2 : NNReal)⁻¹ * (n : NNReal)⁻¹ : NNReal) : ℝ≥0∞) ≤ 2⁻¹ ^ n.size := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn' : (n : NNReal) ≠ 0 := by exact_mod_cast hn
      rw [← mul_inv, ENNReal.coe_inv (mul_ne_zero (by norm_num) hn'), ← ENNReal.inv_pow,
        ENNReal.inv_le_inv]
      have := two_pow_size_le n hn
      have h' : ((2 ^ n.size : ℕ) : ℝ≥0∞) ≤ ((2 * n : ℕ) : ℝ≥0∞) := by exact_mod_cast this
      simpa using h'
  have hfin : ∑' n : ℕ, (((2 : NNReal)⁻¹ * (n : NNReal)⁻¹ : NNReal) : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top hne (tsum_le_tsum hle)
  have hsum : Summable fun n : ℕ => (2 : NNReal)⁻¹ * (n : NNReal)⁻¹ :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hfin
  have hsum' : Summable fun n : ℕ => (n : NNReal)⁻¹ := by
    have := hsum.mul_left 2
    simpa [← mul_assoc] using this
  have hreal : Summable fun n : ℕ => ((n : ℝ))⁻¹ := by
    have := NNReal.summable_coe.2 hsum'
    simpa using this
  exact Real.not_summable_natCast_inv hreal

/-- **`K(n) > log n` infinitely often**, on any prefix machine: with `size n = ⌊log₂ n⌋ + 1`,
the set of `n` with `K(n) > size n` is infinite. -/
theorem infinite_setOf_size_lt_KP (V : PrefixMachine ℕ) :
    {n : ℕ | (n.size : ℕ∞) < V.KP n}.Infinite :=
  V.infinite_setOf_lt_KP tsum_inv_two_pow_size

/-- **`K(n) ≤ log n + c` fails infinitely often, for every `c`**, on any prefix machine. -/
theorem infinite_setOf_size_add_lt_KP (V : PrefixMachine ℕ) (c : ℕ) :
    {n : ℕ | ((n.size + c : ℕ) : ℕ∞) < V.KP n}.Infinite :=
  V.infinite_setOf_lt_KP (f := fun n => n.size + c) (by
    simp only [pow_add]
    rw [ENNReal.tsum_mul_right, tsum_inv_two_pow_size]
    exact ENNReal.top_mul (by simp))

end PrefixMachine

/-! ### Instances -/

/-- Non-vacuity: optimal machines exist, so all the upper bounds hold for some machines. -/
example : ∃ (V : PrefixMachine (List Bool)) (N : PrefixMachine ℕ) (c : ℕ), ∀ x : List Bool,
    V.KP x ≤ x.length + N.KP x.length + c ∧ V.KP x ≤ x.length + 2 * x.length.size + c ∧
      N.KP x.length ≤ x.length.size + 2 * x.length.size.size + c := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  obtain ⟨N, hN⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨c₁, h₁⟩ := hV.KP_le_length_add N
  obtain ⟨c₂, h₂⟩ := hV.KP_le_length_add_two_mul
  obtain ⟨c₃, h₃⟩ := hN.KP_nat_le_size_add_two_mul
  refine ⟨V, N, max c₁ (max c₂ c₃), fun x => ⟨(h₁ x).trans ?_, (h₂ x).trans ?_, (h₃ _).trans ?_⟩⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.Optimal.KP_pair_le_add
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.KP_le_length_add
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.KP_le_length_add_two_mul
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.KP_nat_le_size_add_two_mul
#print axioms SOA.Solomonoff.PrefixMachine.two_pow_lt_card_filter_add
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.card_mul_two_pow_le
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.exists_length_add_KP_le
#print axioms SOA.Solomonoff.PrefixMachine.not_exists_KP_le_length_add
#print axioms SOA.Solomonoff.PrefixMachine.infinite_setOf_size_lt_KP
#print axioms SOA.Solomonoff.PrefixMachine.infinite_setOf_size_add_lt_KP
