import SOA.Solomonoff.Prefix.Bounds

/-!
# Shortest programs: `K(y | x*) = K(y | x, K(x)) + O(1)`

A shortest program `x*` of `x` and the pair `(x, K(x))` carry the same information. Gács, §3.1:

> As an illustration of this definition, let us prove the relation `x* ≍ ⟨x, K(x)⟩` which implies
> `K(y | x, K(x)) =⁺ K(y | x*)` [...] The direction `≼` holds because we can compute `x = T(x*)`
> and `K(x) = l(x*)` from `x*`. On the other hand, if we have `x` and `K(x)` then we can enumerate
> the set `E(x)` of all shortest descriptions of `x`. By the corollary of Theorem 1.7.1, the
> number of elements of this set is bounded by a constant.

Here `x*` is "the first shortest description of `x`". The theorems below hold for **every**
shortest program `p` of `x`, with one constant: the argument never uses which of the boundedly
many shortest programs was chosen.

## Main results

* `PrefixMachine.Optimal.tsum_programs_length_mul_le`: for an optimal `V` and any prefix machine
  `W`, the number of `W`-programs of length `k` for `x` is at most `2 ^ (c + k) * 2^{-K(x)}`.
  (Gács, Theorem 1.7.1, has the sharper exponent `k - K(x, k)`, with a matching lower bound,
  proved in `SOA.Solomonoff.Prefix.DescriptionCount`; the form here is what Corollary 1.7.1
  needs.)
* `PrefixMachine.Optimal.card_shortest_programs_le`: **the number of shortest programs of any
  object is bounded by a constant** (Gács, Corollary 1.7.1).
* `CondPrefixMachine.Optimal.K_program_le_K_length`: `K(y | x, p) ≤ K(y | x, |p|) + c`, for all
  `p`.
* `PrefixMachine.Optimal.K_length_le_K_program`: `K(y | x, K(x)) ≤ K(y | x, p) + c` for every
  shortest program `p` of `x`.
* `K_program_eq_K_length`: **`K(y | x*) = K(y | x, K(x)) + O(1)`**.
* `PrefixMachine.Optimal.K_shortest_program_le`: `K(x* | x, K(x)) = O(1)`.
* `CondPrefixMachine.Optimal.K_map_le`: `K(g z | z) = O(1)` for computable `g`.
* `symmetry_of_information_program`: Gács's (3.1.7),
  `K(x, y) = K(x) + K(y | x*) + O(1)`.

## Fidelity

* The condition of `W'` is the pair `(x, p)`, not `p` alone. Since `x = V(p)` is computable from
  `p` this is the same information; keeping `x` in the condition avoids a second universal
  machine and matches `PrefixMachine.Optimal.KP_pair_le` in
  `SOA.Solomonoff.SymmetryOfInformation`.
* The hard direction uses minimality of `p`. Whether it is needed depends on the machine.
  `Optimal` here means optimal for `K` only, and such a machine can have at most one program of
  each length for each object (keep the first one enumerated); on it `p` is computable from
  `(x, |p|)` and the conclusion holds for all programs. On a machine universal by simulation
  (Gács's interpreter of his Theorem 1.6.1) minimality is needed:
  `PrefixMachine.SimUniversal.not_K_length_le_K_program` in
  `SOA.Solomonoff.Prefix.DescriptionCount` refutes the bound for non-shortest programs, and the
  same module proves Gács's Theorem 1.7.1 (`PrefixMachine.SimUniversal.progCount_statistics`:
  `x` has at most `2^{k - K(x, k) + O(1)}` programs of length `k`, and at least
  `2^{k - K(x, k) - O(1)}` once `k ≥ K(x, k) + O(1)`). The one-program machine is not formalised.
* Non-vacuity: every object has a shortest program on an optimal machine
  (`PrefixMachine.Optimal.KP_lt_top`, `PrefixMachine.exists_eq_KP`); the closing `example`
  instantiates `K_program_eq_K_length`.

## References

* P. Gács, *Lecture notes on descriptional complexity and randomness*, Boston University
  (`source/w3/gacs-ait-notes.pdf`), Theorem 1.7.1, Corollary 1.7.1, §3.1 (the passage quoted
  above, formula (3.1.7) and Definition 3.1.7).
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

/-! ### Counting programs of a given length -/

open Classical in
/-- **Few programs of each length.** For an optimal prefix machine `V` and any prefix machine
`W`, the `W`-programs of length `k` for `x` number at most `2 ^ (c + k) * 2^{-K(x)}`. -/
theorem PrefixMachine.Optimal.tsum_programs_length_mul_le {V : PrefixMachine α} (hV : V.Optimal)
    (W : PrefixMachine α) : ∃ c : ℕ, ∀ (x : α) (k : ℕ),
      (∑' p : List Bool, (if p.length = k ∧ x ∈ W.run p then (1 : ℝ≥0∞) else 0)) * 2⁻¹ ^ k ≤
        2 ^ c * twoPowNeg (V.KP x) := by
  obtain ⟨c, hc⟩ := hV.tsum_programs_le W
  refine ⟨c, fun x k => le_trans ?_ (hc x)⟩
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun p => ?_
  by_cases h : p.length = k ∧ x ∈ W.run p
  · rw [ite_eq_left h, ite_eq_left h.2, h.1, one_mul]
  · rw [ite_eq_right fun hh => absurd hh h, zero_mul]
    exact zero_le

open Classical in
/-- The shortest programs of `x` on an optimal prefix machine have total count at most `2 ^ c`,
as a sum of indicators. -/
theorem PrefixMachine.Optimal.tsum_shortest_programs_le {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (k : ℕ), V.KP x = k →
      ∑' p : List Bool, (if p.length = k ∧ x ∈ V.run p then (1 : ℝ≥0∞) else 0) ≤ 2 ^ c := by
  obtain ⟨c, hc⟩ := hV.tsum_programs_length_mul_le V
  refine ⟨c, fun x k hk => ?_⟩
  have h := hc x k
  rw [hk, twoPowNeg_coe] at h
  have h2 := mul_le_mul_left h ((2 : ℝ≥0∞) ^ k)
  have hcancel : (2⁻¹ : ℝ≥0∞) ^ k * 2 ^ k = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow]
  rwa [mul_assoc, hcancel, mul_one, mul_assoc, hcancel, mul_one] at h2

/-- **The number of shortest programs of any object is bounded by a constant** (Gács,
Corollary 1.7.1). -/
theorem PrefixMachine.Optimal.card_shortest_programs_le {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (s : Finset (List Bool)),
      (∀ p ∈ s, x ∈ V.run p ∧ (p.length : ℕ∞) = V.KP x) → s.card ≤ 2 ^ c := by
  classical
  obtain ⟨c, hc⟩ := hV.tsum_shortest_programs_le
  refine ⟨c, fun x s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have h := hc x p₀.length (hs p₀ hp₀).2.symm
  have hle : (s.card : ℝ≥0∞) ≤
      ∑' p : List Bool, (if p.length = p₀.length ∧ x ∈ V.run p then (1 : ℝ≥0∞) else 0) :=
    calc (s.card : ℝ≥0∞) = ∑ _p ∈ s, (1 : ℝ≥0∞) := by simp
      _ = ∑ p ∈ s, (if p.length = p₀.length ∧ x ∈ V.run p then (1 : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun p hp => by
            have := (hs p hp).2.trans (hs p₀ hp₀).2.symm
            exact (ite_eq_left ⟨by exact_mod_cast this, (hs p hp).1⟩).symm
      _ ≤ _ := sum_le_tsum s
  exact_mod_cast hle.trans h

/-! ### Outputs computable from the condition are simple -/

/-- **`K(g z | z) = O(1)`** for computable `g`. -/
theorem CondPrefixMachine.Optimal.K_map_le {W : CondPrefixMachine γ β} (hW : W.Optimal)
    {g : γ → β} (hg : Computable g) : ∃ c : ℕ, ∀ z, W.K z (g z) ≤ c := by
  classical
  have hμ : LowerSemicomputable fun p : γ × β =>
      if decide (p.2 = g p.1) = true then (1 : ℝ≥0∞) else 0 :=
    .ite (Primrec.eq.decide.to_comp.comp Computable.snd (hg.comp Computable.fst))
      .const_one .const_zero
  obtain ⟨c, hc⟩ := hW.K_le_of_le (μ := fun z y => if decide (y = g z) = true then 1 else 0) hμ
  refine ⟨c, fun z => ?_⟩
  have := hc z (by rw [tsum_eq_single (g z) fun y hy => by simp [hy]]; simp) (g z) 0 (by simp)
  simpa using this

/-! ### `(x, p)` against `(x, |p|)` -/

/-- **From a program to its length**: `K(y | x, p) ≤ K(y | x, |p|) + c` for all `p`. -/
theorem CondPrefixMachine.Optimal.K_program_le_K_length
    {W' : CondPrefixMachine (α × List Bool) β} (hW' : W'.Optimal)
    (W : CondPrefixMachine (α × ℕ) β) :
    ∃ c : ℕ, ∀ (x : α) (p : List Bool) (y : β), W'.K (x, p) y ≤ W.K (x, p.length) y + c := by
  have hg : Computable fun xp : α × List Bool => (xp.1, xp.2.length) :=
    Computable.fst.pair (Computable.list_length.comp Computable.snd)
  obtain ⟨c, hc⟩ := hW' (W.comap _ hg)
  exact ⟨c, fun x p y => hc (x, p) y⟩

section Hard

variable (V : PrefixMachine α) (W' : CondPrefixMachine (α × List Bool) β) (c₀ : ℕ)

open Classical in
/-- The term of the program `p` in the semimeasure for the condition `(x, k)`: the weight
`2^{-K(y | x, p)}` if `p` has length `k` and is a `V`-program for `x`. -/
noncomputable def lengthTerm (q : (α × ℕ) × β) (p : List Bool) : ℝ≥0∞ :=
  if (p.length == q.1.2) = true then
    (if q.1.1 ∈ V.run p then (1 : ℝ≥0∞) else 0) * twoPowNeg (W'.K (q.1.1, p) q.2)
  else 0

/-- The semimeasure for the condition `(x, k)`: average `2^{-K(y | x, p)}` over the `V`-programs
`p` of length `k` for `x`, with the normalisation `2^{-c₀}`. -/
noncomputable def lengthWeight (xk : α × ℕ) (y : β) : ℝ≥0∞ :=
  2⁻¹ ^ c₀ * ∑' p : List Bool, lengthTerm V W' (xk, y) p

theorem lowerSemicomputable_lengthWeight :
    LowerSemicomputable fun q : (α × ℕ) × β => lengthWeight V W' c₀ q.1 q.2 := by
  classical
  have hterm : LowerSemicomputable fun a : ((α × ℕ) × β) × List Bool =>
      lengthTerm V W' a.1 a.2 := by
    have hind : LowerSemicomputable fun a : ((α × ℕ) × β) × List Bool =>
        if a.1.1.1 ∈ V.run a.2 then (1 : ℝ≥0∞) else 0 :=
      (LowerSemicomputable.indicator_mem V.comp).comp
        (g := fun a : ((α × ℕ) × β) × List Bool => (a.2, a.1.1.1))
        (Computable.snd.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)))
    have hK : LowerSemicomputable fun a : ((α × ℕ) × β) × List Bool =>
        twoPowNeg (W'.K (a.1.1.1, a.2) a.1.2) :=
      W'.lowerSemicomputable_twoPowNeg_K.comp
        (g := fun a : ((α × ℕ) × β) × List Bool => ((a.1.1.1, a.2), a.1.2))
        (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd).pair
          (Computable.snd.comp Computable.fst))
    exact .ite (c := fun a : ((α × ℕ) × β) × List Bool => a.2.length == a.1.1.2)
      (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).to_comp
      (hind.mul hK) .const_zero
  exact (LowerSemicomputable.inv_two_pow (Computable.const c₀)).mul
    (LowerSemicomputable.tsum (f := fun q p => lengthTerm V W' q p) hterm)

variable {V W' c₀}

open Classical in
theorem tsum_lengthWeight_le (x : α) (k : ℕ) :
    ∑' y, lengthWeight V W' c₀ (x, k) y ≤
      2⁻¹ ^ c₀ * ∑' p : List Bool, (if p.length = k ∧ x ∈ V.run p then (1 : ℝ≥0∞) else 0) := by
  simp only [lengthWeight]
  rw [ENNReal.tsum_mul_left, tsum_comm]
  refine mul_le_mul_right (tsum_le_tsum fun p => ?_) _
  by_cases h : p.length = k ∧ x ∈ V.run p
  · rw [ite_eq_left h]
    calc ∑' y, lengthTerm V W' ((x, k), y) p = ∑' y, twoPowNeg (W'.K (x, p) y) :=
          tsum_congr fun y => by simp [lengthTerm, h.1, h.2]
      _ ≤ 1 := W'.tsum_twoPowNeg_K_le_one (x, p)
  · rw [ite_eq_right fun hh => absurd hh h]
    refine le_of_eq (tsum_eq_zero_iff.2 fun y => ?_)
    rw [lengthTerm]
    by_cases hl : p.length = k
    · have hx : x ∉ V.run p := fun hx => h ⟨hl, hx⟩
      simp [hx]
    · simp [hl]

theorem le_lengthWeight {x : α} {p : List Bool} (hp : x ∈ V.run p) (y : β) :
    2⁻¹ ^ c₀ * twoPowNeg (W'.K (x, p) y) ≤ lengthWeight V W' c₀ (x, p.length) y := by
  classical
  refine mul_le_mul_right (le_trans (le_of_eq ?_) (le_tsum _ p)) _
  simp [lengthTerm, hp]

end Hard

/-- **From the length of a shortest program to the program**: for an optimal prefix machine `V`,
an optimal conditional prefix machine `W` with conditions `(x, k)` and any conditional prefix
machine `W'` with conditions `(x, p)`, there is `c` with

  `K(y | x, K(x)) ≤ K(y | x, p) + c`  for every shortest `V`-program `p` of `x`. -/
theorem PrefixMachine.Optimal.K_length_le_K_program {V : PrefixMachine α} (hV : V.Optimal)
    {W : CondPrefixMachine (α × ℕ) β} (hW : W.Optimal)
    (W' : CondPrefixMachine (α × List Bool) β) :
    ∃ c : ℕ, ∀ (x : α) (p : List Bool) (y : β), x ∈ V.run p → (p.length : ℕ∞) = V.KP x →
      W.K (x, p.length) y ≤ W'.K (x, p) y + c := by
  obtain ⟨c₀, hc₀⟩ := hV.tsum_shortest_programs_le
  obtain ⟨c, hc⟩ := hW.le_twoPowNeg_K (μ := lengthWeight V W' c₀)
    (lowerSemicomputable_lengthWeight V W' c₀)
  refine ⟨c₀ + c, fun x p y hp hlen => ?_⟩
  have hrow : ∑' y, lengthWeight V W' c₀ (x, p.length) y ≤ 1 :=
    calc ∑' y, lengthWeight V W' c₀ (x, p.length) y ≤ 2⁻¹ ^ c₀ * 2 ^ c₀ :=
          (tsum_lengthWeight_le x p.length).trans
            (mul_le_mul_right (by convert hc₀ x p.length hlen.symm) _)
      _ = 1 := by rw [← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow]
  have h := (le_lengthWeight hp y).trans (hc (x, p.length) hrow y)
  have h' : twoPowNeg (W'.K (x, p) y + c₀) ≤ 2 ^ c * twoPowNeg (W.K (x, p.length) y) := by
    rwa [twoPowNeg_add, twoPowNeg_coe, mul_comm]
  have := le_add_of_twoPowNeg_le h'
  rwa [Nat.cast_add, ← add_assoc]

/-- **`K(y | x*) = K(y | x, K(x)) + O(1)`** (Gács, §3.1), for every shortest program `x* = p` of
`x` on an optimal prefix machine `V`, and optimal conditional prefix machines `W'` (conditions
`(x, p)`) and `W` (conditions `(x, k)`). -/
theorem K_program_eq_K_length {V : PrefixMachine α} (hV : V.Optimal)
    {W : CondPrefixMachine (α × ℕ) β} (hW : W.Optimal)
    {W' : CondPrefixMachine (α × List Bool) β} (hW' : W'.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (p : List Bool) (y : β), x ∈ V.run p → (p.length : ℕ∞) = V.KP x →
      W'.K (x, p) y ≤ W.K (x, p.length) y + c ∧ W.K (x, p.length) y ≤ W'.K (x, p) y + c := by
  obtain ⟨c₁, h₁⟩ := hW'.K_program_le_K_length W
  obtain ⟨c₂, h₂⟩ := hV.K_length_le_K_program hW W'
  refine ⟨max c₁ c₂, fun x p y hp hlen => ⟨(h₁ x p y).trans ?_, (h₂ x p y hp hlen).trans ?_⟩⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- **`K(x* | x, K(x)) = O(1)`**: every shortest program of `x` is simple given `x` and
`K(x)`. -/
theorem PrefixMachine.Optimal.K_shortest_program_le {V : PrefixMachine α} (hV : V.Optimal)
    {W : CondPrefixMachine (α × ℕ) (List Bool)} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (p : List Bool), x ∈ V.run p → (p.length : ℕ∞) = V.KP x →
      W.K (x, p.length) p ≤ c := by
  obtain ⟨W', hW'⟩ := CondPrefixMachine.exists_optimal (α × List Bool) (List Bool)
  obtain ⟨c₁, h₁⟩ := hV.K_length_le_K_program hW W'
  obtain ⟨c₂, h₂⟩ := hW'.K_map_le (g := fun xp : α × List Bool => xp.2) Computable.snd
  refine ⟨c₂ + c₁, fun x p hp hlen => (h₁ x p p hp hlen).trans ?_⟩
  rw [Nat.cast_add]
  gcongr
  exact h₂ (x, p)

/-- **Symmetry of information with `x*`** (Gács, formula (3.1.7)):
`K(x, y) = K(x) + K(y | x*) + O(1)` for every shortest program `x* = p` of `x`. -/
theorem symmetry_of_information_program {P : PrefixMachine (α × β)} (hP : P.Optimal)
    {V : PrefixMachine α} (hV : V.Optimal) {W' : CondPrefixMachine (α × List Bool) β}
    (hW' : W'.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (p : List Bool), x ∈ V.run p → (p.length : ℕ∞) = V.KP x →
      P.KP (x, y) ≤ V.KP x + W'.K (x, p) y + c ∧ V.KP x + W'.K (x, p) y ≤ P.KP (x, y) + c := by
  obtain ⟨W, hW⟩ := CondPrefixMachine.exists_optimal (α × ℕ) β
  obtain ⟨c₁, h₁⟩ := symmetry_of_information hP hV hW
  obtain ⟨c₂, h₂⟩ := K_program_eq_K_length hV hW hW'
  refine ⟨c₁ + c₂, fun x y p hp hlen => ?_⟩
  have hk : (V.KP x).toNat = p.length := by rw [← hlen]; rfl
  have e := h₂ x p y hp hlen
  have s := h₁ x y
  rw [hk] at s
  constructor
  · calc P.KP (x, y) ≤ V.KP x + W.K (x, p.length) y + c₁ := s.1
      _ ≤ V.KP x + (W'.K (x, p) y + c₂) + c₁ := by gcongr; exact e.2
      _ = V.KP x + W'.K (x, p) y + (c₁ + c₂ : ℕ) := by push_cast; ring
  · calc V.KP x + W'.K (x, p) y ≤ V.KP x + (W.K (x, p.length) y + c₂) := by gcongr; exact e.1
      _ = V.KP x + W.K (x, p.length) y + c₂ := by ring
      _ ≤ P.KP (x, y) + c₁ + c₂ := add_le_add s.2 le_rfl
      _ = P.KP (x, y) + (c₁ + c₂ : ℕ) := by push_cast; ring

/-! ### Instance -/

/-- Non-vacuity: optimal machines exist and every object has a shortest program on them, so the
equivalence applies to every `x`. -/
example : ∃ (V : PrefixMachine ℕ) (W : CondPrefixMachine (ℕ × ℕ) ℕ)
    (W' : CondPrefixMachine (ℕ × List Bool) ℕ) (c : ℕ), ∀ x y : ℕ, ∃ p : List Bool,
      x ∈ V.run p ∧ (p.length : ℕ∞) = V.KP x ∧
        W'.K (x, p) y ≤ W.K (x, p.length) y + c ∧ W.K (x, p.length) y ≤ W'.K (x, p) y + c := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨W, hW⟩ := CondPrefixMachine.exists_optimal (ℕ × ℕ) ℕ
  obtain ⟨W', hW'⟩ := CondPrefixMachine.exists_optimal (ℕ × List Bool) ℕ
  obtain ⟨c, hc⟩ := K_program_eq_K_length hV hW hW'
  refine ⟨V, W, W', c, fun x y => ?_⟩
  obtain ⟨p, hp, hlen⟩ := V.exists_eq_KP (hV.KP_lt_top x).ne
  exact ⟨p, hp, hlen, hc x p y hp hlen⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.Optimal.card_shortest_programs_le
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.K_length_le_K_program
#print axioms SOA.Solomonoff.K_program_eq_K_length
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.K_shortest_program_le
#print axioms SOA.Solomonoff.symmetry_of_information_program
