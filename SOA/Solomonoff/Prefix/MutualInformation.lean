import SOA.Solomonoff.Prefix.ShortestProgram

set_option autoImplicit false

/-!
# Algorithmic mutual information

Gács, §3.1, gives two definitions. Definition 3.1.9:

> The mutual information of two objects `x` and `y` is `I*(x : y) = K(x) + K(y) - K(x, y)`.

and, with `x*` a shortest program of `x`, the identity `I*(x : y) =⁺ I(x* : y) =⁺ I(y* : x)`
where `I(x* : y) = K(y) - K(y | x*) =⁺ K(y) - K(y | x, K(x))`. This file defines both
quantities for optimal machines and proves that identity.

## Main definitions

* `mutualInfo V V' P x y = K(x) + K(y) - K(x, y)`, an integer (`I*` in the source).
* `infoAbout V V' W x y = K(y) - K(y | x, K(x))`: the information that `x` together with its
  complexity (equivalently `x*`, by `SOA.Solomonoff.K_program_eq_K_length`) has about `y`.

Both are integers built with `ENat.toNat`, which sends an infinite complexity to `0`. On optimal
machines every complexity is finite (`PrefixMachine.Optimal.KP_lt_top`), and every theorem below
assumes optimality of the machines whose values it needs; for other machines the definitions
are not the intended quantities.

## Main results

For optimal machines, each with an unspecified constant `c`:

* `abs_infoAbout_sub_mutualInfo_le`: `|I(x* : y) - I*(x : y)| ≤ c`. This is the addition theorem
  `K(x, y) = K(x) + K(y | x, K(x)) + O(1)` (`SOA.Solomonoff.symmetry_of_information`) read as a
  statement about information.
* `abs_mutualInfo_sub_swap_le`: `|I*(x : y) - I*(y : x)| ≤ c`.
* `abs_infoAbout_sub_swap_le`: **symmetry of algorithmic information**,
  `K(y) - K(y | x, K(x)) = K(x) - K(x | y, K(y)) + O(1)`.
* `neg_le_mutualInfo`, `neg_le_infoAbout`: information is nonnegative up to a constant.
* `mutualInfo_le_left`, `mutualInfo_le_right`: `I*(x : y) ≤ min (K(x), K(y)) + c`.
* `abs_mutualInfo_self_sub_le`: `I*(x : x) = K(x) + O(1)`.

## Fidelity

* Proved: Gács's identity `I*(x : y) =⁺ I(x* : y) =⁺ I(y* : x)` (the sentence after
  Definition 3.1.9), in the form with conditions `(x, K(x))`.
* Excluded: the plain-condition quantity `I(x : y) = K(y) - K(y | x)` of Definition 3.1.8. The
  source says it is not symmetric, even asymptotically (Theorem 3.1.6, attributed to Levin, proved
  there from Theorem 3.1.5, which is stated without proof at that point). Nothing here is claimed
  about it. In particular `abs_infoAbout_sub_swap_le` does **not** assert
  `K(y) - K(y | x) = K(x) - K(x | y) + O(1)`.
* Negative test: the bound `I*(x : y) ≤ c` (information is always small) is false:
  `not_exists_mutualInfo_le` exhibits pairs `(x, x)` of unbounded information. So the upper
  bounds `mutualInfo_le_left/right` cannot be improved to a constant.
* Non-vacuity: the closing `example` instantiates the symmetry at optimal machines, which exist.

## References

* P. Gács, *Lecture notes on descriptional complexity and randomness*, Boston University
  (`source/w3/gacs-ait-notes.pdf`), §3.1: Theorem 3.1.4 (addition), Definitions 3.1.8 and
  3.1.9, Theorem 3.1.6.
-/

namespace SOA.Solomonoff

open scoped ENNReal

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- **Algorithmic mutual information** `I*(x : y) = K(x) + K(y) - K(x, y)` (Gács,
Definition 3.1.9), for prefix machines `V`, `V'` on the components and `P` on pairs. -/
noncomputable def mutualInfo (V : PrefixMachine α) (V' : PrefixMachine β)
    (P : PrefixMachine (α × β)) (x : α) (y : β) : ℤ :=
  (V.KP x).toNat + (V'.KP y).toNat - (P.KP (x, y)).toNat

/-- The information that `x` and its complexity have about `y`:
`I(x* : y) = K(y) - K(y | x, K(x))`. -/
noncomputable def infoAbout (V : PrefixMachine α) (V' : PrefixMachine β)
    (W : CondPrefixMachine (α × ℕ) β) (x : α) (y : β) : ℤ :=
  (V'.KP y).toNat - (W.K (x, (V.KP x).toNat) y).toNat

section

variable {V : PrefixMachine α} {V' : PrefixMachine β} {P : PrefixMachine (α × β)}
  {P' : PrefixMachine (β × α)} {W : CondPrefixMachine (α × ℕ) β}
  {W₂ : CondPrefixMachine (β × ℕ) α}

/-- **`I(x* : y) = I*(x : y) + O(1)`**: the addition theorem as a statement about information. -/
theorem abs_infoAbout_sub_mutualInfo_le (hV : V.Optimal) (hV' : V'.Optimal) (hP : P.Optimal)
    (hW : W.Optimal) : ∃ c : ℕ, ∀ x y, |infoAbout V V' W x y - mutualInfo V V' P x y| ≤ c := by
  obtain ⟨c, hc⟩ := symmetry_of_information hP hV hW
  refine ⟨c, fun x y => ?_⟩
  obtain ⟨h1, h2⟩ := hc x y
  have hx : V.KP x ≠ ⊤ := (hV.KP_lt_top x).ne
  have hy : V'.KP y ≠ ⊤ := (hV'.KP_lt_top y).ne
  have hp : P.KP (x, y) ≠ ⊤ := (hP.KP_lt_top _).ne
  have hw : W.K (x, (V.KP x).toNat) y ≠ ⊤ := (hW.K_lt_top _ _).ne
  rw [infoAbout, mutualInfo]
  lift V.KP x to ℕ using hx with a
  lift V'.KP y to ℕ using hy with b
  lift P.KP (x, y) to ℕ using hp with d
  lift W.K (x, (a : ℕ∞).toNat) y to ℕ using hw with e
  have h1' : d ≤ a + e + c := by exact_mod_cast h1
  have h2' : a + e ≤ d + c := by exact_mod_cast h2
  simp only [ENat.toNat_natCast]
  rw [abs_le]
  constructor <;> omega

/-- **`I*(x : y) = I*(y : x) + O(1)`**. -/
theorem abs_mutualInfo_sub_swap_le (hP : P.Optimal) (hP' : P'.Optimal) :
    ∃ c : ℕ, ∀ x y, |mutualInfo V V' P x y - mutualInfo V' V P' y x| ≤ c := by
  obtain ⟨c₁, h₁⟩ := hP.KP_map_le P' (f := Prod.swap) (Computable.snd.pair Computable.fst)
  obtain ⟨c₂, h₂⟩ := hP'.KP_map_le P (f := Prod.swap) (Computable.snd.pair Computable.fst)
  refine ⟨c₁ + c₂, fun x y => ?_⟩
  have h1 := h₁ (y, x)
  have h2 := h₂ (x, y)
  simp only [Prod.swap_prod_mk] at h1 h2
  have hp : P.KP (x, y) ≠ ⊤ := (hP.KP_lt_top _).ne
  have hp' : P'.KP (y, x) ≠ ⊤ := (hP'.KP_lt_top _).ne
  rw [mutualInfo, mutualInfo]
  lift P.KP (x, y) to ℕ using hp with d
  lift P'.KP (y, x) to ℕ using hp' with d'
  have h1' : d ≤ d' + c₁ := by exact_mod_cast h1
  have h2' : d' ≤ d + c₂ := by exact_mod_cast h2
  simp only [ENat.toNat_natCast]
  rw [abs_le]
  constructor <;> push_cast <;> omega

/-- **Symmetry of algorithmic information**:
`K(y) - K(y | x, K(x)) = K(x) - K(x | y, K(y)) + O(1)`. -/
theorem abs_infoAbout_sub_swap_le (hV : V.Optimal) (hV' : V'.Optimal) (hW : W.Optimal)
    (hW₂ : W₂.Optimal) :
    ∃ c : ℕ, ∀ x y, |infoAbout V V' W x y - infoAbout V' V W₂ y x| ≤ c := by
  obtain ⟨P, hP⟩ := PrefixMachine.exists_optimal (α × β)
  obtain ⟨P', hP'⟩ := PrefixMachine.exists_optimal (β × α)
  obtain ⟨c₁, h₁⟩ := abs_infoAbout_sub_mutualInfo_le hV hV' hP hW
  obtain ⟨c₂, h₂⟩ := abs_infoAbout_sub_mutualInfo_le hV' hV hP' hW₂
  obtain ⟨c₃, h₃⟩ := abs_mutualInfo_sub_swap_le (V := V) (V' := V') hP hP'
  refine ⟨c₁ + c₃ + c₂, fun x y => ?_⟩
  have a := abs_le.1 (h₁ x y)
  have b := abs_le.1 (h₂ y x)
  have d := abs_le.1 (h₃ x y)
  rw [abs_le]
  push_cast
  constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]

/-- **Mutual information is nonnegative up to a constant** (subadditivity of `K`). -/
theorem neg_le_mutualInfo (hV : V.Optimal) (hV' : V'.Optimal) (hP : P.Optimal) :
    ∃ c : ℕ, ∀ x y, -(c : ℤ) ≤ mutualInfo V V' P x y := by
  obtain ⟨c, hc⟩ := hP.KP_pair_le_add V V'
  refine ⟨c, fun x y => ?_⟩
  have h := hc x y
  have hx : V.KP x ≠ ⊤ := (hV.KP_lt_top x).ne
  have hy : V'.KP y ≠ ⊤ := (hV'.KP_lt_top y).ne
  have hp : P.KP (x, y) ≠ ⊤ := (hP.KP_lt_top _).ne
  rw [mutualInfo]
  lift V.KP x to ℕ using hx with a
  lift V'.KP y to ℕ using hy with b
  lift P.KP (x, y) to ℕ using hp with d
  have h' : d ≤ a + b + c := by exact_mod_cast h
  simp only [ENat.toNat_natCast]
  omega

/-- `K(y | x, K(x)) ≤ K(y) + c`: conditioning does not hurt, so `I(x* : y) ≥ -c`. -/
theorem neg_le_infoAbout (hV' : V'.Optimal) (hW : W.Optimal) :
    ∃ c : ℕ, ∀ x y, -(c : ℤ) ≤ infoAbout V V' W x y := by
  obtain ⟨c, hc⟩ := hW.K_le_KP V'
  refine ⟨c, fun x y => ?_⟩
  have h := hc (x, (V.KP x).toNat) y
  have hy : V'.KP y ≠ ⊤ := (hV'.KP_lt_top y).ne
  have hw : W.K (x, (V.KP x).toNat) y ≠ ⊤ := (hW.K_lt_top _ _).ne
  rw [infoAbout]
  lift V'.KP y to ℕ using hy with b
  lift W.K (x, (V.KP x).toNat) y to ℕ using hw with e
  have h' : e ≤ b + c := by exact_mod_cast h
  simp only [ENat.toNat_natCast]
  omega

/-- `I*(x : y) ≤ K(x) + c`. -/
theorem mutualInfo_le_left (hV' : V'.Optimal) (hP : P.Optimal) :
    ∃ c : ℕ, ∀ x y, mutualInfo V V' P x y ≤ (V.KP x).toNat + c := by
  obtain ⟨c, hc⟩ := hV'.KP_map_le P (f := Prod.snd) Computable.snd
  refine ⟨c, fun x y => ?_⟩
  have h := hc (x, y)
  have hy : V'.KP y ≠ ⊤ := (hV'.KP_lt_top y).ne
  have hp : P.KP (x, y) ≠ ⊤ := (hP.KP_lt_top _).ne
  rw [mutualInfo]
  lift V'.KP y to ℕ using hy with b
  lift P.KP (x, y) to ℕ using hp with d
  have h' : b ≤ d + c := by exact_mod_cast h
  simp only [ENat.toNat_natCast]
  omega

/-- `I*(x : y) ≤ K(y) + c`. -/
theorem mutualInfo_le_right (hV : V.Optimal) (hP : P.Optimal) :
    ∃ c : ℕ, ∀ x y, mutualInfo V V' P x y ≤ (V'.KP y).toNat + c := by
  obtain ⟨c, hc⟩ := hV.KP_map_le P (f := Prod.fst) Computable.fst
  refine ⟨c, fun x y => ?_⟩
  have h := hc (x, y)
  have hx : V.KP x ≠ ⊤ := (hV.KP_lt_top x).ne
  have hp : P.KP (x, y) ≠ ⊤ := (hP.KP_lt_top _).ne
  rw [mutualInfo]
  lift V.KP x to ℕ using hx with a
  lift P.KP (x, y) to ℕ using hp with d
  have h' : a ≤ d + c := by exact_mod_cast h
  simp only [ENat.toNat_natCast]
  omega

end

/-- **`I*(x : x) = K(x) + O(1)`**: an object has all its information about itself. -/
theorem abs_mutualInfo_self_sub_le {V : PrefixMachine α} {P : PrefixMachine (α × α)}
    (hV : V.Optimal) (hP : P.Optimal) :
    ∃ c : ℕ, ∀ x, |mutualInfo V V P x x - (V.KP x).toNat| ≤ c := by
  obtain ⟨c₁, h₁⟩ := hP.KP_map_le V (f := fun x : α => (x, x)) (Computable.id.pair Computable.id)
  obtain ⟨c₂, h₂⟩ := hV.KP_map_le P (f := Prod.fst) Computable.fst
  refine ⟨c₁ + c₂, fun x => ?_⟩
  have h1 := h₁ x
  have h2 := h₂ (x, x)
  have hx : V.KP x ≠ ⊤ := (hV.KP_lt_top x).ne
  have hp : P.KP (x, x) ≠ ⊤ := (hP.KP_lt_top _).ne
  rw [mutualInfo]
  lift V.KP x to ℕ using hx with a
  lift P.KP (x, x) to ℕ using hp with d
  have h1' : d ≤ a + c₁ := by exact_mod_cast h1
  have h2' : a ≤ d + c₂ := by exact_mod_cast h2
  simp only [ENat.toNat_natCast]
  rw [abs_le]
  constructor <;> push_cast <;> omega

/-- Negative test: mutual information is not bounded. On an infinite type, `I*(x : x)` exceeds
every constant, so `mutualInfo_le_left` and `mutualInfo_le_right` cannot be improved to
`I*(x : y) ≤ c`. -/
theorem not_exists_mutualInfo_le [Infinite α] {V : PrefixMachine α} {P : PrefixMachine (α × α)}
    (hV : V.Optimal) (hP : P.Optimal) : ¬∃ c : ℕ, ∀ x y, mutualInfo V V P x y ≤ c := by
  rintro ⟨c, hc⟩
  obtain ⟨c₀, h₀⟩ := abs_mutualInfo_self_sub_le hV hP
  obtain ⟨x, hx⟩ := V.exists_lt_KP (c + c₀)
  have h1 := (abs_le.1 (h₀ x)).1
  have h2 := hc x x
  have hfin : V.KP x ≠ ⊤ := (hV.KP_lt_top x).ne
  lift V.KP x to ℕ using hfin with a
  have hx' : c + c₀ < a := by exact_mod_cast hx
  simp only [ENat.toNat_natCast] at h1
  omega

/-- Non-vacuity: optimal machines exist, so the symmetry of information holds for some
machines. -/
example : ∃ (V : PrefixMachine ℕ) (W : CondPrefixMachine (ℕ × ℕ) ℕ) (c : ℕ), ∀ x y : ℕ,
    |infoAbout V V W x y - infoAbout V V W y x| ≤ c := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨W, hW⟩ := CondPrefixMachine.exists_optimal (ℕ × ℕ) ℕ
  obtain ⟨c, hc⟩ := abs_infoAbout_sub_swap_le hV hV hW hW
  exact ⟨V, W, c, hc⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.abs_infoAbout_sub_mutualInfo_le
#print axioms SOA.Solomonoff.abs_mutualInfo_sub_swap_le
#print axioms SOA.Solomonoff.abs_infoAbout_sub_swap_le
#print axioms SOA.Solomonoff.neg_le_mutualInfo
#print axioms SOA.Solomonoff.not_exists_mutualInfo_le
