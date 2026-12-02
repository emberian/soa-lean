import SOA.Solomonoff.Combinators
import SOA.Solomonoff.Muller.Prior

set_option autoImplicit false

/-!
# Encoding invariance (Müller 2020, Theorem 3.3)

Müller, *Law without law* (Quantum 4, 301 (2020)), §3.2: a *structure-preserving map* is a
bijection `φ` of the finite bit strings, computable with computable inverse, with `φ ε = ε` and
`φ {x0, x1} = {φ(x)0, φ(x)1}`. Theorem 3.3: the set of algorithmic priors is invariant under
every such map, `{P_U | U universal} = {P_U ∘ φ | U universal}`.

Here a `Reencoding α` is a computable bijection of `List α` with computable inverse that
preserves the prefix order, over any alphabet. For it, `x ↦ φ (x ++ [a])` ranges over the
one-letter extensions of `φ x` (`Reencoding.range_map_append_singleton`), and conversely a
bijection with Müller's two properties is a reencoding (`Reencoding.ofChildren`), so this is his
notion. Post-composing a machine with `φ` preserves universality, and both `M` and its Solomonoff
normalisation transform by `φ`.

## Main definitions

* `Reencoding α`: structure-preserving maps of observer strings.
* `Reencoding.ofLetter e`: apply a computable permutation of the alphabet to every letter;
  `Reencoding.bitFlip` is Müller's example.
* `MonoMachine.reencode φ U`: the machine `φ ∘ U`.

## Main results

* `M_reencode`: `M (U.reencode φ) h = M U (φ.symm h)`.
* `Universal.reencode`: `φ ∘ U` is universal when `U` is.
* `image_M_universal_eq`: `{M U | U universal} = {M U ∘ φ | U universal}`.
* `algPrior_reencode`, `image_algPrior_universal_eq`: the same for the algorithmic prior
  `P = algPrior`, over a finite alphabet; this is Theorem 3.3.
-/

open scoped ENNReal

namespace SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-- A **structure-preserving map** of observer strings (Müller, Theorem 3.3): a computable
bijection of finite strings, with computable inverse, that preserves the prefix order. -/
structure Reencoding (α : Type) [Primcodable α] where
  /-- The underlying bijection of finite strings. -/
  toEquiv : List α ≃ List α
  /-- The prefix order ("earlier observer state") is preserved in both directions. -/
  prefix_iff' : ∀ x y, toEquiv x <+: toEquiv y ↔ x <+: y
  /-- The map is computable. -/
  computable : Computable toEquiv
  /-- The inverse map is computable. -/
  computable_symm : Computable toEquiv.symm

namespace Reencoding

instance : CoeFun (Reencoding α) fun _ => List α → List α := ⟨fun φ => φ.toEquiv⟩

variable (φ : Reencoding α)

theorem prefix_iff {x y : List α} : φ x <+: φ y ↔ x <+: y := φ.prefix_iff' x y

/-- The inverse reencoding. -/
def symm : Reencoding α where
  toEquiv := φ.toEquiv.symm
  prefix_iff' x y := by
    rw [← φ.prefix_iff' (φ.toEquiv.symm x) (φ.toEquiv.symm y), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  computable := φ.computable_symm
  computable_symm := φ.computable

@[simp] theorem symm_apply_apply (x : List α) : φ.symm (φ x) = x := φ.toEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (x : List α) : φ (φ.symm x) = x := φ.toEquiv.apply_symm_apply x

@[simp] theorem symm_symm : φ.symm.symm = φ := rfl

theorem injective : Function.Injective φ := φ.toEquiv.injective

@[simp] theorem map_nil : φ [] = [] := by
  have h : φ [] <+: φ (φ.symm []) := φ.prefix_iff.2 List.nil_prefix
  rw [apply_symm_apply] at h
  exact List.prefix_nil.1 h

private theorem length_le (x : List α) : x.length ≤ (φ x).length := by
  induction x using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton x a ih =>
    have hp : φ x <+: φ (x ++ [a]) := φ.prefix_iff.2 (List.prefix_append _ _)
    have hne : (φ x).length ≠ (φ (x ++ [a])).length := fun h => by
      simpa using congrArg List.length (φ.injective (hp.eq_of_length h))
    have := hp.length_le
    rw [List.length_append, List.length_singleton]
    omega

/-- A reencoding preserves length: the number of observations made so far. -/
@[simp] theorem length_map (x : List α) : (φ x).length = x.length :=
  le_antisymm (by simpa using φ.symm.length_le (φ x)) (φ.length_le x)

/-- One more letter is one more letter after reencoding. -/
theorem exists_map_append_singleton (x : List α) (a : α) : ∃ b, φ (x ++ [a]) = φ x ++ [b] := by
  obtain ⟨t, ht⟩ : φ x <+: φ (x ++ [a]) := φ.prefix_iff.2 (List.prefix_append _ _)
  have hl : t.length = 1 := by
    have := congrArg List.length ht
    simp only [List.length_append, length_map, List.length_singleton] at this
    omega
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hl
  exact ⟨b, ht.symm⟩

/-- Müller's second defining property, `φ {x0, x1} = {φ(x)0, φ(x)1}`, over any alphabet. -/
theorem range_map_append_singleton (x : List α) :
    Set.range (fun a => φ (x ++ [a])) = Set.range fun a => φ x ++ [a] := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := φ.exists_map_append_singleton x a
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := φ.symm.exists_map_append_singleton (φ x) b
    rw [symm_apply_apply] at ha
    exact ⟨a, by simp only [← ha, apply_symm_apply]⟩

/-- A bijection of strings with Müller's two properties, `φ ε = ε` (which follows) and
`φ {xa | a} = {φ(x)a | a}`, preserves the prefix order, so it is a `Reencoding` once it and its
inverse are computable. -/
def ofChildren (e : List α ≃ List α)
    (he : ∀ x, Set.range (fun a => e (x ++ [a])) = Set.range fun a => e x ++ [a])
    (hc : Computable e) (hc' : Computable e.symm) : Reencoding α where
  toEquiv := e
  computable := hc
  computable_symm := hc'
  prefix_iff' x y := by
    have mono : ∀ (g : List α → List α),
        (∀ x a, ∃ b, g (x ++ [a]) = g x ++ [b]) → ∀ x y, x <+: y → g x <+: g y := by
      rintro g hg x _ ⟨t, rfl⟩
      induction t using List.reverseRecOn with
      | nil => rw [List.append_nil]
      | append_singleton t a ih =>
        obtain ⟨b, hb⟩ := hg (x ++ t) a
        rw [← List.append_assoc, hb]
        exact ih.trans (List.prefix_append _ _)
    have h₁ : ∀ x a, ∃ b, e (x ++ [a]) = e x ++ [b] := fun x a => by
      obtain ⟨b, hb⟩ := (he x).subset ⟨a, rfl⟩
      exact ⟨b, hb.symm⟩
    have h₂ : ∀ z b, ∃ a, e.symm (z ++ [b]) = e.symm z ++ [a] := fun z b => by
      obtain ⟨a, ha⟩ : e (e.symm z) ++ [b] ∈ Set.range fun a => e (e.symm z ++ [a]) :=
        (he (e.symm z)).symm.subset ⟨b, rfl⟩
      rw [Equiv.apply_symm_apply] at ha
      exact ⟨a, by rw [← ha, Equiv.symm_apply_apply]⟩
    refine ⟨fun h => ?_, mono e h₁ x y⟩
    simpa using mono e.symm h₂ _ _ h

/-- The letterwise reencoding: a computable permutation of the alphabet applied to every
letter. -/
def ofLetter (e : α ≃ α) (he : Computable e) (he' : Computable e.symm) : Reencoding α where
  toEquiv := Equiv.listEquivOfEquiv e
  computable := computable_list_map he
  computable_symm := computable_list_map he'
  prefix_iff' x y := by
    refine ⟨fun h => ?_, fun h => h.map e⟩
    have := h.map e.symm
    simpa [Equiv.listEquivOfEquiv] using this

@[simp] theorem ofLetter_apply (e : α ≃ α) (he : Computable e) (he' : Computable e.symm)
    (x : List α) : ofLetter e he he' x = x.map e := rfl

/-- Müller's example: bitwise inversion. -/
def bitFlip : Reencoding Bool :=
  ofLetter Equiv.boolNot Primrec.not.to_comp Primrec.not.to_comp

/-- Müller's `φ(1011) = 0100`. -/
example : bitFlip [true, false, true, true] = [false, true, false, false] := rfl

end Reencoding

/-- The machine `φ ∘ U`: run `U` and reencode its output. Müller's `φ⁻¹ ∘ U` is
`U.reencode φ.symm`. -/
def MonoMachine.reencode (φ : Reencoding α) (U : MonoMachine α) : MonoMachine α where
  run p := φ (U.run p)
  mono p q h := φ.prefix_iff.2 (U.mono p q h)
  comp := φ.computable.comp U.comp

variable (φ : Reencoding α)

theorem prefix_reencode_iff (U : MonoMachine α) (h : List α) (p : List Bool) :
    h <+: (U.reencode φ).run p ↔ φ.symm h <+: U.run p := by
  change h <+: φ (U.run p) ↔ _
  rw [← φ.symm.prefix_iff, φ.symm_apply_apply]

theorem produces_reencode (U : MonoMachine α) (h : List α) :
    Produces (U.reencode φ) h = Produces U (φ.symm h) := by
  ext ω
  simp only [Produces, Set.mem_ofPred_eq, prefix_reencode_iff]

/-- `M` transforms covariantly under reencoding: `M_{φ ∘ U}(h) = M_U(φ⁻¹ h)`. -/
theorem M_reencode (U : MonoMachine α) (h : List α) :
    M (U.reencode φ) h = M U (φ.symm h) := by
  rw [M, M, produces_reencode]

/-- Müller's form: `M_{φ⁻¹ ∘ U} = M_U ∘ φ`. -/
theorem M_reencode_symm (U : MonoMachine α) (h : List α) :
    M (U.reencode φ.symm) h = M U (φ h) :=
  M_reencode φ.symm U h

theorem Simulates.reencode {U T : MonoMachine α} {c : List Bool} (hs : Simulates U T c) :
    Simulates (U.reencode φ) (T.reencode φ) c := fun ω h => by
  simp only [prefix_reencode_iff]
  exact hs ω (φ.symm h)

theorem reencode_reencode_symm_run (U : MonoMachine α) (p : List Bool) :
    ((U.reencode φ.symm).reencode φ).run p = U.run p :=
  φ.apply_symm_apply _

/-- **Encoding invariance of universality.** Reencoding the output of a universal machine gives
a universal machine. -/
theorem Universal.reencode {U : MonoMachine α} (hU : Universal U) : Universal (U.reencode φ) := by
  intro T
  obtain ⟨c, hc⟩ := hU (T.reencode φ.symm)
  refine ⟨c, fun ω h => ?_⟩
  rw [(hc.reencode φ) ω h]
  simp only [reencode_reencode_symm_run]

/-- **Encoding invariance** for `M` (Müller, Theorem 3.3 with `M` in place of its
normalisation): the set of universal semimeasures is invariant under every structure-preserving
map of observer strings. -/
theorem image_M_universal_eq :
    (fun U : MonoMachine α => M U) '' {U | Universal U} =
      (fun U : MonoMachine α => M U ∘ φ) '' {U | Universal U} := by
  ext m
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U.reencode φ, hU.reencode φ, funext fun h => ?_⟩
    simp only [Function.comp_apply, M_reencode, φ.symm_apply_apply]
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U.reencode φ.symm, hU.reencode φ.symm, funext fun h => M_reencode_symm φ U h⟩

/-! ### The algorithmic prior -/

section Prior

variable [Fintype α]

theorem sum_M_map_append_singleton (U : MonoMachine α) (x : List α) :
    ∑ b, M U (φ (x ++ [b])) = ∑ b, M U (φ x ++ [b]) := by
  choose σ hσ using φ.exists_map_append_singleton x
  have hinj : Function.Injective σ := fun a b hab => by
    have : φ (x ++ [a]) = φ (x ++ [b]) := by rw [hσ, hσ, hab]
    simpa using φ.injective this
  simp only [hσ]
  exact (Finite.injective_iff_bijective.1 hinj).sum_comp fun b => M U (φ x ++ [b])

/-- The algorithmic prior transforms like `M`: `P_{φ⁻¹ ∘ U} = P_U ∘ φ` (the first line of
Müller's proof of Theorem 3.3). -/
theorem algPrior_reencode_symm (U : MonoMachine α) (x : List α) :
    algPrior (U.reencode φ.symm) x = algPrior U (φ x) := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    obtain ⟨b, hb⟩ := φ.exists_map_append_singleton x a
    rw [algPrior_append_singleton, ih, hb, algPrior_append_singleton, normCond, normCond]
    simp only [M_reencode_symm]
    rw [sum_M_map_append_singleton, hb]

theorem algPrior_reencode (U : MonoMachine α) (x : List α) :
    algPrior (U.reencode φ) x = algPrior U (φ.symm x) :=
  algPrior_reencode_symm φ.symm U x

/-- **Encoding invariance** (Müller, Theorem 3.3): the set of algorithmic priors is invariant
under every structure-preserving map, `{P_U | U universal} = {P_U ∘ φ | U universal}`. -/
theorem image_algPrior_universal_eq :
    (fun U : MonoMachine α => algPrior U) '' {U | Universal U} =
      (fun U : MonoMachine α => algPrior U ∘ φ) '' {U | Universal U} := by
  ext m
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U.reencode φ, hU.reencode φ, funext fun h => ?_⟩
    simp only [Function.comp_apply, algPrior_reencode, φ.symm_apply_apply]
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U.reencode φ.symm, hU.reencode φ.symm, funext fun h => algPrior_reencode_symm φ U h⟩

end Prior

/-- The letterwise case: mapping a computable permutation of the alphabet over the output of a
universal machine gives a universal machine. -/
theorem Universal.map_equiv {U : MonoMachine α} (hU : Universal U) (e : α ≃ α)
    (he : Computable e) (he' : Computable e.symm) : Universal (U.map e he) :=
  hU.reencode (Reencoding.ofLetter e he he')

/-- Swapping `0` and `1` in the observations: `M` of the flipped universal machine is `M` of
the flipped string. -/
example {U : MonoMachine Bool} (hU : Universal U) :
    Universal (U.reencode Reencoding.bitFlip) ∧
      ∀ x, M (U.reencode Reencoding.bitFlip) x = M U (x.map not) :=
  ⟨hU.reencode _, fun x => M_reencode Reencoding.bitFlip U x⟩

end SOA.Solomonoff
