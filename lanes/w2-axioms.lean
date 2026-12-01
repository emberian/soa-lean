import SOA.Solomonoff.Randomness.Incompleteness
import SOA.Solomonoff.Randomness.Prediction
import SOA.Solomonoff.Randomness.Dichotomy

/-! Lane W2: restatements of the headline theorems (so that the reported statements are the
ones checked) and their axioms. Run with `lake env lean lanes/w2-axioms.lean`. -/

open MeasureTheory Filter Topology
open scoped ENNReal
open SOA.Solomonoff

-- Levin–Schnorr, computable measures.
example {μ : Measure Tape} {U : MonoMachine Bool} {V : PrefixMachine (List Bool)}
    [IsFiniteMeasure μ] (hμ : IsComputableMeasure μ) (hU : Universal U) (hV : V.Optimal)
    (ω : Tape) :
    List.TFAE [IsMLRandom μ ω,
      ∃ c : ℕ, ∀ n, M U (ω.take n) ≤ 2 ^ c * μ (cyl (ω.take n)),
      ∃ c : ℕ, ∀ n, twoPowNeg (Km U (ω.take n)) ≤ 2 ^ c * μ (cyl (ω.take n)),
      ∃ c : ℕ, ∀ n, twoPowNeg (V.KP (ω.take n)) ≤ 2 ^ c * μ (cyl (ω.take n))] :=
  levin_schnorr hμ hU hV ω

-- Levin–Schnorr, fair coin.
example {V : PrefixMachine (List Bool)} {ω : Tape} (hV : V.Optimal) :
    IsMLRandom tapeMeasure ω ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ V.KP (ω.take n) + c :=
  isMLRandom_iff_KP hV

example {U : MonoMachine Bool} {ω : Tape} (hU : Universal U) :
    IsMLRandom tapeMeasure ω ↔ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ Km U (ω.take n) + c :=
  isMLRandom_iff_Km hU

example {U : MonoMachine Bool} {ω : Tape} (hU : Universal U) :
    IsMLRandom tapeMeasure ω ↔ ∃ c : ℕ, ∀ n : ℕ, M U (ω.take n) ≤ 2 ^ c * 2⁻¹ ^ n :=
  isMLRandom_iff_M hU

-- Universal test, measure one.
example {μ : Measure Tape} {V : PrefixMachine (List Bool)} [IsFiniteMeasure μ]
    (hμ : IsComputableMeasure μ) (hV : V.Optimal) (T : MLTest μ) :
    T.failSet ⊆ (universalTest hμ V).failSet :=
  T.failSet_subset_universalTest hμ hV

example {μ : Measure Tape} [IsProbabilityMeasure μ] (hμ : IsComputableMeasure μ) :
    μ {ω | IsMLRandom μ ω} = 1 :=
  measure_setOf_isMLRandom hμ

-- Monotone dichotomy.
example {U : MonoMachine Bool} (hU : Universal U) (ω : Tape) :
    (IsMLRandom tapeMeasure ω ∧
        ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ Km U (ω.take n) + c ∧ Km U (ω.take n) ≤ n + c) ∨
      (¬IsMLRandom tapeMeasure ω ∧ ∀ n : ℕ, ∀ᶠ k in atTop, Km U (ω.take k) + n ≤ k) :=
  isMLRandom_and_or_eventually hU ω

-- Chaitin's Ω.
example {α : Type} [Primcodable α] (V : PrefixMachine α) :
    LowerSemicomputable fun _ : Unit => V.Omega :=
  V.lowerSemicomputable_Omega

example {V : PrefixMachine (List Bool)} (hV : V.Optimal) {ω : Tape} (hω : binVal ω = V.Omega) :
    IsMLRandom tapeMeasure ω :=
  hV.isMLRandom_of_binVal_eq_Omega hω

example {V : PrefixMachine (List Bool)} (hV : V.Optimal) {ω : Tape} (hω : binVal ω = V.Omega) :
    ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ V.KP (ω.take n) + c :=
  hV.exists_le_KP_take_Omega hω

example : ∃ (V : PrefixMachine (List Bool)) (ω : Tape),
    V.Optimal ∧ binVal ω = V.Omega ∧ IsMLRandom tapeMeasure ω :=
  exists_isMLRandom_binVal_eq_Omega

-- Incompleteness.
example {V : PrefixMachine (List Bool)} (hV : V.Optimal) {ω : Tape} (hω : binVal ω = V.Omega)
    {R : ℕ × Bool → Prop} (hR : REPred R) (hsound : ∀ i b, R (i, b) → ω i = b) :
    {i | ∃ b, R (i, b)}.Finite :=
  hV.finite_determined_bits_Omega hω hR hsound

example {α : Type} [Primcodable α] {R : ℕ × α → Prop} (hR : REPred R) {V : PrefixMachine α}
    (hV : V.Optimal) (hsound : ∀ n x, R (n, x) → (n : ℕ∞) < V.KP x) :
    ∃ N : ℕ, ∀ n x, R (n, x) → n < N :=
  hV.exists_bound_of_sound hR hsound

-- Prediction.
example {U : MonoMachine Bool} (hU : Universal U) :
    ∃ α : Tape, IsMLRandom tapeMeasure α ∧
      ¬∀ y : List Bool,
        Tendsto (fun n => (cond U (α.take n) y).toReal) atTop (𝓝 (2⁻¹ ^ y.length)) :=
  hU.exists_isMLRandom_not_tendsto

example {U : MonoMachine Bool} (hU : Universal U) :
    ∃ k : ℕ, ∃ᶠ n in atTop,
      cond U ((hmSeq U).take n) [false] + cond U ((hmSeq U).take n) [true] + 2⁻¹ ^ k ≤ 1 :=
  hU.frequently_cond_add_le

example {U : MonoMachine Bool} (hU : Universal U) {P : Measure Tape} [IsProbabilityMeasure P]
    (hP : IsComputableMeasure P) :
    ∀ᵐ z ∂P, IsMLRandom P z ∧
      MergesAlong (fun x => (M U x).toReal) (fun x => (P (cyl x)).toReal) z :=
  hU.ae_isMLRandom_and_mergesAlong hP

#print axioms levin_schnorr
#print axioms isMLRandom_iff_KP
#print axioms isMLRandom_iff_Km
#print axioms isMLRandom_iff_M
#print axioms MLTest.failSet_subset_universalTest
#print axioms measure_setOf_isMLRandom
#print axioms isMLRandom_and_or_eventually
#print axioms eventually_two_pow_mul_le_M_take
#print axioms PrefixMachine.lowerSemicomputable_Omega
#print axioms PrefixMachine.Optimal.isMLRandom_of_binVal_eq_Omega
#print axioms exists_isMLRandom_binVal_eq_Omega
#print axioms not_isMLRandom_Omega_pure
#print axioms IsMLRandom.finite_determined_bits
#print axioms PrefixMachine.Optimal.finite_determined_bits_Omega
#print axioms PrefixMachine.Optimal.exists_bound_of_sound
#print axioms infinite_determined_bits_const
#print axioms not_exists_bound_pure
#print axioms exists_sound_bit_fact
#print axioms exists_sound_complexity_fact
#print axioms Universal.isMLRandom_hmSeq
#print axioms Universal.exists_isMLRandom_not_tendsto
#print axioms Universal.frequently_cond_add_le
#print axioms Universal.ae_isMLRandom_and_mergesAlong
#print axioms exists_universal_isMLRandom_not_tendsto
#print axioms not_levin_schnorr_of_not_optimal
#print axioms not_isMLRandom_of_computable
#print axioms not_antichainBounded_one
