import SOA.Solomonoff.Muller.SeqMeasure
import SOA.Solomonoff.Muller.Emergence

/-!
# The algorithmic prior as a measure; Müller's Theorems 4.4 and 5.2 for computable measures

Two gaps of `SOA.Solomonoff.Muller.Emergence` are closed here.

* The algorithmic prior `P` of a universal machine is built as a probability measure on infinite
  bit sequences, `algPriorMeasure U`, with cylinder function `algPrior U`. Müller's
  Theorem 4.4 (*Law without law*, Quantum 4, 301 (2020)) is then proved as he states it:
  with `P`-probability at least `2^{-K}`, the transition probabilities of `P` converge to those
  of `μ`.
* By Levin's theorem (`SOA.Solomonoff.Levin`), every lower semicomputable measure is `M T` for a
  machine `T`, so Theorems 4.4 and 5.2 hold for every such measure, with no machine in the
  statement. A measure whose values can be computed to any precision (`ComputableApprox`,
  Müller's notion of a computable measure) is lower semicomputable
  (`ComputableApprox.lowerSemicomputable`).

## Main definitions

* `algPriorMeasure U`: the algorithmic prior as a measure on sequences.
* `ComputableApprox f`: `f` has a computable approximation to within `2^{-n}`.

## Main results

* `Universal.algPriorMeasure_cyl`: `algPriorMeasure U (cyl x) = algPrior U x`.
* `Simulates.smul_law_le_algPriorMeasure`: `2^{-|w|} • T.law ≤ algPriorMeasure U`.
* `Simulates.algPriorMeasure_predictsAlong_ge`: Theorem 4.4 under `P`.
* `exists_monoMachine_law_eq_seqMeasure`: every lower semicomputable measure is the output law of
  a machine.
* `Universal.algPriorMeasure_predictsAlong_ge`: Theorem 4.4 for every lower semicomputable
  measure.
* `Universal.ae_seqMeasure_predictsAlong`: Lemma 4.3 and Theorem 5.2 for every lower
  semicomputable measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SOA.Solomonoff

variable {T U : MonoMachine Bool}

/-! ### The algorithmic prior as a measure -/

/-- The **algorithmic prior** of `U` as a measure on infinite bit sequences: the measure with
cylinder function `algPrior U` (for universal `U`, `Universal.algPriorMeasure_cyl`). -/
noncomputable def algPriorMeasure (U : MonoMachine Bool) : Measure Tape := seqMeasure (algPrior U)

instance (U : MonoMachine Bool) : IsProbabilityMeasure (algPriorMeasure U) :=
  isProbabilityMeasure_seqMeasure (algPrior_nil U)

theorem Universal.algPrior_additive (hU : Universal U) (x : List Bool) :
    algPrior U (x ++ [false]) + algPrior U (x ++ [true]) = algPrior U x := by
  have := hU.sum_algPrior_append_singleton x
  rwa [Fintype.sum_bool, add_comm] at this

theorem Universal.algPriorMeasure_cyl (hU : Universal U) (x : List Bool) :
    algPriorMeasure U (cyl x) = algPrior U x :=
  seqMeasure_cyl (by simp) hU.algPrior_additive x

/-- The output law of a measure-computing machine has cylinder function `M T`. -/
theorem law_cyl (hT : IsBitMeasure fun x => (M T x).toReal) (x : List Bool) :
    T.law (cyl x) = M T x :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (M_ne_top T x)).1 (prefixMass_law hT x)

theorem law_eq_seqMeasure (hT : IsBitMeasure fun x => (M T x).toReal) :
    T.law = seqMeasure (M T) := by
  rw [← seqMeasure_measure_cyl T.law]
  exact congrArg seqMeasure (funext (law_cyl hT))

/-- The algorithmic prior dominates the output law of every machine that `U` simulates, as
measures: `P ≥ 2^{-|w|} μ` on all events, not only on cylinders. -/
theorem Simulates.smul_law_le_algPriorMeasure {w : List Bool} (hU : Universal U)
    (hs : Simulates U T w) (hT : IsBitMeasure fun x => (M T x).toReal) :
    (2⁻¹ ^ w.length : ℝ≥0∞) • T.law ≤ algPriorMeasure U :=
  smul_le_of_cyl_le (by finiteness) fun x => by
    rw [law_cyl hT, hU.algPriorMeasure_cyl]
    exact (hs.dominates x).trans (M_le_algPrior U x)

/-- **Asymptotic computability of statistics** (Müller, Theorem 4.4). Let `U` be universal and
simulate after the program `w` a machine `T` that computes a measure. Then with probability at
least `2^{-|w|}` under the algorithmic prior `P` of `U`, the transition probabilities of `P`
(and those of `M U`) merge with those of `M T` along the sequence. -/
theorem Simulates.algPriorMeasure_predictsAlong_ge {w : List Bool} (hU : Universal U)
    (hs : Simulates U T w) (hT : IsBitMeasure fun x => (M T x).toReal) :
    ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ w.length ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (M T x).toReal) z ∧
        PredictsAlong (fun x => (M U x).toReal) (fun x => (M T x).toReal) z := by
  have hae := (hU.ae_law_predictsAlong_algPrior hT).and (hU.ae_law_predictsAlong_M hT)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  refine ⟨Nᶜ, hNm.compl, ?_, fun z hz => not_not.1 fun h => hz (hN h)⟩
  have h1 : T.law Nᶜ = 1 := by
    rw [measure_compl hNm (measure_ne_top _ _), hN0, measure_univ, tsub_zero]
  have := hs.smul_law_le_algPriorMeasure hU hT Nᶜ
  rwa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h1, mul_one] at this

/-! ### Lower semicomputable measures -/

section LowerSemicomputable

variable {μ : List Bool → ℝ≥0∞} (hμ : LowerSemicomputable μ) (hnil : μ [] = 1)
  (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x)
include hμ hnil hadd

/-- **Every lower semicomputable measure is the output law of a monotone machine** fed with fair
coin flips (Levin's theorem for measures). -/
theorem exists_monoMachine_law_eq_seqMeasure :
    ∃ T : MonoMachine Bool, M T = μ ∧ IsBitMeasure (fun x => (M T x).toReal) ∧
      T.law = seqMeasure μ := by
  obtain ⟨T, rfl⟩ := exists_monoMachine_M_eq hμ hnil fun x => (hadd x).le
  have hT : IsBitMeasure fun x => (M T x).toReal :=
    ⟨fun _ => ENNReal.toReal_nonneg, by simp, fun x => by
      rw [← ENNReal.toReal_add (M_ne_top T _) (M_ne_top T _), hadd]⟩
  exact ⟨T, rfl, hT, law_eq_seqMeasure hT⟩

/-- **Solomonoff induction and emergence of objective reality** (Müller, Lemma 4.3 and
Theorem 5.2) for an arbitrary lower semicomputable measure `μ`: with `μ`-probability one, the
transition probabilities of the algorithmic prior of a universal machine, and those of its
semimeasure `M U`, merge with those of `μ`. -/
theorem Universal.ae_seqMeasure_predictsAlong (hU : Universal U) :
    ∀ᵐ z ∂seqMeasure μ,
      PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => (μ x).toReal) z := by
  obtain ⟨T, rfl, hT, hlaw⟩ := exists_monoMachine_law_eq_seqMeasure hμ hnil hadd
  rw [← hlaw]
  exact emergence_of_objective_reality hU hT

/-- **Asymptotic computability of statistics** (Müller, Theorem 4.4) for an arbitrary lower
semicomputable measure `μ`: there is a constant `K`, the length of a program making `U` emulate
a machine for `μ`, such that with probability at least `2^{-K}` under the algorithmic prior, its
transition probabilities converge to those of `μ`. -/
theorem Universal.algPriorMeasure_predictsAlong_ge (hU : Universal U) :
    ∃ K : ℕ, ∃ S : Set Tape, MeasurableSet S ∧ 2⁻¹ ^ K ≤ algPriorMeasure U S ∧
      ∀ z ∈ S, PredictsAlong (fun x => (algPrior U x).toReal) (fun x => (μ x).toReal) z := by
  obtain ⟨T, rfl, hT, -⟩ := exists_monoMachine_law_eq_seqMeasure hμ hnil hadd
  obtain ⟨w, hw⟩ := hU T
  obtain ⟨S, hS, hm, h⟩ := hw.algPriorMeasure_predictsAlong_ge hU hT
  exact ⟨w.length, S, hS, hm, fun z hz => (h z hz).1⟩

end LowerSemicomputable

/-! ### Computable functions are lower semicomputable -/

/-- `f` is **computable** in the sense Müller uses for measures (*Law without law*, §2 and
§3.3): a program computes, from the argument and `n`, a dyadic approximation `g / 2ⁿ` with
`|f - g / 2ⁿ| ≤ 2⁻ⁿ`. -/
def ComputableApprox {β : Type} [Primcodable β] (f : β → ℝ≥0∞) : Prop :=
  ∃ g : β → ℕ → ℕ, Computable₂ g ∧
    ∀ b n, (g b n : ℝ≥0∞) * 2⁻¹ ^ n ≤ f b + 2⁻¹ ^ n ∧ f b ≤ ((g b n : ℝ≥0∞) + 1) * 2⁻¹ ^ n

/-- Numerators over `2ⁿ` of the running maximum of the lower estimates `(g n - 1) / 2ⁿ`. -/
def lowerNum (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => g 0 - 1
  | n + 1 => max (2 * lowerNum g n) (g (n + 1) - 1)

theorem pred_le_lowerNum (g : ℕ → ℕ) (n : ℕ) : g n - 1 ≤ lowerNum g n := by
  cases n
  · exact le_rfl
  · exact le_max_right _ _

section LowerNum

variable {g : ℕ → ℕ} {v : ℝ≥0∞}
  (hg : ∀ n, (g n : ℝ≥0∞) * 2⁻¹ ^ n ≤ v + 2⁻¹ ^ n ∧ v ≤ ((g n : ℝ≥0∞) + 1) * 2⁻¹ ^ n)
include hg

theorem pred_mul_le (n : ℕ) : ((g n - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ n ≤ v := by
  rcases Nat.eq_zero_or_pos (g n) with h0 | hpos
  · simp [h0]
  · have h := (hg n).1
    have hcast : (g n : ℝ≥0∞) = ((g n - 1 : ℕ) : ℝ≥0∞) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hpos).symm
    rw [hcast, add_mul, one_mul] at h
    exact (ENNReal.add_le_add_iff_right (by finiteness)).1 h

theorem lowerNum_mul_le (n : ℕ) : (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n ≤ v := by
  induction n with
  | zero => exact pred_mul_le hg 0
  | succ n ih =>
    rcases max_cases (2 * lowerNum g n) (g (n + 1) - 1) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [lowerNum, h, Levin.two_mul_cast_mul]
      exact ih
    · rw [lowerNum, h]
      exact pred_mul_le hg (n + 1)

omit hg in
theorem monotone_lowerNum_mul (g : ℕ → ℕ) :
    Monotone fun n => (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n :=
  monotone_nat_of_le_succ fun n => by
    rw [← Levin.two_mul_cast_mul]
    exact mul_le_mul_left (Nat.cast_le.2 (le_max_left _ _)) _

theorem le_iSup_lowerNum_mul : v ≤ ⨆ n, (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.coe_pos.2 hε).ne'
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := by
    simpa using Levin.two_mul_cast_mul 1 n
  have hle : (g (n + 1) : ℝ≥0∞) + 1 ≤ (lowerNum g (n + 1) : ℝ≥0∞) + 2 := by
    have := pred_le_lowerNum g (n + 1)
    have h' : g (n + 1) + 1 ≤ lowerNum g (n + 1) + 2 := by omega
    exact_mod_cast h'
  calc v ≤ ((g (n + 1) : ℝ≥0∞) + 1) * 2⁻¹ ^ (n + 1) := (hg (n + 1)).2
    _ ≤ ((lowerNum g (n + 1) : ℝ≥0∞) + 2) * 2⁻¹ ^ (n + 1) := mul_le_mul_left hle _
    _ = (lowerNum g (n + 1) : ℝ≥0∞) * 2⁻¹ ^ (n + 1) + 2⁻¹ ^ n := by rw [add_mul, h2]
    _ ≤ (⨆ n, (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n) + ε :=
      add_le_add (le_iSup (fun n => (lowerNum g n : ℝ≥0∞) * 2⁻¹ ^ n) (n + 1)) hn.le

end LowerNum

/-- A computable function is lower semicomputable. -/
theorem ComputableApprox.lowerSemicomputable {β : Type} [Primcodable β] {f : β → ℝ≥0∞}
    (hf : ComputableApprox f) : LowerSemicomputable f := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hdiv : ∀ (c n : ℕ), (c : ℝ≥0∞) / ((bitWords n).length : ℕ) = (c : ℝ≥0∞) * 2⁻¹ ^ n :=
    fun c n => by
      rw [length_bitWords, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have hnum : Computable₂ fun (b : β) (n : ℕ) => lowerNum (g b) n := by
    have hstep : Computable₂ fun (a : β × ℕ) (s : ℕ × ℕ) => max (2 * s.2) (g a.1 (s.1 + 1) - 1) :=
      (Primrec.nat_max.to_comp.comp
        (Primrec.nat_double.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.nat_sub.to_comp.comp
          (hg.comp (Computable.fst.comp Computable.fst)
            (Computable.succ.comp (Computable.fst.comp Computable.snd)))
          (Computable.const 1))).to₂
    have h0 : Computable fun a : β × ℕ => g a.1 0 - 1 :=
      Primrec.nat_sub.to_comp.comp (hg.comp Computable.fst (Computable.const 0))
        (Computable.const 1)
    refine (Computable.nat_rec Computable.snd h0 hstep).of_eq fun a => ?_
    induction a.2 with
    | zero => rfl
    | succ n ih => simp only [lowerNum, ← ih]
  refine ⟨fun b n => (lowerNum (g b) n, (bitWords n).length),
    hnum.pair ((Computable.list_length.comp primrec_bitWords.to_comp).comp Computable.snd).to₂,
    fun b => ?_, fun b => ?_⟩
  · simpa only [hdiv] using monotone_lowerNum_mul (g b)
  · simp only [hdiv]
    exact le_antisymm (le_iSup_lowerNum_mul (hfg b)) (iSup_le (lowerNum_mul_le (hfg b)))

/-- **Every computable measure is the semimeasure of a monotone machine**, and the output law
of that machine is the measure. -/
theorem ComputableApprox.exists_monoMachine {μ : List Bool → ℝ≥0∞} (hμ : ComputableApprox μ)
    (hnil : μ [] = 1) (hadd : ∀ x, μ (x ++ [false]) + μ (x ++ [true]) = μ x) :
    ∃ T : MonoMachine Bool, M T = μ ∧ T.law = seqMeasure μ :=
  let ⟨T, h₁, _, h₂⟩ := exists_monoMachine_law_eq_seqMeasure hμ.lowerSemicomputable hnil hadd
  ⟨T, h₁, h₂⟩

/-- The uniform measure is computable, so the hypotheses above are satisfiable; the theorem then
says that a universal prior learns fair coin flips. -/
example {U : MonoMachine Bool} (hU : Universal U) :
    ∀ᵐ z ∂seqMeasure (fun x : List Bool => (2⁻¹ : ℝ≥0∞) ^ x.length),
      PredictsAlong (fun x => (algPrior U x).toReal)
        (fun x => ((2⁻¹ : ℝ≥0∞) ^ x.length).toReal) z ∧
      PredictsAlong (fun x => (M U x).toReal) (fun x => ((2⁻¹ : ℝ≥0∞) ^ x.length).toReal) z := by
  have h := lowerSemicomputable_M copyMachine
  rw [show M copyMachine = fun x : List Bool => (2⁻¹ : ℝ≥0∞) ^ x.length from
    funext M_copyMachine] at h
  refine hU.ae_seqMeasure_predictsAlong h (by simp) fun x => ?_
  simp only [List.length_append, List.length_singleton, pow_succ]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

end SOA.Solomonoff
