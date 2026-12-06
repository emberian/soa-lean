import SOA.Logic.ArithPA.PolySigma1.InnerNecHyp
import SOA.Agency.OpenSource.CDEBotPA

set_option autoImplicit false

/-!
# Critch–Dennis–Russell Open Problem 10 over First-Order Peano Arithmetic (`𝗣𝗔`)

Capstone module assembling the complete 4-part story of Critch–Dennis–Russell (2022) Open Problem
10 over concrete first-order Peano Arithmetic (`𝗣𝗔`), with polynomial inner necessitation
(`SOA.Logic.ArithPA.innerNecHyp`) discharged.

All agents are computable values of `Prog3`, with `outcomePA p q = (runProg3 p q, runProg3 q p)`,
proof length measured by `PADAGProof` record count (`dagProofLen`), and bounded proof search
decided by the executable verifier (`proofSearchPA_iff_exists`, `proofSearchPA_iff_provable`,
`models_playsSent_iff`):

0. **Single-Search Benchmarks (`dupocPA`, `eupodPA`, `cupodPA`):**
   * `dupocPA_self_outcome`: two `DUPOC(k)` agents reach `(C, C)` for all large `k`
     (Critch–Dennis–Russell Theorem 3.7).
   * `eupodPA_self_outcome`: two `EUPOD(k)` agents reach `(D, D)` for all large `k`.
   * `cupodPA_self_outcome` & `cupodPA_never_exploits_outcome`: `CUPOD(k)` never encroaches and
     never defects against a non-defecting opponent, yet two `CUPOD(k)` agents mutually defect
     `(D, D)` for all large `k` (Critch–Dennis–Russell Theorem 3.4).

1. **Part I — Equal-Budget Consistency Hinge (`naiveCDEPA_reduces_to_conPA`,
   `naiveCDEPA_stalls_without_short_conPA`):**
   * Equal-budget single-theory `naiveCDEPA k` reaches `(D, D)` with `eupodPA k` only if `𝗣𝗔`
     proves `∼ boxPA k ⊥` in length `k + polylog(k)`; whenever no such short consistency proof
     exists, both agents stall to `(E, E)`.

2. **Part II — Reflexive Subsystem Stratification (`outcomeCDEPA_open_problem_10`,
   `stratifiedCDEPA_open_problem_10`):**
   * Unconditional resolution of Open Problem 10 via rank-bounded `𝗜𝚺₁ ⊂ 𝗣𝗔`: achieves `(C, C)`
     with `dupocPA k`, `(D, D)` with `eupodPA k`, `(C, C)` with itself, and non-negative
     unexploitable payoffs against every `opp : Prog3`.

3. **Part III — Single-Theory Subpolynomial Budget Staggering
   (`staggeredOutcomeCDEPA_open_problem_10`, `staggeredCDEPA_open_problem_10`):**
   * Pure single-checker `𝗣𝗔` resolution (using only `Prog3.searchPA`, zero `𝗜𝚺₁`) under Pudlák's
     polynomial bounded-consistency theorem `PudlakConPA` (Pudlák 1986, Theorem 5.5): there exists
     a polylogarithmic Branch-1 schedule `b1 : ℕ → ℕ` (`PolyBdd Nat.log2 b1`) achieving `(C, C)`
     with `dupocPA k`, `(D, D)` with `eupodPA k`, `(C, C)` with itself, and full unexploitability.

## References

* A. Critch, M. Dennis, S. Russell, *Cooperative and Uncooperative Institution Designs:
  Surprises and Problems in Open-Source Game Theory*, arXiv:2208.07006 (2022), Open Problem 10.
* A. Critch, *A Parametric, Resource-Bounded Generalization of Löb's Theorem, and a Robust
  Cooperation Criterion for Open-Source Game Theory*, J. Symb. Log. 84 (2019), arXiv:1602.04184.
* P. Pudlák, *On the lengths of proofs of finitistic consistency statements in first order
  theories*, Logic Colloquium '84, North-Holland (1986), 165–196.
-/

namespace SOA.Agency.OpenSource.CDEBotPA

open FFL.FirstOrder
open SOA.Agency.OpenSource.CDEBot SOA.Logic.ArithPA
open SOA.Logic.BoundedLob (PolyBdd)

/-! ### Part 0: Single-Search Benchmarks (`DUPOC`, `EUPOD`, `CUPOD`) over `𝗣𝗔` -/

/-- `DUPOC(k)` cooperates with itself for all large `k` (Critch–Dennis–Russell Theorem 3.7). -/
theorem dupocPA_self_outcome :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat, outcomePA (dupocPA k) (dupocPA k) = (.C, .C) :=
  dupocPA_self_cooperates innerNecHyp

/-- `EUPOD(k)` reaches mutual defection `(D, D)` with itself for all large `k`. -/
theorem eupodPA_self_outcome :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat, outcomePA (eupodPA k) (eupodPA k) = (.D, .D) :=
  eupodPA_self_defects innerNecHyp

/-- `CUPOD(k)` never encroaches and never defects unless its opponent defects, yet two `CUPOD(k)`
agents mutually defect `(D, D)` for all large `k` (Critch–Dennis–Russell Theorem 3.4). -/
theorem cupodPA_self_outcome :
    (∀ (k : ℕ) (opp : Prog3),
      runProg3 (cupodPA k) opp ≠ .E ∧
      (runProg3 (cupodPA k) opp = .D → runProg3 opp (cupodPA k) = .D)) ∧
    ∃ k_hat : ℕ, ∀ k ≥ k_hat, outcomePA (cupodPA k) (cupodPA k) = (.D, .D) :=
  ⟨cupodPA_never_exploits, cupodPA_self_defects innerNecHyp⟩

/-! ### Part I: Equal-Budget Single-Theory Consistency Hinge (`naiveCDEPA`) -/

/-- If equal-budget single-theory `naiveCDEPA k` reaches `(D, D)` with `eupodPA k`, then `𝗣𝗔`
proves its own bounded consistency `∼ boxPA k ⊥` in length `k` plus a polylogarithmic term. -/
theorem naiveCDEPA_reduces_to_conPA :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ k : ℕ,
      outcomePA (naiveCDEPA k) (eupodPA k) = (.D, .D) →
      proofSearchPA (k + g k) (∼ boxPA k ⊥) = true := by
  obtain ⟨g, hg, h⟩ := naiveCDEPA_con_of_eupodD
  exact ⟨g, hg, fun k hout => h k (congrArg Prod.snd hout)⟩

/-- Whenever `𝗣𝗔` has no length-`(k + g k)` proof of `∼ boxPA k ⊥`, equal-budget `naiveCDEPA k`
and `eupodPA k` stall to mutual encroachment `(E, E)`. -/
theorem naiveCDEPA_stalls_without_short_conPA :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ k : ℕ,
      proofSearchPA (k + g k) (∼ boxPA k ⊥) = false →
      outcomePA (naiveCDEPA k) (eupodPA k) = (.E, .E) := by
  obtain ⟨g, hg, hcon⟩ := naiveCDEPA_con_of_eupodD
  refine ⟨g, hg, fun k hno => ?_⟩
  have heu_ne_D : runProg3 (eupodPA k) (naiveCDEPA k) ≠ .D := fun hD => by
    rw [hcon k hD] at hno; cases hno
  have heu_E : runProg3 (eupodPA k) (naiveCDEPA k) = .E := by
    rw [runProg3_eupodPA] at heu_ne_D ⊢
    split_ifs at heu_ne_D ⊢
    · exact absurd rfl heu_ne_D
    · rfl
  have hna_E : runProg3 (naiveCDEPA k) (eupodPA k) = .E := by
    rw [runProg3_naiveCDEPA]
    split_ifs with h1 h2
    · have := (models_playsSent_iff _ _ _).mp (proofSearchPA_sound_nat h1)
      rw [heu_E] at this; cases this
    · have := (models_playsSent_iff _ _ _).mp (proofSearchPA_sound_nat h2)
      rw [heu_E] at this; cases this
    · rfl
  exact Prod.ext hna_E heu_E

/-! ### Part II: Reflexive Subsystem Stratification (`𝗜𝚺₁ ⊂ 𝗣𝗔`, Unconditional) -/

/-- For all large `k`, the outcome-targeting stratified `CDEBot` reaches `(C, C)` with `DUPOC(k)`,
`(D, D)` with `EUPOD(k)`, and `(C, C)` with itself, and is unexploitable against every `Prog3`. -/
theorem outcomeCDEPA_open_problem_10 :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      outcomePA (outcomeCDEPA k) (dupocPA k) = (.C, .C) ∧
      outcomePA (outcomeCDEPA k) (eupodPA k) = (.D, .D) ∧
      outcomePA (outcomeCDEPA k) (outcomeCDEPA k) = (.C, .C) ∧
      (∀ opp : Prog3,
        (runProg3 (outcomeCDEPA k) opp = .C → runProg3 opp (outcomeCDEPA k) = .C) ∧
        (runProg3 (outcomeCDEPA k) opp = .D → runProg3 opp (outcomeCDEPA k) = .D) ∧
        0 ≤ (epdPayoff (runProg3 (outcomeCDEPA k) opp)
          (runProg3 opp (outcomeCDEPA k))).1) :=
  outcomeCDEPA_solves_open_problem_10 innerNecHyp

/-- For all large `k`, the opponent-move-targeting stratified `CDEBot` reaches `(C, C)` with
`DUPOC(k)`, `(D, D)` with `EUPOD(k)`, and `(C, C)` with itself, and is unexploitable against every
`Prog3`. -/
theorem stratifiedCDEPA_open_problem_10 :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      outcomePA (stratifiedCDEPA k) (dupocPA k) = (.C, .C) ∧
      outcomePA (stratifiedCDEPA k) (eupodPA k) = (.D, .D) ∧
      outcomePA (stratifiedCDEPA k) (stratifiedCDEPA k) = (.C, .C) ∧
      (∀ opp : Prog3,
        (runProg3 (stratifiedCDEPA k) opp = .C → runProg3 opp (stratifiedCDEPA k) = .C) ∧
        (runProg3 (stratifiedCDEPA k) opp = .D → runProg3 opp (stratifiedCDEPA k) = .D) ∧
        0 ≤ (epdPayoff (runProg3 (stratifiedCDEPA k) opp)
          (runProg3 opp (stratifiedCDEPA k))).1) :=
  stratifiedCDEPA_solves_open_problem_10 innerNecHyp

/-! ### Part III: Single-Theory Subpolynomial Budget Staggering (`𝗣𝗔` Alone, Under `PudlakConPA`) -/

/-- Under `PudlakConPA`, there exists a uniform primitive-recursive polylogarithmic monomial
Branch-1 schedule `b1 : ℕ → ℕ` (`∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D`, hence
`PolyBdd Nat.log2 b1`) such that the pure single-checker `staggeredOutcomeCDEPA b1 k` (using only
`Prog3.searchPA`, zero `𝗜𝚺₁`) reaches `(C, C)` with `DUPOC(k)`, `(D, D)` with `EUPOD(k)`, and
`(C, C)` with itself for all large `k`, and is unexploitable against every `Prog3`. -/
theorem staggeredOutcomeCDEPA_open_problem_10 (hPudlak : PudlakConPA) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        outcomePA (staggeredOutcomeCDEPA b1 k) (dupocPA k) = (.C, .C) ∧
        outcomePA (staggeredOutcomeCDEPA b1 k) (eupodPA k) = (.D, .D) ∧
        outcomePA (staggeredOutcomeCDEPA b1 k) (staggeredOutcomeCDEPA b1 k) = (.C, .C) ∧
        (∀ opp : Prog3,
          (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .C →
            runProg3 opp (staggeredOutcomeCDEPA b1 k) = .C) ∧
          (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .D →
            runProg3 opp (staggeredOutcomeCDEPA b1 k) = .D) ∧
          0 ≤ (epdPayoff (runProg3 (staggeredOutcomeCDEPA b1 k) opp)
            (runProg3 opp (staggeredOutcomeCDEPA b1 k))).1) :=
  staggeredOutcomeCDEPA_solves_open_problem_10 innerNecHyp hPudlak

/-- Under `PudlakConPA`, there exists a uniform primitive-recursive polylogarithmic monomial
Branch-1 schedule `b1 : ℕ → ℕ` (`∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D`, hence
`PolyBdd Nat.log2 b1`) such that the pure single-checker `staggeredCDEPA b1 k` (using only
`Prog3.searchPA`, zero `𝗜𝚺₁`) reaches `(C, C)` with `DUPOC(k)`, `(D, D)` with `EUPOD(k)`, and
`(C, C)` with itself for all large `k`, and is unexploitable against every `Prog3`. -/
theorem staggeredCDEPA_open_problem_10 (hPudlak : PudlakConPA) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        outcomePA (staggeredCDEPA b1 k) (dupocPA k) = (.C, .C) ∧
        outcomePA (staggeredCDEPA b1 k) (eupodPA k) = (.D, .D) ∧
        outcomePA (staggeredCDEPA b1 k) (staggeredCDEPA b1 k) = (.C, .C) ∧
        (∀ opp : Prog3,
          (runProg3 (staggeredCDEPA b1 k) opp = .C →
            runProg3 opp (staggeredCDEPA b1 k) = .C) ∧
          (runProg3 (staggeredCDEPA b1 k) opp = .D →
            runProg3 opp (staggeredCDEPA b1 k) = .D) ∧
          0 ≤ (epdPayoff (runProg3 (staggeredCDEPA b1 k) opp)
            (runProg3 opp (staggeredCDEPA b1 k))).1) :=
  staggeredCDEPA_solves_open_problem_10 innerNecHyp hPudlak

end SOA.Agency.OpenSource.CDEBotPA
