import SOA.Topology.Brouwer
import SOA.Agency.Nash
import SOA.Agency.ReflectiveOracle
import SOA.Agency.GrainOfTruth

set_option autoImplicit false

/-!
# Reflective Oracles, Reflective Solomonoff Induction, and Grain-of-Truth Equilibria (Index)

Thin umbrella module assembling the four standalone AFP components of the reflective-oracle and
grain-of-truth development:

1. `SOA.Topology.Brouwer`: combinatorial Kuhn–Sperner parity lemma, `m`-dimensional Brouwer
   fixed-point theorem on `[0, 1]^m` and finite products, and continuous probability-simplex
   retraction (Mathlib-only, re-exported into `SOA.Agency` below).
2. `SOA.Agency.Nash`: finite `n`-player normal-form games and Nash's (1951) mixed-strategy
   equilibrium existence theorem (`exists_nashEquilibrium`).
3. `SOA.Agency.ReflectiveOracle`: probabilistic oracle machines, Fallenstein–Taylor reflective
   oracles, Kleene liar diagonalization, unconditional existence, dyadic reflective completion,
   `reflectiveM`, `reflectiveChronM`, Blackwell–Dubins merging, and Kusum's incomplete-model
   interval projection theorem.
4. `SOA.Agency.GrainOfTruth`: Matching Pennies computable obstructions, reflective CDT optimality,
   mutually quined reflective Nash equilibria, `subjEnv`, `reflectiveGrainPrior`, Kalai–Lehrer
   repeated-game regret bounds, and almost-sure multi-step merging along play.

## References

* H. W. Kuhn, *Some Combinatorial Lemmas in Topology*, IBM J. Res. Dev. 4 (1960), 518–524.
* J. F. Nash, *Non-Cooperative Games*, Annals of Mathematics 54(2) (1951), 286–295.
* B. Fallenstein, J. Taylor, P. F. Christiano, *Reflective Oracles: A Foundation for Classical
  Game Theory*, arXiv:1508.04145 (2015).
* J. Leike, J. Taylor, B. Fallenstein, *A Formal Solution to the Grain of Truth Problem*, UAI 2016,
  arXiv:1609.05058 (2016).
* D. Kusum, *Solomonoff Induction with Reflective Oracles*, arXiv:2611.14454 (2026).
-/

namespace SOA.Agency

export SOA.Topology (
  even_card_of_involution
  IsLocalDoor
  card_localDoor_eq_one_of_surjective
  even_card_localDoor_of_not_surjective
  KuhnSimplex
  kuhnVert
  IsKuhnLabeling
  IsPanchromatic
  IsKuhnDoor
  IsInteriorFacet
  shiftFwd
  shiftBwd
  kuhnNeighbor
  restrictKuhnLabeling
  liftPermTop
  odd_card_panchromatic_kuhnSimplex
  exists_panchromatic_kuhnSimplex
  gridToCube
  exists_fixedPoint_iccCube
  exists_fixedPoint_pi_icc
  cubeToSimplex
  continuous_cubeToSimplex
  sum_cubeToSimplex
  cubeToSimplex_retract
)

end SOA.Agency

/-! ## Axiom Verification on Headline Results -/

#print axioms SOA.Agency.odd_card_panchromatic_kuhnSimplex
#print axioms SOA.Agency.exists_fixedPoint_iccCube
#print axioms SOA.Agency.exists_fixedPoint_pi_icc
#print axioms SOA.Agency.no_deterministic_reflective_oracle
#print axioms SOA.Agency.reflective_liar_eq_half
#print axioms SOA.Agency.exists_reflectiveOracleOn_extending
#print axioms SOA.Agency.exists_reflectiveOracle
#print axioms SOA.Agency.isMeasure_reflectiveM
#print axioms SOA.Agency.reflectiveM_dominates_semimeasure
#print axioms SOA.Agency.reflectiveM_dominates_embedded_liar
#print axioms SOA.Agency.sum_expectedSqError_reflectiveM_le
#print axioms SOA.Agency.sum_expectedSqBlockDist_reflectiveM_le
#print axioms SOA.Agency.ae_mergesAlong_reflectiveM
#print axioms SOA.Agency.sum_expectedSqIntervalDist_le
#print axioms SOA.Agency.no_computable_matching_pennies_best_responder
#print axioms SOA.Agency.no_computable_symmetric_grain_of_truth
#print axioms SOA.Agency.no_deterministic_repeated_matching_pennies_equilibrium
#print axioms SOA.Agency.exists_nashEquilibrium
#print axioms SOA.Agency.reflective_cdt_optimal
#print axioms SOA.Agency.reflective_agents_play_nash
#print axioms SOA.Agency.exists_reflective_nash
#print axioms SOA.Agency.reflective_matching_pennies_eq_half
#print axioms SOA.Agency.grain_of_truth_in_reflectiveM
#print axioms SOA.Agency.isChronMeasure_subjEnv
#print axioms SOA.Agency.dual_subjEnv_eq_marginal
#print axioms SOA.Agency.grain_of_truth_in_reflectiveGrainPrior
#print axioms SOA.Agency.kalai_lehrer_repeated_game_regret_le
#print axioms SOA.Agency.sum_prob_not_epsBestResponse_le
#print axioms SOA.Agency.reflective_grain_of_truth
#print axioms SOA.Agency.ae_mergesAlong_reflective_game
