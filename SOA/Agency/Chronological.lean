import SOA.Agency.Chronological.Basic
import SOA.Agency.Chronological.Levin
import SOA.Agency.Chronological.Universal
import SOA.Agency.Chronological.Value

set_option autoImplicit false

/-!
# Chronological Semimeasures, Policies, `ξ^AI`, and Bellman Expectimax (Index)

Umbrella module assembling the four components of the chronological agency development:

1. `SOA.Agency.Chronological.Basic`: chronological semimeasures and measures (`IsChronSemimeasure`,
   `IsChronMeasure`, `ChronDominates`, `isChronSemimeasure_tsum`, `echoEnv`), chronological
   policies (`IsPolicy`, `IsPolicyMeasure`, `uniformPolicy`, `detPolicy`), dualistic coupling
   (`dual`, `dualSeq`, `dualAlt`), and environment extraction (`env`, `envAlt`).
2. `SOA.Agency.Chronological.Levin`: causal monotone Turing machines (`ChronMachine`, `chronM`,
   `chronPrefixCount`) and chronological Levin's theorem (`exists_chronMachine_chronM_eq_of_ne_nil`,
   `exists_chronMachine_chronM_eq`).
3. `SOA.Agency.Chronological.Universal`: universal causal monotone machine (`universalChronMachine`)
   and Hutter's universal chronological semimeasure `ξAI` (`ξAI_dominates`).
4. `SOA.Agency.Chronological.Value`: finite-horizon Bellman expectimax recursion (`policyValueFrom`,
   `policyValue`, `policyValueFlat`, `value`, `optPolicy`, `policyValue_optPolicy`), optimality
   theorems, negative-reward defective-policy separation, and concrete witnesses.

## References

* M. Hutter, *Universal Artificial Intelligence: Sequential Decisions Based on Algorithmic
  Probability*, Springer (2005), Chapter 5.
* C. Wyeth, M. Hutter, *Formalizing Embeddedness Failures in Universal Artificial Intelligence*,
  arXiv:2505.17882 (2025), §§3–4.
* C. Wyeth, M. Hutter, *Value Under Ignorance in Universal Artificial Intelligence*,
  arXiv:2512.17086 (2026), §§3, 6–7.
-/

#print axioms SOA.Agency.echoEnv_sum_actions_gt_one
#print axioms SOA.Agency.isSemimeasure_dual
#print axioms SOA.Agency.isMeasure_dual
#print axioms SOA.Agency.lowerSemicomputable_dual
#print axioms SOA.Agency.isSemimeasure_dualSeq
#print axioms SOA.Agency.isMeasure_dualSeq
#print axioms SOA.Agency.lowerSemicomputable_dualSeq
#print axioms SOA.Agency.isChronSemimeasure_env
#print axioms SOA.Agency.env_dualSeq
#print axioms SOA.Agency.exists_chronMachine_chronM_eq_of_ne_nil
#print axioms SOA.Agency.exists_chronMachine_chronM_eq
#print axioms SOA.Agency.ξAI_dominates
#print axioms SOA.Agency.policyValue_eq_flat
#print axioms SOA.Agency.policyValue_optPolicy
#print axioms SOA.Agency.policyValue_le_optPolicy_of_measure
#print axioms SOA.Agency.policyValue_le_optPolicy_of_nonneg
#print axioms SOA.Agency.defective_policy_beats_measure_of_neg_reward
#print axioms SOA.Agency.chron_agency_witness
