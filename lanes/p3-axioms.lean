import SOA.Problems.SailorValidation

/-! Axiom check for lane P3 (`SOA/Problems/SailorValidation.lean`). -/

open SOA.Problems.SailorValidation

#print axioms exists_orCode
#print axioms exists_andCode
#print axioms invariant_testWeight
#print axioms invariant_twoPowNeg_KP
#print axioms Scenario.isSemimeasure_streamWeight
#print axioms Scenario.cred_eq
#print axioms Scenario.tailsMass_add_pairMass
#print axioms Scenario.cred_le_iff_pairMass_le
#print axioms Scenario.mul_headsMass_le_pairMass
#print axioms Scenario.cred_le_third_of_forall_not_accepts
#print axioms exists_le_pairMass
#print axioms exists_mul_headsMass_le_tailsMass
#print axioms third_le_cred_and_cred_le_half
#print axioms exists_inv_le_cred_of_subjectClass
#print axioms exists_inv_le_cred_of_class
#print axioms exists_cred_le_of_label
#print axioms third_lt_cred
#print axioms cred_le_iff_pairMass_le
#print axioms sum_pairMass_crowd_le
#print axioms exists_crowd_pairMass_le
#print axioms exists_crowd_cred_le
#print axioms exists_crowd_cred_lt_cred
#print axioms earlyBeauty_cred
#print axioms sailorCrowd_cred
#print axioms sailorCrowd_cred_lt_earlyBeauty_cred
#print axioms two_mul_inv_lt
#print axioms earlyBeauty_third_lt_cred_and_cred_lt_half
#print axioms exists_earlyBeauty_cred_eq_third
