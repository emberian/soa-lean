import SOA.Problems.Betting
import SOA.Problems.ElgaLewis
import SOA.Problems.StreamMixture

/-! Audit re-check D (after R2 applied the verdicts). -/

open Finset SOA SOA.Problems

namespace Audit.Recheck

/-- R2's claim: for one and the same bridge, forgetful Beauty (body rule) and `dupElim` agree on
Wednesday, so `not_forgettingIsDeath_body` has no Wednesday witness. Confirmed. -/
theorem no_wednesday_witness (κ : Centring) (b : Bridge Coin Forgetful.Stage) :
    credC Forgetful.forgetful Forgetful.forgetful.body κ b {.H} Forgetful.hWed =
      credC Forgetful.dupElim Forgetful.dupElim.body κ b {.H} Forgetful.hWed := by
  rw [(Forgetful.credC_body_sun_wed κ b).2, Forgetful.credC_dupElim κ _ _ (by simp),
    Forgetful.cred_dupElim, Forgetful.cred_wed]

/-- The witnesses are exactly Sunday and waking, and need only weight on the `(T, Mon)` thread:
not special to the unnormalised address bridge. -/
theorem sunday_witness_general (κ : Centring) {b : Bridge Coin Forgetful.Stage}
    (h1 : 0 < Forgetful.hW b) (h2 : 0 < Forgetful.tW b) (h3 : 0 < Forgetful.tM b) :
    credC Forgetful.forgetful Forgetful.forgetful.body κ b {.H} Forgetful.hSun ≠
      credC Forgetful.dupElim Forgetful.dupElim.body κ b {.H} Forgetful.hSun := by
  rw [(Forgetful.credC_body_sun_wed κ b).1, Forgetful.credC_dupElim κ _ _ (by simp),
    Forgetful.cred_dupElim, Forgetful.cred_sun]
  intro h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  nlinarith

/-- The forward bridges are not leaf-only (the new `LeafOnly` hypotheses are not vacuous). -/
example : ¬ Duplication.forwardAddress.LeafOnly Duplication.dup Duplication.dup.memory := by
  intro h
  have := h .H .sun (by decide) (by decide)
  revert this; decide

/-- `rhoAll` with weight on `sun` is the same stream weight as a separate childless stage
observing `sunday`: both add `prior H * 1` to every history that is a prefix of `[sunday]` and to
no other. Here: the forward bridge's weights at the three histories, as in `A_ForwardSlot`. -/
example :
    credAll Duplication.dup Duplication.dup.memory Duplication.forwardAddress {.H}
        Duplication.hSun = 1 / 2 ∧
      credAll Forgetful.forgetful Forgetful.forgetful.memory Forgetful.forwardAddress {.H}
        Forgetful.hWed = 1 / 2 ∧
      ∀ θ : ℚ, ElgaLewis.forwardRule θ {.H} ElgaLewis.hWake = θ / (2 - θ) :=
  ⟨Duplication.credAll_forwardAddress.1, Forgetful.credAll_forwardAddress.2.2,
    fun θ => (ElgaLewis.forwardRule_values θ).2.1⟩

end Audit.Recheck

#print axioms Audit.Recheck.no_wednesday_witness
#print axioms Audit.Recheck.sunday_witness_general
#print axioms SOA.Problems.Duplication.credAll_forwardAddress
#print axioms SOA.Problems.Duplication.exists_bridge_eq_sia
#print axioms SOA.Problems.Duplication.not_exists_leafOnly_bridge_eq_sia
#print axioms SOA.Problems.Forgetful.credAll_forwardAddress
#print axioms SOA.Problems.ElgaLewis.elga_forward
#print axioms SOA.Problems.ElgaLewis.wakingProb_forward
#print axioms SOA.Problems.ElgaLewis.not_e7_of_certainFor
#print axioms SOA.Problems.Betting.forwardAgent_oneBody
#print axioms SOA.Problems.credAll_append_singleton_of_certainFor
#print axioms SOA.Problems.ofReal_rho_eq_mixture
