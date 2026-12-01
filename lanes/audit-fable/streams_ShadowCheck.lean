import SOA.Shadow
open SOA.Shadow Finset Filter Topology

namespace Audit
variable {Θ α : Type*} [Fintype Θ] [Fintype α] (m : Model Θ α)

/-- A world that is certain death: per-world normalisation is the identity on its stream. -/
theorem normalize_stream_dead (θ : Θ) (hr : m.risk θ = 1) (h : List α) :
    normalize (m.stream θ) h = m.stream θ h := by
  induction h using List.reverseRecOn with
  | nil => simp [Model.stream, Model.lik]
  | append_singleton h a ih =>
    rw [normalize_append_singleton, m.stream_append_singleton]
    simp [Model.surv, hr]

/-- If every world is deterministic about death (risk 0 or 1), "per-world normalisation"
does nothing at all: the normalised mixture is SOA's unnormalised mass. -/
theorem normMass_eq_mass_of_deterministic (hd : ∀ θ, m.risk θ = 0 ∨ m.risk θ = 1) (h : List α) :
    m.normMass h = m.mass h := by
  unfold Model.normMass Model.mass
  refine Finset.sum_congr rfl fun θ _ => ?_
  rcases hd θ with h0 | h1
  · rw [m.normalize_stream θ (by rw [h0]; exact one_pos)]
    simp [Model.stream, Model.surv, h0]
  · rw [normalize_stream_dead m θ h1]

noncomputable def det : Model Bool Unit where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun θ => if θ then 1 else 0
  risk_nonneg := fun θ => by cases θ <;> norm_num
  risk_le_one := fun θ => by cases θ <;> norm_num
  obs := fun _ _ => 1
  obs_nonneg := fun _ _ => zero_le_one
  sum_obs := fun _ => by simp

/-- With deterministic worlds per-world normalisation has neither "shadow" nor "immortality",
while global normalisation still sums to one. -/
theorem det_values :
    det.normPost [()] true = 0 ∧ det.prior true = 1 / 2 ∧
      ∑ a, det.normCond [] [a] = 1 / 2 ∧ det.survNext [] = 1 / 2 ∧
      ∑ a, det.globalCond [] [a] = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Model.normPost, Model.normMass, SOA.Shadow.normalize, Model.stream, Model.lik, Model.surv, det]
  · norm_num [det]
  · norm_num [Model.normCond, Model.normMass, SOA.Shadow.normalize, Model.stream, Model.lik, Model.surv, det]
  · norm_num [Model.survNext, Model.cond, Model.mass, Model.stream, Model.lik, Model.surv, det]
  · norm_num [Model.globalCond, SOA.Shadow.normalize, Model.mass, Model.stream, Model.lik, Model.surv, det]

/-- One risk-free world with prior weight (as in any universal mixture): SOA's survival
forecast tends to 1. `survNext_lt_one`'s hypothesis excludes this case. -/
noncomputable def oneSafe : Model Bool Unit where
  prior := fun _ => 1 / 2
  prior_nonneg := fun _ => by norm_num
  sum_prior := by norm_num
  risk := fun θ => if θ then 1 / 2 else 0
  risk_nonneg := fun θ => by cases θ <;> norm_num
  risk_le_one := fun θ => by cases θ <;> norm_num
  obs := fun _ _ => 1
  obs_nonneg := fun _ _ => zero_le_one
  sum_obs := fun _ => by simp

theorem oneSafe_tendsto : Tendsto oneSafe.survExp atTop (𝓝 1) := by
  have := oneSafe.tendsto_survExp (θ₀ := false) (by norm_num [oneSafe])
    (by norm_num [oneSafe]) (fun θ _ => by cases θ <;> norm_num [oneSafe])
  have hs : oneSafe.surv false = 1 := by norm_num [Model.surv, oneSafe]
  rwa [hs] at this

end Audit
#print axioms Audit.normMass_eq_mass_of_deterministic
#print axioms Audit.det_values
#print axioms Audit.oneSafe_tendsto
