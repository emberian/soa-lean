import SOA.Papers.Armstrong.Impossibility
open Finset SOA.Problems SOA.Problems.Duplication SOA.Papers.Armstrong.Impossibility
open SOA.Papers.Armstrong.Impossibility.DSB

/-- The weights of the forward slot bridge are twice the weights of the census of Armstrong's
*inert-duplicate* problem, at every world and history. -/
theorem forward_weight_eq (c : Coin) (h : List Obs) :
    ((rhoAll dup dup.memory forwardAddress {c} h : ℚ) : ℝ) =
      2 * inert.through (fun c _ => inert.prior c / 2) c h := by
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  cases c
  · simp only [rhoAll, sum_singleton, sum_stages_H, stream_eq, hist, forwardAddress,
      Duplication.prior_eq, Setup.through, hpr]
    simp only [inert, Setup.ofSplit]
    rw [sum_pair (by decide)]
    by_cases h1 : h <+: hSun <;> by_cases h2 : h <+: hTue .A <;> simp [h1, h2] <;> norm_num
  · simp only [rhoAll, sum_singleton, sum_stages_T, stream_eq, hist, forwardAddress,
      Duplication.prior_eq, Setup.through, hpr]
    simp only [inert, Setup.ofSplit]
    rw [sum_pair (by decide)]
    by_cases h2 : h <+: hTue .A <;> by_cases h3 : h <+: hTue .B <;> simp [h2, h3] <;> norm_num

/-- **The forward slot bridge's theory of Duplicate Sleeping Beauty IS the census theory of the
inert-duplicate problem** (the one `desiderata_inert` shows satisfies all three desiderata
there). -/
theorem haltTheory_forward_eq_inert_census :
    haltTheory forwardAddress = inert.streamTheory (fun c _ => inert.prior c / 2) := by
  funext E h
  simp only [haltTheory, Setup.streamTheory, Theory.ofWeights, forward_weight_eq, ← mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num)]

/-- Its conditionals are the setup's SIA at every history of the experiment. -/
example :
    (∀ h ∈ ([hSun, hMon, hTue .A, hTue .B] : List (List Obs)),
      haltTheory forwardAddress {.H} h / haltTheory forwardAddress univ h = setup.sia {.H} h) := by
  obtain ⟨⟨z1, z2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := rhoAll_forward
  have hZ : ∑ c, ((rhoAll dup dup.memory forwardAddress {c} [] : ℚ) : ℝ) ≠ 0 := by
    rw [Coin.sum_eq, z1, z2]; norm_num
  intro h hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
  rw [haltTheory, ofWeights_div hZ]
  rcases hh with rfl | rfl | rfl | rfl
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hSun, DSB.prior_eq, a1, a2]; norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hMon_H, count_hMon_T, DSB.prior_eq, b1, b2]
    norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hTue, DSB.prior_eq, c1, c2]; simp
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hTue, DSB.prior_eq, d1, d2]; simp

#print axioms haltTheory_forward_eq_inert_census
#print axioms DSB.forward_pair
#print axioms DSB.totalProbability_haltTheory_iff
