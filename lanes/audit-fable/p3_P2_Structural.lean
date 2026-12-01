import SOA.Problems.SailorValidation

/-!
Audit check P2. The bridges the module leaves out decide the answer.

A *structural* (stream-blind) bridge selects among the experimental subjects by their place in
the world model, not by the content of their lives: `t = {A}` is the address bridge "the subject
at place A, silent if empty" (SIA), `t = {A, B}` is the census over the experimental subjects
(SSA with the minimal reference class, Armstrong's own description of the Beauty answer in the
table of §3). Both are constant-size programs GIVEN the world program, in every `Scenario`,
because `Scenario` itself designates the two subjects (`subject : Ω → Side → List α`).

For evidence exclusive to `A`, their stream weights depend on the scenario only through
`ℓ = P(h is a prefix of A's life)`. So with these bridges in the mixture, at any weights, the
credence is the same number in `earlyBeauty` and in every member of every `sailorCrowd`:
the equality of R2 §2 / C2 is still there. `SailorValidation` separates the problems only because
the pair must be recognised by content at a price that does not see the world.
-/

open scoped ENNReal
open Nat.Partrec (Code)
open Finset SOA.Solomonoff SOA.Problems SOA.Problems.SailorValidation

namespace AuditP3

variable {α : Type} [Primcodable α]

open Classical in
/-- Uniform selection among the present subjects with place in `t`; outputs that subject's
stream; silent if there is none. -/
noncomputable def sSel (S : Scenario α) (t : Side → Bool) (w : World) (ω : S.Ω) (h : List α) :
    ℝ≥0∞ :=
  (#(univ.filter fun s : Side => ((w.coin = .T ∨ w.aux = s) ∧ t s = true) ∧ h <+: S.subject ω s) :
    ℝ≥0∞) / #(univ.filter fun s : Side => (w.coin = .T ∨ w.aux = s) ∧ t s = true)

/-- Stream weight of `h` in world `w` under the structural bridge `t` (worlds `1/4` each, as in
`Scenario.rho`). -/
noncomputable def sRho (S : Scenario α) (t : Side → Bool) (w : World) (h : List α) : ℝ≥0∞ :=
  4⁻¹ * ∑ ω, S.μ ω * sSel S t w ω h

open Classical in
/-- `P(h is a prefix of A's life)`. -/
noncomputable def ell (S : Scenario α) (h : List α) : ℝ≥0∞ :=
  ∑ ω, S.μ ω * (if h <+: S.subject ω .A then 1 else 0)

def pairT : Side → Bool := fun _ => true
def addrT : Side → Bool := fun s => decide (s = .A)

variable {S : Scenario α} {h : List α}

section
open Classical

theorem sSel_pair (hex : S.Exclusive h) (ω : S.Ω) :
    sSel S pairT ⟨.H, .A⟩ ω h = (if h <+: S.subject ω .A then 1 else 0) ∧
    sSel S pairT ⟨.H, .B⟩ ω h = 0 ∧
    (∀ s, sSel S pairT ⟨.T, s⟩ ω h = 2⁻¹ * (if h <+: S.subject ω .A then 1 else 0)) := by
  have hB := (hex ω).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · simp only [sSel, card_filter, Side.sum_eq, pairT]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA]
  · simp only [sSel, card_filter, Side.sum_eq, pairT]
    simp [hB]
  · simp only [sSel, card_filter, Side.sum_eq, pairT]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA, hB, one_add_one_eq_two]

theorem cardSide (P : Side → Prop) [DecidablePred P] :
    #(univ.filter P) = (if P .A then 1 else 0) + (if P .B then 1 else 0) := by
  simp only [card_filter, Side.sum_eq]

theorem sSel_addr (hex : S.Exclusive h) (ω : S.Ω) :
    sSel S addrT ⟨.H, .A⟩ ω h = (if h <+: S.subject ω .A then 1 else 0) ∧
    sSel S addrT ⟨.H, .B⟩ ω h = 0 ∧
    (∀ s, sSel S addrT ⟨.T, s⟩ ω h = (if h <+: S.subject ω .A then 1 else 0)) := by
  refine ⟨?_, ?_, fun s => ?_⟩
  · unfold sSel; rw [cardSide, cardSide]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA, addrT]
  · unfold sSel; rw [cardSide, cardSide]
    simp [addrT]
  · unfold sSel; rw [cardSide, cardSide]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA, addrT]

end

/-- Heads and tails mass of the mixture `W · address + W' · subject census`. -/
noncomputable def sHeads (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  W * (sRho S addrT ⟨.H, .A⟩ h + sRho S addrT ⟨.H, .B⟩ h) +
    W' * (sRho S pairT ⟨.H, .A⟩ h + sRho S pairT ⟨.H, .B⟩ h)

noncomputable def sTails (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  W * (sRho S addrT ⟨.T, .A⟩ h + sRho S addrT ⟨.T, .B⟩ h) +
    W' * (sRho S pairT ⟨.T, .A⟩ h + sRho S pairT ⟨.T, .B⟩ h)

noncomputable def sCred (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  sHeads S W W' h / (sHeads S W W' h + sTails S W W' h)

section
open Classical

/-- The masses depend on the scenario only through `ell`. -/
theorem sHeads_eq (hex : S.Exclusive h) (W W' : ℝ≥0∞) :
    sHeads S W W' h = (W + W') * (4⁻¹ * ell S h) := by
  simp only [sHeads, sRho, (sSel_pair hex _).1, (sSel_pair hex _).2.1, (sSel_addr hex _).1,
    (sSel_addr hex _).2.1, mul_zero, sum_const_zero, add_zero, ell]
  ring

theorem sTails_eq (hex : S.Exclusive h) (W W' : ℝ≥0∞) :
    sTails S W W' h = (2 * W + W') * (4⁻¹ * ell S h) := by
  have e : ∀ x : ℝ≥0∞, x = 2 * (2⁻¹ * x) := fun x => by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simp only [sTails, sRho, (sSel_pair hex _).2.2, (sSel_addr hex _).2.2, ell]
  have : ∑ ω, S.μ ω * (2⁻¹ * (if h <+: S.subject ω .A then (1 : ℝ≥0∞) else 0)) =
      2⁻¹ * ∑ ω, S.μ ω * (if h <+: S.subject ω .A then (1 : ℝ≥0∞) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [this]
  generalize (∑ ω, S.μ ω * (if h <+: S.subject ω .A then (1 : ℝ≥0∞) else 0)) = L
  calc W * (4⁻¹ * L + 4⁻¹ * L) + W' * (4⁻¹ * (2⁻¹ * L) + 4⁻¹ * (2⁻¹ * L))
      = 2 * W * (4⁻¹ * L) + W' * (4⁻¹ * (2 * (2⁻¹ * L))) := by ring
    _ = (2 * W + W') * (4⁻¹ * L) := by rw [← e]; ring

end

/-- **Same credence in any two scenarios with the same `ell`**, whatever the lives, the
bystanders and the weights. -/
theorem sCred_eq_of_ell_eq {S' : Scenario α} {h' : List α} (hex : S.Exclusive h)
    (hex' : S'.Exclusive h') (hl : ell S h = ell S' h') (W W' : ℝ≥0∞) :
    sCred S W W' h = sCred S' W W' h' := by
  simp only [sCred, sHeads_eq hex, sTails_eq hex, sHeads_eq hex', sTails_eq hex', hl]

theorem ell_earlyBeauty : ell earlyBeauty [0, 2] = 1 := by
  unfold ell
  refine (Fintype.sum_bool (α := ℝ≥0∞) _).trans ?_
  simp [earlyBeauty, ENNReal.inv_two_add_inv_two]

theorem ell_sailorCrowd (m : ℕ) (j : Fin (m + 1)) : ell (sailorCrowd m j) [0, 5] = 1 := by
  simp [ell]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- **The collapse persists.** With the stream-blind address and subject-census bridges, at any
weights, every member of every Sailor crowd has exactly early-label Beauty's credence. -/
theorem sailorCrowd_sCred_eq_earlyBeauty (W W' : ℝ≥0∞) (m : ℕ) (j : Fin (m + 1)) :
    sCred (sailorCrowd m j) W W' [0, 5] = sCred earlyBeauty W W' [0, 2] :=
  sCred_eq_of_ell_eq
    (crowdScenario_exclusive (fun _ i => sailorCrowd_exclusive m i) j) earlyBeauty_exclusive
    ((ell_sailorCrowd m j).trans ell_earlyBeauty.symm) W W'

/-- The subject census alone makes every crowd member exactly a halfer: the counting theorem
`exists_crowd_cred_le` is a theorem about content tests, not about bridges. -/
theorem sailorCrowd_sCred_census (m : ℕ) (j : Fin (m + 1)) :
    sCred (sailorCrowd m j) 0 1 [0, 5] = 2⁻¹ := by
  have hex := crowdScenario_exclusive (μ := fun _ : Bool => (2 : ℝ≥0∞)⁻¹) (hμ := sum_bool_inv_two)
    (a := fun ω => [0, 5, if ω then 7 else 8]) (fun _ i => sailorCrowd_exclusive m i) j
  rw [sCred, sHeads_eq hex, sTails_eq hex, ell_sailorCrowd]
  simp only [zero_add, mul_zero, one_mul, mul_one]
  rw [← two_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

end AuditP3

#print axioms AuditP3.sailorCrowd_sCred_eq_earlyBeauty
#print axioms AuditP3.sailorCrowd_sCred_census
