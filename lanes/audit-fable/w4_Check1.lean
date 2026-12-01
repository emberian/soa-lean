import SOA.Papers.Arntzenius.Reflections
import SOA.Papers.DraperPust.DutchBook
import SOA.Papers.Dorr.Variant
import SOA.Papers.Titelbaum.Technicolor

open Finset SOA.Problems SOA.Papers.DeSe

namespace W4Check

/-! ## A. `SyncPrinciple` restricted to same-centre information sets does not force Elga -/

section A
variable {W S : Type*} [Fintype W] [DecidableEq S]

/-- hp = π w * g s: on an information set all of whose centres are the one stage `s₀`, the
world credence is the conditioned prior. -/
theorem cc_mul_world_of_subset_singleton (π : W → ℚ) (g : S → ℚ) {K : Evidence W S} {s₀ : S}
    (hK : ∀ w, K w ⊆ {s₀}) (hg : g s₀ ≠ 0) (w : W) :
    (cc fun w s => π w * g s).world K w = if (K w).Nonempty then π w / htMass π K else 0 := by
  have hsum : ∀ v, ∑ s ∈ K v, π v * g s = if (K v).Nonempty then π v * g s₀ else 0 := by
    intro v
    rcases Finset.subset_singleton_iff.1 (hK v) with h | h
    · rw [h]; simp
    · rw [h]; simp
  rw [cc_world, hsum w, Finset.sum_congr rfl fun v _ => hsum v]
  have hD : (∑ v, if (K v).Nonempty then π v * g s₀ else 0) = htMass π K * g s₀ := by
    rw [htMass, Evidence.worlds, Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [hD]
  split_ifs with h
  · rw [mul_div_mul_right _ _ hg]
  · simp

/-- Beauty: Tuesday discounted by `ε`. CC holds (`cc_CC`), the same-day synchronous case holds
(above), and the waking credence in heads is `θ / (θ + (1-θ)(1+ε))`: anything strictly between
`θ/(2-θ)` (ε = 1) and `θ` (ε → 0). -/
theorem discounted_awake (θ ε : ℚ) :
    (cc fun c s => coin θ c * (if s then ε else 1)).world awake .H =
      θ / (θ + (1 - θ) * (1 + ε)) := by
  rw [cc_world, Coin.sum_eq]
  simp [awake, coin]
  congr 1; ring

example : (cc fun c s => coin (1/2) c * (if s then (1/2:ℚ) else 1)).world awake .H = 2 / 5 := by
  rw [discounted_awake]; norm_num

example (θ ε : ℚ) : (cc fun c s => coin θ c * (if s then ε else 1) : Rule Coin Bool).CC := cc_CC _
end A

/-! ## B. Double-halfer bridges with Constraint P: told-probability at most 1/2 -/

section B
open ElgaLewis SOA.Papers.Bostrom.Hybrid
variable {θ : ℚ}

theorem told_prob_le_half (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage} (hb : b.Nonneg)
    (hpos : 0 < b.sel .H .monTold)
    (hd : credAll (lewisExp θ) (lewisExp θ).memory b {.H} hSun = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hWake = θ ∧
      credAll (lewisExp θ) (lewisExp θ).memory b {.H} hTold = θ)
    (hP : (lewisExp θ).prior .T * b.sel .T .tueWake /
        rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake = (1 - θ) / 2) :
    rhoAll (lewisExp θ) (lewisExp θ).memory b univ hTold /
      rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake ≤ 1 / 2 := by
  obtain ⟨-, e2, e3⟩ := (doubleHalfer_iff h0 h1 hb hpos).1 hd
  obtain ⟨-, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := inner_values b
  have hW : rhoAll (lewisExp θ) (lewisExp θ).memory b univ hWake =
      b.sel .H .monWake + b.sel .H .monTold := by
    rw [rhoAll_eq, Coin.sum_eq, b1, b2, prior_heads, prior_tails]
    linear_combination (-(1 - θ)) * e2 - (1 - θ) * e3
  have hT : rhoAll (lewisExp θ) (lewisExp θ).memory b univ hTold = b.sel .H .monTold := by
    rw [rhoAll_eq, Coin.sum_eq, c1, c2, prior_heads, prior_tails]
    linear_combination (-(1 - θ)) * e3
  have hWpos : 0 < b.sel .H .monWake + b.sel .H .monTold := by linarith [hb .H .monWake]
  rw [hW, prior_tails, div_eq_iff hWpos.ne'] at hP
  have h1' : 0 < 1 - θ := by linarith
  have hTue : b.sel .T .tueWake = (b.sel .H .monWake + b.sel .H .monTold) / 2 := by
    have : (1 - θ) * (b.sel .T .tueWake - (b.sel .H .monWake + b.sel .H .monTold) / 2) = 0 := by
      linear_combination hP
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h1'.ne'
    · linarith
  have hle : b.sel .T .tueWake ≤ b.sel .H .monWake := by rw [e2]; linarith [hb .T .monWake]
  rw [hT, hW, div_le_iff₀ hWpos]
  linarith

end B

/-! ## C. Draper–Pust note 5: the source's own conditional bet -/

section C
open SOA.Papers.DraperPust SOA.Problems.Betting

/-- `$20` for `$30` on heads, conditional on Monday, at the halfer's waking credences
`1/2, 1/4, 1/4`: causal value `0`, evidential value `-5`. -/
example :
    halferP (1/2) .H1 * 10 + halferP (1/2) .T1 * (-20) = 0 ∧
      halferP (1/2) .H1 * 10 + (halferP (1/2) .T1 + halferP (1/2) .T2) * (-20) = -5 := by
  constructor <;> norm_num [halferP]
end C

/-! ## D. Bostrom note 13 -/

example : (1 / 1024 : ℚ) / (1 / 1024 + 1 / 1000001 * (1 - 1 / 1024)) = 1000001 / 1001024 := by
  norm_num
example : (1 / 1024 : ℚ) / (1 / 1024 + 1 / 1000000 * (1 - 1 / 1024)) = 1000000 / 1001023 := by
  norm_num
example : (998 / 1000 : ℚ) < 1000000 / 1001023 ∧ (1000000 / 1001023 : ℚ) < 999 / 1000 := by
  norm_num
example : (998 / 1000 : ℚ) < 1000001 / 1001024 ∧ (1000001 / 1001024 : ℚ) < 999 / 1000 := by
  norm_num
-- the source's 2/1,000,002 gives < .998
example : (500001 / 501024 : ℚ) < 998 / 1000 := by norm_num

/-! ## E. Halpern R₂ with the source's α: (1-α)/(2-α) -/
open SOA.Papers.Halpern in
example (α : ℚ) : (1/2 : ℚ) * (1 - α) / (1 - 1/2 * α) = (1 - α) / (2 - α) ∨ (2 - α = 0) := by
  by_cases h : 2 - α = 0
  · right; exact h
  · left
    have : (1 : ℚ) - 1/2 * α ≠ 0 := by intro h'; apply h; linarith
    field_simp

end W4Check
