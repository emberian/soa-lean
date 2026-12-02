import SOA.Stream.Mixture
import SOA.Solomonoff.Search.Levin
import SOA.Solomonoff.Complexity

set_option autoImplicit false

/-!
# Anthropics under resource-bounded priors: toy gyms against physics with a locator

An observer's stream `h` may have two kinds of explanation. **Physics with a locator**: a short
law of physics (length `ℓ_P`) run until it contains the observer, plus a locator (length `ℓ_L`)
that reads the observer's stream off it; reaching `h` takes `T_P` steps. **A toy gym**: a program
(length `ℓ_T`) that produces this observer's stream directly, in `T_T` steps. Under Solomonoff's
`M` running time is free; under Levin's `Kt` and Schmidhuber's speed prior `S` it is not.

A program is modelled as an `Explanation`: a length and the output after `k` steps, monotone in
`k`. `time e h` is the number of steps `e` needs to output `h`.

## Main definitions

* `weightM e h = 2^{-len e}` (if `e` outputs `h`): the contribution of `e` to `M(h)`.
* `weightKt e h = 2^{-(len e + ⌈log₂ time⌉)}`: Levin's `Kt` weighting.
* `weightS e h = ∑ᵢ 2^{-i} 2^{-len e} [e outputs h within 2^{i - len e} steps]`: the contribution
  of `e` to Schmidhuber's speed prior `S(h) = ∑ᵢ 2^{-i} Sᵢ(h)`, `Sᵢ(h) = ∑_{p →ᵢ h} 2^{-l(p)}`.
* `mixM E`, `mixS E`: the `SOA.Stream.mixture`s of a family of explanations under the two priors
  (for `S`, one hypothesis per explanation and phase); `famPostS E j h` is the posterior of the
  explanation `j` under `S`, summed over phases.

## Main results

* `weightS_eq`: **the speed prior counts length twice**:
  `weightS e h = 2 · 2^{-(2 len e + ⌈log₂ time⌉)}`. So `S` is *not* the `Kt` weighting
  program by program; Schmidhuber's (47) `S(x) ≤ 2^{-Kt(x)}` is an upper bound.
* The crossovers, for a toy explanation `e_T` and a physics explanation `e_P` of length
  `ℓ_P + ℓ_L`, both producing `h`:
  - `weightM_lt_iff`: the toy dominates under `M` iff `ℓ_T < ℓ_P + ℓ_L`;
  - `weightKt_lt_iff`: under `Kt` iff `ℓ_T + ⌈log₂ T_T⌉ < ℓ_P + ℓ_L + ⌈log₂ T_P⌉`;
  - `weightS_lt_iff`: under `S` iff `2 ℓ_T + ⌈log₂ T_T⌉ < 2 (ℓ_P + ℓ_L) + ⌈log₂ T_P⌉`.
* `posteriorM_div`, `famPostS_div`: **posterior statements.** In any mixture of explanations
  (under `M`, or under `S`), the posterior odds of two explanations after `h` are the ratio of
  their weights, whatever else the mixture contains.
* `posteriorM_div_frozen`: **under `M` the odds are frozen**: `2^{ℓ_P + ℓ_L - ℓ_T}` for every
  history both explanations produce, however long the physics takes to reach it.
* `famPostS_le`, `tendsto_famPostS_zero`: **the Boltzmann brain on steroids.** Under `S`, if
  `2 ℓ_T + ⌈log₂ T_T⌉ + d ≤ 2 (ℓ_P + ℓ_L) + ⌈log₂ T_P⌉`, the posterior of physics is at most
  `2^{-d}`; along histories on which `⌈log₂ T_P⌉ - ⌈log₂ T_T⌉` grows without bound, the posterior
  of physics tends to `0`.
* `mixS_le_two_mul_twoPowNeg_kt`: **Schmidhuber's (47)**, `S(h) ≤ 2 · 2^{-Kt(h)}` (phases from
  `0`), with `Kt` the phase in which Levin search (`SOA.Solomonoff.Search.kt`) first outputs `h`,
  for any family of explanations whose lengths satisfy Kraft's inequality.
* `Example.orders_differ`: **negative test**: lengths `ℓ_T = 10`, `ℓ_P + ℓ_L = 8`, `T_T = 1`,
  `T_P = 8`: physics wins under `M`, the toy under `Kt`, physics under `S`. The three priors
  give three different orders, and `S` is not `Kt`.

## Fidelity

* **Source claims.** Schmidhuber (2000), Definition 6.3: "`S(x) := ∑_{i=1}^∞ 2^{-i} S_i(x)`;
  where `S_i(λ) = 1`; `S_i(x) = ∑_{p →_i x} 2^{-l(p)}` for `x ≻ λ`", with `p →_i x` iff `p`
  computes `x` in PHASE `i` of FAST, which "Execute[s] `2^{i-l(p)}` instructions of all program
  prefixes `p` satisfying `l(p) ≤ i`"; (47): "`S(x) = 2^{-Kt(x)} ∑ … ≤ 2^{-Kt(x)}`";
  `Kt(x_n) = min_q {l(q) + log t(q, x_n)}`.
* **Proved.** The exact per-program contribution to `S` (`weightS_eq`), with phases indexed from
  `0` rather than `1` (a factor `2` common to all programs, so no ratio changes), for nonempty
  histories (`S_i(λ) = 1` is not modelled). The three crossovers and the posterior forms.
  Schmidhuber's `p →_i x` also requires that no proper prefix of `p` output `x`; that decides
  which programs contribute to `S(x)`, not how much one contributes, so `weightS` is the
  contribution of an explanation that does count. The physics explanation's split into law
  `ℓ_P` and locator `ℓ_L` is not modelled: `e_P` is one program of length `ℓ_P + ℓ_L`.
* **What this does not settle.** Which side of the crossover our streams are on depends on
  `ℓ_T` (the length of a toy generator of *this specific* stream), `ℓ_L` (the cost of locating
  this observer in a physical universe) and `T_P`. Nothing here bounds `ℓ_T` from below or
  `ℓ_L`, `T_P` from above; a toy generator must encode everything the stream shows that physics
  would have explained, and that cost is the unknown. The theorems say how the answer depends
  on these quantities, not what they are. Also, only the explanations in the family are
  modelled: the rest of `M` or `S` is arbitrary (the posterior odds do not depend on it, the
  posterior shares do).
* **Assumed.** Explanations are deterministic and monotone (programs of a monotone machine that
  output a fixed stream); time is counted in the explanation's own steps.
* **Negative test.** `Example.orders_differ`.
* **Non-vacuity.** `Explanation.ofTime` builds explanations with any length and running time;
  `Example.orders_differ` evaluates all three weights on them.

## References

* J. Schmidhuber, *Algorithmic theories of everything*, arXiv:quant-ph/0011122 (2000). Read:
  §6.1–6.6 (FAST, `Kt`, Definition 6.3 of the speed prior, (47)).
* J. Schmidhuber, *The speed prior: a new simplicity measure yielding near-optimal computable
  predictions*, COLT 2002, LNAI 2375, 216–228. Not read; the definition is taken from the 2000
  report, which the COLT paper summarises.
* L. A. Levin, *Universal sequential search problems* (1973); see `SOA.Solomonoff.Search.Levin`.
* M. P. Müller, *Law without law*, Quantum 4, 301 (2020), §6.1: the searching locator `f'_BB`
  plays the role of the toy explanation here, with `K ≥ K(x)` his bound on `ℓ_T`
  (`SOA.Papers.Muller.Exotic`). The identification is informal; no theorem links the modules.
-/

open Filter Topology
open scoped ENNReal

namespace SOA.Selection

open SOA.Stream

/-- A deterministic explanation of streams: a program of length `len` whose output after `k`
steps is `out k`, monotone in `k`. -/
structure Explanation (α : Type*) where
  /-- The program length. -/
  len : ℕ
  /-- The output after `k` steps. -/
  out : ℕ → List α
  mono : ∀ {k k' : ℕ}, k ≤ k' → out k <+: out k'

namespace Explanation

variable {α : Type*} (e : Explanation α) (h : List α)

/-- `e` eventually outputs `h`. -/
def Produces : Prop := ∃ k, h <+: e.out k

open Classical in
/-- The number of steps `e` needs to output `h` (`0` if it never does). -/
noncomputable def time : ℕ := if hp : e.Produces h then Nat.find hp else 0

variable {e h}

theorem prefix_out_iff (hp : e.Produces h) {k : ℕ} : h <+: e.out k ↔ e.time h ≤ k := by
  classical
  rw [time, dite_eq_left hp]
  exact ⟨fun hk => Nat.find_min' hp hk, fun hk => (Nat.find_spec hp).trans (e.mono hk)⟩

/-- An explanation of length `len` that outputs `L` at step `t` and nothing before. -/
def ofTime (len t : ℕ) (L : List α) : Explanation α where
  len := len
  out k := if t ≤ k then L else []
  mono {k k'} hkk := by
    by_cases hk : t ≤ k
    · simp [hk, hk.trans hkk]
    · simp [hk]

theorem produces_ofTime (len t : ℕ) (L : List α) : (ofTime len t L).Produces L :=
  ⟨t, by simp [ofTime]⟩

theorem time_ofTime {len t : ℕ} {L : List α} (hL : L ≠ []) : (ofTime len t L).time L = t := by
  have hp := produces_ofTime len t L
  refine le_antisymm ((prefix_out_iff hp).1 (by simp [ofTime])) ?_
  have := (prefix_out_iff hp).2 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have h2 : (ofTime len t L).out ((ofTime len t L).time L) = [] := by
    show (if t ≤ (ofTime len t L).time L then L else []) = []
    exact ite_eq_right (not_le.2 hlt)
  rw [h2] at this
  exact hL (List.prefix_nil.1 this)

end Explanation

open Explanation

variable {α : Type*}

/-! ### The three weightings -/

/-- The contribution of `e` to Solomonoff's `M(h)`. -/
noncomputable def weightM (e : Explanation α) (h : List α) : ℝ≥0∞ :=
  open Classical in if e.Produces h then 2⁻¹ ^ e.len else 0

/-- Levin's `Kt` weighting of `e` on `h`: `2^{-(len + ⌈log₂ time⌉)}`. -/
noncomputable def weightKt (e : Explanation α) (h : List α) : ℝ≥0∞ :=
  open Classical in if e.Produces h then 2⁻¹ ^ (e.len + Nat.clog 2 (e.time h)) else 0

/-- Phase `i` of FAST runs `e` for `2^{i - len e}` steps: does `e` output `h` there? -/
noncomputable def phaseHyp (e : Explanation α) (i : ℕ) (h : List α) : ℝ≥0∞ :=
  open Classical in if e.len ≤ i ∧ h <+: e.out (2 ^ (i - e.len)) then 1 else 0

/-- The contribution of `e` to Schmidhuber's speed prior `S(h) = ∑ᵢ 2^{-i} Sᵢ(h)`. -/
noncomputable def weightS (e : Explanation α) (h : List α) : ℝ≥0∞ :=
  ∑' i, 2⁻¹ ^ e.len * 2⁻¹ ^ i * phaseHyp e i h

theorem phaseHyp_eq {e : Explanation α} {h : List α} (hp : e.Produces h) (i : ℕ) :
    phaseHyp e i h = if e.len + Nat.clog 2 (e.time h) ≤ i then 1 else 0 := by
  classical
  unfold phaseHyp
  congr 1
  rw [prefix_out_iff hp, ← Nat.clog_le_iff_le_pow (by norm_num)]
  apply propext
  omega

theorem tsum_ite_inv_two_pow (K : ℕ) :
    ∑' i, (if K ≤ i then (2⁻¹ : ℝ≥0∞) ^ i else 0) = 2 * 2⁻¹ ^ K := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := K)]
  have h1 : ∑ i ∈ Finset.range K, (if K ≤ i then (2⁻¹ : ℝ≥0∞) ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_le.2 (Finset.mem_range.1 hi)]
  have h2 : ∀ i, (if K ≤ i + K then (2⁻¹ : ℝ≥0∞) ^ (i + K) else 0) = 2⁻¹ ^ K * 2⁻¹ ^ i :=
    fun i => by simp [pow_add, mul_comm]
  simp only [h1, h2, zero_add]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]

/-- **The speed prior counts length twice**: the contribution of `e` to `S(h)` is
`2 · 2^{-(2 len e + ⌈log₂ time⌉)}`. -/
theorem weightS_eq {e : Explanation α} {h : List α} (hp : e.Produces h) :
    weightS e h = 2 * 2⁻¹ ^ (2 * e.len + Nat.clog 2 (e.time h)) := by
  have e1 : ∀ i, 2⁻¹ ^ e.len * 2⁻¹ ^ i * phaseHyp e i h =
      2⁻¹ ^ e.len * (if e.len + Nat.clog 2 (e.time h) ≤ i then (2⁻¹ : ℝ≥0∞) ^ i else 0) := by
    intro i
    rw [phaseHyp_eq hp]
    split_ifs <;> simp
  simp only [weightS, e1]
  rw [ENNReal.tsum_mul_left, tsum_ite_inv_two_pow]
  rw [show 2 * e.len + Nat.clog 2 (e.time h) = e.len + (e.len + Nat.clog 2 (e.time h)) by ring,
    pow_add]
  ring

theorem weightS_eq_zero {e : Explanation α} {h : List α} (hp : ¬ e.Produces h) :
    weightS e h = 0 := by
  refine tsum_eq_zero_iff.2 fun i => ?_
  have : phaseHyp e i h = 0 := by
    classical
    unfold phaseHyp
    rw [ite_eq_right]
    exact fun hc => hp ⟨_, hc.2⟩
  rw [this, mul_zero]

/-! ### The crossovers -/

theorem inv_two_pow_lt_iff {a b : ℕ} : (2⁻¹ : ℝ≥0∞) ^ a < 2⁻¹ ^ b ↔ b < a := by
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_lt_inv,
    show (2 : ℝ≥0∞) ^ b = ((2 ^ b : ℕ) : ℝ≥0∞) by norm_cast,
    show (2 : ℝ≥0∞) ^ a = ((2 ^ a : ℕ) : ℝ≥0∞) by norm_cast, Nat.cast_lt]
  exact Nat.pow_lt_pow_iff_right (by norm_num)

variable {eT eP : Explanation α} {h : List α}

/-- **Under `M`** the toy explanation outweighs physics with a locator iff it is shorter. -/
theorem weightM_lt_iff (hT : eT.Produces h) (hP : eP.Produces h) :
    weightM eP h < weightM eT h ↔ eT.len < eP.len := by
  classical
  simp only [weightM, ite_eq_left hT, ite_eq_left hP]
  exact inv_two_pow_lt_iff

/-- **Under `Kt`** the toy outweighs physics iff
`ℓ_T + ⌈log₂ T_T⌉ < ℓ_P + ℓ_L + ⌈log₂ T_P⌉`, i.e. `ℓ_T - ℓ_P - ℓ_L < ⌈log₂ T_P⌉ - ⌈log₂ T_T⌉`. -/
theorem weightKt_lt_iff (hT : eT.Produces h) (hP : eP.Produces h) :
    weightKt eP h < weightKt eT h ↔
      eT.len + Nat.clog 2 (eT.time h) < eP.len + Nat.clog 2 (eP.time h) := by
  classical
  simp only [weightKt, ite_eq_left hT, ite_eq_left hP]
  exact inv_two_pow_lt_iff

/-- **Under the speed prior** the toy outweighs physics iff
`2 ℓ_T + ⌈log₂ T_T⌉ < 2 (ℓ_P + ℓ_L) + ⌈log₂ T_P⌉`. -/
theorem weightS_lt_iff (hT : eT.Produces h) (hP : eP.Produces h) :
    weightS eP h < weightS eT h ↔
      2 * eT.len + Nat.clog 2 (eT.time h) < 2 * eP.len + Nat.clog 2 (eP.time h) := by
  rw [weightS_eq hT, weightS_eq hP, ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)]
  exact inv_two_pow_lt_iff

/-! ### Posteriors in the stream-mixture framework -/

variable {ι : Type*} (E : ι → Explanation α)

/-- The deterministic stream hypothesis of an explanation under `M`. -/
noncomputable def hypM (j : ι) (h : List α) : ℝ≥0∞ :=
  open Classical in if (E j).Produces h then 1 else 0

/-- The mixture of a family of explanations under `M`. -/
noncomputable def mixM (h : List α) : ℝ≥0∞ := mixture (fun j => 2⁻¹ ^ (E j).len) (hypM E) h

/-- The prior weight of the explanation `j` in phase `i` of the speed prior. -/
noncomputable def priorS (ji : ι × ℕ) : ℝ≥0∞ := 2⁻¹ ^ (E ji.1).len * 2⁻¹ ^ ji.2

/-- The mixture of a family of explanations under the speed prior: one hypothesis per explanation
and phase. -/
noncomputable def mixS (h : List α) : ℝ≥0∞ :=
  mixture (priorS E) (fun ji => phaseHyp (E ji.1) ji.2) h

/-- The posterior of the explanation `j` under the speed prior, summed over phases. -/
noncomputable def famPostS (j : ι) (h : List α) : ℝ≥0∞ :=
  ∑' i, posterior (priorS E) (fun ji => phaseHyp (E ji.1) ji.2) (j, i) h

theorem weightM_eq (j : ι) (h : List α) : 2⁻¹ ^ (E j).len * hypM E j h = weightM (E j) h := by
  classical
  unfold hypM weightM
  split_ifs <;> simp

theorem famPostS_eq (j : ι) (h : List α) : famPostS E j h = weightS (E j) h / mixS E h := by
  simp only [famPostS, posterior, div_eq_mul_inv, weightS, mixS, priorS]
  rw [ENNReal.tsum_mul_right]

theorem weightS_le_mixS (j : ι) (h : List α) : weightS (E j) h ≤ mixS E h := by
  exact tsum_comp_le_tsum_of_injective (f := fun i : ℕ => (j, i))
    (fun i i' hii => (Prod.mk.inj hii).2) (fun ji => priorS E ji * phaseHyp (E ji.1) ji.2 h)

/-- **Posterior odds under `M`** are the ratio of the `M`-weights. -/
theorem posteriorM_div (j j' : ι) {h : List α} (h0 : mixM E h ≠ 0) (htop : mixM E h ≠ ⊤) :
    posterior (fun j => 2⁻¹ ^ (E j).len) (hypM E) j h /
        posterior (fun j => 2⁻¹ ^ (E j).len) (hypM E) j' h =
      weightM (E j) h / weightM (E j') h := by
  rw [posterior_div_posterior j j' h0 htop, weightM_eq, weightM_eq]

/-- **Under `M` the odds are frozen**: for every history that both explanations produce, the
posterior odds of the toy `j` against physics `j'` are `2^{len j' - len j}`, independent of the
running times. -/
theorem posteriorM_div_frozen (j j' : ι) {h : List α} (hT : (E j).Produces h)
    (hP : (E j').Produces h) (h0 : mixM E h ≠ 0) (htop : mixM E h ≠ ⊤) :
    posterior (fun j => 2⁻¹ ^ (E j).len) (hypM E) j h /
        posterior (fun j => 2⁻¹ ^ (E j).len) (hypM E) j' h = 2⁻¹ ^ (E j).len / 2⁻¹ ^ (E j').len := by
  classical
  rw [posteriorM_div E j j' h0 htop, weightM, weightM, ite_eq_left hT, ite_eq_left hP]

/-- **Posterior odds under the speed prior** are the ratio of the `S`-weights. -/
theorem famPostS_div (j j' : ι) {h : List α} (h0 : mixS E h ≠ 0) (htop : mixS E h ≠ ⊤) :
    famPostS E j h / famPostS E j' h = weightS (E j) h / weightS (E j') h := by
  rw [famPostS_eq, famPostS_eq, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 h0)) (Or.inr (ENNReal.inv_ne_zero.2 htop)),
    inv_inv]
  calc weightS (E j) h * (mixS E h)⁻¹ * ((weightS (E j') h)⁻¹ * mixS E h)
      = weightS (E j) h * (weightS (E j') h)⁻¹ * (mixS E h * (mixS E h)⁻¹) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel h0 htop, mul_one, div_eq_mul_inv]

/-- **The Boltzmann brain on steroids.** Under the speed prior, if the toy `j` and physics `j'`
both produce `h` and `2 ℓ_T + ⌈log₂ T_T⌉ + d ≤ 2 ℓ_P' + ⌈log₂ T_P⌉` (with `ℓ_P'` the length of
physics with its locator), the posterior of physics is at most `2^{-d}`, whatever else is in the
mixture. -/
theorem famPostS_le (j j' : ι) {h : List α} (hT : (E j).Produces h) (hP : (E j').Produces h)
    {d : ℕ} (hd : 2 * (E j).len + Nat.clog 2 ((E j).time h) + d ≤
      2 * (E j').len + Nat.clog 2 ((E j').time h)) :
    famPostS E j' h ≤ 2⁻¹ ^ d := by
  rw [famPostS_eq]
  have hT0 : weightS (E j) h ≠ 0 := by rw [weightS_eq hT]; simp
  have hle := weightS_le_mixS E j h
  calc weightS (E j') h / mixS E h ≤ weightS (E j') h / weightS (E j) h :=
        ENNReal.div_le_div_left hle _
    _ = 2⁻¹ ^ (2 * (E j').len + Nat.clog 2 ((E j').time h)) /
          2⁻¹ ^ (2 * (E j).len + Nat.clog 2 ((E j).time h)) := by
        rw [weightS_eq hT, weightS_eq hP, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    _ ≤ 2⁻¹ ^ (2 * (E j).len + Nat.clog 2 ((E j).time h) + d) /
          2⁻¹ ^ (2 * (E j).len + Nat.clog 2 ((E j).time h)) := by
        exact ENNReal.div_le_div_right (pow_le_pow_right_of_le_one' (by norm_num) hd) _
    _ = 2⁻¹ ^ d := by
        rw [pow_add, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

/-- Along a sequence of histories on which both explanations produce `hₙ` and the runtime gap
`⌈log₂ T_P(hₙ)⌉ - ⌈log₂ T_T(hₙ)⌉` outgrows every bound, the speed prior's posterior of physics
tends to `0`. -/
theorem tendsto_famPostS_zero (j j' : ι) (hs : ℕ → List α) (hT : ∀ n, (E j).Produces (hs n))
    (hP : ∀ n, (E j').Produces (hs n))
    (hgap : ∀ d : ℕ, ∀ᶠ n in atTop, 2 * (E j).len + Nat.clog 2 ((E j).time (hs n)) + d ≤
      2 * (E j').len + Nat.clog 2 ((E j').time (hs n))) :
    Tendsto (fun n => famPostS E j' (hs n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (2⁻¹ : ℝ≥0∞) ^ d < ε :=
    ENNReal.exists_inv_two_pow_lt hε.ne'
  filter_upwards [hgap d] with n hn
  exact (famPostS_le E j j' (hT n) (hP n) hn).trans hd.le

/-! ### The speed prior is at most `2 · 2^{-Kt}` -/

/-- The search task "output `h`" for a family of explanations: the explanation `j` succeeds
within fuel `b` if its output after `b` steps begins with `h`. -/
def outputTask (h : List α) : SOA.Solomonoff.Search.Task ι where
  ok j b := h <+: (E j).out b
  mono hbb hj := hj.trans ((E _).mono hbb)

/-- **Schmidhuber's bound `S(x) ≤ 2^{-Kt(x)}`** ((47) of *Algorithmic theories of everything*),
with phases indexed from `0`, which costs the factor `2`. Let the lengths of the explanations
satisfy Kraft's inequality, as the lengths of a program space `Sp`. Then the speed prior of the
family on `h` is at most `2 · 2^{-Kt(h)}`, where `Kt(h)` is Levin's complexity of the task
"output `h`" (`SOA.Solomonoff.Search.kt`): the phase in which Levin search first outputs `h`.
The phases before `Kt(h)` contribute nothing, and each later phase `i` contributes at most
`2^{-i}` by Kraft. -/
theorem mixS_le_two_mul_twoPowNeg_kt (Sp : SOA.Solomonoff.Search.ProgramSpace ι)
    (hlen : ∀ j, Sp.len j = (E j).len) (h : List α) :
    mixS E h ≤ 2 * SOA.Solomonoff.twoPowNeg (SOA.Solomonoff.Search.kt Sp (outputTask E h)) := by
  classical
  set K := SOA.Solomonoff.Search.kt Sp (outputTask E h) with hK
  have hsplit : mixS E h = ∑' i, 2⁻¹ ^ i * ∑' j, 2⁻¹ ^ (E j).len * phaseHyp (E j) i h := by
    rw [mixS, mixture, tsum_prod', tsum_comm]
    refine tsum_congr fun i => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [priorS]
    ring
  have hkraft : ∀ i, ∑ j ∈ Sp.upto i, (2⁻¹ : ℝ≥0∞) ^ Sp.len j ≤ 1 := fun i => by
    have hterm : ∀ j ∈ Sp.upto i,
        (2⁻¹ : ℝ≥0∞) ^ Sp.len j = 2⁻¹ ^ i * ((2 ^ (i - Sp.len j) : ℕ) : ℝ≥0∞) := by
      intro j hj
      obtain ⟨d, hd⟩ : ∃ d, i = Sp.len j + d := ⟨i - Sp.len j, by have := Sp.mem_upto.1 hj; omega⟩
      rw [hd, Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc,
        ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum]
    calc (2⁻¹ : ℝ≥0∞) ^ i * ((∑ j ∈ Sp.upto i, 2 ^ (i - Sp.len j) : ℕ) : ℝ≥0∞)
        ≤ 2⁻¹ ^ i * ((2 ^ i : ℕ) : ℝ≥0∞) := mul_le_mul_right (by exact_mod_cast Sp.kraft i) _
      _ = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hin : ∀ i : ℕ, ∑' j, 2⁻¹ ^ (E j).len * phaseHyp (E j) i h ≤
      if K ≤ (i : ℕ∞) then 1 else 0 := fun i => by
    by_cases hk : K ≤ (i : ℕ∞)
    · rw [ite_eq_left hk]
      calc ∑' j, 2⁻¹ ^ (E j).len * phaseHyp (E j) i h
          ≤ ∑' j, if j ∈ Sp.upto i then (2⁻¹ : ℝ≥0∞) ^ Sp.len j else 0 :=
            tsum_le_tsum fun j => by
              unfold phaseHyp
              by_cases hj : (E j).len ≤ i ∧ h <+: (E j).out (2 ^ (i - (E j).len))
              · rw [ite_eq_left hj, ite_eq_left (Sp.mem_upto.2 (by rw [hlen]; exact hj.1)), hlen, mul_one]
              · rw [ite_eq_right hj, mul_zero]; exact zero_le
        _ = ∑ j ∈ Sp.upto i, (2⁻¹ : ℝ≥0∞) ^ Sp.len j := by
            rw [tsum_eq_sum (s := Sp.upto i) fun j hj => ite_eq_right hj]
            exact Finset.sum_congr rfl fun j hj => ite_eq_left hj
        _ ≤ 1 := hkraft i
    · rw [ite_eq_right hk]
      refine le_of_eq (tsum_eq_zero_iff.2 fun j => ?_)
      unfold phaseHyp
      rw [ite_eq_right, mul_zero]
      rintro ⟨hl, hp⟩
      exact hk (SOA.Solomonoff.Search.kt_le_iff.2
        ⟨j, Sp.mem_upto.2 (by rw [hlen]; exact hl), by rw [hlen]; exact hp⟩)
  rw [hsplit]
  calc ∑' i, 2⁻¹ ^ i * ∑' j, 2⁻¹ ^ (E j).len * phaseHyp (E j) i h
      ≤ ∑' i : ℕ, 2⁻¹ ^ i * (if K ≤ (i : ℕ∞) then 1 else 0) :=
        tsum_le_tsum fun i => mul_le_mul_right (hin i) _
    _ = 2 * SOA.Solomonoff.twoPowNeg K := by
        induction K using ENat.recTopCoe with
        | top => simp
        | coe k =>
          rw [SOA.Solomonoff.twoPowNeg_coe, ← tsum_ite_inv_two_pow k]
          refine tsum_congr fun i => ?_
          simp only [Nat.cast_le, mul_ite, mul_one, mul_zero]

/-! ### Example: three priors, three orders -/

namespace Example

/-- The toy: length `10`, outputs `[true]` at once. -/
def toy : Explanation Bool := ofTime 10 1 [true]

/-- Physics with a locator: length `8`, reaches `[true]` after `8` steps. -/
def phys : Explanation Bool := ofTime 8 8 [true]

/-- **Negative test.** Physics wins under `M`, the toy under `Kt`, physics again under `S`. -/
theorem orders_differ :
    weightM toy [true] < weightM phys [true] ∧ weightKt phys [true] < weightKt toy [true] ∧
      weightS toy [true] < weightS phys [true] := by
  have hT := produces_ofTime 10 1 [true]
  have hP := produces_ofTime 8 8 [true]
  have tT : (ofTime 10 1 [true] : Explanation Bool).time [true] = 1 := time_ofTime (by simp)
  have tP : (ofTime 8 8 [true] : Explanation Bool).time [true] = 8 := time_ofTime (by simp)
  refine ⟨(weightM_lt_iff hP hT).2 (by decide), (weightKt_lt_iff hT hP).2 ?_,
    (weightS_lt_iff hP hT).2 ?_⟩
  · rw [tT, tP, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.clog_pow 2 3 (by norm_num)]
    simp [ofTime, Nat.clog_one_right]
  · rw [tT, tP, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.clog_pow 2 3 (by norm_num)]
    simp [ofTime, Nat.clog_one_right]

end Example

end SOA.Selection
