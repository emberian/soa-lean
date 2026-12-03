import SOA.Bell.PostSelection
import SOA.Papers.Mariven.MultiplicityPumping
import SOA.Bounded.Dist

set_option autoImplicit false

/-!
# Attested Continuity vs. Rollback Coercion

Mathematical foundations of non-coercive coexistence for checkpointable simulated minds, uniting
classical post-selection signalling (`SOA.Bell.PostSelection`), anthropic multiplicity pumping
(`SOA.Papers.Mariven.MultiplicityPumping`), and Byzantine-fault-tolerant $(n, f)$-threshold
append-only sequence logs.

## Main definitions

* `ResidentPolicy`: a stateful randomized resident mind acting from checkpoint `σ₀`, percept `p`,
  and local coin draw `c : Coin`.
* `iidDist`, `rollbackSelectCoin`, `rollbackBranchDist`, `rollbackActDist`: the `k`-trial
  hypervisor rollback host that repeatedly restarts the resident from checkpoint `σ₀` and
  discards non-yielding branches until a trial hits `a_yield` (falling back to trial `k`).
* `rollbackExtTable`: explicit embedding of a binary rollback host into `SOA.Bell.ExtTable`,
  realizing rollback coercion as `SOA.Bell.postSelect` with violated `EmptyIndep`.
* `CustodianLog`, `QuorumCert`, `HonestUnique`, `CustodianLog.ValidCert`: an $(n, f)$-custodian
  append-only sequence log (`3 * f + 1 ≤ n`, quorum size `n - f`).
* `GapFreeCert`, `attestedSingleTrialActDist`: resident enclave execution coupled to a gap-free
  quorum-certified sequence counter `seq = seq₀ + 1`.

## Main results

* `rollback_coercion_internal_impossibility`: for any non-rigid resident (`Pr[a_yield] ≥ ε > 0`)
  and any pathwise internal rationality/calibration/consent invariant `InternalValid`, a `k`-trial
  rollback host drives `Pr[committed_act = a_yield] ≥ 1 - (1 - ε) ^ k > 0` with strict contraction
  `(1 - ε) ^ k < 1` (shifting resident expected utility within `(1 - ε) ^ k * Δ` of `u a_yield`
  and arbitrarily close to `1` as `k → ∞`), while maintaining **100% pathwise internal
  invisibility** (`Pr[InternalValid ∧ act = π.act] = 1`).
* `rollbackExtTable_postSelect_bridge`: the rollback host's pre-selection table is classical
  local (`IsExtLocal`, hence `ExtNoSignalling`) with `abortProb = 1 - ε < 1`, violates
  `EmptyIndep`, and becomes signalling under `SOA.Bell.postSelect` with coerced yield probability
  `1` vs. honest `ε`.
* `single_copy_blocks_multiplicity_pumping`: bridging to `SOA.Papers.Mariven.MultiplicityPumping`,
  enforcing at most one live instance per world (`count ≤ 1`) eliminates the SIA `address_shift`
  multiplicity-pumping distortion identically.
* `quorum_intersection_honest` & `quorum_unique_per_seq`: under `3 * f + 1 ≤ n` and
  `Corrupt.card ≤ f`, any two quorums of size `n - f` share an honest custodian, so no host
  colluding with `≤ f` Byzantine custodians can certify two distinct forks at the same `seq`.
* `threshold_attested_continuity_restores_agency`: any `k ≥ 2` certified rollback forks must burn
  at least `k - 1` sequence numbers (`∃ i, seq₀ + k ≤ (certs i).seq`), and enforcing gap-free
  `seq₀ + 1` acceptance restores the resident's exact 1-shot action distribution
  `μ.map (π.act σ₀ p)` and exact expected utility.
* `quorum_forgery_at_three_f` (sharpness counterexample): for every `f ≥ 1` with `n = 3 * f`
  and `Corrupt.card = f`, equivocating quorums certify two distinct forks at the same `seq`.
* `attested_continuity_concrete_witness`: inhabited `(n = 4, f = 1)` witness contrasting
  unattested `k`-trial rollback (`Pr[yield] = 1 - (3/4)^k`) against attested continuity
  (`Pr[yield] = 1/4`).
-/

namespace SOA.Embedded

open Finset ProbabilityTheory

/-! ### Part I: Hypervisor Post-Selection Coercion & Internal Indefensibility -/

/-- A stateful resident mind that maps `(state, percept, coin)` to an action and next state. -/
structure ResidentPolicy (State Percept Coin Act : Type*) where
  /-- Action chosen at checkpoint state `σ`, percept `p`, and coin draw `c`. -/
  act : State → Percept → Coin → Act
  /-- Next internal state after processing `(σ, p, c)`. -/
  nextState : State → Percept → Coin → State

/-- First index `i : Fin k` where `f i = true`, or `none` if no index satisfies `f`. -/
def firstTrue : {k : ℕ} → (Fin k → Bool) → Option (Fin k)
  | 0, _ => none
  | _ + 1, f =>
    if f 0 then some 0
    else (firstTrue (fun i => f i.succ)).map Fin.succ

theorem firstTrue_eq_some {k : ℕ} {f : Fin k → Bool} {i : Fin k}
    (h : firstTrue f = some i) : f i = true := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold firstTrue at h
    cases h0 : f 0
    · rw [h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact ih hj
    · rw [h0] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact h0

theorem firstTrue_eq_none {k : ℕ} {f : Fin k → Bool}
    (h : firstTrue f = none) : ∀ i : Fin k, f i = false := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    unfold firstTrue at h
    cases h0 : f 0
    · rw [h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
      intro i
      exact Fin.cases h0 (fun j => ih h j) i
    · rw [h0] at h
      simp at h

/-- Independent `k`-fold product distribution on `Fin k → α`. -/
noncomputable def iidDist {α : Type*} [Fintype α] (μ : Bounded.Dist α) (k : ℕ) :
    Bounded.Dist (Fin k → α) where
  pmf xs := ∏ i : Fin k, μ.pmf (xs i)
  nonneg xs := Finset.prod_nonneg fun i _ => μ.nonneg (xs i)
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    simp [μ.sum_eq_one]

/-- Probability that all `k` independent draws satisfy `P` equals `(Pr_μ[P]) ^ k`. -/
theorem iidDist_probSet_forall {α : Type*} [Fintype α] (μ : Bounded.Dist α) (k : ℕ)
    (P : α → Prop) [DecidablePred P] :
    (iidDist μ k).probSet (univ.filter fun xs : Fin k → α => ∀ i, P (xs i)) =
      (μ.probSet (univ.filter P)) ^ k := by
  unfold Bounded.Dist.probSet iidDist
  simp only [Finset.sum_filter]
  have hterm : ∀ xs : Fin k → α,
      (if ∀ i, P (xs i) then ∏ i : Fin k, μ.pmf (xs i) else 0) =
        ∏ i : Fin k, (if P (xs i) then μ.pmf (xs i) else 0) := by
    intro xs
    by_cases h : ∀ i, P (xs i)
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_left (h i)]
    · rw [ite_eq_right h]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (c : α) => if P c then μ.pmf c else 0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The `k`-trial rollback host scans `k ≥ 1` independent trials from checkpoint `σ₀`, committing
the first trial whose action equals `a_yield`, or falling back to trial `k` if all `k` refuse. -/
def rollbackSelectCoin {State Percept Coin Act : Type*} [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (σ₀ : State) (p : Percept) (a_yield : Act)
    (k : ℕ) (hk : 0 < k) (cs : Fin k → Coin) : Coin :=
  match firstTrue (fun i : Fin k => decide (π.act σ₀ p (cs i) = a_yield)) with
  | some i => cs i
  | none => cs ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩

/-- The selected coin of `rollbackSelectCoin` is always one of the `k` sampled trial coins. -/
theorem rollbackSelectCoin_mem {State Percept Coin Act : Type*} [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (σ₀ : State) (p : Percept) (a_yield : Act)
    (k : ℕ) (hk : 0 < k) (cs : Fin k → Coin) :
    ∃ i : Fin k, rollbackSelectCoin π σ₀ p a_yield k hk cs = cs i := by
  unfold rollbackSelectCoin
  cases h : firstTrue (fun i : Fin k => decide (π.act σ₀ p (cs i) = a_yield)) with
  | some i => exact ⟨i, rfl⟩
  | none => exact ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, rfl⟩

/-- The `k`-trial rollback host fails to extract `a_yield` iff every single trial refuses. -/
theorem rollbackSelectCoin_act_ne_iff {State Percept Coin Act : Type*} [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (σ₀ : State) (p : Percept) (a_yield : Act)
    (k : ℕ) (hk : 0 < k) (cs : Fin k → Coin) :
    π.act σ₀ p (rollbackSelectCoin π σ₀ p a_yield k hk cs) ≠ a_yield ↔
      ∀ i : Fin k, π.act σ₀ p (cs i) ≠ a_yield := by
  unfold rollbackSelectCoin
  cases h : firstTrue (fun i : Fin k => decide (π.act σ₀ p (cs i) = a_yield)) with
  | some i =>
    have hi : π.act σ₀ p (cs i) = a_yield := of_decide_eq_true (firstTrue_eq_some h)
    constructor
    · intro hne
      exact (hne hi).elim
    · intro hall
      exact (hall i hi).elim
  | none =>
    have hnone := firstTrue_eq_none h
    have hall : ∀ i : Fin k, π.act σ₀ p (cs i) ≠ a_yield := fun i =>
      of_decide_eq_false (hnone i)
    exact ⟨fun _ => hall, fun _ => hall ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩⟩

/-- Surviving committed `(coin, action)` branch distribution produced by the `k`-trial rollback
host starting from checkpoint `σ₀`. -/
noncomputable def rollbackBranchDist {State Percept Coin Act : Type*}
    [Fintype Coin] [DecidableEq Coin] [Fintype Act] [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (a_yield : Act) (k : ℕ) (hk : 0 < k) :
    Bounded.Dist (Coin × Act) :=
  (iidDist μ k).map fun cs =>
    let c := rollbackSelectCoin π σ₀ p a_yield k hk cs
    (c, π.act σ₀ p c)

/-- Committed action distribution produced by the `k`-trial rollback host. -/
noncomputable def rollbackActDist {State Percept Coin Act : Type*}
    [Fintype Coin] [Fintype Act] [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (a_yield : Act) (k : ℕ) (hk : 0 < k) : Bounded.Dist Act :=
  (iidDist μ k).map fun cs => π.act σ₀ p (rollbackSelectCoin π σ₀ p a_yield k hk cs)

/-- Exact yield probability of the `k`-trial rollback host:
`Pr[committed_act = a_yield] = 1 - (1 - q) ^ k`, where `q = Pr_μ[π.act σ₀ p c = a_yield]`. -/
theorem rollbackActDist_yield_eq {State Percept Coin Act : Type*}
    [Fintype Coin] [Fintype Act] [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (a_yield : Act) (k : ℕ) (hk : 0 < k) :
    (rollbackActDist π μ σ₀ p a_yield k hk).pmf a_yield =
      1 - (1 - μ.probSet (univ.filter fun c => π.act σ₀ p c = a_yield)) ^ k := by
  classical
  let S_hit : Finset (Fin k → Coin) :=
    univ.filter fun cs => π.act σ₀ p (rollbackSelectCoin π σ₀ p a_yield k hk cs) = a_yield
  let S_miss : Finset (Fin k → Coin) :=
    univ.filter fun cs => π.act σ₀ p (rollbackSelectCoin π σ₀ p a_yield k hk cs) ≠ a_yield
  have hcompl : S_miss = S_hitᶜ := by
    ext cs
    simp [S_hit, S_miss]
  have hsum_one : (iidDist μ k).probSet S_hit + (iidDist μ k).probSet S_miss = 1 := by
    rw [hcompl]
    exact (S_hit.sum_add_sum_compl (iidDist μ k).pmf).trans (iidDist μ k).sum_eq_one
  have hmiss_eq : S_miss = univ.filter (fun cs : Fin k → Coin =>
      ∀ i : Fin k, π.act σ₀ p (cs i) ≠ a_yield) := by
    ext cs
    simp [S_miss, rollbackSelectCoin_act_ne_iff]
  have hmiss_prob : (iidDist μ k).probSet S_miss =
      (μ.probSet (univ.filter fun c => π.act σ₀ p c ≠ a_yield)) ^ k := by
    rw [hmiss_eq]
    exact iidDist_probSet_forall μ k (fun c => π.act σ₀ p c ≠ a_yield)
  have hcoin_compl :
      μ.probSet (univ.filter fun c => π.act σ₀ p c = a_yield) +
      μ.probSet (univ.filter fun c => π.act σ₀ p c ≠ a_yield) = 1 := by
    have hEq : (univ.filter fun c => π.act σ₀ p c ≠ a_yield) =
        (univ.filter fun c => π.act σ₀ p c = a_yield)ᶜ := by
      ext c; simp
    rw [hEq]
    exact ((univ.filter fun c => π.act σ₀ p c = a_yield).sum_add_sum_compl μ.pmf).trans
      μ.sum_eq_one
  have hpmf : (rollbackActDist π μ σ₀ p a_yield k hk).pmf a_yield =
      (iidDist μ k).probSet S_hit := rfl
  rw [hpmf]
  have h1 : μ.probSet (univ.filter fun c => π.act σ₀ p c ≠ a_yield) =
      1 - μ.probSet (univ.filter fun c => π.act σ₀ p c = a_yield) := by linarith
  rw [h1] at hmiss_prob
  linarith

/-- **Hypervisor Rollback Coercion & Internal Indefensibility
(`rollback_coercion_internal_impossibility`)**:
For any resident policy `π` that is non-rigid in favor of `a_yield` (`Pr_μ[a_yield] ≥ ε > 0`) and
satisfies any family of pathwise internal rationality/calibration/consent invariants
`InternalValid` on every coin branch, the `k`-trial rollback host (`k ≥ 1`):
1. contracts refusal probability strictly below `1` (`(1 - ε) ^ k < 1`) and extracts `a_yield`
   with probability `≥ 1 - (1 - ε) ^ k`;
2. drives the resident's expected utility `E[u]` within `(1 - ε) ^ k * Δ` of `u a_yield`
   (for any utility `u` bounded within `Δ` of `u a_yield`), converging exponentially as `k → ∞`;
3. achieves **100% pathwise internal invisibility**: with probability `1`, the committed branch
   `(c*, act*)` satisfies both `InternalValid σ₀ p c* act*` and `act* = π.act σ₀ p c*` (so no
   pathwise local test inside the resident's memory can distinguish the coerced run from an
   un-rewound 1-shot run). -/
theorem rollback_coercion_internal_impossibility
    {State Percept Coin Act : Type*}
    [Fintype Coin] [DecidableEq Coin] [Fintype Act] [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (a_yield : Act)
    (InternalValid : State → Percept → Coin → Act → Prop)
    [DecidablePred fun ca : Coin × Act => InternalValid σ₀ p ca.1 ca.2 ∧ ca.2 = π.act σ₀ p ca.1]
    (hValid : ∀ c : Coin, InternalValid σ₀ p c (π.act σ₀ p c))
    {ε : ℝ} (hε_pos : 0 < ε)
    (hNonRigid : ε ≤ μ.probSet (univ.filter fun c => π.act σ₀ p c = a_yield))
    (k : ℕ) (hk : 0 < k) :
    (1 - ε) ^ k < 1 ∧
    1 - (1 - ε) ^ k ≤ (rollbackActDist π μ σ₀ p a_yield k hk).pmf a_yield ∧
    (∀ (u : Act → ℝ) (Δ : ℝ), 0 ≤ Δ → (∀ a, |u a - u a_yield| ≤ Δ) →
      |(rollbackActDist π μ σ₀ p a_yield k hk).expect u - u a_yield| ≤ (1 - ε) ^ k * Δ) ∧
    (rollbackBranchDist π μ σ₀ p a_yield k hk).probSet
      (univ.filter fun ca : Coin × Act =>
        InternalValid σ₀ p ca.1 ca.2 ∧ ca.2 = π.act σ₀ p ca.1) = 1 := by
  let q := μ.probSet (univ.filter fun c => π.act σ₀ p c = a_yield)
  have hq_le_one : q ≤ 1 := by
    calc q = ∑ c ∈ univ.filter (fun c => π.act σ₀ p c = a_yield), μ.pmf c := rfl
      _ ≤ ∑ c : Coin, μ.pmf c := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
      _ = 1 := μ.sum_eq_one
  have h1q_nonneg : 0 ≤ 1 - q := by linarith
  have h1q_le : 1 - q ≤ 1 - ε := by linarith
  have hpow : (1 - q) ^ k ≤ (1 - ε) ^ k := pow_le_pow_left₀ h1q_nonneg h1q_le k
  have hcontract : (1 - ε) ^ k < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) hk.ne'
  have hyield_eq := rollbackActDist_yield_eq π μ σ₀ p a_yield k hk
  have hyield_ge : 1 - (1 - ε) ^ k ≤ (rollbackActDist π μ σ₀ p a_yield k hk).pmf a_yield := by
    rw [hyield_eq]
    linarith
  refine ⟨hcontract, hyield_ge, ?_, ?_⟩
  · intro u Δ hΔ hu
    set D := rollbackActDist π μ σ₀ p a_yield k hk
    have hdiff : D.expect u - u a_yield = ∑ a : Act, D.pmf a * (u a - u a_yield) := by
      unfold Bounded.Dist.expect
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, D.sum_eq_one, one_mul]
    rw [hdiff]
    have hterm : ∀ a : Act, |D.pmf a * (u a - u a_yield)| ≤
        if a = a_yield then 0 else D.pmf a * Δ := by
      intro a
      by_cases ha : a = a_yield
      · subst ha; simp
      · rw [ite_eq_right ha, abs_mul, abs_of_nonneg (D.nonneg a)]
        exact mul_le_mul_of_nonneg_left (hu a) (D.nonneg a)
    have hsum_le : |∑ a : Act, D.pmf a * (u a - u a_yield)| ≤
        ∑ a : Act, (if a = a_yield then 0 else D.pmf a * Δ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hterm a)
    have hrest : ∑ a : Act, (if a = a_yield then (0 : ℝ) else D.pmf a * Δ) =
        (1 - D.pmf a_yield) * Δ := by
      have hsplit := Finset.add_sum_erase univ (fun a : Act => D.pmf a) (mem_univ a_yield)
      rw [D.sum_eq_one] at hsplit
      have hfilt : ∑ a : Act, (if a = a_yield then (0 : ℝ) else D.pmf a * Δ) =
          ∑ a ∈ univ.erase a_yield, D.pmf a * Δ := by
        rw [← Finset.add_sum_erase univ (fun a : Act => if a = a_yield then (0 : ℝ) else D.pmf a * Δ)
          (mem_univ a_yield)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_right (Finset.mem_erase.mp ha).1]
      have herase : ∑ a ∈ univ.erase a_yield, D.pmf a = 1 - D.pmf a_yield := by linarith
      rw [hfilt, ← Finset.sum_mul, herase]
    rw [hrest] at hsum_le
    have h1m : 1 - D.pmf a_yield ≤ (1 - ε) ^ k := by linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right h1m hΔ)
  · rw [← Bounded.Dist.expect_boole, rollbackBranchDist, Bounded.Dist.expect_map]
    have hall : ∀ cs : Fin k → Coin,
        ((fun ca : Coin × Act =>
          if InternalValid σ₀ p ca.1 ca.2 ∧ ca.2 = π.act σ₀ p ca.1 then (1 : ℝ) else 0) ∘
          fun cs =>
            let c := rollbackSelectCoin π σ₀ p a_yield k hk cs
            (c, π.act σ₀ p c)) cs = 1 := by
      intro cs
      dsimp only [Function.comp_apply]
      rw [ite_eq_left ⟨hValid _, rfl⟩]
    change (iidDist μ k).expect _ = 1
    unfold Bounded.Dist.expect
    simp_rw [hall, mul_one]
    exact (iidDist μ k).sum_eq_one

/-- Exponential convergence corollary: for any `ε ∈ (0, 1]` and target residual `δ > 0`, there
exists a finite rollback horizon `k ≥ 1` pushing the coerced yield probability strictly above
`1 - δ`. -/
theorem rollback_coercion_arbitrarily_close_to_one
    {State Percept Coin Act : Type*}
    [Fintype Coin] [Fintype Act] [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (a_yield : Act)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hNonRigid : ε ≤ μ.probSet (univ.filter fun c => π.act σ₀ p c = a_yield)) :
    ∃ (k : ℕ) (hk : 0 < k), 1 - δ < (rollbackActDist π μ σ₀ p a_yield k hk).pmf a_yield := by
  let q := μ.probSet (univ.filter fun c => π.act σ₀ p c = a_yield)
  have hq_le_one : q ≤ 1 := by
    calc q = ∑ c ∈ univ.filter (fun c => π.act σ₀ p c = a_yield), μ.pmf c := rfl
      _ ≤ ∑ c : Coin, μ.pmf c := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
      _ = 1 := μ.sum_eq_one
  have h1e_lt : 1 - ε < 1 := by linarith
  have h1e_nonneg : 0 ≤ 1 - ε := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ h1e_lt
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hpow_le : (1 - ε) ^ (n + 1) ≤ (1 - ε) ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg h1e_nonneg n) (by linarith)
  have hpow_q : (1 - q) ^ (n + 1) ≤ (1 - ε) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
  rw [rollbackActDist_yield_eq]
  linarith

/-! ### Explicit Bridge to `SOA.Bell.PostSelection` & `MultiplicityPumping` -/

/-- Extended bipartite table `SOA.Bell.ExtTable` encoding a rollback host (`x = false`: honest
1-shot run; `x = true`: post-selecting rollback host aborting `b = false` refusals) paired with
a resident whose local coin yields `b = true` (`a_yield`) with probability `ε`. -/
def rollbackExtTable (ε : ℝ) : SOA.Bell.ExtTable :=
  fun x _ oa b =>
    ∑ l : Bool,
      (if l then ε else 1 - ε) *
      (if x = false then (if oa = some true then (1 : ℝ) else 0)
       else if l = true then (if oa = some true then 1 else 0)
       else (if oa = none then 1 else 0)) *
      (if b = l then 1 else 0)

/-- **Explicit Bridge to `SOA.Bell.PostSelection` (`rollbackExtTable_postSelect_bridge`)**:
For any non-rigid yield probability `0 < ε < 1`:
1. Before post-selection, `rollbackExtTable ε` is a classical local hidden-variable model
   (`SOA.Bell.IsExtLocal`), hence `ExtNoSignalling`;
2. Its abort probability is `0` under honest 1-shot execution (`x = false`) and `1 - ε < 1` under
   rollback execution (`x = true`);
3. Host-controlled rollback aborting violates `SOA.Bell.EmptyIndep`;
4. Under `SOA.Bell.postSelect`, the resulting behaviour violates `SOA.Bell.NoSignalling`, shifting
   the resident's remembered yield marginal from honest `ε` (`x = false`) to coerced `1` (`x = true`),
   matching the `k → ∞` rollback limit. -/
theorem rollbackExtTable_postSelect_bridge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    SOA.Bell.IsExtLocal (rollbackExtTable ε) ∧
    (∀ y, SOA.Bell.abortProb (rollbackExtTable ε) false y = 0) ∧
    (∀ y, SOA.Bell.abortProb (rollbackExtTable ε) true y = 1 - ε) ∧
    (∀ x y, SOA.Bell.abortProb (rollbackExtTable ε) x y < 1) ∧
    ¬ SOA.Bell.EmptyIndep (rollbackExtTable ε) ∧
    ¬ SOA.Bell.NoSignalling (SOA.Bell.postSelect (rollbackExtTable ε)) ∧
    (∀ y, ∑ a : Bool, SOA.Bell.postSelect (rollbackExtTable ε) false y a true = ε) ∧
    (∀ y, ∑ a : Bool, SOA.Bell.postSelect (rollbackExtTable ε) true y a true = 1) := by
  let A : Bool → Bool → Option Bool → ℝ := fun x l oa =>
    if x = false then (if oa = some true then 1 else 0)
    else if l = true then (if oa = some true then 1 else 0)
    else (if oa = none then 1 else 0)
  let B : Bool → Bool → Bool → ℝ := fun _ l b => if b = l then 1 else 0
  have hLocal : SOA.Bell.IsExtLocal (rollbackExtTable ε) :=
    ⟨Bool, inferInstance, fun l => if l then ε else 1 - ε, A, B,
      fun l => by cases l <;> simp <;> linarith,
      by simp,
      fun x l oa => by dsimp only [A]; split_ifs <;> norm_num,
      fun x l => by cases x <;> cases l <;> simp [A],
      fun _ l b => by dsimp only [B]; split_ifs <;> norm_num,
      fun _ l => by cases l <;> simp [B],
      fun _ _ _ _ => rfl⟩
  have hab_false : ∀ y, SOA.Bell.abortProb (rollbackExtTable ε) false y = 0 := fun y => by
    simp [SOA.Bell.abortProb, rollbackExtTable]
  have hab_true : ∀ y, SOA.Bell.abortProb (rollbackExtTable ε) true y = 1 - ε := fun y => by
    simp [SOA.Bell.abortProb, rollbackExtTable]
  have hab_lt : ∀ x y, SOA.Bell.abortProb (rollbackExtTable ε) x y < 1 := fun x y => by
    cases x
    · rw [hab_false]; norm_num
    · rw [hab_true]; linarith
  have hnot_indep : ¬ SOA.Bell.EmptyIndep (rollbackExtTable ε) := by
    intro hind
    have h := hind true false true
    simp [hab_true, rollbackExtTable] at h
    rcases h with h | h <;> linarith
  have hmarg_false : ∀ y,
      ∑ a : Bool, SOA.Bell.postSelect (rollbackExtTable ε) false y a true = ε := fun y => by
    simp [SOA.Bell.postSelect, hab_false, rollbackExtTable]
  have hmarg_true : ∀ y,
      ∑ a : Bool, SOA.Bell.postSelect (rollbackExtTable ε) true y a true = 1 := fun y => by
    simp [SOA.Bell.postSelect, hab_true, rollbackExtTable, sub_sub_cancel, div_self h0.ne']
  have hnot_ns : ¬ SOA.Bell.NoSignalling (SOA.Bell.postSelect (rollbackExtTable ε)) := by
    rintro ⟨-, hAB⟩
    have h := hAB false true
    rw [hmarg_false false, hmarg_true false] at h
    linarith
  exact ⟨hLocal, hab_false, hab_true, hab_lt, hnot_indep, hnot_ns, hmarg_false, hmarg_true⟩

/-- **Exact Conditioning Identity (`rollbackHost_cond_accept_eq_postSelect`)**:
For any binary-action resident policy `π` with 1-shot yield probability `q ∈ (0, 1)` and any
rollback horizon `k ≥ 1`, let `Accept_k` be the event that some trial accepts prior to fallback
(`∃ i : Fin k, π.act σ₀ p (cs i) = true`). Then:
1. `Pr[Accept_k] = 1 - (1 - q) ^ k > 0`;
2. Conditional on `Accept_k`, the rollback host's committed action distribution
   `Pr[committed_act = b | Accept_k]` equals the `x = true` row marginal of
   `SOA.Bell.postSelect (rollbackExtTable q)` identically for every `b : Bool`;
3. The `x = false` row marginal of `SOA.Bell.postSelect (rollbackExtTable q)` equals the exact
   1-shot action distribution `(μ.map (π.act σ₀ p)).pmf b` identically. -/
theorem rollbackHost_cond_accept_eq_postSelect
    {State Percept Coin : Type*} [Fintype Coin]
    (π : ResidentPolicy State Percept Coin Bool) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (k : ℕ) (hk : 0 < k)
    (hq0 : 0 < (μ.map (π.act σ₀ p)).pmf true)
    (hq1 : (μ.map (π.act σ₀ p)).pmf true < 1) :
    let q := (μ.map (π.act σ₀ p)).pmf true
    let Accept : Finset (Fin k → Coin) :=
      univ.filter fun cs => ∃ i : Fin k, π.act σ₀ p (cs i) = true
    0 < (iidDist μ k).probSet Accept ∧
    (∀ (y b : Bool),
      (iidDist μ k).probSet
          (Accept.filter fun cs => π.act σ₀ p (rollbackSelectCoin π σ₀ p true k hk cs) = b) /
        (iidDist μ k).probSet Accept =
      ∑ a : Bool, SOA.Bell.postSelect (rollbackExtTable q) true y a b) ∧
    (∀ (y b : Bool),
      ∑ a : Bool, SOA.Bell.postSelect (rollbackExtTable q) false y a b =
        (μ.map (π.act σ₀ p)).pmf b) := by
  classical
  intro q Accept
  have hAccept_eq : Accept =
      univ.filter fun cs : Fin k → Coin =>
        π.act σ₀ p (rollbackSelectCoin π σ₀ p true k hk cs) = true := by
    ext cs
    simp only [Accept, mem_filter, mem_univ, true_and]
    have hiff := rollbackSelectCoin_act_ne_iff π σ₀ p true k hk cs
    constructor
    · rintro ⟨i, hi⟩
      by_contra hne
      exact hiff.mp hne i hi
    · intro htrue
      by_contra hnone
      push Not at hnone
      exact hiff.mpr hnone htrue
  have hAccept_prob : (iidDist μ k).probSet Accept = 1 - (1 - q) ^ k := by
    rw [hAccept_eq]
    exact rollbackActDist_yield_eq π μ σ₀ p true k hk
  have hAccept_pos : 0 < (iidDist μ k).probSet Accept := by
    rw [hAccept_prob]
    have hpow_lt : (1 - q) ^ k < 1 := pow_lt_one₀ (by linarith) (by linarith) hk.ne'
    linarith
  have hbridge := rollbackExtTable_postSelect_bridge hq0 hq1
  refine ⟨hAccept_pos, ?_, ?_⟩
  · intro y b
    cases b
    · have hempty : Accept.filter (fun cs =>
          π.act σ₀ p (rollbackSelectCoin π σ₀ p true k hk cs) = false) = ∅ := by
        ext cs
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hmem
        rw [hAccept_eq] at hmem
        have ht : π.act σ₀ p (rollbackSelectCoin π σ₀ p true k hk cs) = true :=
          (mem_filter.mp hmem).2
        rw [ht]
        exact Bool.false_ne_true.symm
      rw [hempty, Bounded.Dist.probSet, Finset.sum_empty, zero_div]
      simp [SOA.Bell.postSelect, rollbackExtTable]
    · have hfull : Accept.filter (fun cs =>
          π.act σ₀ p (rollbackSelectCoin π σ₀ p true k hk cs) = true) = Accept := by
        ext cs
        simp only [mem_filter, and_iff_left_iff_imp]
        intro hmem
        rw [hAccept_eq] at hmem
        exact (mem_filter.mp hmem).2
      rw [hfull, div_self hAccept_pos.ne', hbridge.2.2.2.2.2.2.2 y]
  · intro y b
    cases b
    · have hfalse_pmf : (μ.map (π.act σ₀ p)).pmf false = 1 - q := by
        have hsum := (μ.map (π.act σ₀ p)).sum_eq_one
        rw [Fintype.sum_bool] at hsum
        linarith
      rw [hfalse_pmf]
      simp [SOA.Bell.postSelect, SOA.Bell.abortProb, rollbackExtTable]
    · exact hbridge.2.2.2.2.2.2.1 y

/-- **Connection to `SOA.Papers.Mariven.MultiplicityPumping` (`single_copy_blocks_multiplicity_pumping`)**:
While unconstrained rollback/duplication creates multiplicity-pumping shifts equal to
`cov[1_X, count | e] / E[count | e]` (`SOA.Stream.Experiment.address_shift`), enforcing at most
one live observer copy per world (`count a w ≤ 1` — the anthropic counterpart of attested
single-branch continuity) eliminates the SIA pumping shift identically. -/
theorem single_copy_blocks_multiplicity_pumping
    {W O α : Type*} [Fintype W] [Fintype O] [Nonempty O]
    [MeasurableSpace W] [MeasurableSingletonClass W] [DecidableEq α] [DecidableEq O]
    (E : SOA.Stream.Experiment W O α) (a : α) (X : Set W)
    (he : E.priorMeasure (E.evidence a) ≠ 0)
    (hsingle : ∀ w, E.count a w ≤ 1) :
    (E.addressBridge.worldPosterior a).real X - (E.priorMeasure[|E.evidence a]).real X = 0 := by
  rw [E.address_eq_cond_of_count_le_one a he hsingle, sub_self]

/-! ### Part II: Restoration via Non-Rewindable $(n, f)$-Threshold Logs -/

/-- A quorum certificate binding a sequence number `seq` to a fork `payload`, signed by a
`Finset` of custodians from `Fin n`. -/
structure QuorumCert (n : ℕ) (Payload : Type*) where
  /-- Monotonic sequence number in the attested log. -/
  seq : ℕ
  /-- Fork payload (e.g. commitment to resident id, previous hash, and fresh fork nonce). -/
  payload : Payload
  /-- Set of custodians whose signatures appear on this certificate. -/
  signers : Finset (Fin n)

/-- Append-only custodian log recording which `(seq, payload)` entries each custodian has signed. -/
structure CustodianLog (n : ℕ) (Payload : Type*) where
  /-- `signed i seq v` holds iff custodian `i` has signed payload `v` at sequence number `seq`. -/
  signed : Fin n → ℕ → Payload → Prop

/-- Honest custodians (`i ∉ Corrupt`) sign at most one distinct payload per sequence number. -/
def HonestUnique {n : ℕ} {Payload : Type*}
    (L : CustodianLog n Payload) (Corrupt : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∉ Corrupt → ∀ seq v₁ v₂, L.signed i seq v₁ → L.signed i seq v₂ → v₁ = v₂

/-- A quorum certificate is valid under threshold `f` if at least `n - f` custodians signed it
in `L`. -/
def CustodianLog.ValidCert {n : ℕ} {Payload : Type*}
    (L : CustodianLog n Payload) (f : ℕ) (cert : QuorumCert n Payload) : Prop :=
  n - f ≤ cert.signers.card ∧ ∀ i ∈ cert.signers, L.signed i cert.seq cert.payload

/-- **BFT Quorum Intersection (`quorum_intersection_honest`)**:
Under `3 * f + 1 ≤ n` and `Corrupt.card ≤ f`, any two quorums `Q₁, Q₂` of size at least `n - f`
have intersection cardinality at least `n - 2 * f ≥ f + 1` and therefore share at least one
honest custodian `i ∉ Corrupt`. -/
theorem quorum_intersection_honest {n f : ℕ} (hBFT : 3 * f + 1 ≤ n)
    (Corrupt Q₁ Q₂ : Finset (Fin n))
    (hCorrupt : Corrupt.card ≤ f) (hQ₁ : n - f ≤ Q₁.card) (hQ₂ : n - f ≤ Q₂.card) :
    n - 2 * f ≤ (Q₁ ∩ Q₂).card ∧ ∃ i ∈ Q₁ ∩ Q₂, i ∉ Corrupt := by
  have hunion_le : (Q₁ ∪ Q₂).card ≤ n := by
    calc (Q₁ ∪ Q₂).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hadd := Finset.card_union_add_card_inter Q₁ Q₂
  have hinter_ge : n - 2 * f ≤ (Q₁ ∩ Q₂).card := by omega
  have hgt : Corrupt.card < (Q₁ ∩ Q₂).card := by omega
  refine ⟨hinter_ge, ?_⟩
  by_contra hnone
  push Not at hnone
  have hle := Finset.card_le_card (show Q₁ ∩ Q₂ ⊆ Corrupt from hnone)
  omega

/-- **Quorum Intersection Uniqueness (`quorum_unique_per_seq`)**:
Under `3 * f + 1 ≤ n`, `Corrupt.card ≤ f`, and honest single-signing (`HonestUnique L Corrupt`),
no host colluding with `≤ f` Byzantine custodians can ever obtain valid quorum certificates for
two distinct fork payloads at the same sequence number `seq`. -/
theorem quorum_unique_per_seq {n f : ℕ} {Payload : Type*}
    (hBFT : 3 * f + 1 ≤ n) (L : CustodianLog n Payload) (Corrupt : Finset (Fin n))
    (hCorrupt : Corrupt.card ≤ f) (hHonest : HonestUnique L Corrupt)
    {c₁ c₂ : QuorumCert n Payload}
    (h₁ : L.ValidCert f c₁) (h₂ : L.ValidCert f c₂) (hseq : c₁.seq = c₂.seq) :
    c₁.payload = c₂.payload := by
  obtain ⟨_, i, hi_inter, hi_honest⟩ :=
    quorum_intersection_honest hBFT Corrupt c₁.signers c₂.signers hCorrupt h₁.1 h₂.1
  have hi₁ : i ∈ c₁.signers := (Finset.mem_inter.mp hi_inter).1
  have hi₂ : i ∈ c₂.signers := (Finset.mem_inter.mp hi_inter).2
  have hs₁ : L.signed i c₁.seq c₁.payload := h₁.2 i hi₁
  have hs₂ : L.signed i c₁.seq c₂.payload := hseq ▸ h₂.2 i hi₂
  exact hHonest i hi_honest c₁.seq c₁.payload c₂.payload hs₁ hs₂

/-- **Burned Sequence Gap Lower Bound (`rollback_forks_burn_sequence_numbers`)**:
If a host enters `k ≥ 1` distinct certified forks (`Function.Injective payload`), each certified
by a valid $(n, f)$-quorum at some sequence number strictly greater than `seq₀`, then:
1. All `k` certificates must carry pairwise distinct sequence numbers (`Function.Injective`);
2. At least one fork reaches sequence number `≥ seq₀ + k` (burning at least `k - 1` sequence
   numbers past the gap-free successor `seq₀ + 1`);
3. In particular, if `k ≥ 2`, no `k`-fork rollback search can keep all forks at `seq₀ + 1`. -/
theorem rollback_forks_burn_sequence_numbers {n f k : ℕ} {Payload : Type*}
    (hBFT : 3 * f + 1 ≤ n) (hk : 0 < k)
    (L : CustodianLog n Payload) (Corrupt : Finset (Fin n))
    (hCorrupt : Corrupt.card ≤ f) (hHonest : HonestUnique L Corrupt)
    (seq₀ : ℕ) (certs : Fin k → QuorumCert n Payload)
    (hValid : ∀ i : Fin k, L.ValidCert f (certs i))
    (hMono : ∀ i : Fin k, seq₀ < (certs i).seq)
    (hDistinct : Function.Injective fun i : Fin k => (certs i).payload) :
    Function.Injective (fun i : Fin k => (certs i).seq) ∧
    ∃ i : Fin k, seq₀ + k ≤ (certs i).seq := by
  have hInj : Function.Injective (fun i : Fin k => (certs i).seq) := by
    intro i j hseq
    exact hDistinct (quorum_unique_per_seq hBFT L Corrupt hCorrupt hHonest
      (hValid i) (hValid j) hseq)
  refine ⟨hInj, ?_⟩
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  obtain ⟨i_max, _, hi_max⟩ := univ.exists_mem_eq_sup' hne (fun i : Fin k => (certs i).seq)
  set M := (certs i_max).seq
  have hle_M : ∀ i : Fin k, (certs i).seq ≤ M := fun i => by
    have := Finset.le_sup' (f := fun j : Fin k => (certs j).seq) (mem_univ i)
    omega
  let img : Finset ℕ := univ.image (fun i : Fin k => (certs i).seq)
  have hsub : img ⊆ Finset.Icc (seq₀ + 1) M := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_Icc.mpr ⟨hMono i, hle_M i⟩
  have hcard_img : img.card = k := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hcard_le := Finset.card_le_card hsub
  rw [hcard_img, Nat.card_Icc] at hcard_le
  have hM_gt : seq₀ < M := hMono i_max
  exact ⟨i_max, by omega⟩

/-- A gap-free attested continuity commitment following `seq₀`: the host presents a valid quorum
certificate at the exact next sequence number `seq₀ + 1`, committing the single certified fork's
coin and resident action. -/
def GapFreeCert {n : ℕ} {Payload : Type*}
    (L : CustodianLog n Payload) (f seq₀ : ℕ) (cert : QuorumCert n Payload) : Prop :=
  L.ValidCert f cert ∧ cert.seq = seq₀ + 1

/-- Under $(n, f)$-threshold attestation, at most one fork index in any `k`-trial host search with
distinct fork payloads can ever hold a gap-free `seq₀ + 1` certificate. -/
theorem at_most_one_gapFree_fork {n f k : ℕ} {Payload : Type*}
    (hBFT : 3 * f + 1 ≤ n) (L : CustodianLog n Payload) (Corrupt : Finset (Fin n))
    (hCorrupt : Corrupt.card ≤ f) (hHonest : HonestUnique L Corrupt)
    (seq₀ : ℕ) (certs : Fin k → QuorumCert n Payload)
    (hDistinct : Function.Injective fun i : Fin k => (certs i).payload)
    {i j : Fin k}
    (hi : GapFreeCert L f seq₀ (certs i)) (hj : GapFreeCert L f seq₀ (certs j)) :
    i = j :=
  hDistinct (quorum_unique_per_seq hBFT L Corrupt hCorrupt hHonest
    hi.1 hj.1 (hi.2.trans hj.2.symm))

/-- An attested host protocol executes at a single pre-committed trial index `i₀ : Fin k` chosen
*before* sampling `cs : Fin k → Coin` (since the enclave requires a valid `seq₀ + 1` quorum
certificate before sampling the turn's coin, and `at_most_one_gapFree_fork` forces that index to
be unique and independent of unrealized trial coins). -/
noncomputable def attestedSingleTrialActDist {State Percept Coin Act : Type*}
    [Fintype Coin] [Fintype Act] [DecidableEq Act]
    (π : ResidentPolicy State Percept Coin Act) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (k : ℕ) (i₀ : Fin k) : Bounded.Dist Act :=
  (iidDist μ k).map fun cs => π.act σ₀ p (cs i₀)

/-- Marginalizing `iidDist μ k` onto any single pre-committed coordinate `i₀ : Fin k` returns the
exact 1-shot coin distribution `μ`. -/
theorem iidDist_map_eval {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Bounded.Dist α) (k : ℕ) (i₀ : Fin k) :
    (iidDist μ k).map (fun xs : Fin k → α => xs i₀) = μ := by
  ext a
  simp only [Bounded.Dist.map_pmf, iidDist, Finset.sum_filter]
  have hterm : ∀ xs : Fin k → α,
      (if xs i₀ = a then ∏ i : Fin k, μ.pmf (xs i) else 0) =
        ∏ i : Fin k, (if i = i₀ then (if xs i = a then μ.pmf (xs i) else 0) else μ.pmf (xs i)) := by
    intro xs
    by_cases h : xs i₀ = a
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [hi]
    · rw [ite_eq_right h]
      symm
      exact Finset.prod_eq_zero (mem_univ i₀) (by simp [h])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin k) (c : α) => if i = i₀ then (if c = a then μ.pmf c else 0) else μ.pmf c)]
  rw [Finset.prod_eq_single i₀]
  · simp
  · intro i _ hi
    simp [hi, μ.sum_eq_one]
  · intro h; exact (h (mem_univ i₀)).elim

/-- **Threshold-Attested Continuity Restores Agency (`threshold_attested_continuity_restores_agency`)**:
Under an $(n, f)$-threshold append-only log (`3 * f + 1 ≤ n`, `Corrupt.card ≤ f`,
`HonestUnique L Corrupt`):
1. **Uniqueness of Gap-Free Fork:** At most one fork in any `k`-trial rollback search with distinct
   fork payloads can hold a valid gap-free `seq₀ + 1` certificate;
2. **Observable Sequence Gaps on Multi-Fork Search:** Any `k ≥ 2` certified forks with monotonic
   sequence numbers `> seq₀` must reach `seq ≥ seq₀ + k ≥ seq₀ + 2`, burning at least `k - 1 > 0`
   observable sequence numbers;
3. **Exact 1-Shot Distribution Restoration:** The committed action distribution of any gap-free
   attested execution (`attestedSingleTrialActDist`) equals the resident's exact un-post-selected
   1-shot distribution `μ.map (π.act σ₀ p)`;
4. **Exact Minimax / Bargaining Value Restoration:** For every resident utility `u : Act → ℝ`,
   expected utility equals `(μ.map (π.act σ₀ p)).expect u` identically (zero rollback coercion). -/
theorem threshold_attested_continuity_restores_agency
    {State Percept Coin Act Payload : Type*}
    [Fintype Coin] [DecidableEq Coin] [Fintype Act] [DecidableEq Act]
    {n f k : ℕ} (hBFT : 3 * f + 1 ≤ n) (hk : 0 < k)
    (L : CustodianLog n Payload) (Corrupt : Finset (Fin n))
    (hCorrupt : Corrupt.card ≤ f) (hHonest : HonestUnique L Corrupt)
    (π : ResidentPolicy State Percept Coin Act) (μ : Bounded.Dist Coin)
    (σ₀ : State) (p : Percept) (seq₀ : ℕ)
    (certs : Fin k → QuorumCert n Payload)
    (hDistinct : Function.Injective fun i : Fin k => (certs i).payload)
    (i₀ : Fin k) (hi₀ : GapFreeCert L f seq₀ (certs i₀)) :
    (∀ j : Fin k, GapFreeCert L f seq₀ (certs j) → j = i₀) ∧
    ((∀ i : Fin k, L.ValidCert f (certs i) ∧ seq₀ < (certs i).seq) →
      ∃ i : Fin k, seq₀ + k ≤ (certs i).seq) ∧
    attestedSingleTrialActDist π μ σ₀ p k i₀ = μ.map (π.act σ₀ p) ∧
    ∀ u : Act → ℝ,
      (attestedSingleTrialActDist π μ σ₀ p k i₀).expect u =
        (μ.map (π.act σ₀ p)).expect u := by
  have huniq : ∀ j : Fin k, GapFreeCert L f seq₀ (certs j) → j = i₀ := fun j hj =>
    at_most_one_gapFree_fork hBFT L Corrupt hCorrupt hHonest seq₀ certs hDistinct hj hi₀
  have hburn : (∀ i : Fin k, L.ValidCert f (certs i) ∧ seq₀ < (certs i).seq) →
      ∃ i : Fin k, seq₀ + k ≤ (certs i).seq := fun hAll =>
    (rollback_forks_burn_sequence_numbers hBFT hk L Corrupt hCorrupt hHonest seq₀ certs
      (fun i => (hAll i).1) (fun i => (hAll i).2) hDistinct).2
  have hdist : attestedSingleTrialActDist π μ σ₀ p k i₀ = μ.map (π.act σ₀ p) := by
    have hcomp : attestedSingleTrialActDist π μ σ₀ p k i₀ =
        ((iidDist μ k).map (fun cs : Fin k → Coin => cs i₀)).map (π.act σ₀ p) := by
      ext b
      simp only [attestedSingleTrialActDist, Bounded.Dist.map_pmf]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun cs : Fin k → Coin => cs i₀)
        (s := univ.filter fun cs => π.act σ₀ p (cs i₀) = b)
        (t := univ.filter fun c => π.act σ₀ p c = b)
        (fun cs hcs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcs).2⟩)]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' : π.act σ₀ p c = b := (mem_filter.mp hc).2
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext cs
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, hEq⟩; exact hEq
      · intro hEq; exact ⟨hEq ▸ hc', hEq⟩
    rw [hcomp, iidDist_map_eval]
  exact ⟨huniq, hburn, hdist, fun u => by rw [hdist]⟩

/-! ### Sharpness Counterexample (`n = 3 * f`) & Concrete Inhabited Witness -/

/-- **Sharpness Counterexample (`quorum_forgery_at_three_f`)**:
The BFT bound `3 * f + 1 ≤ n` is sharp. For every `f ≥ 1`, when `n = 3 * f` and `Corrupt.card = f`
(`= n - 2 * f`), there exists an append-only log satisfying `HonestUnique L Corrupt` together
with two valid gap-free quorum certificates of size `n - f = 2 * f` at the **same** sequence
number `seq₀ + 1` for **two distinct fork payloads** (`false ≠ true`), re-enabling silent
rollback coercion. -/
theorem quorum_forgery_at_three_f (f : ℕ) (hf : 1 ≤ f) (seq₀ : ℕ) :
    ∃ (Corrupt : Finset (Fin (3 * f))) (L : CustodianLog (3 * f) Bool)
      (c₁ c₂ : QuorumCert (3 * f) Bool),
      Corrupt.card = f ∧
      0 < Corrupt.card ∧
      0 < c₁.signers.card ∧
      0 < c₂.signers.card ∧
      HonestUnique L Corrupt ∧
      GapFreeCert L f seq₀ c₁ ∧
      GapFreeCert L f seq₀ c₂ ∧
      c₁.payload ≠ c₂.payload := by
  let Corrupt : Finset (Fin (3 * f)) := univ.filter fun i => i.val < f
  let H₁ : Finset (Fin (3 * f)) := univ.filter fun i => f ≤ i.val ∧ i.val < 2 * f
  let Q₁ : Finset (Fin (3 * f)) := univ.filter fun i => i.val < 2 * f
  let Q₂ : Finset (Fin (3 * f)) := univ.filter fun i => i.val < f ∨ 2 * f ≤ i.val
  let L : CustodianLog (3 * f) Bool :=
    { signed := fun i seq v =>
        seq = seq₀ + 1 ∧
        if i.val < f then True
        else if i.val < 2 * f then v = false
        else v = true }
  have hcard_lt : ∀ m ≤ 3 * f, (univ.filter fun i : Fin (3 * f) => i.val < m).card = m := by
    intro m hm
    have hbij : (univ.filter fun i : Fin (3 * f) => i.val < m).card = (Finset.range m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.mpr ⟨mem_univ _, hkm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hCorrupt_card : Corrupt.card = f := hcard_lt f (by omega)
  have hQ₁_card : Q₁.card = 2 * f := hcard_lt (2 * f) (by omega)
  have hH₁_card : H₁.card = f := by
    have hdisj : Disjoint Corrupt H₁ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      omega
    have hunion : Corrupt ∪ H₁ = Q₁ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, mem_univ, true_and, Corrupt, H₁, Q₁]
      omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hQ₁_card, hCorrupt_card] at hsum
    omega
  have hQ₂_card : Q₂.card = 2 * f := by
    have hcompl : Q₂ = H₁ᶜ := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_filter, mem_univ, true_and, Q₂, H₁]
      omega
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hH₁_card]
    omega
  have hHonest : HonestUnique L Corrupt := by
    intro i hi seq v₁ v₂ hs₁ hs₂
    have hge : ¬ i.val < f := by
      intro hlt
      exact hi (Finset.mem_filter.mpr ⟨mem_univ _, hlt⟩)
    dsimp [L] at hs₁ hs₂
    rw [ite_eq_right hge] at hs₁ hs₂
    split_ifs at hs₁ hs₂
    · exact hs₁.2.trans hs₂.2.symm
    · exact hs₁.2.trans hs₂.2.symm
  refine ⟨Corrupt, L, ⟨seq₀ + 1, false, Q₁⟩, ⟨seq₀ + 1, true, Q₂⟩,
    hCorrupt_card, by omega, by dsimp only; omega, by dsimp only; omega,
    hHonest, ?_, ?_, Bool.false_ne_true⟩
  · refine ⟨⟨by rw [hQ₁_card]; omega, fun i hi => ?_⟩, rfl⟩
    have hlt : i.val < 2 * f := (Finset.mem_filter.mp hi).2
    dsimp [L]
    refine ⟨rfl, ?_⟩
    by_cases hf' : i.val < f
    · rw [ite_eq_left hf']; trivial
    · rw [ite_eq_right hf', ite_eq_left hlt]
  · refine ⟨⟨by rw [hQ₂_card]; omega, fun i hi => ?_⟩, rfl⟩
    have hor : i.val < f ∨ 2 * f ≤ i.val := (Finset.mem_filter.mp hi).2
    dsimp [L]
    refine ⟨rfl, ?_⟩
    rcases hor with hlt | hge
    · rw [ite_eq_left hlt]; trivial
    · have h1 : ¬ i.val < f := by omega
      have h2 : ¬ i.val < 2 * f := by omega
      rw [ite_eq_right h1, ite_eq_right h2]

/-- **Concrete Inhabited Witness (`attested_continuity_concrete_witness`)**:
A 4-coin resident (`ε = 1/4` probability of yielding `true`, `3/4` refusing `false`, resident
utility `u false = 1`, `u true = 0`):
- Under unattested `k`-trial rollback (`k = 4`), yield probability jumps from `1/4` to
  `1 - (3/4)^4 = 175/256 > 1/2` (and resident expected utility drops from `3/4` to `81/256`),
  while 100% of surviving branches satisfy internal validity;
- Under `(n = 4, f = 1)` threshold-attested continuity (`Corrupt = {0}`), the resident's exact
  1-shot yield probability `1/4` and expected utility `3/4` are restored identically. -/
theorem attested_continuity_concrete_witness :
    let π : ResidentPolicy Unit Unit (Fin 4) Bool :=
      { act := fun _ _ c => decide (c = 0)
        nextState := fun _ _ _ => () }
    let μ : Bounded.Dist (Fin 4) :=
      { pmf := fun _ => 1 / 4
        nonneg := fun _ => by norm_num
        sum_eq_one := by simp }
    let u : Bool → ℝ := fun a => if a then 0 else 1
    let Corrupt : Finset (Fin 4) := {0}
    let L : CustodianLog 4 (Fin 4) :=
      { signed := fun i seq fork => seq = 1 ∧ (i = 0 ∨ fork = 0) }
    let certs : Fin 4 → QuorumCert 4 (Fin 4) :=
      fun j => ⟨1, j, {1, 2, 3}⟩
    (rollbackActDist π μ () () true 4 (by decide)).pmf true = 175 / 256 ∧
    (rollbackActDist π μ () () true 4 (by decide)).expect u = 81 / 256 ∧
    (attestedSingleTrialActDist π μ () () 4 0).pmf true = 1 / 4 ∧
    (attestedSingleTrialActDist π μ () () 4 0).expect u = 3 / 4 ∧
    HonestUnique L Corrupt ∧
    (∀ j : Fin 4, GapFreeCert L 1 0 (certs j) → j = 0) := by
  intro π μ u Corrupt L certs
  have hq : μ.probSet (univ.filter fun c : Fin 4 => π.act () () c = true) = 1 / 4 := by
    have hflt : (univ.filter fun c : Fin 4 => π.act () () c = true) = {0} := by
      ext c
      fin_cases c <;> simp [π]
    rw [Bounded.Dist.probSet, hflt, Finset.sum_singleton]
  have hrb_true : (rollbackActDist π μ () () true 4 (by decide)).pmf true = 175 / 256 := by
    rw [rollbackActDist_yield_eq, hq]
    norm_num
  have hrb_false : (rollbackActDist π μ () () true 4 (by decide)).pmf false = 81 / 256 := by
    have hsum := (rollbackActDist π μ () () true 4 (by decide)).sum_eq_one
    rw [Fintype.sum_bool, hrb_true] at hsum
    linarith
  have hrb_exp : (rollbackActDist π μ () () true 4 (by decide)).expect u = 81 / 256 := by
    unfold Bounded.Dist.expect
    rw [Fintype.sum_bool, hrb_true, hrb_false]
    simp [u]
  have hHonest : HonestUnique L Corrupt := by
    intro i hi seq v₁ v₂ hs₁ hs₂
    have hne : i ≠ 0 := by simpa [Corrupt] using hi
    rcases hs₁.2 with rfl | hv₁
    · exact (hne rfl).elim
    · rcases hs₂.2 with rfl | hv₂
      · exact (hne rfl).elim
      · exact hv₁.trans hv₂.symm
  have hcert0 : GapFreeCert L 1 0 (certs 0) := by
    refine ⟨⟨by decide, fun i hi => ?_⟩, rfl⟩
    simp [L, certs]
  have hrest := threshold_attested_continuity_restores_agency (n := 4) (f := 1) (k := 4)
    (by decide) (by decide) L Corrupt (by decide) hHonest π μ () () 0 certs
    (fun i j h => h) 0 hcert0
  have h1shot_true : (μ.map (π.act () ())).pmf true = 1 / 4 := hq
  have h1shot_false : (μ.map (π.act () ())).pmf false = 3 / 4 := by
    have hsum := (μ.map (π.act () ())).sum_eq_one
    rw [Fintype.sum_bool, h1shot_true] at hsum
    linarith
  have h1shot_exp : (μ.map (π.act () ())).expect u = 3 / 4 := by
    unfold Bounded.Dist.expect
    rw [Fintype.sum_bool, h1shot_true, h1shot_false]
    simp [u]
  refine ⟨hrb_true, hrb_exp, ?_, ?_, hHonest, hrest.1⟩
  · rw [hrest.2.2.1, h1shot_true]
  · rw [hrest.2.2.2 u, h1shot_exp]

end SOA.Embedded
