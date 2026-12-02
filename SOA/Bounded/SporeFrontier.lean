import SOA.Solomonoff.Search.CodeSpace
import SOA.Bounded.Dist
import SOA.Selection.SpeedPrior
import SOA.Solomonoff.Prefix.DescriptionCount
import SOA.Solomonoff.Search.Levin
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Spore-First CEGIS Search, Attractor Basins, Physics Takeover, and Latching Consequencers

This module connects universal prefix complexity (`SOA.Solomonoff`), Polish code spaces and
`PrefixMachine.toProgramSpace` (`SOA.Solomonoff.Search.CodeSpace`), resource-bounded Levin search
(`SOA.Solomonoff.Search.Levin`), speed-prior anthropic selection (`SOA.Selection.SpeedPrior`),
finite distributions and mutual information (`SOA.Bounded.Dist`), and coarse-grained Markovian
latching dynamics:

1. **Attractor Basins (`basinMass`)**:
   Under a coarse-graining projection `proj : α → β` onto convergent world-model attractors
   ("spores" `w : β`), pooled semimeasure weight `basinMass V proj w` forms a discrete semimeasure
   (`∑' w, basinMass V proj w ≤ 1`), dominates sums over distinct basin trajectories, strictly
   dominates any single trajectory `2^{-KP(x)}` once the basin has multiplicity `≥ 2`, and inherits
   Gács's program-multiplicity lower bounds (`PrefixMachine.SimUniversal.le_progCount`).
2. **Two-Stage Spore-First CEGIS Search (`cegisSearch`)**:
   Real partial-recursive two-stage Levin search (`cegisSearch_partrec`, `cegisSearch_sound`)
   decouples compressed world-model discovery (`vSpore`, fuel `T_spore`) from local parameter
   compatibility verification (`vCompat`, fuel `T_verify`). The two Levin bounds add
   (`cegis_cost_lt_add`). Length and evolution-time lower bounds on every successful forward
   candidate give a product lower bound (`path_locked_searchCost_ge`). On the explicit doubling
   family, `cegis_exponential_separation` bounds local cost above by a polynomial and forward
   cost below by an exponential on the same paired input.
3. **Real `Code.evaln` Stream Explanations & Asymptotic Physics Takeover**:
   `ofPartrecCode` constructs genuine `Nat.Partrec.Code.evaln`-backed monotone `Selection.Explanation`s
   (replacing `Explanation.ofTime`), and `physics_takeover_kt` / `physics_takeover_speedPrior`
   prove that as observation stream length grows, a constant-size polynomial-time physical law
   overtakes any mock lookup generator whose description length outgrows `O(log n)` under both
   `weightKt` and Schmidhuber's `SpeedPrior` (`famPostS → 0`).
4. **Latching Consequencers (`Consequencer`)**:
   Formalizes coarse-grained metastable macro-states `proj : State → Latch` (`|Latch| < |State|`)
   on finite Markov chains with per-step persistence `≥ 1 - ε`, proving `(1 - ε)^k` multi-step
   retention (`consequencer_retention_pow`), total-variation predictive separation `≥ 2(1 - ε)^k - 1`
   (`consequencer_tv_separation`), and Pinsker mutual-information retention
   `I(B_0 ; B_k) ≥ (2 / log 2) ((1 - ε)^k - 1 / |Latch|)^2` (`consequencer_mutualInfo_ge`), with
   concrete 4-state/2-latch non-vacuity and `ε = 1/2` zero-information sharpness witnesses.
-/

namespace SOA.Bounded

open Finset Filter Topology Encodable Denumerable
open scoped ENNReal
open Nat.Partrec (Code)
open SOA.Solomonoff SOA.Solomonoff.Search SOA.Selection

/-! ### 1. Attractor Basins (`basinMass`) & Multiplicity Dominance -/

section Basins

variable {α β : Type} [Primcodable α]

open Classical in
/-- **Attractor basin semimeasure mass (`basinMass`)**: total prefix-free prior mass of all
programs `q` whose output `x ∈ V.run q` coarse-grains into world-model attractor `w = proj x`. -/
noncomputable def basinMass (V : PrefixMachine α) (proj : α → β) (w : β) : ℝ≥0∞ :=
  ∑' x, if proj x = w then V.progWeight x else 0

/-- Coarse graining preserves the total mass. -/
theorem tsum_basinMass (V : PrefixMachine α) (proj : α → β) :
    ∑' w, basinMass V proj w = ∑' x, V.progWeight x := by
  classical
  unfold basinMass
  rw [tsum_comm]
  simp

theorem tsum_basinMass_le_one (V : PrefixMachine α) (proj : α → β) :
    ∑' w : β, basinMass V proj w ≤ 1 := (tsum_basinMass V proj).le.trans V.tsum_progWeight_le_one

theorem progWeight_le_basinMass (V : PrefixMachine α) (proj : α → β) (x : α) :
    V.progWeight x ≤ basinMass V proj (proj x) := by
  classical
  unfold basinMass
  simpa using le_tsum (fun y => if proj y = proj x then V.progWeight y else 0) x

theorem twoPowNeg_KP_le_basinMass (V : PrefixMachine α) (proj : α → β) (x : α) :
    twoPowNeg (V.KP x) ≤ basinMass V proj (proj x) :=
  (V.twoPowNeg_KP_le_progWeight x).trans (progWeight_le_basinMass V proj x)

/-- A finite collection of distinct outputs in the same basin contributes at least
the sum of their shortest-description weights. -/
theorem sum_twoPowNeg_KP_le_basinMass (V : PrefixMachine α) (proj : α → β)
    (w : β) (S : Finset α) (hS : ∀ x ∈ S, proj x = w) :
    ∑ x ∈ S, twoPowNeg (V.KP x) ≤ basinMass V proj w := by
  classical
  unfold basinMass
  refine le_trans (Finset.sum_le_sum fun x hx => ?_) (sum_le_tsum S)
  rw [ite_eq_left (hS x hx)]
  exact V.twoPowNeg_KP_le_progWeight x

/-- **Strict Multiplicity Dominance**: whenever two distinct realizable micro-trajectories `x₁ ≠ x₂`
map into the same spore basin `w`, the basin's semimeasure mass strictly exceeds the single
shortest-program weight `2^{-KP(x₁)}`. -/
theorem basinMass_strict_dominates_single (V : PrefixMachine α) (proj : α → β) {w : β}
    {x₁ x₂ : α} (hne : x₁ ≠ x₂) (h₁ : proj x₁ = w) (h₂ : proj x₂ = w)
    (hKP₁ : V.KP x₁ ≠ ⊤) (hKP₂ : V.KP x₂ ≠ ⊤) :
    twoPowNeg (V.KP x₁) < basinMass V proj w := by
  classical
  have hsum := sum_twoPowNeg_KP_le_basinMass V proj w {x₁, x₂} (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact h₁
    · rw [Finset.mem_singleton.1 hx']; exact h₂)
  rw [Finset.sum_pair hne] at hsum
  refine lt_of_lt_of_le ?_ hsum
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.1 hKP₁
  obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.1 hKP₂
  rw [← hk₁, ← hk₂, twoPowNeg_coe, twoPowNeg_coe]
  have hpos₂ : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k₂ :=
    ENNReal.pow_pos (by simp) k₂
  have hfin₁ : (2⁻¹ : ℝ≥0∞) ^ k₁ ≠ ⊤ :=
    ENNReal.pow_ne_top (by simp)
  exact ENNReal.lt_add_right hfin₁ hpos₂.ne'

/-- Connection to Gács's program statistics (`DescriptionCount.lean`): every length-`n` slice of
programs for `x` contributes `progCount V x n * 2^{-n}` into `basinMass V proj (proj x)`. -/
theorem progCount_mul_le_basinMass (V : PrefixMachine α) (proj : α → β) (x : α) (n : ℕ) :
    V.progCount x n * (2⁻¹ : ℝ≥0∞) ^ n ≤ basinMass V proj (proj x) := by
  classical
  refine le_trans ?_ (progWeight_le_basinMass V proj x)
  rw [PrefixMachine.progWeight, PrefixMachine.progCount, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun q => ?_
  by_cases h : q.length = n ∧ x ∈ V.run q
  · rw [ite_eq_left h, one_mul, ← h.1, ite_eq_left h.2]
  · rw [ite_eq_right h, zero_mul]; exact zero_le

/-- **Non-vacuity for `basinMass`**: on `univPrefix Bool` collapsed to `Unit`, the pooled basin
strictly dominates `twoPowNeg ((univPrefix Bool).KP false)`. -/
theorem basinMass_univPrefix_bool_strict :
    twoPowNeg ((univPrefix Bool).KP false) <
      basinMass (univPrefix Bool) (fun _ : Bool => ()) () := by
  have hopt : (univPrefix Bool).Optimal := simUniversal_univPrefix.optimal
  exact basinMass_strict_dominates_single (univPrefix Bool) (fun _ => ())
    Bool.false_ne_true rfl rfl (hopt.KP_lt_top false).ne (hopt.KP_lt_top true).ne

end Basins

/-! ### 2. Two-Stage Levin Bounds, Historical Path-Locking, and the Doubling Example -/

/-- **Two-stage Spore-First CEGIS Search** over `Nat.Partrec.Code`:
Stage 1 runs `levinSearch vSpore z` to synthesize a verified compressed world-model ("spore") `w`;
Stage 2 runs `levinSearch vCompat (Nat.pair z w)` to synthesize a locally compatible `θ`. -/
def cegisSearch (vSpore vCompat : Code) (z : ℕ) : Part (ℕ × ℕ) :=
  (levinSearch vSpore z).bind fun w =>
    (levinSearch vCompat (Nat.pair z w)).map fun θ => (w, θ)

/-- `cegisSearch` is a genuine partial recursive algorithm (`Partrec`). -/
theorem cegisSearch_partrec :
    Partrec fun p : (Code × Code) × ℕ => cegisSearch p.1.1 p.1.2 p.2 := by
  unfold cegisSearch
  have hStage1 : Partrec fun p : (Code × Code) × ℕ => levinSearch p.1.1 p.2 :=
    levinSearch_partrec.comp (g := fun p : (Code × Code) × ℕ => p.1.1) (by computable_tac)
      Computable.snd
  have hStage2 : Partrec fun pw : ((Code × Code) × ℕ) × ℕ =>
      (levinSearch pw.1.1.2 (Nat.pair pw.1.2 pw.2)).map fun θ => (pw.2, θ) := by
    have hls : Partrec fun pw : ((Code × Code) × ℕ) × ℕ =>
        levinSearch pw.1.1.2 (Nat.pair pw.1.2 pw.2) :=
      levinSearch_partrec.comp
        (g := fun pw : ((Code × Code) × ℕ) × ℕ => pw.1.1.2) (by computable_tac)
        (h := fun pw : ((Code × Code) × ℕ) × ℕ => Nat.pair pw.1.2 pw.2) (by computable_tac)
    exact hls.map (g := fun (pw : ((Code × Code) × ℕ) × ℕ) (θ : ℕ) => (pw.2, θ))
      (by computable_tac)
  exact hStage1.bind hStage2.to₂

/-- **Soundness of `cegisSearch`**: every pair `(w, θ)` returned by `cegisSearch` passes both the
Stage-1 spore verifier `vSpore` and the Stage-2 local compatibility verifier `vCompat`. -/
theorem cegisSearch_sound {vSpore vCompat : Code} {z w θ : ℕ}
    (h : (w, θ) ∈ cegisSearch vSpore vCompat z) :
    0 ∈ Code.eval vSpore (Nat.pair z w) ∧
      0 ∈ Code.eval vCompat (Nat.pair (Nat.pair z w) θ) := by
  unfold cegisSearch at h
  rw [Part.mem_bind_iff] at h
  obtain ⟨w', hw', hmap⟩ := h
  rw [Part.mem_map_iff] at hmap
  obtain ⟨θ', hθ', heq⟩ := hmap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨levinSearch_sound hw', levinSearch_sound hθ'⟩

/-- **Completeness of `cegisSearch`**: if a valid spore exists and every valid spore admits at
least one locally compatible `θ`, then `cegisSearch` halts. -/
theorem cegisSearch_dom_of_complete {vSpore vCompat : Code} {z : ℕ}
    (hSpore : ∃ w, 0 ∈ Code.eval vSpore (Nat.pair z w))
    (hCompat : ∀ w, 0 ∈ Code.eval vSpore (Nat.pair z w) →
      ∃ θ, 0 ∈ Code.eval vCompat (Nat.pair (Nat.pair z w) θ)) :
    (cegisSearch vSpore vCompat z).Dom := by
  have hd1 : (levinSearch vSpore z).Dom := levinSearch_dom_iff.2 hSpore
  let w := (levinSearch vSpore z).get hd1
  have hw_mem : w ∈ levinSearch vSpore z := Part.get_mem hd1
  have hw_ok : 0 ∈ Code.eval vSpore (Nat.pair z w) := levinSearch_sound hw_mem
  have hd2 : (levinSearch vCompat (Nat.pair z w)).Dom := levinSearch_dom_iff.2 (hCompat w hw_ok)
  let θ := (levinSearch vCompat (Nat.pair z w)).get hd2
  exact Part.dom_iff_mem.2 ⟨(w, θ), Part.mem_bind hw_mem (Part.mem_map _ (Part.get_mem hd2))⟩

/-- **Additive two-stage Levin bound**: on any `ProgramSpace`, sequential
two-stage Levin search spends less than `4 · 2^{|p_spore|} · t_spore + 4 · 2^{|p_θ|} · t_verify`
total fuel, decoupling `t_spore` from `2^{|p_θ|}`. -/
theorem cegis_cost_lt_add {P W : Type*} (S : ProgramSpace P)
    (T_spore : Search.Task P) (T_compat : W → Search.Task P) (w : W)
    {p_spore p_theta : P} {t_spore t_verify : ℕ}
    (hs : T_spore.ok p_spore t_spore) (ht_s : 1 ≤ t_spore)
    (hc : (T_compat w).ok p_theta t_verify) (ht_v : 1 ≤ t_verify) :
    searchCost S T_spore + searchCost S (T_compat w) <
      4 * 2 ^ S.len p_spore * t_spore + 4 * 2 ^ S.len p_theta * t_verify :=
  Nat.add_lt_add (levin hs ht_s) (levin hc ht_v)

/-- Total `evaln` fuel upper bound of two-stage `cegisSearch` on Elias-gamma `codeTask`s. -/
noncomputable def cegisCost (vSpore vCompat : Code) (z w : ℕ) : ℕ :=
  searchCost gamma (codeTask vSpore z) + searchCost gamma (codeTask vCompat (Nat.pair z w))

theorem cegis_codeTask_cost_lt_add {vSpore vCompat : Code} {z w nSpore nTheta tSpore tVerify : ℕ}
    (hs : (codeTask vSpore z).ok nSpore tSpore) (ht_s : 1 ≤ tSpore)
    (hc : (codeTask vCompat (Nat.pair z w)).ok nTheta tVerify) (ht_v : 1 ≤ tVerify) :
    cegisCost vSpore vCompat z w <
      4 * 2 ^ gammaLen nSpore * tSpore + 4 * 2 ^ gammaLen nTheta * tVerify :=
  cegis_cost_lt_add gamma (codeTask vSpore z) (fun w' => codeTask vCompat (Nat.pair z w'))
    w hs ht_s hc ht_v

/-- Universal lower bound on `searchCost gamma T`: because program `0` (`gammaLen 0 = 1`) executes
for `2^{k - 1}` steps in every phase `k ≥ 1`, any solvable task with `kt gamma T ≥ k` (`k ≥ 1`)
incurs `searchCost gamma T ≥ 2^{k - 1}`. -/
theorem two_pow_sub_one_le_searchCost_gamma {T : Search.Task ℕ} {k : ℕ} (hk1 : 1 ≤ k)
    (hkt_ge : (k : ℕ∞) ≤ kt gamma T) (hkt_ne : kt gamma T ≠ ⊤) :
    2 ^ (k - 1) ≤ searchCost gamma T := by
  have hk_le : k ≤ (kt gamma T).toNat := by
    rw [← ENat.natCast_toNat hkt_ne] at hkt_ge
    exact_mod_cast hkt_ge
  have h0_mem : 0 ∈ gamma.upto k := by
    rw [gamma.mem_upto]
    show gammaLen 0 ≤ k
    simpa [gammaLen] using hk1
  have hphase : 2 ^ (k - 1) ≤ phaseCost gamma k := by
    unfold phaseCost
    have h0_len : gamma.len 0 = 1 := by simp [gamma, gammaLen]
    calc 2 ^ (k - 1)
        = 2 ^ (k - gamma.len 0) := by rw [h0_len]
      _ ≤ ∑ p ∈ gamma.upto k, 2 ^ (k - gamma.len p) :=
          Finset.single_le_sum (f := fun p : ℕ => 2 ^ (k - gamma.len p))
            (fun p _ => Nat.zero_le _) h0_mem
  unfold searchCost costBefore
  exact hphase.trans (Finset.single_le_sum (fun i _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega)))

/-- **Historical Path-Locking Converse (`Kt` form)**: if a sound verifier `v` requires at least
`tEvolve` units of `Code.evaln` fuel on every accepted answer and every valid candidate has Elias-
gamma length at least `L`, then `L + ⌈log₂ tEvolve⌉ ≤ kt gamma (codeTask v z)`. -/
theorem path_locked_kt_lower_bound {v : Code} {z L tEvolve : ℕ}
    (hLen : ∀ n b, (codeTask v z).ok n b → L ≤ gammaLen n)
    (hTime : ∀ y b, 0 ∈ Code.evaln b v (Nat.pair z y) → tEvolve ≤ b) :
    ((L + Nat.clog 2 tEvolve : ℕ) : ℕ∞) ≤ kt gamma (codeTask v z) := by
  refine le_kt fun n b hok => ?_
  have hl := hLen n b hok
  obtain ⟨y, -, hv⟩ := hok
  have ht := Nat.clog_mono_right 2 (hTime y b hv)
  exact Nat.add_le_add hl ht

/-- **Historical Path-Locking Converse (`searchCost` product lower bound)**: under path-locking
with `1 ≤ L` and `tEvolve = 2 ^ m`, forward search spends at least `2 ^ (L - 1) * 2 ^ m` fuel. -/
theorem path_locked_searchCost_ge {v : Code} {z L m : ℕ} (hL : 1 ≤ L)
    (hsol : ∃ n b, (codeTask v z).ok n b)
    (hLen : ∀ n b, (codeTask v z).ok n b → L ≤ gammaLen n)
    (hTime : ∀ y b, 0 ∈ Code.evaln b v (Nat.pair z y) → 2 ^ m ≤ b) :
    2 ^ (L - 1) * 2 ^ m ≤ searchCost gamma (codeTask v z) := by
  obtain ⟨n₀, b₀, hok₀⟩ := hsol
  have hne : kt gamma (codeTask v z) ≠ ⊤ := kt_ne_top hok₀
  have hkt := path_locked_kt_lower_bound hLen hTime
  rw [Nat.clog_pow 2 m (by norm_num)] at hkt
  have hsc := two_pow_sub_one_le_searchCost_gamma (k := L + m) (by omega) hkt hne
  rwa [show L + m - 1 = (L - 1) + m by omega, pow_add] at hsc

/-- A verifier that demands a large materialized answer incurs a fuel lower bound
independently of how it checks the answer. -/
theorem two_pow_le_searchCost_of_output_ge {v : Code} {z m : ℕ}
    (hsol : ∃ y, 0 ∈ Code.eval v (Nat.pair z y))
    (hsize : ∀ y, 0 ∈ Code.eval v (Nat.pair z y) → 2 ^ m ≤ y) :
    2 ^ m ≤ searchCost gamma (codeTask v z) := by
  apply (one_mul (2 ^ m)) ▸ path_locked_searchCost_ge (L := 1) le_rfl (codeTask_solvable_iff.mpr hsol)
  · intro n _ _; unfold gammaLen; omega
  · intro y b h
    exact (hsize y (Code.evaln_sound h)).trans ((Nat.right_le_pair z y).trans (Code.evaln_bound h).le)

/-- A diagonal pair ends a square shell in the natural-number pairing. -/
private theorem succ_pair_diag (a : ℕ) : Nat.pair a a + 1 = Nat.pair 0 (a + 1) := by
  simp [Nat.pair]
  ring

private theorem unpair_succ_pair_left_eq_zero {a b : ℕ} :
    (Nat.pair a b + 1).unpair.1 = 0 ↔ a = b := by
  constructor
  · intro h
    have he := Nat.pair_unpair (Nat.pair a b + 1)
    rw [h] at he
    cases hk : (Nat.pair a b + 1).unpair.2 with
    | zero => rw [hk] at he; contradiction
    | succ k =>
      rw [hk, ← succ_pair_diag, Nat.succ_inj, Nat.pair_eq_pair] at he
      exact he.1.symm.trans he.2
  · rintro rfl
    simp [succ_pair_diag]

/-- Check the graph of a program using the boundary between successive square
shells. The only operations beyond the program itself are projections, pairing
and successor. -/
private def outputVerifier (p : Code) : Code :=
  .comp (.comp .left .succ) (.pair (.comp p .left) .right)

private theorem evaln_outputVerifier {p : Code} {u v y t : ℕ}
    (hp : Code.evaln t p u = some v) (hu : Nat.pair u y < t) (hv : Nat.pair v y + 1 < t) :
    Code.evaln t (outputVerifier p) (Nat.pair u y) = some (Nat.pair v y + 1).unpair.1 := by
  cases t with
  | zero => omega
  | succ k =>
    simp [outputVerifier, Code.evaln, Seq.seq, hp, show Nat.pair u y ≤ k by omega,
      show Nat.pair v y ≤ k by omega, show Nat.pair v y + 1 ≤ k by omega]

private theorem outputVerifier_spec {p : Code} {u v : ℕ} (hp : v ∈ p.eval u) (y : ℕ) :
    0 ∈ (outputVerifier p).eval (Nat.pair u y) ↔ y = v := by
  obtain ⟨k, hk⟩ := Code.evaln_complete.mp hp
  let t := max k (max (Nat.pair u y + 1) (Nat.pair v y + 2))
  have h := evaln_outputVerifier (t := t) (Code.evaln_mono (le_max_left ..) hk)
    (by dsimp [t]; omega : Nat.pair u y < t) (by dsimp [t]; omega)
  rw [Part.eq_some_iff.mpr (Code.evaln_sound h), Part.mem_some_iff, eq_comm,
    unpair_succ_pair_left_eq_zero, eq_comm]

/-- Pay the same fuel for producing and checking the answer. In addition to the
candidate's own fuel, the checker only needs room for the input and diagonal pairs. -/
private theorem searchCost_outputVerifier_lt {p : Code} {u v t : ℕ}
    (hp : Code.evaln t p u = some v) (hu : Nat.pair u v < t) (hv : Nat.pair v v + 1 < t) :
    searchCost gamma (codeTask (outputVerifier p) u) < 4 * 2 ^ gammaLen (encode p) * t := by
  have h := evaln_outputVerifier hp hu hv
  rw [unpair_succ_pair_left_eq_zero.mpr rfl] at h
  exact levin_codeTask (n := encode p) ⟨v, by simpa using hp, h⟩ (by omega)

private theorem pair_lt_sq_of_lt {a b B : ℕ} (ha : a < B) (hb : b < B) :
    Nat.pair a b < B ^ 2 :=
  (Nat.pair_lt_max_add_one_sq a b).trans_le (Nat.pow_le_pow_left (by omega) _)

private theorem evaln_succ_projections {a b t : ℕ} (ht : Nat.pair a b < t) :
    Code.evaln t (.comp .succ .left) (Nat.pair a b) = some (a + 1) ∧
      Code.evaln t (.comp .succ .right) (Nat.pair a b) = some (b + 1) := by
  cases t with
  | zero => omega
  | succ k =>
    have h : Nat.pair a b ≤ k := Nat.lt_succ_iff.mp ht
    simp [Code.evaln, h, (Nat.left_le_pair a b).trans h, (Nat.right_le_pair a b).trans h]

/-- A fixed coefficient and shift preserve the eventual domination of a polynomial
by the exponential on natural numbers. -/
private theorem eventually_mul_add_pow_lt_two_pow (C a d : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * (a + m) ^ d < 2 ^ m := by
  let D := C * 2 ^ d
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)).const_mul (D : ℝ)
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop a, hlim.eventually_lt_const zero_lt_one] with m hm h
  have h' : D * m ^ d < 2 ^ m := by
    rw [← mul_div_assoc] at h
    exact_mod_cast (div_lt_one (by positivity : (0 : ℝ) < 2 ^ m)).mp h
  calc C * (a + m) ^ d ≤ C * (2 * m) ^ d := by gcongr; omega
       _ = D * m ^ d := by rw [mul_pow, ← mul_assoc]
       _ < _ := h'

/-- Three nested pairs suffice to present the instance and the two local
certificates. Each pairing squares the numerical register bound. -/
private theorem cegisCost_successors_lt :
    ∃ C : ℕ, ∀ z m, cegisCost (outputVerifier (.comp .succ .left))
      (outputVerifier (.comp .succ .right)) (Nat.pair z m) (z + 1) < C * (z + m + 4) ^ 8 := by
  let weight (p : Code) := 4 * 2 ^ gammaLen (encode p)
  refine ⟨weight (.comp .succ .left) + weight (.comp .succ .right), fun z m => ?_⟩
  let B := z + m + 4
  let u := Nat.pair z m
  let uw := Nat.pair u (z + 1)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have grow {i j : ℕ} (h : i ≤ j) := pow_le_pow_right₀ hB h
  have hu : u < B ^ 2 := pair_lt_sq_of_lt (by dsimp [B]; omega) (by dsimp [B]; omega)
  have hw : z + 1 < B := by dsimp [B]; omega
  have hθ : z + 2 < B := by dsimp [B]; omega
  have hstep : uw < B ^ 4 := by
    simpa only [← pow_mul] using pair_lt_sq_of_lt hu (hw.trans_le (le_self_pow₀ hB (by decide : 2 ≠ 0)))
  have hcompat : Nat.pair uw (z + 2) < B ^ 8 := by
    simpa only [← pow_mul] using pair_lt_sq_of_lt hstep (hθ.trans_le (le_self_pow₀ hB (by decide : 4 ≠ 0)))
  have diag {v : ℕ} (hv : v + 1 < B) : Nat.pair v v + 1 < B ^ 8 :=
    (succ_pair_diag v) ▸ (pair_lt_sq_of_lt (by omega : 0 < B) hv).trans_le (grow (by decide : 2 ≤ 8))
  have hp := (evaln_succ_projections (hu.trans_le (grow (by decide : 2 ≤ 8)))).1
  have hq := (evaln_succ_projections (hstep.trans_le (grow (by decide : 4 ≤ 8)))).2
  rw [add_mul]
  exact Nat.add_lt_add (searchCost_outputVerifier_lt hp (hstep.trans_le (grow (by decide))) (diag hθ))
    (searchCost_outputVerifier_lt hq hcompat (diag (by dsimp [B]; omega)))

/-- On the same instance `pair z m`, the local certificates are the initial state
`w = z + 1` and its successor `θ = w + 1`. The forward certificate materializes
the state after `m` doublings of `θ`. Two fixed candidate programs give a joint
polynomial Levin bound for local search. The forward verifier costs at least
`2 ^ m` in the numeric-input fuel model of `Code.evaln`. -/
theorem cegis_exponential_separation :
    ∃ (localStep compat forward : Code) (C : ℕ),
      (∀ z m w, 0 ∈ localStep.eval (Nat.pair (Nat.pair z m) w) ↔ w = z + 1) ∧
      (∀ u w θ, 0 ∈ compat.eval (Nat.pair (Nat.pair u w) θ) ↔ θ = w + 1) ∧
      (∀ z m y, 0 ∈ forward.eval (Nat.pair (Nat.pair z m) y) ↔ y = (2 * ·)^[m] (z + 2)) ∧
      (∀ z m, (z + 1, z + 2) ∈ cegisSearch localStep compat (Nat.pair z m) ∧
        cegisCost localStep compat (Nat.pair z m) (z + 1) < C * (z + m + 4) ^ 8 ∧
        2 ^ m ≤ searchCost gamma (codeTask forward (Nat.pair z m))) ∧
      ∀ z, ∀ᶠ m in atTop, C * (z + m + 4) ^ 8 < 2 ^ m ∧
        cegisCost localStep compat (Nat.pair z m) (z + 1) <
          searchCost gamma (codeTask forward (Nat.pair z m)) := by
  let p := Code.comp .succ .left
  let q := Code.comp .succ .right
  have hs (z m w : ℕ) : 0 ∈ (outputVerifier p).eval (Nat.pair (Nat.pair z m) w) ↔ w = z + 1 :=
    outputVerifier_spec (Code.evaln_sound (evaln_succ_projections (Nat.lt_succ_self _)).1) w
  have hc (u w θ : ℕ) : 0 ∈ (outputVerifier q).eval (Nat.pair (Nat.pair u w) θ) ↔ θ = w + 1 :=
    outputVerifier_spec (Code.evaln_sound (evaln_succ_projections (Nat.lt_succ_self _)).2) θ
  let terminal (i : ℕ) := 2 ^ i.unpair.2 * (i.unpair.1 + 2)
  have hterminal : Computable terminal := by computable_tac
  obtain ⟨f, hf⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hterminal.partrec)
  let forward := outputVerifier f
  have hf' (z m y : ℕ) : 0 ∈ forward.eval (Nat.pair (Nat.pair z m) y) ↔ y = 2 ^ m * (z + 2) := by
    simpa [terminal] using outputVerifier_spec (Part.eq_some_iff.mp (congrFun hf (Nat.pair z m))) y
  obtain ⟨C, upper⟩ := cegisCost_successors_lt
  have lower (z m : ℕ) : 2 ^ m ≤ searchCost gamma (codeTask forward (Nat.pair z m)) := by
    apply two_pow_le_searchCost_of_output_ge ⟨_, (hf' z m _).mpr rfl⟩
    intro y hy
    rw [(hf' z m y).mp hy]
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨_, _, forward, C, hs, hc, by simpa [mul_left_iterate_apply] using hf', fun z m =>
    ⟨?_, upper z m, lower z m⟩, ?_⟩
  · have hdom := cegisSearch_dom_of_complete (vCompat := outputVerifier q)
      ⟨z + 1, (hs z m _).mpr rfl⟩ (fun w _ => ⟨w + 1, (hc (Nat.pair z m) w _).mpr rfl⟩)
    obtain ⟨⟨w, θ⟩, h⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨hw, hθ⟩ := cegisSearch_sound h
    simpa [(hc (Nat.pair z m) w θ).mp hθ, (hs z m w).mp hw] using h
  · intro z
    filter_upwards [eventually_mul_add_pow_lt_two_pow C (z + 4) 8] with m hm
    have h : C * (z + m + 4) ^ 8 < 2 ^ m := by simpa [Nat.add_right_comm] using hm
    exact ⟨h, (upper z m).trans (h.trans_le (lower z m))⟩

/-! ### 3. Real `Code.evaln` Stream Explanations & Asymptotic Physics Takeover -/

/-- Longest contiguous initial prefix of `some` values in a list of optional symbols. -/
def takeSomePrefix {α : Type*} : List (Option α) → List α
  | [] => []
  | none :: _ => []
  | some a :: xs => a :: takeSomePrefix xs

theorem takeSomePrefix_mono {α : Type*} :
    ∀ (l₁ l₂ : List (Option α)), l₁.length ≤ l₂.length →
      (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length) (a : α),
        l₁[i] = some a → l₂[i] = some a) →
      takeSomePrefix l₁ <+: takeSomePrefix l₂
  | [], _, _, _ => List.nil_prefix
  | none :: _, _, _, _ => List.nil_prefix
  | some a :: xs, [], hlen, _ => by simp at hlen
  | some a :: xs, b :: ys, hlen, hpt => by
    have hb : b = some a := hpt 0 (by simp) (by simp) a rfl
    subst hb
    rw [takeSomePrefix, takeSomePrefix, List.cons_prefix_cons]
    refine ⟨rfl, takeSomePrefix_mono xs ys (by simpa using hlen) ?_⟩
    intro i h₁ h₂ c hc
    exact hpt (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂) c hc

/-- Step-bounded monotone stream output generated by `c : Code` at `Code.evaln` fuel `k`. -/
def codeStreamOut (α : Type) [Primcodable α] (c : Code) (k : ℕ) : List α :=
  takeSomePrefix ((List.range k).map fun s => (Code.evaln k c s).bind (decode₂ α))

/-- **Real `Nat.Partrec.Code.evaln`-backed `Selection.Explanation`**, replacing `Explanation.ofTime`
with genuine monotone step-bounded execution and prefix-free Polish code lengths `codeLen c`. -/
def ofPartrecCode (α : Type) [Primcodable α] (c : Code) : Explanation α where
  len := codeLen c
  out := codeStreamOut α c
  mono {k k'} hkk := by
    unfold codeStreamOut
    refine takeSomePrefix_mono _ _ (by simp [hkk]) ?_
    intro i h₁ h₂ a ha
    simp only [List.getElem_map, List.getElem_range, Option.bind_eq_some_iff] at ha ⊢
    obtain ⟨v, hv, hdec⟩ := ha
    exact ⟨v, Code.evaln_mono hkk hv, hdec⟩

/-- Schmidhuber's speed prior over *all* `ofPartrecCode α` explanations is bounded by
`2 · 2^{-Kt(h)}` via `codeProgramSpace` (Kraft proved, zero `Explanation.ofTime` stubs). -/
theorem mixS_ofPartrecCode_le (α : Type) [Primcodable α] (h : List α) :
    mixS (ofPartrecCode α) h ≤
      2 * twoPowNeg (kt codeProgramSpace (outputTask (ofPartrecCode α) h)) :=
  mixS_le_two_mul_twoPowNeg_kt (ofPartrecCode α) codeProgramSpace (fun _ => rfl) h

private theorem takeSomePrefix_map_some {α : Type*} (l : List α) :
    takeSomePrefix (l.map Option.some) = l := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp [takeSomePrefix, ih]

/-- **Non-vacuity of `ofPartrecCode`**: the constant-size 3-bit program `Code.zero` produces the
arbitrarily long stream `List.replicate m 0` in linear `Code.evaln` fuel `m + 1`. -/
theorem produces_ofPartrecCode_zero (m : ℕ) :
    (ofPartrecCode ℕ Code.zero).Produces (List.replicate m 0) := by
  refine ⟨m + 1, ?_⟩
  change List.replicate m 0 <+: codeStreamOut ℕ Code.zero (m + 1)
  unfold codeStreamOut
  have hmap : ((List.range (m + 1)).map fun s =>
      (Code.evaln (m + 1) Code.zero s).bind (decode₂ ℕ)) =
      (List.replicate (m + 1) 0).map Option.some := by
    rw [List.map_replicate]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have hi : i ≤ m := by simp at h₁; omega
    have hev : Code.evaln (m + 1) Code.zero i = some 0 := by simp [Code.evaln, hi]
    rw [hev]
    rfl
  rw [hmap, takeSomePrefix_map_some]
  exact ⟨[0], List.replicate_succ'.symm⟩

/-- Polynomial ceiling-log bound: `⌈log₂ (C * (n + 1) ^ deg)⌉ ≤ ⌈log₂ C⌉ + deg * ⌈log₂ (n + 1)⌉`. -/
theorem clog_poly_le (C deg n : ℕ) :
    Nat.clog 2 (C * (n + 1) ^ deg) ≤ Nat.clog 2 C + deg * Nat.clog 2 (n + 1) := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add, mul_comm deg, pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (b := 2) (by norm_num) C)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) (n + 1)) deg)

/-- **Asymptotic Stream-Length Physics Takeover under `Kt` (`physics_takeover_kt`)**:
let `eP` be a fixed-size physics-plus-locator explanation producing observation prefixes `hs n` in
runtime `tP n`, and let `eMock n` be a sequence of shallow mock generators whose description length
outgrows `⌈log₂ (tP n)⌉` as `n → ∞`. Then `eP` eventually strictly dominates `eMock n` under
`weightKt`, and their `Kt`-weight ratio tends to `0`. -/
theorem physics_takeover_kt {α : Type*} (eP : Explanation α) (eMock : ℕ → Explanation α)
    (hs : ℕ → List α) (tP : ℕ → ℕ)
    (hP_prod : ∀ n, eP.Produces (hs n))
    (hP_time : ∀ n, eP.time (hs n) ≤ tP n)
    (hMock_prod : ∀ n, (eMock n).Produces (hs n))
    (hgap : Tendsto (fun n => (eMock n).len - Nat.clog 2 (tP n)) atTop atTop) :
    (∀ᶠ n in atTop, weightKt (eMock n) (hs n) < weightKt eP (hs n)) ∧
      Tendsto (fun n => weightKt (eMock n) (hs n) / weightKt eP (hs n)) atTop (𝓝 0) := by
  constructor
  · filter_upwards [hgap.eventually_ge_atTop (eP.len + 1)] with n hn
    rw [weightKt_lt_iff (hP_prod n) (hMock_prod n)]
    have hcl : Nat.clog 2 (eP.time (hs n)) ≤ Nat.clog 2 (tP n) :=
      Nat.clog_mono_right 2 (hP_time n)
    omega
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (2⁻¹ : ℝ≥0∞) ^ d < ε :=
      ENNReal.exists_inv_two_pow_lt hε.ne'
    filter_upwards [hgap.eventually_ge_atTop (eP.len + d + 1)] with n hn
    have hcl : Nat.clog 2 (eP.time (hs n)) ≤ Nat.clog 2 (tP n) :=
      Nat.clog_mono_right 2 (hP_time n)
    have hexp : eP.len + Nat.clog 2 (eP.time (hs n)) + d ≤
        (eMock n).len + Nat.clog 2 ((eMock n).time (hs n)) := by omega
    classical
    rw [weightKt, weightKt, ite_eq_left (hMock_prod n), ite_eq_left (hP_prod n)]
    have hpow : (2⁻¹ : ℝ≥0∞) ^ ((eMock n).len + Nat.clog 2 ((eMock n).time (hs n))) ≤
        (2⁻¹ : ℝ≥0∞) ^ (eP.len + Nat.clog 2 (eP.time (hs n)) + d) :=
      pow_le_pow_right_of_le_one' (by norm_num) hexp
    refine (ENNReal.div_le_div_right hpow _).trans ?_
    rw [pow_add, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]
    exact hd.le

/-- **Asymptotic Stream-Length Physics Takeover under Schmidhuber's `SpeedPrior`
(`physics_takeover_speedPrior`)**: in any family of explanations `E n` containing a fixed-length
polynomial-time physical law `eP = E n jP` (`time ≤ C * (n + 1) ^ deg`) and a mock generator
`E n jMock` whose description length `(E n jMock).len - deg * ⌈log₂ (n + 1)⌉ → ∞`, the mock
generator's speed-prior posterior `famPostS (E n) jMock (hs n)` converges to `0` as `n → ∞`. -/
theorem physics_takeover_speedPrior {α ι : Type*} (E : ℕ → ι → Explanation α)
    (jP jMock : ι) (hs : ℕ → List α) (ℓP C deg : ℕ)
    (hP_len : ∀ n, (E n jP).len ≤ ℓP)
    (hP_prod : ∀ n, (E n jP).Produces (hs n))
    (hP_poly : ∀ n, (E n jP).time (hs n) ≤ C * (n + 1) ^ deg)
    (hMock_prod : ∀ n, (E n jMock).Produces (hs n))
    (hMock_grow : Tendsto (fun n => 2 * (E n jMock).len - deg * Nat.clog 2 (n + 1)) atTop atTop) :
    (∀ᶠ n in atTop, weightS (E n jMock) (hs n) < weightS (E n jP) (hs n)) ∧
      Tendsto (fun n => famPostS (E n) jMock (hs n)) atTop (𝓝 0) := by
  have hbound : ∀ d : ℕ, ∀ᶠ n in atTop,
      2 * (E n jP).len + Nat.clog 2 ((E n jP).time (hs n)) + d ≤
        2 * (E n jMock).len + Nat.clog 2 ((E n jMock).time (hs n)) := by
    intro d
    filter_upwards [hMock_grow.eventually_ge_atTop (2 * ℓP + Nat.clog 2 C + d + 1)] with n hn
    have hcl : Nat.clog 2 ((E n jP).time (hs n)) ≤ Nat.clog 2 C + deg * Nat.clog 2 (n + 1) :=
      (Nat.clog_mono_right 2 (hP_poly n)).trans (clog_poly_le C deg n)
    have hlen := hP_len n
    omega
  refine ⟨?_, ?_⟩
  · filter_upwards [hbound 1] with n hn
    rw [weightS_lt_iff (hP_prod n) (hMock_prod n)]
    omega
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (2⁻¹ : ℝ≥0∞) ^ d < ε :=
      ENNReal.exists_inv_two_pow_lt hε.ne'
    filter_upwards [hbound d] with n hn
    exact (famPostS_le (E n) jP jMock (hP_prod n) (hMock_prod n) hn).trans hd.le

/-! ### 4. Latching Consequencers (`Consequencer`) -/

section Latching

/-- Finite-state discrete-time Markov chain on `State`. -/
structure MarkovChain (State : Type*) [Fintype State] where
  trans : State → State → ℝ
  nonneg : ∀ x y, 0 ≤ trans x y
  row_sum : ∀ x, ∑ y, trans x y = 1

namespace MarkovChain

variable {State : Type*} [Fintype State] [DecidableEq State]

/-- `k`-step transition probability `P^k(x, y)` via Chapman–Kolmogorov iteration. -/
def stepPow (M : MarkovChain State) : ℕ → State → State → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z : State, stepPow M k x z * M.trans z y

theorem stepPow_nonneg (M : MarkovChain State) : ∀ (k : ℕ) (x y : State), 0 ≤ M.stepPow k x y
  | 0, x, y => by unfold stepPow; split_ifs <;> norm_num
  | k + 1, x, y => Finset.sum_nonneg fun z _ =>
      mul_nonneg (stepPow_nonneg M k x z) (M.nonneg z y)

theorem sum_stepPow_eq_one (M : MarkovChain State) :
    ∀ (k : ℕ) (x : State), ∑ y : State, M.stepPow k x y = 1
  | 0, x => by simp [stepPow]
  | k + 1, x => by
      unfold stepPow
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, M.row_sum, mul_one]
      exact sum_stepPow_eq_one M k x

end MarkovChain

/-- **Latching Consequencer**: a strict coarse-graining `proj : State → Latch`
(`|Latch| < |State|`) of a Markov chain whose macro-states ("latches") persist with per-step
probability at least `1 - eps` from every underlying micro-state `x`. -/
structure Consequencer (State Latch : Type*) [Fintype State] [Fintype Latch]
    [DecidableEq State] [DecidableEq Latch] where
  chain : MarkovChain State
  proj : State → Latch
  coarse : Fintype.card Latch < Fintype.card State
  eps : ℝ
  eps_nonneg : 0 ≤ eps
  eps_le_one : eps ≤ 1
  persist : ∀ x : State,
    1 - eps ≤ ∑ y ∈ univ.filter (fun y => proj y = proj x), chain.trans x y

variable {State Latch : Type*} [Fintype State] [Fintype Latch]
  [DecidableEq State] [DecidableEq Latch]

/-- **Multi-step metastable retention (`consequencer_retention_pow`)**: starting from any
micro-state `x`, the coarse-grained latch `proj x` is retained after `k` steps with probability at
least `(1 - eps)^k`. -/
theorem consequencer_retention_pow (C : Consequencer State Latch) (k : ℕ) (x : State) :
    (1 - C.eps) ^ k ≤ ∑ y ∈ univ.filter (fun y => C.proj y = C.proj x), C.chain.stepPow k x y := by
  induction k with
  | zero =>
    have hx : x ∈ univ.filter (fun y => C.proj y = C.proj x) := by simp
    simp [MarkovChain.stepPow, Finset.sum_ite_eq, hx]
  | succ k ih =>
    have h1m : 0 ≤ 1 - C.eps := sub_nonneg.2 C.eps_le_one
    set B := univ.filter fun y : State => C.proj y = C.proj x
    calc (1 - C.eps) ^ (k + 1)
        = (1 - C.eps) ^ k * (1 - C.eps) := pow_succ _ _
      _ ≤ (∑ z ∈ B, C.chain.stepPow k x z) * (1 - C.eps) :=
          mul_le_mul_of_nonneg_right ih h1m
      _ = ∑ z ∈ B, C.chain.stepPow k x z * (1 - C.eps) := Finset.sum_mul _ _ _
      _ ≤ ∑ z ∈ B, C.chain.stepPow k x z * (∑ y ∈ B, C.chain.trans z y) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hproj : C.proj z = C.proj x := (Finset.mem_filter.1 hz).2
          have hB_eq : B = univ.filter (fun y => C.proj y = C.proj z) := by
            ext y; simp [B, hproj]
          rw [hB_eq]
          exact mul_le_mul_of_nonneg_left (C.persist z) (C.chain.stepPow_nonneg k x z)
      _ ≤ ∑ z : State, C.chain.stepPow k x z * (∑ y ∈ B, C.chain.trans z y) :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg (C.chain.stepPow_nonneg k x z)
              (Finset.sum_nonneg fun y _ => C.chain.nonneg z y)
      _ = ∑ y ∈ B, C.chain.stepPow (k + 1) x y := by
          have hstep : ∀ y, C.chain.stepPow (k + 1) x y =
              ∑ z, C.chain.stepPow k x z * C.chain.trans z y := fun _ => rfl
          simp_rw [hstep, Finset.mul_sum]
          rw [Finset.sum_comm]

/-- **Predictive Total-Variation Separation (`consequencer_tv_separation`)**:
any two micro-states `x₁, x₂` in distinct latches (`proj x₁ ≠ proj x₂`) induce `k`-step future
micro-state distributions separated in total variation distance by at least `2(1 - eps)^k - 1`. -/
theorem consequencer_tv_separation (C : Consequencer State Latch) {x₁ x₂ : State}
    (hne : C.proj x₁ ≠ C.proj x₂) (k : ℕ) :
    2 * (1 - C.eps) ^ k - 1 ≤
      (1 / 2 : ℝ) * ∑ y : State, |C.chain.stepPow k x₁ y - C.chain.stepPow k x₂ y| := by
  set B₁ := univ.filter fun y : State => C.proj y = C.proj x₁
  set B₂ := univ.filter fun y : State => C.proj y = C.proj x₂
  have hret₁ : (1 - C.eps) ^ k ≤ ∑ y ∈ B₁, C.chain.stepPow k x₁ y :=
    consequencer_retention_pow C k x₁
  have hret₂ : (1 - C.eps) ^ k ≤ ∑ y ∈ B₂, C.chain.stepPow k x₂ y :=
    consequencer_retention_pow C k x₂
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_filter]
    intro y _ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hsum₂_le : ∑ y ∈ B₁, C.chain.stepPow k x₂ y + ∑ y ∈ B₂, C.chain.stepPow k x₂ y ≤ 1 := by
    rw [← Finset.sum_union hdisj, ← C.chain.sum_stepPow_eq_one k x₂]
    exact Finset.sum_le_univ_sum_of_nonneg fun y => C.chain.stepPow_nonneg k x₂ y
  let row (x : State) : Dist State :=
    ⟨C.chain.stepPow k x, C.chain.stepPow_nonneg k x, C.chain.sum_stepPow_eq_one k x⟩
  have h := (row x₁).two_mul_probSet_sub_le_l1 (row x₂) B₁
  change 2 * ((∑ y ∈ B₁, _) - ∑ y ∈ B₁, _) ≤ _ at h
  dsimp only [row] at h
  linarith

/-- Joint latch distribution `(B_0, B_k)` when `B_0` is drawn uniformly over `Latch` via section
`rep : Latch → State` (`proj (rep b) = b`) and evolved for `k` Markov steps. -/
noncomputable def jointLatchDist [Nonempty Latch] (C : Consequencer State Latch)
    (rep : Latch → State) (k : ℕ) : Dist (Latch × Latch) where
  pmf bb := (1 / (Fintype.card Latch : ℝ)) *
    ∑ y ∈ univ.filter (fun y => C.proj y = bb.2), C.chain.stepPow k (rep bb.1) y
  nonneg bb := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => C.chain.stepPow_nonneg k (rep bb.1) y)
  sum_eq_one := by
    have hm : (0 : ℝ) < Fintype.card Latch := Nat.cast_pos.2 Fintype.card_pos
    rw [Fintype.sum_prod_type]
    have hrow : ∀ b₁ : Latch,
        ∑ b₂ : Latch, (1 / (Fintype.card Latch : ℝ)) *
            (∑ y ∈ univ.filter (fun y => C.proj y = b₂), C.chain.stepPow k (rep b₁) y) =
          1 / (Fintype.card Latch : ℝ) := by
      intro b₁
      rw [← Finset.mul_sum,
        Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := C.proj)
          (fun _ _ => Finset.mem_univ _),
        C.chain.sum_stepPow_eq_one k (rep b₁), mul_one]
    simp_rw [hrow, Finset.sum_const, card_univ, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ hm.ne']

/-- **Predictive Mutual-Information Retention (`consequencer_mutualInfo_ge`)**:
whenever `(1 - eps)^k ≥ 1 / |Latch|`, the `k`-step coarse-grained latch channel retains at least
`(2 / log 2) * ((1 - eps)^k - 1 / |Latch|)^2` bits of mutual information `I(B_0 ; B_k)`. -/
theorem consequencer_mutualInfo_ge [Nonempty Latch] (C : Consequencer State Latch)
    (rep : Latch → State) (hrep : ∀ b, C.proj (rep b) = b) (k : ℕ)
    (habove : 1 / (Fintype.card Latch : ℝ) ≤ (1 - C.eps) ^ k) :
    (2 / Real.log 2) * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 ≤
      mutualInfo2 (jointLatchDist C rep k) := by
  set XY := jointLatchDist C rep k
  set Q := Dist.prodMarginal XY
  have hm_pos : (0 : ℝ) < Fintype.card Latch := Nat.cast_pos.2 Fintype.card_pos
  have hfst : ∀ b₁ : Latch, fstMarginal XY b₁ = 1 / (Fintype.card Latch : ℝ) := by
    intro b₁
    unfold fstMarginal
    dsimp [XY, jointLatchDist]
    rw [← Finset.mul_sum,
      Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := C.proj)
        (fun _ _ => Finset.mem_univ _),
      C.chain.sum_stepPow_eq_one k (rep b₁), mul_one]
  have hpinsker : 2 * (∑ bb : Latch × Latch, |XY.pmf bb - Q.pmf bb|) ^ 2 ≤
      (4 * Real.log 2) * mutualInfo2 XY :=
    pinsker_klDiv2 XY Q.nonneg Q.sum_eq_one.le (fun _ h => Dist.prodMarginal_pos_of_pos XY h)
  let D : Finset (Latch × Latch) := univ.filter fun bb => bb.1 = bb.2
  have hPD_ge : (1 - C.eps) ^ k ≤ ∑ bb ∈ D, XY.pmf bb := by
    dsimp only [D]
    rw [sum_diag_filter XY.pmf]
    calc (1 - C.eps) ^ k
        = ∑ _b : Latch, (1 / (Fintype.card Latch : ℝ)) * (1 - C.eps) ^ k := by
            rw [Finset.sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, one_div,
              mul_inv_cancel₀ hm_pos.ne', one_mul]
      _ ≤ ∑ b : Latch, XY.pmf (b, b) := by
            refine Finset.sum_le_sum fun b _ => ?_
            dsimp [XY, jointLatchDist]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hret := consequencer_retention_pow C k (rep b)
            rwa [hrep b] at hret
  have hQD_eq : ∑ bb ∈ D, Q.pmf bb = 1 / (Fintype.card Latch : ℝ) := by
    dsimp only [D]
    rw [sum_diag_filter Q.pmf]
    simp_rw [Q, Dist.prodMarginal_pmf, hfst]
    rw [← Finset.mul_sum, sum_sndMarginal, mul_one]
  have hTV := XY.two_mul_probSet_sub_le_l1 Q D
  unfold Dist.probSet at hTV
  have hl1_ge : 2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ≤
      ∑ bb : Latch × Latch, |XY.pmf bb - Q.pmf bb| := by linarith
  have hsq : 4 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 ≤
      (∑ bb : Latch × Latch, |XY.pmf bb - Q.pmf bb|) ^ 2 := by
    have hnonneg : 0 ≤ 2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) := by linarith
    calc 4 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2
        = (2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ))) ^ 2 := by ring
      _ ≤ (∑ bb : Latch × Latch, |XY.pmf bb - Q.pmf bb|) ^ 2 :=
          pow_le_pow_left₀ hnonneg hl1_ge 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul_le : 8 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 ≤
      (4 * Real.log 2) * mutualInfo2 XY := by linarith
  have hdiv : (8 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2) / (4 * Real.log 2) ≤
      mutualInfo2 XY := (div_le_iff₀ (by positivity)).2 (by linarith)
  refine le_trans ?_ hdiv
  have : (2 / Real.log 2) * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 =
      (8 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2) / (4 * Real.log 2) := by
    field_simp; ring
  exact this.le

/-! #### Concrete Non-Vacuity & Sharpness Witnesses for `Consequencer` -/

/-- Concrete 4-state, 2-latch metastable Markov chain (`{0, 1} ↦ false`, `{2, 3} ↦ true`, intra-
latch transition `9/20` per peer state, cross-latch leakage `1/20` per state, so `eps = 1/10`). -/
noncomputable def fourStateConsequencer : Consequencer (Fin 4) Bool where
  proj s := decide (2 ≤ s.val)
  coarse := by decide
  eps := 1 / 10
  eps_nonneg := by norm_num
  eps_le_one := by norm_num
  chain :=
    { trans := fun x y =>
        if decide (2 ≤ x.val) = decide (2 ≤ y.val) then (9 / 20 : ℝ) else (1 / 20 : ℝ)
      nonneg := fun x y => by split_ifs <;> norm_num
      row_sum := fun x => by
        rw [Fin.sum_univ_four]
        fin_cases x <;> norm_num }
  persist x := by
    rw [Finset.sum_filter, Fin.sum_univ_four]
    fin_cases x <;> norm_num

/-- **Non-vacuity**: after `k = 3` steps, `fourStateConsequencer` retains strictly positive
total-variation separation (`≥ 2 * (9/10)^3 - 1 = 229/500 > 0`) and strictly positive mutual
information `I(B_0 ; B_3) > 0`. -/
theorem fourStateConsequencer_positive_retention :
    let rep : Bool → Fin 4 := fun b => if b then 2 else 0
    (0 : ℝ) < (1 / 2 : ℝ) * ∑ y : Fin 4,
        |fourStateConsequencer.chain.stepPow 3 0 y -
          fourStateConsequencer.chain.stepPow 3 2 y| ∧
      0 < mutualInfo2 (jointLatchDist fourStateConsequencer rep 3) := by
  intro rep
  have htv := consequencer_tv_separation fourStateConsequencer (x₁ := 0) (x₂ := 2)
    (by decide) 3
  have heps : fourStateConsequencer.eps = 1 / 10 := rfl
  rw [heps] at htv
  have hrep : ∀ b : Bool, fourStateConsequencer.proj (rep b) = b := by
    intro b; cases b <;> rfl
  have habove : 1 / (Fintype.card Bool : ℝ) ≤ (1 - fourStateConsequencer.eps) ^ 3 := by
    rw [Fintype.card_bool, heps]; norm_num
  have hmi := consequencer_mutualInfo_ge fourStateConsequencer rep hrep 3 habove
  have hpos_mi : (0 : ℝ) < (2 / Real.log 2) *
      ((1 - fourStateConsequencer.eps) ^ 3 - 1 / (Fintype.card Bool : ℝ)) ^ 2 := by
    rw [Fintype.card_bool, heps]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact ⟨by linarith, lt_of_lt_of_le hpos_mi hmi⟩

/-- **Sharpness Test (`eps = 1 / 2` uniform reset)**: a 4-state, 2-latch chain that resets to the
uniform distribution in 1 step satisfies `persist` with `eps = 1 / 2`, yet has *zero* 1-step total-
variation separation (`2(1 - 1/2)^1 - 1 = 0` is tight!) and *zero* mutual information `I(B_0 ; B_1)`. -/
noncomputable def uniformResetConsequencer : Consequencer (Fin 4) Bool where
  proj s := decide (2 ≤ s.val)
  coarse := by decide
  eps := 1 / 2
  eps_nonneg := by norm_num
  eps_le_one := by norm_num
  chain :=
    { trans := fun _ _ => (1 / 4 : ℝ)
      nonneg := fun _ _ => by norm_num
      row_sum := fun _ => by rw [Fin.sum_univ_four]; norm_num }
  persist x := by
    rw [Finset.sum_filter, Fin.sum_univ_four]
    fin_cases x <;> norm_num

theorem uniformResetConsequencer_zero_info :
    let rep : Bool → Fin 4 := fun b => if b then 2 else 0
    (∑ y : Fin 4,
        |uniformResetConsequencer.chain.stepPow 1 0 y -
          uniformResetConsequencer.chain.stepPow 1 2 y| = 0) ∧
      mutualInfo2 (jointLatchDist uniformResetConsequencer rep 1) = 0 := by
  intro rep
  have hstep1 : ∀ (x y : Fin 4), uniformResetConsequencer.chain.stepPow 1 x y = 1 / 4 := by
    intro x y
    rw [MarkovChain.stepPow]
    simp [MarkovChain.stepPow, uniformResetConsequencer]
  constructor
  · simp [hstep1]
  · set XY := jointLatchDist uniformResetConsequencer rep 1
    have hpmf : ∀ bb : Bool × Bool, XY.pmf bb = 1 / 4 := by
      rintro ⟨b₁, b₂⟩
      change (1 / (Fintype.card Bool : ℝ)) *
        (∑ y ∈ univ.filter (fun y => uniformResetConsequencer.proj y = b₂),
          uniformResetConsequencer.chain.stepPow 1 (rep b₁) y) = 1 / 4
      rw [Fintype.card_bool]
      simp_rw [hstep1]
      have hcard : (univ.filter fun y : Fin 4 =>
          uniformResetConsequencer.proj y = b₂).card = 2 := by
        cases b₂ <;> decide
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    have hfst : ∀ b₁ : Bool, fstMarginal XY b₁ = 1 / 2 := by
      intro b₁; unfold fstMarginal; rw [Fintype.sum_bool, hpmf, hpmf]; norm_num
    have hsnd : ∀ b₂ : Bool, sndMarginal XY b₂ = 1 / 2 := by
      intro b₂; unfold sndMarginal; rw [Fintype.sum_bool, hpmf, hpmf]; norm_num
    unfold mutualInfo2 klDiv2
    refine Finset.sum_eq_zero fun bb _ => ?_
    rw [Dist.prodMarginal_pmf, hpmf, hfst, hsnd]
    norm_num

end Latching

end SOA.Bounded

#print axioms SOA.Bounded.tsum_basinMass_le_one
#print axioms SOA.Bounded.sum_twoPowNeg_KP_le_basinMass
#print axioms SOA.Bounded.basinMass_strict_dominates_single
#print axioms SOA.Bounded.basinMass_univPrefix_bool_strict
#print axioms SOA.Bounded.cegisSearch_partrec
#print axioms SOA.Bounded.cegisSearch_sound
#print axioms SOA.Bounded.cegis_cost_lt_add
#print axioms SOA.Bounded.path_locked_kt_lower_bound
#print axioms SOA.Bounded.path_locked_searchCost_ge
#print axioms SOA.Bounded.cegis_exponential_separation
#print axioms SOA.Bounded.mixS_ofPartrecCode_le
#print axioms SOA.Bounded.produces_ofPartrecCode_zero
#print axioms SOA.Bounded.physics_takeover_kt
#print axioms SOA.Bounded.physics_takeover_speedPrior
#print axioms SOA.Bounded.consequencer_retention_pow
#print axioms SOA.Bounded.consequencer_tv_separation
#print axioms SOA.Bounded.consequencer_mutualInfo_ge
#print axioms SOA.Bounded.fourStateConsequencer_positive_retention
#print axioms SOA.Bounded.uniformResetConsequencer_zero_info
