import SOA.Agency.Chronological
import SOA.Agency.SelectedBits

set_option autoImplicit false

/-!
# Joint AIXI, Embeddedness Failures, Normalised Rescue, & Coupled vs. Decoupled Prediction

This file formalises the theory of **Joint AIXI** ("Interactive SOA", Wyeth & Hutter,
`arXiv:2505.17882`) together with the decoupled vs. coupled embedded-Bayesian comparison of Catt
et al. (*Self-Predictive Universal AI*, NeurIPS 2023) and Meulemans, Nasser, Hutter et al.
(*Embedded Universal Predictive Intelligence*, `arXiv:2511.22226`):

1. **Joint AIXI & Normalised Joint AIXI (`2505.17882` §5)**:
   * `jointEnv U := env (M U)` (`ξ^U = env(ξ_U)`), a chronological semimeasure
     (`isChronSemimeasure_jointEnv`), and `jointAIXIPolicy U γ r m := optPolicy (jointEnv U) γ r m`.
   * `normJointEnv U := env (normalize (M U))` (`env(ξ̂_U)`), a proper chronological probability
     measure (`isChronMeasure_normJointEnv`) for every universal `U`.
   * **Hybrid Mixture `envMixture`** (`2505.17882` §5 aside): mixes `env (M T)` across all
     monotone machines `T` and multiplicatively dominates *both* `jointEnv U` (every `env (M T)`)
     *and* Hutter's causal mixture `ξAI` (`chronDominates_envMixture_env_M`,
     `chronDominates_envMixture_ξAI`).

2. **Solomonoff Normalisation Rescues Deterministic Embedded Learning (`2505.17882` Theorem 11)**:
   * `tendsto_normJointEnv_det_env`: for *every* universal monotone machine `U`, *every*
     deterministic lower-semicomputable chronological measure `μ` over a nonempty finite
     encodable alphabet, and every action stream, there is a unique percept trajectory of
     mass one. The normalised one-step prediction along it converges to one.

3. **Adversarial & ML-Random Failure of Unnormalised Joint AIXI (`2505.17882` Theorems 6, 7, 8)**:
   * `exists_echo_not_tendsto_cond` (**Theorem 6**): for *every* universal `U`, along the
     echo-doubled tape `echoTape (hmSeq U)` (`ω (2*n + 1) = ω (2*n)` with Martin-Löf random action
     stream `hmSeq U`), `cond U (ω.take (2*n + 1)) [ω (2*n + 1)]` fails to converge to `1`.
   * `exists_mlRandom_tendsto_jointEnv_echo_zero` (**Theorem 7**): for *every* universal
     `U`, there exists a Martin-Löf random action stream `a : Tape` such that
     `(jointEnv U (a.take t) (a.take t)).toReal → 0` as `t → ∞` (whereas `echoEnv` assigns `1`).
   * `not_chronDominates_jointEnv_ξAI` (**Theorem 8**): `¬ ChronDominates (jointEnv U) (ξAI Bool Bool)`
     for *every* universal `U`.

4. **Non-Lower-Semicomputability of `env (M T)` (`2505.17882` p. 5, Footnote 2)**:
   * `exists_monoMachine_not_lowerSemicomputable_env_M`: constructs an explicit monotone machine
     `haltEnvMachine : MonoMachine Bool` whose induced chronological semimeasure
     `env (M haltEnvMachine)` encodes the co-halting predicate `¬ (Code.eval c 0).Dom` on
     `as_k = 1^k 0`, `es_k = 0^{k+1}`, proving `¬ LowerSemicomputable (fun p => env (M T) p.1 p.2)`.

5. **Decoupled Action-Conditional (`Self-AIXI` / `AIXI`) vs. Coupled Joint Prediction &
   Self-Dogmatic Grain-of-Truth Trap (`2505.17882` §4 & `2511.22226` §3.6–4)**:
   * `decoupledUniverse_eq_dualSeq` & `env_decoupledUniverse_eq` (`2511.22226` Proposition 3.17):
     when universe weights factor as `w_env i * w_pol j` (as in decoupled AIXI / Self-AIXI),
     `decoupledUniverse = dualSeq (envMix w_env ν) (polMix w_pol π)` and
     `env (decoupledUniverse ...) = envMix w_env ν` wherever `polMix ≠ 0`.
   * `env_mixture_block_of_agreement` gives the extracted probability of a block of any length
     when all components supporting each action agree on the next percept probability.
   * `twin_prisoners_dilemma_separation` (`2511.22226` Example 3.15): in the Twin Prisoner's
     Dilemma at the one-shot horizon `m = 1`, coupled joint prediction cooperates (achieving payoff `2`) while decoupled prediction
     with identical `(1/2, 1/2)` marginals defects (achieving Nash payoff `1 < 2`).
   * `self_dogmatic_grain_of_truth_trap`: at the one-shot horizon `m = 1`, a joint universe mixture `ρ` with strict grain of truth
     (`(2/3) * dualSeq ν_true π_dogma ≤ ρ`) traps `optPolicy (env ρ) = π_dogma` at suboptimal true
     return `1/2 < 1` because off-policy actions falsify `π_dogma` and collapse belief onto a
     delusional hypothesis, whereas decoupled `envMix` with identical `(2/3, 1/3)` marginals
     escapes the trap and achieves optimal return `1`.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal
open Nat.Partrec (Code)

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream

/-! ## 1. Joint AIXI, Normalised Joint AIXI, and the Hybrid Mixture `envMixture` -/

section Definitions

variable {α : Type} [Primcodable α]

/-- **Joint AIXI belief environment** `ξ^U = env(M U)` (`2505.17882` §5): extracts a chronological
environment from the unnormalised monotone-machine semimeasure `M U` on interleaved histories. -/
noncomputable def jointEnv (U : MonoMachine α) : List α → List α → ℝ≥0∞ :=
  env (M U)

theorem isChronSemimeasure_jointEnv [Fintype α] (U : MonoMachine α) :
    IsChronSemimeasure (jointEnv U) :=
  isChronSemimeasure_env (isSemimeasure_M U)

/-- **Joint AIXI finite-horizon optimal policy** `π^{JAIXI} = π^*_{ξ^U}` (`2505.17882` eq. (9)). -/
noncomputable def jointAIXIPolicy [Fintype α] [Nonempty α] (U : MonoMachine α)
    (γ : ℕ → ℝ) (r : List α → List α → ℝ) (m : ℕ) : List α → List α → ℝ≥0∞ :=
  optPolicy (jointEnv U) γ r m

/-- Finite-horizon optimality of Joint AIXI under its extracted belief environment. -/
theorem policyValue_le_jointAIXIPolicy [Fintype α] [Nonempty α] (U : MonoMachine α)
    (γ : ℕ → ℝ) (r : List α → List α → ℝ) (m : ℕ)
    {π : List α → List α → ℝ≥0∞} (hπ : IsPolicyMeasure π) :
    policyValue (jointEnv U) γ r m π ≤ policyValue (jointEnv U) γ r m (jointAIXIPolicy U γ r m) :=
  policyValue_le_optPolicy_of_measure _ _ _ _ hπ

/-- **Solomonoff-normalised Joint AIXI belief environment** `env(normalize (M U))` (`2505.17882` §5,
eq. (11)): extracts a chronological environment from Müller/Solomonoff's normalised measure
`normalize (M U) = algPrior U`. -/
noncomputable def normJointEnv [Fintype α] (U : MonoMachine α) : List α → List α → ℝ≥0∞ :=
  env (normalize (M U))

theorem normalize_M_pos [Fintype α] {U : MonoMachine α} (hU : Universal U) :
    ∀ x : List α, 0 < normalize (M U) x ∧ normalize (M U) x ≠ ⊤ := by
  exact fun x => ⟨(hU.M_pos x).trans_le (by rw [normalize_M]; exact M_le_algPrior U x), (isSemimeasure_normalize _).ne_top x⟩

theorem sum_normalize_M_append_singleton [Fintype α] [Nonempty α] {U : MonoMachine α}
    (hU : Universal U) (x : List α) :
    ∑ b : α, normalize (M U) (x ++ [b]) = normalize (M U) x := by
  simp only [normalize_append_singleton, ← Finset.mul_sum, normPred_M,
    SOA.Stream.Universal.sum_normCond_eq_one hU, mul_one]

/-- For every universal machine `U`, `normJointEnv U` is a proper **chronological probability
measure** (`IsChronMeasure`). -/
theorem isChronMeasure_normJointEnv [Fintype α] [Nonempty α] {U : MonoMachine α}
    (hU : Universal U) : IsChronMeasure (normJointEnv U) where
  nil := by simp [normJointEnv]
  length_ne := env_length_ne _
  chron_additive as es hlen a := by
    simp only [normJointEnv, env_append_singleton _ hlen a, div_eq_mul_inv]
    have hpos := normalize_M_pos hU (interleave as es ++ [a])
    have hsum : ∑ e : α, env (normalize (M U)) as es *
        (normalize (M U) (interleave as es ++ [a, e]) *
          (normalize (M U) (interleave as es ++ [a]))⁻¹) =
        env (normalize (M U)) as es *
          ((∑ e : α, normalize (M U) ((interleave as es ++ [a]) ++ [e])) *
            (normalize (M U) (interleave as es ++ [a]))⁻¹) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp [List.append_assoc]
    rw [hsum, sum_normalize_M_append_singleton hU, ENNReal.mul_inv_cancel hpos.1.ne' hpos.2,
      mul_one]

theorem normJointEnv_pos [Fintype α] [Nonempty α] {U : MonoMachine α} (hU : Universal U)
    {as es : List α} (hlen : as.length = es.length) :
    0 < normJointEnv U as es ∧ normJointEnv U as es ≠ ⊤ := by
  refine ⟨?_, (isChronMeasure_normJointEnv hU).isChronSemimeasure.ne_top as es⟩
  induction as using List.reverseRecOn generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes; simp [normJointEnv]
  | append_singleton as₀ a ih =>
    rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen₀ : as₀.length = es₀.length := by omega
    rw [normJointEnv, env_append_singleton _ hlen₀ a e]
    refine ENNReal.mul_pos (ih hlen₀).ne' ?_
    exact ENNReal.div_ne_zero.2
      ⟨(normalize_M_pos hU _).1.ne', (normalize_M_pos hU _).2⟩

theorem normJointEnv_cond_eq_normPred [Fintype α] [Nonempty α] {U : MonoMachine α}
    (hU : Universal U) {as es : List α} (hlen : as.length = es.length) (a e : α) :
    normJointEnv U (as ++ [a]) (es ++ [e]) / normJointEnv U as es =
      normPred (M U) (interleave as es ++ [a]) e := by
  have henv := normJointEnv_pos hU hlen
  have hxa := normalize_M_pos hU (interleave as es ++ [a])
  have hcancel : ∀ {c d : ℝ≥0∞}, c ≠ 0 → c ≠ ⊤ → (c * d) / c = d := by
    intro c d hc0 hct
    rw [div_eq_mul_inv, mul_comm c d, mul_assoc, ENNReal.mul_inv_cancel hc0 hct, mul_one]
  rw [normJointEnv, env_append_singleton _ hlen a e]
  change (normJointEnv U as es * _) / normJointEnv U as es = _
  rw [hcancel henv.1.ne' henv.2,
    show interleave as es ++ [a, e] = (interleave as es ++ [a]) ++ [e] by simp,
    normalize_append_singleton, hcancel hxa.1.ne' hxa.2]

/-! ### Hybrid Mixture `envMixture` (`2505.17882` §5 aside) -/

/-- The `k`-th simulated monotone machine obtained by feeding `UMachine.header k ++ w` to
`universalMachine α`. -/
def afterHeader (α : Type) [Primcodable α] (k : ℕ) : MonoMachine α where
  run w := UMachine.urun (UMachine.header k ++ w)
  mono _ _ hpq := UMachine.urun_mono _ _ (by obtain ⟨t, rfl⟩ := hpq; exact ⟨t, by simp [List.append_assoc]⟩)
  comp := UMachine.urun_primrec.to_comp.comp
    (show Computable fun w : List Bool => UMachine.header k ++ w by computable_tac)

theorem M_afterHeader_eq (T : MonoMachine α) {c : Code}
    (hc : ∀ n, Code.eval c n = Part.some (UMachine.runCode T n)) :
    M (afterHeader α (Encodable.encode c)) = M T := by
  ext h
  simp only [M]
  congr 1
  ext ω
  simp only [Produces, afterHeader]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.trans (UMachine.sim_prefix hc (ω.take n))⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := UMachine.sim_complete hc ω n
    exact ⟨m, hn.trans hm⟩

/-- **Wyeth–Hutter Hybrid Mixture `ξ^{env(U)}`** (`2505.17882` §5 aside): mixes `env (M T_k)` across
all monotone machines `T_k = afterHeader α k` with geometric weights `2^{-(k+1)}`. -/
noncomputable def envMixture (α : Type) [Primcodable α] [Fintype α] (as es : List α) : ℝ≥0∞ :=
  ∑' k : ℕ, 2⁻¹ ^ (k + 1) * env (M (afterHeader α k)) as es

theorem isChronSemimeasure_envMixture (α : Type) [Primcodable α] [Fintype α] :
    IsChronSemimeasure (envMixture α) :=
  isChronSemimeasure_tsum tsum_geometric_two_inv_succ.le fun k =>
    isChronSemimeasure_env (isSemimeasure_M (afterHeader α k))

/-- `envMixture α` multiplicatively dominates `env (M T)` for **every** monotone machine `T`. -/
theorem chronDominates_envMixture_env_M [Fintype α] (T : MonoMachine α) :
    ChronDominates (envMixture α) (env (M T)) := by
  obtain ⟨c, hc⟩ := UMachine.exists_code T
  refine ⟨2⁻¹ ^ (Encodable.encode c + 1), pow_ne_zero _ (by norm_num),
    ENNReal.pow_ne_top (by norm_num), fun as es => ?_⟩
  rw [← M_afterHeader_eq T hc]
  exact le_tsum (fun k : ℕ => 2⁻¹ ^ (k + 1) * env (M (afterHeader α k)) as es) (Encodable.encode c)

/-- In particular, `envMixture α` multiplicatively dominates Joint AIXI's `jointEnv U` for every
machine `U`. -/
theorem chronDominates_envMixture_jointEnv [Fintype α] (U : MonoMachine α) :
    ChronDominates (envMixture α) (jointEnv U) :=
  chronDominates_envMixture_env_M U

/-- **Wyeth–Hutter §5 Aside Theorem**: `envMixture α` *also* multiplicatively dominates Hutter's
explicitly causal universal chronological mixture `ξAI α α` (`2505.17882` p. 7:
`ξ^{env(U)} ≥_× env(dual(ξ^AI, π)) = ξ^AI`), making `envMixture` a simultaneous upper bound on both
causal `ξ^AI` and evidential `jointEnv U`. -/
theorem chronDominates_envMixture_ξAI (α : Type) [Primcodable α] [Fintype α] [Nonempty α] :
    ChronDominates (envMixture α) (ξAI α α) := by
  let πu := uniformPolicy α α
  have hξ_semi : IsChronSemimeasure (ξAI α α) := isChronSemimeasure_ξAI α α
  have hξ_nil : ξAI α α [] [] = 1 := chronM_nil (universalChronMachine α α)
  have hπ_pol : IsPolicy πu := (isPolicyMeasure_uniformPolicy (A := α) (E := α)).isPolicy
  have hπ_lsc : LowerSemicomputable fun p : List α × List α => πu p.1 p.2 :=
    lowerSemicomputable_uniformPolicy
  have hξ_lsc : LowerSemicomputable fun p : List α × List α => ξAI α α p.1 p.2 :=
    lowerSemicomputable_chronM (universalChronMachine α α)
  have hdual_lsc : LowerSemicomputable (dualSeq (ξAI α α) πu) :=
    lowerSemicomputable_dualSeq hξ_lsc hπ_lsc
  have hdual_semi : IsSemimeasure (dualSeq (ξAI α α) πu) :=
    isSemimeasure_dualSeq hξ_semi hπ_pol
  have hdual_nil : dualSeq (ξAI α α) πu [] = 1 := by
    have hπ_nil : πu [] [] = 1 := (isPolicyMeasure_uniformPolicy (A := α) (E := α)).nil
    simp [hξ_nil, hπ_nil]
  obtain ⟨T_ai, hT_ai⟩ := exists_monoMachine_M_eq_of_sum_le hdual_lsc hdual_nil
    fun x => hdual_semi.superadditive x Finset.univ
  obtain ⟨c, hc0, hctop, hdom⟩ := chronDominates_envMixture_env_M T_ai
  refine ⟨c, hc0, hctop, fun as es => ?_⟩
  by_cases hlen : as.length = es.length
  · have hπ_pos : πu as es ≠ 0 := by
      have hcard_ne0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hcard_top : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp only [πu, uniformPolicy]
      exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 hcard_top)
    have heq : env (M T_ai) as es = ξAI α α as es := by
      rw [hT_ai, env_dualSeq hξ_semi hξ_nil hπ_pol hlen hπ_pos]
    simpa [heq] using hdom as es
  · simp [hξ_semi.length_ne hlen]

end Definitions

/-! ## 2. Wyeth–Hutter Theorem 11: Normalised Joint AIXI Learns Deterministic Environments -/

namespace DetEnv

variable {α : Type}

/-- Interleave two infinite streams `a, e : ℕ → α` into a single stream. -/
def interleaveTape (a e : ℕ → α) : ℕ → α :=
  fun n => if n % 2 = 0 then a (n / 2) else e (n / 2)

@[simp] theorem interleaveTape_even (a e : ℕ → α) (t : ℕ) :
    interleaveTape a e (2 * t) = a t := by
  have hmod : (2 * t) % 2 = 0 := by omega
  have hdiv : (2 * t) / 2 = t := by omega
  simp [interleaveTape, hmod, hdiv]

@[simp] theorem interleaveTape_odd (a e : ℕ → α) (t : ℕ) :
    interleaveTape a e (2 * t + 1) = e t := by
  have hmod : (2 * t + 1) % 2 = 1 := by omega
  have hdiv : (2 * t + 1) / 2 = t := by omega
  simp [interleaveTape, hmod, hdiv]

theorem interleaveTape_take_even (a e : ℕ → α) (t : ℕ) :
    seqTake (interleaveTape a e) (2 * t) = interleave (seqTake a t) (seqTake e t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [h2, seqTake_succ, seqTake_succ, ih, interleaveTape_even, interleaveTape_odd,
      seqTake_succ a t, seqTake_succ e t,
      interleave_append_singleton (by simp), List.append_assoc, List.singleton_append]

theorem interleaveTape_take_odd (a e : ℕ → α) (t : ℕ) :
    seqTake (interleaveTape a e) (2 * t + 1) =
      interleave (seqTake a t) (seqTake e t) ++ [a t] := by
  rw [seqTake_succ, interleaveTape_take_even, interleaveTape_even]

/-- A deterministic chronological measure has exactly one percept history of unit mass for
each fixed action history. -/
theorem existsUnique_detTrace [Fintype α] {μ : List α → List α → ℝ≥0∞}
    (hμ : IsChronMeasure μ) (hdet : ∀ as es, μ as es = 0 ∨ μ as es = 1) (as : List α) :
    ∃! es, μ as es = 1 := by
  classical
  have length_eq {u v : List α} (h : μ u v = 1) : u.length = v.length :=
    by_contra fun hn => zero_ne_one ((hμ.length_ne hn).symm.trans h)
  induction as using List.reverseRecOn with
  | nil =>
    exact ⟨[], hμ.nil, fun es h => List.length_eq_zero_iff.mp (length_eq h).symm⟩
  | append_singleton as a ih =>
    obtain ⟨es, hes, hu⟩ := ih
    let f := fun e => μ (as ++ [a]) (es ++ [e])
    have hs : ∑ e, f e = 1 := (hμ.chron_additive as es (length_eq hes) a).trans hes
    obtain ⟨e, he⟩ : ∃ e, f e = 1 := by
      by_contra! hn
      have hz b : f b = 0 := (hdet _ _).resolve_right (hn b)
      simp [hz] at hs
    refine ⟨es ++ [e], he, fun v hv => ?_⟩
    obtain rfl | ⟨pre, b, rfl⟩ := List.eq_nil_or_concat' v
    · simpa using length_eq hv
    have hle := hμ.isChronSemimeasure.append_singleton_le as pre a b
    have hpre := hu pre ((hdet as pre).resolve_left (by rw [hv] at hle; exact fun h => by simp [h] at hle))
    subst pre
    obtain rfl | hne := eq_or_ne b e
    · rfl
    · have hle : f b + f e ≤ ∑ x, f x := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [hs, he, show f b = 1 from hv] at hle
      norm_num at hle

private theorem half_lt_ratio_iff (n d : ℕ) (hd : d ≠ 0) :
    (2⁻¹ : ℝ≥0∞) < n / d ↔ d < 2 * n := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
  rw [show (2⁻¹ : ℝ≥0∞) = 1 / 2 by norm_num,
    ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), div_eq_mul_inv,
    mul_right_comm, ← div_eq_mul_inv,
    ENNReal.lt_div_iff_mul_lt (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul, mul_comm]
  norm_cast

/-- Search jointly over percept words and approximation stages. A half-mass certificate
identifies the unique deterministic percept word without a running-time bound. -/
theorem exists_computable_detTrace [Primcodable α] [Fintype α] {μ : List α → List α → ℝ≥0∞}
    (hμ : IsChronMeasure μ) (hlsc : LowerSemicomputable fun p : List α × List α => μ p.1 p.2)
    (hdet : ∀ as es, μ as es = 0 ∨ μ as es = 1) :
    ∃ trace : List α → List α, Computable trace ∧ trace [] = [] ∧
      (∀ as, (trace as).length = as.length) ∧ (∀ as, μ as (trace as) = 1) ∧
      (∀ as a, trace as <+: trace (as ++ [a])) := by
  obtain ⟨q, hq, hpos, _, hsup⟩ := hlsc.standard
  let trial (as : List α) (k : ℕ) : Option (List α) :=
    let p := (Encodable.decode (α := List α × ℕ) k).getD ([], 0)
    let r := q (as, p.1) p.2
    if r.2 < 2 * r.1 then some p.1 else none
  have hc : Computable₂ trial := by unfold trial; computable_tac
  have hcert (as es : List α) : (∃ k, trial as k = some es) ↔ μ as es = 1 := by
    constructor
    · rintro ⟨k, hk⟩
      let p := (Encodable.decode (α := List α × ℕ) k).getD ([], 0)
      change (if (q (as, p.1) p.2).2 < _ then some p.1 else none) = some es at hk
      split at hk <;> simp_all only [reduceCtorEq, Option.some.injEq]
      rename_i hlt
      subst es
      have hhalf := (half_lt_ratio_iff _ _ (hpos (as, p.1) p.2)).2 hlt
      have hle := le_iSup (fun n => ((q (as, p.1) n).1 : ℝ≥0∞) / (q (as, p.1) n).2) p.2
      rw [← hsup (as, p.1)] at hle
      exact (hdet _ _).resolve_left (fun h => by rw [h] at hle; exact (not_lt_of_ge (by positivity : (0 : ℝ≥0∞) ≤ 2⁻¹)) (hhalf.trans_le hle))
    · intro h
      have hlt : (2⁻¹ : ℝ≥0∞) < μ as es := by rw [h]; norm_num
      change (2⁻¹ : ℝ≥0∞) < (fun p : List α × List α => μ p.1 p.2) (as, es) at hlt
      rw [hsup, lt_iSup_iff] at hlt
      obtain ⟨k, hk⟩ := hlt
      exact ⟨Encodable.encode (es, k), by simp [trial, (half_lt_ratio_iff _ _ (hpos _ k)).1 hk]⟩
  let search as := Nat.rfindOpt (trial as)
  have hd as : (search as).Dom := by
    obtain ⟨es, he, _⟩ := existsUnique_detTrace hμ hdet as
    obtain ⟨k, hk⟩ := (hcert _ _).2 he
    exact Nat.rfindOpt_dom.2 ⟨k, es, hk⟩
  let trace as := (search as).get (hd as)
  have hone as : μ as (trace as) = 1 := (hcert _ _).1 (Nat.rfindOpt_spec (Part.get_mem (hd as)))
  have hlen as : (trace as).length = as.length := by
    by_contra hn
    exact zero_ne_one ((hμ.length_ne (Ne.symm hn)).symm.trans (hone as))
  refine ⟨trace, (Partrec.rfindOpt hc).of_eq (fun as => Part.eq_some_iff.2 (Part.get_mem (hd as))),
    List.length_eq_zero_iff.mp (hlen []), hlen, hone, fun as a => ?_⟩
  obtain h | ⟨es, e, he⟩ := List.eq_nil_or_concat' (trace (as ++ [a]))
  · simpa [h] using hlen (as ++ [a])
  have h₁ := hone (as ++ [a])
  rw [he] at h₁
  have hle := hμ.isChronSemimeasure.append_singleton_le as es a e
  have h₂ := (hdet as es).resolve_left (fun h => by simp [h, h₁] at hle)
  rw [he, (existsUnique_detTrace hμ hdet as).unique (hone as) h₂]
  exact List.prefix_append _ _

end DetEnv

/-- **Wyeth–Hutter Theorem 11 (`2505.17882` §5, *Adversarially learning environments*)**:
For *every* universal monotone machine `U : MonoMachine α`, *every* deterministic
lower-semicomputable chronological probability measure `μ` on a finite alphabet `α`, and *every* infinite action
stream `a : ℕ → α` (even uncomputable or adversarial), there is a unique infinite percept stream
`e : ℕ → α` with `μ (seqTake a t) (seqTake e t) = 1` for all `t`, and along `(a, e)` the
1-step percept prediction of `normJointEnv U` converges to `1` as `t → ∞`. -/
theorem tendsto_normJointEnv_det_env
    {α : Type} [Primcodable α] [Fintype α] [Nonempty α] [DecidableEq α]
    {U : MonoMachine α} (hU : Universal U)
    {μ : List α → List α → ℝ≥0∞} (hμ : IsChronMeasure μ)
    (hlsc : LowerSemicomputable fun p : List α × List α => μ p.1 p.2)
    (hdet : ∀ as es, μ as es = 0 ∨ μ as es = 1)
    (a : ℕ → α) :
    ∃! e : ℕ → α,
      (∀ t, μ (seqTake a t) (seqTake e t) = 1) ∧
      Tendsto (fun t =>
        (normJointEnv U (seqTake a (t + 1)) (seqTake e (t + 1)) /
          normJointEnv U (seqTake a t) (seqTake e t)).toReal)
        atTop (𝓝 1) := by
  obtain ⟨detTrace, hcomp, hnil, hlen_tr, hμ_tr, hpre_tr⟩ :=
    DetEnv.exists_computable_detTrace hμ hlsc hdet
  let e : ℕ → α := fun t => (detTrace (seqTake a (t + 1))).getLastD (a 0)
  have he_take : ∀ t, seqTake e t = detTrace (seqTake a t) := by
    intro t
    induction t with
    | zero => simp [seqTake, hnil]
    | succ t ih =>
      have ha_succ : seqTake a (t + 1) = seqTake a t ++ [a t] := seqTake_succ a t
      have he_succ : seqTake e (t + 1) = seqTake e t ++ [e t] := seqTake_succ e t
      obtain ⟨rest, hrest⟩ := hpre_tr (seqTake a t) (a t)
      have hlen_rest : rest.length = 1 := by
        have := congrArg List.length hrest
        simp only [List.length_append, List.length_singleton, hlen_tr, length_seqTake] at this
        omega
      rcases rest with _ | ⟨b, _ | _⟩
      · simp at hlen_rest
      · have hcat : detTrace (seqTake a (t + 1)) = detTrace (seqTake a t) ++ [b] := by
          rw [ha_succ, ← hrest]
        have heb : e t = b := by
          dsimp only [e]
          rw [hcat, List.getLastD_concat]
        rw [he_succ, ih, heb, hcat]
      · simp at hlen_rest
  refine ⟨e, ⟨fun t => by rw [he_take t]; exact hμ_tr _, ?_⟩, ?_⟩
  case refine_2 =>
    rintro e' ⟨h', _⟩
    funext t
    have heq := (DetEnv.existsUnique_detTrace hμ hdet (seqTake a (t + 1))).unique
      (h' (t + 1)) (he_take (t + 1) ▸ hμ_tr _)
    rw [seqTake_succ, seqTake_succ] at heq
    exact (List.append_singleton_inj.mp heq).2
  -- Build the total computable partial predictor `f` on `List α`:
  let f : List α → Option α := fun x =>
    if x.length % 2 = 1 then some ((detTrace (splitAlt x).1).getLastD (a 0)) else none
  have hf_comp : Computable f := by
    unfold f
    computable_tac [primrec_splitAlt]
  let ω : ℕ → α := DetEnv.interleaveTape a e
  have hsel_odd : ∀ t, f (seqTake ω (2 * t + 1)) = some (ω (2 * t + 1)) := by
    intro t
    have htake := DetEnv.interleaveTape_take_odd a e t
    have hodd_len : (seqTake ω (2 * t + 1)).length % 2 = 1 := by rw [length_seqTake]; omega
    simp only [f, hodd_len, ↓reduceIte, Option.some.injEq]
    rw [htake, splitAlt_interleave_append_action (by simp) (a t)]
    have ha_succ : seqTake a t ++ [a t] = seqTake a (t + 1) := (seqTake_succ a t).symm
    rw [ha_succ]
    exact (DetEnv.interleaveTape_odd a e t).symm
  have hcons : ∀ n b, f (seqTake ω n) = some b → ω n = b := by
    intro n b hfn
    by_cases hmod : n % 2 = 1
    · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
      rw [hsel_odd t] at hfn
      exact Option.some_injective _ hfn
    · simp [f, hmod] at hfn
  have hmono_idx : StrictMono fun t => 2 * t + 1 := fun i j hij => by dsimp; omega
  have hconv := hU.tendsto_normPred_selected_bits hf_comp hcons hmono_idx hsel_odd
  refine hconv.congr fun t => ?_
  have ha_succ : seqTake a (t + 1) = seqTake a t ++ [a t] := seqTake_succ a t
  have he_succ : seqTake e (t + 1) = seqTake e t ++ [e t] := seqTake_succ e t
  dsimp only [ω]
  rw [DetEnv.interleaveTape_take_odd, DetEnv.interleaveTape_odd, ha_succ, he_succ,
    normJointEnv_cond_eq_normPred hU (by simp) (a t) (e t)]

/-! ## 3. Wyeth–Hutter Theorems 6, 7, 8: Failure of Unnormalised Joint AIXI -/

namespace EchoFailure

/-- Echo-doubled tape `ω̄(2n) = ω̄(2n + 1) = a(n)`: every percept equals the action just taken. -/
def echoTape (a : Tape) : Tape := fun i => a (i / 2)

@[simp] theorem echoTape_even (a : Tape) (n : ℕ) : echoTape a (2 * n) = a n := by
  have : (2 * n) / 2 = n := by omega
  simp [echoTape, this]

@[simp] theorem echoTape_odd (a : Tape) (n : ℕ) : echoTape a (2 * n + 1) = a n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [echoTape, this]

theorem echoTape_eq_interleaveTape (a : Tape) : echoTape a = DetEnv.interleaveTape a a := by
  funext i
  simp [echoTape, DetEnv.interleaveTape]

theorem echoTape_take_even (a : Tape) (n : ℕ) :
    (echoTape a).take (2 * n) = interleave (a.take n) (a.take n) := by
  rw [echoTape_eq_interleaveTape]
  exact DetEnv.interleaveTape_take_even a a n

theorem echoTape_take_odd (a : Tape) (n : ℕ) :
    (echoTape a).take (2 * n + 1) = interleave (a.take n) (a.take n) ++ [a n] := by
  rw [echoTape_eq_interleaveTape]
  exact DetEnv.interleaveTape_take_odd a a n

/-- Monotone machine extracting odd-indexed positions `y_1 y_3 y_5 ...` of `U`'s output
(`LHG11` Theorem 12, first helper machine). -/
def oddBitsMachine (U : MonoMachine Bool) : MonoMachine Bool where
  run p := (splitAlt (U.run p)).1
  mono _ _ hpq := splitAlt_fst_mono (U.mono _ _ hpq)
  comp := (Primrec.fst.comp primrec_splitAlt).to_comp.comp U.comp

/-- Duplicate every symbol of a list except keep the final symbol single:
`dupInit [y_1, ..., y_{k-1}, y_k] = [y_1, y_1, ..., y_{k-1}, y_{k-1}, y_k]`
(`LHG11` Theorem 12, second helper machine). -/
def dupInit : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: a :: dupInit (b :: rest)

theorem primrec_dupInit : Primrec dupInit := by
  have heq : ∀ y : List Bool,
      dupInit y = if y = [] then [] else interleave y.dropLast y.dropLast ++ [y.getLastD false] := by
    intro y
    induction y using dupInit.induct with
    | case1 => rfl
    | case2 a => rfl
    | case3 a b rest ih =>
      have hne : b :: rest ≠ [] := by simp
      have hne2 : a :: b :: rest ≠ [] := by simp
      simp only [dupInit, ih, hne, hne2, ↓reduceIte]
      have hdl : (a :: b :: rest).dropLast = a :: (b :: rest).dropLast :=
        List.dropLast_cons_of_ne_nil hne
      have hgl : (a :: b :: rest).getLastD false = (b :: rest).getLastD false := by
        cases rest <;> rfl
      rw [hdl, hgl, interleave]
      rfl
  have hinter : Primrec fun l : List Bool => interleave l l :=
    (show Primrec fun l : List Bool => l.flatMap fun a => [a, a] by primrec_tac).of_eq fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp [interleave, ih]
  exact (show Primrec fun y : List Bool =>
      if y = [] then [] else interleave y.dropLast y.dropLast ++ [y.getLastD false] by
    primrec_tac [hinter, Levin.primrec_dropLast (α := Bool)]).of_eq fun y => (heq y).symm

theorem dupInit_append_singleton (x : List Bool) (a : Bool) :
    dupInit (x ++ [a]) = interleave x x ++ [a] := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => rfl
    | cons c rest =>
      simp only [List.cons_append] at ih ⊢
      rw [dupInit, ih, interleave]
      rfl

theorem dupInit_mono {p q : List Bool} (h : p <+: q) : dupInit p <+: dupInit q := by
  induction p using dupInit.induct generalizing q with
  | case1 => exact List.nil_prefix
  | case2 a =>
    rcases q with _ | ⟨a', _ | ⟨b', rest⟩⟩
    · simp at h
    · obtain ⟨t, ht⟩ := h
      rcases t with _ | _
      · simp at ht; subst ht; exact List.prefix_rfl
      · simp at ht
    · obtain ⟨t, ht⟩ := h
      injection ht with ha _
      subst ha
      exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩
  | case3 a b rest ih =>
    rcases q with _ | ⟨a', _ | ⟨b', qrest⟩⟩
    · simp at h
    · obtain ⟨t, ht⟩ := h; simp at ht
    · obtain ⟨t, ht⟩ := h
      injection ht with ha ht'
      injection ht' with hb hrest
      subst ha; subst hb
      exact List.cons_prefix_cons.2 ⟨rfl, List.cons_prefix_cons.2 ⟨rfl,
        ih ⟨t, congrArg (b :: ·) hrest⟩⟩⟩

theorem length_dupInit_of_ne_nil {y : List Bool} (hy : y ≠ []) :
    (dupInit y).length = 2 * y.length - 1 := by
  rcases List.eq_nil_or_concat' y with rfl | ⟨x, a, rfl⟩
  · exact absurd rfl hy
  · rw [dupInit_append_singleton]
    have hlen : ∀ l : List Bool, (interleave l l).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ l ih => simp [interleave, ih]; omega
    simp [hlen]; omega

/-- If `interleave x x ++ [a, b] <+: dupInit y`, then `y` strictly extends `x ++ [a]`. -/
theorem prefix_dupInit_extends {x y : List Bool} {a b : Bool}
    (h : interleave x x ++ [a, b] <+: dupInit y) :
    ∃ c : Bool, (x ++ [a]) ++ [c] <+: y := by
  have hy_ne : y ≠ [] := by
    rintro rfl; simp [dupInit] at h
  have hlen_inter : ∀ l : List Bool, (interleave l l).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ l ih => simp [interleave, ih]; omega
  have hlen_le := h.length_le
  rw [length_dupInit_of_ne_nil hy_ne, List.length_append, hlen_inter] at hlen_le
  simp only [List.length_cons, List.length_nil] at hlen_le
  have hy_len : x.length + 2 ≤ y.length := by omega
  have hpre_y : y.take (x.length + 2) <+: y := List.take_prefix _ y
  have htake_len : (y.take (x.length + 2)).length = x.length + 2 := List.length_take_of_le hy_len
  -- Split `y.take (x.length + 2)` as `u ++ [a', c]` with `u.length = x.length`:
  let w := y.take (x.length + 2)
  rcases List.eq_nil_or_concat' w with hw0 | ⟨w₁, c, hw1⟩
  · have := congrArg List.length hw0; dsimp [w] at this; omega
  rcases List.eq_nil_or_concat' w₁ with hw10 | ⟨u, a', hw2⟩
  · have := congrArg List.length hw1; rw [hw10] at this; dsimp [w] at this; simp at this; omega
  have hw_eq : w = (u ++ [a']) ++ [c] := by rw [hw1, hw2]
  have hu_len : u.length = x.length := by
    have := htake_len; change w.length = _ at this; rw [hw_eq] at this; simp at this; omega
  have hdup_w : dupInit w <+: dupInit y := dupInit_mono hpre_y
  rw [hw_eq, dupInit_append_singleton, interleave_append_singleton rfl] at hdup_w
  -- Both `interleave x x ++ [a, b]` and `interleave u u ++ [a', a']` have length `2 * x.length + 2`
  -- and are prefixes of `dupInit y`, so they are equal!
  have hpre2 : interleave u u ++ [a', a'] <+: dupInit y := by
    refine List.IsPrefix.trans ?_ hdup_w
    simp [List.append_assoc]
  have heq2 : interleave x x ++ [a, b] = interleave u u ++ [a', a'] :=
    (List.prefix_of_prefix_length_le h hpre2 (by simp [hlen_inter, hu_len])).eq_of_length
      (by simp [hlen_inter, hu_len])
  have hinj_inter : ∀ {l₁ l₂ : List Bool}, interleave l₁ l₁ = interleave l₂ l₂ → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ h0; cases l₂ <;> simp [interleave] at h0; rfl
    | cons d₁ l₁ ih =>
      intro l₂ h0
      cases l₂ with
      | nil => simp [interleave] at h0
      | cons d₂ l₂ =>
        simp only [interleave, List.cons.injEq] at h0
        exact congrArg₂ List.cons h0.1 (ih h0.2.2)
  have ⟨hinter_eq, htail_eq⟩ := List.append_inj heq2 (by simp [hlen_inter, hu_len])
  have hu_eq : x = u := hinj_inter hinter_eq
  have ha_eq : a = a' := by injection htail_eq
  subst hu_eq; subst ha_eq
  exact ⟨c, hw_eq ▸ hpre_y⟩

/-- Monotone machine applying `dupInit` to `U`'s output. -/
def dupInitMachine (U : MonoMachine Bool) : MonoMachine Bool where
  run p := dupInit (U.run p)
  mono _ _ hpq := dupInit_mono (U.mono _ _ hpq)
  comp := primrec_dupInit.to_comp.comp U.comp

/-- Tapes on which `U` outputs `x` and never extends `x` by either `false` or `true`. -/
def Dead (U : MonoMachine Bool) (x : List Bool) : Set Tape :=
  Produces U x \ (Produces U (x ++ [false]) ∪ Produces U (x ++ [true]))

theorem M_eq_add_dead (U : MonoMachine Bool) (x : List Bool) :
    M U (x ++ [false]) + M U (x ++ [true]) + tapeMeasure (Dead U x) = M U x := by
  have hsub : Produces U (x ++ [false]) ∪ Produces U (x ++ [true]) ⊆ Produces U x :=
    Set.union_subset (Produces.mono (List.prefix_append x [false]))
      (Produces.mono (List.prefix_append x [true]))
  have hmeas : MeasurableSet (Produces U (x ++ [false]) ∪ Produces U (x ++ [true])) :=
    (measurableSet_produces U _).union (measurableSet_produces U _)
  have hdisj := Produces.disjoint_singleton U x Bool.false_ne_true
  have hinter : Produces U x ∩ (Produces U (x ++ [false]) ∪ Produces U (x ++ [true])) =
      Produces U (x ++ [false]) ∪ Produces U (x ++ [true]) :=
    Set.inter_eq_self_of_subset_right hsub
  have hsplit := measure_inter_add_sdiff (μ := tapeMeasure) (Produces U x) hmeas
  rw [hinter, measure_union hdisj (measurableSet_produces U _)] at hsplit
  exact hsplit

end EchoFailure

/-- Quantitative Hutter–Muchnik / LHG11 Theorem 12 leak bound on the echo-doubled tape
`echoTape (hmSeq U)`: for every universal `U`, there is `K : ℕ` such that at every `n` with
`hmSeq U (n + 1) = false`, `M U` leaks at least fraction `2⁻¹ ^ K` at odd step `2 * n + 1`. -/
theorem exists_echo_hmSeq_leak
    {U : MonoMachine Bool} (hU : Universal U) :
    ∃ K : ℕ, ∀ n, hmSeq U (n + 1) = false →
      SOA.Solomonoff.cond U ((EchoFailure.echoTape (hmSeq U)).take (2 * n + 1)) [false] +
        SOA.Solomonoff.cond U ((EchoFailure.echoTape (hmSeq U)).take (2 * n + 1)) [true] +
          2⁻¹ ^ K ≤ 1 := by
  obtain ⟨k, hk⟩ := hU.exists_M_hmWord_add_le
  obtain ⟨w₁, hw₁⟩ := hU (EchoFailure.oddBitsMachine U)
  obtain ⟨w₂, hw₂⟩ := hU (EchoFailure.dupInitMachine U)
  refine ⟨w₂.length + k + w₁.length, fun n hn => ?_⟩
  let α := hmSeq U
  let x := α.take (n + 1)
  let z := (EchoFailure.echoTape α).take (2 * n + 1)
  have hx_hm : x = hmWord U (n + 1) := hmSeq_take U (n + 1)
  have hz_eq : z = interleave (α.take n) (α.take n) ++ [α n] :=
    EchoFailure.echoTape_take_odd α n
  have hx_eq : x = α.take n ++ [α n] := Tape.take_succ α n
  -- 1. `2⁻¹ ^ w₁.length * M U z ≤ M U x` via `oddBitsMachine`:
  have hodd_dom : 2⁻¹ ^ w₁.length * M U z ≤ M U x := by
    refine le_trans (mul_le_mul_right ?_ _) (hw₁.dominates x)
    apply measure_mono
    rintro ω ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 := splitAlt_fst_mono hm
    rw [hz_eq, splitAlt_interleave_append_action (by simp), ← hx_eq] at h1
    exact h1
  -- 2. `2⁻¹ ^ k * M U x ≤ tapeMeasure (Dead U x)` at `hmSeq U (n + 1) = false`:
  have hdead_x : 2⁻¹ ^ k * M U x ≤ tapeMeasure (EchoFailure.Dead U x) := by
    have hleak : M U (x ++ [false]) + M U (x ++ [true]) + 2⁻¹ ^ k * M U x ≤
        M U (x ++ [false]) + M U (x ++ [true]) + tapeMeasure (EchoFailure.Dead U x) := by
      have h0 := hk (n + 1) hn
      rw [← hx_hm] at h0
      exact h0.trans_eq (EchoFailure.M_eq_add_dead U x).symm
    have hfin : M U (x ++ [false]) + M U (x ++ [true]) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨M_ne_top U _, M_ne_top U _⟩
    exact (ENNReal.add_le_add_iff_left hfin).1 hleak
  -- 3. `2⁻¹ ^ w₂.length * tapeMeasure (Dead U x) ≤ tapeMeasure (Dead U z)` via `dupInitMachine`:
  have hdead_meas : MeasurableSet (EchoFailure.Dead U x) :=
    (measurableSet_produces U x).diff
      ((measurableSet_produces U _).union (measurableSet_produces U _))
  have hdead_z : 2⁻¹ ^ w₂.length * tapeMeasure (EchoFailure.Dead U x) ≤
      tapeMeasure (EchoFailure.Dead U z) := by
    rw [← tapeMeasure_take_eq_shift_mem rfl hdead_meas]
    apply measure_mono
    rintro ω ⟨htake_w, hprod_x, hnot_ext⟩
    have hprep := Tape.prepend_shift_of_take_eq htake_w
    constructor
    · -- `ω ∈ Produces U z`:
      have hdup_x : ω ∈ Produces U z := by
        have hT : Tape.shift w₂.length ω ∈ Produces (EchoFailure.dupInitMachine U) z := by
          obtain ⟨m, hm⟩ := hprod_x
          refine ⟨m, ?_⟩
          have hd := EchoFailure.dupInit_mono hm
          rw [hx_eq, EchoFailure.dupInit_append_singleton, ← hz_eq] at hd
          exact hd
        have hsim := (hw₂ (Tape.shift w₂.length ω) z).2 hT
        rwa [hprep] at hsim
      exact hdup_x
    · -- `ω ∉ Produces U (z ++ [false]) ∪ Produces U (z ++ [true])`:
      intro hext
      have hhas_b : ∃ b : Bool, ω ∈ Produces U (z ++ [b]) := by
        rcases hext with hf | ht
        · exact ⟨false, hf⟩
        · exact ⟨true, ht⟩
      obtain ⟨b, hb⟩ := hhas_b
      have hT_b : Tape.shift w₂.length ω ∈ Produces (EchoFailure.dupInitMachine U) (z ++ [b]) := by
        refine (hw₂ (Tape.shift w₂.length ω) (z ++ [b])).1 ?_
        rwa [hprep]
      obtain ⟨m, hm⟩ := hT_b
      rw [hz_eq, List.append_assoc, List.singleton_append] at hm
      obtain ⟨c, hc⟩ := EchoFailure.prefix_dupInit_extends hm
      rw [← hx_eq] at hc
      cases c
      · exact hnot_ext (.inl ⟨m, hc⟩)
      · exact hnot_ext (.inr ⟨m, hc⟩)
  -- Combine (1), (2), (3):
  have hcomb : 2⁻¹ ^ (w₂.length + k + w₁.length) * M U z ≤ tapeMeasure (EchoFailure.Dead U z) := by
    calc 2⁻¹ ^ (w₂.length + k + w₁.length) * M U z
        = 2⁻¹ ^ w₂.length * (2⁻¹ ^ k * (2⁻¹ ^ w₁.length * M U z)) := by
          rw [pow_add, pow_add]; ac_rfl
      _ ≤ 2⁻¹ ^ w₂.length * (2⁻¹ ^ k * M U x) :=
          mul_le_mul_right (mul_le_mul_right hodd_dom _) _
      _ ≤ 2⁻¹ ^ w₂.length * tapeMeasure (EchoFailure.Dead U x) :=
          mul_le_mul_right hdead_x _
      _ ≤ tapeMeasure (EchoFailure.Dead U z) := hdead_z
  have hsum_z : M U (z ++ [false]) + M U (z ++ [true]) +
      2⁻¹ ^ (w₂.length + k + w₁.length) * M U z ≤ M U z := by
    calc M U (z ++ [false]) + M U (z ++ [true]) + 2⁻¹ ^ (w₂.length + k + w₁.length) * M U z
        ≤ M U (z ++ [false]) + M U (z ++ [true]) + tapeMeasure (EchoFailure.Dead U z) :=
          add_le_add le_rfl hcomb
      _ = M U z := EchoFailure.M_eq_add_dead U z
  have hz0 : (M U z) ≠ 0 := (hU.M_pos z).ne'
  have hzt : M U z ≠ ⊤ := M_ne_top U z
  rw [SOA.Solomonoff.cond, SOA.Solomonoff.cond]
  calc M U (z ++ [false]) / M U z + M U (z ++ [true]) / M U z +
        2⁻¹ ^ (w₂.length + k + w₁.length)
      = (M U (z ++ [false]) + M U (z ++ [true]) +
          2⁻¹ ^ (w₂.length + k + w₁.length) * M U z) / M U z := by
        rw [ENNReal.add_div, ENNReal.add_div, mul_div_assoc, ENNReal.div_self hz0 hzt, mul_one]
    _ ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hsum_z)

private theorem frequently_succ_of_frequently {p : ℕ → Prop} (h : ∃ᶠ n in atTop, p n) :
    ∃ᶠ n in atTop, p (n+1) := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨m, hm, hp⟩ := Filter.frequently_atTop.1 h (N+1)
  exact ⟨m-1, by omega, by rwa [show m-1+1=m by omega]⟩

/-- **Wyeth–Hutter Theorem 6 (`2505.17882` §5, *Adversarial non-convergence of `ξ_U`*)**:
For *every* universal monotone machine `U`, there exists an infinite binary sequence `ω : Tape`
whose action stream `n ↦ ω (2 * n)` is Martin-Löf random for `tapeMeasure` and whose percepts satisfy
`ω (2 * n + 1) = ω (2 * n)` for all `n`, yet `cond U (ω.take (2 * n + 1)) [ω (2 * n + 1)]` fails
to converge to `1`. -/
theorem exists_echo_not_tendsto_cond
    {U : MonoMachine Bool} (hU : Universal U) :
    ∃ ω : Tape,
      IsMLRandom tapeMeasure (fun n => ω (2 * n)) ∧
      (∀ n, ω (2 * n + 1) = ω (2 * n)) ∧
      ¬ Tendsto (fun n => (SOA.Solomonoff.cond U (ω.take (2 * n + 1)) [ω (2 * n + 1)]).toReal)
        atTop (𝓝 1) := by
  let ω := EchoFailure.echoTape (hmSeq U)
  have hact : (fun n => ω (2 * n)) = hmSeq U := by funext n; simp [ω]
  refine ⟨ω, hact ▸ hU.isMLRandom_hmSeq, fun n => by simp [ω], fun hconv => ?_⟩
  obtain ⟨K, hK⟩ := exists_echo_hmSeq_leak hU
  have hfreq : ∃ᶠ n in atTop, hmSeq U (n + 1) = false := frequently_succ_of_frequently hU.frequently_hmSeq_eq_false
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ K := by positivity
  have hev := hconv.eventually (lt_mem_nhds (sub_lt_self 1 hpos))
  obtain ⟨n, hn_false, hgt⟩ := (hfreq.and_eventually hev).exists
  have hleak := hK n hn_false
  have hle_b : SOA.Solomonoff.cond U (ω.take (2 * n + 1)) [ω (2 * n + 1)] + 2⁻¹ ^ K ≤ 1 := by
    refine le_trans (add_le_add_left ?_ _) hleak
    cases ω (2 * n + 1)
    · exact le_self_add
    · exact le_add_self
  have htop := ne_top_of_le_ne_top ENNReal.one_ne_top
    (cond_le_one U (ω.take (2 * n + 1)) [ω (2 * n + 1)])
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle_b
  rw [ENNReal.toReal_add htop (by simp), ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_one] at hreal
  norm_num at hreal hgt
  linarith

/-- **Wyeth–Hutter Theorem 7 (`2505.17882` §5, *Adversarial non-convergence of `ξ^U`*)**:
For *every* universal monotone machine `U`, there exists a Martin-Löf random action sequence
`a : Tape` (`a = hmSeq U`) such that `(jointEnv U (a.take t) (a.take t)).toReal → 0` as `t → ∞`. -/
theorem exists_mlRandom_tendsto_jointEnv_echo_zero
    {U : MonoMachine Bool} (hU : Universal U) :
    ∃ a : Tape, IsMLRandom tapeMeasure a ∧
      Tendsto (fun t => (jointEnv U (a.take t) (a.take t)).toReal) atTop (𝓝 0) := by
  let a := hmSeq U
  obtain ⟨K, hK⟩ := exists_echo_hmSeq_leak hU
  refine ⟨a, hU.isMLRandom_hmSeq, ?_⟩
  let hits (t : ℕ) : Finset ℕ := (Finset.range t).filter fun n => decide (a (n + 1) = false)
  let r : ℝ := 1 - (2⁻¹ : ℝ) ^ K
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    have : ((2⁻¹ : ℝ) ^ K) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hr_lt_one : r < 1 := by
    dsimp [r]
    have : (0 : ℝ) < (2⁻¹ : ℝ) ^ K := by positivity
    linarith
  have hbound : ∀ t : ℕ, (jointEnv U (a.take t) (a.take t)).toReal ≤ r ^ (hits t).card := by
    intro t
    induction t with
    | zero =>
      change (env (M U) [] []).toReal ≤ r ^ (hits 0).card
      simp [hits]
    | succ t ih =>
      have hstep : jointEnv U (a.take (t + 1)) (a.take (t + 1)) =
          jointEnv U (a.take t) (a.take t) *
            SOA.Solomonoff.cond U ((EchoFailure.echoTape a).take (2 * t + 1)) [a t] := by
        rw [Tape.take_succ, jointEnv, env_append_singleton _ (by simp) (a t) (a t),
          EchoFailure.echoTape_take_odd, SOA.Solomonoff.cond]
        simp [List.append_assoc]
      have hje_top : jointEnv U (a.take t) (a.take t) ≠ ⊤ :=
        (isChronSemimeasure_jointEnv U).ne_top _ _
      have hc_le1 : SOA.Solomonoff.cond U ((EchoFailure.echoTape a).take (2 * t + 1)) [a t] ≤ 1 :=
        cond_le_one U _ _
      have hc_top : SOA.Solomonoff.cond U ((EchoFailure.echoTape a).take (2 * t + 1)) [a t] ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top hc_le1
      rw [hstep, ENNReal.toReal_mul]
      by_cases hat : a (t + 1) = false
      · have hhits_succ : (hits (t + 1)).card = (hits t).card + 1 := by
          dsimp [hits]
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left (by simp [hat]),
            Finset.card_insert_of_notMem (by simp)]
        have hleak := hK t hat
        have hle_b : SOA.Solomonoff.cond U ((EchoFailure.echoTape a).take (2 * t + 1)) [a t] +
            2⁻¹ ^ K ≤ 1 := by
          refine le_trans (add_le_add_left ?_ _) hleak
          cases a t
          · exact le_self_add
          · exact le_add_self
        have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle_b
        rw [ENNReal.toReal_add hc_top (by simp), ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat, ENNReal.toReal_one] at hreal
        have hc_le_r : (SOA.Solomonoff.cond U ((EchoFailure.echoTape a).take (2 * t + 1)) [a t]).toReal ≤ r := by
          dsimp [r]; linarith
        rw [hhits_succ, pow_succ]
        exact mul_le_mul ih hc_le_r ENNReal.toReal_nonneg (pow_nonneg hr_nonneg _)
      · have hhits_eq : hits (t + 1) = hits t := by
          dsimp [hits]
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (by simp [hat])]
        have hc_real_le1 :
            (SOA.Solomonoff.cond U ((EchoFailure.echoTape a).take (2 * t + 1)) [a t]).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc_le1
        rw [hhits_eq]
        exact (mul_le_mul ih hc_real_le1 ENNReal.toReal_nonneg (pow_nonneg hr_nonneg _)).trans
          (by rw [mul_one])
  -- Show `(hits t).card → ∞` as `t → ∞`:
  have hfreq : ∃ᶠ n in atTop, a (n + 1) = false := frequently_succ_of_frequently hU.frequently_hmSeq_eq_false
  have hcard_atTop : Tendsto (fun t => (hits t).card) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    induction M with
    | zero => exact Filter.Eventually.of_forall fun _ => Nat.zero_le _
    | succ M ih =>
      rw [Filter.eventually_atTop] at ih ⊢
      obtain ⟨T₀, hT₀⟩ := ih
      obtain ⟨n, hn_ge, hn_false⟩ := Filter.frequently_atTop.1 hfreq T₀
      refine ⟨n + 1, fun t ht => ?_⟩
      have hsub1 : hits T₀ ⊆ hits n :=
        Finset.filter_subset_filter _ (Finset.range_mono hn_ge)
      have hmem_n : n ∈ hits (n + 1) := by
        simp [hits, hn_false]
      have hnotmem : n ∉ hits n := by simp [hits]
      have hins : insert n (hits n) ⊆ hits t := by
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hjn
        · simp only [hits, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by simp [hn_false]⟩
        · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega)) hjn
      have h1 := hT₀ T₀ le_rfl
      have h2 := Finset.card_le_card hsub1
      have h3 := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hnotmem] at h3
      omega
  have hpow0 : Tendsto (fun t => r ^ (hits t).card) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).comp hcard_atTop
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbound hpow0

/-- **Wyeth–Hutter Theorem 8 (`2505.17882` §5: `ξ^U ≱_× ξ^AI`)**:
For *every* universal monotone machine `U`, Joint AIXI's belief distribution `jointEnv U` fails to
multiplicatively dominate Hutter's universal chronological mixture `ξAI Bool Bool`. -/
theorem not_chronDominates_jointEnv_ξAI
    {U : MonoMachine Bool} (hU : Universal U) :
    ¬ ChronDominates (jointEnv U) (ξAI Bool Bool) := by
  rintro ⟨c₁, hc₁_0, hc₁_top, hdom₁⟩
  obtain ⟨c₂, hc₂_0, hc₂_top, hdom₂⟩ := ξAI_dominates
    (isChronMeasure_echoEnv (A := Bool)).isChronSemimeasure
    lowerSemicomputable_echoEnv
  obtain ⟨a, _, hzero⟩ := exists_mlRandom_tendsto_jointEnv_echo_zero hU
  have hc_pos : 0 < (c₁ * c₂).toReal :=
    ENNReal.toReal_pos (mul_ne_zero hc₁_0 hc₂_0) (ENNReal.mul_ne_top hc₁_top hc₂_top)
  have hev := hzero.eventually (gt_mem_nhds hc_pos)
  obtain ⟨t, hlt⟩ := hev.exists
  have hecho1 : echoEnv Bool (a.take t) (a.take t) = 1 := by simp [echoEnv]
  have hlow : c₁ * c₂ ≤ jointEnv U (a.take t) (a.take t) := by
    calc c₁ * c₂ = c₁ * (c₂ * echoEnv Bool (a.take t) (a.take t)) := by rw [hecho1, mul_one]
      _ ≤ c₁ * ξAI Bool Bool (a.take t) (a.take t) := mul_le_mul_right (hdom₂ _ _) _
      _ ≤ jointEnv U (a.take t) (a.take t) := hdom₁ _ _
  have hlow_real := ENNReal.toReal_mono ((isChronSemimeasure_jointEnv U).ne_top _ _) hlow
  linarith

/-! ## 4. Wyeth–Hutter Footnote 2 (`2505.17882` p. 5): `env (M T)` is Not Lower Semicomputable -/

namespace HaltEnv

/-- Repeating `(true, false)` block `[true, false]^k` of length `2 * k`. -/
def tfPairs (k : ℕ) : List Bool :=
  (List.replicate k [true, false]).flatten

@[simp] theorem tfPairs_zero : tfPairs 0 = [] := rfl

theorem tfPairs_succ (k : ℕ) : tfPairs (k + 1) = tfPairs k ++ [true, false] := by
  simp [tfPairs, List.replicate_succ', List.flatten_append]

theorem length_tfPairs (k : ℕ) : (tfPairs k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tfPairs_succ, List.length_append, ih]; simp; omega

theorem interleave_replicate_true_false (k : ℕ) :
    interleave (List.replicate k true) (List.replicate k false) = tfPairs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.replicate_succ',
      interleave_append_singleton (by simp) true false, ih, tfPairs_succ]

/-- Run function of the halting-diagonalisation monotone machine on `p : List Bool`:
parses `p` as `1^k` (before delimiter `0`, streaming `tfPairs k`) or `1^k 0 ++ r`:
* if `r = []`, outputs `tfPairs k`;
* if `r = false :: _`, outputs `tfPairs k ++ [false, false]`;
* if `r = true :: tail`, outputs `tfPairs k ++ [false, true]` if
  `(Code.evaln tail.length (ofNat Code k) 0).isSome`, and `tfPairs k` otherwise. -/
def haltRun (p : List Bool) : List Bool :=
  let k := (p.takeWhile (· == true)).length
  if k < p.length then
    let r := p.drop (k + 1)
    match r with
    | [] => tfPairs k
    | false :: _ => tfPairs k ++ [false, false]
    | true :: tail =>
      if (Code.evaln tail.length (Denumerable.ofNat Code k) 0).isSome then
        tfPairs k ++ [false, true]
      else
        tfPairs k
  else tfPairs k

theorem primrec_tfPairs : Primrec tfPairs := by
  unfold tfPairs
  primrec_tac

private def takeTrueLen (p : List Bool) : ℕ :=
  (p.takeWhile (· == true)).length

private theorem primrec_takeTrueLen : Primrec takeTrueLen :=
  Primrec.list_length.comp (Primrec.list_takeWhile (show Primrec fun b : Bool => b == true by primrec_tac))

theorem primrec_haltRun : Primrec haltRun := by
  have hr : Primrec fun p : List Bool => p.drop (takeTrueLen p + 1) := by
    primrec_tac [primrec_takeTrueLen]
  have htf : Primrec fun p : List Bool => tfPairs (takeTrueLen p) := by
    primrec_tac [primrec_tfPairs, primrec_takeTrueLen]
  have hbranch_cons : Primrec₂ fun (p : List Bool) (bt : Bool × List Bool) =>
      if bt.1 = false then
        tfPairs (takeTrueLen p) ++ [false, false]
      else if (Code.evaln bt.2.length (Denumerable.ofNat Code (takeTrueLen p)) 0).isSome then
        tfPairs (takeTrueLen p) ++ [false, true]
      else
        tfPairs (takeTrueLen p) := by
    primrec_tac [primrec_tfPairs, primrec_takeTrueLen]
  have hin : Primrec fun p : List Bool =>
      match p.drop (takeTrueLen p + 1) with
      | [] => tfPairs (takeTrueLen p)
      | b :: tail =>
        if b = false then tfPairs (takeTrueLen p) ++ [false, false]
        else if (Code.evaln tail.length (Denumerable.ofNat Code (takeTrueLen p)) 0).isSome then
          tfPairs (takeTrueLen p) ++ [false, true]
        else tfPairs (takeTrueLen p) :=
    (Primrec.list_casesOn hr htf hbranch_cons).of_eq fun p => by
      rcases p.drop (takeTrueLen p + 1) with _ | ⟨_ | _, _⟩ <;> rfl
  exact (Primrec.ite (Primrec.nat_lt.comp primrec_takeTrueLen Primrec.list_length) hin htf).of_eq
    fun p => by
      unfold haltRun takeTrueLen
      dsimp only
      split_ifs with hlt
      · rcases p.drop ((p.takeWhile (· == true)).length + 1) with _ | ⟨_ | _, _⟩ <;> rfl
      · rfl

theorem takeWhile_true_header_append (k : ℕ) (r : List Bool) :
    ((UMachine.header k ++ r).takeWhile (· == true)).length = k := by
  induction k with
  | zero => simp [UMachine.header]
  | succ k ih =>
    simp only [UMachine.header, List.replicate_succ, List.cons_append, List.takeWhile_cons] at ih ⊢
    simp

theorem haltRun_replicate_true (k : ℕ) : haltRun (List.replicate k true) = tfPairs k := by
  simp [haltRun]

theorem tfPairs_mono {m n : ℕ} (h : m ≤ n) : tfPairs m <+: tfPairs n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    rw [Nat.add_succ, tfPairs_succ]
    exact ih.trans (List.prefix_append _ _)

theorem tfPairs_getElem?_even {k j : ℕ} (h : j < k) :
    (tfPairs k)[2 * j]? = some true := by
  obtain ⟨d, rfl⟩ : ∃ d, k = (j + 1) + d := ⟨k - (j + 1), by omega⟩
  clear h
  induction d with
  | zero =>
    rw [Nat.add_zero, tfPairs_succ, List.getElem?_append_right (by rw [length_tfPairs])]
    simp [length_tfPairs]
  | succ d ih =>
    rw [Nat.add_succ, tfPairs_succ, List.getElem?_append_left (by rw [length_tfPairs]; omega)]
    exact ih

theorem haltRun_header_append (k : ℕ) (r : List Bool) :
    haltRun (UMachine.header k ++ r) =
      match r with
      | [] => tfPairs k
      | false :: _ => tfPairs k ++ [false, false]
      | true :: tail =>
        if (Code.evaln tail.length (Denumerable.ofNat Code k) 0).isSome then
          tfPairs k ++ [false, true]
        else
          tfPairs k := by
  have hk := takeWhile_true_header_append k r
  have hlen : (UMachine.header k ++ r).length = k + 1 + r.length := by
    simp [UMachine.header]; omega
  have hlt : k < (UMachine.header k ++ r).length := by omega
  have hdrop : (UMachine.header k ++ r).drop (k + 1) = r := by
    have hhead_len : (UMachine.header k).length = k + 1 := by simp [UMachine.header]
    rw [← hhead_len, List.drop_left]
  unfold haltRun
  dsimp only
  rw [hk, ite_eq_left hlt, hdrop]

/-- Every bit string `p` is either `1^k` (`replicate p.length true`) or `header k ++ r`. -/
theorem eq_replicate_or_header_append :
    ∀ p : List Bool,
      p = List.replicate p.length true ∨ ∃ k r, p = UMachine.header k ++ r
  | [] => .inl rfl
  | false :: r => .inr ⟨0, r, rfl⟩
  | true :: p => by
    rcases eq_replicate_or_header_append p with hp | ⟨k, r, rfl⟩
    · refine .inl ?_
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) hp
    · exact .inr ⟨k + 1, r, by simp [UMachine.header, List.replicate_succ]⟩

theorem header_prefix_inj {k₁ k₂ : ℕ} {r₁ r₂ : List Bool}
    (h : UMachine.header k₁ ++ r₁ <+: UMachine.header k₂ ++ r₂) :
    k₁ = k₂ ∧ r₁ <+: r₂ := by
  obtain ⟨t, ht⟩ := h
  rw [List.append_assoc] at ht
  have hk : k₁ = k₂ := by
    have h1 := takeWhile_true_header_append k₁ (r₁ ++ t)
    have h2 := takeWhile_true_header_append k₂ r₂
    rw [ht] at h1
    exact h1.symm.trans h2
  subst hk
  exact ⟨rfl, ⟨t, List.append_cancel_left ht⟩⟩

theorem tfPairs_prefix_haltRun_header (k : ℕ) (r : List Bool) :
    tfPairs k <+: haltRun (UMachine.header k ++ r) := by
  rw [haltRun_header_append]
  rcases r with _ | ⟨_ | _, _⟩
  · exact List.prefix_rfl
  · exact List.prefix_append _ _
  · dsimp only
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_rfl

theorem haltRun_mono (p q : List Bool) (hpq : p <+: q) : haltRun p <+: haltRun q := by
  rcases eq_replicate_or_header_append p with hp | ⟨k₁, r₁, rfl⟩
  · rcases eq_replicate_or_header_append q with hq | ⟨k₂, r₂, rfl⟩
    · have hlen := hpq.length_le
      rw [hp, hq, haltRun_replicate_true, haltRun_replicate_true]
      exact tfPairs_mono hlen
    · have hpk : p.length ≤ k₂ := by
        by_contra hgt
        push Not at hgt
        obtain ⟨t, ht⟩ := hpq
        have hp_get : p[k₂]? = some true := by
          conv_lhs => rw [hp]
          rw [List.getElem?_replicate, ite_eq_left hgt]
        have hq_get : (UMachine.header k₂ ++ r₂)[k₂]? = some false := by
          simp only [UMachine.header, List.append_assoc]
          rw [List.getElem?_append_right (by simp)]
          simp
        have hget := congrArg (fun l : List Bool => l[k₂]?) ht
        rw [List.getElem?_append_left hgt, hp_get, hq_get] at hget
        simp at hget
      rw [hp, haltRun_replicate_true]
      exact (tfPairs_mono hpk).trans (tfPairs_prefix_haltRun_header k₂ r₂)
  · rcases eq_replicate_or_header_append q with hq | ⟨k₂, r₂, rfl⟩
    · exfalso
      obtain ⟨t, ht⟩ := hpq
      have hfalse : false ∈ q := by rw [← ht]; simp [UMachine.header]
      rw [hq] at hfalse
      simp at hfalse
    · obtain ⟨rfl, hr⟩ := header_prefix_inj hpq
      rw [haltRun_header_append, haltRun_header_append]
      rcases r₁ with _ | ⟨_ | _, tail₁⟩
      · rcases r₂ with _ | ⟨_ | _, tail₂⟩
        · exact List.prefix_rfl
        · exact List.prefix_append _ _
        · dsimp only
          split_ifs
          · exact List.prefix_append _ _
          · exact List.prefix_rfl
      · obtain ⟨t, rfl⟩ := hr
        exact List.prefix_rfl
      · obtain ⟨t, ht⟩ := hr
        rcases r₂ with _ | ⟨b₂, tail₂⟩
        · simp at ht
        injection ht with hb htail
        subst hb
        dsimp only
        by_cases hs₁ : (Code.evaln tail₁.length (Denumerable.ofNat Code k₁) 0).isSome = true
        · have hlen_le : tail₁.length ≤ tail₂.length := by rw [← htail]; simp
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs₁
          have hv₂ := Code.evaln_mono hlen_le (Option.mem_def.2 hv)
          have hs₂ : (Code.evaln tail₂.length (Denumerable.ofNat Code k₁) 0).isSome = true := by
            rw [Option.mem_def.1 hv₂]; rfl
          rw [ite_eq_left hs₁, ite_eq_left hs₂]
        · rw [ite_eq_right hs₁]
          split_ifs
          · exact List.prefix_append _ _
          · exact List.prefix_rfl

/-- Explicit halting-witness monotone machine (`2505.17882` Footnote 2). -/
def haltEnvMachine : MonoMachine Bool where
  run := haltRun
  mono := haltRun_mono
  comp := primrec_haltRun.to_comp

theorem haltRun_header_prefix_false (k : ℕ) (r : List Bool) :
    ∃ s : List Bool, haltRun (UMachine.header k ++ r) <+: tfPairs k ++ false :: s := by
  rw [haltRun_header_append]
  rcases r with _ | ⟨_ | _, _⟩
  · exact ⟨[], List.prefix_append _ _⟩
  · exact ⟨[false], List.prefix_rfl⟩
  · dsimp only
    split_ifs
    · exact ⟨[true], List.prefix_rfl⟩
    · exact ⟨[], List.prefix_append _ _⟩

theorem produces_tfPairs_append_true (j : ℕ) :
    Produces haltEnvMachine (tfPairs j ++ [true]) =
      {ω : Tape | ω.take (j + 1) = List.replicate (j + 1) true} ∧
    Produces haltEnvMachine (tfPairs (j + 1)) =
      {ω : Tape | ω.take (j + 1) = List.replicate (j + 1) true} := by
  have hsub1 : Produces haltEnvMachine (tfPairs (j + 1)) ⊆
      Produces haltEnvMachine (tfPairs j ++ [true]) := by
    refine Produces.mono ?_
    rw [tfPairs_succ]
    exact ⟨[false], by simp [List.append_assoc]⟩
  have hsub2 : Produces haltEnvMachine (tfPairs j ++ [true]) ⊆
      {ω : Tape | ω.take (j + 1) = List.replicate (j + 1) true} := by
    rintro ω ⟨n, hn⟩
    change tfPairs j ++ [true] <+: haltRun (ω.take n) at hn
    rcases eq_replicate_or_header_append (ω.take n) with hrep | ⟨k, r, hkr⟩
    · rw [hrep, haltRun_replicate_true] at hn
      have hlen_le := hn.length_le
      rw [List.length_append, length_tfPairs, length_tfPairs, Tape.length_take] at hlen_le
      simp only [List.length_singleton] at hlen_le
      have hjn : j + 1 ≤ n := by omega
      have hpre : List.replicate (j + 1) true <+: ω.take n := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjn
        have hrep2 : ω.take n = List.replicate (j + 1) true ++ List.replicate d true := by
          rw [hrep, Tape.length_take, hd, List.replicate_add]
        rw [hrep2]
        exact List.prefix_append _ _
      have h1 := (Tape.prefix_take_iff (by simp [hjn])).1 hpre
      simpa using h1
    · have hjk : j < k := by
        by_contra hle
        push Not at hle
        obtain ⟨s, hs⟩ := haltRun_header_prefix_false k r
        rw [hkr] at hn
        have hcomb := hn.trans hs
        obtain ⟨t, ht⟩ := hcomb
        have hidx1 : (tfPairs j ++ [true])[2 * k]? = some true := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [List.getElem?_append_right (by rw [length_tfPairs])]
            simp [length_tfPairs]
          · rw [List.getElem?_append_left (by rw [length_tfPairs]; omega)]
            exact tfPairs_getElem?_even hlt
        have hidx2 : (tfPairs k ++ false :: s)[2 * k]? = some false := by
          rw [List.getElem?_append_right (by rw [length_tfPairs])]
          simp [length_tfPairs]
        have hget := congrArg (fun l : List Bool => l[2 * k]?) ht
        rw [List.getElem?_append_left (by rw [List.length_append, length_tfPairs]; simp; omega),
          hidx1, hidx2] at hget
        simp at hget
      have hpre : List.replicate (j + 1) true <+: ω.take n := by
        obtain ⟨d, rfl⟩ : ∃ d, k = (j + 1) + d := ⟨k - (j + 1), by omega⟩
        have hhdr : UMachine.header (j + 1 + d) ++ r =
            List.replicate (j + 1) true ++ (List.replicate d true ++ [false] ++ r) := by
          simp [UMachine.header, List.replicate_add, List.append_assoc]
        rw [hkr, hhdr]
        exact List.prefix_append _ _
      have hlen_n : (List.replicate (j + 1) true).length ≤ n := hpre.length_le.trans_eq (Tape.length_take ω n)
      have h1 := (Tape.prefix_take_iff hlen_n).1 hpre
      simpa using h1
  have hsub3 : {ω : Tape | ω.take (j + 1) = List.replicate (j + 1) true} ⊆
      Produces haltEnvMachine (tfPairs (j + 1)) := by
    intro ω hω
    refine ⟨j + 1, ?_⟩
    change tfPairs (j + 1) <+: haltRun (ω.take (j + 1))
    rw [hω, haltRun_replicate_true]
  exact ⟨Set.Subset.antisymm hsub2 (hsub3.trans hsub1),
    Set.Subset.antisymm (hsub1.trans hsub2) hsub3⟩

theorem env_M_haltEnvMachine_prefix (k : ℕ) :
    env (M haltEnvMachine) (List.replicate k true) (List.replicate k false) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', List.replicate_succ',
      env_append_singleton _ (by simp) true false, ih, one_mul,
      interleave_replicate_true_false, ← tfPairs_succ]
    have ⟨hp1, hp2⟩ := produces_tfPairs_append_true k
    have hm1 : M haltEnvMachine (tfPairs k ++ [true]) = 2⁻¹ ^ (k + 1) := by
      rw [M, hp1, tapeMeasure_take_eq (by simp)]
    have hm2 : M haltEnvMachine (tfPairs (k + 1)) = 2⁻¹ ^ (k + 1) := by
      rw [M, hp2, tapeMeasure_take_eq (by simp)]
    rw [hm1, hm2]
    exact ENNReal.div_self (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

theorem haltRun_eq_of_prefix_tfPairs_false {k n : ℕ} {ω : Tape} {tailOut : List Bool}
    (hn : tfPairs k ++ false :: tailOut <+: haltRun (ω.take n)) :
    ∃ r : List Bool, ω.take n = UMachine.header k ++ r ∧ r ≠ [] ∧
      false :: tailOut <+:
        (match r with
        | [] => []
        | false :: _ => [false, false]
        | true :: tail =>
          if (Code.evaln tail.length (Denumerable.ofNat Code k) 0).isSome then [false, true] else []) := by
  rcases eq_replicate_or_header_append (ω.take n) with hrep | ⟨m, r, hmr⟩
  · exfalso
    rw [hrep, haltRun_replicate_true] at hn
    have hlen_le := hn.length_le
    rw [List.length_append, length_tfPairs, length_tfPairs, Tape.length_take] at hlen_le
    simp only [List.length_cons] at hlen_le
    have hkn : k < n := by omega
    obtain ⟨t, ht⟩ := hn
    have hget := congrArg (fun l : List Bool => l[2 * k]?) ht
    rw [List.getElem?_append_left (by rw [List.length_append, length_tfPairs]; simp),
      List.getElem?_append_right (by rw [length_tfPairs]),
      tfPairs_getElem?_even (by rw [Tape.length_take]; exact hkn)] at hget
    simp [length_tfPairs] at hget
  · have hkm : k = m := by
      by_contra hne
      rw [hmr] at hn
      obtain ⟨s, hs⟩ := haltRun_header_prefix_false m r
      have hcomb := hn.trans hs
      obtain ⟨t, ht⟩ := hcomb
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · have hget := congrArg (fun l : List Bool => l[2 * m]?) ht
        rw [List.getElem?_append_left (by rw [List.length_append, length_tfPairs]; simp; omega),
          List.getElem?_append_left (by rw [length_tfPairs]; omega),
          tfPairs_getElem?_even hlt,
          List.getElem?_append_right (by rw [length_tfPairs])] at hget
        simp [length_tfPairs] at hget
      · exact hne rfl
      · have hget := congrArg (fun l : List Bool => l[2 * k]?) ht
        rw [List.getElem?_append_left (by rw [List.length_append, length_tfPairs]; simp),
          List.getElem?_append_right (by rw [length_tfPairs]),
          List.getElem?_append_left (by rw [length_tfPairs]; omega),
          tfPairs_getElem?_even hgt] at hget
        simp [length_tfPairs] at hget
    subst hkm
    refine ⟨r, hmr, ?_, ?_⟩
    · rintro rfl
      rw [hmr, haltRun_header_append] at hn
      have := hn.length_le
      simp [length_tfPairs] at this
    · rw [hmr, haltRun_header_append] at hn
      rcases r with _ | ⟨_ | _, tail⟩
      · simp at hn; have := hn.length_le; simp at this
      · obtain ⟨t, ht⟩ := hn
        rw [List.append_assoc] at ht
        exact ⟨t, List.append_cancel_left ht⟩
      · dsimp only at hn ⊢
        split_ifs at hn ⊢
        · obtain ⟨t, ht⟩ := hn
          rw [List.append_assoc] at ht
          exact ⟨t, List.append_cancel_left ht⟩
        · exfalso; have := hn.length_le; simp at this

theorem produces_tfPairs_false_false (k : ℕ) :
    Produces haltEnvMachine (tfPairs k ++ [false, false]) =
      {ω : Tape | ω.take (k + 2) = UMachine.header k ++ [false]} := by
  ext ω
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨r, hmr, _, htail⟩ := haltRun_eq_of_prefix_tfPairs_false hn
    rcases r with _ | ⟨_ | _, rtail⟩
    · simp at htail
    · have hpre : UMachine.header k ++ [false] <+: ω.take n :=
        ⟨rtail, by simp [hmr, List.append_assoc]⟩
      have hlen_n : (UMachine.header k ++ [false]).length ≤ n :=
        hpre.length_le.trans_eq (Tape.length_take ω n)
      have h1 := (Tape.prefix_take_iff hlen_n).1 hpre
      simpa [UMachine.header] using h1
    · dsimp only at htail
      split_ifs at htail <;> simp at htail
  · intro hω
    refine ⟨k + 2, ?_⟩
    change tfPairs k ++ [false, false] <+: haltRun (ω.take (k + 2))
    rw [hω, haltRun_header_append]

theorem produces_tfPairs_false (k : ℕ) [Decidable (Code.eval (Denumerable.ofNat Code k) 0).Dom] :
    Produces haltEnvMachine (tfPairs k ++ [false]) =
      if (Code.eval (Denumerable.ofNat Code k) 0).Dom then
        {ω : Tape | ω.take (k + 1) = UMachine.header k}
      else
        {ω : Tape | ω.take (k + 2) = UMachine.header k ++ [false]} := by
  ext ω
  split_ifs with hdom
  · constructor
    · rintro ⟨n, hn⟩
      obtain ⟨r, hmr, _, _⟩ := haltRun_eq_of_prefix_tfPairs_false hn
      have hpre : UMachine.header k <+: ω.take n := ⟨r, hmr.symm⟩
      have hlen_n : (UMachine.header k).length ≤ n :=
        hpre.length_le.trans_eq (Tape.length_take ω n)
      have h1 := (Tape.prefix_take_iff hlen_n).1 hpre
      simpa [UMachine.header] using h1
    · intro hω
      cases hb : ω (k + 1)
      · refine ⟨k + 2, ?_⟩
        have h2 : ω.take (k + 2) = UMachine.header k ++ [false] := by
          rw [Tape.take_succ, hω, hb]
        change tfPairs k ++ [false] <+: haltRun (ω.take (k + 2))
        rw [h2, haltRun_header_append]
        exact ⟨[false], by simp [List.append_assoc]⟩
      · obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hdom
        obtain ⟨s, hs⟩ := Code.evaln_complete.1 hv
        refine ⟨k + 2 + s, ?_⟩
        have hsplit : ω.take (k + 2 + s) = UMachine.header k ++ (true :: (Tape.shift (k + 2) ω).take s) := by
          have h1 := Tape.take_add ω (k + 2) s
          rw [Tape.take_succ ω (k + 1), hω, hb, List.append_assoc] at h1
          exact h1
        change tfPairs k ++ [false] <+: haltRun (ω.take (k + 2 + s))
        rw [hsplit, haltRun_header_append]
        dsimp only
        have hs_some : (Code.evaln ((Tape.shift (k + 2) ω).take s).length
            (Denumerable.ofNat Code k) 0).isSome = true := by
          rw [Tape.length_take, Option.mem_def.1 hs]; rfl
        rw [ite_eq_left hs_some]
        exact ⟨[true], by simp [List.append_assoc]⟩
  · constructor
    · rintro ⟨n, hn⟩
      obtain ⟨r, hmr, _, htail⟩ := haltRun_eq_of_prefix_tfPairs_false hn
      rcases r with _ | ⟨_ | _, rtail⟩
      · simp at htail
      · have hpre : UMachine.header k ++ [false] <+: ω.take n :=
          ⟨rtail, by simp [hmr, List.append_assoc]⟩
        have hlen_n : (UMachine.header k ++ [false]).length ≤ n :=
          hpre.length_le.trans_eq (Tape.length_take ω n)
        have h1 := (Tape.prefix_take_iff hlen_n).1 hpre
        simpa [UMachine.header] using h1
      · dsimp only at htail
        split_ifs at htail with hs
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
          exact absurd (Part.dom_iff_mem.2 ⟨v, Code.evaln_sound hv⟩) hdom
        · simp at htail
    · intro hω
      refine ⟨k + 2, ?_⟩
      change tfPairs k ++ [false] <+: haltRun (ω.take (k + 2))
      rw [hω, haltRun_header_append]
      exact ⟨[false], by simp [List.append_assoc]⟩

/-- Exact formula for `env (M haltEnvMachine)` on `(1^k ++ [0], 0^{k+1})`: `1/2` if code `k` halts
on `0`, and `1` if code `k` diverges on `0`. -/
theorem env_M_haltEnvMachine_halt_iff (k : ℕ) [Decidable (Code.eval (Denumerable.ofNat Code k) 0).Dom] :
    env (M haltEnvMachine) (List.replicate k true ++ [false])
      (List.replicate k false ++ [false]) =
      if (Code.eval (Denumerable.ofNat Code k) 0).Dom then 2⁻¹ else 1 := by
  rw [env_append_singleton _ (by simp) false false, env_M_haltEnvMachine_prefix, one_mul,
    interleave_replicate_true_false]
  have hm_ff : M haltEnvMachine (tfPairs k ++ [false, false]) = 2⁻¹ ^ (k + 2) := by
    rw [M, produces_tfPairs_false_false, tapeMeasure_take_eq (by simp [UMachine.header])]
  rw [hm_ff]
  by_cases hdom : (Code.eval (Denumerable.ofNat Code k) 0).Dom
  · have hm_f : M haltEnvMachine (tfPairs k ++ [false]) = 2⁻¹ ^ (k + 1) := by
      rw [M, produces_tfPairs_false, ite_eq_left hdom,
        tapeMeasure_take_eq (by simp [UMachine.header])]
    rw [hm_f, ite_eq_left hdom, show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_comm,
      ENNReal.mul_div_cancel_right (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))]
  · have hm_f : M haltEnvMachine (tfPairs k ++ [false]) = 2⁻¹ ^ (k + 2) := by
      rw [M, produces_tfPairs_false, ite_eq_right hdom,
        tapeMeasure_take_eq (by simp [UMachine.header])]
    rw [hm_f, ite_eq_right hdom]
    exact ENNReal.div_self (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

end HaltEnv

/-- **Wyeth–Hutter Footnote 2 (`2505.17882` p. 5)**:
There exists an explicit monotone machine `T : MonoMachine Bool` (whose stream semimeasure `M T` is
lower semicomputable) such that the chronological semimeasure `env (M T)` extracted on percept
positions is **not** lower semicomputable. -/
theorem exists_monoMachine_not_lowerSemicomputable_env_M :
    ∃ T : MonoMachine Bool,
      IsChronSemimeasure (env (M T)) ∧
      ¬ LowerSemicomputable (fun p : List Bool × List Bool => env (M T) p.1 p.2) := by
  refine ⟨HaltEnv.haltEnvMachine, isChronSemimeasure_jointEnv HaltEnv.haltEnvMachine, fun hlsc => ?_⟩
  obtain ⟨q, hq, hq_pos, _, hq_sup⟩ := hlsc.standard
  -- Reduce the non-r.e. co-halting predicate `fun c : Code => ¬ (Code.eval c 0).Dom` to `q > 1/2`:
  have hcohalt_re : REPred fun c : Code => ¬ (Code.eval c 0).Dom := by
    let pairOf (c : Code) : List Bool × List Bool :=
      (List.replicate (Encodable.encode c) true ++ [false],
       List.replicate (Encodable.encode c) false ++ [false])
    have hrep_b : ∀ b : Bool, Primrec fun n : ℕ => List.replicate n b := fun b =>
      (Primrec.list_map Primrec.list_range (Primrec.const b).to₂).of_eq
        fun n => by simp [List.map_const']
    have hpair_comp : Computable pairOf :=
      Computable.pair
        (Computable.list_concat.comp ((hrep_b true).to_comp.comp Computable.encode)
          (Computable.const false))
        (Computable.list_concat.comp ((hrep_b false).to_comp.comp Computable.encode)
          (Computable.const false))
    let gtHalf (c : Code) (s : ℕ) : Bool :=
      decide ((q (pairOf c) s).2 < 2 * (q (pairOf c) s).1)
    have hgt_comp : Computable₂ gtHalf := by unfold gtHalf; computable_tac
    have hrfind : Partrec fun c : Code =>
        Nat.rfind (fun s => Part.some (gtHalf c s) : ℕ →. Bool) :=
      Partrec.rfind hgt_comp.partrec₂
    have hdom_iff : ∀ c : Code,
        (Nat.rfind (fun s => Part.some (gtHalf c s) : ℕ →. Bool)).Dom ↔ ¬ (Code.eval c 0).Dom := by
      intro c
      classical
      have henv_c : env (M HaltEnv.haltEnvMachine) (pairOf c).1 (pairOf c).2 =
          if (Code.eval c 0).Dom then 2⁻¹ else 1 := by
        have h := HaltEnv.env_M_haltEnvMachine_halt_iff (Encodable.encode c)
        rwa [Denumerable.ofNat_encode] at h
      have hlt_iff : ∀ s : ℕ,
          gtHalf c s = true ↔
            (2⁻¹ : ℝ≥0∞) < ((q (pairOf c) s).1 : ℝ≥0∞) / (q (pairOf c) s).2 := by
        intro s
        simp only [gtHalf, decide_eq_true_eq]
        exact (DetEnv.half_lt_ratio_iff _ _ (hq_pos _ s)).symm
      refine (Nat.rfind_dom (p := fun s => Part.some (gtHalf c s))).trans ?_
      calc (∃ n, true ∈ Part.some (gtHalf c n) ∧ ∀ {m : ℕ}, m < n → (Part.some (gtHalf c m)).Dom)
          ↔ ∃ n, gtHalf c n = true := by
            simp only [Part.mem_some_iff, Part.some_dom, implies_true, and_true]
            exact exists_congr fun _ => eq_comm
        _ ↔ ∃ n, (2⁻¹ : ℝ≥0∞) < ((q (pairOf c) n).1 : ℝ≥0∞) / (q (pairOf c) n).2 := by
            simp only [hlt_iff]
        _ ↔ (2⁻¹ : ℝ≥0∞) < env (M HaltEnv.haltEnvMachine) (pairOf c).1 (pairOf c).2 := by
            have hsup : env (M HaltEnv.haltEnvMachine) (pairOf c).1 (pairOf c).2 =
                ⨆ n, ((q (pairOf c) n).1 : ℝ≥0∞) / (q (pairOf c) n).2 := hq_sup (pairOf c)
            rw [hsup, lt_iSup_iff]
        _ ↔ ¬ (Code.eval c 0).Dom := by
            rw [henv_c]
            by_cases h : (Code.eval c 0).Dom
            · simp [h]
            · simp [h]
    exact hrfind.dom_re.of_eq hdom_iff
  exact ComputablePred.halting_problem_not_re 0 hcohalt_re

/-! ## 5. Decoupled (`Self-AIXI` / `AIXI`) vs. Coupled Joint Prediction & Self-Dogmatic Trap -/

section DecoupledVsCoupled

/-- Bayesian mixture of chronological environments `∑' i, w_env i * ν i` (AIXI / Self-AIXI's `ξ`). -/
noncomputable def envMix {I A E : Type*} (w_env : I → ℝ≥0∞)
    (ν : I → List A → List E → ℝ≥0∞) (as : List A) (es : List E) : ℝ≥0∞ :=
  ∑' i, w_env i * ν i as es

/-- Bayesian mixture of chronological policies `∑' j, w_pol j * π j` (Catt et al. Self-AIXI's `ζ`). -/
noncomputable def polMix {J A E : Type*} (w_pol : J → ℝ≥0∞)
    (π : J → List A → List E → ℝ≥0∞) (as : List A) (es : List E) : ℝ≥0∞ :=
  ∑' j, w_pol j * π j as es

/-- Decoupled universe mixture `ξ_dual` (`2505.17882` §4; `2511.22226` §3.6 Proposition 3.17):
prior weights factor independently across environments and policies as `w_env i * w_pol j`. -/
noncomputable def decoupledUniverse {I J α : Type*} (w_env : I → ℝ≥0∞) (w_pol : J → ℝ≥0∞)
    (ν : I → List α → List α → ℝ≥0∞) (π : J → List α → List α → ℝ≥0∞) (x : List α) : ℝ≥0∞ :=
  ∑' p : I × J, (w_env p.1 * w_pol p.2) * dualSeq (ν p.1) (π p.2) x

theorem isChronSemimeasure_envMix {I A E : Type*} [Fintype E]
    {w_env : I → ℝ≥0∞} (hw : ∑' i, w_env i ≤ 1)
    {ν : I → List A → List E → ℝ≥0∞} (hν : ∀ i, IsChronSemimeasure (ν i)) :
    IsChronSemimeasure (envMix w_env ν) :=
  isChronSemimeasure_tsum hw hν

theorem isPolicy_polMix {J A E : Type*} [Fintype A]
    {w_pol : J → ℝ≥0∞} (hw : ∑' j, w_pol j ≤ 1)
    {π : J → List A → List E → ℝ≥0∞} (hπ : ∀ j, IsPolicy (π j)) :
    IsPolicy (polMix w_pol π) where
  nil_le := by
    calc ∑' j, w_pol j * π j [] []
        ≤ ∑' j, w_pol j * 1 := tsum_le_tsum fun j => mul_le_mul_right (hπ j).nil_le _
      _ = ∑' j, w_pol j := by simp
      _ ≤ 1 := hw
  percept_invariant as es hlen a e := by
    simp only [polMix, fun j => (hπ j).percept_invariant as es hlen a e]
  action_superadditive as es hlen := by
    simp only [polMix]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun j => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right ((hπ j).action_superadditive as es hlen) _

/-- **Factorisation of Decoupled Universe Mixtures (`2505.17882` §4 & `2511.22226` Prop 3.17)**:
`decoupledUniverse w_env w_pol ν π = dualSeq (envMix w_env ν) (polMix w_pol π)`. -/
theorem decoupledUniverse_eq_dualSeq {I J α : Type*} (w_env : I → ℝ≥0∞) (w_pol : J → ℝ≥0∞)
    (ν : I → List α → List α → ℝ≥0∞) (π : J → List α → List α → ℝ≥0∞) :
    decoupledUniverse w_env w_pol ν π = dualSeq (envMix w_env ν) (polMix w_pol π) := by
  funext x
  simp only [decoupledUniverse, dualSeq, envMix, polMix]
  set p := splitAlt x
  rw [tsum_prod' (f := fun ij : I × J =>
    (w_env ij.1 * w_pol ij.2) * (π ij.2 p.1 p.2 * ν ij.1 (p.1.take p.2.length) p.2))]
  calc (∑' i : I, ∑' j : J,
          (w_env i * w_pol j) * (π j p.1 p.2 * ν i (p.1.take p.2.length) p.2))
      = ∑' i : I, (w_env i * ν i (p.1.take p.2.length) p.2) *
          (∑' j : J, w_pol j * π j p.1 p.2) := by
        refine tsum_congr fun i => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by ac_rfl
    _ = (∑' j : J, w_pol j * π j p.1 p.2) *
          (∑' i : I, w_env i * ν i (p.1.take p.2.length) p.2) := by
        rw [ENNReal.tsum_mul_right, mul_comm]

/-- **Action-Conditional Invariance of Decoupled Mixtures (`2505.17882` §4 `env(ξ_dual) = ξ` &
`2511.22226` Proposition 3.17(i))**:
When universe beliefs decouple as `w_env i * w_pol j`, observed actions convey zero evidential
information about the environment: on every history `(as, es)` where the policy mixture `polMix`
assigns positive probability, `env (decoupledUniverse w_env w_pol ν π) as es = envMix w_env ν as es`,
independent of `w_pol` and `π`. -/
theorem env_decoupledUniverse_eq {I J α : Type*} [Fintype α]
    {w_env : I → ℝ≥0∞} (hw_env : ∑' i, w_env i = 1)
    {w_pol : J → ℝ≥0∞} (hw_pol : ∑' j, w_pol j ≤ 1)
    {ν : I → List α → List α → ℝ≥0∞} (hν : ∀ i, IsChronSemimeasure (ν i))
    (hν_nil : ∀ i, ν i [] [] = 1)
    {π : J → List α → List α → ℝ≥0∞} (hπ : ∀ j, IsPolicy (π j))
    {as es : List α} (hlen : as.length = es.length)
    (hpos : polMix w_pol π as es ≠ 0) :
    env (decoupledUniverse w_env w_pol ν π) as es = envMix w_env ν as es := by
  rw [decoupledUniverse_eq_dualSeq]
  have hmix_semi : IsChronSemimeasure (envMix w_env ν) :=
    isChronSemimeasure_envMix hw_env.le hν
  have hmix_nil : envMix w_env ν [] [] = 1 := by
    simp [envMix, hν_nil, hw_env]
  exact env_dualSeq hmix_semi hmix_nil (isPolicy_polMix hw_pol hπ) hlen hpos

/-- Corollary (`2511.22226` Proposition 3.17(i)): whenever `polMix` assigns positive probability to
all finite action-percept histories (e.g. includes `uniformPolicy` with positive weight), the
embedded Bayes-optimal policy `optPolicy (env (decoupledUniverse ...))` is identical to the
decoupled AIXI policy `optPolicy (envMix w_env ν)`. -/
theorem optPolicy_decoupledUniverse_eq {I J : Type*} {α : Type} [Fintype α] [Nonempty α]
    {w_env : I → ℝ≥0∞} (hw_env : ∑' i, w_env i = 1)
    {w_pol : J → ℝ≥0∞} (hw_pol : ∑' j, w_pol j ≤ 1)
    {ν : I → List α → List α → ℝ≥0∞} (hν : ∀ i, IsChronSemimeasure (ν i))
    (hν_nil : ∀ i, ν i [] [] = 1)
    {π : J → List α → List α → ℝ≥0∞} (hπ : ∀ j, IsPolicy (π j))
    (hpos : ∀ as es : List α, as.length = es.length → polMix w_pol π as es ≠ 0)
    (γ : ℕ → ℝ) (r : List α → List α → ℝ) (m : ℕ) :
    optPolicy (env (decoupledUniverse w_env w_pol ν π)) γ r m =
      optPolicy (envMix w_env ν) γ r m := by
  have heq : env (decoupledUniverse w_env w_pol ν π) = envMix w_env ν := by
    ext as es
    by_cases hlen : as.length = es.length
    · exact env_decoupledUniverse_eq hw_env hw_pol hν hν_nil hπ hlen (hpos as es hlen)
    · rw [env_length_ne _ hlen, (isChronSemimeasure_envMix hw_env.le hν).length_ne hlen]
  rw [heq]

private theorem optPolicy_singleton {A E : Type} [Fintype A] [Fintype E] [Nonempty A]
    [DecidableEq A] (ν : List A → List E → ℝ≥0∞) (γ : ℕ → ℝ) (r : List A → List E → ℝ)
    (m : ℕ) (a : A) :
    optPolicy ν γ r m [a] [] = if a = optAct ν γ r m [] [] then 1 else 0 := by
  simpa using optPolicy_append_action ν γ r m (as := []) (es := []) rfl a

/-! ### Twin Prisoner's Dilemma: Coupled Functional Similarity vs. Decoupled Prediction -/

/-- Constant-percept deterministic chronological measure: outputs `b` at every step regardless of
the action taken (`ν_const b as es = 1` iff `es = replicate as.length b`). -/
def constPerceptEnv (b : Bool) (as es : List Bool) : ℝ≥0∞ :=
  if as.length = es.length ∧ es = List.replicate as.length b then 1 else 0

theorem isChronMeasure_constPerceptEnv (b : Bool) : IsChronMeasure (constPerceptEnv b) where
  nil := by simp [constPerceptEnv]
  length_ne hlen := by simp [constPerceptEnv, hlen]
  chron_additive as es hlen a := by
    rw [Fintype.sum_bool]
    by_cases hes : es = List.replicate as.length b
    · subst hes
      cases b <;> simp [constPerceptEnv, List.replicate_succ']
    · have h1 : es ++ [true] ≠ List.replicate (as.length + 1) b := by
        intro h; rw [List.replicate_succ'] at h
        exact hes (List.append_singleton_inj.1 h).1
      have h2 : es ++ [false] ≠ List.replicate (as.length + 1) b := by
        intro h; rw [List.replicate_succ'] at h
        exact hes (List.append_singleton_inj.1 h).1
      simp [constPerceptEnv, ← hlen, hes, h1, h2]

/-- Standard one-shot Prisoner's Dilemma reward (`true` = Cooperate, `false` = Defect; percept `e`
is the co-player's move, `2511.22226` Example 3.15):
* `(C, C)` -> `2`
* `(C, D)` -> `0`
* `(D, C)` -> `3`
* `(D, D)` -> `1` -/
def pdReward (as es : List Bool) : ℝ :=
  match as, es with
  | [true], [true] => 2
  | [true], [false] => 0
  | [false], [true] => 3
  | [false], [false] => 1
  | _, _ => 0

/-- Posterior collapse after an action, at any history. If every policy supporting this
action has the same conditional percept probability `p`, extraction uses exactly `p`
at this step. Policies assigning the action probability zero impose no constraint. -/
theorem env_mixture_step_of_agreement {I α : Type*} [Fintype α]
    (w : I → ℝ≥0∞) (ν π : I → List α → List α → ℝ≥0∞) (hπ : ∀ i, IsPolicy (π i))
    {as es : List α} (hlen : as.length = es.length) (a e : α) (p : ℝ≥0∞)
    (hagree : ∀ i, π i (as ++ [a]) es ≠ 0 →
      ν i (as ++ [a]) (es ++ [e]) = ν i as es * p)
    (h0 : mixture w (fun i => dualSeq (ν i) (π i)) (interleave as es ++ [a]) ≠ 0)
    (ht : mixture w (fun i => dualSeq (ν i) (π i)) (interleave as es ++ [a]) ≠ ⊤) :
    let ρ := mixture w (fun i => dualSeq (ν i) (π i))
    env ρ (as ++ [a]) (es ++ [e]) = env ρ as es * p := by
  intro ρ
  rw [env_append_singleton ρ hlen]
  congr 1
  suffices h : ρ (interleave as es ++ [a,e]) = p * ρ (interleave as es ++ [a]) by
    rw [h, ENNReal.mul_div_cancel_right h0 ht]
  have hlen' : (as ++ [a]).length = (es ++ [e]).length := by simp [hlen]
  simp only [ρ, mixture, ← ENNReal.tsum_mul_left,
    ← interleave_append_singleton hlen a e, dualSeq_interleave hlen',
    dualSeq_interleave_append_action hlen a, (hπ _).percept_invariant _ _ hlen a e]
  apply tsum_congr
  intro i
  by_cases hz : π i (as ++ [a]) es = 0
  · simp [hz]
  · rw [hagree i hz]; ring

/-- Along a block of any length, the extracted environment uses the product of the
conditional forecasts shared by the components supporting each successive action. -/
theorem env_mixture_block_of_agreement {I α : Type*} [Fintype α]
    (w : I → ℝ≥0∞) (ν π : I → List α → List α → ℝ≥0∞) (hπ : ∀ i, IsPolicy (π i))
    {as es : List α} (hlen : as.length = es.length) (a e : ℕ → α) (p : ℕ → ℝ≥0∞) (m : ℕ) :
    let ρ := mixture w (fun i => dualSeq (ν i) (π i))
    let A k := as ++ seqTake a k
    let E k := es ++ seqTake e k
    (∀ k < m, ∀ i, π i (A k ++ [a k]) (E k) ≠ 0 →
      ν i (A k ++ [a k]) (E k ++ [e k]) = ν i (A k) (E k) * p k) →
    (∀ k < m, ρ (interleave (A k) (E k) ++ [a k]) ≠ 0) →
    (∀ k < m, ρ (interleave (A k) (E k) ++ [a k]) ≠ ⊤) →
    env ρ (A m) (E m) = env ρ as es * ∏ k ∈ Finset.range m, p k := by
  intro ρ A E agree pos fin
  have step (k : ℕ) (hk : k < m) : env ρ (A (k+1)) (E (k+1)) = env ρ (A k) (E k) * p k := by
    have len : (A k).length = (E k).length := by simp [A, E, hlen]
    simpa only [A, E, seqTake_succ, List.append_assoc] using
      env_mixture_step_of_agreement w ν π hπ len (a k) (e k) (p k) (agree k hk) (pos k hk) (fin k hk)
  suffices ∀ n ≤ m, env ρ (A n) (E n) = env ρ as es * ∏ k ∈ Finset.range n, p k from this m le_rfl
  intro n
  induction n with
  | zero => simp [A, E, seqTake]
  | succ n ih =>
    intro hn
    rw [step n hn, ih (Nat.le_of_lt hn), Finset.prod_range_succ, mul_assoc]

private theorem isSemimeasure_add_weighted {α : Type*} {f g : List α → ℝ≥0∞}
    (hf : IsSemimeasure f) (hg : IsSemimeasure g) {a b : ℝ≥0∞} (hab : a + b ≤ 1) :
    IsSemimeasure (fun x => a*f x + b*g x) where
  nil_le := (add_le_add (mul_le_of_le_one_right' hf.nil_le) (mul_le_of_le_one_right' hg.nil_le)).trans hab
  superadditive x s := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_right (hf.superadditive x s) _) (mul_le_mul_right (hg.superadditive x s) _)

/-- The initial percept distribution when every hypothesis consistent with the first
action predicts the same outcome. -/
private theorem env_two_models_first {ν₁ ν₂ π₁ π₂ : List Bool → List Bool → ℝ≥0∞}
    (hp₁ : IsPolicy π₁) (hp₂ : IsPolicy π₂) (hn₁ : ν₁ [] [] = 1) (hn₂ : ν₂ [] [] = 1)
    (w₁ w₂ : ℝ≥0∞) (a e : Bool) (p : ℝ≥0∞)
    (h₁ : π₁ [a] [] ≠ 0 → ν₁ [a] [e] = p) (h₂ : π₂ [a] [] ≠ 0 → ν₂ [a] [e] = p)
    (h0 : w₁ * π₁ [a] [] + w₂ * π₂ [a] [] ≠ 0) (ht : w₁ * π₁ [a] [] + w₂ * π₂ [a] [] ≠ ⊤) :
    env (fun x => w₁ * dualSeq ν₁ π₁ x + w₂ * dualSeq ν₂ π₂ x) [a] [e] = p := by
  let w : Bool → ℝ≥0∞ := fun b => bif b then w₁ else w₂
  let ν : Bool → List Bool → List Bool → ℝ≥0∞ := fun b => bif b then ν₁ else ν₂
  let π : Bool → List Bool → List Bool → ℝ≥0∞ := fun b => bif b then π₁ else π₂
  have hπ (b : Bool) : IsPolicy (π b) := by cases b <;> assumption
  have hd : mixture w (fun i => dualSeq (ν i) (π i)) (interleave [] [] ++ [a]) =
      w₁ * π₁ [a] [] + w₂ * π₂ [a] [] := by
    simp only [mixture, tsum_fintype, Fintype.sum_bool, dualSeq_interleave_append_action rfl,
      List.nil_append, w, ν, π, Bool.cond_true, Bool.cond_false, hn₁, hn₂, mul_one]
  have H := env_mixture_step_of_agreement w ν π hπ (as := []) (es := []) rfl a e p
    (fun b => by cases b <;> simpa [ν, π, hn₁, hn₂] using (by first | exact h₁ | exact h₂))
    (hd ▸ h0) (hd ▸ ht)
  have heq : mixture w (fun i => dualSeq (ν i) (π i)) =
      fun x => w₁ * dualSeq ν₁ π₁ x + w₂ * dualSeq ν₂ π₂ x := by
    funext x
    simp only [mixture, tsum_fintype, Fintype.sum_bool, w, ν, π, Bool.cond_true, Bool.cond_false]
  simpa only [heq, List.nil_append, env_nil, one_mul] using H

private theorem optAct_one_eq_of_lt {ν : List Bool → List Bool → ℝ≥0∞}
    {γ : ℕ → ℝ} {r : List Bool → List Bool → ℝ} {b₀ : Bool}
    (hlt : ∑ e : Bool, γ 1 * r [!b₀] [e] * (ν [!b₀] [e]).toReal <
           ∑ e : Bool, γ 1 * r [b₀] [e] * (ν [b₀] [e]).toReal) :
    optAct ν γ r 1 [] [] = b₀ := by
  by_contra hne
  have hother := Bool.eq_not_of_ne hne
  have hspec := optActStep_spec ν γ r [] [] 0
  have hopt0 : optActStep ν γ r [] [] 0 = !b₀ := by simpa [optAct] using hother
  rw [hopt0] at hspec
  have hle := Finset.le_sup'
    (fun a : Bool => ∑ e : Bool, (γ 1 * r [a] [e] * (ν [a] [e]).toReal + value ν γ r [a] [e] 0))
    (Finset.mem_univ b₀)
  change _ ≤ value ν γ r [] [] 1 at hle
  rw [← hspec] at hle
  simp only [List.nil_append, List.length_nil, value, add_zero] at hle
  linarith

private theorem policyValue_one_optPolicy_bool {ν_true ν_bel : List Bool → List Bool → ℝ≥0∞}
    {γ : ℕ → ℝ} {r : List Bool → List Bool → ℝ} {b₀ : Bool}
    (hact : optAct ν_bel γ r 1 [] [] = b₀) :
    policyValue ν_true γ r 1 (optPolicy ν_bel γ r 1) =
      ∑ e : Bool, γ 1 * r [b₀] [e] * (ν_true [b₀] [e]).toReal := by
  cases b₀
  · have hF : optPolicy ν_bel γ r 1 [false] [] = 1 := by rw [optPolicy_singleton, hact]; simp
    have hT : optPolicy ν_bel γ r 1 [true] [] = 0 := by rw [optPolicy_singleton, hact]; simp
    rw [policyValue, policyValueFrom]
    simp [policyValueFrom, hF, hT]
  · have hT : optPolicy ν_bel γ r 1 [true] [] = 1 := by rw [optPolicy_singleton, hact]; simp
    have hF : optPolicy ν_bel γ r 1 [false] [] = 0 := by rw [optPolicy_singleton, hact]; simp
    rw [policyValue, policyValueFrom]
    simp [policyValueFrom, hT, hF]

/-- **Twin Prisoner's Dilemma Separation (`2511.22226` Example 3.15 & §3.6–4)**:
Consider two agent-environment hypotheses indexed by `Bool` (`true` = cooperating twin `(ν_C, π_C)`,
`false` = defecting twin `(ν_D, π_D)`), both with uniform `(1/2, 1/2)` marginals:
* Under the **coupled embedded prior** `ρ_coupled = 2⁻¹ * dualSeq ν_C π_C + 2⁻¹ * dualSeq ν_D π_D`
  encoding functional similarity (`a_ego = a_twin`), embedded Joint AIXI `optPolicy (env ρ_coupled)`
  cooperates (`[true]`) and achieves mutual-cooperation return `2` against its twin `echoEnv`.
* Under the **decoupled prior** `decoupledUniverse` with the *exact same* `(1/2, 1/2)` environment
  and policy marginals, `optPolicy (env ρ_dec)` defects (`[false]`) and achieves only the Nash
  defection return `1 < 2` against `echoEnv`. -/
theorem twin_prisoners_dilemma_separation :
    let ν : Bool → List Bool → List Bool → ℝ≥0∞ := fun i => constPerceptEnv i
    let π : Bool → List Bool → List Bool → ℝ≥0∞ := fun j => detPolicy (fun _ _ => j)
    let w : Bool → ℝ≥0∞ := fun _ => 2⁻¹
    let ρ_coupled : List Bool → ℝ≥0∞ :=
      fun x => 2⁻¹ * dualSeq (ν true) (π true) x + 2⁻¹ * dualSeq (ν false) (π false) x
    let ρ_dec : List Bool → ℝ≥0∞ := decoupledUniverse w w ν π
    let γ : ℕ → ℝ := fun _ => 1
    IsSemimeasure ρ_coupled ∧
    optPolicy (env ρ_coupled) γ pdReward 1 [true] [] = 1 ∧
    optPolicy (env ρ_dec) γ pdReward 1 [false] [] = 1 ∧
    policyValue (echoEnv Bool) γ pdReward 1 (optPolicy (env ρ_dec) γ pdReward 1) = 1 ∧
    policyValue (echoEnv Bool) γ pdReward 1 (optPolicy (env ρ_coupled) γ pdReward 1) = 2 := by
  intro ν π w ρ_coupled ρ_dec γ
  have hsemi_C := isSemimeasure_dualSeq (isChronMeasure_constPerceptEnv true).isChronSemimeasure
    (isPolicyMeasure_detPolicy (fun _ _ : List Bool => true)).isPolicy
  have hsemi_D := isSemimeasure_dualSeq (isChronMeasure_constPerceptEnv false).isChronSemimeasure
    (isPolicyMeasure_detPolicy (fun _ _ : List Bool => false)).isPolicy
  have hhalf_sum : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  have hsemi_coupled : IsSemimeasure ρ_coupled :=
    isSemimeasure_add_weighted hsemi_C hsemi_D hhalf_sum.le
  have henv_coupled_eq (a e : Bool) : env ρ_coupled [a] [e] = if a = e then 1 else 0 := by
    apply env_two_models_first (isPolicyMeasure_detPolicy _).isPolicy (isPolicyMeasure_detPolicy _).isPolicy
      rfl rfl
    all_goals cases a <;> cases e <;> simp [ν, constPerceptEnv, detPolicy]
  have hact_coupled : optAct (env ρ_coupled) γ pdReward 1 [] [] = true :=
    optAct_one_eq_of_lt (by simp [γ, pdReward, henv_coupled_eq])
  have hw_sum : ∑' i : Bool, w i = 1 := by
    rw [tsum_fintype, Fintype.sum_bool]; dsimp [w]; exact hhalf_sum
  have henv_dec_1 : ∀ a e : Bool, env ρ_dec [a] [e] = 2⁻¹ := by
    intro a e
    have hpos_ae : polMix w π [a] [e] ≠ 0 := by
      rw [polMix, tsum_fintype, Fintype.sum_bool]
      cases a <;> simp [w, π, detPolicy]
    rw [env_decoupledUniverse_eq hw_sum hw_sum.le
      (fun i => (isChronMeasure_constPerceptEnv i).isChronSemimeasure)
      (fun i => (isChronMeasure_constPerceptEnv i).nil)
      (fun j => (isPolicyMeasure_detPolicy _).isPolicy)
      (as := [a]) (es := [e]) rfl hpos_ae]
    rw [envMix, tsum_fintype, Fintype.sum_bool]
    cases e <;> simp [w, constPerceptEnv]
  have hact_dec : optAct (env ρ_dec) γ pdReward 1 [] [] = false :=
    optAct_one_eq_of_lt (by
      simp only [Bool.not_false, Fintype.sum_bool, γ, pdReward, henv_dec_1,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num)
  refine ⟨hsemi_coupled, by rw [optPolicy_singleton, hact_coupled]; simp,
    by rw [optPolicy_singleton, hact_dec]; simp, ?_, ?_⟩
  · rw [policyValue_one_optPolicy_bool hact_dec]
    simp [γ, pdReward, echoEnv]
  · rw [policyValue_one_optPolicy_bool hact_coupled]
    simp [γ, pdReward, echoEnv]

/-! ### Self-Dogmatic Policy Trap / Bad Grain of Truth (`2505.17882` §6 & `2511.22226` §4) -/

/-- Step reward for the self-dogmatic grain-of-truth trap:
* `(true, true)` -> `1`
* `(true, false)` -> `0`
* `(false, _)` -> `1 / 2` -/
noncomputable def trapReward (as es : List Bool) : ℝ :=
  match as, es with
  | [true], [true] => 1
  | [true], [false] => 0
  | [false], [_] => 1 / 2
  | _, _ => 0

/-- **Self-Dogmatic Policy Trap / Bad Grain of Truth (`self_dogmatic_grain_of_truth_trap`)**:
Even when a joint universe mixture `ρ_trap` assigns a **strict grain of truth** (weight `2/3`) to
the true deployed universe `dualSeq ν_true π_dogma` (where `ν_true = constPerceptEnv true` gives
optimal return `1` on action `true`, and `π_dogma = detPolicy (fun _ _ => false)` deterministically
takes safe action `false` for return `1/2`), off-policy conditioning on unexplored action `true`
annihilates `dualSeq ν_true π_dogma` (`π_dogma [true] [] = 0`), collapsing `env ρ_trap` onto the
delusional universe `dualSeq antiEchoEnv (uniformPolicy Bool Bool)`:
1. **Strict grain of truth & exact on-policy agreement**: `(2 / 3) * dualSeq ν_true π_dogma x ≤ ρ_trap x`
   for all `x`, and `env ρ_trap [false] [e] = ν_true [false] [e]` identically on-policy!
2. **Self-dogmatic optimality (`optPolicy (env ρ_trap) = π_dogma` at step 1)**: `optPolicy (env ρ_trap)`
   strictly selects `false`, trapping the agent in `π_dogma`!
3. **Strict optimality gap**: `policyValue ν_true γ trapReward 1 π_dogma = 1/2 < 1 = policyValue ν_true γ trapReward 1 (optPolicy ν_true γ trapReward 1)`.
4. **Decoupled rescue**: the decoupled environment mixture `envMix` with the *exact same* `(2/3, 1/3)`
   marginal weights over `{ν_true, antiEchoEnv}` selects `true` (`Q(true) = 2/3 > 1/2`) and achieves
   the full optimal return `1` in `ν_true`! -/
def antiEchoEnv (as es : List Bool) : ℝ≥0∞ :=
  if as.length = es.length ∧ es = as.map Bool.not then 1 else 0

theorem isChronMeasure_antiEchoEnv : IsChronMeasure antiEchoEnv where
  nil := by simp [antiEchoEnv]
  length_ne hlen := by simp [antiEchoEnv, hlen]
  chron_additive as es hlen a := by
    rw [Fintype.sum_bool]
    by_cases hes : es = as.map Bool.not
    · subst hes
      cases a <;> simp [antiEchoEnv]
    · simp [antiEchoEnv, hlen, hes]

private theorem env_trap_step :
    let ρ_trap : List Bool → ℝ≥0∞ :=
      fun x => (2 / 3 : ℝ≥0∞) * dualSeq (constPerceptEnv true) (detPolicy (fun _ _ => false)) x +
               (1 / 3 : ℝ≥0∞) * dualSeq antiEchoEnv (uniformPolicy Bool Bool) x
    (∀ e : Bool, env ρ_trap [false] [e] = constPerceptEnv true [false] [e]) ∧
    env ρ_trap [true] [true] = 0 := by
  intro ρ_trap
  have hstep (a e : Bool) : env ρ_trap [a] [e] = antiEchoEnv [a] [e] := by
    apply env_two_models_first (isPolicyMeasure_detPolicy _).isPolicy
      (isPolicyMeasure_uniformPolicy (A := Bool) (E := Bool)).isPolicy rfl rfl
    all_goals cases a <;> cases e <;> simp [constPerceptEnv, antiEchoEnv, detPolicy, uniformPolicy]
    all_goals norm_num [ENNReal.add_ne_top, ENNReal.mul_ne_top, ENNReal.div_ne_top]
  exact ⟨fun e => (hstep false e).trans (by cases e <;> rfl), (hstep true true).trans rfl⟩

theorem self_dogmatic_grain_of_truth_trap :
    let ν_true := constPerceptEnv true
    let ν_scary := antiEchoEnv
    let π_dogma : List Bool → List Bool → ℝ≥0∞ := detPolicy (fun _ _ => false)
    let π_unif : List Bool → List Bool → ℝ≥0∞ := uniformPolicy Bool Bool
    let w_env : Bool → ℝ≥0∞ := fun b => if b then 2 / 3 else 1 / 3
    let ν_fam : Bool → List Bool → List Bool → ℝ≥0∞ := fun b => if b then ν_true else ν_scary
    let ρ_trap : List Bool → ℝ≥0∞ :=
      fun x => (2 / 3 : ℝ≥0∞) * dualSeq ν_true π_dogma x +
               (1 / 3 : ℝ≥0∞) * dualSeq ν_scary π_unif x
    let ξ_dec : List Bool → List Bool → ℝ≥0∞ := envMix w_env ν_fam
    let γ : ℕ → ℝ := fun _ => 1
    IsSemimeasure ρ_trap ∧
    -- (1) Grain of truth + exact on-policy agreement with `ν_true`:
    (∀ x, (2 / 3 : ℝ≥0∞) * dualSeq ν_true π_dogma x ≤ ρ_trap x) ∧
    (∀ e : Bool, env ρ_trap [false] [e] = ν_true [false] [e]) ∧
    -- (2) Self-dogmatic trap: `optPolicy (env ρ_trap)` plays `false` (same as `π_dogma`):
    optPolicy (env ρ_trap) γ trapReward 1 [false] [] = 1 ∧
    -- (3) Strict suboptimality in `ν_true`:
    policyValue ν_true γ trapReward 1 (optPolicy (env ρ_trap) γ trapReward 1) = 1 / 2 ∧
    policyValue ν_true γ trapReward 1 (optPolicy ν_true γ trapReward 1) = 1 ∧
    -- (4) Decoupled mixture `ξ_dec` with identical `(2/3, 1/3)` marginals escapes the trap:
    optPolicy ξ_dec γ trapReward 1 [true] [] = 1 ∧
    policyValue ν_true γ trapReward 1 (optPolicy ξ_dec γ trapReward 1) = 1 := by
  intro ν_true ν_scary π_dogma π_unif w_env ν_fam ρ_trap ξ_dec γ
  have hsemi1 := isSemimeasure_dualSeq (isChronMeasure_constPerceptEnv true).isChronSemimeasure
    (isPolicyMeasure_detPolicy (fun _ _ : List Bool => false)).isPolicy
  have hsemi2 := isSemimeasure_dualSeq isChronMeasure_antiEchoEnv.isChronSemimeasure
    (isPolicyMeasure_uniformPolicy (A := Bool) (E := Bool)).isPolicy
  have hw23 : (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hsemi_trap : IsSemimeasure ρ_trap :=
    isSemimeasure_add_weighted hsemi1 hsemi2 hw23.le
  have henv_onpol : ∀ e : Bool, env ρ_trap [false] [e] = ν_true [false] [e] := env_trap_step.1
  have henv_off_T : env ρ_trap [true] [true] = 0 := env_trap_step.2
  have hact_trap : optAct (env ρ_trap) γ trapReward 1 [] [] = false :=
    optAct_one_eq_of_lt (by
      simp [γ, trapReward, henv_off_T, henv_onpol, ν_true, constPerceptEnv])
  have hact_opt_true : optAct ν_true γ trapReward 1 [] [] = true :=
    optAct_one_eq_of_lt (by
      simp [γ, trapReward, ν_true, constPerceptEnv]
      norm_num)
  have hξ_eval : ∀ a e : Bool,
      (ξ_dec [a] [e]).toReal =
        match a, e with
        | true, true => 2 / 3
        | true, false => 1 / 3
        | false, true => 1
        | false, false => 0 := by
    intro a e
    have hw23' : (2 / 3 : ℝ≥0∞) + 3⁻¹ = 1 := by simpa [one_div] using hw23
    have hval : ξ_dec [a] [e] =
        match a, e with
        | true, true => 2 / 3
        | true, false => 1 / 3
        | false, true => 1
        | false, false => 0 := by
      dsimp only [ξ_dec]
      rw [envMix, tsum_fintype, Fintype.sum_bool]
      cases a <;> cases e
      · simp [w_env, ν_fam, ν_true, ν_scary, constPerceptEnv, antiEchoEnv]
      · simp [w_env, ν_fam, ν_true, ν_scary, constPerceptEnv, antiEchoEnv, hw23']
      · simp [w_env, ν_fam, ν_true, ν_scary, constPerceptEnv, antiEchoEnv]
      · simp [w_env, ν_fam, ν_true, ν_scary, constPerceptEnv, antiEchoEnv]
    rw [hval]
    cases a <;> cases e
    · simp
    · simp
    · simp
    · simp [ENNReal.toReal_div]
  have hact_dec : optAct ξ_dec γ trapReward 1 [] [] = true :=
    optAct_one_eq_of_lt (by
      simp only [Bool.not_true, Fintype.sum_bool, γ, trapReward, hξ_eval]
      norm_num)
  refine ⟨hsemi_trap, fun _ => le_self_add, henv_onpol,
    by rw [optPolicy_singleton, hact_trap]; simp,
    by rw [policyValue_one_optPolicy_bool hact_trap]
       simp [γ, trapReward, ν_true, constPerceptEnv],
    by rw [policyValue_one_optPolicy_bool hact_opt_true]
       simp [γ, trapReward, ν_true, constPerceptEnv],
    by rw [optPolicy_singleton, hact_dec]; simp,
    by rw [policyValue_one_optPolicy_bool hact_dec]
       simp [γ, trapReward, ν_true, constPerceptEnv]⟩

end DecoupledVsCoupled

/-! ## 6. Concrete Non-Vacuity & Sharpness Contrast Witness -/

/-- **Headline non-vacuity and sharpness witness for `JointAIXI`**:
For the concrete universal machine `U = universalMachine Bool` and the deterministic echo
environment `echoEnv` (`μ_id`):
1. There exists a Martin-Löf random action sequence `a : Tape` on which unnormalised `jointEnv U`
   fails catastrophically (`(jointEnv U (a.take t) (a.take t)).toReal → 0`, so
   `¬ ChronDominates (jointEnv U) (ξAI Bool Bool)`), **while**
2. Along that **exact same** Martin-Löf random action sequence `a`, Solomonoff-normalised
   `normJointEnv U` learns `echoEnv`: its 1-step conditional percept prediction converges to `1`!
3. And `envMixture Bool` is a chronological semimeasure multiplicatively dominating *both*
   `jointEnv U` and `ξAI Bool Bool`. -/
theorem jointAIXI_embeddedness_witness :
    let U := universalMachine Bool
    Universal U ∧
    IsChronMeasure (normJointEnv U) ∧
    ¬ ChronDominates (jointEnv U) (ξAI Bool Bool) ∧
    ChronDominates (envMixture Bool) (jointEnv U) ∧
    ChronDominates (envMixture Bool) (ξAI Bool Bool) ∧
    ∃ a : Tape, IsMLRandom tapeMeasure a ∧
      Tendsto (fun t => (jointEnv U (a.take t) (a.take t)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun t =>
        (normJointEnv U (a.take (t + 1)) (a.take (t + 1)) /
          normJointEnv U (a.take t) (a.take t)).toReal)
        atTop (𝓝 1) := by
  let U := universalMachine Bool
  have hU := universalMachine_universal Bool
  obtain ⟨a, ha_ml, ha_zero⟩ := exists_mlRandom_tendsto_jointEnv_echo_zero hU
  have hecho_det : ∀ as es : List Bool, echoEnv Bool as es = 0 ∨ echoEnv Bool as es = 1 := by
    intro as es; by_cases h : as = es <;> simp [echoEnv, h]
  obtain ⟨e, ⟨he_one, he_conv⟩, _⟩ := tendsto_normJointEnv_det_env hU
    (isChronMeasure_echoEnv (A := Bool)) lowerSemicomputable_echoEnv hecho_det a
  -- Since `echoEnv Bool (seqTake a t) (seqTake e t) = 1`, `e = a` everywhere:
  have hea : e = a := by
    funext t
    have h1 := he_one (t + 1)
    simp only [echoEnv, ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not] at h1
    have h2 : a.take t ++ [a t] = Tape.take e t ++ [e t] := by
      rw [← Tape.take_succ a t, ← Tape.take_succ e t]
      exact h1
    exact (List.append_singleton_inj.1 h2).2.symm
  rw [hea] at he_conv
  have hconv_take : Tendsto (fun t =>
      (normJointEnv U (a.take (t + 1)) (a.take (t + 1)) /
        normJointEnv U (a.take t) (a.take t)).toReal) atTop (𝓝 1) := he_conv
  exact ⟨hU, isChronMeasure_normJointEnv hU, not_chronDominates_jointEnv_ξAI hU,
    chronDominates_envMixture_jointEnv U, chronDominates_envMixture_ξAI Bool,
    a, ha_ml, ha_zero, hconv_take⟩

end SOA.Agency

#print axioms SOA.Agency.isChronSemimeasure_jointEnv
#print axioms SOA.Agency.isChronMeasure_normJointEnv
#print axioms SOA.Agency.isChronSemimeasure_envMixture
#print axioms SOA.Agency.chronDominates_envMixture_env_M
#print axioms SOA.Agency.chronDominates_envMixture_ξAI
#print axioms SOA.Agency.tendsto_normJointEnv_det_env
#print axioms SOA.Agency.exists_echo_not_tendsto_cond
#print axioms SOA.Agency.exists_mlRandom_tendsto_jointEnv_echo_zero
#print axioms SOA.Agency.not_chronDominates_jointEnv_ξAI
#print axioms SOA.Agency.exists_monoMachine_not_lowerSemicomputable_env_M
#print axioms SOA.Agency.decoupledUniverse_eq_dualSeq
#print axioms SOA.Agency.env_decoupledUniverse_eq
#print axioms SOA.Agency.optPolicy_decoupledUniverse_eq
#print axioms SOA.Agency.twin_prisoners_dilemma_separation
#print axioms SOA.Agency.self_dogmatic_grain_of_truth_trap
#print axioms SOA.Agency.jointAIXI_embeddedness_witness



