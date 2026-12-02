import SOA.Agency.MarkovBlanket
import SOA.Agency.Chronological
import SOA.Bounded.Dist

/-!
# Bridge: Dynamical Markov Blankets, Chronological Agency (`ξ^AI`), and Bounded Information

This module unifies active-inference dynamical Markov blankets (`SOA.Agency.MarkovBlanket`),
chronological agency (`SOA.Agency.Chronological`), and finite-alphabet information functionals
(`SOA.Bounded.Dist`), with zero quantum matrix or PRG/OWP dependencies:

1. **Variational Free Energy (`SOA.Agency`) ↔ Bounded Information (`SOA.Bounded`)**:
   * `klDiv_eq_log_two_mul_klDiv2` and `klDiv2_eq_klDiv_div_log_two`: exact conversion between
     natural-unit `SOA.Agency.klDiv` and bit-denominated `SOA.Bounded.klDiv2`.
   * `variationalFreeEnergy_div_log_two_eq_klDiv2_sub_logb`,
     `variationalFreeEnergy_div_log_two_eq_crossEntropy_sub_shannon`, and
     `variationalFreeEnergy_bits_add_shannon_eq_posterior_crossEntropy`: active inference's
     variational free energy in bits equals both `klDiv2 Q (bayesPosterior P s) - log₂ P(s)` and
     `crossEntropy Q (P(·, s)) - shannonEntropy Q`.
2. **Active Inference (`DynamicalBlanket`) ↔ Chronological Semimeasures (`SOA.Agency`)**:
   * `blanketChronEnv` and `isChronMeasure_blanketChronEnv`: every `E : GenerativeEnv Ext Sens Act`
     induces a proper chronological environment measure `IsChronMeasure (blanketChronEnv E)`.
   * `blanketPolicy` and `isPolicyMeasure_blanketPolicy`: every `A : GenerativeAgent Sens Act IntSt`
     (with initial trigger prior `initAct`) marginalises over internal memory `IntSt` to a proper
     causal policy measure `IsPolicyMeasure (blanketPolicy initAct A)`.
   * `isMeasure_blanketDual`, `blanket_traj_eq_chronological_dual`, and
     `dual_blanket_eq_sum_lastAct_blanketProb`: the sensory-active blanket trajectory distribution
     `blanketProb ((DynamicalBlanket.ofGenerative E A).trajDist T)` is realised by Wyeth–Hutter's
     dualistic coupling `SOA.Agency.dual`.
   * `dual_blanket_sensory_indistinguishability` and
     `policyValue_blanket_sensory_indistinguishability`: whenever two external generative processes
     `E₁ : GenerativeEnv Ext₁ Sens Act` and `E₂ : GenerativeEnv Ext₂ Sens Act` (even on state
     spaces of different cardinality) share causal sensory marginals up to horizon `T`, they induce
     the identical `dual` stream distribution and finite-horizon Bellman value `policyValue` for
     every reward `r`, discount `γ`, and policy `π`.

## References

* L. Sandved-Smith, C. Fields, T. Doctor, R. Laukkonen, J. Hohwy, *There is no self-evidence*,
  PsyArXiv `m78z2` (2026).
* L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu, K. Friston, *Active inference on discrete
  state-spaces: A synthesis*, J. Math. Psych. 99 (2020), 102447.
* C. Wyeth, M. Hutter, *Formalizing Embeddedness Failures in Universal Artificial Intelligence*,
  arXiv:2505.17882 (2025), §§3–4.
* M. Finzi, S. Qiu, Y. Jiang, P. Izmailov, J. Z. Kolter, A. G. Wilson, *From Entropy to
  Epiplexity: Rethinking Information for Computationally Bounded Intelligence*, arXiv:2601.03220
  (2026).
-/

open Finset
open scoped BigOperators ENNReal

namespace SOA.Agency

/-! ### 1. Unifying Variational Free Energy (`SOA.Agency`) and Bounded Information (`SOA.Bounded`) -/

section InformationBridge

/-- Exact conversion between natural-unit Kullback–Leibler divergence (`SOA.Agency.klDiv`) and
base-2 Kullback–Leibler divergence (`SOA.Bounded.klDiv2`):
`D_KL(P ‖ Q) = ln 2 · KL₂(P ‖ Q)`. -/
theorem klDiv_eq_log_two_mul_klDiv2 {α : Type*} [Fintype α]
    (P : SOA.Bounded.Dist α) (Q : α → ℝ) :
    klDiv P.pmf Q = Real.log 2 * SOA.Bounded.klDiv2 P Q := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [klDiv, SOA.Bounded.klDiv2, Real.logb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc P.pmf x * Real.log (P.pmf x / Q x)
      = P.pmf x * (Real.log 2 * (Real.log (P.pmf x / Q x) / Real.log 2)) := by
          rw [mul_div_cancel₀ _ hlog2]
    _ = Real.log 2 * (P.pmf x * (Real.log (P.pmf x / Q x) / Real.log 2)) := by ring

/-- Inverse conversion `KL₂(P ‖ Q) = D_KL(P ‖ Q) / ln 2`. -/
theorem klDiv2_eq_klDiv_div_log_two {α : Type*} [Fintype α]
    (P : SOA.Bounded.Dist α) (Q : α → ℝ) :
    SOA.Bounded.klDiv2 P Q = klDiv P.pmf Q / Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [klDiv_eq_log_two_mul_klDiv2, mul_div_cancel_left₀ _ hlog2]

/-- **Variational Free Energy in Bits (KL + Surprisal Form)**:
dividing `variationalFreeEnergy` by `ln 2` yields `KL₂(Q ‖ P(· | s)) - log₂ P(s)`. -/
theorem variationalFreeEnergy_div_log_two_eq_klDiv2_sub_logb
    {Ext Sens : Type*} [Fintype Ext] {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    (Q : SOA.Bounded.Dist Ext) (hQ_pos : ∀ e, 0 < Q.pmf e) (s : Sens) :
    variationalFreeEnergy P Q.pmf s / Real.log 2 =
      SOA.Bounded.klDiv2 Q (bayesPosterior P s) -
        Real.logb 2 (modelEvidence P s) := by
  rw [variationalFreeEnergy_eq_klDiv_add_surprisal hP_pos hQ_pos Q.sum_eq_one,
    add_div, ← klDiv2_eq_klDiv_div_log_two]
  simp only [surprisal, modelEvidence, Real.logb, neg_div, sub_eq_add_neg]

/-- **Variational Free Energy in Bits (Energy Minus Entropy / Two-Part MDL Form)**:
`F(Q, s) / ln 2 = crossEntropy Q (P(·, s)) - shannonEntropy Q`. -/
theorem variationalFreeEnergy_div_log_two_eq_crossEntropy_sub_shannon
    {Ext Sens : Type*} [Fintype Ext] {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    (Q : SOA.Bounded.Dist Ext) (s : Sens) :
    variationalFreeEnergy P Q.pmf s / Real.log 2 =
      SOA.Bounded.crossEntropy Q (fun e => P e s) - SOA.Bounded.shannonEntropy Q := by
  have hce := SOA.Bounded.crossEntropy_eq_shannon_add_kl Q (Q := fun e => P e s)
    (fun e _ => hP_pos e s)
  have hkl : SOA.Bounded.klDiv2 Q (fun e => P e s) =
      variationalFreeEnergy P Q.pmf s / Real.log 2 :=
    klDiv2_eq_klDiv_div_log_two Q (fun e => P e s)
  linarith

/-- **Posterior Cross-Entropy Decomposition of Variational Free Energy in Bits**:
`F(Q, s) / ln 2 + H(Q) = E_{e ~ Q}[-log₂ P(e | s)] - log₂ P(s)`. -/
theorem variationalFreeEnergy_bits_add_shannon_eq_posterior_crossEntropy
    {Ext Sens : Type*} [Fintype Ext] {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    (Q : SOA.Bounded.Dist Ext) (hQ_pos : ∀ e, 0 < Q.pmf e) (s : Sens) :
    variationalFreeEnergy P Q.pmf s / Real.log 2 + SOA.Bounded.shannonEntropy Q =
      SOA.Bounded.crossEntropy Q (bayesPosterior P s) -
        Real.logb 2 (modelEvidence P s) := by
  have hpost_pos : ∀ e, 0 < Q.pmf e → 0 < bayesPosterior P s e :=
    fun e _ => bayesPosterior_pos hP_pos Q.sum_eq_one s e
  have hce := SOA.Bounded.crossEntropy_eq_shannon_add_kl Q hpost_pos
  have hvfe := variationalFreeEnergy_div_log_two_eq_klDiv2_sub_logb hP_pos Q hQ_pos s
  linarith

end InformationBridge

/-! ### 2. Isomorphism Between `DynamicalBlanket` and Chronological Agency (`SOA.Agency`) -/

section BlanketChronologicalIsomorphism

/-- Initial element `x₀` of a finite-horizon trajectory `Traj X T`. -/
def trajHead {X : Type*} : ∀ {T : ℕ}, Traj X T → X
  | 0, x => x
  | _ + 1, (h, _) => trajHead h

/-- Subsequent elements `[x₁, …, x_T]` (length `T`) of `Traj X T`. -/
def trajTail {X : Type*} : ∀ {T : ℕ}, Traj X T → List X
  | 0, _ => []
  | _ + 1, (h, x) => trajTail h ++ [x]

/-- Full list `[x₀, …, x_T]` (length `T + 1`) of `Traj X T`. -/
def trajToList {X : Type*} {T : ℕ} (h : Traj X T) : List X :=
  trajHead h :: trajTail h

/-- Prefix list `[x₀, …, x_{T-1}]` (length `T`) of `Traj X T`, omitting the terminal element `x_T`. -/
def trajInitList {X : Type*} : ∀ {T : ℕ}, Traj X T → List X
  | 0, _ => []
  | _ + 1, (h, _) => trajHead h :: trajTail h

@[simp] lemma length_trajTail {X : Type*} : ∀ {T : ℕ} (h : Traj X T),
    (trajTail h).length = T
  | 0, _ => rfl
  | _ + 1, (h, _) => by simp [trajTail, length_trajTail h]

@[simp] lemma length_trajToList {X : Type*} {T : ℕ} (h : Traj X T) :
    (trajToList h).length = T + 1 := by
  simp [trajToList]

@[simp] lemma length_trajInitList {X : Type*} : ∀ {T : ℕ} (h : Traj X T),
    (trajInitList h).length = T
  | 0, _ => rfl
  | _ + 1, (h, _) => by simp [trajInitList]

lemma getLastD_trajHead_trajTail {X : Type*} : ∀ {T : ℕ} (h : Traj X T),
    (trajTail h).getLastD (trajHead h) = h.last
  | 0, _ => rfl
  | _ + 1, (h, x) => by
      simp [trajHead, trajTail, Traj.last]

lemma trajInitList_succ_eq {X : Type*} : ∀ {T : ℕ} (h : Traj X T) (x : X),
    trajInitList (T := T + 1) (h, x) = trajInitList h ++ [h.last]
  | 0, _, _ => rfl
  | _ + 1, (_, _), _ => rfl

lemma trajToList_eq_trajInitList_append_last {X : Type*} : ∀ {T : ℕ} (h : Traj X T),
    trajToList h = trajInitList h ++ [h.last]
  | 0, _ => rfl
  | _ + 1, (_, _) => rfl

lemma trajToList_succ {X : Type*} {T : ℕ} (h : Traj X T) (x : X) :
    trajToList (T := T + 1) (h, x) = trajToList h ++ [x] := rfl

/-- Forward external-state filter `d_t(e_t)` starting from external weight `d : Ext → ℝ` and
sensory state `s : Sens`, stepped along equal-length action and sensory lists `(as, ss)`. -/
noncomputable def envRun {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) :
    (Ext → ℝ) → Sens → List Act → List Sens → (Ext → ℝ)
  | d, _s, [], [] => d
  | d, s, a :: as, s' :: ss =>
      envRun E (fun e' => ∑ e : Ext, d e * E.step e s a e' s') s' as ss
  | _d, _s, _, _ => fun _ => 0

lemma envRun_append {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act)
    (d : Ext → ℝ) (s : Sens) {as : List Act} {ss : List Sens}
    (hlen : as.length = ss.length) (a : Act) (s' : Sens) :
    envRun E d s (as ++ [a]) (ss ++ [s']) =
      fun e' => ∑ e : Ext, envRun E d s as ss e * E.step e (ss.getLastD s) a e' s' := by
  induction as generalizing d s ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a₁ as ih =>
    cases ss with
    | nil => simp at hlen
    | cons s₁ ss =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simpa only [List.cons_append, envRun, List.getLastD_cons] using ih _ s₁ hlen

lemma envRun_nonneg {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act)
    {d : Ext → ℝ} (hd : ∀ e, 0 ≤ d e) (s : Sens) (as : List Act) (ss : List Sens) (e : Ext) :
    0 ≤ envRun E d s as ss e := by
  induction as generalizing d s ss e with
  | nil =>
    cases ss with
    | nil => exact hd e
    | cons _ _ => exact le_rfl
  | cons a₁ as ih =>
    cases ss with
    | nil => exact le_rfl
    | cons s₁ ss =>
      exact ih (fun e' => Finset.sum_nonneg fun e₀ _ => mul_nonneg (hd e₀) (E.step_nonneg _ _ _ _ _))
        s₁ ss e

/-- Real-valued chronological environment weight `ν(s₀..s_T ‖ a_trig, a₀..a_{T-1})` induced by a
generative external environment `E : GenerativeEnv Ext Sens Act`. -/
noncomputable def blanketChronEnvReal {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) :
    List Act → List Sens → ℝ
  | [], [] => 1
  | _a_trig :: as, s₀ :: ss =>
      if as.length = ss.length then
        ∑ e_T : Ext, envRun E (fun e₀ => E.init e₀ s₀) s₀ as ss e_T
      else 0
  | _, _ => 0

/-- `ℝ≥0∞`-valued chronological environment induced by `E : GenerativeEnv Ext Sens Act`. -/
noncomputable def blanketChronEnv {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) (as : List Act) (ss : List Sens) : ℝ≥0∞ :=
  ENNReal.ofReal (blanketChronEnvReal E as ss)

lemma blanketChronEnvReal_nonneg {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) (as : List Act) (ss : List Sens) :
    0 ≤ blanketChronEnvReal E as ss := by
  rcases as with _ | ⟨a_trig, as⟩ <;> rcases ss with _ | ⟨s₀, ss⟩
  · exact zero_le_one
  · exact le_rfl
  · exact le_rfl
  · simp only [blanketChronEnvReal]
    split_ifs
    · exact Finset.sum_nonneg fun e_T _ =>
        envRun_nonneg E (fun e₀ => E.init_nonneg e₀ s₀) s₀ as ss e_T
    · exact le_rfl

/-- **Every generative blanket environment induces a proper chronological measure (`IsChronMeasure`)**:
`blanketChronEnv E` assigns mass `1` to `([], [])`, vanishes off equal-length histories, and
satisfies exact chronological percept-additivity for every next action `a : Act`. -/
theorem isChronMeasure_blanketChronEnv {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) :
    IsChronMeasure (blanketChronEnv E) where
  nil := by simp [blanketChronEnv, blanketChronEnvReal]
  length_ne {as ss} hne := by
    rcases as with _ | ⟨a_trig, as⟩ <;> rcases ss with _ | ⟨s₀, ss⟩
    · exact absurd rfl hne
    · simp [blanketChronEnv, blanketChronEnvReal]
    · simp [blanketChronEnv, blanketChronEnvReal]
    · have hne' : as.length ≠ ss.length := fun h => hne (by simp [h])
      simp [blanketChronEnv, blanketChronEnvReal, hne']
  chron_additive as ss hlen a := by
    simp only [blanketChronEnv]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun s' _ => blanketChronEnvReal_nonneg E (as ++ [a]) (ss ++ [s']))]
    congr 1
    rcases as with _ | ⟨a_trig, as'⟩
    · have hss : ss = [] := List.length_eq_zero_iff.mp hlen.symm
      subst hss
      simp only [List.nil_append, blanketChronEnvReal, envRun, List.length_nil, ↓reduceIte]
      rw [Finset.sum_comm, E.init_sum_one]
    · rcases ss with _ | ⟨s₀, ss'⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.cons_append, blanketChronEnvReal, List.length_append,
          List.length_singleton, hlen, ↓reduceIte]
        simp_rw [envRun_append E (fun e₀ => E.init e₀ s₀) s₀ hlen a]
        have hswap :
            (∑ s' : Sens, ∑ e' : Ext, ∑ e : Ext,
                envRun E (fun e₀ => E.init e₀ s₀) s₀ as' ss' e *
                  E.step e (ss'.getLastD s₀) a e' s') =
            ∑ e : Ext, ∑ e' : Ext, ∑ s' : Sens,
              envRun E (fun e₀ => E.init e₀ s₀) s₀ as' ss' e *
                E.step e (ss'.getLastD s₀) a e' s' := by
          let e3 : (Sens × Ext × Ext) ≃ (Ext × Ext × Sens) :=
            { toFun := fun ⟨s', e', e⟩ => (e, e', s')
              invFun := fun ⟨e, e', s'⟩ => (s', e', e)
              left_inv := fun ⟨_, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _⟩ => rfl }
          simpa only [Fintype.sum_prod_type] using
            Fintype.sum_equiv e3
              (fun p => envRun E (fun e₀ => E.init e₀ s₀) s₀ as' ss' p.2.2 *
                E.step p.2.2 (ss'.getLastD s₀) a p.2.1 p.1)
              (fun q => envRun E (fun e₀ => E.init e₀ s₀) s₀ as' ss' q.1 *
                E.step q.1 (ss'.getLastD s₀) a q.2.1 q.2.2)
              (fun ⟨_, _, _⟩ => rfl)
        rw [hswap]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [← Finset.mul_sum, E.step_sum_one, mul_one]

/-- Exact evaluation of `envRun` on `Traj` representations: `envRun` equals `envCausalState`. -/
lemma envRun_traj_eq_envCausalState {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) :
    ∀ (T : ℕ) (sh : Traj Sens T) (ah : Traj Act T) (e : Ext),
      envRun E (fun e₀ => E.init e₀ (trajHead sh)) (trajHead sh)
        (trajInitList ah) (trajTail sh) e =
      envCausalState E T e sh ah
  | 0, _, _, _ => rfl
  | T + 1, (sh, s'), (ah, a'), e' => by
      have hlen : (trajInitList ah).length = (trajTail sh).length := by simp
      change envRun E (fun e₀ => E.init e₀ (trajHead sh)) (trajHead sh)
          (trajInitList (T := T + 1) (ah, a')) (trajTail sh ++ [s']) e' =
        ∑ e : Ext, envCausalState E T e sh ah * E.step e sh.last ah.last e' s'
      rw [trajInitList_succ_eq, envRun_append E _ _ hlen, getLastD_trajHead_trajTail]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [envRun_traj_eq_envCausalState E T sh ah e]

/-- Exact evaluation of `blanketChronEnvReal` on `(a_start :: trajInitList ah)` and `trajToList sh`:
it equals `sensoryCausalMarginal E T sh ah`. -/
theorem blanketChronEnvReal_traj_eq {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) (a_start : Act) (T : ℕ) (sh : Traj Sens T) (ah : Traj Act T) :
    blanketChronEnvReal E (a_start :: trajInitList ah) (trajToList sh) =
      sensoryCausalMarginal E T sh ah := by
  simp only [trajToList, blanketChronEnvReal, length_trajInitList, length_trajTail, ↓reduceIte,
    sensoryCausalMarginal]
  exact Finset.sum_congr rfl fun e _ => envRun_traj_eq_envCausalState E T sh ah e

/-- Forward internal-state filter `w_t(i_t)` marginalising over past internal states `i_{0..t-1}`
along subsequent sensory/action steps `(ss, as)`. -/
noncomputable def agentRun {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    (A : GenerativeAgent Sens Act IntSt) :
    (IntSt → ℝ) → Sens → Act → List Sens → List Act → (IntSt → ℝ)
  | w, _s, _a, [], [] => w
  | w, s, a, s' :: ss, a' :: as =>
      agentRun A (fun i' => ∑ i : IntSt, w i * A.step s a i s' a' i') s' a' ss as
  | _w, _s, _a, _, _ => fun _ => 0

lemma agentRun_append {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    (A : GenerativeAgent Sens Act IntSt)
    (w : IntSt → ℝ) (s : Sens) (a : Act) {ss : List Sens} {as : List Act}
    (hlen : ss.length = as.length) (s' : Sens) (a' : Act) :
    agentRun A w s a (ss ++ [s']) (as ++ [a']) =
      fun i' => ∑ i : IntSt,
        agentRun A w s a ss as i * A.step (ss.getLastD s) (as.getLastD a) i s' a' i' := by
  induction ss generalizing w s a as with
  | nil =>
    cases as with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons s₁ ss ih =>
    cases as with
    | nil => simp at hlen
    | cons a₁ as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simpa only [List.cons_append, agentRun, List.getLastD_cons] using ih _ s₁ a₁ hlen

lemma agentRun_nonneg {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    (A : GenerativeAgent Sens Act IntSt)
    {w : IntSt → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Sens) (a : Act)
    (ss : List Sens) (as : List Act) (i : IntSt) :
    0 ≤ agentRun A w s a ss as i := by
  induction ss generalizing w s a as i with
  | nil =>
    cases as with
    | nil => exact hw i
    | cons _ _ => exact le_rfl
  | cons s₁ ss ih =>
    cases as with
    | nil => exact le_rfl
    | cons a₁ as =>
      exact ih (fun i' => Finset.sum_nonneg fun i₀ _ => mul_nonneg (hw i₀) (A.step_nonneg _ _ _ _ _ _))
        s₁ a₁ as i

/-- Real-valued causal policy weight `π(a_trig, a₀..a_t ‖ s₀..s_t)` obtained by marginalising out
the internal recognition trajectory `i_{0..t} : Traj IntSt t` from `A` with initial trigger prior
`initAct : Act → ℝ`. -/
noncomputable def blanketPolicyReal {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    (initAct : Act → ℝ) (A : GenerativeAgent Sens Act IntSt) :
    List Act → List Sens → ℝ
  | [], _ => 1
  | [a_trig], _ => initAct a_trig
  | a_trig :: a₀ :: as_rest, ss =>
      match ss.take (as_rest.length + 1) with
      | [] => 0
      | s₀ :: ss_rest =>
          if ss_rest.length = as_rest.length then
            initAct a_trig *
              ∑ i_last : IntSt,
                agentRun A (fun i₀ => A.init s₀ a₀ i₀) s₀ a₀ ss_rest as_rest i_last
          else 0

/-- `ℝ≥0∞`-valued chronological policy induced by marginalising internal states of `A`. -/
noncomputable def blanketPolicy {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    (initAct : Act → ℝ) (A : GenerativeAgent Sens Act IntSt)
    (as : List Act) (ss : List Sens) : ℝ≥0∞ :=
  ENNReal.ofReal (blanketPolicyReal initAct A as ss)

/-- Point-mass trigger distribution `δ_{a_start}` on `Act`. -/
def triggerPointMass {Act : Type*} [DecidableEq Act] (a_start : Act) (a : Act) : ℝ :=
  if a = a_start then 1 else 0

lemma triggerPointMass_nonneg {Act : Type*} [DecidableEq Act] (a_start a : Act) :
    0 ≤ triggerPointMass a_start a := by
  unfold triggerPointMass; split_ifs <;> norm_num

lemma triggerPointMass_sum_one {Act : Type*} [Fintype Act] [DecidableEq Act] (a_start : Act) :
    ∑ a : Act, triggerPointMass a_start a = 1 := by
  simp [triggerPointMass]

lemma blanketPolicyReal_nonneg {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    {initAct : Act → ℝ} (hinit0 : ∀ a, 0 ≤ initAct a)
    (A : GenerativeAgent Sens Act IntSt) (as : List Act) (ss : List Sens) :
    0 ≤ blanketPolicyReal initAct A as ss := by
  rcases as with _ | ⟨a_trig, _ | ⟨a₀, as_rest⟩⟩
  · exact zero_le_one
  · exact hinit0 a_trig
  · rcases h : ss.take (as_rest.length + 1) with _ | ⟨s₀, ss_rest⟩ <;>
      simp only [blanketPolicyReal, h]
    · exact le_rfl
    · split_ifs
      · exact mul_nonneg (hinit0 a_trig)
          (Finset.sum_nonneg fun i_last _ =>
            agentRun_nonneg A (fun i₀ => A.init_nonneg s₀ a₀ i₀) s₀ a₀ ss_rest as_rest i_last)
      · exact le_rfl

/-- **Every internal active-inference kernel marginalises to a proper policy measure (`IsPolicyMeasure`)**:
`blanketPolicy initAct A` is causal (`percept_invariant`) and normalized (`action_additive`) over
`Act` at every interaction step. -/
theorem isPolicyMeasure_blanketPolicy {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    {initAct : Act → ℝ} (hinit0 : ∀ a, 0 ≤ initAct a) (hinit1 : ∑ a, initAct a = 1)
    (A : GenerativeAgent Sens Act IntSt) :
    IsPolicyMeasure (blanketPolicy initAct A) where
  nil := by simp [blanketPolicy, blanketPolicyReal]
  percept_invariant as ss hlen a s := by
    simp only [blanketPolicy]
    congr 1
    rcases as with _ | ⟨a_trig, _ | ⟨a₀, as₀⟩⟩
    · rfl
    · simp only [List.cons_append, List.nil_append, blanketPolicyReal, List.length_nil, zero_add]
      have hss1 : 1 ≤ ss.length := by simp at hlen; omega
      rw [List.take_append_of_le_length hss1]
    · simp only [List.cons_append, blanketPolicyReal, List.length_append, List.length_singleton]
      have hss_len : as₀.length + 1 + 1 ≤ ss.length := by
        simp only [List.length_cons] at hlen; omega
      rw [List.take_append_of_le_length hss_len]
  action_additive as ss hlen := by
    simp only [blanketPolicy]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun a _ => blanketPolicyReal_nonneg hinit0 A (as ++ [a]) ss)]
    congr 1
    rcases as with _ | ⟨a_trig, _ | ⟨a₀, as₀⟩⟩
    · simp [blanketPolicyReal, hinit1]
    · rcases ss with _ | ⟨s₀, _ | _⟩
      · simp at hlen
      · simp [blanketPolicyReal, agentRun, ← Finset.mul_sum, A.init_sum_one s₀]
      · simp at hlen
    · rcases ss with _ | ⟨s₀, ss₁⟩
      · simp at hlen
      · have hss₁_len : ss₁.length = as₀.length + 1 := by
          simp only [List.length_cons] at hlen; omega
        rcases List.eq_nil_or_concat' ss₁ with rfl | ⟨ss_prev, s_last, rfl⟩
        · simp at hss₁_len
        · have hprev_len : ss_prev.length = as₀.length := by
            simp only [List.length_append, List.length_singleton] at hss₁_len; omega
          have htake_rhs :
              List.take (as₀.length + 1) (s₀ :: (ss_prev ++ [s_last])) = s₀ :: ss_prev := by
            simp [List.take_left' hprev_len]
          have htake_lhs :
              List.take (as₀.length + 1 + 1) (s₀ :: (ss_prev ++ [s_last])) =
                s₀ :: (ss_prev ++ [s_last]) :=
            List.take_of_length_le (by simp [hprev_len])
          simp only [List.cons_append, blanketPolicyReal, List.length_append,
            List.length_singleton, htake_rhs, htake_lhs, hprev_len, ↓reduceIte,
            ← Finset.mul_sum]
          congr 1
          simp_rw [agentRun_append A (fun i₀ => A.init s₀ a₀ i₀) s₀ a₀ hprev_len s_last]
          have hswap :
              (∑ a : Act, ∑ i' : IntSt, ∑ i : IntSt,
                  agentRun A (fun i₀ => A.init s₀ a₀ i₀) s₀ a₀ ss_prev as₀ i *
                    A.step (ss_prev.getLastD s₀) (as₀.getLastD a₀) i s_last a i') =
              ∑ i : IntSt, ∑ a : Act, ∑ i' : IntSt,
                agentRun A (fun i₀ => A.init s₀ a₀ i₀) s₀ a₀ ss_prev as₀ i *
                  A.step (ss_prev.getLastD s₀) (as₀.getLastD a₀) i s_last a i' := by
            simpa only [Fintype.sum_prod_type] using
              Fintype.sum_equiv (Equiv.prodComm (Act × IntSt) IntSt)
                (fun p => agentRun A (fun i₀ => A.init s₀ a₀ i₀) s₀ a₀ ss_prev as₀ p.2 *
                  A.step (ss_prev.getLastD s₀) (as₀.getLastD a₀) p.2 s_last p.1.1 p.1.2)
                (fun q => agentRun A (fun i₀ => A.init s₀ a₀ i₀) s₀ a₀ ss_prev as₀ q.1 *
                  A.step (ss_prev.getLastD s₀) (as₀.getLastD a₀) q.1 s_last q.2.1 q.2.2)
                (fun ⟨⟨_, _⟩, _⟩ => rfl)
          rw [hswap]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Finset.mul_sum, A.step_sum_one, mul_one]

/-- Coupling `blanketChronEnv E` with `blanketPolicy initAct A` via `dual` produces a proper
stream measure `SOA.Stream.IsMeasure` over `List (Act × Sens)`. -/
theorem isMeasure_blanketDual {Ext Sens Act IntSt : Type*}
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]
    (E : GenerativeEnv Ext Sens Act)
    {initAct : Act → ℝ} (hinit0 : ∀ a, 0 ≤ initAct a) (hinit1 : ∑ a, initAct a = 1)
    (A : GenerativeAgent Sens Act IntSt) :
    SOA.Stream.IsMeasure (dual (blanketChronEnv E) (blanketPolicy initAct A)) :=
  isMeasure_dual (isChronMeasure_blanketChronEnv E) (isPolicyMeasure_blanketPolicy hinit0 hinit1 A)

/-- Continuation-passing marginalisation identity: `agentRun` integrates against any terminal test
function `f : IntSt → ℝ` to the exact sum of `agentCausalKernel` over `ih : Traj IntSt T`. -/
lemma sum_agentRun_mul_eq_sum_agentCausalKernel {Sens Act IntSt : Type*}
    [Fintype Act] [Fintype IntSt] (A : GenerativeAgent Sens Act IntSt) :
    ∀ (T : ℕ) (sh : Traj Sens T) (ah : Traj Act T) (f : IntSt → ℝ),
      (∑ i : IntSt,
          agentRun A (fun i₀ => A.init (trajHead sh) (trajHead ah) i₀)
            (trajHead sh) (trajHead ah) (trajTail sh) (trajTail ah) i * f i) =
      ∑ ih : Traj IntSt T, agentCausalKernel A T sh ah ih * f ih.last
  | 0, _, _, _ => rfl
  | T + 1, (sh, s'), (ah, a'), f => by
      have hlen : (trajTail sh).length = (trajTail ah).length := by simp
      change (∑ i' : IntSt,
          agentRun A (fun i₀ => A.init (trajHead sh) (trajHead ah) i₀)
            (trajHead sh) (trajHead ah) (trajTail sh ++ [s']) (trajTail ah ++ [a']) i' * f i') =
        ∑ ih : Traj IntSt T × IntSt,
          (agentCausalKernel A T sh ah ih.1 *
            A.step sh.last ah.last ih.1.last s' a' ih.2) * f ih.2
      rw [agentRun_append A _ _ _ hlen s' a',
        getLastD_trajHead_trajTail, getLastD_trajHead_trajTail]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_agentRun_mul_eq_sum_agentCausalKernel A T sh ah
        (fun i => ∑ i' : IntSt, A.step sh.last ah.last i s' a' i' * f i')]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ih₀ _ => ?_
      simp only [Finset.mul_sum]

/-- Exact evaluation of `blanketPolicyReal` on `(a_start :: trajToList ah)` and `trajToList sh`
under the deterministic start trigger `triggerPointMass a_start`. -/
theorem blanketPolicyReal_traj_eq {Sens Act IntSt : Type*}
    [Fintype Act] [Fintype IntSt] [DecidableEq Act]
    (a_start : Act) (A : GenerativeAgent Sens Act IntSt)
    (T : ℕ) (sh : Traj Sens T) (ah : Traj Act T) :
    blanketPolicyReal (triggerPointMass a_start) A
      (a_start :: trajToList ah) (trajToList sh) =
      ∑ ih : Traj IntSt T, agentCausalKernel A T sh ah ih := by
  have htake : List.take (T + 1) (trajHead sh :: trajTail sh) = trajHead sh :: trajTail sh :=
    List.take_of_length_le (by simp)
  simp only [trajToList, blanketPolicyReal, length_trajTail, htake, ↓reduceIte,
    triggerPointMass, one_mul]
  simpa only [mul_one] using
    sum_agentRun_mul_eq_sum_agentCausalKernel A T sh ah (fun _ => 1)

/-- **Active-Inference / AIXI Coupling Theorem (`blanket_traj_eq_chronological_dual`)**:
for any generative active-inference loop `DynamicalBlanket.ofGenerative E A` and start trigger
`a_start : Act`, the sensory-active blanket trajectory distribution `blanketProb (D.trajDist T) sh ah`
equals Wyeth–Hutter's dualistic coupling `dual (blanketChronEnv E) (blanketPolicy ... A)`
summed over the post-terminal percept `s_{T+1} : Sens` (which has not yet occurred at horizon `T`). -/
theorem blanket_traj_eq_chronological_dual {Ext Sens Act IntSt : Type*}
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt] [DecidableEq Act]
    (a_start : Act) (E : GenerativeEnv Ext Sens Act) (A : GenerativeAgent Sens Act IntSt)
    (T : ℕ) (sh : Traj Sens T) (ah : Traj Act T) :
    (∑ s_next : Sens,
        dual (blanketChronEnv E) (blanketPolicy (triggerPointMass a_start) A)
          (List.zip (a_start :: trajToList ah) (trajToList sh ++ [s_next]))) =
      ENNReal.ofReal
        (blanketProb ((DynamicalBlanket.ofGenerative E A).trajDist T) sh ah) := by
  have hν := isChronMeasure_blanketChronEnv E
  have hπ := isPolicyMeasure_blanketPolicy
    (triggerPointMass_nonneg a_start) (triggerPointMass_sum_one a_start) A
  set as₀ : List Act := a_start :: trajInitList ah
  set ss₀ : List Sens := trajToList sh
  have hlen₀ : as₀.length = ss₀.length := by simp [as₀, ss₀]
  have has_eq : a_start :: trajToList ah = as₀ ++ [ah.last] := by
    simp only [as₀, List.cons_append]
    congr 1
    exact trajToList_eq_trajInitList_append_last ah
  have hterm : ∀ s_next : Sens,
      dual (blanketChronEnv E) (blanketPolicy (triggerPointMass a_start) A)
        (List.zip (a_start :: trajToList ah) (ss₀ ++ [s_next])) =
      blanketPolicy (triggerPointMass a_start) A (as₀ ++ [ah.last]) ss₀ *
        blanketChronEnv E (as₀ ++ [ah.last]) (ss₀ ++ [s_next]) := by
    intro s_next
    have hlen_ext : (as₀ ++ [ah.last]).length = (ss₀ ++ [s_next]).length := by simp [hlen₀]
    rw [has_eq, dual, List.map_fst_zip hlen_ext.le, List.map_snd_zip hlen_ext.ge,
      hπ.percept_invariant as₀ ss₀ hlen₀ ah.last s_next]
  simp_rw [hterm, ← Finset.mul_sum, hν.chron_additive as₀ ss₀ hlen₀ ah.last, ← has_eq]
  rw [blanketPolicy, blanketPolicyReal_traj_eq, blanketChronEnv, blanketChronEnvReal_traj_eq]
  have hpol_nonneg : 0 ≤ ∑ ih : Traj IntSt T, agentCausalKernel A T sh ah ih :=
    blanketPolicyReal_traj_eq a_start A T sh ah ▸
      blanketPolicyReal_nonneg (triggerPointMass_nonneg a_start) A
        (a_start :: trajToList ah) ss₀
  rw [← ENNReal.ofReal_mul hpol_nonneg]
  congr 1
  simp only [blanketProb, trajDist_ofGenerative_eq, sensoryCausalMarginal, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- **Pointwise Pair-Stream Dual Evaluation (`dual_blanket_eq_sum_lastAct_blanketProb`)**:
on a single interaction history `List.zip (a_start :: trajToList ah_prev) (trajToList sh)` of
length `T + 2` (without summing over any future percept), `dual` equals the marginal of
`blanketProb ((DynamicalBlanket.ofGenerative E A).trajDist (T + 1)) sh (ah_prev, a_last)` over
the not-yet-executed terminal action `a_last : Act`. -/
theorem dual_blanket_eq_sum_lastAct_blanketProb {Ext Sens Act IntSt : Type*}
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt] [DecidableEq Act]
    (a_start : Act) (E : GenerativeEnv Ext Sens Act) (A : GenerativeAgent Sens Act IntSt)
    (T : ℕ) (sh : Traj Sens (T + 1)) (ah_prev : Traj Act T) :
    dual (blanketChronEnv E) (blanketPolicy (triggerPointMass a_start) A)
      (List.zip (a_start :: trajToList ah_prev) (trajToList sh)) =
    ENNReal.ofReal
      (∑ a_last : Act,
        blanketProb ((DynamicalBlanket.ofGenerative E A).trajDist (T + 1))
          sh (ah_prev, a_last)) := by
  rcases sh with ⟨sh₀, s_last⟩
  have hπ := isPolicyMeasure_blanketPolicy
    (triggerPointMass_nonneg a_start) (triggerPointMass_sum_one a_start) A
  have hlen : (a_start :: trajToList ah_prev).length =
      (trajToList (T := T + 1) (sh₀, s_last)).length := by simp
  rw [dual, List.map_fst_zip hlen.le, List.map_snd_zip hlen.ge, trajToList_succ sh₀ s_last]
  have hpinv :
      blanketPolicy (triggerPointMass a_start) A
        (a_start :: trajToList ah_prev) (trajToList sh₀ ++ [s_last]) =
      blanketPolicy (triggerPointMass a_start) A
        (a_start :: trajToList ah_prev) (trajToList sh₀) := by
    have hcons : a_start :: trajToList ah_prev =
        (a_start :: trajInitList ah_prev) ++ [ah_prev.last] := by
      simp only [List.cons_append]; congr 1
      exact trajToList_eq_trajInitList_append_last ah_prev
    rw [hcons]
    exact hπ.percept_invariant (a_start :: trajInitList ah_prev) (trajToList sh₀)
      (by simp) ah_prev.last s_last
  rw [hpinv, ← trajToList_succ sh₀ s_last]
  have hinit_eq : a_start :: trajToList ah_prev =
      a_start :: trajInitList (T := T + 1) (ah_prev, a_start) := rfl
  rw [blanketPolicy, blanketPolicyReal_traj_eq]
  rw [hinit_eq, blanketChronEnv, blanketChronEnvReal_traj_eq]
  have hpol_nonneg :
      0 ≤ ∑ ih : Traj IntSt T, agentCausalKernel A T sh₀ ah_prev ih :=
    blanketPolicyReal_traj_eq a_start A T sh₀ ah_prev ▸
      blanketPolicyReal_nonneg (triggerPointMass_nonneg a_start) A
        (a_start :: trajToList ah_prev) (trajToList sh₀)
  rw [← ENNReal.ofReal_mul hpol_nonneg]
  congr 1
  have hsum_act :
      (∑ a_last : Act, ∑ ih : Traj IntSt (T + 1),
          agentCausalKernel A (T + 1) (sh₀, s_last) (ah_prev, a_last) ih) =
        ∑ ih₀ : Traj IntSt T, agentCausalKernel A T sh₀ ah_prev ih₀ := by
    simp_rw [Fintype.sum_prod_type]
    have hswap :
        (∑ a_last : Act, ∑ ih₀ : Traj IntSt T, ∑ i_last : IntSt,
            agentCausalKernel A T sh₀ ah_prev ih₀ *
              A.step sh₀.last ah_prev.last ih₀.last s_last a_last i_last) =
        ∑ ih₀ : Traj IntSt T, ∑ a_last : Act, ∑ i_last : IntSt,
          agentCausalKernel A T sh₀ ah_prev ih₀ *
            A.step sh₀.last ah_prev.last ih₀.last s_last a_last i_last := by
      rw [Finset.sum_comm]
    change (∑ a_last : Act, ∑ ih₀ : Traj IntSt T, ∑ i_last : IntSt,
        agentCausalKernel A T sh₀ ah_prev ih₀ *
          A.step sh₀.last ah_prev.last ih₀.last s_last a_last i_last) = _
    rw [hswap]
    refine Finset.sum_congr rfl fun ih₀ _ => ?_
    simp only [← Finset.mul_sum, A.step_sum_one, mul_one]
  have hsens_indep : ∀ a_last : Act,
      sensoryCausalMarginal E (T + 1) (sh₀, s_last) (ah_prev, a_last) =
        sensoryCausalMarginal E (T + 1) (sh₀, s_last) (ah_prev, a_start) :=
    fun a_last => sensoryCausalMarginal_indep_lastAct E T (sh₀, s_last) ah_prev a_last a_start
  simp only [blanketProb, trajDist_ofGenerative_eq, ← Finset.mul_sum, ← Finset.sum_mul]
  change (∑ ih : Traj IntSt T, agentCausalKernel A T sh₀ ah_prev ih) *
      sensoryCausalMarginal E (T + 1) (sh₀, s_last) (ah_prev, a_start) =
    ∑ a_last : Act,
      sensoryCausalMarginal E (T + 1) (sh₀, s_last) (ah_prev, a_last) *
        ∑ ih : Traj IntSt (T + 1),
          agentCausalKernel A (T + 1) (sh₀, s_last) (ah_prev, a_last) ih
  simp_rw [hsens_indep, ← Finset.mul_sum, hsum_act, mul_comm]

/-- Simultaneous reconstruction of `Traj Sens t` and `Traj Act t` from equal-length lists without
dependent length casts. -/
private lemma exists_traj_pair {Sens Act : Type*} (s₀ : Sens) (a_end : Act) :
    ∀ (t : ℕ) (as' : List Act) (ss' : List Sens),
      as'.length = t → ss'.length = t →
      ∃ (sh : Traj Sens t) (ah : Traj Act t),
        trajHead sh = s₀ ∧ trajTail sh = ss' ∧ trajInitList ah = as' ∧ ah.last = a_end := by
  intro t
  induction t generalizing a_end with
  | zero =>
    intro as' ss' has hss
    rw [List.length_eq_zero_iff.mp has, List.length_eq_zero_iff.mp hss]
    exact ⟨s₀, a_end, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    intro as' ss' has hss
    rcases List.eq_nil_or_concat' as' with rfl | ⟨as₀, a_prev, rfl⟩
    · simp at has
    rcases List.eq_nil_or_concat' ss' with rfl | ⟨ss₀, s_last, rfl⟩
    · simp at hss
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at has hss
    obtain ⟨sh₀, ah₀, hhead, htail, hinit, hlast⟩ := ih a_prev as₀ ss₀ has hss
    refine ⟨(sh₀, s_last), (ah₀, a_end), hhead, ?_, ?_, rfl⟩
    · simp [trajTail, htail]
    · rw [trajInitList_succ_eq, hinit, hlast]

/-- Matching `sensoryCausalMarginal` up to horizon `T` implies identical chronological environments
`blanketChronEnv` on all action/percept histories of length `≤ T + 1`. -/
theorem blanketChronEnv_eq_of_sensoryCausalMarginal_eq {Ext₁ Ext₂ Sens Act : Type*}
    [Fintype Ext₁] [Fintype Ext₂] [Fintype Sens]
    (E₁ : GenerativeEnv Ext₁ Sens Act) (E₂ : GenerativeEnv Ext₂ Sens Act)
    {T : ℕ} (hsens : ∀ t ≤ T, sensoryCausalMarginal E₁ t = sensoryCausalMarginal E₂ t)
    {as : List Act} (has : as.length ≤ T + 1) (ss : List Sens) :
    blanketChronEnv E₁ as ss = blanketChronEnv E₂ as ss := by
  simp only [blanketChronEnv]
  congr 1
  rcases as with _ | ⟨a_trig, as'⟩ <;> rcases ss with _ | ⟨s₀, ss'⟩
  · rfl
  · rfl
  · rfl
  · by_cases hlen : as'.length = ss'.length
    · have ht : as'.length ≤ T := by simp only [List.length_cons] at has; omega
      obtain ⟨sh, ah, hhead, htail, hinit, -⟩ :=
        exists_traj_pair s₀ a_trig as'.length as' ss' rfl hlen.symm
      have hss_eq : s₀ :: ss' = trajToList sh := by simp [trajToList, hhead, htail]
      rw [← hinit, hss_eq, blanketChronEnvReal_traj_eq, blanketChronEnvReal_traj_eq,
        hsens as'.length ht]
    · simp [blanketChronEnvReal, hlen]

/-- **Chronological Dual Indistinguishability Across a Dynamical Markov Blanket**:
any two external generative processes sharing causal sensory marginals up to horizon `T` induce
identical `dual` distributions for **every** chronological policy `π` on all histories
`h : List (Act × Sens)` of length `≤ T + 1`. -/
theorem dual_blanket_sensory_indistinguishability {Ext₁ Ext₂ Sens Act : Type*}
    [Fintype Ext₁] [Fintype Ext₂] [Fintype Sens]
    (E₁ : GenerativeEnv Ext₁ Sens Act) (E₂ : GenerativeEnv Ext₂ Sens Act)
    {T : ℕ} (hsens : ∀ t ≤ T, sensoryCausalMarginal E₁ t = sensoryCausalMarginal E₂ t)
    (π : List Act → List Sens → ℝ≥0∞)
    {h : List (Act × Sens)} (hh : h.length ≤ T + 1) :
    dual (blanketChronEnv E₁) π h = dual (blanketChronEnv E₂) π h := by
  simp only [dual]
  rw [blanketChronEnv_eq_of_sensoryCausalMarginal_eq E₁ E₂ hsens (by simp [hh])]

private lemma policyValueFrom_congr {A E : Type} [Fintype A] [Fintype E]
    {ν₁ ν₂ : List A → List E → ℝ≥0∞} {N : ℕ}
    (hν : ∀ (as : List A) (es : List E), as.length ≤ N → ν₁ as es = ν₂ as es)
    (γ : ℕ → ℝ) (r : List A → List E → ℝ) (π : List A → List E → ℝ≥0∞) :
    ∀ (k : ℕ) (as : List A) (es : List E), as.length + k ≤ N →
      policyValueFrom ν₁ γ r π as es k = policyValueFrom ν₂ γ r π as es k
  | 0, _, _, _ => rfl
  | k + 1, as, es, hk => by
      simp only [policyValueFrom]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
      have hlen1 : (as ++ [a]).length ≤ N := by simp; omega
      have hlen2 : (as ++ [a]).length + k ≤ N := by simp; omega
      rw [hν (as ++ [a]) (es ++ [e]) hlen1,
        policyValueFrom_congr hν γ r π k (as ++ [a]) (es ++ [e]) hlen2]

/-- **AIXI / Bellman Value Indistinguishability Across a Dynamical Markov Blanket**:
when two external generative processes `E₁` and `E₂` have identical causal sensory marginals up to
horizon `T`, they yield the **exact same finite-horizon Bellman value `policyValue`** at horizon
`m ≤ T + 1` for every discount `γ`, reward `r`, and policy `π` (in particular `blanketPolicy`). -/
theorem policyValue_blanket_sensory_indistinguishability {Ext₁ Ext₂ : Type*} {Sens Act : Type}
    [Fintype Ext₁] [Fintype Ext₂] [Fintype Sens] [Fintype Act]
    (E₁ : GenerativeEnv Ext₁ Sens Act) (E₂ : GenerativeEnv Ext₂ Sens Act)
    {T m : ℕ} (hm : m ≤ T + 1)
    (hsens : ∀ t ≤ T, sensoryCausalMarginal E₁ t = sensoryCausalMarginal E₂ t)
    (γ : ℕ → ℝ) (r : List Act → List Sens → ℝ) (π : List Act → List Sens → ℝ≥0∞) :
    policyValue (blanketChronEnv E₁) γ r m π = policyValue (blanketChronEnv E₂) γ r m π :=
  policyValueFrom_congr
    (fun _ es has =>
      blanketChronEnv_eq_of_sensoryCausalMarginal_eq E₁ E₂ hsens (has.trans hm) es)
    γ r π m [] [] (by simp)

/-- Uniform memoryless internal recognition/action kernel on `Bool`. -/
noncomputable def uniformBoolAgent : GenerativeAgent Bool Bool Bool where
  init _ _ _ := 1 / 4
  init_nonneg _ _ _ := by norm_num
  init_sum_one _ := by simp; norm_num
  step _ _ _ _ _ _ := 1 / 4
  step_nonneg _ _ _ _ _ _ := by norm_num
  step_sum_one _ _ _ _ := by simp; norm_num

/-- **Non-Vacuity Witness for the Active-Inference / Chronological-Agency Bridge**:
instantiates `unitBlanketEnv` (`Unit`) vs `boolBlanketEnv` (`Bool`) coupled with `uniformBoolAgent`:
1. both external worlds induce genuine chronological measures (`IsChronMeasure`) over distinct
   external cardinalities (`card Unit ≠ card Bool`),
2. `uniformBoolAgent` induces a proper `IsPolicyMeasure`,
3. the coupled `dual` stream assigns strictly positive mass `1/8` at `[(false, true), (true, false)]`,
4. both worlds achieve the exact same `policyValue` at every horizon `m : ℕ`. -/
theorem blanket_chronological_nonvacuity_witness :
    let π := blanketPolicy (triggerPointMass false) uniformBoolAgent
    Fintype.card Unit ≠ Fintype.card Bool ∧
      IsChronMeasure (blanketChronEnv unitBlanketEnv) ∧
      IsChronMeasure (blanketChronEnv boolBlanketEnv) ∧
      IsPolicyMeasure π ∧
      dual (blanketChronEnv unitBlanketEnv) π [(false, true), (true, false)] = 1 / 8 ∧
      ∀ (m : ℕ) (γ : ℕ → ℝ) (r : List Bool → List Bool → ℝ),
        policyValue (blanketChronEnv unitBlanketEnv) γ r m π =
          policyValue (blanketChronEnv boolBlanketEnv) γ r m π := by
  intro π
  obtain ⟨hcard, hsens_all⟩ := dynamicalBlanket_nonvacuity_witness
  have hν₁ : IsChronMeasure (blanketChronEnv unitBlanketEnv) :=
    isChronMeasure_blanketChronEnv unitBlanketEnv
  have hν₂ : IsChronMeasure (blanketChronEnv boolBlanketEnv) :=
    isChronMeasure_blanketChronEnv boolBlanketEnv
  have hπ : IsPolicyMeasure π :=
    isPolicyMeasure_blanketPolicy
      (triggerPointMass_nonneg false) (triggerPointMass_sum_one false) uniformBoolAgent
  have hdual :
      dual (blanketChronEnv unitBlanketEnv) π [(false, true), (true, false)] = 1 / 8 := by
    have hp : π [false, true] [true, false] = ENNReal.ofReal (1 / 2 : ℝ) := by
      simp only [π, blanketPolicy]
      congr 1
      simp [blanketPolicyReal, triggerPointMass, agentRun, uniformBoolAgent]
      norm_num
    have hν : blanketChronEnv unitBlanketEnv [false, true] [true, false] =
        ENNReal.ofReal (1 / 4 : ℝ) := by
      simp only [blanketChronEnv]
      congr 1
      simp [blanketChronEnvReal, envRun, unitBlanketEnv]
      norm_num
    simp only [dual, List.map_cons, List.map_nil, hp, hν]
    rw [← ENNReal.ofReal_mul (by norm_num),
      show (1 / 2 : ℝ) * (1 / 4) = 8⁻¹ by norm_num,
      show (1 / 8 : ℝ≥0∞) = 8⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨hcard, hν₁, hν₂, hπ, hdual, fun m γ r => ?_⟩
  exact policyValue_blanket_sensory_indistinguishability unitBlanketEnv boolBlanketEnv
    (T := m) (Nat.le_succ m) (fun t _ => hsens_all t) γ r π

end BlanketChronologicalIsomorphism

end SOA.Agency

#print axioms SOA.Agency.klDiv_eq_log_two_mul_klDiv2
#print axioms SOA.Agency.klDiv2_eq_klDiv_div_log_two
#print axioms SOA.Agency.variationalFreeEnergy_div_log_two_eq_klDiv2_sub_logb
#print axioms SOA.Agency.variationalFreeEnergy_div_log_two_eq_crossEntropy_sub_shannon
#print axioms SOA.Agency.variationalFreeEnergy_bits_add_shannon_eq_posterior_crossEntropy
#print axioms SOA.Agency.isChronMeasure_blanketChronEnv
#print axioms SOA.Agency.isPolicyMeasure_blanketPolicy
#print axioms SOA.Agency.isMeasure_blanketDual
#print axioms SOA.Agency.blanket_traj_eq_chronological_dual
#print axioms SOA.Agency.dual_blanket_eq_sum_lastAct_blanketProb
#print axioms SOA.Agency.dual_blanket_sensory_indistinguishability
#print axioms SOA.Agency.policyValue_blanket_sensory_indistinguishability
#print axioms SOA.Agency.blanket_chronological_nonvacuity_witness
