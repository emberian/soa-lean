import SOA.Solomonoff.Pinsker

set_option autoImplicit false

/-!
# Classical & Dynamical Markov Blankets and Variational Free Energy (Active Inference)

A Markov blanket screens external states from internal states. The static and dynamical
results below give exact screening identities for finite distributions.

1. **Static Markov Blankets and Exact Bayesian Screening**:
   * `IsJointDist`, `blanketProb`, `extBlanketProb`, `intBlanketProb`, `IsMarkovBlanket`,
     `isMarkovBlanket_iff_cond`, `posteriorExt`, `blanketPosteriorExt`.
   * **`posteriorExt_eq_blanketPosterior_of_markovBlanket`** and **`posteriorExt_indep_internal`**:
     exact Bayesian screening by a Markov blanket (`P(e | s, a, i) = P(e | s, a)`).
   * Non-vacuity and negative witnesses: `markovChainBlanket_valid_and_nontrivial` and
     `leakingBlanket_not_markovBlanket`.

2. **Multi-Step Dynamical Markov Blankets (`GenerativeEnv`, `GenerativeAgent`, `DynamicalBlanket`)**:
   * Clean 6-field generative process and recognition/policy records `GenerativeEnv Ext Sens Act`
     and `GenerativeAgent Sens Act IntSt`, constructing `DynamicalBlanket.ofGenerative E A`.
   * **`DynamicalBlanket.isJointDist_trajDist`**, **`DynamicalBlanket.isMarkovBlanket_trajDist`**,
     and **`DynamicalBlanket.posteriorExt_trajDist_indep_internal`**: inductive Markov-blanket
     screening at every finite horizon `T : ℕ`.
   * **`trajDist_ofGenerative_eq`** and **`dynamicalBlanket_sensory_indistinguishability`**:
     exact causal factorisation and invariance of `(Sens, Act, IntSt)` trajectory laws whenever
     two external worlds `E₁ : GenerativeEnv Ext₁ Sens Act` and `E₂ : GenerativeEnv Ext₂ Sens Act`
     (even on state spaces of different cardinality) share identical causal sensory marginals
     `sensoryCausalMarginal E₁ T = sensoryCausalMarginal E₂ T`.
   * Non-vacuity witness `unitBlanketEnv`, `boolBlanketEnv`, and
     `dynamicalBlanket_nonvacuity_witness`.

3. **Variational Free Energy and Exact Bayesian Recognition (Friston 2010; Da Costa et al. 2020)**:
   * `modelEvidence`, `bayesPosterior`, `surprisal`, `klDiv`, `variationalFreeEnergy`.
   * **`klDiv_nonneg`**, **`klDiv_eq_zero_iff`**, **`variationalFreeEnergy_eq_klDiv_add_surprisal`**,
     **`surprisal_le_variationalFreeEnergy`**, **`variationalFreeEnergy_eq_surprisal_iff`**, and
     `variationalFreeEnergy_binary_witness`.

## References

* J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, Morgan Kaufmann (1988), §3.2.
* K. Friston, *The free-energy principle: a unified brain theory?*, Nat. Rev. Neurosci. 11 (2010)
  127–138.
* L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu, K. Friston, *Active inference on discrete
  state-spaces: A synthesis*, J. Math. Psychol. 99 (2020), 102447.
* L. Sandved-Smith, C. Fields, T. Doctor, R. Laukkonen, J. Hohwy, *There is no self-evidence*,
  PsyArXiv `m78z2` (2026).
-/

namespace SOA.Agency

open Finset

/-! ### 1. Static Classical Markov Blankets and Exact Bayesian Screening -/

section MarkovBlanket

variable {Ext Sens Act IntSt : Type*} [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]

/-- `P` is a joint probability distribution over `(External, Sensory, Active, Internal)` states
(or finite-horizon trajectories). -/
def IsJointDist (P : Ext → Sens → Act → IntSt → ℝ) : Prop :=
  (∀ e s a i, 0 ≤ P e s a i) ∧ ∑ e, ∑ s, ∑ a, ∑ i, P e s a i = 1

/-- Blanket marginal `P(s, a) = ∑_{e, i} P(e, s, a, i)`. -/
def blanketProb (P : Ext → Sens → Act → IntSt → ℝ) (s : Sens) (a : Act) : ℝ :=
  ∑ e, ∑ i, P e s a i

/-- External-blanket marginal `P(e, s, a) = ∑_i P(e, s, a, i)`. -/
def extBlanketProb (P : Ext → Sens → Act → IntSt → ℝ) (e : Ext) (s : Sens) (a : Act) : ℝ :=
  ∑ i, P e s a i

/-- Internal-blanket marginal `P(s, a, i) = ∑_e P(e, s, a, i)`. -/
def intBlanketProb (P : Ext → Sens → Act → IntSt → ℝ) (s : Sens) (a : Act) (i : IntSt) : ℝ :=
  ∑ e, P e s a i

/-- **Classical Markov Blanket (`IsMarkovBlanket P`)**: external and internal states are
conditionally independent given `(Sensory, Active)` blanket states:
`P(e, i | s, a) = P(e | s, a) · P(i | s, a)`, written multiplication-free as
`P(e, s, a, i) · P(s, a) = P(e, s, a) · P(s, a, i)`. -/
def IsMarkovBlanket (P : Ext → Sens → Act → IntSt → ℝ) : Prop :=
  ∀ e s a i, P e s a i * blanketProb P s a = extBlanketProb P e s a * intBlanketProb P s a i

omit [Fintype Sens] [Fintype Act] in
/-- Conditional-probability form of `IsMarkovBlanket` whenever `P(s, a) ≠ 0`. -/
theorem isMarkovBlanket_iff_cond (P : Ext → Sens → Act → IntSt → ℝ)
    (hpos : ∀ s a, blanketProb P s a ≠ 0) :
    IsMarkovBlanket P ↔
      ∀ e s a i, P e s a i / blanketProb P s a =
        (extBlanketProb P e s a / blanketProb P s a) *
          (intBlanketProb P s a i / blanketProb P s a) := by
  refine ⟨fun hMB e s a i => ?_, fun hcond e s a i => ?_⟩
  · have hb := hpos s a
    rw [div_mul_div_comm, ← hMB e s a i, mul_div_mul_right _ _ hb]
  · have hb := hpos s a
    have h := hcond e s a i
    rw [div_mul_div_comm, div_eq_div_iff hb (mul_ne_zero hb hb)] at h
    have h' : (P e s a i * blanketProb P s a) * blanketProb P s a =
        (extBlanketProb P e s a * intBlanketProb P s a i) * blanketProb P s a := by linarith
    exact mul_right_cancel₀ hb h'

/-- Bayesian posterior `P(e | s, a, i)` over external world-states given blanket `(s, a)` and
internal state `i`. -/
noncomputable def posteriorExt (P : Ext → Sens → Act → IntSt → ℝ)
    (s : Sens) (a : Act) (i : IntSt) (e : Ext) : ℝ :=
  P e s a i / intBlanketProb P s a i

/-- Blanket-only posterior `P(e | s, a)` over external world-states given `(s, a)` alone. -/
noncomputable def blanketPosteriorExt (P : Ext → Sens → Act → IntSt → ℝ)
    (s : Sens) (a : Act) (e : Ext) : ℝ :=
  extBlanketProb P e s a / blanketProb P s a

/-- **Exact Bayesian Screening by a Markov Blanket**: for any realisable `(s, a, i)`
(`intBlanketProb P s a i ≠ 0`), conditioning on internal state `i` leaves the external world
posterior unchanged: `P(e | s, a, i) = P(e | s, a)`. -/
theorem posteriorExt_eq_blanketPosterior_of_markovBlanket {P : Ext → Sens → Act → IntSt → ℝ}
    (hJ : IsJointDist P) (hMB : IsMarkovBlanket P) {s : Sens} {a : Act} {i : IntSt}
    (hi : intBlanketProb P s a i ≠ 0) (e : Ext) :
    posteriorExt P s a i e = blanketPosteriorExt P s a e := by
  have hi_pos : 0 < intBlanketProb P s a i :=
    lt_of_le_of_ne (Finset.sum_nonneg fun e' _ => hJ.1 e' s a i) (Ne.symm hi)
  have hb_ge : intBlanketProb P s a i ≤ blanketProb P s a := by
    rw [blanketProb, Finset.sum_comm]
    exact Finset.single_le_sum (f := intBlanketProb P s a)
      (fun i' _ => Finset.sum_nonneg fun e' _ => hJ.1 e' s a i') (Finset.mem_univ i)
  have hb_ne : blanketProb P s a ≠ 0 := (hi_pos.trans_le hb_ge).ne'
  rw [posteriorExt, blanketPosteriorExt, div_eq_div_iff hi hb_ne]
  exact hMB e s a i

/-- Consequently, any two realisable internal states `i₁, i₂` induce the exact same external
world-state posterior given `(s, a)`. -/
theorem posteriorExt_indep_internal {P : Ext → Sens → Act → IntSt → ℝ}
    (hJ : IsJointDist P) (hMB : IsMarkovBlanket P) {s : Sens} {a : Act} {i₁ i₂ : IntSt}
    (hi₁ : intBlanketProb P s a i₁ ≠ 0) (hi₂ : intBlanketProb P s a i₂ ≠ 0) (e : Ext) :
    posteriorExt P s a i₁ e = posteriorExt P s a i₂ e := by
  rw [posteriorExt_eq_blanketPosterior_of_markovBlanket hJ hMB hi₁,
    posteriorExt_eq_blanketPosterior_of_markovBlanket hJ hMB hi₂]

/-- **Non-vacuity witness (`markovChainBlanket`)**: a correlated causal chain `Ext → Sens → Act → IntSt`
on `Bool` (`P(e) = 1/2`, noisy channel `3/4` at each link) satisfies `IsJointDist` and
`IsMarkovBlanket` while `Ext` and `IntSt` are unconditionally correlated. -/
noncomputable def markovChainBlanket (e s a i : Bool) : ℝ :=
  (1 / 2) * (if s = e then 3 / 4 else 1 / 4) *
    (if a = s then 3 / 4 else 1 / 4) * (if i = a then 3 / 4 else 1 / 4)

theorem markovChainBlanket_valid_and_nontrivial :
    IsJointDist markovChainBlanket ∧ IsMarkovBlanket markovChainBlanket ∧
      posteriorExt markovChainBlanket true true true true = 3 / 4 ∧
      posteriorExt markovChainBlanket false true true true = 1 / 4 := by
  refine ⟨⟨fun e s a i => by unfold markovChainBlanket; split_ifs <;> norm_num,
    by simp [markovChainBlanket]; norm_num⟩,
    fun e s a i => by
      cases e <;> cases s <;> cases a <;> cases i <;>
        simp [markovChainBlanket, blanketProb, extBlanketProb, intBlanketProb] <;>
        norm_num,
    by simp [posteriorExt, intBlanketProb, markovChainBlanket]; norm_num,
    by simp [posteriorExt, intBlanketProb, markovChainBlanket]; norm_num⟩

/-- **Negative test (`leakingBlanket`)**: when `Ext` bypasses the blanket to equal `IntSt` directly,
`IsMarkovBlanket` fails and `posteriorExt` depends on `i`. -/
noncomputable def leakingBlanket (e s a i : Bool) : ℝ :=
  if e = i ∧ s = true ∧ a = true then 1 / 2 else 0

theorem leakingBlanket_not_markovBlanket :
    IsJointDist leakingBlanket ∧ ¬ IsMarkovBlanket leakingBlanket ∧
      posteriorExt leakingBlanket true true true true ≠
        posteriorExt leakingBlanket true true false true := by
  refine ⟨⟨fun e s a i => by unfold leakingBlanket; split_ifs <;> norm_num,
    by simp [leakingBlanket]; norm_num⟩,
    fun hMB => ?_, ?_⟩
  · have h := hMB true true true true
    simp [leakingBlanket, blanketProb, extBlanketProb, intBlanketProb] at h
  · simp [posteriorExt, intBlanketProb, leakingBlanket]

end MarkovBlanket

/-! ### 2. Multi-Step Dynamical Markov Blankets (`GenerativeEnv` & `GenerativeAgent`) -/

section DynamicalMarkovBlanket

universe u

/-- Nonempty finite-horizon trajectory `[x₀, …, x_T]` of length `T + 1`, represented as nested
pairs so `Fintype` and `Traj.last` compute structurally. -/
@[reducible] def Traj (X : Type u) : ℕ → Type u
  | 0 => X
  | T + 1 => Traj X T × X

instance instFintypeTraj {X : Type u} [Fintype X] : ∀ T : ℕ, Fintype (Traj X T)
  | 0 => inferInstance
  | T + 1 => @instFintypeProd (Traj X T) X (instFintypeTraj T) _

/-- Current (most recent) value `x_T` of a horizon-`T` trajectory. -/
def Traj.last {X : Type u} : ∀ {T : ℕ}, Traj X T → X
  | 0, x => x
  | _ + 1, (_, x) => x

lemma sum_traj_succ {X : Type u} [Fintype X] {T : ℕ} (f : Traj X (T + 1) → ℝ) :
    ∑ p : Traj X (T + 1), f p = ∑ h : Traj X T, ∑ x : X, f (h, x) :=
  Fintype.sum_prod_type f

/-- Factorisation criterion for `IsMarkovBlanket`: whenever `P(e, s, a, i) = f_{s,a}(e) · g_{s,a}(i)`
for each fixed blanket pair `(s, a)`, `P` satisfies `IsMarkovBlanket`. -/
lemma isMarkovBlanket_of_factorised {Ext Sens Act IntSt : Type*}
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]
    {P : Ext → Sens → Act → IntSt → ℝ}
    (hfac : ∀ s a, ∃ (f : Ext → ℝ) (g : IntSt → ℝ), ∀ e i, P e s a i = f e * g i) :
    IsMarkovBlanket P := by
  intro e s a i
  obtain ⟨f, g, hfg⟩ := hfac s a
  simp only [blanketProb, extBlanketProb, intBlanketProb, hfg, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- A discrete-time generative external environment over `(Ext, Sens, Act)`:
initial joint distribution `init : Ext → Sens → ℝ` and Markov transition kernel
`step : Ext → Sens → Act → Ext → Sens → ℝ`. -/
structure GenerativeEnv (Ext Sens Act : Type*) [Fintype Ext] [Fintype Sens] where
  /-- Initial joint distribution `P(e₀, s₀)`. -/
  init : Ext → Sens → ℝ
  init_nonneg : ∀ e s, 0 ≤ init e s
  init_sum_one : ∑ e, ∑ s, init e s = 1
  /-- External dynamics kernel `P(e_{t+1}, s_{t+1} | e_t, s_t, a_t)`. -/
  step : Ext → Sens → Act → Ext → Sens → ℝ
  step_nonneg : ∀ e s a e' s', 0 ≤ step e s a e' s'
  step_sum_one : ∀ e s a, ∑ e', ∑ s', step e s a e' s' = 1

/-- A discrete-time internal agent recognition and action kernel over `(Sens, Act, IntSt)`:
initial kernel `init : Sens → Act → IntSt → ℝ` and Markov transition kernel
`step : Sens → Act → IntSt → Sens → Act → IntSt → ℝ`. -/
structure GenerativeAgent (Sens Act IntSt : Type*) [Fintype Act] [Fintype IntSt] where
  /-- Initial policy/recognition kernel `P(a₀, i₀ | s₀)`. -/
  init : Sens → Act → IntSt → ℝ
  init_nonneg : ∀ s a i, 0 ≤ init s a i
  init_sum_one : ∀ s, ∑ a, ∑ i, init s a i = 1
  /-- Step policy/recognition kernel `P(a_{t+1}, i_{t+1} | s_t, a_t, i_t, s_{t+1})`. -/
  step : Sens → Act → IntSt → Sens → Act → IntSt → ℝ
  step_nonneg : ∀ s a i s' a' i', 0 ≤ step s a i s' a' i'
  step_sum_one : ∀ s a i s', ∑ a', ∑ i', step s a i s' a' i' = 1

/-- Discrete-time coupled **Active Inference / Dynamical Markov Blanket** system:
* `init`: initial joint distribution over `(Ext, Sens, Act, IntSt)` satisfying `IsJointDist` and
  `IsMarkovBlanket`;
* `envStep`: generative process transition `P(e_{t+1}, s_{t+1} | e_t, s_t, a_t)` (independent of
  internal state `i_t`);
* `agentStep`: agent recognition/action policy `P(a_{t+1}, i_{t+1} | s_t, a_t, i_t, s_{t+1})`
  (independent of external state `e_t, e_{t+1}`). -/
structure DynamicalBlanket (Ext Sens Act IntSt : Type*)
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt] where
  init : Ext → Sens → Act → IntSt → ℝ
  init_joint : IsJointDist init
  init_blanket : IsMarkovBlanket init
  envStep : Ext → Sens → Act → Ext → Sens → ℝ
  envStep_nonneg : ∀ e s a e' s', 0 ≤ envStep e s a e' s'
  envStep_sum_one : ∀ e s a, ∑ e', ∑ s', envStep e s a e' s' = 1
  agentStep : Sens → Act → IntSt → Sens → Act → IntSt → ℝ
  agentStep_nonneg : ∀ s a i s' a' i', 0 ≤ agentStep s a i s' a' i'
  agentStep_sum_one : ∀ s a i s', ∑ a', ∑ i', agentStep s a i s' a' i' = 1

namespace DynamicalBlanket

variable {Ext Sens Act IntSt : Type*}
  [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]

/-- Coupled `T`-step joint distribution `P(e_T, s_{0..T}, a_{0..T}, i_{0..T})` over the terminal
external state `e_T` and full sensory, active, and internal trajectories up to horizon `T`. -/
noncomputable def trajDist (D : DynamicalBlanket Ext Sens Act IntSt) :
    ∀ (T : ℕ), Ext → Traj Sens T → Traj Act T → Traj IntSt T → ℝ
  | 0, e₀, s₀, a₀, i₀ => D.init e₀ s₀ a₀ i₀
  | T + 1, e', (sh, s'), (ah, a'), (ih, i') =>
      (∑ e : Ext, D.trajDist T e sh ah ih * D.envStep e sh.last ah.last e' s') *
        D.agentStep sh.last ah.last ih.last s' a' i'

private def trajSplitEquiv (E SH S AH A IH I : Type*) :
    (E × (SH × S) × (AH × A) × (IH × I)) ≃ ((SH × AH × IH) × (E × S × A × I)) where
  toFun | (e', (sh, s'), (ah, a'), (ih, i')) => ((sh, ah, ih), (e', s', a', i'))
  invFun | ((sh, ah, ih), (e', s', a', i')) => (e', (sh, s'), (ah, a'), (ih, i'))
  left_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl

private lemma sum_trajSplit {E SH S AH A IH I : Type*}
    [Fintype E] [Fintype SH] [Fintype S] [Fintype AH] [Fintype A] [Fintype IH] [Fintype I]
    (f : E → SH × S → AH × A → IH × I → ℝ) :
    (∑ e', ∑ sh, ∑ s', ∑ ah, ∑ a', ∑ ih, ∑ i', f e' (sh, s') (ah, a') (ih, i')) =
      ∑ sh, ∑ ah, ∑ ih, ∑ e', ∑ s', ∑ a', ∑ i', f e' (sh, s') (ah, a') (ih, i') := by
  simpa only [Fintype.sum_prod_type] using
    Fintype.sum_equiv (trajSplitEquiv E SH S AH A IH I)
      (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun q => f q.2.1 (q.1.1, q.2.2.1) (q.1.2.1, q.2.2.2.1) (q.1.2.2, q.2.2.2.2))
      (fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

private lemma sum_rotate_right3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  simpa only [Fintype.sum_prod_type] using
    Fintype.sum_equiv (Equiv.prodComm (A × B) C)
      (fun p => f p.1.1 p.1.2 p.2) (fun q => f q.2.1 q.2.2 q.1) (fun ⟨⟨_, _⟩, _⟩ => rfl)

private lemma sum_rotate_right4 {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := by
  simpa only [Fintype.sum_prod_type] using
    Fintype.sum_equiv (Equiv.prodComm (A × B × C) D)
      (fun p => f p.1.1 p.1.2.1 p.1.2.2 p.2) (fun q => f q.2.1 q.2.2.1 q.2.2.2 q.1)
      (fun ⟨⟨_, _, _⟩, _⟩ => rfl)

/-- At every horizon `T : ℕ`, `D.trajDist T` is a normalised probability distribution. -/
theorem isJointDist_trajDist (D : DynamicalBlanket Ext Sens Act IntSt) :
    ∀ T : ℕ, IsJointDist (D.trajDist T)
  | 0 => D.init_joint
  | T + 1 => by
    obtain ⟨h0, h1⟩ := D.isJointDist_trajDist T
    refine ⟨fun e' sp ap ip => ?_, ?_⟩
    · rcases sp with ⟨sh, s'⟩
      rcases ap with ⟨ah, a'⟩
      rcases ip with ⟨ih, i'⟩
      exact mul_nonneg
        (Finset.sum_nonneg fun e _ => mul_nonneg (h0 e sh ah ih) (D.envStep_nonneg _ _ _ _ _))
        (D.agentStep_nonneg _ _ _ _ _ _)
    · simp_rw [Fintype.sum_prod_type]
      rw [sum_trajSplit (D.trajDist (T + 1))]
      have hstep : ∀ (sh : Traj Sens T) (ah : Traj Act T) (ih : Traj IntSt T),
          (∑ e' : Ext, ∑ s' : Sens, ∑ a' : Act, ∑ i' : IntSt,
              D.trajDist (T + 1) e' (sh, s') (ah, a') (ih, i')) =
            ∑ e : Ext, D.trajDist T e sh ah ih := by
        intro sh ah ih
        simp only [trajDist, ← Finset.mul_sum, D.agentStep_sum_one, mul_one]
        rw [sum_rotate_right3]
        simp only [← Finset.mul_sum, D.envStep_sum_one, mul_one]
      simp_rw [hstep]
      rw [sum_rotate_right4 fun sh ah ih e => D.trajDist T e sh ah ih, h1]

/-- **Inductive Multi-Step Markov Blanket Theorem (`DynamicalBlanket.isMarkovBlanket_trajDist`)**:
at **every** finite horizon `T : ℕ`, conditioned on the sensory-active blanket trajectory
`[(s₀, a₀), …, (s_T, a_T)]`, the external state `e_T` and the full internal state trajectory
`[i₀, …, i_T]` are conditionally independent (`IsMarkovBlanket (D.trajDist T)`). -/
theorem isMarkovBlanket_trajDist (D : DynamicalBlanket Ext Sens Act IntSt) :
    ∀ T : ℕ, IsMarkovBlanket (D.trajDist T)
  | 0 => D.init_blanket
  | T + 1 => by
    have ih_MB := D.isMarkovBlanket_trajDist T
    have ih_J := D.isJointDist_trajDist T
    refine isMarkovBlanket_of_factorised fun ⟨sh, s'⟩ ⟨ah, a'⟩ => ?_
    by_cases hb : blanketProb (D.trajDist T) sh ah = 0
    · refine ⟨fun _ => 0, fun _ => 0, fun e' ⟨ih, i'⟩ => ?_⟩
      have hzero_all : ∀ e : Ext, D.trajDist T e sh ah ih = 0 := by
        intro e
        have hsum_e : ∑ e' : Ext, ∑ ih' : Traj IntSt T, D.trajDist T e' sh ah ih' = 0 := hb
        have he_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
          Finset.sum_nonneg fun ih' _ => ih_J.1 e' sh ah ih').mp hsum_e e (Finset.mem_univ e)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun ih' _ => ih_J.1 e sh ah ih').mp
          he_zero ih (Finset.mem_univ ih)
      simp [trajDist, hzero_all]
    · refine ⟨fun e' => ∑ e : Ext,
          (extBlanketProb (D.trajDist T) e sh ah / blanketProb (D.trajDist T) sh ah) *
            D.envStep e sh.last ah.last e' s',
        fun ip => intBlanketProb (D.trajDist T) sh ah ip.1 *
          D.agentStep sh.last ah.last ip.1.last s' a' ip.2,
        fun e' ⟨ih, i'⟩ => ?_⟩
      have hPT : ∀ e : Ext, D.trajDist T e sh ah ih =
          (extBlanketProb (D.trajDist T) e sh ah / blanketProb (D.trajDist T) sh ah) *
            intBlanketProb (D.trajDist T) sh ah ih := by
        intro e
        rw [div_mul_eq_mul_div, eq_div_iff hb, ih_MB e sh ah ih]
      simp only [trajDist, hPT, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring

/-- Multi-step Bayesian screening corollary: at every horizon `T : ℕ`, any two realisable internal
state trajectories `ih₁, ih₂ : Traj IntSt T` induce the exact same posterior over the current
external state `e_T` given the sensory-active blanket trajectory `(sh, ah)`. -/
theorem posteriorExt_trajDist_indep_internal (D : DynamicalBlanket Ext Sens Act IntSt)
    (T : ℕ) {sh : Traj Sens T} {ah : Traj Act T} {ih₁ ih₂ : Traj IntSt T}
    (h₁ : intBlanketProb (D.trajDist T) sh ah ih₁ ≠ 0)
    (h₂ : intBlanketProb (D.trajDist T) sh ah ih₂ ≠ 0) (e : Ext) :
    posteriorExt (D.trajDist T) sh ah ih₁ e = posteriorExt (D.trajDist T) sh ah ih₂ e :=
  posteriorExt_indep_internal (D.isJointDist_trajDist T) (D.isMarkovBlanket_trajDist T) h₁ h₂ e

/-- Canonical active-inference constructor coupling a `GenerativeEnv` and a `GenerativeAgent`. -/
def ofGenerative (E : GenerativeEnv Ext Sens Act) (A : GenerativeAgent Sens Act IntSt) :
    DynamicalBlanket Ext Sens Act IntSt where
  init e s a i := E.init e s * A.init s a i
  init_joint := by
    refine ⟨fun e s a i => mul_nonneg (E.init_nonneg e s) (A.init_nonneg s a i), ?_⟩
    have h1 : ∀ e s, ∑ a, ∑ i, E.init e s * A.init s a i = E.init e s := fun e s => by
      simp only [← Finset.mul_sum, A.init_sum_one s, mul_one]
    simp_rw [h1, E.init_sum_one]
  init_blanket := isMarkovBlanket_of_factorised fun s a =>
    ⟨fun e => E.init e s, fun i => A.init s a i, fun _ _ => rfl⟩
  envStep := E.step
  envStep_nonneg := E.step_nonneg
  envStep_sum_one := E.step_sum_one
  agentStep := A.step
  agentStep_nonneg := A.step_nonneg
  agentStep_sum_one := A.step_sum_one

end DynamicalBlanket

/-- Causal environment state-sensory weight `P(e_T, s_{0..T} ‖ a_{0..T-1})` (note that the terminal
action `a_T` does not enter at step `T`). -/
noncomputable def envCausalState {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) :
    ∀ (T : ℕ), Ext → Traj Sens T → Traj Act T → ℝ
  | 0, e₀, s₀, _a₀ => E.init e₀ s₀
  | T + 1, e', (sh, s'), (ah, _a') =>
      ∑ e : Ext, envCausalState E T e sh ah * E.step e sh.last ah.last e' s'

/-- Causal sensory marginal `P(s_{0..T} ‖ a_{0..T-1}) = ∑_{e_T} P(e_T, s_{0..T} ‖ a_{0..T-1})`. -/
noncomputable def sensoryCausalMarginal {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) (T : ℕ) (sh : Traj Sens T) (ah : Traj Act T) : ℝ :=
  ∑ e : Ext, envCausalState E T e sh ah

/-- Causal conditioning check: `sensoryCausalMarginal` at horizon `T + 1` depends only on
`s_{0..T+1}` and past actions `a_{0..T}`, never on the terminal action `a_{T+1}`. -/
lemma sensoryCausalMarginal_indep_lastAct {Ext Sens Act : Type*} [Fintype Ext] [Fintype Sens]
    (E : GenerativeEnv Ext Sens Act) (T : ℕ) (sh : Traj Sens (T + 1)) (ah : Traj Act T)
    (a₁ a₂ : Act) :
    sensoryCausalMarginal E (T + 1) sh (ah, a₁) = sensoryCausalMarginal E (T + 1) sh (ah, a₂) := by
  rcases sh with ⟨sh₀, s'⟩
  rfl

/-- Causal agent recognition/action kernel `P(a_{0..T}, i_{0..T} ‖ s_{0..T})`. -/
def agentCausalKernel {Sens Act IntSt : Type*} [Fintype Act] [Fintype IntSt]
    (A : GenerativeAgent Sens Act IntSt) :
    ∀ (T : ℕ), Traj Sens T → Traj Act T → Traj IntSt T → ℝ
  | 0, s₀, a₀, i₀ => A.init s₀ a₀ i₀
  | T + 1, (sh, s'), (ah, a'), (ih, i') =>
      agentCausalKernel A T sh ah ih * A.step sh.last ah.last ih.last s' a' i'

/-- Exact causal factorisation of `trajDist` into the external-world causal weight and the
internal-agent causal kernel at every horizon `T : ℕ`. -/
theorem trajDist_ofGenerative_eq {Ext Sens Act IntSt : Type*}
    [Fintype Ext] [Fintype Sens] [Fintype Act] [Fintype IntSt]
    (E : GenerativeEnv Ext Sens Act) (A : GenerativeAgent Sens Act IntSt) :
    ∀ (T : ℕ) (e : Ext) (sh : Traj Sens T) (ah : Traj Act T) (ih : Traj IntSt T),
      (DynamicalBlanket.ofGenerative E A).trajDist T e sh ah ih =
        envCausalState E T e sh ah * agentCausalKernel A T sh ah ih
  | 0, _, _, _, _ => rfl
  | T + 1, e', (sh, s'), (ah, a'), (ih, i') => by
    rw [DynamicalBlanket.trajDist]
    simp only [trajDist_ofGenerative_eq E A T]
    simp only [DynamicalBlanket.ofGenerative, envCausalState, agentCausalKernel, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring

/-- **Multi-Step Environment Indistinguishability Across a Dynamical Markov Blanket**:
replacing an external generative process `E₁ : GenerativeEnv Ext₁ Sens Act` with **any** other
external process `E₂ : GenerativeEnv Ext₂ Sens Act` (even on a state space of different
cardinality) that shares identical causal sensory marginals `P(s_{0..T} ‖ a_{0..T-1})` produces
the **exact same joint distribution over `(Sens, Act, IntSt)` trajectories** `intBlanketProb` at
horizon `T`. -/
theorem dynamicalBlanket_sensory_indistinguishability
    {Ext₁ Ext₂ Sens Act IntSt : Type*}
    [Fintype Ext₁] [Fintype Ext₂] [Fintype Sens] [Fintype Act] [Fintype IntSt]
    (E₁ : GenerativeEnv Ext₁ Sens Act) (E₂ : GenerativeEnv Ext₂ Sens Act)
    (A : GenerativeAgent Sens Act IntSt) (T : ℕ)
    (hsens : sensoryCausalMarginal E₁ T = sensoryCausalMarginal E₂ T) :
    intBlanketProb ((DynamicalBlanket.ofGenerative E₁ A).trajDist T) =
      intBlanketProb ((DynamicalBlanket.ofGenerative E₂ A).trajDist T) := by
  funext sh ah ih
  simp only [intBlanketProb, trajDist_ofGenerative_eq, ← Finset.sum_mul]
  change sensoryCausalMarginal E₁ T sh ah * agentCausalKernel A T sh ah ih =
    sensoryCausalMarginal E₂ T sh ah * agentCausalKernel A T sh ah ih
  rw [congrFun (congrFun hsens sh) ah]

/-- `1`-state memoryless external environment (`Ext = Unit`) emitting uniform bits `1/2`. -/
noncomputable def unitBlanketEnv : GenerativeEnv Unit Bool Bool where
  init _ _ := 1 / 2
  init_nonneg _ _ := by norm_num
  init_sum_one := by simp
  step _ _ _ _ _ := 1 / 2
  step_nonneg _ _ _ _ _ := by norm_num
  step_sum_one _ _ _ := by simp

/-- `2`-state action-driven hidden-Markov external environment (`Ext = Bool`) with uniform sensory
emissions (`1/2`) and action-controlled state transitions `e' = (e == a)`. -/
noncomputable def boolBlanketEnv : GenerativeEnv Bool Bool Bool where
  init _ _ := 1 / 4
  init_nonneg _ _ := by norm_num
  init_sum_one := by simp; norm_num
  step e _ a e' _ := if e' = (e == a) then 1 / 2 else 0
  step_nonneg e _ a e' _ := by split_ifs <;> norm_num
  step_sum_one e _ a := by cases e <;> cases a <;> simp

/-- **Non-vacuity witness for multi-step dynamical blankets**: the `1`-state memoryless environment
`unitBlanketEnv` (`Ext₁ = Unit`) and the `2`-state action-driven hidden Markov environment
`boolBlanketEnv` (`Ext₂ = Bool`, `card Unit ≠ card Bool`) have identical uniform causal sensory
marginals `(1/2)^(T+1)` at **every** horizon `T : ℕ`, hence induce identical `(Sens, Act, IntSt)`
trajectory laws for every agent. -/
theorem dynamicalBlanket_nonvacuity_witness :
    Fintype.card Unit ≠ Fintype.card Bool ∧
      ∀ T : ℕ, sensoryCausalMarginal unitBlanketEnv T = sensoryCausalMarginal boolBlanketEnv T := by
  refine ⟨by decide, fun T => ?_⟩
  have hval₁ : ∀ (t : ℕ) (sh : Traj Bool t) (ah : Traj Bool t),
      sensoryCausalMarginal unitBlanketEnv t sh ah = (1 / 2 : ℝ) ^ (t + 1) := by
    intro t
    induction t with
    | zero => intro s₀ a₀; simp [sensoryCausalMarginal, envCausalState, unitBlanketEnv]
    | succ t ih =>
      rintro ⟨sh, s'⟩ ⟨ah, a'⟩
      have h := ih sh ah
      simp only [sensoryCausalMarginal, Fintype.univ_punit, Finset.sum_singleton] at h ⊢
      rw [envCausalState]
      simp only [Fintype.univ_punit, Finset.sum_singleton, h]
      change (1 / 2 : ℝ) ^ (t + 1) * (1 / 2) = (1 / 2) ^ (t + 2)
      ring
  have hval₂ : ∀ (t : ℕ) (sh : Traj Bool t) (ah : Traj Bool t),
      sensoryCausalMarginal boolBlanketEnv t sh ah = (1 / 2 : ℝ) ^ (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro s₀ a₀
      simp [sensoryCausalMarginal, envCausalState, boolBlanketEnv]
      norm_num
    | succ t ih =>
      rintro ⟨sh, s'⟩ ⟨ah, a'⟩
      have h := ih sh ah
      simp only [sensoryCausalMarginal, envCausalState]
      rw [Finset.sum_comm]
      have hsum_e' : ∀ e : Bool,
          ∑ e' : Bool, envCausalState boolBlanketEnv t e sh ah *
            boolBlanketEnv.step e sh.last ah.last e' s' =
          envCausalState boolBlanketEnv t e sh ah * (1 / 2 : ℝ) := by
        intro e
        rw [← Finset.mul_sum]
        congr 1
        cases e <;> cases ah.last <;> simp [boolBlanketEnv]
      simp_rw [hsum_e', ← Finset.sum_mul]
      change sensoryCausalMarginal boolBlanketEnv t sh ah * (1 / 2 : ℝ) = _
      rw [h]
      ring
  funext sh ah
  rw [hval₁, hval₂]

end DynamicalMarkovBlanket

/-! ### 3. Variational Free Energy and Exact Bayesian Recognition -/

section VariationalFreeEnergy

variable {Ext Sens : Type*} [Fintype Ext]

/-- Sensory marginal / model evidence `P(s) = ∑_e P(e, s)` of a generative model `P`. -/
def modelEvidence (P : Ext → Sens → ℝ) (s : Sens) : ℝ :=
  ∑ e : Ext, P e s

/-- Exact Bayesian posterior `P(e | s) = P(e, s) / ∑_{e'} P(e', s)`. -/
noncomputable def bayesPosterior (P : Ext → Sens → ℝ) (s : Sens) (e : Ext) : ℝ :=
  P e s / modelEvidence P s

/-- Sensory surprisal (negative log model evidence) `-ln P(s) = -ln (∑_e P(e, s))`. -/
noncomputable def surprisal (P : Ext → Sens → ℝ) (s : Sens) : ℝ :=
  -Real.log (∑ e : Ext, P e s)

/-- Kullback–Leibler divergence `D_KL(q ‖ p) = ∑_e q(e) ln (q(e) / p(e))`. -/
noncomputable def klDiv (q p : Ext → ℝ) : ℝ :=
  ∑ e : Ext, q e * Real.log (q e / p e)

/-- **Variational Free Energy** `F(q, s) = ∑_e q(e) ln (q(e) / P(e, s))` (Friston 2010;
Da Costa et al. 2020): evaluated using only internal recognition weights `q(e)` and unnormalised
generative weights `P(e, s)`. -/
noncomputable def variationalFreeEnergy (P : Ext → Sens → ℝ) (q : Ext → ℝ) (s : Sens) : ℝ :=
  ∑ e : Ext, q e * Real.log (q e / P e s)

private lemma univ_nonempty_of_sum_eq_one {q : Ext → ℝ} (hq_sum : ∑ e : Ext, q e = 1) :
    (Finset.univ : Finset Ext).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hq_sum
  norm_num at hq_sum

lemma modelEvidence_pos [Nonempty Ext] {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    (s : Sens) :
    0 < modelEvidence P s :=
  Finset.sum_pos (fun e _ => hP_pos e s) Finset.univ_nonempty

lemma bayesPosterior_pos [Nonempty Ext] {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    (s : Sens) (e : Ext) :
    0 < bayesPosterior P s e :=
  div_pos (hP_pos e s) (modelEvidence_pos hP_pos s)

lemma bayesPosterior_sum_one [Nonempty Ext] {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    (s : Sens) :
    ∑ e : Ext, bayesPosterior P s e = 1 := by
  simp only [bayesPosterior, ← Finset.sum_div]
  exact div_self (modelEvidence_pos hP_pos s).ne'

/-- Gibbs' nonnegativity `0 ≤ klDiv q p` for strictly positive probability distributions. -/
theorem klDiv_nonneg {q p : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1)
    (hp_pos : ∀ e, 0 < p e) (hp_sum : ∑ e, p e = 1) :
    0 ≤ klDiv q p :=
  SOA.Solomonoff.sum_mul_log_div_nonneg
    (fun e _ => (hq_pos e).le) (fun e _ => (hp_pos e).le) (fun e _ _ => hp_pos e)
    (by rw [hp_sum, hq_sum])

/-- Strict definiteness of KL divergence: `klDiv q p = 0 ↔ q = p` (proved via Pinsker's inequality
`SOA.Solomonoff.sum_sq_sub_le_two_mul_sum_mul_log`). -/
theorem klDiv_eq_zero_iff {q p : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1)
    (hp_pos : ∀ e, 0 < p e) (hp_sum : ∑ e, p e = 1) :
    klDiv q p = 0 ↔ q = p := by
  refine ⟨fun h0 => ?_, fun hqp => ?_⟩
  · have hpinsker := SOA.Solomonoff.sum_sq_sub_le_two_mul_sum_mul_log
      (fun e => (hq_pos e).le) hq_sum (fun e => (hp_pos e).le) hp_sum.le (fun e _ => hp_pos e)
    change ∑ e : Ext, (q e - p e) ^ 2 ≤ 2 * klDiv q p at hpinsker
    rw [h0, mul_zero] at hpinsker
    have hsq0 : ∑ e : Ext, (q e - p e) ^ 2 = 0 :=
      le_antisymm hpinsker (Finset.sum_nonneg fun e _ => sq_nonneg _)
    funext e
    have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => sq_nonneg (q e' - p e')).mp
      hsq0 e (Finset.mem_univ e)
    linarith [sq_eq_zero_iff.mp he]
  · subst hqp
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [div_self (hq_pos e).ne', Real.log_one, mul_zero]

/-- **Fundamental Variational Free Energy Decomposition**:
`F(q, s) = D_KL(q ‖ P(· | s)) + (-ln P(s))`. -/
theorem variationalFreeEnergy_eq_klDiv_add_surprisal
    {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1) (s : Sens) :
    variationalFreeEnergy P q s = klDiv q (bayesPosterior P s) + surprisal P s := by
  have : Nonempty Ext := ⟨(univ_nonempty_of_sum_eq_one hq_sum).choose⟩
  have hev : 0 < modelEvidence P s := modelEvidence_pos hP_pos s
  have hterm : ∀ e : Ext,
      q e * Real.log (q e / P e s) =
        q e * Real.log (q e / bayesPosterior P s e) + q e * (-Real.log (modelEvidence P s)) := by
    intro e
    have hpost : 0 < bayesPosterior P s e := div_pos (hP_pos e s) hev
    rw [Real.log_div (hq_pos e).ne' (hP_pos e s).ne',
      Real.log_div (hq_pos e).ne' hpost.ne',
      bayesPosterior, Real.log_div (hP_pos e s).ne' hev.ne']
    ring
  simp only [variationalFreeEnergy, hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum,
    one_mul, klDiv, surprisal, modelEvidence]

/-- **Evidence Upper Bound (`surprisal_le_variationalFreeEnergy`)**:
variational free energy is always a global upper bound on sensory surprisal `-ln P(s)`. -/
theorem surprisal_le_variationalFreeEnergy
    {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1) (s : Sens) :
    surprisal P s ≤ variationalFreeEnergy P q s := by
  have : Nonempty Ext := ⟨(univ_nonempty_of_sum_eq_one hq_sum).choose⟩
  rw [variationalFreeEnergy_eq_klDiv_add_surprisal hP_pos hq_pos hq_sum]
  have hkl := klDiv_nonneg hq_pos hq_sum (bayesPosterior_pos hP_pos s)
    (bayesPosterior_sum_one hP_pos s)
  linarith

/-- **Exact Variational Recognition (`variationalFreeEnergy_eq_surprisal_iff`)**:
variational free energy equals sensory surprisal if and only if the internal recognition density
`q` equals the exact Bayesian posterior `bayesPosterior P s` (`P(· | s)`). -/
theorem variationalFreeEnergy_eq_surprisal_iff
    {P : Ext → Sens → ℝ} (hP_pos : ∀ e s, 0 < P e s)
    {q : Ext → ℝ} (hq_pos : ∀ e, 0 < q e) (hq_sum : ∑ e, q e = 1) (s : Sens) :
    variationalFreeEnergy P q s = surprisal P s ↔ q = bayesPosterior P s := by
  have : Nonempty Ext := ⟨(univ_nonempty_of_sum_eq_one hq_sum).choose⟩
  rw [variationalFreeEnergy_eq_klDiv_add_surprisal hP_pos hq_pos hq_sum, add_eq_right,
    klDiv_eq_zero_iff hq_pos hq_sum (bayesPosterior_pos hP_pos s)
      (bayesPosterior_sum_one hP_pos s)]

/-- **Non-vacuity & strictness witness**: for a noisy binary sensor `P(e, s)` (`3/8` when `e = s`,
`1/8` when `e ≠ s`), a uniform recognition density `q_unif = (1/2, 1/2)` incurs strictly higher
variational free energy than `surprisal`, while setting `q = bayesPosterior P true = (3/4, 1/4)`
achieves exact equality `F(q, true) = surprisal P true`. -/
theorem variationalFreeEnergy_binary_witness :
    let P : Bool → Bool → ℝ := fun e s => if e == s then 3 / 8 else 1 / 8
    let q_unif : Bool → ℝ := fun _ => 1 / 2
    (∑ e, ∑ s, P e s = 1) ∧
      bayesPosterior P true true = 3 / 4 ∧
      surprisal P true < variationalFreeEnergy P q_unif true ∧
      variationalFreeEnergy P (bayesPosterior P true) true = surprisal P true := by
  intro P q_unif
  have hP_pos : ∀ e s : Bool, 0 < P e s := fun e s => by
    cases e <;> cases s <;> simp [P]
  have hq_pos : ∀ e : Bool, 0 < q_unif e := fun _ => by norm_num [q_unif]
  have hq_sum : ∑ e : Bool, q_unif e = 1 := by simp [q_unif]
  have hpost_val : bayesPosterior P true true = 3 / 4 := by
    simp [bayesPosterior, modelEvidence, P]
    norm_num
  have hne : q_unif ≠ bayesPosterior P true := by
    intro heq
    have h := congrFun heq true
    rw [hpost_val] at h
    norm_num [q_unif] at h
  have hle := surprisal_le_variationalFreeEnergy hP_pos hq_pos hq_sum true
  have hlt : surprisal P true < variationalFreeEnergy P q_unif true :=
    lt_of_le_of_ne hle fun heq =>
      hne ((variationalFreeEnergy_eq_surprisal_iff hP_pos hq_pos hq_sum true).mp heq.symm)
  have heq_opt : variationalFreeEnergy P (bayesPosterior P true) true = surprisal P true :=
    (variationalFreeEnergy_eq_surprisal_iff hP_pos
      (bayesPosterior_pos hP_pos true)
      (bayesPosterior_sum_one hP_pos true) true).mpr rfl
  exact ⟨by simp [P]; norm_num, hpost_val, hlt, heq_opt⟩

end VariationalFreeEnergy

end SOA.Agency

#print axioms SOA.Agency.isMarkovBlanket_iff_cond
#print axioms SOA.Agency.posteriorExt_eq_blanketPosterior_of_markovBlanket
#print axioms SOA.Agency.posteriorExt_indep_internal
#print axioms SOA.Agency.markovChainBlanket_valid_and_nontrivial
#print axioms SOA.Agency.leakingBlanket_not_markovBlanket
#print axioms SOA.Agency.DynamicalBlanket.isJointDist_trajDist
#print axioms SOA.Agency.DynamicalBlanket.isMarkovBlanket_trajDist
#print axioms SOA.Agency.DynamicalBlanket.posteriorExt_trajDist_indep_internal
#print axioms SOA.Agency.dynamicalBlanket_sensory_indistinguishability
#print axioms SOA.Agency.dynamicalBlanket_nonvacuity_witness
#print axioms SOA.Agency.variationalFreeEnergy_eq_klDiv_add_surprisal
#print axioms SOA.Agency.surprisal_le_variationalFreeEnergy
#print axioms SOA.Agency.variationalFreeEnergy_eq_surprisal_iff
#print axioms SOA.Agency.variationalFreeEnergy_binary_witness
