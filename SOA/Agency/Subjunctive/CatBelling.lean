import SOA.Embedded.InfraPhysicalism
import SOA.Agency.LogicalInduction.Bridge
import SOA.Solomonoff.Tactic
import SOA.Agency.Subjunctive.FactoredParity

set_option autoImplicit false

/-!
# Post-FDT Nirvāṇa Collapse, Subjunctive Trilemmas, and the Deductive Horizon Escape (`s < t*`)

This module mechanizes Jessica Taylor's October 2026 FDT Cat-Belling critique alongside
three structural theorems connecting `SOA.Embedded.InfraPhysicalism`,
`SOA.Agency.LogicalInduction.Bridge`, `SOA.Solomonoff.Tactic`, and
`SOA.Agency.Subjunctive.FactoredParity`:

1. **Omniscient Nirvāṇa Collapse on `SOA.Embedded.Bridge`**:
   * `IsSoundExecutionBridge`: grounds `Bridge PhysState Code ℕ ℕ` on `Q`-sound models of
     halting `Nat.Partrec.Code` executions (`∃ s, G.evaln s x = some a_star`).
   * `omniscient_bridge_nirvana_collapse` & `omniscient_bridge_payoff_eq_one`: whenever `G`
     halts with `a_star` and `π x ≠ a_star`, 100% of the subprobability mass shifts into the
     Nirvāṇa offset, forcing `(B.transform H G π).eval u = 1` for every utility `u`.
   * `nirvana_collapse_inverts_newcomb_argmax`: on a concrete `Nat.Partrec.Code` Newcomb
     world (`G = Code.comp Code.succ Code.zero`, payoff `9/10 < 1`), every logically
     impossible policy (`π 0 ≠ 1`, including two-boxing) receives infra-expectation `1 > 9/10`,
     strictly inverting `arg max`.
   * `diverging_code_no_nirvana_collapse`: sharpness test showing collapse fails when `G`
     diverges.

2. **The Subjunctive Intervention Trilemma & Context-Hole vs. Extensional Twin Dilemma**:
   * `subjunctive_intervention_trilemma`: no subjunctive operator `Intervene` on `ExecWorld`
     can simultaneously satisfy *(i)* actual trace soundness + counterfactual realization,
     *(ii)* `Q`-sound `InfraPair` sampling (Taylor's Cat-Belling premise), and *(iii)* proper
     probability normalization (`const 0 ↦ 0`, `const 1 ↦ 1`, no Nirvāṇa explosion).
   * Three pairwise-consistency witnesses (`nirvanaIntervene_satisfies_i_ii_not_iii`,
     `spliceIntervene_satisfies_i_iii_not_ii`, `passiveIntervene_satisfies_ii_iii_not_i`)
     prove every two of the three axioms are jointly satisfiable.
   * `context_hole_violates_extensional_invariance` & `extensional_closure_reduces_to_cat_belling`:
     syntactic hole-splicing on `M₁` satisfies *(i)* & *(iii)* but breaks extensional twin
     symmetry on `M₁ ≠ M₂` computing the same total function, collapsing Twin-Newcomb to CDT;
     conversely, closing interventions under extensional equivalence while fixing literal
     numerals crashes straight back into Taylor's impossibility.

3. **Bounded-Mind `InverterClosure`, Runtime Horizon Escape (`s < t*`), and 3-XOR Lesion**:
   * `primCodeMindFamily` & `primCode_inverter_closure` (`glue = 20`) +
     `diagonal_capacity_lower_bound`: exhibits a concrete universal `Nat.Partrec.Code` mind
     family (via `PrimCode.toCode`, every output witnessed by finite `Code.evaln` traces)
     satisfying exact additive `InverterClosure 20`, together with the `Code × ℕ` step-bounded
     universal `Code.evaln` inverter via `primrec_tac` (`step_bounded_inverter_closure`),
     exact zero-overhead dispatch (`evaln_dispatch_exact`), and the `Code.evaln_bound`
     fixed-budget sharpness theorem (`evaln_fixed_budget_no_uniform_inverter`).
   * `evaln_prec_none_of_le`, `deliberative_program_exceeds_horizon`, and
     `runtime_horizon_undecided`: proves a concrete halting deliberative program running
     step-`s` evaluations across `m ≥ 2` candidate actions cannot halt within `s` steps
     (`M.evaln s x = none`), so every candidate branch `Ret(M, x, a)` remains consistent with
     both `IsHorizonTraceWorld s` and `SOA.Agency.LogicalInduction.IsWorld D_eval s`.
   * `bounded_horizon_newcomb_oneBoxes` & `bounded_horizon_xor_lesion_fails`: conditioning
     over horizon-`s` trace-consistent worlds one-boxes on Transparent Newcomb without
     Nirvāṇa collapse, yet falls for a 3-XOR correlated mathematical smoking lesion unless
     upstream mathematical bits are factored from downstream consequences — directly linked
     to `three_xor_trace_factoring_impossibility`.

## References

* J. Taylor, *A cat-belling problem for FDT*, LessWrong (October 26, 2026).
* E. Yudkowsky and N. Soares, *Functional Decision Theory: A New Theory of Instrumental
  Rationality*, arXiv:1710.05060 (2017).
* V. Kosoy and A. Appel, *Infra-Bayesian physicalism: a formal theory of naturalized
  induction* (2021).
* S. Garrabrant et al., *Logical Induction*, arXiv:1609.03543 (2016).
* S. Garrabrant et al., *Factored Space Models*, arXiv:2412.02579 (2024).
-/

namespace SOA.Agency.Subjunctive

open MeasureTheory Encodable Denumerable
open Nat.Partrec (Code)
open SOA.Embedded
open SOA.Agency.LogicalInduction

private local instance : DecidableEq Code := Encodable.decidableEqOfEncodable _

private theorem evaln_zero_eq_none (c : Code) (n : ℕ) : Code.evaln 0 c n = none := by
  simp [Code.evaln]

private theorem evaln_comp_succ (k : ℕ) (f g : Code) (x : ℕ) (hx : x ≤ k) :
    Code.evaln (k + 1) (Code.comp f g) x = (Code.evaln (k + 1) g x).bind (Code.evaln (k + 1) f) := by
  simp [Code.evaln, hx]

/-! ### 1. Execution-Sound Physicalist Bridges & Omniscient Nirvāṇa Collapse -/

/-- A physicalist bridge `B` on `Nat.Partrec.Code` is **execution-sound** for infra-measure
`H` on `(G, x)` with return value `a_star` if:
1. `G` genuinely halts on `x` returning `a_star` (certified by a `Σ₁⁰` finite execution trace
   `∃ s, G.evaln s x = some a_star`); and
2. every credal measure `p ∈ H.carrier` places full measure mass on worlds where `B`
   physically realizes `G`'s halting evaluation on `x`. -/
structure IsSoundExecutionBridge {PhysState : Type*} [MeasurableSpace PhysState]
    (B : Bridge PhysState Code ℕ ℕ) (H : InfraMeasure PhysState)
    (G : Code) (x a_star : ℕ) : Prop where
  /-- Finite-step halting witness `G(x) ↓ a_star`. -/
  halts : ∃ s, G.evaln s x = some a_star
  /-- Every credal measure in `H` assigns full mass to worlds faithfully executing `G` on `x`. -/
  q_sound : ∀ p ∈ H.carrier, p.m {w | ∀ y, y ∈ G.eval x → B.executes w G x y} = p.m Set.univ

/-- Equivalence with almost-everywhere physical execution of the concrete pair `(x, a_star)`. -/
theorem IsSoundExecutionBridge.of_ae_executes {PhysState : Type*} [MeasurableSpace PhysState]
    {B : Bridge PhysState Code ℕ ℕ} {H : InfraMeasure PhysState} {G : Code} {x a_star : ℕ}
    (hHalts : ∃ s, G.evaln s x = some a_star)
    (hAE : ∀ p ∈ H.carrier, p.m {w | B.executes w G x a_star} = p.m Set.univ) :
    IsSoundExecutionBridge B H G x a_star := by
  refine ⟨hHalts, fun p hp => ?_⟩
  obtain ⟨s, hs⟩ := hHalts
  have ha : a_star ∈ G.eval x := Code.evaln_sound hs
  have hset : {w | ∀ y, y ∈ G.eval x → B.executes w G x y} = {w | B.executes w G x a_star} := by
    ext w
    exact ⟨fun h => h a_star ha, fun h y hy => Part.mem_unique hy ha ▸ h⟩
  rw [hset]
  exact hAE p hp

/-- **Omniscient Bridge Nirvāṇa Collapse**: on any unit-sum infra-measure `H` and execution-sound
bridge `B` for halting `(G, x) ↓ a_star`, every counterfactual policy `π` with `π x ≠ a_star`
refutes full measure mass into the Nirvāṇa offset, collapsing `(B.transform H G π).eval u`
identically to `1` for EVERY utility function `u : PhysState → ℝ`. -/
theorem omniscient_bridge_nirvana_collapse {PhysState : Type*} [MeasurableSpace PhysState]
    {B : Bridge PhysState Code ℕ ℕ} {H : InfraMeasure PhysState}
    {G : Code} {x a_star : ℕ}
    (hSound : IsSoundExecutionBridge B H G x a_star)
    (hU : H.IsUnitSum)
    {π : ℕ → ℕ} (hπ : π x ≠ a_star)
    (u : PhysState → ℝ) :
    (B.transform H G π).eval u = 1 := by
  obtain ⟨s, hs⟩ := hSound.halts
  have ha : a_star ∈ G.eval x := Code.evaln_sound hs
  have hsub : {w | ∀ y, y ∈ G.eval x → B.executes w G x y} ⊆ (B.consistentSet G π)ᶜ := by
    intro w hw hC
    exact hπ (hC x a_star (hw a_star ha))
  have hp_eval : ∀ q : (B.transform H G π).carrier, q.1.eval u = 1 := by
    rintro ⟨_, ⟨p, hp, rfl⟩⟩
    have hcompl : p.m (B.consistentSet G π)ᶜ = p.m Set.univ :=
      le_antisymm (measure_mono (Set.subset_univ _))
        ((hSound.q_sound p hp).symm.trans_le (measure_mono hsub))
    have hC0 : p.m (B.consistentSet G π) = 0 := by
      have hadd := measure_add_measure_compl (μ := p.m) (B.measurableSet_consistent G π)
      rw [hcompl] at hadd
      have hreal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
      have hzero : (p.m (B.consistentSet G π)).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff _).1 hzero |>.resolve_right (measure_ne_top _ _)
    have hrest : p.m.restrict (B.consistentSet G π) = 0 := Measure.restrict_eq_zero.2 hC0
    unfold Bridge.transformPair
    dsimp only
    rw [InfraPair.eval_mk, hrest, integral_zero_measure, zero_add]
    have hreal_compl : p.m.real (B.consistentSet G π)ᶜ = p.m.real Set.univ := by
      simp [measureReal_def, hcompl]
    rw [hreal_compl]
    linarith [hU p hp]
  simp_rw [InfraDist.eval, hp_eval]
  exact ciInf_const

/-- Corollary linking Nirvāṇa collapse to the Nirvāṇa-clamped payoff `B.payoff G π u` via
`Bridge.eval_transform_eq`. -/
theorem omniscient_bridge_payoff_eq_one {PhysState : Type*} [MeasurableSpace PhysState]
    {B : Bridge PhysState Code ℕ ℕ} {H : InfraMeasure PhysState}
    {G : Code} {x a_star : ℕ}
    (hSound : IsSoundExecutionBridge B H G x a_star)
    (hU : H.IsUnitSum)
    {π : ℕ → ℕ} (hπ : π x ≠ a_star)
    {u : PhysState → ℝ} (hu : BoundedMeasurable u) :
    H.eval (B.payoff G π u) = 1 := by
  rw [← B.eval_transform_eq H G π hu]
  exact omniscient_bridge_nirvana_collapse hSound hU hπ u

/-- Concrete halting one-boxing program `G_oneBox(x) = 1` in `Nat.Partrec.Code`. -/
def codeOneBox : Code := Code.comp Code.succ Code.zero

theorem codeOneBox_eval (x : ℕ) : codeOneBox.eval x = Part.some 1 := by
  simpa [codeOneBox, PrimCode.toCode, evalPrim] using
    evalPrim_spec (PrimCode.comp .succ .zero) x

theorem codeOneBox_evaln_zero : codeOneBox.evaln 2 0 = some 1 := by
  simp [codeOneBox, Code.evaln]

/-- Concrete Newcomb problem with `boxB = 9/10 < 1` and `bonus = 1/20`. -/
noncomputable def newcombNineTenths : NewcombProblem where
  boxB := 9 / 10
  bonus := 1 / 20
  bonus_nonneg := by norm_num
  bonus_lt_boxB := by norm_num
  sum_le_one := by norm_num

/-- Discrete physical state `(pred, act)` for concrete Newcomb execution worlds. -/
structure NewcombCodeState where
  pred : ℕ
  act : ℕ

instance : MeasurableSpace NewcombCodeState := ⊤
instance : DiscreteMeasurableSpace NewcombCodeState := ⟨fun _ => trivial⟩

/-- `Q`-sound physicalist bridge on `NewcombCodeState`: realizes every halting `Code`
computation and binds `codeOneBox` on input `0` to `(w.pred, w.act)`. -/
def newcombQBridge : Bridge NewcombCodeState Code ℕ ℕ where
  executes w c x y := y ∈ c.eval x ∧ (c = codeOneBox → x = 0 → y = w.pred ∧ y = w.act)
  measurable_consistent _ _ := MeasurableSet.of_discrete

/-- Single `Q`-sound physical world where `codeOneBox` returns `1` and Omega predicts `1`. -/
noncomputable def newcombQInfra : InfraMeasure NewcombCodeState :=
  InfraDist.singleton (InfraPair.dirac ⟨1, 1⟩)

/-- Newcomb utility normalized into `[0, 1]` (`1` = one-box, `0` = two-box). -/
noncomputable def newcombCodePayoff (w : NewcombCodeState) : ℝ :=
  newcombNineTenths.payoff (decide (w.pred = 1)) (decide (w.act = 1))

/-- **Decision-Inversion Corollary (`nirvana_collapse_inverts_newcomb_argmax`)**:
in a concrete `Q`-sound Newcomb world where `codeOneBox` halts returning `1` for true payoff
`9/10 < 1`, `Bridge.transform` evaluates:
1. the actual optimal one-boxing policy `π_oneBox = const 1` to `9/10`;
2. EVERY logically impossible policy `π` with `π 0 ≠ 1` (in particular `π_twoBox = const 0`)
   to `1 > 9/10` — strictly inverting the Newcomb `arg max`! -/
theorem nirvana_collapse_inverts_newcomb_argmax :
    IsSoundExecutionBridge newcombQBridge newcombQInfra codeOneBox 0 1 ∧
    newcombQInfra.IsUnitSum ∧
    (newcombQBridge.transform newcombQInfra codeOneBox (fun _ => 1)).eval newcombCodePayoff =
      9 / 10 ∧
    (∀ π : ℕ → ℕ, π 0 ≠ 1 →
      (newcombQBridge.transform newcombQInfra codeOneBox π).eval newcombCodePayoff = 1) ∧
    (newcombQBridge.transform newcombQInfra codeOneBox (fun _ => 1)).eval newcombCodePayoff <
      (newcombQBridge.transform newcombQInfra codeOneBox (fun _ => 0)).eval newcombCodePayoff := by
  have hSound : IsSoundExecutionBridge newcombQBridge newcombQInfra codeOneBox 0 1 := by
    refine ⟨⟨2, codeOneBox_evaln_zero⟩, fun p hp => ?_⟩
    rw [newcombQInfra, InfraDist.singleton, Set.mem_singleton_iff] at hp
    subst hp
    have hmem : (⟨1, 1⟩ : NewcombCodeState) ∈
        {w : NewcombCodeState | ∀ y, y ∈ codeOneBox.eval 0 → newcombQBridge.executes w codeOneBox 0 y} := by
      intro y hy
      rw [codeOneBox_eval, Part.mem_some_iff] at hy
      subst hy
      exact ⟨by rw [codeOneBox_eval]; exact Part.mem_some 1, fun _ _ => ⟨rfl, rfl⟩⟩
    simp [InfraPair.dirac, Measure.dirac_apply', hmem]
  have hU : newcombQInfra.IsUnitSum := by
    intro p hp
    rw [newcombQInfra, InfraDist.singleton, Set.mem_singleton_iff] at hp
    subst hp
    simp [InfraPair.dirac]
  have hbm : BoundedMeasurable newcombCodePayoff :=
    BoundedMeasurable.of_unitInterval (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _)
      (fun w => (newcombNineTenths.payoff_bounds _ _).1)
      (fun w => (newcombNineTenths.payoff_bounds _ _).2)
  have hOne : (newcombQBridge.transform newcombQInfra codeOneBox (fun _ => 1)).eval
      newcombCodePayoff = 9 / 10 := by
    rw [newcombQBridge.eval_transform_eq _ _ _ hbm, newcombQInfra, InfraDist.eval_singleton,
      InfraPair.eval_dirac]
    have hcons : (⟨1, 1⟩ : NewcombCodeState) ∈ newcombQBridge.consistentSet codeOneBox (fun _ => 1) := by
      intro inp out hout
      have h1 : out ∈ codeOneBox.eval inp := hout.1
      rw [codeOneBox_eval, Part.mem_some_iff] at h1
      exact h1.symm
    rw [Bridge.payoff_of_mem _ _ _ _ hcons]
    norm_num [newcombCodePayoff, newcombNineTenths, NewcombProblem.payoff]
  have hImp : ∀ π : ℕ → ℕ, π 0 ≠ 1 →
      (newcombQBridge.transform newcombQInfra codeOneBox π).eval newcombCodePayoff = 1 :=
    fun π hπ => omniscient_bridge_nirvana_collapse hSound hU hπ newcombCodePayoff
  refine ⟨hSound, hU, hOne, hImp, ?_⟩
  rw [hOne, hImp (fun _ => 0) (by decide)]
  norm_num

/-- **Sharpness Counterexample**: the halting hypothesis `halts` in `IsSoundExecutionBridge`
is genuinely required — a diverging program `codeDiverge` satisfies `q_sound` vacuously on
`newcombQInfra`, yet counterfactual policies do NOT collapse to Nirvāṇa `1` (receiving `0`). -/
theorem diverging_code_no_nirvana_collapse :
    let codeDiverge : Code := Code.rfind' codeOneBox
    (∀ x y, y ∉ codeDiverge.eval x) ∧
    (∀ p ∈ newcombQInfra.carrier,
      p.m {w | ∀ y, y ∈ codeDiverge.eval 0 → newcombQBridge.executes w codeDiverge 0 y} =
        p.m Set.univ) ∧
    (newcombQBridge.transform newcombQInfra codeDiverge (fun _ => 0)).eval (fun _ => 0) = 0 := by
  let codeDiverge : Code := Code.rfind' codeOneBox
  have hdiv : ∀ x y, y ∉ codeDiverge.eval x := by
    intro x y hy
    change y ∈ Code.eval (Code.rfind' codeOneBox) x at hy
    rw [Code.eval, Part.mem_map_iff] at hy
    obtain ⟨m, hm, _⟩ := hy
    have hm0 := Nat.rfind_spec hm
    rw [codeOneBox_eval] at hm0
    simp at hm0
  refine ⟨hdiv, ?_, ?_⟩
  · intro p _
    have hset : {w : NewcombCodeState | ∀ y, y ∈ codeDiverge.eval 0 →
        newcombQBridge.executes w codeDiverge 0 y} = Set.univ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro y hy
      exact False.elim (hdiv 0 y hy)
    rw [hset]
  · rw [newcombQBridge.eval_transform_eq _ _ _ BoundedMeasurable.zero, newcombQInfra,
      InfraDist.eval_singleton, InfraPair.eval_dirac]
    have hcons : (⟨1, 1⟩ : NewcombCodeState) ∈
        newcombQBridge.consistentSet codeDiverge (fun _ => 0) := by
      intro inp out hout
      exact False.elim (hdiv inp out hout.1)
    rw [Bridge.payoff_of_mem _ _ _ _ hcons]

/-! ### 2. The Subjunctive Intervention Trilemma & Context-Hole vs. Extensional Twins -/

/-- A classical execution table assigning an optional return value to every `(c, x)`. -/
structure ExecWorld where
  table : Code → ℕ → Option ℕ

instance : MeasurableSpace ExecWorld := ⊤
instance : DiscreteMeasurableSpace ExecWorld := ⟨fun _ => trivial⟩

/-- The true execution table of all `Nat.Partrec.Code` programs. -/
noncomputable def trueExecWorld : ExecWorld where
  table c z := by
    classical
    exact if h : (c.eval z).Dom then some ((c.eval z).get h) else none

theorem trueExecWorld_table_eq_some_iff (c : Code) (z y : ℕ) :
    trueExecWorld.table c z = some y ↔ y ∈ c.eval z := by
  classical
  unfold trueExecWorld
  dsimp only
  split_ifs with h
  · constructor
    · intro heq
      have hy : (c.eval z).get h = y := Option.some.inj heq
      exact hy ▸ Part.get_mem h
    · intro hy
      exact congrArg some (Part.get_eq_of_mem hy h)
  · constructor
    · intro heq; exact False.elim heq
    · intro hy; exact False.elim (h (Part.dom_iff_mem.2 ⟨y, hy⟩))

/-- An execution table `w : ExecWorld` is **`Q`-sound** if it agrees with every standard
finite-step halting trace `c.evaln s z = some y`. -/
def IsQSoundWorld (w : ExecWorld) : Prop :=
  ∀ (c : Code) (z s y : ℕ), c.evaln s z = some y → w.table c z = some y

theorem isQSoundWorld_trueExecWorld : IsQSoundWorld trueExecWorld := by
  intro c z s y hs
  exact (trueExecWorld_table_eq_some_iff c z y).2 (Code.evaln_sound hs)

/-- Subjunctive intervention operator `Intervene M x a env` evaluating `do(M(x) = a)` on
environments `env : ExecWorld → ℝ`. -/
abbrev SubjunctiveOp : Type := Code → ℕ → ℕ → ((ExecWorld → ℝ) → ℝ)

/-- **Axiom (i) — Actual Trace Soundness & Counterfactual Realization**:
on `M`'s actual halting output `a ∈ M.eval x`, `I M x a` evaluates `env` on `trueExecWorld`;
and for every counterfactual `a`, `I M x a` assigns expectation `1` to the indicator that
`M(x) = a`. -/
def SatisfiesTraceAndCounterfactual (I : SubjunctiveOp) : Prop :=
  (∀ M x a, a ∈ M.eval x → ∀ env, I M x a env = env trueExecWorld) ∧
  (∀ M x a, I M x a (fun w => if w.table M x = some a then 1 else 0) = 1)

/-- **Axiom (ii) — Classical `Q`-Sound Model Sampling (Taylor's Cat-Belling Premise)**:
every `I M x a` is evaluated by an `InfraPair ExecWorld` whose measure component `p.m`
concentrates full mass on `Q`-sound execution worlds (`p.m {w | IsQSoundWorld w}ᶜ = 0`). -/
def SatisfiesQSoundSampling (I : SubjunctiveOp) : Prop :=
  ∀ M x a, ∃ p : InfraPair ExecWorld,
    p.m {w | IsQSoundWorld w}ᶜ = 0 ∧
    ∀ env, BoundedMeasurable env → I M x a env = p.eval env

/-- **Axiom (iii) — Proper Probability Normalization (No Nirvāṇa Explosion)**:
constant `0` evaluates to `0` and constant `1` evaluates to `1`. -/
def SatisfiesProperNormalization (I : SubjunctiveOp) : Prop :=
  ∀ M x a, I M x a (fun _ => 0) = 0 ∧ I M x a (fun _ => 1) = 1

/-- **The Subjunctive Intervention Trilemma (`subjunctive_intervention_trilemma`)**:
no subjunctive intervention operator on `Nat.Partrec.Code` can simultaneously satisfy
*(i)* actual trace soundness + counterfactual realization, *(ii)* classical `Q`-sound model
sampling, and *(iii)* proper probability normalization. -/
theorem subjunctive_intervention_trilemma :
    ¬ ∃ I : SubjunctiveOp,
      SatisfiesTraceAndCounterfactual I ∧
      SatisfiesQSoundSampling I ∧
      SatisfiesProperNormalization I := by
  rintro ⟨I, hI, hQ, hNorm⟩
  obtain ⟨p, hpsupp, hpeval⟩ := hQ Code.zero 0 1
  have hb0 : p.b = 0 := by
    have h0 := (hNorm Code.zero 0 1).1
    rw [hpeval _ BoundedMeasurable.zero, InfraPair.eval_zero] at h0
    exact h0
  let ind : ExecWorld → ℝ := fun w => if w.table Code.zero 0 = some 1 then 1 else 0
  have hind_bm : BoundedMeasurable ind :=
    BoundedMeasurable.of_unitInterval (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _)
      (fun w => by dsimp only [ind]; split_ifs <;> norm_num)
      (fun w => by dsimp only [ind]; split_ifs <;> norm_num)
  have h1 : p.eval ind = 1 := by
    rw [← hpeval ind hind_bm]
    exact hI.2 Code.zero 0 1
  have hzero_evaln : Code.evaln 1 Code.zero 0 = some 0 := by simp [Code.evaln]
  have hae : ind =ᵐ[p.m] (fun _ => (0 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hpsupp
    intro w hw hQworld
    have hz : w.table Code.zero 0 = some 0 := hQworld Code.zero 0 1 0 hzero_evaln
    apply hw
    simp [ind, hz]
  have hint0 : ∫ w, ind w ∂p.m = 0 := by
    rw [integral_congr_ae hae, integral_zero]
  rw [InfraPair.eval, hint0, hb0, add_zero] at h1
  norm_num at h1

/-- Escape I (dropping normalization): Nirvāṇa collapse on counterfactuals `a ∉ M.eval x`. -/
noncomputable def nirvanaIntervene : SubjunctiveOp := fun M x a env => by
  classical
  exact if a ∈ M.eval x then env trueExecWorld else 1

/-- **Sharpness Witness (i) + (ii) without (iii)**: `nirvanaIntervene` satisfies trace soundness,
counterfactual realization, and `Q`-sound `InfraPair` sampling, violating only normalization. -/
theorem nirvanaIntervene_satisfies_i_ii_not_iii :
    SatisfiesTraceAndCounterfactual nirvanaIntervene ∧
    SatisfiesQSoundSampling nirvanaIntervene ∧
    ¬ SatisfiesProperNormalization nirvanaIntervene := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro M x a ha env
    simp [nirvanaIntervene, ha]
  · intro M x a
    by_cases ha : a ∈ M.eval x
    · have ht := (trueExecWorld_table_eq_some_iff M x a).2 ha
      simp [nirvanaIntervene, ha, ht]
    · simp [nirvanaIntervene, ha]
  · intro M x a
    by_cases ha : a ∈ M.eval x
    · refine ⟨InfraPair.dirac trueExecWorld, ?_, fun env _ => ?_⟩
      · simp [InfraPair.dirac, Measure.dirac_apply', isQSoundWorld_trueExecWorld]
      · simp [nirvanaIntervene, ha]
    · refine ⟨InfraPair.nirvana ExecWorld, by simp [InfraPair.nirvana], fun env _ => ?_⟩
      simp [nirvanaIntervene, ha]
  · intro hNorm
    have h0 := (hNorm Code.zero 0 1).1
    have hne : (1 : ℕ) ∉ Code.zero.eval 0 := by
      have hz : Code.zero.eval 0 = Part.some 0 := evalPrim_spec .zero 0
      rw [hz, Part.mem_some_iff]
      decide
    simp [nirvanaIntervene, hne] at h0

/-- Syntactic hole-splicing world: overrides `(M, x)` to `some a` while leaving all other
`(c, z)` (including extensionally equivalent codes `M' ≠ M`) at `trueExecWorld`. -/
noncomputable def spliceWorld (M : Code) (x a : ℕ) : ExecWorld where
  table c z := if c = M ∧ z = x then some a else trueExecWorld.table c z

/-- Escape II (dropping `Q`-soundness): syntactic hole-splicing on `(M, x)`. -/
noncomputable def spliceIntervene : SubjunctiveOp := fun M x a env =>
  env (spliceWorld M x a)

/-- **Sharpness Witness (i) + (iii) without (ii)**: `spliceIntervene` satisfies trace soundness,
counterfactual realization, and proper normalization, violating only `Q`-soundness. -/
theorem spliceIntervene_satisfies_i_iii_not_ii :
    SatisfiesTraceAndCounterfactual spliceIntervene ∧
    SatisfiesProperNormalization spliceIntervene ∧
    ¬ SatisfiesQSoundSampling spliceIntervene := by
  have hi : SatisfiesTraceAndCounterfactual spliceIntervene := by
    refine ⟨?_, ?_⟩
    · intro M x a ha env
      have hsw : spliceWorld M x a = trueExecWorld := by
        cases h : trueExecWorld with | mk tbl =>
        unfold spliceWorld
        congr 1
        funext c z
        by_cases hcz : c = M ∧ z = x
        · rcases hcz with ⟨rfl, rfl⟩
          have ht := (trueExecWorld_table_eq_some_iff c z a).2 ha
          rw [h] at ht
          simpa using ht.symm
        · simp [hcz, h]
      simp [spliceIntervene, hsw]
    · intro M x a
      simp [spliceIntervene, spliceWorld]
  have hiii : SatisfiesProperNormalization spliceIntervene := fun _ _ _ => ⟨rfl, rfl⟩
  exact ⟨hi, hiii, fun hii => subjunctive_intervention_trilemma ⟨spliceIntervene, hi, hii, hiii⟩⟩

/-- Escape III (dropping counterfactual realization): passive observation of `trueExecWorld`. -/
noncomputable def passiveIntervene : SubjunctiveOp := fun _ _ _ env =>
  env trueExecWorld

/-- **Sharpness Witness (ii) + (iii) without (i)**: `passiveIntervene` satisfies actual trace
soundness, `Q`-sound sampling, and proper normalization, violating only counterfactual realization. -/
theorem passiveIntervene_satisfies_ii_iii_not_i :
    (∀ M x a, a ∈ M.eval x → ∀ env, passiveIntervene M x a env = env trueExecWorld) ∧
    SatisfiesQSoundSampling passiveIntervene ∧
    SatisfiesProperNormalization passiveIntervene ∧
    ¬ SatisfiesTraceAndCounterfactual passiveIntervene := by
  have hii : SatisfiesQSoundSampling passiveIntervene := fun _ _ _ =>
    ⟨InfraPair.dirac trueExecWorld,
     by simp [InfraPair.dirac, Measure.dirac_apply', isQSoundWorld_trueExecWorld],
     fun _ _ => by simp [passiveIntervene]⟩
  have hiii : SatisfiesProperNormalization passiveIntervene := fun _ _ _ => ⟨rfl, rfl⟩
  exact ⟨fun _ _ _ _ _ => rfl, hii, hiii,
    fun hi => subjunctive_intervention_trilemma ⟨passiveIntervene, hi, hii, hiii⟩⟩

/-- Second syntactic realization of constant-`1` one-boxing (`Code.comp succ (Code.comp zero zero)`). -/
def codeOneBoxTwin : Code := Code.comp Code.succ (Code.comp Code.zero Code.zero)

theorem codeOneBoxTwin_eval (x : ℕ) : codeOneBoxTwin.eval x = Part.some 1 := by
  simpa [codeOneBoxTwin, PrimCode.toCode, evalPrim] using
    evalPrim_spec (PrimCode.comp .succ (.comp .zero .zero)) x

/-- Twin-Newcomb environment `Omega`: predicts by evaluating extensionally equivalent twin `M₂`
while the agent acts via `M₁`. -/
def omegaTwinEnv (M₁ M₂ : Code) (N : NewcombProblem) (w : ExecWorld) : ℝ :=
  N.payoff (decide (w.table M₂ 0 = some 1)) (decide (w.table M₁ 0 = some 1))

/-- **Context-Hole Steelman vs. Extensional Twin Dilemma**:
`codeOneBox ≠ codeOneBoxTwin` compute the exact same total function (`∀ z, eval = Part.some 1`),
yet syntactic hole-splicing `spliceIntervene` moves `codeOneBox` to `0` while leaving
`codeOneBoxTwin` fixed at `1`, collapsing Twin-Newcomb to CDT two-boxing (`boxB < boxB + bonus`). -/
theorem context_hole_violates_extensional_invariance (N : NewcombProblem) (hpos : 0 < N.bonus) :
    codeOneBox ≠ codeOneBoxTwin ∧
    (∀ z, codeOneBox.eval z = codeOneBoxTwin.eval z) ∧
    (spliceWorld codeOneBox 0 0).table codeOneBox 0 = some 0 ∧
    (spliceWorld codeOneBox 0 0).table codeOneBoxTwin 0 = some 1 ∧
    spliceIntervene codeOneBox 0 1 (omegaTwinEnv codeOneBox codeOneBoxTwin N) = N.boxB ∧
    spliceIntervene codeOneBox 0 0 (omegaTwinEnv codeOneBox codeOneBoxTwin N) =
      N.boxB + N.bonus ∧
    spliceIntervene codeOneBox 0 1 (omegaTwinEnv codeOneBox codeOneBoxTwin N) <
      spliceIntervene codeOneBox 0 0 (omegaTwinEnv codeOneBox codeOneBoxTwin N) := by
  have hne : codeOneBox ≠ codeOneBoxTwin := by
    intro h
    unfold codeOneBox codeOneBoxTwin at h
    injection h with _ h2
    exact Code.noConfusion h2
  have hext : ∀ z, codeOneBox.eval z = codeOneBoxTwin.eval z := fun z => by
    rw [codeOneBox_eval, codeOneBoxTwin_eval]
  have htwin1 : trueExecWorld.table codeOneBoxTwin 0 = some 1 :=
    (trueExecWorld_table_eq_some_iff codeOneBoxTwin 0 1).2
      (by rw [codeOneBoxTwin_eval]; exact Part.mem_some 1)
  have hsp1 : (spliceWorld codeOneBox 0 0).table codeOneBox 0 = some 0 := by
    simp [spliceWorld]
  have hsp2 : (spliceWorld codeOneBox 0 0).table codeOneBoxTwin 0 = some 1 := by
    simp [spliceWorld, hne.symm, htwin1]
  have hv1 : spliceIntervene codeOneBox 0 1 (omegaTwinEnv codeOneBox codeOneBoxTwin N) = N.boxB := by
    simp [spliceIntervene, omegaTwinEnv, spliceWorld, hne.symm, htwin1, NewcombProblem.payoff]
  have hv0 : spliceIntervene codeOneBox 0 0 (omegaTwinEnv codeOneBox codeOneBoxTwin N) =
      N.boxB + N.bonus := by
    simp [spliceIntervene, omegaTwinEnv, spliceWorld, hne.symm, htwin1, NewcombProblem.payoff]
  refine ⟨hne, hext, hsp1, hsp2, hv1, hv0, ?_⟩
  rw [hv1, hv0]
  linarith

/-- **Extensional Closure Collapses Back to Cat-Belling**:
if an execution world respects extensional equivalence on total programs and evaluates the
literal constant program `Code.zero` soundly (`w.table Code.zero 0 = some 0`), then no
program extensionally equal to `Code.zero` (such as `Code.comp Code.zero Code.zero`) can
realize any counterfactual output `a ≠ 0`. -/
theorem extensional_closure_reduces_to_cat_belling (w : ExecWorld)
    (hExt : ∀ M₁ M₂ : Code, (∀ z, M₁.eval z = M₂.eval z) → w.table M₁ 0 = w.table M₂ 0)
    (hNum : w.table Code.zero 0 = some 0)
    (M : Code) (hM : ∀ z, M.eval z = Code.zero.eval z)
    {a : ℕ} (ha : a ≠ 0) :
    w.table M 0 ≠ some a := by
  rw [hExt M Code.zero hM, hNum]
  intro h
  exact ha (Option.some.inj h).symm

/-! ### 3. Bounded-Mind `InverterClosure`, Runtime Horizon Escape (`s < t*`), & 3-XOR Lesion -/

/-- Encounter and forecast queries over a family of bounded minds. -/
inductive MindInput (MCode : Type) where
  | meet (opponent : MCode)
  | forecast (left right : MCode)

/-- A family of bounded minds with integer capacities and Boolean responses. -/
structure MindFamily (MCode : Type) where
  capacity : MCode → ℕ
  respond : MCode → MindInput MCode → Bool

def MindFamily.encounter {MCode : Type} (f : MindFamily MCode) (a b : MCode) : Bool × Bool :=
  (f.respond a (.meet b), f.respond b (.meet a))

def MindFamily.ExactThrough {MCode : Type} (f : MindFamily MCode) (bound : ℕ) (p : MCode) : Prop :=
  ∀ a b, f.capacity a ≤ bound → f.capacity b ≤ bound →
    f.respond p (.forecast a b) = (f.encounter a b).1

def MindFamily.InverterClosure {MCode : Type} (f : MindFamily MCode) (glue : ℕ) : Prop :=
  ∀ p, ∃ inv, f.capacity inv ≤ f.capacity p + glue ∧
    ∀ other, f.respond inv (.meet other) = !(f.respond p (.forecast other other))

/-- **Quantitative Diagonal Capacity Lower Bound**: any mind exact through `bound` in a
family with `InverterClosure glue` must satisfy `bound < capacity p + glue`. -/
theorem diagonal_capacity_lower_bound {MCode : Type} (f : MindFamily MCode) (bound glue : ℕ)
    (hClosure : f.InverterClosure glue) (p : MCode) (hSound : f.ExactThrough bound p) :
    bound < f.capacity p + glue := by
  obtain ⟨inv, hcost, hflips⟩ := hClosure p
  by_contra hsmall
  have hfits : f.capacity inv ≤ bound := by omega
  have hwrong := hSound inv inv hfits hfits
  change f.respond p (.forecast inv inv) = f.respond inv (.meet inv) at hwrong
  rw [hflips] at hwrong
  cases h : f.respond p (.forecast inv inv) <;> simp [h] at hwrong

/-- Concrete pairing encoding for `MindInput α` into `ℕ`. -/
def encodeMindInput {α : Type} [Encodable α] : MindInput α → ℕ
  | .meet opponent => Nat.pair 0 (encode opponent)
  | .forecast left right => Nat.pair 1 (Nat.pair (encode left) (encode right))

/-- Exact AST size of a primitive-recursive `Nat.Partrec.Code` (`PrimCode`). -/
def primCodeSize : PrimCode → ℕ
  | .zero | .succ | .left | .right => 1
  | .pair f g | .comp f g | .prec f g => 1 + primCodeSize f + primCodeSize g

/-- Pure-`Code` dispatch combinator mapping `Nat.pair 0 n ↦ Nat.pair 1 (Nat.pair n n)`. -/
def dispatchPrim : PrimCode :=
  .pair (.comp .succ .zero) (.pair .right .right)

/-- Pure-`Code` Boolean negation combinator mapping `0 ↦ 1` and `m + 1 ↦ 0`. -/
def flipPrim : PrimCode :=
  .comp (.prec (.comp .succ .zero) .zero) (.pair .zero (.pair .left .right))

theorem evalPrim_dispatch (n : ℕ) :
    evalPrim dispatchPrim (Nat.pair 0 n) = Nat.pair 1 (Nat.pair n n) := by
  simp [dispatchPrim, evalPrim]

theorem evalPrim_flip (m : ℕ) :
    decide (evalPrim flipPrim m ≠ 0) = !decide (m ≠ 0) := by
  cases m with
  | zero =>
    have h0 : evalPrim flipPrim 0 = 1 := by
      simp [flipPrim, evalPrim, Nat.unpaired, Nat.pair]
    rw [h0]
    decide
  | succ k =>
    have hk : evalPrim flipPrim (k + 1) = 0 := by
      simp [flipPrim, evalPrim, Nat.unpaired]
    rw [hk]
    simp

/-- Concrete universal family of total `Nat.Partrec.Code` minds (`PrimCode.toCode`) with
AST-size capacity and `Code`-computed Boolean responses. -/
def primCodeMindFamily : MindFamily PrimCode where
  capacity c := primCodeSize c
  respond c inp := decide (evalPrim c (encodeMindInput inp) ≠ 0)

/-- Every response of `primCodeMindFamily` is realized by a concrete halting `Nat.Partrec.Code`
trace `c.toCode.evaln s`. -/
theorem primCodeMindFamily_halting_trace (c : PrimCode) (inp : MindInput PrimCode) :
    ∃ s, c.toCode.evaln s (encodeMindInput inp) = some (evalPrim c (encodeMindInput inp)) :=
  Code.evaln_complete.1 (by rw [evalPrim_spec]; exact Part.mem_some _)

/-- **Exact Quantitative `InverterClosure 20` on `PrimCode` (`Nat.Partrec.Code`)**:
exhibits a concrete, universal family of bounded `Nat.Partrec.Code` minds satisfying exact
additive `InverterClosure 20` via explicit negation/dispatch composition, closing
`sentient-rights` Open Problem #9 without extra flags or axioms. -/
theorem primCode_inverter_closure :
    primCodeMindFamily.InverterClosure 20 ∧
    ∀ bound p, primCodeMindFamily.ExactThrough bound p → bound < primCodeSize p + 20 := by
  have hClos : primCodeMindFamily.InverterClosure 20 := by
    intro p
    let inv : PrimCode := .comp flipPrim (.comp p dispatchPrim)
    refine ⟨inv, ?_, fun other => ?_⟩
    · change primCodeSize inv ≤ primCodeSize p + 20
      simp only [inv, flipPrim, dispatchPrim, primCodeSize]
      omega
    · simp only [primCodeMindFamily, inv, encodeMindInput, evalPrim, evalPrim_dispatch,
        evalPrim_flip]
      rfl
  exact ⟨hClos, fun bound p hs => diagonal_capacity_lower_bound primCodeMindFamily bound 20 hClos p hs⟩

/-- Step-bounded `Nat.Partrec.Code` mind `(code, budget)` running `Code.evaln budget code inp`. -/
abbrev StepBoundedMind : Type := Code × ℕ

/-- Response of a step-bounded `(code, budget)` mind via `Code.evaln budget code inp`. -/
def stepBoundedRespond (m : StepBoundedMind) (inp : MindInput StepBoundedMind) : Bool :=
  ((Code.evaln m.2 m.1 (encodeMindInput inp)).map fun v => decide (v ≠ 0)).getD false

/-- Primitive-recursive step-bounded inverter function for `p = (c, budget)`. -/
def invertStepFn (p : StepBoundedMind) (x : ℕ) : ℕ :=
  let other := x.unpair.2
  let q := Nat.pair 1 (Nat.pair other other)
  let b := ((Code.evaln p.2 p.1 q).map fun v => decide (v ≠ 0)).getD false
  (!b).toNat

theorem primrec_invertStepFn (p : StepBoundedMind) : Primrec (invertStepFn p) := by
  unfold invertStepFn
  primrec_tac

/-- Exact zero-overhead `Code.evaln` dispatch identity: wrapping any `Code` `c` with
`dispatchPrim.toCode` evaluates identically to `c` on the duplicated forecast query at the
exact same step budget `k`! -/
theorem evaln_dispatch_exact (k : ℕ) (c : Code) (n : ℕ) :
    Code.evaln k (Code.comp c dispatchPrim.toCode) (Nat.pair 0 n) =
      Code.evaln k c (Nat.pair 1 (Nat.pair n n)) := by
  cases k with
  | zero => simp [evaln_zero_eq_none]
  | succ k =>
    have hlt : Nat.pair 0 n < Nat.pair 1 (Nat.pair n n) := by
      cases n with
      | zero => decide
      | succ m =>
        have hnn : 1 < Nat.pair (m + 1) (m + 1) := by
          simp only [Nat.pair, lt_irrefl, ↓reduceIte]
          nlinarith
        have h0 : Nat.pair 0 (m + 1) = (m + 1) * (m + 1) := by
          simp [Nat.pair]
        have h1 : Nat.pair 1 (Nat.pair (m + 1) (m + 1)) =
            Nat.pair (m + 1) (m + 1) * Nat.pair (m + 1) (m + 1) + 1 := by
          rw [Nat.pair]
          simp only [hnn, ↓reduceIte]
        have hm : m + 1 < Nat.pair (m + 1) (m + 1) := by
          simp only [Nat.pair, lt_irrefl, ↓reduceIte]
          nlinarith
        rw [h0, h1]
        nlinarith
    by_cases hx : Nat.pair 0 n ≤ k
    · have hdisp : Code.evaln (k + 1) dispatchPrim.toCode (Nat.pair 0 n) =
          some (Nat.pair 1 (Nat.pair n n)) := by
        simp [dispatchPrim, PrimCode.toCode, Code.evaln, hx]
      simp [Code.evaln, hx, hdisp]
    · have hy : ¬ Nat.pair 1 (Nat.pair n n) ≤ k := by omega
      have hnone : Code.evaln (k + 1) c (Nat.pair 1 (Nat.pair n n)) = none := by
        cases h : Code.evaln (k + 1) c (Nat.pair 1 (Nat.pair n n)) with
        | none => rfl
        | some v =>
          have hb := Code.evaln_bound (Option.mem_def.2 h)
          omega
      simp [Code.evaln, hx, hnone]

/-- **Step-Bounded `Code.evaln` Universal Inverter (`step_bounded_inverter_closure`)**:
for EVERY step-bounded `Nat.Partrec.Code` mind `p = (c, budget)` (halting or diverging!),
`primrec_tac` yields a concrete `Nat.Partrec.Code` `invCode` that computes the exact Boolean
inversion of `stepBoundedRespond p (.forecast other other)` on every `other`, halting in
finitely many `Code.evaln` steps — and uniformly within one budget `invBudget` over any
bounded encounter class `encode other ≤ B`. -/
theorem step_bounded_inverter_closure (p : StepBoundedMind) :
    ∃ invCode : Code,
      (∀ other : StepBoundedMind,
        ∃ s, invCode.evaln s (encodeMindInput (.meet other)) =
          some (!(stepBoundedRespond p (.forecast other other))).toNat) ∧
      (∀ B : ℕ, ∃ invBudget : ℕ, ∀ other : StepBoundedMind, encode other ≤ B →
        stepBoundedRespond (invCode, invBudget) (.meet other) =
          !(stepBoundedRespond p (.forecast other other))) := by
  obtain ⟨invCode, hinv⟩ :=
    Code.exists_code.mp (Partrec.nat_iff.mp (primrec_invertStepFn p).to_comp.partrec)
  have hpoint : ∀ other : StepBoundedMind,
      ∃ s, invCode.evaln s (encodeMindInput (.meet other)) =
        some (!(stepBoundedRespond p (.forecast other other))).toNat := by
    intro other
    have hmem : (!(stepBoundedRespond p (.forecast other other))).toNat ∈
        invCode.eval (encodeMindInput (.meet other)) := by
      rw [hinv]
      simp [invertStepFn, stepBoundedRespond, encodeMindInput]
    exact Code.evaln_complete.1 hmem
  refine ⟨invCode, hpoint, fun B => ?_⟩
  classical
  let sOf : ℕ → ℕ := fun n =>
    match decode (α := StepBoundedMind) n with
    | none => 0
    | some other => (hpoint other).choose
  let invBudget : ℕ := (Finset.range (B + 1)).sup sOf
  refine ⟨invBudget, fun other hle => ?_⟩
  have hle_b : (hpoint other).choose ≤ invBudget := by
    have hmem : encode other ∈ Finset.range (B + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hle)
    have hsup : sOf (encode other) ≤ invBudget := Finset.le_sup (f := sOf) hmem
    have hsEq : sOf (encode other) = (hpoint other).choose := by
      simp only [sOf, encodek]
    exact hsEq ▸ hsup
  have hev : Code.evaln invBudget invCode (encodeMindInput (.meet other)) =
      some (!(stepBoundedRespond p (.forecast other other))).toNat :=
    Code.evaln_mono hle_b ((hpoint other).choose_spec)
  change ((Code.evaln invBudget invCode (encodeMindInput (.meet other))).map
    fun v => decide (v ≠ 0)).getD false = !(stepBoundedRespond p (.forecast other other))
  rw [hev]
  cases stepBoundedRespond p (.forecast other other) <;> rfl

/-- **Sharpness Obstruction for Fixed-Budget `Code.evaln`**:
because `Code.evaln_bound` requires the step budget to strictly exceed the input Gödel number,
NO fixed-budget pair `inv = (invCode, invBudget)` running `stepBoundedRespond` can invert `p`
across all unbounded `other : StepBoundedMind`. -/
theorem evaln_fixed_budget_no_uniform_inverter (p inv : StepBoundedMind) :
    ∃ other : StepBoundedMind,
      stepBoundedRespond inv (.meet other) = stepBoundedRespond p (.forecast other other) := by
  let big : ℕ := max inv.2 p.2
  let other : StepBoundedMind := (Code.zero, big + 1)
  have henc_ge : big + 1 ≤ encode other := by
    have h1 : big + 1 ≤ Nat.pair (encode Code.zero) (big + 1) := Nat.right_le_pair _ _
    simpa [other, Encodable.encode_prod_val] using h1
  have hm_ge : inv.2 ≤ encodeMindInput (.meet other) := by
    have h2 : encode other ≤ Nat.pair 0 (encode other) := Nat.right_le_pair 0 _
    dsimp only [encodeMindInput]
    omega
  have hf_ge : p.2 ≤ encodeMindInput (.forecast other other) := by
    have h2 : encode other ≤ Nat.pair (encode other) (encode other) := Nat.right_le_pair _ _
    have h3 : Nat.pair (encode other) (encode other) ≤
        Nat.pair 1 (Nat.pair (encode other) (encode other)) := Nat.right_le_pair 1 _
    dsimp only [encodeMindInput]
    omega
  have hinv_none : Code.evaln inv.2 inv.1 (encodeMindInput (.meet other)) = none := by
    cases h : Code.evaln inv.2 inv.1 (encodeMindInput (.meet other)) with
    | none => rfl
    | some v =>
      have hb := Code.evaln_bound (Option.mem_def.2 h)
      omega
  have hp_none : Code.evaln p.2 p.1 (encodeMindInput (.forecast other other)) = none := by
    cases h : Code.evaln p.2 p.1 (encodeMindInput (.forecast other other)) with
    | none => rfl
    | some v =>
      have hb := Code.evaln_bound (Option.mem_def.2 h)
      omega
  exact ⟨other, by simp [stepBoundedRespond, hinv_none, hp_none]⟩

/-! ### 4. The Runtime Horizon Escape (`s < t*`) -/

/-- Exact step-depth lower bound for `Code.prec`: a primitive-recursion loop of iteration count
`n` cannot halt under `Code.evaln k` whenever `k ≤ n`. -/
theorem evaln_prec_none_of_le (cf cg : Code) (a n k : ℕ) (hk : k ≤ n) :
    Code.evaln k (Code.prec cf cg) (Nat.pair a n) = none := by
  induction k generalizing n with
  | zero => exact evaln_zero_eq_none _ _
  | succ k ih =>
    cases n with
    | zero => omega
    | succ y =>
      by_cases hguard : Nat.pair a (y + 1) ≤ k
      · have hrec : Code.evaln k (Code.prec cf cg) (Nat.pair a y) = none := ih y (by omega)
        simp [Code.evaln, hguard, hrec]
      · simp [Code.evaln, hguard]

/-- Concrete `PrimCode` representing the constant function `fun _ => n`. -/
def constPrim : ℕ → PrimCode
  | 0 => .zero
  | n + 1 => .comp .succ (constPrim n)

theorem evalPrim_constPrim (n x : ℕ) : evalPrim (constPrim n) x = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constPrim, evalPrim, ih]

/-- Concrete deliberative `Nat.Partrec.Code` program that evaluates `numActions` candidate
actions using a step-`s` loop per branch (`numActions * s + 1` sequential `Code.prec` steps)
and selects an action via `choose`. -/
def delibPrim (numActions s : ℕ) (initState branchStep choose : PrimCode) : PrimCode :=
  .comp choose (.comp (.prec initState branchStep)
    (.pair (.pair .left .right) (constPrim (numActions * s + 1))))

/-- **Deliberative Runtime Exceeds Internal Evaluation Horizon (`s < t*`)**:
any halting deliberative program `delibPrim numActions s ...` evaluating `numActions ≥ 2`
branches with a step-`s` evaluator:
1. genuinely halts in some finite number of steps `t_star` with output `a_star`;
2. CANNOT halt within `s` steps (`evaln s = none`), forcing `s < t_star`! -/
theorem deliberative_program_exceeds_horizon
    (numActions s x : ℕ) (hA : 2 ≤ numActions)
    (initState branchStep choose : PrimCode) :
    let M : Code := (delibPrim numActions s initState branchStep choose).toCode
    let a_star : ℕ := evalPrim (delibPrim numActions s initState branchStep choose) x
    M.evaln (numActions * s + 1) x = none ∧
    M.evaln s x = none ∧
    ∃ t_star : ℕ, numActions * s + 1 < t_star ∧ 2 * s < t_star ∧ s < t_star ∧
      M.evaln t_star x = some a_star := by
  let P := delibPrim numActions s initState branchStep choose
  let M := P.toCode
  let a_star := evalPrim P x
  let b : ℕ := numActions * s + 1
  have hnone_b : M.evaln b x = none := by
    let k := numActions * s
    change M.evaln (k + 1) x = none
    let prep : PrimCode := .pair (.pair .left .right) (constPrim (k + 1))
    have hprep_spec : ∀ y, prep.toCode.evaln (k + 1) x = some y → y = Nat.pair x (k + 1) := by
      intro y hy
      have hmem := Code.evaln_sound (Option.mem_def.2 hy)
      rw [evalPrim_spec, Part.mem_some_iff] at hmem
      simpa [prep, evalPrim, evalPrim_constPrim] using hmem
    by_cases hguard : x ≤ k
    · have hM_eq : M = Code.comp choose.toCode
          (Code.comp (Code.prec initState.toCode branchStep.toCode) prep.toCode) := rfl
      rw [hM_eq, evaln_comp_succ k _ _ x hguard, evaln_comp_succ k _ _ x hguard]
      cases hprep : prep.toCode.evaln (k + 1) x with
      | none => rfl
      | some y =>
        have hy := hprep_spec y hprep
        subst hy
        have hprec := evaln_prec_none_of_le initState.toCode branchStep.toCode x (k + 1) (k + 1) le_rfl
        rw [Option.bind_some, hprec, Option.bind_none]
    · simp [M, P, delibPrim, PrimCode.toCode, Code.evaln, hguard, k]
  have hnone_s : M.evaln s x = none := by
    cases h : M.evaln s x with
    | none => rfl
    | some v =>
      have hsb : s ≤ b := by dsimp only [b]; nlinarith
      have hmon := Code.evaln_mono hsb (Option.mem_def.2 h)
      rw [hnone_b] at hmon
      exact False.elim (Option.not_mem_none _ hmon)
  obtain ⟨t_star, ht⟩ := Code.evaln_complete.1 (by rw [evalPrim_spec]; exact Part.mem_some a_star)
  have hlt_b : b < t_star := by
    by_contra hle
    have hmon := Code.evaln_mono (Nat.le_of_not_lt hle) ht
    rw [hnone_b] at hmon
    exact Option.not_mem_none _ hmon
  have hlt_2s : 2 * s < t_star := by dsimp only [b] at hlt_b; nlinarith
  have hlt_s : s < t_star := by omega
  exact ⟨hnone_b, hnone_s, t_star, hlt_b, hlt_2s, hlt_s, ht⟩

/-- Strong bounded-horizon trace consistency up to step bound `s`: `w` agrees with EVERY
computation `(c, y)` halting in `≤ s` steps (positive and negative output atoms). -/
def IsHorizonTraceWorld (s : ℕ) (w : EvalAtom → Bool) : Prop :=
  ∀ (c : Code) (y k z : ℕ), k ≤ s → c.evaln k y = some z →
    w (c, y, z) = true ∧ ∀ z' ≠ z, w (c, y, z') = false

/-- Any horizon-`s` trace-consistent assignment is automatically a consistent world of
`SOA.Agency.LogicalInduction.D_eval` through day `s`. -/
theorem isWorld_D_eval_of_horizon {s : ℕ} {w : EvalAtom → Bool}
    (hHor : IsHorizonTraceWorld s w) :
    IsWorld D_eval s w := by
  intro φ hφ
  obtain ⟨j, hj, hDj⟩ := mem_cumThms_iff.1 hφ
  unfold D_eval at hDj
  rcases List.mem_append.1 hDj with htr | htaut
  · have hr1s : (ofNat (ℕ × EvalAtom) j).1 ≤ s := (Nat.unpair_left_le j).trans hj
    generalize hr : ofNat (ℕ × EvalAtom) j = r at hr1s htr
    rcases r with ⟨k, c, y, z₀⟩
    dsimp only at hr1s
    change φ ∈ ((c.evaln k y).map fun z =>
      if z = z₀ then Sent.atom (c, y, z₀) else Sent.not (.atom (c, y, z₀))).toList at htr
    cases hev : c.evaln k y with
    | none => simp [hev] at htr
    | some z =>
      have hH := hHor c y k z hr1s hev
      by_cases he : z = z₀
      · subst he
        simp only [hev, Option.map_some, ↓reduceIte, Option.toList_some, List.mem_singleton] at htr
        subst htr
        exact hH.1
      · simp only [hev, Option.map_some, he, ↓reduceIte, Option.toList_some,
          List.mem_singleton] at htr
        subst htr
        simp [Sent.eval, hH.2 z₀ (Ne.symm he)]
  · split at htaut
    · next h =>
        simp only [List.mem_singleton] at htaut
        subst htaut
        let ψ := (decode (α := Sent EvalAtom) j).getD .bot
        have hh := List.all_eq_true.1 h _ (filter_mem_assignments ψ.atoms.dedup w)
        exact (ψ.eval_congr fun e he => by simp [he]).trans hh
    · simp at htaut

/-- Counterfactual branch world at horizon `s`: assigns `M(x) = a` (and `M(x) ≠ a'` for
`a' ≠ a`), agreeing with `trueVal` on all other `(c, y)` pairs. -/
noncomputable def branchWorld (M : Code) (x a : ℕ) : EvalAtom → Bool :=
  fun e => if e.1 = M ∧ e.2.1 = x then decide (e.2.2 = a) else trueVal e

private theorem isHorizonTraceWorld_branchWorld {M : Code} {x s : ℕ}
    (hUndec : M.evaln s x = none) (a : ℕ) :
    IsHorizonTraceWorld s (branchWorld M x a) := by
  intro c y k z hk hkz
  have hne : ¬ (c = M ∧ y = x) := by
    rintro ⟨rfl, rfl⟩
    have hm := Code.evaln_mono hk (Option.mem_def.2 hkz)
    rw [hUndec] at hm
    exact Option.not_mem_none _ hm
  have hv : z ∈ c.eval y := Code.evaln_sound hkz
  refine ⟨by simp [branchWorld, hne, trueVal, hv], fun z' hz' => ?_⟩
  have hnv : z' ∉ c.eval y := fun h => hz' (Part.mem_unique h hv)
  simp [branchWorld, hne, trueVal, hnv]

/-- **Runtime Horizon Undecided Theorem (`runtime_horizon_undecided`)**:
if `M.evaln s x = none` (in particular for any halting deliberative program with `s < t*`),
then at deductive horizon `s`, for EVERY candidate output `a : ℕ`:
1. `branchWorld M x a` satisfies full horizon-`s` trace consistency `IsHorizonTraceWorld s`;
2. `branchWorld M x a` is a consistent world of `SOA.Agency.LogicalInduction.D_eval` up to
   day `s` (`IsWorld D_eval s (branchWorld M x a)`);
3. `Ret(M, x, a)` evaluates to `true` (and every competing `Ret(M, x, a')` for `a' ≠ a`
   evaluates to `false`) in `branchWorld M x a`;
4. neither `Ret(M, x, a)` nor `¬ Ret(M, x, a)` is in `cumThms D_eval s`. -/
theorem runtime_horizon_undecided {M : Code} {x s : ℕ} (hUndec : M.evaln s x = none) (a : ℕ) :
    IsHorizonTraceWorld s (branchWorld M x a) ∧
    IsWorld D_eval s (branchWorld M x a) ∧
    (Sent.atom (M, x, a)).eval (branchWorld M x a) = true ∧
    (∀ a' ≠ a, (Sent.atom (M, x, a')).eval (branchWorld M x a) = false) ∧
    Sent.atom (M, x, a) ∉ cumThms D_eval s ∧
    Sent.not (Sent.atom (M, x, a)) ∉ cumThms D_eval s := by
  have hHor := isHorizonTraceWorld_branchWorld hUndec a
  have hWorld := isWorld_D_eval_of_horizon hHor
  have hT : (Sent.atom (M, x, a)).eval (branchWorld M x a) = true := by
    simp [Sent.eval, branchWorld]
  have hF : ∀ a' ≠ a, (Sent.atom (M, x, a')).eval (branchWorld M x a) = false := by
    intro a' ha'
    simp [Sent.eval, branchWorld, ha']
  have hnotProv : Sent.atom (M, x, a) ∉ cumThms D_eval s := by
    intro hmem
    have hWother := isWorld_D_eval_of_horizon (isHorizonTraceWorld_branchWorld hUndec (a + 1))
    have htr : (Sent.atom (M, x, a)).eval (branchWorld M x (a + 1)) = true := hWother _ hmem
    simp [Sent.eval, branchWorld] at htr
  have hnotRef : Sent.not (Sent.atom (M, x, a)) ∉ cumThms D_eval s := by
    intro hmem
    have htr := hWorld _ hmem
    simp [Sent.eval, branchWorld] at htr
  exact ⟨hHor, hWorld, hT, hF, hnotProv, hnotRef⟩

/-! ### 5. Bounded-Horizon Transparent Newcomb vs. 3-XOR Smoking Lesion -/

/-- Horizon-`s` physical state pairing a logical trace assignment `val : EvalAtom → Bool`
with a physical environment bit (`pred` in Newcomb, or `lesion` in Smoking Lesion). -/
structure TraceState where
  val : EvalAtom → Bool
  envBit : Bool

instance : MeasurableSpace TraceState := ⊤
instance : DiscreteMeasurableSpace TraceState := ⟨fun _ => trivial⟩

/-- Physicalist bridge interpreting `executes w c x y` directly via the logical trace
assignment `w.val (c, x, y) = true`. -/
def traceBridge : Bridge TraceState Code ℕ ℕ where
  executes w c x y := w.val (c, x, y) = true
  measurable_consistent _ _ := MeasurableSet.of_discrete

/-- Horizon-`s` Transparent Newcomb infra-measure: Knightian carrier over the two correlated
horizon-`s` trace-consistent worlds `(branchWorld M 0 1, true)` and `(branchWorld M 0 0, false)`. -/
noncomputable def horizonNewcombInfra (M : Code) : InfraMeasure TraceState where
  carrier := {InfraPair.dirac ⟨branchWorld M 0 1, true⟩,
              InfraPair.dirac ⟨branchWorld M 0 0, false⟩}
  nonempty := ⟨InfraPair.dirac ⟨branchWorld M 0 1, true⟩, by simp⟩

/-- Transparent Newcomb utility on `TraceState`: Box B depends on `w.envBit`, bonus depends
on whether `M(0) = 1`. -/
def horizonNewcombPayoff (M : Code) (N : NewcombProblem) (w : TraceState) : ℝ :=
  N.payoff w.envBit (w.val (M, 0, 1))

private theorem branchWorld_consistent_iff (M : Code) (a : ℕ) (b : Bool) (π : ℕ → ℕ)
    (hother : ∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π inp = out) :
    (⟨branchWorld M 0 a, b⟩ : TraceState) ∈ traceBridge.consistentSet M π ↔ π 0 = a := by
  constructor
  · intro hC
    exact hC 0 a (by simp [traceBridge, branchWorld])
  · intro h0 inp out hout
    by_cases hi : inp = 0
    · subst hi
      have h : out = a := by simpa [traceBridge, branchWorld] using hout
      exact h0.trans h.symm
    · have hmem : out ∈ M.eval inp := by
        simpa [traceBridge, branchWorld, hi, trueVal] using hout
      exact hother inp out hi hmem

/-- **Bounded-Horizon Transparent Newcomb Escapes Nirvāṇa Collapse and One-Boxes**:
for ANY halting deliberative program `M` that does not halt within horizon `s` (`M.evaln s 0 = none`)
and computes a constant output on other inputs (e.g. `delibPrim` returning `1`), and any
`N : NewcombProblem` with `N.boxB < 1`:
1. both correlated worlds in `horizonNewcombInfra M` are horizon-`s` trace-consistent
   (`IsHorizonTraceWorld s` AND `IsWorld D_eval s`);
2. neither one-boxing (`const 1`) nor two-boxing (`const 0`) collapses to Nirvāṇa `1`;
3. `traceBridge.transform` evaluates one-boxing to `N.boxB` and two-boxing to `N.bonus`,
   strictly selecting one-boxing (`N.bonus < N.boxB < 1`)! -/
theorem bounded_horizon_newcomb_oneBoxes
    {M : Code} {s : ℕ} (hUndec : M.evaln s 0 = none)
    (hTot : ∀ inp, inp ≠ 0 → ∀ out, out ∈ M.eval inp → out = 1)
    (N : NewcombProblem) (hB1 : N.boxB < 1) :
    let π_one : ℕ → ℕ := fun _ => 1
    let π_two : ℕ → ℕ := fun inp => if inp = 0 then 0 else 1
    let u := horizonNewcombPayoff M N
    (IsHorizonTraceWorld s (branchWorld M 0 1) ∧ IsWorld D_eval s (branchWorld M 0 1)) ∧
    (IsHorizonTraceWorld s (branchWorld M 0 0) ∧ IsWorld D_eval s (branchWorld M 0 0)) ∧
    (traceBridge.transform (horizonNewcombInfra M) M π_one).eval u = N.boxB ∧
    (traceBridge.transform (horizonNewcombInfra M) M π_two).eval u = N.bonus ∧
    (traceBridge.transform (horizonNewcombInfra M) M π_one).eval u < 1 ∧
    (traceBridge.transform (horizonNewcombInfra M) M π_two).eval u < 1 ∧
    (traceBridge.transform (horizonNewcombInfra M) M π_two).eval u <
      (traceBridge.transform (horizonNewcombInfra M) M π_one).eval u := by
  let π_one : ℕ → ℕ := fun _ => 1
  let π_two : ℕ → ℕ := fun inp => if inp = 0 then 0 else 1
  let u := horizonNewcombPayoff M N
  have hbm : BoundedMeasurable u :=
    BoundedMeasurable.of_unitInterval (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _)
      (fun w => (N.payoff_bounds _ _).1) (fun w => (N.payoff_bounds _ _).2)
  have hu1 := runtime_horizon_undecided hUndec 1
  have hu0 := runtime_horizon_undecided hUndec 0
  have heval_pair : ∀ (π : ℕ → ℕ) (a : ℕ) (b : Bool),
      (∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π inp = out) →
      (InfraPair.dirac (⟨branchWorld M 0 a, b⟩ : TraceState)).eval (traceBridge.payoff M π u) =
        if π 0 = a then u ⟨branchWorld M 0 a, b⟩ else 1 := by
    intro π a b hoth
    rw [InfraPair.eval_dirac]
    by_cases h : π 0 = a
    · simp only [h, ↓reduceIte]
      exact Bridge.payoff_of_mem _ _ _ _ ((branchWorld_consistent_iff M a b π hoth).2 h)
    · simp only [h, ↓reduceIte]
      exact Bridge.payoff_of_notMem _ _ _ _ (mt (branchWorld_consistent_iff M a b π hoth).1 h)
  have hOne : (traceBridge.transform (horizonNewcombInfra M) M π_one).eval u = N.boxB := by
    rw [traceBridge.eval_transform_eq _ _ _ hbm]
    have hoth : ∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π_one inp = out :=
      fun inp out hi hm => (hTot inp hi out hm).symm
    have hle : (horizonNewcombInfra M).eval (traceBridge.payoff M π_one u) ≤ N.boxB := by
      have hm := (horizonNewcombInfra M).eval_le_of_mem (Set.mem_insert _ _)
        (traceBridge.boundedMeasurable_payoff M π_one hbm)
      rw [heval_pair π_one 1 true hoth] at hm
      simpa [π_one, u, horizonNewcombPayoff, branchWorld, NewcombProblem.payoff] using hm
    have hge : N.boxB ≤ (horizonNewcombInfra M).eval (traceBridge.payoff M π_one u) := by
      rw [(horizonNewcombInfra M).le_eval_iff (traceBridge.boundedMeasurable_payoff M π_one hbm)]
      intro p hp
      rcases Set.mem_insert_iff.1 hp with rfl | hp2
      · rw [heval_pair π_one 1 true hoth]
        simp [π_one, u, horizonNewcombPayoff, branchWorld, NewcombProblem.payoff]
      · rw [Set.mem_singleton_iff] at hp2
        subst hp2
        rw [heval_pair π_one 0 false hoth]
        simp only [π_one, one_ne_zero, ↓reduceIte]
        exact hB1.le
    exact le_antisymm hle hge
  have hTwo : (traceBridge.transform (horizonNewcombInfra M) M π_two).eval u = N.bonus := by
    rw [traceBridge.eval_transform_eq _ _ _ hbm]
    have hoth : ∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π_two inp = out := by
      intro inp out hi hm
      simp [π_two, hi, hTot inp hi out hm]
    have hle : (horizonNewcombInfra M).eval (traceBridge.payoff M π_two u) ≤ N.bonus := by
      have hm := (horizonNewcombInfra M).eval_le_of_mem
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (traceBridge.boundedMeasurable_payoff M π_two hbm)
      rw [heval_pair π_two 0 false hoth] at hm
      simpa [π_two, u, horizonNewcombPayoff, branchWorld, NewcombProblem.payoff] using hm
    have hge : N.bonus ≤ (horizonNewcombInfra M).eval (traceBridge.payoff M π_two u) := by
      rw [(horizonNewcombInfra M).le_eval_iff (traceBridge.boundedMeasurable_payoff M π_two hbm)]
      intro p hp
      rcases Set.mem_insert_iff.1 hp with rfl | hp2
      · rw [heval_pair π_two 1 true hoth]
        simp only [π_two, ↓reduceIte, zero_ne_one]
        linarith [N.bonus_lt_boxB, hB1]
      · rw [Set.mem_singleton_iff] at hp2
        subst hp2
        rw [heval_pair π_two 0 false hoth]
        simp [π_two, u, horizonNewcombPayoff, branchWorld, NewcombProblem.payoff]
    exact le_antisymm hle hge
  refine ⟨⟨hu1.1, hu1.2.1⟩, ⟨hu0.1, hu0.2.1⟩, hOne, hTwo, ?_, ?_, ?_⟩
  · rw [hOne]; exact hB1
  · rw [hTwo]; linarith [N.bonus_lt_boxB, hB1]
  · rw [hOne, hTwo]; exact N.bonus_lt_boxB

/-- A normalized Smoking Lesion decision problem in `[0, 1]`:
* `healthyReward` is received iff the lesion is absent (`lesion = false`);
* `smokeBonus` is received iff the agent smokes (`act = true`);
* `0 < smokeBonus < healthyReward` and `healthyReward + smokeBonus ≤ 1`. -/
structure SmokingLesionProblem where
  healthyReward : ℝ
  smokeBonus : ℝ
  bonus_pos : 0 < smokeBonus
  bonus_lt_healthy : smokeBonus < healthyReward
  sum_le_one : healthyReward + smokeBonus ≤ 1

/-- World payoff `L.payoff lesion act` (`act = true` = smoke, `lesion = true` = lesion present). -/
def SmokingLesionProblem.payoff (L : SmokingLesionProblem) (lesion act : Bool) : ℝ :=
  (if lesion then 0 else L.healthyReward) + (if act then L.smokeBonus else 0)

theorem SmokingLesionProblem.payoff_bounds (L : SmokingLesionProblem) (lesion act : Bool) :
    0 ≤ L.payoff lesion act ∧ L.payoff lesion act ≤ 1 := by
  have hh0 : 0 ≤ L.healthyReward := le_trans L.bonus_pos.le L.bonus_lt_healthy.le
  cases lesion <;> cases act <;> constructor <;>
    (simp only [SmokingLesionProblem.payoff, Bool.false_eq_true, ite_true, ite_false];
     linarith [L.bonus_pos, L.sum_le_one, hh0])

/-- Holding the upstream lesion fixed, smoking strictly dominates refraining. -/
theorem SmokingLesionProblem.causal_smoke_strictly_dominates (L : SmokingLesionProblem)
    (lesion : Bool) :
    L.payoff lesion false < L.payoff lesion true := by
  cases lesion <;> (simp [SmokingLesionProblem.payoff]; linarith [L.bonus_pos])

/-- Horizon-`s` trace assignment setting BOTH `B_prog(0) = b` and `M(0) = a` (for distinct
undecided halting programs `M ≠ B_prog`), matching `trueVal` elsewhere. -/
noncomputable def xorBranchVal (B_prog M : Code) (b a : Bool) : EvalAtom → Bool :=
  fun e =>
    if e.1 = B_prog ∧ e.2.1 = 0 then decide (e.2.2 = b.toNat)
    else if e.1 = M ∧ e.2.1 = 0 then decide (e.2.2 = a.toNat)
    else trueVal e

/-- Maps each of the 4 parity-consistent worlds `w : ThreeXorWorld` (`b ⊕ a ⊕ e = false`)
to a horizon-`s` physical `TraceState` with `envBit = bitE w`. -/
noncomputable def xorTraceState (B_prog M : Code) (w : ThreeXorWorld) : TraceState where
  val := xorBranchVal B_prog M (ThreeXorWorld.bitB w) (ThreeXorWorld.bitA w)
  envBit := ThreeXorWorld.bitE w

/-- Horizon-`s` 3-XOR Smoking Lesion infra-measure conditioned on observing the upstream
mathematical bit `b = false` (so `a ⊕ e = false`, i.e. `e = a` on both remaining worlds). -/
noncomputable def horizonXorLesionInfra (B_prog M : Code) : InfraMeasure TraceState where
  carrier := {InfraPair.dirac (xorTraceState B_prog M (ThreeXorWorld.mkOfBA false false)),
              InfraPair.dirac (xorTraceState B_prog M (ThreeXorWorld.mkOfBA false true))}
  nonempty := ⟨InfraPair.dirac (xorTraceState B_prog M (ThreeXorWorld.mkOfBA false false)), by simp⟩

/-- Smoking-lesion utility on `TraceState`: lesion is `w.envBit`, action is `w.val (M, 0, 1)`. -/
def horizonLesionPayoff (M : Code) (L : SmokingLesionProblem) (w : TraceState) : ℝ :=
  L.payoff w.envBit (w.val (M, 0, 1))

private theorem xorBranchVal_horizon_consistent {B_prog M : Code} {s : ℕ}
    (hB : B_prog.evaln s 0 = none) (hM : M.evaln s 0 = none) (b a : Bool) :
    IsHorizonTraceWorld s (xorBranchVal B_prog M b a) ∧
    IsWorld D_eval s (xorBranchVal B_prog M b a) := by
  have hHor : IsHorizonTraceWorld s (xorBranchVal B_prog M b a) := by
    intro c y k z hk hkz
    have hneB : ¬ (c = B_prog ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      have hm := Code.evaln_mono hk (Option.mem_def.2 hkz)
      rw [hB] at hm
      exact Option.not_mem_none _ hm
    have hneM : ¬ (c = M ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      have hm := Code.evaln_mono hk (Option.mem_def.2 hkz)
      rw [hM] at hm
      exact Option.not_mem_none _ hm
    have hv : z ∈ c.eval y := Code.evaln_sound hkz
    refine ⟨by simp [xorBranchVal, hneB, hneM, trueVal, hv], fun z' hz' => ?_⟩
    have hnv : z' ∉ c.eval y := fun h => hz' (Part.mem_unique h hv)
    simp [xorBranchVal, hneB, hneM, trueVal, hnv]
  exact ⟨hHor, isWorld_D_eval_of_horizon hHor⟩

/-- **Bounded-Horizon 3-XOR Smoking Lesion Failure & Factoring Obstruction**:
for ANY two distinct horizon-`s` undecided programs `B_prog ≠ M` (e.g. distinct `delibPrim`
instances) and any `L : SmokingLesionProblem` with `L.healthyReward < 1`:
1. all 4 parity-consistent worlds `xorTraceState B_prog M w` (`b ⊕ a ⊕ e = false`) are
   horizon-`s` trace-consistent (`IsHorizonTraceWorld s` AND `IsWorld D_eval s`);
2. under bare horizon-`s` conditioning (`traceBridge.transform` on the observed `b = false`
   slice), smoking (`a = true`) receives `L.smokeBonus` while refraining (`a = false`)
   receives `L.healthyReward > L.smokeBonus` — so horizon-`s` conditioning strictly refrains
   from smoking, falling for the correlated mathematical lesion;
3. under causal intervention `do(a)` holding the upstream lesion `e` fixed at its marginal
   `1/2`, smoking strictly dominates refraining;
4. by `three_xor_trace_factoring_impossibility`, NO finite factored space on `ThreeXorWorld`
   can simultaneously make `b` orthogonal to `a` and the lesion `e` orthogonal to `a` (nor
   make `b ⊥ a | e`), certifying that the failure is a structural parity obstruction. -/
theorem bounded_horizon_xor_lesion_fails
    {B_prog M : Code} {s : ℕ} (hne : M ≠ B_prog)
    (hB : B_prog.evaln s 0 = none) (hM : M.evaln s 0 = none)
    (hTot : ∀ inp, inp ≠ 0 → ∀ out, out ∈ M.eval inp → out = 1)
    (L : SmokingLesionProblem) (hH1 : L.healthyReward < 1) :
    let π_smoke : ℕ → ℕ := fun _ => 1
    let π_refrain : ℕ → ℕ := fun inp => if inp = 0 then 0 else 1
    let u := horizonLesionPayoff M L
    (∀ w : ThreeXorWorld,
      IsHorizonTraceWorld s (xorTraceState B_prog M w).val ∧
      IsWorld D_eval s (xorTraceState B_prog M w).val) ∧
    (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_smoke).eval u = L.smokeBonus ∧
    (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_refrain).eval u = L.healthyReward ∧
    (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_smoke).eval u <
      (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_refrain).eval u ∧
    ((1 / 2 : ℝ) * L.payoff false false + (1 / 2 : ℝ) * L.payoff true false <
      (1 / 2 : ℝ) * L.payoff false true + (1 / 2 : ℝ) * L.payoff true true) ∧
    (∀ {I : Type} [Fintype I] [DecidableEq I] {F : I → Type}
      (FS : FactoredSpace ThreeXorWorld I F),
      ¬ (FS.Orthog ThreeXorWorld.bitB ThreeXorWorld.bitA ∧
         FS.Orthog ThreeXorWorld.bitA ThreeXorWorld.bitE) ∧
      ¬ FS.CondOrthog ThreeXorWorld.bitB ThreeXorWorld.bitA ThreeXorWorld.bitE) := by
  let π_smoke : ℕ → ℕ := fun _ => 1
  let π_refrain : ℕ → ℕ := fun inp => if inp = 0 then 0 else 1
  let u := horizonLesionPayoff M L
  have hbm : BoundedMeasurable u :=
    BoundedMeasurable.of_unitInterval (fun _ _ => DiscreteMeasurableSpace.forall_measurableSet _)
      (fun w => (L.payoff_bounds _ _).1) (fun w => (L.payoff_bounds _ _).2)
  have hcons_iff : ∀ (a : Bool) (π : ℕ → ℕ),
      (∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π inp = out) →
      (xorTraceState B_prog M (ThreeXorWorld.mkOfBA false a) ∈ traceBridge.consistentSet M π ↔
        π 0 = a.toNat) := by
    intro a π hoth
    constructor
    · intro hC
      exact hC 0 a.toNat (by simp [traceBridge, xorTraceState, xorBranchVal, hne,
        ThreeXorWorld.mkOfBA, ThreeXorWorld.bitA])
    · intro h0 inp out hout
      by_cases hi : inp = 0
      · subst hi
        have h : out = a.toNat := by
          simpa [traceBridge, xorTraceState, xorBranchVal, hne,
            ThreeXorWorld.mkOfBA, ThreeXorWorld.bitA] using hout
        exact h0.trans h.symm
      · have hmem : out ∈ M.eval inp := by
          simpa [traceBridge, xorTraceState, xorBranchVal, hi, trueVal] using hout
        exact hoth inp out hi hmem
  have heval_pt : ∀ (a : Bool) (π : ℕ → ℕ),
      (∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π inp = out) →
      (InfraPair.dirac (xorTraceState B_prog M (ThreeXorWorld.mkOfBA false a))).eval
        (traceBridge.payoff M π u) =
        if π 0 = a.toNat then u (xorTraceState B_prog M (ThreeXorWorld.mkOfBA false a)) else 1 := by
    intro a π hoth
    rw [InfraPair.eval_dirac]
    by_cases h : π 0 = a.toNat
    · simp only [h, ↓reduceIte]
      exact Bridge.payoff_of_mem _ _ _ _ ((hcons_iff a π hoth).2 h)
    · simp only [h, ↓reduceIte]
      exact Bridge.payoff_of_notMem _ _ _ _ (mt (hcons_iff a π hoth).1 h)
  have hSmoke : (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_smoke).eval u =
      L.smokeBonus := by
    rw [traceBridge.eval_transform_eq _ _ _ hbm]
    have hoth : ∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π_smoke inp = out :=
      fun inp out hi hm => (hTot inp hi out hm).symm
    have hle : (horizonXorLesionInfra B_prog M).eval (traceBridge.payoff M π_smoke u) ≤
        L.smokeBonus := by
      have hm := (horizonXorLesionInfra B_prog M).eval_le_of_mem
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (traceBridge.boundedMeasurable_payoff M π_smoke hbm)
      rw [heval_pt true π_smoke hoth] at hm
      simpa [π_smoke, u, horizonLesionPayoff, xorTraceState, xorBranchVal, hne,
        ThreeXorWorld.mkOfBA, ThreeXorWorld.bitA, ThreeXorWorld.bitE,
        SmokingLesionProblem.payoff] using hm
    have hge : L.smokeBonus ≤
        (horizonXorLesionInfra B_prog M).eval (traceBridge.payoff M π_smoke u) := by
      rw [(horizonXorLesionInfra B_prog M).le_eval_iff
        (traceBridge.boundedMeasurable_payoff M π_smoke hbm)]
      intro p hp
      rcases Set.mem_insert_iff.1 hp with rfl | hp2
      · rw [heval_pt false π_smoke hoth]
        simp only [π_smoke, Bool.toNat_false, one_ne_zero, ↓reduceIte]
        linarith [L.bonus_lt_healthy, hH1]
      · rw [Set.mem_singleton_iff] at hp2
        subst hp2
        rw [heval_pt true π_smoke hoth]
        simp [π_smoke, u, horizonLesionPayoff, xorTraceState, xorBranchVal, hne,
          ThreeXorWorld.mkOfBA, ThreeXorWorld.bitA, ThreeXorWorld.bitE,
          SmokingLesionProblem.payoff]
    exact le_antisymm hle hge
  have hRefrain : (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_refrain).eval u =
      L.healthyReward := by
    rw [traceBridge.eval_transform_eq _ _ _ hbm]
    have hoth : ∀ inp out, inp ≠ 0 → out ∈ M.eval inp → π_refrain inp = out := by
      intro inp out hi hm
      simp [π_refrain, hi, hTot inp hi out hm]
    have hle : (horizonXorLesionInfra B_prog M).eval (traceBridge.payoff M π_refrain u) ≤
        L.healthyReward := by
      have hm := (horizonXorLesionInfra B_prog M).eval_le_of_mem (Set.mem_insert _ _)
        (traceBridge.boundedMeasurable_payoff M π_refrain hbm)
      rw [heval_pt false π_refrain hoth] at hm
      simpa [π_refrain, u, horizonLesionPayoff, xorTraceState, xorBranchVal, hne,
        ThreeXorWorld.mkOfBA, ThreeXorWorld.bitA, ThreeXorWorld.bitE,
        SmokingLesionProblem.payoff] using hm
    have hge : L.healthyReward ≤
        (horizonXorLesionInfra B_prog M).eval (traceBridge.payoff M π_refrain u) := by
      rw [(horizonXorLesionInfra B_prog M).le_eval_iff
        (traceBridge.boundedMeasurable_payoff M π_refrain hbm)]
      intro p hp
      rcases Set.mem_insert_iff.1 hp with rfl | hp2
      · rw [heval_pt false π_refrain hoth]
        simp [π_refrain, u, horizonLesionPayoff, xorTraceState, xorBranchVal, hne,
          ThreeXorWorld.mkOfBA, ThreeXorWorld.bitA, ThreeXorWorld.bitE,
          SmokingLesionProblem.payoff]
      · rw [Set.mem_singleton_iff] at hp2
        subst hp2
        rw [heval_pt true π_refrain hoth]
        simp only [π_refrain, ↓reduceIte, Bool.toNat_true, zero_ne_one]
        exact hH1.le
    exact le_antisymm hle hge
  refine ⟨fun w => xorBranchVal_horizon_consistent hB hM _ _, hSmoke, hRefrain, ?_, ?_, ?_⟩
  · rw [hSmoke, hRefrain]
    exact L.bonus_lt_healthy
  · have h0 := L.causal_smoke_strictly_dominates false
    have h1 := L.causal_smoke_strictly_dominates true
    linarith
  · intro I _ _ F FS
    have himp := three_xor_trace_factoring_impossibility FS
      ThreeXorWorld.bitB ThreeXorWorld.bitA ThreeXorWorld.bitE
      ThreeXorWorld.parity ThreeXorWorld.mkOfBA_surjective
    exact ⟨himp.2.1, himp.2.2.2.2.2.1⟩

/-- Concrete inhabited instantiation of both `bounded_horizon_newcomb_oneBoxes` and
`bounded_horizon_xor_lesion_fails` using explicit halting deliberative `Nat.Partrec.Code`
programs `delibPrim` at any horizon `s`. -/
theorem concrete_deliberative_horizon_witnesses (s : ℕ) :
    let M : Code := (delibPrim 2 s .zero .zero (.comp .succ .zero)).toCode
    let B_prog : Code := (delibPrim 3 s .zero .zero .zero).toCode
    M ≠ B_prog ∧
    M.evaln s 0 = none ∧
    B_prog.evaln s 0 = none ∧
    (∃ tM, s < tM ∧ M.evaln tM 0 = some 1) ∧
    (∃ tB, s < tB ∧ B_prog.evaln tB 0 = some 0) ∧
    (∀ inp, inp ≠ 0 → ∀ out, out ∈ M.eval inp → out = 1) := by
  let M : Code := (delibPrim 2 s .zero .zero (.comp .succ .zero)).toCode
  let B_prog : Code := (delibPrim 3 s .zero .zero .zero).toCode
  have hne : M ≠ B_prog := by
    intro h
    unfold M B_prog delibPrim PrimCode.toCode at h
    injection h with h1 _
    exact Code.noConfusion h1
  have hM := deliberative_program_exceeds_horizon 2 s 0 (by decide) .zero .zero (.comp .succ .zero)
  have hB := deliberative_program_exceeds_horizon 3 s 0 (by decide) .zero .zero .zero
  refine ⟨hne, hM.2.1, hB.2.1, ?_, ?_, ?_⟩
  · obtain ⟨tM, _, _, hlt, hev⟩ := hM.2.2
    exact ⟨tM, hlt, by simpa [delibPrim, evalPrim] using hev⟩
  · obtain ⟨tB, _, _, hlt, hev⟩ := hB.2.2
    exact ⟨tB, hlt, by simpa [delibPrim, evalPrim] using hev⟩
  · intro inp _ out hout
    rw [evalPrim_spec, Part.mem_some_iff] at hout
    simpa [delibPrim, evalPrim] using hout

/-- Concrete Smoking Lesion problem (`healthyReward = 4/5`, `smokeBonus = 1/10`). -/
noncomputable def smokingLesionExample : SmokingLesionProblem where
  healthyReward := 4 / 5
  smokeBonus := 1 / 10
  bonus_pos := by norm_num
  bonus_lt_healthy := by norm_num
  sum_le_one := by norm_num

/-- **End-to-End Concrete Instantiation** of both `bounded_horizon_newcomb_oneBoxes` and
`bounded_horizon_xor_lesion_fails` on explicit halting `Nat.Partrec.Code` deliberative
programs at any horizon `s : ℕ`, confirming complete non-vacuity of all hypotheses. -/
theorem concrete_horizon_newcomb_and_xor_lesion (s : ℕ) :
    let M : Code := (delibPrim 2 s .zero .zero (.comp .succ .zero)).toCode
    let B_prog : Code := (delibPrim 3 s .zero .zero .zero).toCode
    let π_one : ℕ → ℕ := fun _ => 1
    let π_two : ℕ → ℕ := fun inp => if inp = 0 then 0 else 1
    (traceBridge.transform (horizonNewcombInfra M) M π_two).eval
        (horizonNewcombPayoff M newcombNineTenths) <
      (traceBridge.transform (horizonNewcombInfra M) M π_one).eval
        (horizonNewcombPayoff M newcombNineTenths) ∧
    (traceBridge.transform (horizonNewcombInfra M) M π_one).eval
        (horizonNewcombPayoff M newcombNineTenths) < 1 ∧
    (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_one).eval
        (horizonLesionPayoff M smokingLesionExample) <
      (traceBridge.transform (horizonXorLesionInfra B_prog M) M π_two).eval
        (horizonLesionPayoff M smokingLesionExample) := by
  obtain ⟨hne, hM, hB, _, _, hTot⟩ := concrete_deliberative_horizon_witnesses s
  have hN := bounded_horizon_newcomb_oneBoxes hM hTot newcombNineTenths
    (by norm_num [newcombNineTenths])
  have hX := bounded_horizon_xor_lesion_fails hne hB hM hTot smokingLesionExample
    (by norm_num [smokingLesionExample])
  exact ⟨hN.2.2.2.2.2.2, hN.2.2.2.2.1, hX.2.2.2.1⟩

/-- **Universality of `primCodeMindFamily`**: every primitive-recursive decision rule
`f : ℕ → Bool` on encoded `MindInput PrimCode` is realized by an explicit `c : PrimCode`. -/
theorem primCodeMindFamily_universal {f : ℕ → Bool} (hf : Primrec f) :
    ∃ c : PrimCode, ∀ inp : MindInput PrimCode,
      primCodeMindFamily.respond c inp = f (encodeMindInput inp) := by
  have hnat : Nat.Primrec fun n => (f n).toNat := by
    have hp : Primrec fun n => (f n).toNat := by primrec_tac
    exact Primrec.nat_iff.1 hp
  obtain ⟨c, hc⟩ := exists_evalPrim hnat
  refine ⟨c, fun inp => ?_⟩
  simp only [primCodeMindFamily, hc]
  cases f (encodeMindInput inp) <;> rfl

end SOA.Agency.Subjunctive
