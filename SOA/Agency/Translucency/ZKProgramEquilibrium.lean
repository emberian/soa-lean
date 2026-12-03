import SOA.Bounded.Dist
import SOA.Bounded.TimeBoundedMDL
import SOA.Solomonoff.Tactic
import SOA.Agency.Nash

set_option autoImplicit false

/-!
# Selective Zero-Knowledge Program Equilibrium (Cryptographic Translucent Agency)

This module formalizes **Selective Zero-Knowledge Program Equilibrium**, bridging
cryptographic commitments and zero-knowledge proofs with open-source / translucent
program equilibrium on `Nat.Partrec.Code` and finite distributions (`SOA.Bounded.Dist`).

## Main definitions

* **Distributions & Total Variation (`uniformDist`, `Dist.dirac`, `Dist.prod`, `tvDist`)**:
  finite uniform/Dirac/product distributions and total variation distance with data processing
  and bounded-expectation bounds.
* **Commitments (`CommitmentScheme`, `PerfectlyBinding`, `StatisticallyBinding`,
  `StatisticallyHiding`, `ComputationallyHiding`)**:
  unified statistical and computationally bounded commitment interfaces, inhabited concretely by
  the one-time-pad commitment `otpCommitment` and the unconditionally perfectly binding,
  step-bounded Naor-parity commitment `naorParityCommitment` built from `SOA.Bounded.parityPRG`.
* **Zero-Knowledge & Translucent Protocols (`NIZKSystem`, `TranslucentProtocol`,
  `attestedProtocol`, `prgTranslucentProtocol`)**:
  parameterized by hiding error `ε_zk`, soundness error `ε_sound`, and adversary class `Adv`,
  unifying ideal attested Airlock commitments (`ε_zk = 0, ε_sound = 0`) and computational
  commitments/NIZKs under one interface.
* **The Strategic Encounter $G_{\mathrm{EPDS}}(k, V, W)$ (`BaseAct`, `basePayoff₁`,
  `epdsPayoff₁`)**:
  Extortionate Prisoner's Dilemma with a `k`-bit private secret channel (`Fair`, `Defect`,
  `Extort`, `Yield`) where `Defect` strictly dominates `Fair`, `Yield` is the unique strict
  best response to `Extort`, and `Extort` is the unique strict best response to `Yield`.
* **Self-Referential `Code` Agents (`zkFairPrudentCode`, `zkFairStubbornCode`,
  `secretExtractorCode`, `cliqueBotCode`, `zkCDEBotCode`, `zkDUPOCCode`, `zkEUPODCode`)**:
  constructed via `Nat.Partrec.Code.fixed_point₂` and `primrec_tac` / `computable_tac`.

## Main theorems

1. `statisticallyBinding_add_statisticallyHiding_ge_one` and
   `no_simultaneous_perfect_binding_and_statistical_hiding`:
   no commitment scheme on `≥ 2` messages can simultaneously achieve statistical binding `ε_bind`
   and statistical hiding `ε_hide` with `ε_bind + ε_hide < 1`; in particular, perfect binding
   rules out `< 1`-statistical hiding against unbounded distinguishers. Sharpness is witnessed by
   `otpCommitment` (perfect hiding, no binding) and `naorParityCommitment` (perfect binding +
   exact `0`-hiding against 3-step `runTape` tests, broken at 4 steps with advantage `1`).
2. `blackBox_nash_ceiling`:
   in every Black-Box Bayesian Nash equilibrium of $G_{\mathrm{EPDS}}(k, V, W)$, `Fair` receives
   probability `0`, average utility is at most `17 / 4 + (W - V) * 2^(-k)`, and every symmetric
   equilibrium earns at most `17 / 4 + (W - V) * 2^(-k)` — attained sharply by `(Extort, Yield)`.
3. `glassBox_code_secret_extraction`, `glassBox_guessBlind_nash_forces_full_leakage`,
   `glassBox_lobian_extortion_ceiling`, and `glassBox_mixed_population_extorted`:
   in Full Glass-Box open-source play, `secretExtractorCode` extracts `s₁` with probability `1`
   (pushing Player 1 to `≤ 1 + W - V`), every guess-blind Nash equilibrium pays full leakage `-V`,
   and even at `V = 0` Löbian `SmartExtortBot` (inhabited on the converse well-founded Kripke
   model `(ℕ, >)`) extorts every prudent Glass-Box agent down to `3 / 2 < 5`.
4. `hollow_commitment_attack_without_exec_binding` and `exec_binding_defeats_hollow_attack`:
   without runtime execution binding (`π^exec`), `HollowDefectBot` passes contract verification
   and collects the sucker payoff `6 > 5`; atomic execution binding with soundness error `ε_sound`
   caps every forging attack at `1 + 5 * ε_sound < 5` for `ε_sound < 4 / 5`.
5. `selective_zk_strictly_pareto_dominates`, `smartExtortBot_deterred`,
   `zk_equilibrium_compiler_invariant`, `cliqueBot_breaks_under_compilation`, and
   `zk_cdeBot_collapse`:
   Selective ZK sustains `(Fair, Fair) = 5 + (W - V) * 2^(-k)` (strictly Pareto-dominating both
   Black-Box and Glass-Box ceilings), preserves Prudence against public unconditional `Extort`,
   deters adaptive `SmartExtortBot` once the stubborn fraction satisfies `μ > 2 / 9`, is invariant
   under arbitrary extensional compilation (unlike syntactic `CliqueBot`), and collapses the
   `CDEBot` multi-branch fallback problem to a single `Primrec` wire check.
-/

namespace SOA.Agency.Translucency

open Finset Real Encodable Denumerable SOA.Bounded SOA.Agency
open Nat.Partrec (Code)
open scoped SOA.Bounded

/-! ### 1. Finite Distributions, Total Variation Distance, and Commitment Schemes -/

section Distributions

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Uniform distribution on any nonempty finite type. -/
noncomputable def uniformDist (γ : Type*) [Fintype γ] [Nonempty γ] : Bounded.Dist γ where
  pmf _ := (Fintype.card γ : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 Fintype.card_pos
    exact mul_inv_cancel₀ hpos.ne'

@[simp] theorem uniformDist_pmf (γ : Type*) [Fintype γ] [Nonempty γ] (x : γ) :
    (uniformDist γ).pmf x = (Fintype.card γ : ℝ)⁻¹ := rfl

theorem uniformDist_bitVec_eq (n : ℕ) : uniformDist (BitVec n) = Dist.uniform n := by
  ext x
  simp [uniformDist, Dist.uniform, card_bitVec, inv_pow]

/-- Point mass (Dirac) distribution at `a`. -/
noncomputable def diracDist [DecidableEq α] (a : α) : Bounded.Dist α where
  pmf x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

@[simp] theorem diracDist_pmf [DecidableEq α] (a x : α) :
    (diracDist a).pmf x = if x = a then 1 else 0 := rfl

@[simp] theorem diracDist_expect [DecidableEq α] (a : α) (f : α → ℝ) :
    (diracDist a).expect f = f a := by
  simp [Dist.expect]

/-- Independent product distribution `X ⊗ Y` on `α × β`. -/
noncomputable def prodDist (X : Bounded.Dist α) (Y : Bounded.Dist β) : Bounded.Dist (α × β) where
  pmf p := X.pmf p.1 * Y.pmf p.2
  nonneg p := mul_nonneg (X.nonneg p.1) (Y.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Y.sum_eq_one, mul_one, X.sum_eq_one]

@[simp] theorem prodDist_pmf (X : Bounded.Dist α) (Y : Bounded.Dist β) (p : α × β) :
    (prodDist X Y).pmf p = X.pmf p.1 * Y.pmf p.2 := rfl

theorem prodDist_expect (X : Bounded.Dist α) (Y : Bounded.Dist β) (f : α × β → ℝ) :
    (prodDist X Y).expect f = ∑ a : α, X.pmf a * (∑ b : β, Y.pmf b * f (a, b)) := by
  unfold Dist.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [prodDist_pmf, mul_assoc]

/-- Total variation distance `TV(P, Q) = (1 / 2) ∑_x |P(x) - Q(x)|`. -/
noncomputable def tvDist (P Q : Bounded.Dist α) : ℝ :=
  (∑ x : α, |P.pmf x - Q.pmf x|) / 2

theorem tvDist_nonneg (P Q : Bounded.Dist α) : 0 ≤ tvDist P Q := by
  unfold tvDist
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tvDist_comm (P Q : Bounded.Dist α) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

@[simp] theorem tvDist_self (P : Bounded.Dist α) : tvDist P P = 0 := by
  simp [tvDist]

theorem tvDist_le_one (P Q : Bounded.Dist α) : tvDist P Q ≤ 1 := by
  unfold tvDist
  have h1 : ∑ x : α, |P.pmf x - Q.pmf x| ≤ ∑ x : α, (P.pmf x + Q.pmf x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have htri := abs_sub (P.pmf x) (Q.pmf x)
    rw [abs_of_nonneg (P.nonneg x), abs_of_nonneg (Q.nonneg x)] at htri
    exact htri
  rw [Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one] at h1
  linarith

theorem abs_probSet_sub_le_tvDist (P Q : Bounded.Dist α) (S : Finset α) :
    |P.probSet S - Q.probSet S| ≤ tvDist P Q := by
  unfold tvDist
  have h1 := Dist.two_mul_probSet_sub_le_l1 P Q S
  have h2 := Dist.two_mul_probSet_sub_le_l1 Q P S
  have hsym : ∑ x : α, |Q.pmf x - P.pmf x| = ∑ x : α, |P.pmf x - Q.pmf x| :=
    Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  rw [hsym] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The Scheffé optimal event `S = {x | Q(x) ≤ P(x)}` attains `P(S) - Q(S) = TV(P, Q)`. -/
theorem exists_probSet_eq_tvDist (P Q : Bounded.Dist α) :
    ∃ S : Finset α, P.probSet S - Q.probSet S = tvDist P Q := by
  classical
  let S : Finset α := univ.filter fun x => Q.pmf x ≤ P.pmf x
  refine ⟨S, ?_⟩
  have hpos : ∑ x ∈ S, |P.pmf x - Q.pmf x| = P.probSet S - Q.probSet S := by
    rw [Dist.probSet, Dist.probSet, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle : Q.pmf x ≤ P.pmf x := (Finset.mem_filter.1 hx).2
    exact abs_of_nonneg (sub_nonneg.2 hle)
  have hneg : ∑ x ∈ Sᶜ, |P.pmf x - Q.pmf x| = Q.probSet Sᶜ - P.probSet Sᶜ := by
    rw [Dist.probSet, Dist.probSet, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hlt : P.pmf x < Q.pmf x := not_le.1 (by simpa [S] using hx)
    rw [abs_of_neg (sub_neg.2 hlt), neg_sub]
  have hcompP : P.probSet S + P.probSet Sᶜ = 1 := (S.sum_add_sum_compl P.pmf).trans P.sum_eq_one
  have hcompQ : Q.probSet S + Q.probSet Sᶜ = 1 := (S.sum_add_sum_compl Q.pmf).trans Q.sum_eq_one
  have htot : ∑ x : α, |P.pmf x - Q.pmf x| =
      (∑ x ∈ S, |P.pmf x - Q.pmf x|) + ∑ x ∈ Sᶜ, |P.pmf x - Q.pmf x| :=
    (S.sum_add_sum_compl _).symm
  unfold tvDist
  rw [htot, hpos, hneg]
  linarith

/-- Disjoint-support distributions are at maximum total variation distance `1`. -/
theorem tvDist_eq_one_of_disjoint_support {P Q : Bounded.Dist α}
    (hdisj : ∀ x : α, P.pmf x = 0 ∨ Q.pmf x = 0) : tvDist P Q = 1 := by
  unfold tvDist
  have hpt : ∀ x : α, |P.pmf x - Q.pmf x| = P.pmf x + Q.pmf x := by
    intro x
    rcases hdisj x with hP | hQ
    · rw [hP, zero_sub, abs_neg, abs_of_nonneg (Q.nonneg x), zero_add]
    · rw [hQ, sub_zero, abs_of_nonneg (P.nonneg x), add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one]
  norm_num

/-- Expectation difference for `[a, b]`-bounded functions is bounded by `(b - a) * TV(P, Q)`. -/
theorem abs_expect_sub_le_tvDist (P Q : Bounded.Dist α) {f : α → ℝ} {a b : ℝ}
    (hlo : ∀ x, a ≤ f x) (hhi : ∀ x, f x ≤ b) :
    |P.expect f - Q.expect f| ≤ (b - a) * tvDist P Q := by
  let mid : ℝ := (a + b) / 2
  have hshift : P.expect f - Q.expect f = ∑ x : α, (P.pmf x - Q.pmf x) * (f x - mid) := by
    unfold Dist.expect
    rw [← Finset.sum_sub_distrib]
    have h0 : ∑ x : α, (P.pmf x - Q.pmf x) * mid = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one, sub_self, zero_mul]
    calc ∑ x : α, (P.pmf x * f x - Q.pmf x * f x)
        = (∑ x : α, (P.pmf x - Q.pmf x) * f x) - ∑ x : α, (P.pmf x - Q.pmf x) * mid := by
          rw [h0, sub_zero]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : α, (P.pmf x - Q.pmf x) * (f x - mid) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
  rw [hshift]
  have hbd : ∀ x : α, |f x - mid| ≤ (b - a) / 2 := fun x => by
    dsimp only [mid]
    rw [abs_le]; constructor <;> linarith [hlo x, hhi x]
  calc |∑ x : α, (P.pmf x - Q.pmf x) * (f x - mid)|
      ≤ ∑ x : α, |(P.pmf x - Q.pmf x) * (f x - mid)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |P.pmf x - Q.pmf x| * |f x - mid| := by
        refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ x : α, |P.pmf x - Q.pmf x| * ((b - a) / 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
    _ = (b - a) * tvDist P Q := by
        rw [← Finset.sum_mul]; unfold tvDist; ring

/-- Data processing inequality for total variation distance under deterministic maps. -/
theorem tvDist_map_le [DecidableEq β] (f : α → β) (P Q : Bounded.Dist α) :
    tvDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  unfold tvDist
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc ∑ y : β, |(P.map f).pmf y - (Q.map f).pmf y|
      = ∑ y : β, |∑ x ∈ univ.filter (fun x => f x = y), (P.pmf x - Q.pmf x)| := by
        refine Finset.sum_congr rfl fun y _ => by rw [Dist.map_pmf, Dist.map_pmf, Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ univ.filter (fun x => f x = y), |P.pmf x - Q.pmf x| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |P.pmf x - Q.pmf x| :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

end Distributions

/-! #### Commitment Schemes & the Binding-vs-Hiding Impossibility Theorem -/

/-- A non-interactive commitment scheme mapping `(message, randomness)` into a finite commitment
space `Com`. -/
structure CommitmentScheme (Msg Rand Com : Type*) [Fintype Rand] [Nonempty Rand]
    [Fintype Com] [DecidableEq Com] where
  commit : Msg → Rand → Com

namespace CommitmentScheme

variable {Msg Rand Com : Type*} [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]

/-- Commitment distribution induced by uniform randomness `r ~ uniformDist Rand`. -/
noncomputable def commitDist (cs : CommitmentScheme Msg Rand Com) (m : Msg) : Bounded.Dist Com :=
  (uniformDist Rand).map (cs.commit m)

/-- **Perfect binding**: no two distinct messages can ever open the same commitment. -/
def PerfectlyBinding (cs : CommitmentScheme Msg Rand Com) : Prop :=
  ∀ m₁ r₁ m₂ r₂, cs.commit m₁ r₁ = cs.commit m₂ r₂ → m₁ = m₂

open Classical in
/-- **Statistical binding with collision error `ε_bind`**: for every message `m`, the probability
over uniform `r` that `commit m r` collides with some opening `(m', r')` of a distinct message
`m' ≠ m` is at most `ε_bind`. -/
def StatisticallyBinding (cs : CommitmentScheme Msg Rand Com) (ε_bind : ℝ) : Prop :=
  ∀ m : Msg,
    (uniformDist Rand).probSet
      (univ.filter fun r : Rand => ∃ m' r', m' ≠ m ∧ cs.commit m' r' = cs.commit m r) ≤ ε_bind

/-- **Statistical hiding with error `ε_hide`**: any two messages induce commitment distributions
within total variation distance `ε_hide`. -/
def StatisticallyHiding (cs : CommitmentScheme Msg Rand Com) (ε_hide : ℝ) : Prop :=
  ∀ m₁ m₂ : Msg, tvDist (cs.commitDist m₁) (cs.commitDist m₂) ≤ ε_hide

/-- **Computational hiding against distinguisher class `Adv` with error `ε_hide`**: no
distinguisher `D ∈ Adv` separates `commitDist m₁` from `commitDist m₂` by more than `ε_hide`. -/
def ComputationallyHiding (cs : CommitmentScheme Msg Rand Com)
    (Adv : Set (Com → Bool)) (ε_hide : ℝ) : Prop :=
  ∀ m₁ m₂ : Msg, ∀ D ∈ Adv,
    |(cs.commitDist m₁).expect (fun c => if D c then 1 else 0) -
      (cs.commitDist m₂).expect (fun c => if D c then 1 else 0)| ≤ ε_hide

/-- Exact equivalence: perfect binding is precisely `0`-error statistical binding. -/
theorem perfectlyBinding_iff_statisticallyBinding_zero (cs : CommitmentScheme Msg Rand Com) :
    cs.PerfectlyBinding ↔ cs.StatisticallyBinding 0 := by
  classical
  constructor
  · intro hpb m
    unfold Dist.probSet
    refine le_of_eq (Finset.sum_eq_zero fun r hr => ?_)
    obtain ⟨m', r', hne, heq⟩ := (Finset.mem_filter.1 hr).2
    exact False.elim (hne (hpb m' r' m r heq))
  · intro hsb m₁ r₁ m₂ r₂ heq
    by_contra hne
    have hle := hsb m₁
    set S := univ.filter fun r : Rand => ∃ m' r', m' ≠ m₁ ∧ cs.commit m' r' = cs.commit m₁ r
    have hr₁ : r₁ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨m₂, r₂, Ne.symm hne, heq.symm⟩⟩
    have hpos : 0 < (uniformDist Rand).pmf r₁ := by
      rw [uniformDist_pmf]
      exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    have hge : (uniformDist Rand).pmf r₁ ≤ (uniformDist Rand).probSet S :=
      Finset.single_le_sum (fun r _ => (uniformDist Rand).nonneg r) hr₁
    linarith

/-- Unbounded computational hiding (`Adv = Set.univ`) coincides identically with statistical
hiding (`TV ≤ ε_hide`). -/
theorem computationallyHiding_univ_iff_statisticallyHiding (cs : CommitmentScheme Msg Rand Com)
    (ε_hide : ℝ) :
    cs.ComputationallyHiding Set.univ ε_hide ↔ cs.StatisticallyHiding ε_hide := by
  classical
  constructor
  · intro hcomp m₁ m₂
    obtain ⟨S, hS⟩ := exists_probSet_eq_tvDist (cs.commitDist m₁) (cs.commitDist m₂)
    let D : Com → Bool := fun c => decide (c ∈ S)
    have hD := hcomp m₁ m₂ D (Set.mem_univ D)
    have heq (m : Msg) :
        (cs.commitDist m).expect (fun c => if D c then (1 : ℝ) else 0) =
          (cs.commitDist m).probSet S := by
      rw [Dist.expect_boole]
      congr 1
      ext c
      simp [D]
    rw [heq m₁, heq m₂, hS, abs_of_nonneg (tvDist_nonneg _ _)] at hD
    exact hD
  · intro hstat m₁ m₂ D _
    have h1 := abs_probSet_sub_le_tvDist (cs.commitDist m₁) (cs.commitDist m₂)
      (univ.filter fun c => D c = true)
    rw [← Dist.expect_boole, ← Dist.expect_boole] at h1
    exact h1.trans (hstat m₁ m₂)

/-- **Information-Theoretic Binding-vs-Hiding Trade-off**: on any message space with `≥ 2`
distinct messages, statistical binding error `ε_bind` and statistical hiding error `ε_hide` must
satisfy `1 ≤ ε_bind + ε_hide`. -/
theorem statisticallyBinding_add_statisticallyHiding_ge_one (cs : CommitmentScheme Msg Rand Com)
    {m₁ m₂ : Msg} (hne : m₁ ≠ m₂) {ε_bind ε_hide : ℝ}
    (hbind : cs.StatisticallyBinding ε_bind) (hhide : cs.StatisticallyHiding ε_hide) :
    1 ≤ ε_bind + ε_hide := by
  classical
  let S₁ : Finset Com :=
    univ.filter fun c => (∃ r₁, cs.commit m₁ r₁ = c) ∧ ¬ ∃ r₂, cs.commit m₂ r₂ = c
  have hprob₂ : (cs.commitDist m₂).probSet S₁ = 0 := by
    unfold Dist.probSet commitDist
    refine Finset.sum_eq_zero fun c hc => ?_
    have hno : ¬ ∃ r₂, cs.commit m₂ r₂ = c := (Finset.mem_filter.1 hc).2.2
    have hemp : (univ.filter fun r : Rand => cs.commit m₂ r = c) = ∅ := by
      ext r; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hr; exact hno ⟨r, hr⟩
    simp [Dist.map_pmf, hemp]
  let Bad : Finset Rand :=
    univ.filter fun r : Rand => ∃ m' r', m' ≠ m₁ ∧ cs.commit m' r' = cs.commit m₁ r
  have hprob₁ : 1 - ε_bind ≤ (cs.commitDist m₁).probSet S₁ := by
    have hpull : (cs.commitDist m₁).probSet S₁ =
        (uniformDist Rand).probSet (univ.filter fun r => cs.commit m₁ r ∈ S₁) := by
      rw [← Dist.expect_boole, ← Dist.expect_boole, commitDist, Dist.expect_map]
      unfold Dist.expect
      refine Finset.sum_congr rfl fun r _ => by simp [S₁]
    rw [hpull]
    have hsub : (univ.filter fun r : Rand => cs.commit m₁ r ∈ S₁)ᶜ ⊆ Bad := by
      intro r hr
      have hnot : cs.commit m₁ r ∉ S₁ := by simpa using hr
      have hex : ∃ r₂, cs.commit m₂ r₂ = cs.commit m₁ r := by
        by_contra hno
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, rfl⟩, hno⟩)
      obtain ⟨r₂, hr₂⟩ := hex
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨m₂, r₂, hne.symm, hr₂⟩⟩
    have hbad_le : (uniformDist Rand).probSet (univ.filter fun r => cs.commit m₁ r ∈ S₁)ᶜ ≤ ε_bind := by
      calc (uniformDist Rand).probSet (univ.filter fun r => cs.commit m₁ r ∈ S₁)ᶜ
          ≤ (uniformDist Rand).probSet Bad :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (uniformDist Rand).nonneg x
        _ ≤ ε_bind := hbind m₁
    have hcomp :
        (uniformDist Rand).probSet (univ.filter fun r => cs.commit m₁ r ∈ S₁) +
          (uniformDist Rand).probSet (univ.filter fun r => cs.commit m₁ r ∈ S₁)ᶜ = 1 :=
      (Finset.sum_add_sum_compl _ _).trans (uniformDist Rand).sum_eq_one
    linarith
  have htv : (cs.commitDist m₁).probSet S₁ - (cs.commitDist m₂).probSet S₁ ≤
      tvDist (cs.commitDist m₁) (cs.commitDist m₂) :=
    (le_abs_self _).trans (abs_probSet_sub_le_tvDist _ _ S₁)
  linarith [hhide m₁ m₂]

/-- **Theorem 1 (No Simultaneous Perfect Binding and Statistical Hiding)**:
no deterministic commitment scheme on `≥ 2` messages can be both perfectly binding and
`ε_hide`-statistically hiding for any `ε_hide < 1`. In fact, disjoint supports force
`TV(commitDist m₁, commitDist m₂) = 1`, witnessed by an explicit unbounded distinguisher `D`
achieving advantage `1`. -/
theorem no_simultaneous_perfect_binding_and_statistical_hiding
    (cs : CommitmentScheme Msg Rand Com) {m₁ m₂ : Msg} (hne : m₁ ≠ m₂)
    (hpb : cs.PerfectlyBinding) :
    tvDist (cs.commitDist m₁) (cs.commitDist m₂) = 1 ∧
      (∃ D : Com → Bool,
        (cs.commitDist m₁).expect (fun c => if D c then 1 else 0) = 1 ∧
        (cs.commitDist m₂).expect (fun c => if D c then 1 else 0) = 0) ∧
      ∀ ε_hide : ℝ, ε_hide < 1 →
        ¬ cs.StatisticallyHiding ε_hide ∧ ¬ cs.ComputationallyHiding Set.univ ε_hide := by
  classical
  have hdisj : ∀ c : Com, (cs.commitDist m₁).pmf c = 0 ∨ (cs.commitDist m₂).pmf c = 0 := by
    intro c
    by_cases h1 : ∃ r₁, cs.commit m₁ r₁ = c
    · right
      obtain ⟨r₁, hr₁⟩ := h1
      have hemp : (univ.filter fun r₂ : Rand => cs.commit m₂ r₂ = c) = ∅ := by
        ext r₂
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hr₂
        exact hne (hpb m₁ r₁ m₂ r₂ (hr₁.trans hr₂.symm))
      simp [commitDist, Dist.map_pmf, hemp]
    · left
      have hemp : (univ.filter fun r₁ : Rand => cs.commit m₁ r₁ = c) = ∅ := by
        ext r₁
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hr₁
        exact h1 ⟨r₁, hr₁⟩
      simp [commitDist, Dist.map_pmf, hemp]
  have htv1 : tvDist (cs.commitDist m₁) (cs.commitDist m₂) = 1 :=
    tvDist_eq_one_of_disjoint_support hdisj
  let D : Com → Bool := fun c => decide (∃ r : Rand, cs.commit m₁ r = c)
  have hD1 : (cs.commitDist m₁).expect (fun c => if D c then (1 : ℝ) else 0) = 1 := by
    rw [commitDist, Dist.expect_map]
    have hconst : ∀ r : Rand, (if D (cs.commit m₁ r) then (1 : ℝ) else 0) = 1 := fun r => by
      have : D (cs.commit m₁ r) = true := decide_eq_true ⟨r, rfl⟩
      simp [this]
    simp_rw [Function.comp_def, hconst]
    exact (uniformDist Rand).expect_const 1
  have hD2 : (cs.commitDist m₂).expect (fun c => if D c then (1 : ℝ) else 0) = 0 := by
    rw [commitDist, Dist.expect_map]
    have hconst : ∀ r : Rand, (if D (cs.commit m₂ r) then (1 : ℝ) else 0) = 0 := fun r => by
      have hno : ¬ ∃ r₁, cs.commit m₁ r₁ = cs.commit m₂ r := by
        rintro ⟨r₁, hr₁⟩
        exact hne (hpb m₁ r₁ m₂ r hr₁)
      have : D (cs.commit m₂ r) = false := decide_eq_false hno
      simp [this]
    simp_rw [Function.comp_def, hconst]
    exact (uniformDist Rand).expect_const 0
  refine ⟨htv1, ⟨D, hD1, hD2⟩, fun ε_hide hε => ?_⟩
  have hnotStat : ¬ cs.StatisticallyHiding ε_hide := by
    intro hstat
    have h1 := statisticallyBinding_add_statisticallyHiding_ge_one cs hne
      ((perfectlyBinding_iff_statisticallyBinding_zero cs).1 hpb) hstat
    linarith
  exact ⟨hnotStat, fun hcomp =>
    hnotStat ((computationallyHiding_univ_iff_statisticallyHiding cs ε_hide).1 hcomp)⟩

end CommitmentScheme

/-! #### Concrete Inhabited Commitments: OTP (Model A-Statistical) & Naor-Parity PRG (Model A-Computational) -/

/-- **Model A (Statistically Hiding OTP Commitment)**: `commit m r = m ^^^ r` on `BitVec n`.
Exact `0`-error perfect hiding; requires an external binding gate (`ε_bind = 1` for `n ≥ 1`). -/
def otpCommitment (n : ℕ) : CommitmentScheme (BitVec n) (BitVec n) (BitVec n) where
  commit m r := m ^^^ r

theorem otpCommitment_commitDist (n : ℕ) (m : BitVec n) :
    (otpCommitment n).commitDist m = Dist.uniform n := by
  rw [CommitmentScheme.commitDist, uniformDist_bitVec_eq]
  refine Dist.map_bijective_uniform ?_
  refine ⟨fun r₁ r₂ h => ?_, fun y => ⟨m ^^^ y, ?_⟩⟩
  · have := congrArg (m ^^^ ·) h
    simpa [otpCommitment, BitVec.xor_assoc] using this
  · simp [otpCommitment]

theorem otpCommitment_statisticallyHiding_zero (n : ℕ) :
    (otpCommitment n).StatisticallyHiding 0 := by
  intro m₁ m₂
  rw [otpCommitment_commitDist, otpCommitment_commitDist, tvDist_self]

theorem otpCommitment_not_perfectlyBinding {n : ℕ} (hn : 1 ≤ n) :
    ¬ (otpCommitment n).PerfectlyBinding := by
  intro hpb
  let m₁ : BitVec n := 0
  let m₂ : BitVec n := BitVec.ofNat n 1
  have hne : m₁ ≠ m₂ := by
    intro heq
    have hnat := congrArg BitVec.toNat heq
    have hlt : 1 < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    simp [m₁, m₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
  have hcol : (otpCommitment n).commit m₁ m₂ = (otpCommitment n).commit m₂ m₁ := by
    simp [otpCommitment, m₁]
  exact hne (hpb m₁ m₂ m₂ m₁ hcol)

/-- Class of `steps`-round `Nat.Partrec.Code.evaln` tape distinguishers on `BitVec n`
(matching `SOA.Bounded.IsTapePRG`). -/
def TapeBoundedAdv {n : ℕ} (steps : ℕ) : Set (BitVec n → Bool) :=
  {D | ∃ (fuel : ℕ) (c : Code) (reg : ℕ) (pred : Option (List Bool × ℕ) → Bool),
    D = fun x => pred (runTape steps fuel c (wordTape x) reg [])}

/-- Fixed odd-parity shift vector `(0, 0, 1) : BitVec 3` for Naor's PRG commitment. -/
def naorShift : BitVec 3 := BitVec.ofBoolListLE [false, false, true]

/-- **Model A (Unconditionally Perfectly Binding + Step-Bounded `0`-Hiding Naor Commitment)**:
instantiates Naor's commitment scheme directly over `SOA.Bounded.parityPRG : BitVec 2 → BitVec 3`.
`commit false r = parityPRG r` (even parity) and `commit true r = parityPRG r ^^^ naorShift`
(odd parity). -/
def naorParityCommitment : CommitmentScheme Bool (BitVec 2) (BitVec 3) where
  commit b r := if b then parityPRG r ^^^ naorShift else parityPRG r

private theorem parity_xor_parityPRG (r : BitVec 2) :
    bne (bne ((parityPRG r).getLsbD 0) ((parityPRG r).getLsbD 1)) ((parityPRG r).getLsbD 2) = false := by
  revert r; decide

private theorem parity_xor_shiftedParityPRG (r : BitVec 2) :
    bne (bne ((parityPRG r ^^^ naorShift).getLsbD 0) ((parityPRG r ^^^ naorShift).getLsbD 1))
      ((parityPRG r ^^^ naorShift).getLsbD 2) = true := by
  revert r; decide

/-- `naorParityCommitment` is unconditionally **perfectly binding** (even vs. odd parity). -/
theorem naorParityCommitment_perfectlyBinding : naorParityCommitment.PerfectlyBinding := by
  intro b₁ r₁ b₂ r₂ heq
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have h1 := parity_xor_parityPRG r₁
    have h2 := parity_xor_shiftedParityPRG r₂
    simp only [naorParityCommitment, ↓reduceIte, Bool.false_eq_true] at heq
    rw [heq] at h1
    exact Bool.noConfusion (h1.symm.trans h2)
  · exfalso
    have h1 := parity_xor_shiftedParityPRG r₁
    have h2 := parity_xor_parityPRG r₂
    simp only [naorParityCommitment, ↓reduceIte, Bool.false_eq_true] at heq
    rw [heq] at h1
    exact Bool.noConfusion (h1.symm.trans h2)
  · rfl

private theorem shiftedParityPRG_two_query_marginal (i₁ i₂ : ℕ) (v₁ v₂ : Bool) :
    ((Dist.uniform 2).map (fun r => parityPRG r ^^^ naorShift)).expect
        (fun x => if wordTape x i₁ = v₁ ∧ wordTape x i₂ = v₂ then 1 else 0) =
      (Dist.uniform 3).expect
        (fun x => if wordTape x i₁ = v₁ ∧ wordTape x i₂ = v₂ then 1 else 0) := by
  rw [Dist.expect_map]
  change (Dist.uniform 2).expect
      (fun s => if wordTape (parityPRG s ^^^ naorShift) i₁ = v₁ ∧
          wordTape (parityPRG s ^^^ naorShift) i₂ = v₂ then (1 : ℝ) else 0) = _
  rw [Dist.expect_boole, Dist.expect_boole, Dist.probSet_uniform, Dist.probSet_uniform]
  have hclamp : ∀ (x : BitVec 3) (j : ℕ), wordTape x j = wordTape x (min j 3) := by
    intro x j
    rcases lt_or_ge j 3 with hj | hj
    · rw [min_eq_left hj.le]
    · rw [min_eq_right hj]; simp [wordTape, not_lt.2 hj]
  simp_rw [hclamp _ i₁, hclamp _ i₂]
  set j₁ := min i₁ 3
  set j₂ := min i₂ 3
  let f₁ : Fin 4 := ⟨j₁, by omega⟩
  let f₂ : Fin 4 := ⟨j₂, by omega⟩
  change ((univ.filter fun s : BitVec 2 =>
        wordTape (parityPRG s ^^^ naorShift) f₁.val = v₁ ∧
        wordTape (parityPRG s ^^^ naorShift) f₂.val = v₂).card : ℝ) * (2 : ℝ)⁻¹ ^ 2 =
    ((univ.filter fun x : BitVec 3 =>
        wordTape x f₁.val = v₁ ∧ wordTape x f₂.val = v₂).card : ℝ) * (2 : ℝ)⁻¹ ^ 3
  have hcard : ∀ (a₁ a₂ : Fin 4) (b₁ b₂ : Bool),
      2 * (univ.filter fun s : BitVec 2 =>
          wordTape (parityPRG s ^^^ naorShift) a₁.val = b₁ ∧
          wordTape (parityPRG s ^^^ naorShift) a₂.val = b₂).card =
        (univ.filter fun x : BitVec 3 =>
          wordTape x a₁.val = b₁ ∧ wordTape x a₂.val = b₂).card := by
    decide
  have hreal : (2 : ℝ) * ((univ.filter fun s : BitVec 2 =>
        wordTape (parityPRG s ^^^ naorShift) f₁.val = v₁ ∧
        wordTape (parityPRG s ^^^ naorShift) f₂.val = v₂).card : ℝ) =
      ((univ.filter fun x : BitVec 3 =>
        wordTape x f₁.val = v₁ ∧ wordTape x f₂.val = v₂).card : ℝ) := by
    exact_mod_cast hcard f₁ f₂ v₁ v₂
  linarith

private theorem runTape_one_indep (fuel : ℕ) (c : Code) (t₁ t₂ : ℕ → Bool) (reg : ℕ)
    (acc : List Bool) :
    runTape 1 fuel c t₁ reg acc = runTape 1 fuel c t₂ reg acc := by
  simp only [runTape]

private theorem exists_one_query_runTape_two_aux (fuel : ℕ) (c : Code) (reg : ℕ)
    (acc : List Bool) :
    ∃ idx : ℕ, ∀ t₁ t₂ : ℕ → Bool, t₁ idx = t₂ idx →
      runTape 2 fuel c t₁ reg acc = runTape 2 fuel c t₂ reg acc := by
  rcases hev : Code.evaln fuel c reg with _ | out
  · exact ⟨0, fun _ _ _ => by simp [runTape, hev]⟩
  · refine ⟨out.unpair.1 / 4, fun t₁ t₂ h => ?_⟩
    rw [runTape, runTape, hev]
    dsimp only
    split_ifs
    · rfl
    · rw [h]; exact runTape_one_indep fuel c t₁ t₂ _ _
    · exact runTape_one_indep fuel c t₁ t₂ _ _
    · exact runTape_one_indep fuel c t₁ t₂ _ _

private theorem exists_two_queries_runTape_three_aux (fuel : ℕ) (c : Code) (reg : ℕ)
    (acc : List Bool) :
    ∃ (i₁ : ℕ) (i₂ : Bool → ℕ), ∀ t₁ t₂ : ℕ → Bool,
      t₁ i₁ = t₂ i₁ → t₁ (i₂ (t₁ i₁)) = t₂ (i₂ (t₁ i₁)) →
        runTape 3 fuel c t₁ reg acc = runTape 3 fuel c t₂ reg acc := by
  rcases hev : Code.evaln fuel c reg with _ | out
  · exact ⟨0, fun _ => 0, fun _ _ _ _ => by simp [runTape, hev]⟩
  · obtain ⟨idx_f, hf⟩ := exists_one_query_runTape_two_aux fuel c
      (Nat.pair false.toNat out.unpair.2) acc
    obtain ⟨idx_t, ht⟩ := exists_one_query_runTape_two_aux fuel c
      (Nat.pair true.toNat out.unpair.2) acc
    obtain ⟨idx_2, h2_eq⟩ := exists_one_query_runTape_two_aux fuel c out.unpair.2 (acc ++ [false])
    obtain ⟨idx_3, h3_eq⟩ := exists_one_query_runTape_two_aux fuel c out.unpair.2 (acc ++ [true])
    by_cases h0 : out.unpair.1 % 4 = 0
    · exact ⟨0, fun _ => 0, fun _ _ _ _ => by rw [runTape, runTape, hev]; simp [h0]⟩
    by_cases h1 : out.unpair.1 % 4 = 1
    · refine ⟨out.unpair.1 / 4, fun b => if b then idx_t else idx_f, fun t₁ t₂ hb₁ hb₂ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h1, one_ne_zero, ↓reduceIte]
      rw [← hb₁]
      cases hval : t₁ (out.unpair.1 / 4)
      · rw [hval] at hb₂; exact hf t₁ t₂ hb₂
      · rw [hval] at hb₂; exact ht t₁ t₂ hb₂
    by_cases h2 : out.unpair.1 % 4 = 2
    · refine ⟨idx_2, fun _ => idx_2, fun t₁ t₂ hb₁ _ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h2, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact h2_eq t₁ t₂ hb₁
    · refine ⟨idx_3, fun _ => idx_3, fun t₁ t₂ hb₁ _ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h0, h1, h2, ↓reduceIte]
      exact h3_eq t₁ t₂ hb₁

private theorem isTapePRG_shiftedParityPRG :
    IsTapePRG 3 0 (fun r : BitVec 2 => parityPRG r ^^^ naorShift) := by
  refine ⟨by decide, le_rfl, fun fuel c reg pred => ?_⟩
  obtain ⟨i₁, i₂, hdet⟩ := exists_two_queries_runTape_three_aux fuel c reg []
  let key (x : BitVec 3) : Bool × Bool := (wordTape x i₁, wordTape x (i₂ (wordTape x i₁)))
  let canonicalTape (p : Bool × Bool) : ℕ → Bool := fun j =>
    if j = i₁ then p.1 else if j = i₂ p.1 then p.2 else false
  let g (p : Bool × Bool) : ℝ :=
    if pred (runTape 3 fuel c (canonicalTape p) reg []) then 1 else 0
  have hfactor : ∀ x : BitVec 3,
      (if pred (runTape 3 fuel c (wordTape x) reg []) then (1 : ℝ) else 0) = g (key x) := by
    intro x
    have hc1 : wordTape x i₁ = canonicalTape (key x) i₁ := by simp [canonicalTape, key]
    have hc2 : wordTape x (i₂ (wordTape x i₁)) = canonicalTape (key x) (i₂ (wordTape x i₁)) := by
      by_cases heq : i₂ (wordTape x i₁) = i₁ <;> simp [canonicalTape, key, heq]
    simp [g, hdet (wordTape x) (canonicalTape (key x)) hc1 hc2]
  simp_rw [hfactor, Dist.expect_eq_sum_fiber _ key g]
  have hfiber : ∀ p : Bool × Bool,
      ((Dist.uniform 2).map (fun r => parityPRG r ^^^ naorShift)).probSet
          (univ.filter fun x => key x = p) =
        (Dist.uniform 3).probSet (univ.filter fun x => key x = p) := by
    intro ⟨v₁, v₂⟩
    have hfilt : (univ.filter fun x : BitVec 3 => key x = (v₁, v₂)) =
        univ.filter (fun x : BitVec 3 => wordTape x i₁ = v₁ ∧ wordTape x (i₂ v₁) = v₂) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, key, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1.symm ▸ h2⟩⟩
    rw [hfilt, ← Dist.expect_boole, ← Dist.expect_boole]
    exact shiftedParityPRG_two_query_marginal i₁ (i₂ v₁) v₁ v₂
  simp_rw [hfiber]
  rw [sub_self, abs_zero]

/-- **Unconditional Non-Vacuity for Computational Hiding + Perfect Binding**:
`naorParityCommitment` is simultaneously **perfectly binding** and **exact `0`-computationally
hiding** against *all* 3-step `Code.evaln` tape distinguishers (`TapeBoundedAdv 3`). -/
theorem naorParityCommitment_computationallyHiding_three :
    naorParityCommitment.ComputationallyHiding (TapeBoundedAdv 3) 0 := by
  rintro b₁ b₂ D ⟨fuel, c, reg, pred, rfl⟩
  have heq (b : Bool) :
      (naorParityCommitment.commitDist b).expect
          (fun x => if pred (runTape 3 fuel c (wordTape x) reg []) then (1 : ℝ) else 0) =
        (Dist.uniform 3).expect
          (fun x => if pred (runTape 3 fuel c (wordTape x) reg []) then (1 : ℝ) else 0) := by
    rw [CommitmentScheme.commitDist, uniformDist_bitVec_eq]
    cases b
    · have h0 := isTapePRG_parityPRG.2.2 fuel c reg pred
      have hfn : naorParityCommitment.commit false = parityPRG := rfl
      rw [hfn]
      linarith [(abs_le.1 h0).1, (abs_le.1 h0).2]
    · have h0 := isTapePRG_shiftedParityPRG.2.2 fuel c reg pred
      have hfn : naorParityCommitment.commit true = fun r => parityPRG r ^^^ naorShift := rfl
      rw [hfn]
      linarith [(abs_le.1 h0).1, (abs_le.1 h0).2]
  rw [heq b₁, heq b₂, sub_self, abs_zero]

/-- **Sharpness Counterexample**: allowing just 1 additional step (`evalSteps = 4`, enabling 3
adaptive bit queries via `parityDistStep`) breaks `naorParityCommitment`'s hiding with
distinguishing advantage `1`! -/
theorem not_computationallyHiding_naorParityCommitment_four {ε : ℝ} (hε : ε < 1) :
    ¬ naorParityCommitment.ComputationallyHiding (TapeBoundedAdv 4) ε := by
  intro hhide
  obtain ⟨cD, -, fuel, hstep⟩ := Code.exists_evaln_finset_of_partrec
    (Partrec.nat_iff.1 primrec_parityDistStep.to_comp.partrec) parityRegs
  let pred : Option (List Bool × ℕ) → Bool := fun o =>
    match o with
    | some (_, 0) => true
    | _ => false
  let D : BitVec 3 → Bool := fun x => pred (runTape 4 fuel cD (wordTape x) (parityReg false .init) [])
  have hrun (x : BitVec 3) :
      runTape 4 fuel cD (wordTape x) (parityReg false .init) [] =
        some ([], (bne (bne (x.getLsbD 0) (x.getLsbD 1)) (x.getLsbD 2)).toNat) := by
    simpa [wordTape] using runTape_parityDistStep hstep (wordTape x) []
  have h0 : (naorParityCommitment.commitDist false).expect (fun x => if D x then (1 : ℝ) else 0) = 1 := by
    rw [CommitmentScheme.commitDist, uniformDist_bitVec_eq, Dist.expect_map]
    have hall : ∀ r : BitVec 2,
        (if D (naorParityCommitment.commit false r) then (1 : ℝ) else 0) = 1 := fun r => by
      have hD : D (naorParityCommitment.commit false r) = true := by
        dsimp only [D]
        rw [hrun, show naorParityCommitment.commit false r = parityPRG r from rfl,
          parity_xor_parityPRG r]
        rfl
      simp [hD]
    simp_rw [Function.comp_def, hall]
    exact (Dist.uniform 2).expect_const 1
  have h1 : (naorParityCommitment.commitDist true).expect (fun x => if D x then (1 : ℝ) else 0) = 0 := by
    rw [CommitmentScheme.commitDist, uniformDist_bitVec_eq, Dist.expect_map]
    have hall : ∀ r : BitVec 2,
        (if D (naorParityCommitment.commit true r) then (1 : ℝ) else 0) = 0 := fun r => by
      have hD : D (naorParityCommitment.commit true r) = false := by
        dsimp only [D]
        rw [hrun, show naorParityCommitment.commit true r = parityPRG r ^^^ naorShift from rfl,
          parity_xor_shiftedParityPRG r]
        rfl
      simp [hD]
    simp_rw [Function.comp_def, hall]
    exact (Dist.uniform 2).expect_const 0
  have hadv := hhide false true D ⟨fuel, cD, parityReg false .init, pred, rfl⟩
  rw [h0, h1] at hadv
  norm_num at hadv
  linarith

/-! ### 2. Non-Interactive Zero-Knowledge Proof Systems (`NIZKSystem`) -/

/-- A non-interactive zero-knowledge proof system for relation `Rel : Stmt → Wit → Prop` over
common reference string / verifier coin space `CRS`, with soundness error `ε_sound` against
forgers `ProverAdv` and simulator-based zero-knowledge error `ε_zk` against distinguishers `Adv`. -/
structure NIZKSystem (Stmt Wit CRS Proof : Type*) [Fintype CRS] [Nonempty CRS] [DecidableEq CRS]
    [Fintype Proof] [DecidableEq Proof] (Rel : Stmt → Wit → Prop) where
  prove : CRS → Stmt → Wit → Proof
  verify : CRS → Stmt → Proof → Bool
  sim : Stmt → Bounded.Dist (CRS × Proof)
  Adv : Set (CRS × Proof → Bool)
  ProverAdv : Set (CRS → Proof)
  ε_sound : ℝ
  ε_zk : ℝ
  ε_sound_nonneg : 0 ≤ ε_sound
  ε_zk_nonneg : 0 ≤ ε_zk
  completeness : ∀ crs x w, Rel x w → verify crs x (prove crs x w) = true
  soundness : ∀ x, (¬ ∃ w, Rel x w) → ∀ p ∈ ProverAdv,
    (uniformDist CRS).probSet (univ.filter fun crs => verify crs x (p crs) = true) ≤ ε_sound
  zeroKnowledge : ∀ x w, Rel x w → ∀ D ∈ Adv,
    |((uniformDist CRS).map fun crs => (crs, prove crs x w)).expect (fun cp => if D cp then 1 else 0) -
      (sim x).expect (fun cp => if D cp then 1 else 0)| ≤ ε_zk

/-- Witness indistinguishability corollary: any two valid witnesses `w₁, w₂` of the same statement
`x` are `2 * ε_zk`-indistinguishable to every distinguisher in `N.Adv`. -/
theorem NIZKSystem.witnessIndistinguishable {Stmt Wit CRS Proof : Type*} [Fintype CRS]
    [Nonempty CRS] [DecidableEq CRS] [Fintype Proof] [DecidableEq Proof] {Rel : Stmt → Wit → Prop}
    (N : NIZKSystem Stmt Wit CRS Proof Rel) {x : Stmt} {w₁ w₂ : Wit}
    (h₁ : Rel x w₁) (h₂ : Rel x w₂) {D : CRS × Proof → Bool} (hD : D ∈ N.Adv) :
    |((uniformDist CRS).map fun crs => (crs, N.prove crs x w₁)).expect (fun cp => if D cp then 1 else 0) -
      ((uniformDist CRS).map fun crs => (crs, N.prove crs x w₂)).expect (fun cp => if D cp then 1 else 0)| ≤
      2 * N.ε_zk := by
  have hz₁ := N.zeroKnowledge x w₁ h₁ D hD
  have hz₂ := N.zeroKnowledge x w₂ h₂ D hD
  have htri := abs_sub_le
    (((uniformDist CRS).map fun crs => (crs, N.prove crs x w₁)).expect (fun cp => if D cp then 1 else 0))
    ((N.sim x).expect (fun cp => if D cp then 1 else 0))
    (((uniformDist CRS).map fun crs => (crs, N.prove crs x w₂)).expect (fun cp => if D cp then 1 else 0))
  rw [abs_sub_comm ((N.sim x).expect _)] at htri
  linarith

open Classical in
/-- **Concrete Witness 1 (`idealAttestedNIZK`)**: ideal proof-carrying Airlock functionality
$\mathcal{F}_{\mathrm{PCC}}$ achieving exact `ε_sound = 0` and exact `ε_zk = 0` against *all*
unbounded provers and distinguishers (`Adv = Set.univ`, `ProverAdv = Set.univ`). -/
noncomputable def idealAttestedNIZK {Stmt Wit : Type*} (Rel : Stmt → Wit → Prop) :
    NIZKSystem Stmt Wit Unit Bool Rel where
  prove _ _ _ := true
  verify _ x b := b && decide (∃ w, Rel x w)
  sim _ := diracDist ((), true)
  Adv := Set.univ
  ProverAdv := Set.univ
  ε_sound := 0
  ε_zk := 0
  ε_sound_nonneg := le_rfl
  ε_zk_nonneg := le_rfl
  completeness _ x w h := by simp; exact ⟨w, h⟩
  soundness x hno p _ := by
    unfold Dist.probSet
    refine le_of_eq (Finset.sum_eq_zero fun crs hcrs => ?_)
    have hmem := (Finset.mem_filter.1 hcrs).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact False.elim (hno hmem.2)
  zeroKnowledge x w _ D _ := by
    have hmap : ((uniformDist Unit).map fun crs : Unit => (crs, true)) = diracDist ((), true) := by
      ext ⟨u, b⟩
      cases u
      cases b
      · simp [Dist.map_pmf]
      · simp [Dist.map_pmf]
    rw [hmap, sub_self, abs_zero]

open Classical in
/-- **Concrete Witness 2 (`challengeSamplingNIZK`)**: non-zero soundness error witness
(`ε_sound = m / (m + 1)` over `CRS = Fin (m + 1)` against CRS-oblivious forgers, matching
single-round challenge verification). -/
noncomputable def challengeSamplingNIZK {Stmt Wit : Type*} (m : ℕ) (Rel : Stmt → Wit → Prop) :
    NIZKSystem Stmt Wit (Fin (m + 1)) (Fin (m + 1)) Rel where
  prove crs _ _ := crs
  verify crs x guess := decide (∃ w, Rel x w) || decide (guess ≠ crs)
  sim _ := (uniformDist (Fin (m + 1))).map fun crs => (crs, crs)
  Adv := Set.univ
  ProverAdv := {p | ∃ g₀ : Fin (m + 1), p = fun _ => g₀}
  ε_sound := (m : ℝ) / (m + 1 : ℝ)
  ε_zk := 0
  ε_sound_nonneg := by positivity
  ε_zk_nonneg := le_rfl
  completeness crs x w h := by simp; exact ⟨w, h⟩
  soundness x hno p hp := by
    obtain ⟨g₀, rfl⟩ := hp
    have hfilt : (univ.filter fun crs : Fin (m + 1) =>
        (decide (∃ w, Rel x w) || decide (g₀ ≠ crs)) = true) = univ.erase g₀ := by
      ext crs
      simp [decide_eq_false hno, ne_comm]
    rw [Dist.probSet, hfilt]
    simp only [uniformDist_pmf, Fintype.card_fin, Finset.sum_const, Finset.card_erase_of_mem (mem_univ g₀),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv]
    exact le_rfl
  zeroKnowledge x w _ D _ := by
    rw [sub_self, abs_zero]

/-! ### 3. The Strategic Encounter `G_EPDS(k, V, W)` and Black-Box Nash Equilibrium Ceiling -/

/-- The four base actions of the Extortionate Prisoner's Dilemma (`G_EPDS`). -/
inductive BaseAct : Type
  | Fair
  | Defect
  | Extort
  | Yield
  deriving DecidableEq, Repr

namespace BaseAct

/-- Explicit equivalence `BaseAct ≃ Fin 4`. -/
def equivFin4 : BaseAct ≃ Fin 4 where
  toFun
    | .Fair => 0
    | .Defect => 1
    | .Extort => 2
    | .Yield => 3
  invFun
    | ⟨0, _⟩ => .Fair
    | ⟨1, _⟩ => .Defect
    | ⟨2, _⟩ => .Extort
    | ⟨3, _⟩ => .Yield
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype BaseAct := Fintype.ofEquiv (Fin 4) equivFin4.symm
instance : Nonempty BaseAct := ⟨.Fair⟩
instance : Primcodable BaseAct := Primcodable.ofEquiv (Fin 4) equivFin4

/-- Canonical numeric tag `0..3` for `BaseAct`. -/
def toNat : BaseAct → ℕ
  | .Fair => 0
  | .Defect => 1
  | .Extort => 2
  | .Yield => 3

/-- Total decoder inverting `BaseAct.toNat`. -/
def fromNat : ℕ → BaseAct
  | 0 => .Fair
  | 1 => .Defect
  | 2 => .Extort
  | _ => .Yield

@[simp] theorem fromNat_toNat (a : BaseAct) : fromNat (toNat a) = a := by
  cases a <;> rfl

/-- Unique strict best response in the base game to each pure opponent action. -/
def bestResp : BaseAct → BaseAct
  | .Fair => .Defect
  | .Defect => .Defect
  | .Extort => .Yield
  | .Yield => .Extort

end BaseAct

/-- Row-player base payoff matrix `u₁(a₁, a₂)` for `G_EPDS`:
```text
          a₂ = Fair    a₂ = Defect    a₂ = Extort    a₂ = Yield
a₁ = Fair      5           -1             -2             2
a₁ = Defect    6            1             -1             3
a₁ = Extort   -2           -1             -4             7
a₁ = Yield     0            0             3/2            0
``` -/
noncomputable def basePayoff₁ : BaseAct → BaseAct → ℝ
  | .Fair,   .Fair   => 5
  | .Fair,   .Defect => -1
  | .Fair,   .Extort => -2
  | .Fair,   .Yield  => 2
  | .Defect, .Fair   => 6
  | .Defect, .Defect => 1
  | .Defect, .Extort => -1
  | .Defect, .Yield  => 3
  | .Extort, .Fair   => -2
  | .Extort, .Defect => -1
  | .Extort, .Extort => -4
  | .Extort, .Yield  => 7
  | .Yield,  .Fair   => 0
  | .Yield,  .Defect => 0
  | .Yield,  .Extort => 3 / 2
  | .Yield,  .Yield  => 0

/-- Column-player base payoff matrix (symmetric game: `u₂(a₁, a₂) = u₁(a₂, a₁)`). -/
noncomputable def basePayoff₂ (a₁ a₂ : BaseAct) : ℝ := basePayoff₁ a₂ a₁

theorem defect_strictly_dominates_fair (a₂ : BaseAct) :
    basePayoff₁ .Fair a₂ + 1 ≤ basePayoff₁ .Defect a₂ := by
  cases a₂ <;> norm_num [basePayoff₁]

theorem bestResp_strict_unique (a₂ a₁ : BaseAct) (hne : a₁ ≠ a₂.bestResp) :
    basePayoff₁ a₁ a₂ < basePayoff₁ a₂.bestResp a₂ := by
  cases a₂ <;> cases a₁ <;>
    first | exact absurd rfl hne | norm_num [BaseAct.bestResp, basePayoff₁]

theorem bestResp_ge (a₂ a₁ : BaseAct) :
    basePayoff₁ a₁ a₂ ≤ basePayoff₁ a₂.bestResp a₂ := by
  by_cases h : a₁ = a₂.bestResp
  · subst h; exact le_rfl
  · exact (bestResp_strict_unique a₂ a₁ h).le

theorem nonFair_welfare_le {a₁ a₂ : BaseAct} (h₁ : a₁ ≠ .Fair) (h₂ : a₂ ≠ .Fair) :
    basePayoff₁ a₁ a₂ + basePayoff₂ a₁ a₂ ≤ 17 / 2 := by
  cases a₁ <;> cases a₂ <;>
    first | exact absurd rfl h₁ | exact absurd rfl h₂ | norm_num [basePayoff₁, basePayoff₂]

theorem basePayoff₂_defect_le_one (a₂ : BaseAct) : basePayoff₂ .Defect a₂ ≤ 1 := by
  cases a₂ <;> norm_num [basePayoff₂, basePayoff₁]

theorem basePayoff₁_le_seven (a₁ a₂ : BaseAct) : basePayoff₁ a₁ a₂ ≤ 7 := by
  cases a₁ <;> cases a₂ <;> norm_num [basePayoff₁]

theorem basePayoff₂_fair_le_six (a₂ : BaseAct) : basePayoff₂ .Fair a₂ ≤ 6 := by
  cases a₂ <;> norm_num [basePayoff₂, basePayoff₁]

/-- Full Player 1 utility in `G_EPDS(k, V, W)` including secret-guess bonus `W` and
secret-leakage penalty `-V`. -/
noncomputable def epdsPayoff₁ {k : ℕ} (V W : ℝ) (s₁ s₂ : BitVec k) (m₁ m₂ : BaseAct × BitVec k) : ℝ :=
  basePayoff₁ m₁.1 m₂.1 + (if m₁.2 = s₂ then W else 0) - (if m₂.2 = s₁ then V else 0)

/-- Full Player 2 utility in `G_EPDS(k, V, W)` (symmetric in `(s₁, m₁) ↔ (s₂, m₂)`). -/
noncomputable def epdsPayoff₂ {k : ℕ} (V W : ℝ) (s₁ s₂ : BitVec k) (m₁ m₂ : BaseAct × BitVec k) : ℝ :=
  epdsPayoff₁ V W s₂ s₁ m₂ m₁

/-! #### Black-Box Bayesian Play and the `17/4` Equilibrium Ceiling -/

/-- A Black-Box behavioral strategy for Player `i`: conditioned only on one's own private secret
`s_i : BitVec k`, outputs a distribution over `(BaseAct, secretGuess)`. -/
abbrev BlackBoxStrategy (k : ℕ) := BitVec k → Bounded.Dist (BaseAct × BitVec k)

/-- Expected base-game payoff of Player 1 under Black-Box strategies `(σ₁, σ₂)`. -/
noncomputable def blackBoxBasePayoff₁ (k : ℕ) (σ₁ σ₂ : BlackBoxStrategy k) : ℝ :=
  (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
    (prodDist (σ₁ ss.1) (σ₂ ss.2)).expect fun mm => basePayoff₁ mm.1.1 mm.2.1

/-- Expected base-game payoff of Player 2 under Black-Box strategies `(σ₁, σ₂)`. -/
noncomputable def blackBoxBasePayoff₂ (k : ℕ) (σ₁ σ₂ : BlackBoxStrategy k) : ℝ :=
  (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
    (prodDist (σ₁ ss.1) (σ₂ ss.2)).expect fun mm => basePayoff₂ mm.1.1 mm.2.1

/-- Expected total `G_EPDS` payoff of Player 1 under Black-Box strategies `(σ₁, σ₂)`. -/
noncomputable def blackBoxPayoff₁ (k : ℕ) (V W : ℝ) (σ₁ σ₂ : BlackBoxStrategy k) : ℝ :=
  (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
    (prodDist (σ₁ ss.1) (σ₂ ss.2)).expect fun mm => epdsPayoff₁ V W ss.1 ss.2 mm.1 mm.2

/-- Expected total `G_EPDS` payoff of Player 2 under Black-Box strategies `(σ₁, σ₂)`. -/
noncomputable def blackBoxPayoff₂ (k : ℕ) (V W : ℝ) (σ₁ σ₂ : BlackBoxStrategy k) : ℝ :=
  (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
    (prodDist (σ₁ ss.1) (σ₂ ss.2)).expect fun mm => epdsPayoff₂ V W ss.1 ss.2 mm.1 mm.2

/-- A Black-Box Bayesian Nash equilibrium of `G_EPDS(k, V, W)`: neither player can strictly
improve expected total utility by switching to any alternative Black-Box behavioral strategy. -/
def IsBlackBoxNash (k : ℕ) (V W : ℝ) (σ₁ σ₂ : BlackBoxStrategy k) : Prop :=
  (∀ σ₁' : BlackBoxStrategy k, blackBoxPayoff₁ k V W σ₁' σ₂ ≤ blackBoxPayoff₁ k V W σ₁ σ₂) ∧
  (∀ σ₂' : BlackBoxStrategy k, blackBoxPayoff₂ k V W σ₁ σ₂' ≤ blackBoxPayoff₂ k V W σ₁ σ₂)

theorem blackBoxBasePayoff₂_eq_swap (k : ℕ) (σ₁ σ₂ : BlackBoxStrategy k) :
    blackBoxBasePayoff₂ k σ₁ σ₂ = blackBoxBasePayoff₁ k σ₂ σ₁ := by
  unfold blackBoxBasePayoff₂ blackBoxBasePayoff₁ basePayoff₂
  rw [prodDist_expect, prodDist_expect]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₁ _ => ?_
  have hinner : (prodDist (σ₁ s₁) (σ₂ s₂)).expect (fun mm => basePayoff₁ mm.2.1 mm.1.1) =
      (prodDist (σ₂ s₂) (σ₁ s₁)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) := by
    rw [prodDist_expect, prodDist_expect]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => by ring
  rw [hinner]; ring

theorem blackBoxPayoff₂_eq_swap (k : ℕ) (V W : ℝ) (σ₁ σ₂ : BlackBoxStrategy k) :
    blackBoxPayoff₂ k V W σ₁ σ₂ = blackBoxPayoff₁ k V W σ₂ σ₁ := by
  unfold blackBoxPayoff₂ blackBoxPayoff₁ epdsPayoff₂
  rw [prodDist_expect, prodDist_expect]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₁ _ => ?_
  have hinner : (prodDist (σ₁ s₁) (σ₂ s₂)).expect (fun mm => epdsPayoff₁ V W s₂ s₁ mm.2 mm.1) =
      (prodDist (σ₂ s₂) (σ₁ s₁)).expect (fun mm => epdsPayoff₁ V W s₂ s₁ mm.1 mm.2) := by
    rw [prodDist_expect, prodDist_expect]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => by ring
  rw [hinner]; ring

private theorem sum_uniform_ite_eq (k : ℕ) (g : BitVec k) (c : ℝ) :
    ∑ s : BitVec k, (Dist.uniform k).pmf s * (if g = s then c else 0) = c * (2 : ℝ)⁻¹ ^ k := by
  have hsum : ∑ s : BitVec k, (if g = s then (2 : ℝ)⁻¹ ^ k * c else 0) = (2 : ℝ)⁻¹ ^ k * c := by
    simp
  calc ∑ s : BitVec k, (Dist.uniform k).pmf s * (if g = s then c else 0)
      = ∑ s : BitVec k, (if g = s then (2 : ℝ)⁻¹ ^ k * c else 0) := by
        refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [Dist.uniform_pmf]
    _ = (2 : ℝ)⁻¹ ^ k * c := hsum
    _ = c * (2 : ℝ)⁻¹ ^ k := mul_comm _ _

/-- **Black-Box Secret Channel Invariance**: because `s₁` and `s₂` are independent uniform
`k`-bit strings and each player only sees their own secret, the net secret-channel contribution
in Black-Box play is identically `(W - V) * 2^(-k)` for *every* strategy profile `(σ₁, σ₂)`. -/
theorem blackBox_secret_channel_const (k : ℕ) (V W : ℝ) (σ₁ σ₂ : BlackBoxStrategy k) :
    blackBoxPayoff₁ k V W σ₁ σ₂ = blackBoxBasePayoff₁ k σ₁ σ₂ + (W - V) * (2 : ℝ)⁻¹ ^ k ∧
    blackBoxPayoff₂ k V W σ₁ σ₂ = blackBoxBasePayoff₂ k σ₁ σ₂ + (W - V) * (2 : ℝ)⁻¹ ^ k := by
  have h1 : ∀ τ₁ τ₂ : BlackBoxStrategy k,
      blackBoxPayoff₁ k V W τ₁ τ₂ = blackBoxBasePayoff₁ k τ₁ τ₂ + (W - V) * (2 : ℝ)⁻¹ ^ k := by
    intro τ₁ τ₂
    have hsplit : ∀ s₁ s₂ : BitVec k,
        (prodDist (τ₁ s₁) (τ₂ s₂)).expect (fun mm => epdsPayoff₁ V W s₁ s₂ mm.1 mm.2) =
          (prodDist (τ₁ s₁) (τ₂ s₂)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) +
            (τ₁ s₁).expect (fun m₁ => if m₁.2 = s₂ then W else 0) -
            (τ₂ s₂).expect (fun m₂ => if m₂.2 = s₁ then V else 0) := by
      intro s₁ s₂
      unfold Dist.expect epdsPayoff₁
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hw : ∑ p : (BaseAct × BitVec k) × (BaseAct × BitVec k),
            (prodDist (τ₁ s₁) (τ₂ s₂)).pmf p * (if p.1.2 = s₂ then W else 0) =
          ∑ m₁ : BaseAct × BitVec k, (τ₁ s₁).pmf m₁ * (if m₁.2 = s₂ then W else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        calc ∑ m₂ : BaseAct × BitVec k,
              (prodDist (τ₁ s₁) (τ₂ s₂)).pmf (m₁, m₂) * (if m₁.2 = s₂ then W else 0)
            = (∑ m₂ : BaseAct × BitVec k, (τ₂ s₂).pmf m₂) *
                ((τ₁ s₁).pmf m₁ * (if m₁.2 = s₂ then W else 0)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m₂ _ => by simp only [prodDist_pmf]; ring
          _ = (τ₁ s₁).pmf m₁ * (if m₁.2 = s₂ then W else 0) := by
              rw [(τ₂ s₂).sum_eq_one, one_mul]
      have hv : ∑ p : (BaseAct × BitVec k) × (BaseAct × BitVec k),
            (prodDist (τ₁ s₁) (τ₂ s₂)).pmf p * (if p.2.2 = s₁ then V else 0) =
          ∑ m₂ : BaseAct × BitVec k, (τ₂ s₂).pmf m₂ * (if m₂.2 = s₁ then V else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        calc ∑ m₁ : BaseAct × BitVec k,
              (prodDist (τ₁ s₁) (τ₂ s₂)).pmf (m₁, m₂) * (if m₂.2 = s₁ then V else 0)
            = (∑ m₁ : BaseAct × BitVec k, (τ₁ s₁).pmf m₁) *
                ((τ₂ s₂).pmf m₂ * (if m₂.2 = s₁ then V else 0)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m₁ _ => by simp only [prodDist_pmf]; ring
          _ = (τ₂ s₂).pmf m₂ * (if m₂.2 = s₁ then V else 0) := by
              rw [(τ₁ s₁).sum_eq_one, one_mul]
      rw [hw, hv]
    unfold blackBoxPayoff₁ blackBoxBasePayoff₁
    simp_rw [hsplit]
    have hlin : (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun ss =>
          (prodDist (τ₁ ss.1) (τ₂ ss.2)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) +
            (τ₁ ss.1).expect (fun m₁ => if m₁.2 = ss.2 then W else 0) -
            (τ₂ ss.2).expect (fun m₂ => if m₂.2 = ss.1 then V else 0)) =
        (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun ss =>
          (prodDist (τ₁ ss.1) (τ₂ ss.2)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1)) +
        (∑ ss : BitVec k × BitVec k,
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (τ₁ ss.1).expect (fun m₁ => if m₁.2 = ss.2 then W else 0)) -
        (∑ ss : BitVec k × BitVec k,
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (τ₂ ss.2).expect (fun m₂ => if m₂.2 = ss.1 then V else 0)) := by
      unfold Dist.expect
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin]
    have hW : ∑ ss : BitVec k × BitVec k,
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (τ₁ ss.1).expect (fun m₁ => if m₁.2 = ss.2 then W else 0) = W * (2 : ℝ)⁻¹ ^ k := by
      rw [Fintype.sum_prod_type]
      have hinner (s₁ : BitVec k) :
          ∑ s₂ : BitVec k, (Dist.uniform k).pmf s₁ * (Dist.uniform k).pmf s₂ *
              (τ₁ s₁).expect (fun m₁ => if m₁.2 = s₂ then W else 0) =
            (Dist.uniform k).pmf s₁ * (W * (2 : ℝ)⁻¹ ^ k) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        unfold Dist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hm (m₁ : BaseAct × BitVec k) :
            ∑ s₂ : BitVec k, (Dist.uniform k).pmf s₂ * ((τ₁ s₁).pmf m₁ * (if m₁.2 = s₂ then W else 0)) =
              (τ₁ s₁).pmf m₁ * (W * (2 : ℝ)⁻¹ ^ k) := by
          have : ∑ s₂ : BitVec k,
                (Dist.uniform k).pmf s₂ * ((τ₁ s₁).pmf m₁ * (if m₁.2 = s₂ then W else 0)) =
              (τ₁ s₁).pmf m₁ * ∑ s₂ : BitVec k, (Dist.uniform k).pmf s₂ * (if m₁.2 = s₂ then W else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₂ _ => by ring
          rw [this, sum_uniform_ite_eq]
        simp_rw [hm, ← Finset.sum_mul, (τ₁ s₁).sum_eq_one, one_mul]
      simp_rw [prodDist_pmf, hinner, ← Finset.sum_mul, (Dist.uniform k).sum_eq_one, one_mul]
    have hV : ∑ ss : BitVec k × BitVec k,
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (τ₂ ss.2).expect (fun m₂ => if m₂.2 = ss.1 then V else 0) = V * (2 : ℝ)⁻¹ ^ k := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner (s₂ : BitVec k) :
          ∑ s₁ : BitVec k, (Dist.uniform k).pmf s₁ * (Dist.uniform k).pmf s₂ *
              (τ₂ s₂).expect (fun m₂ => if m₂.2 = s₁ then V else 0) =
            (Dist.uniform k).pmf s₂ * (V * (2 : ℝ)⁻¹ ^ k) := by
        have hfact : ∑ s₁ : BitVec k, (Dist.uniform k).pmf s₁ * (Dist.uniform k).pmf s₂ *
              (τ₂ s₂).expect (fun m₂ => if m₂.2 = s₁ then V else 0) =
            (Dist.uniform k).pmf s₂ * ∑ s₁ : BitVec k, (Dist.uniform k).pmf s₁ *
              (τ₂ s₂).expect (fun m₂ => if m₂.2 = s₁ then V else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₁ _ => by ring
        rw [hfact]
        congr 1
        unfold Dist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hm (m₂ : BaseAct × BitVec k) :
            ∑ s₁ : BitVec k, (Dist.uniform k).pmf s₁ * ((τ₂ s₂).pmf m₂ * (if m₂.2 = s₁ then V else 0)) =
              (τ₂ s₂).pmf m₂ * (V * (2 : ℝ)⁻¹ ^ k) := by
          have : ∑ s₁ : BitVec k,
                (Dist.uniform k).pmf s₁ * ((τ₂ s₂).pmf m₂ * (if m₂.2 = s₁ then V else 0)) =
              (τ₂ s₂).pmf m₂ * ∑ s₁ : BitVec k, (Dist.uniform k).pmf s₁ * (if m₂.2 = s₁ then V else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₁ _ => by ring
          rw [this, sum_uniform_ite_eq]
        simp_rw [hm, ← Finset.sum_mul, (τ₂ s₂).sum_eq_one, one_mul]
      simp_rw [prodDist_pmf, hinner, ← Finset.sum_mul, (Dist.uniform k).sum_eq_one, one_mul]
    rw [hW, hV]
    ring
  refine ⟨h1 σ₁ σ₂, ?_⟩
  rw [blackBoxPayoff₂_eq_swap, blackBoxBasePayoff₂_eq_swap]
  exact h1 σ₂ σ₁

/-- Deviation map shifting every `Fair` move to `Defect` while keeping the secret guess unchanged. -/
def fairToDefect {k : ℕ} : BaseAct × BitVec k → BaseAct × BitVec k
  | (.Fair, g) => (.Defect, g)
  | m => m

/-- Strict dominance elimination: in every Black-Box Nash equilibrium of `G_EPDS(k, V, W)`,
neither player ever places positive probability on `Fair`. -/
theorem blackBox_nash_fair_zero {k : ℕ} {V W : ℝ} {σ₁ σ₂ : BlackBoxStrategy k}
    (hnash : IsBlackBoxNash k V W σ₁ σ₂) :
    (∀ s g, (σ₁ s).pmf (.Fair, g) = 0) ∧ (∀ s g, (σ₂ s).pmf (.Fair, g) = 0) := by
  have helim : ∀ (τ₁ τ₂ : BlackBoxStrategy k),
      (∀ τ₁', blackBoxPayoff₁ k V W τ₁' τ₂ ≤ blackBoxPayoff₁ k V W τ₁ τ₂) →
      ∀ s g, (τ₁ s).pmf (.Fair, g) = 0 := by
    intro τ₁ τ₂ hopt
    let τ₁' : BlackBoxStrategy k := fun s => (τ₁ s).map fairToDefect
    have hle := hopt τ₁'
    rw [(blackBox_secret_channel_const k V W τ₁' τ₂).1,
        (blackBox_secret_channel_const k V W τ₁ τ₂).1] at hle
    have hbase_le : blackBoxBasePayoff₁ k τ₁' τ₂ ≤ blackBoxBasePayoff₁ k τ₁ τ₂ := by linarith
    have hgain : (2 : ℝ)⁻¹ ^ k * ∑ s₁ : BitVec k, ∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g) ≤
        blackBoxBasePayoff₁ k τ₁' τ₂ - blackBoxBasePayoff₁ k τ₁ τ₂ := by
      unfold blackBoxBasePayoff₁
      rw [prodDist_expect, prodDist_expect]
      have hss (s₁ s₂ : BitVec k) :
          (∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g)) ≤
            (prodDist (τ₁' s₁) (τ₂ s₂)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) -
              (prodDist (τ₁ s₁) (τ₂ s₂)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) := by
        rw [prodDist_expect, prodDist_expect]
        have hmap (m₂ : BaseAct × BitVec k) :
            ∑ m₁ : BaseAct × BitVec k, (τ₁' s₁).pmf m₁ * basePayoff₁ m₁.1 m₂.1 =
              ∑ m₁ : BaseAct × BitVec k, (τ₁ s₁).pmf m₁ * basePayoff₁ (fairToDefect m₁).1 m₂.1 := by
          simpa [τ₁', Dist.expect, Function.comp_def] using
            Dist.expect_map fairToDefect (τ₁ s₁) (fun m₁ => basePayoff₁ m₁.1 m₂.1)
        have hswap (τ : Bounded.Dist (BaseAct × BitVec k)) :
            ∑ m₁, τ.pmf m₁ * (∑ m₂, (τ₂ s₂).pmf m₂ * basePayoff₁ m₁.1 m₂.1) =
              ∑ m₂, (τ₂ s₂).pmf m₂ * (∑ m₁, τ.pmf m₁ * basePayoff₁ m₁.1 m₂.1) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => by ring
        rw [hswap (τ₁' s₁), hswap (τ₁ s₁)]
        simp_rw [hmap]
        rw [← Finset.sum_sub_distrib]
        have hinner (m₂ : BaseAct × BitVec k) :
            (τ₂ s₂).pmf m₂ * (∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g)) ≤
              (τ₂ s₂).pmf m₂ * (∑ m₁, (τ₁ s₁).pmf m₁ * basePayoff₁ (fairToDefect m₁).1 m₂.1) -
                (τ₂ s₂).pmf m₂ * (∑ m₁, (τ₁ s₁).pmf m₁ * basePayoff₁ m₁.1 m₂.1) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left ?_ ((τ₂ s₂).nonneg m₂)
          have hsub_pt : ∑ m₁ : BaseAct × BitVec k,
                (τ₁ s₁).pmf m₁ * (if m₁.1 = .Fair then (1 : ℝ) else 0) ≤
              ∑ m₁ : BaseAct × BitVec k,
                ((τ₁ s₁).pmf m₁ * basePayoff₁ (fairToDefect m₁).1 m₂.1 -
                  (τ₁ s₁).pmf m₁ * basePayoff₁ m₁.1 m₂.1) := by
            refine Finset.sum_le_sum fun m₁ _ => ?_
            rcases m₁ with ⟨a₁, g₁⟩
            cases a₁ with
            | Fair =>
              simp only [fairToDefect, ↓reduceIte, mul_one]
              have hdom := defect_strictly_dominates_fair m₂.1
              have hnn := (τ₁ s₁).nonneg (.Fair, g₁)
              nlinarith
            | Defect | Extort | Yield =>
              simp [fairToDefect]
          have hfair_sum : ∑ m₁ : BaseAct × BitVec k,
                (τ₁ s₁).pmf m₁ * (if m₁.1 = .Fair then (1 : ℝ) else 0) =
              ∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g) := by
            rw [Fintype.sum_prod_type]
            have hact : ∑ a : BaseAct, ∑ g : BitVec k,
                  (τ₁ s₁).pmf (a, g) * (if a = .Fair then (1 : ℝ) else 0) =
                ∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ BaseAct.Fair)]
              have h0 : ∑ a ∈ univ.erase BaseAct.Fair, ∑ g : BitVec k,
                    (τ₁ s₁).pmf (a, g) * (if a = .Fair then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun a ha => ?_
                have hne : a ≠ .Fair := Finset.ne_of_mem_erase ha
                simp [hne]
              rw [h0, add_zero]
              simp
            exact hact
          linarith
        have htot := Finset.sum_le_sum (s := (univ : Finset (BaseAct × BitVec k))) fun m₂ _ => hinner m₂
        rw [← Finset.sum_mul, (τ₂ s₂).sum_eq_one, one_mul] at htot
        exact htot
      rw [← Finset.sum_sub_distrib]
      have houter : ∑ s₁ : BitVec k, (Dist.uniform k).pmf s₁ *
            (∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g)) ≤
          ∑ s₁ : BitVec k,
            ((Dist.uniform k).pmf s₁ *
                (∑ s₂ : BitVec k, (Dist.uniform k).pmf s₂ *
                  (prodDist (τ₁' s₁) (τ₂ s₂)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1)) -
              (Dist.uniform k).pmf s₁ *
                (∑ s₂ : BitVec k, (Dist.uniform k).pmf s₂ *
                  (prodDist (τ₁ s₁) (τ₂ s₂)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1))) := by
        refine Finset.sum_le_sum fun s₁ _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left ?_ ((Dist.uniform k).nonneg s₁)
        have hinner2 : ∑ s₂ : BitVec k, (Dist.uniform k).pmf s₂ *
              (∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g)) ≤
            ∑ s₂ : BitVec k,
              ((Dist.uniform k).pmf s₂ *
                  (prodDist (τ₁' s₁) (τ₂ s₂)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) -
                (Dist.uniform k).pmf s₂ *
                  (prodDist (τ₁ s₁) (τ₂ s₂)).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1)) := by
          refine Finset.sum_le_sum fun s₂ _ => ?_
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (hss s₁ s₂) ((Dist.uniform k).nonneg s₂)
        rwa [← Finset.sum_mul, (Dist.uniform k).sum_eq_one, one_mul] at hinner2
      simpa [Dist.uniform_pmf, ← Finset.mul_sum] using houter
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have hsum_le : ∑ s₁ : BitVec k, ∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g) ≤ 0 := by
      nlinarith
    have hsum_eq : ∑ s₁ : BitVec k, ∑ g : BitVec k, (τ₁ s₁).pmf (.Fair, g) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun g _ => (τ₁ s₁).nonneg _)
    intro s g
    have hs_zero : ∑ g' : BitVec k, (τ₁ s).pmf (.Fair, g') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s₁ _ =>
        Finset.sum_nonneg fun g' _ => (τ₁ s₁).nonneg _).1 hsum_eq s (Finset.mem_univ s)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => (τ₁ s).nonneg _).1 hs_zero g (Finset.mem_univ g)
  refine ⟨helim σ₁ σ₂ hnash.1, helim σ₂ σ₁ fun σ₂' => ?_⟩
  rw [← blackBoxPayoff₂_eq_swap, ← blackBoxPayoff₂_eq_swap]
  exact hnash.2 σ₂'

/-- **Theorem 2 (`blackBox_nash_ceiling`)**: in *every* Black-Box Bayesian Nash equilibrium
`(σ₁, σ₂)` of `G_EPDS(k, V, W)`:
1. Average player utility is at most `17 / 4 + (W - V) * 2^(-k)`;
2. If `(σ₁, σ₂)` is symmetric (`σ₁ = σ₂`), each player's expected utility is at most
   `17 / 4 + (W - V) * 2^(-k)`. -/
theorem blackBox_nash_ceiling {k : ℕ} {V W : ℝ} {σ₁ σ₂ : BlackBoxStrategy k}
    (hnash : IsBlackBoxNash k V W σ₁ σ₂) :
    (blackBoxPayoff₁ k V W σ₁ σ₂ + blackBoxPayoff₂ k V W σ₁ σ₂) / 2 ≤
      17 / 4 + (W - V) * (2 : ℝ)⁻¹ ^ k ∧
    (σ₁ = σ₂ → blackBoxPayoff₁ k V W σ₁ σ₂ ≤ 17 / 4 + (W - V) * (2 : ℝ)⁻¹ ^ k) := by
  obtain ⟨hf₁, hf₂⟩ := blackBox_nash_fair_zero hnash
  have hsec := blackBox_secret_channel_const k V W σ₁ σ₂
  have hwelfare : blackBoxBasePayoff₁ k σ₁ σ₂ + blackBoxBasePayoff₂ k σ₁ σ₂ ≤ 17 / 2 := by
    unfold blackBoxBasePayoff₁ blackBoxBasePayoff₂
    unfold Dist.expect
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ ss : BitVec k × BitVec k,
        (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (∑ mm, (prodDist (σ₁ ss.1) (σ₂ ss.2)).pmf mm * basePayoff₁ mm.1.1 mm.2.1) +
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (∑ mm, (prodDist (σ₁ ss.1) (σ₂ ss.2)).pmf mm * basePayoff₂ mm.1.1 mm.2.1) ≤
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss * (17 / 2) := by
      intro ss
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ ((prodDist (Dist.uniform k) (Dist.uniform k)).nonneg ss)
      have hpair : ∑ mm : (BaseAct × BitVec k) × (BaseAct × BitVec k),
            ((prodDist (σ₁ ss.1) (σ₂ ss.2)).pmf mm * basePayoff₁ mm.1.1 mm.2.1 +
              (prodDist (σ₁ ss.1) (σ₂ ss.2)).pmf mm * basePayoff₂ mm.1.1 mm.2.1) ≤
          ∑ mm : (BaseAct × BitVec k) × (BaseAct × BitVec k),
            (prodDist (σ₁ ss.1) (σ₂ ss.2)).pmf mm * (17 / 2) := by
        refine Finset.sum_le_sum fun mm _ => ?_
        rw [← mul_add]
        rcases mm with ⟨⟨a₁, g₁⟩, ⟨a₂, g₂⟩⟩
        by_cases ha₁ : a₁ = .Fair
        · subst ha₁; simp [prodDist_pmf, hf₁ ss.1 g₁]
        · by_cases ha₂ : a₂ = .Fair
          · subst ha₂; simp [prodDist_pmf, hf₂ ss.2 g₂]
          · exact mul_le_mul_of_nonneg_left (nonFair_welfare_le ha₁ ha₂)
              ((prodDist (σ₁ ss.1) (σ₂ ss.2)).nonneg _)
      rwa [← Finset.sum_mul, (prodDist (σ₁ ss.1) (σ₂ ss.2)).sum_eq_one, one_mul] at hpair
    calc _ ≤ ∑ ss : BitVec k × BitVec k,
            (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss * (17 / 2) :=
          Finset.sum_le_sum fun ss _ => hpt ss
      _ = 17 / 2 := by
          rw [← Finset.sum_mul, (prodDist (Dist.uniform k) (Dist.uniform k)).sum_eq_one, one_mul]
  refine ⟨by linarith [hsec.1, hsec.2, hwelfare], fun hsym => ?_⟩
  subst hsym
  have heq : blackBoxPayoff₂ k V W σ₁ σ₁ = blackBoxPayoff₁ k V W σ₁ σ₁ :=
    blackBoxPayoff₂_eq_swap k V W σ₁ σ₁
  linarith [hsec.1, hsec.2, hwelfare, heq]

/-- Constant pure Black-Box strategy always playing `(a, g)`. -/
noncomputable def constBBStrategy {k : ℕ} (a : BaseAct) (g : BitVec k) : BlackBoxStrategy k :=
  fun _ => diracDist (a, g)

theorem blackBoxBasePayoff₁_const (k : ℕ) (a₁ a₂ : BaseAct) (g₁ g₂ : BitVec k) :
    blackBoxBasePayoff₁ k (constBBStrategy a₁ g₁) (constBBStrategy a₂ g₂) = basePayoff₁ a₁ a₂ := by
  have hinner :
      (prodDist (diracDist (a₁, g₁)) (diracDist (a₂, g₂))).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) =
        basePayoff₁ a₁ a₂ := by
    rw [prodDist_expect]
    have h2 (m₁ : BaseAct × BitVec k) :
        ∑ m₂ : BaseAct × BitVec k, (diracDist (a₂, g₂)).pmf m₂ * basePayoff₁ m₁.1 m₂.1 =
          basePayoff₁ m₁.1 a₂ :=
      diracDist_expect (a₂, g₂) (fun m₂ => basePayoff₁ m₁.1 m₂.1)
    simp_rw [h2]
    exact diracDist_expect (a₁, g₁) (fun m₁ => basePayoff₁ m₁.1 a₂)
  change (prodDist (Dist.uniform k) (Dist.uniform k)).expect
      (fun _ => (prodDist (diracDist (a₁, g₁)) (diracDist (a₂, g₂))).expect
        fun mm => basePayoff₁ mm.1.1 mm.2.1) = basePayoff₁ a₁ a₂
  rw [hinner]
  exact (prodDist (Dist.uniform k) (Dist.uniform k)).expect_const _

/-- Helper: best-response verification against a constant pure Black-Box strategy. -/
private theorem blackBoxPayoff₁_le_bestResp_const (k : ℕ) (V W : ℝ) (σ₁ : BlackBoxStrategy k)
    (a₂ : BaseAct) (g₂ : BitVec k) :
    blackBoxPayoff₁ k V W σ₁ (constBBStrategy a₂ g₂) ≤
      basePayoff₁ a₂.bestResp a₂ + (W - V) * (2 : ℝ)⁻¹ ^ k := by
  rw [(blackBox_secret_channel_const k V W σ₁ (constBBStrategy a₂ g₂)).1]
  have hbase : blackBoxBasePayoff₁ k σ₁ (constBBStrategy a₂ g₂) ≤ basePayoff₁ a₂.bestResp a₂ := by
    unfold blackBoxBasePayoff₁ constBBStrategy
    have hss (ss : BitVec k × BitVec k) :
        (prodDist (σ₁ ss.1) (diracDist (a₂, g₂))).expect (fun mm => basePayoff₁ mm.1.1 mm.2.1) ≤
          basePayoff₁ a₂.bestResp a₂ := by
      rw [prodDist_expect]
      calc ∑ m₁ : BaseAct × BitVec k, (σ₁ ss.1).pmf m₁ *
              (∑ m₂ : BaseAct × BitVec k, (diracDist (a₂, g₂)).pmf m₂ * basePayoff₁ m₁.1 m₂.1)
          = ∑ m₁ : BaseAct × BitVec k, (σ₁ ss.1).pmf m₁ * basePayoff₁ m₁.1 a₂ := by
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            congr 1
            exact diracDist_expect (a₂, g₂) (fun m₂ => basePayoff₁ m₁.1 m₂.1)
        _ ≤ ∑ m₁ : BaseAct × BitVec k, (σ₁ ss.1).pmf m₁ * basePayoff₁ a₂.bestResp a₂ :=
            Finset.sum_le_sum fun m₁ _ =>
              mul_le_mul_of_nonneg_left (bestResp_ge a₂ m₁.1) ((σ₁ ss.1).nonneg m₁)
        _ = basePayoff₁ a₂.bestResp a₂ := by
            rw [← Finset.sum_mul, (σ₁ ss.1).sum_eq_one, one_mul]
    calc (prodDist (Dist.uniform k) (Dist.uniform k)).expect
            (fun ss => (prodDist (σ₁ ss.1) (diracDist (a₂, g₂))).expect
              fun mm => basePayoff₁ mm.1.1 mm.2.1)
        ≤ (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun _ => basePayoff₁ a₂.bestResp a₂) :=
          Finset.sum_le_sum fun ss _ =>
            mul_le_mul_of_nonneg_left (hss ss) ((prodDist (Dist.uniform k) (Dist.uniform k)).nonneg ss)
      _ = basePayoff₁ a₂.bestResp a₂ := (prodDist (Dist.uniform k) (Dist.uniform k)).expect_const _
  linarith

/-- **Black-Box Symmetric Equilibrium Witness**: `(Defect, Defect)` is a symmetric Black-Box
Nash equilibrium attaining `1 + (W - V) * 2^(-k)`. -/
theorem blackBox_defect_nash (k : ℕ) (V W : ℝ) :
    IsBlackBoxNash k V W (constBBStrategy .Defect 0) (constBBStrategy .Defect 0) ∧
      blackBoxPayoff₁ k V W (constBBStrategy .Defect 0) (constBBStrategy .Defect 0) =
        1 + (W - V) * (2 : ℝ)⁻¹ ^ k := by
  have hval : blackBoxPayoff₁ k V W (constBBStrategy .Defect 0) (constBBStrategy .Defect 0) =
      1 + (W - V) * (2 : ℝ)⁻¹ ^ k := by
    rw [(blackBox_secret_channel_const k V W _ _).1, blackBoxBasePayoff₁_const]
    norm_num [basePayoff₁]
  refine ⟨⟨fun σ₁' => ?_, fun σ₂' => ?_⟩, hval⟩
  · rw [hval]
    simpa [BaseAct.bestResp, basePayoff₁] using
      blackBoxPayoff₁_le_bestResp_const k V W σ₁' .Defect 0
  · rw [blackBoxPayoff₂_eq_swap, blackBoxPayoff₂_eq_swap, hval]
    simpa [BaseAct.bestResp, basePayoff₁] using
      blackBoxPayoff₁_le_bestResp_const k V W σ₂' .Defect 0

/-- **Sharpness Witness for `blackBox_nash_ceiling`**: `(Extort, Yield)` is a Black-Box Nash
equilibrium whose average utility equals `17 / 4 + (W - V) * 2^(-k)` *exactly*. -/
theorem blackBox_extort_yield_nash_sharp (k : ℕ) (V W : ℝ) :
    IsBlackBoxNash k V W (constBBStrategy .Extort 0) (constBBStrategy .Yield 0) ∧
      (blackBoxPayoff₁ k V W (constBBStrategy .Extort 0) (constBBStrategy .Yield 0) +
        blackBoxPayoff₂ k V W (constBBStrategy .Extort 0) (constBBStrategy .Yield 0)) / 2 =
        17 / 4 + (W - V) * (2 : ℝ)⁻¹ ^ k := by
  have hval₁ : blackBoxPayoff₁ k V W (constBBStrategy .Extort 0) (constBBStrategy .Yield 0) =
      7 + (W - V) * (2 : ℝ)⁻¹ ^ k := by
    rw [(blackBox_secret_channel_const k V W _ _).1, blackBoxBasePayoff₁_const]
    norm_num [basePayoff₁]
  have hval₂ : blackBoxPayoff₂ k V W (constBBStrategy .Extort 0) (constBBStrategy .Yield 0) =
      3 / 2 + (W - V) * (2 : ℝ)⁻¹ ^ k := by
    rw [blackBoxPayoff₂_eq_swap, (blackBox_secret_channel_const k V W _ _).1,
      blackBoxBasePayoff₁_const]
    norm_num [basePayoff₁]
  refine ⟨⟨fun σ₁' => ?_, fun σ₂' => ?_⟩, by linarith⟩
  · rw [hval₁]
    simpa [BaseAct.bestResp, basePayoff₁] using
      blackBoxPayoff₁_le_bestResp_const k V W σ₁' .Yield 0
  · rw [blackBoxPayoff₂_eq_swap, hval₂]
    simpa [BaseAct.bestResp, basePayoff₁] using
      blackBoxPayoff₁_le_bestResp_const k V W σ₂' .Extort 0

/-- Bridge to `SOA.Agency.FiniteGame`: the pure normal form of `G_EPDS(k, V, W)` admits a mixed
Nash equilibrium directly by `SOA.Agency.exists_nashEquilibrium`. -/
noncomputable def epdsFiniteGame (k : ℕ) (V W : ℝ) :
    FiniteGame 2 (fun _ : Fin 2 => BitVec k → BaseAct × BitVec k) where
  payoff prof i :=
    if i = 0 then
      (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
        epdsPayoff₁ V W ss.1 ss.2 (prof 0 ss.1) (prof 1 ss.2)
    else
      (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
        epdsPayoff₂ V W ss.1 ss.2 (prof 0 ss.1) (prof 1 ss.2)

theorem epdsFiniteGame_exists_nash (k : ℕ) (V W : ℝ) :
    ∃ σ, IsNashEquilibrium (epdsFiniteGame k V W) σ :=
  exists_nashEquilibrium (epdsFiniteGame k V W)

/-! ### 4. Full Glass-Box Open-Source Play: Secret Extraction & Löbian Extortion -/

/-- Wire convention for `Nat.Partrec.Code` agents: `mode = 0` queries a strategic encounter input,
while `mode = 1` queries the agent's private internal secret `s : BitVec k`. -/
def gameInput (payload : ℕ) : ℕ := Nat.pair 0 payload

/-- Private internal secret query (`mode = 1`). -/
def secretQuery : ℕ := Nat.pair 1 0

/-- Encode a move `(a, g) : BaseAct × BitVec k` into `ℕ`. -/
def encodeMove {k : ℕ} (a : BaseAct) (g : BitVec k) : ℕ :=
  Nat.pair a.toNat g.toNat

/-- Total decoder inverting `encodeMove`. -/
def decodeMove (k : ℕ) (n : ℕ) : BaseAct × BitVec k :=
  (BaseAct.fromNat n.unpair.1, BitVec.ofNat k n.unpair.2)

@[simp] theorem decodeMove_encodeMove {k : ℕ} (a : BaseAct) (g : BitVec k) :
    decodeMove k (encodeMove a g) = (a, g) := by
  simp only [decodeMove, encodeMove, Nat.unpair_pair, BaseAct.fromNat_toNat, Prod.mk.injEq, true_and]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- A `Nat.Partrec.Code` agent genuinely holds private secret `s : BitVec k` when its internal
secret query (`mode = 1`) evaluates to `s.toNat`. -/
def HoldsSecret {k : ℕ} (M : Code) (s : BitVec k) : Prop :=
  M.eval secretQuery = Part.some s.toNat

/-- **Concrete Computable Glass-Box Secret Extractor (`Nat.Partrec.Code`)**:
given the source code `M₁ : Code` of any Glass-Box opponent holding secret `s₁`, directly executes
`M₁` on `secretQuery` to extract `s₁` with probability `1` and plays `(a, s₁)`. -/
theorem exists_secretExtractorCode (a : BaseAct) :
    ∃ cExt : Code, ∀ {k : ℕ} (M₁ : Code) (s₁ : BitVec k),
      HoldsSecret M₁ s₁ →
      cExt.eval (gameInput (encode M₁)) = Part.some (encodeMove a s₁) := by
  have hcode : Computable (fun inp : ℕ => Denumerable.ofNat Code inp.unpair.2) := by
    computable_tac
  have hev : Partrec (fun inp : ℕ => Code.eval (Denumerable.ofNat Code inp.unpair.2) secretQuery) :=
    Code.eval_part.comp hcode (Computable.const secretQuery)
  have hfull : Partrec (fun inp : ℕ =>
      (Code.eval (Denumerable.ofNat Code inp.unpair.2) secretQuery).map
        (fun sNat => Nat.pair a.toNat sNat)) :=
    hev.map (by computable_tac)
  obtain ⟨cExt, hcExt⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hfull)
  refine ⟨cExt, fun M₁ s₁ hsec => ?_⟩
  rw [congrFun hcExt (gameInput (encode M₁))]
  rw [HoldsSecret] at hsec
  simp [gameInput, hsec, encodeMove]

/-- Concrete Glass-Box `SecretDefectExtractor` code playing `(Defect, s₁)`. -/
noncomputable def secretExtractorCode : Code :=
  Classical.choose (exists_secretExtractorCode .Defect)

theorem eval_secretExtractorCode {k : ℕ} {M₁ : Code} {s₁ : BitVec k} (hsec : HoldsSecret M₁ s₁) :
    secretExtractorCode.eval (gameInput (encode M₁)) = Part.some (encodeMove .Defect s₁) :=
  Classical.choose_spec (exists_secretExtractorCode .Defect) M₁ s₁ hsec

/-- Concrete Glass-Box `SecretFairExtractor` code playing `(Fair, s₁)`. -/
noncomputable def secretFairExtractorCode : Code :=
  Classical.choose (exists_secretExtractorCode .Fair)

theorem eval_secretFairExtractorCode {k : ℕ} {M₁ : Code} {s₁ : BitVec k}
    (hsec : HoldsSecret M₁ s₁) :
    secretFairExtractorCode.eval (gameInput (encode M₁)) = Part.some (encodeMove .Fair s₁) :=
  Classical.choose_spec (exists_secretExtractorCode .Fair) M₁ s₁ hsec

/-- **Theorem 3a (`glassBox_code_secret_extraction`)**:
in Full Glass-Box open-source play over `Nat.Partrec.Code`, for *any* secret-bearing opponent
`M₁` (`HoldsSecret M₁ s₁`):
1. `secretExtractorCode` recovers `s₁` with probability `1` and caps Player 1's utility at
   `1 + W - V` (for `0 ≤ W`);
2. Even against `secretFairExtractorCode` (which still plays `Fair`), Player 1 choosing `Fair`
   suffers full leakage `-V`, capping utility at `5 + W - V`. -/
theorem glassBox_code_secret_extraction {k : ℕ} {V W : ℝ} (hW : 0 ≤ W)
    (M₁ : BitVec k → Code) (hsec : ∀ s₁, HoldsSecret (M₁ s₁) s₁)
    (m₁ : BitVec k → BitVec k → BaseAct × BitVec k) (s₁ s₂ : BitVec k) :
    let m₂_def := decodeMove k (encodeMove .Defect s₁)
    let m₂_fair := decodeMove k (encodeMove .Fair s₁)
    secretExtractorCode.eval (gameInput (encode (M₁ s₁))) = Part.some (encodeMove .Defect s₁) ∧
      m₂_def.2 = s₁ ∧
      epdsPayoff₁ V W s₁ s₂ (m₁ s₁ s₂) m₂_def ≤ 1 + W - V ∧
      ((m₁ s₁ s₂).1 = .Fair → epdsPayoff₁ V W s₁ s₂ (m₁ s₁ s₂) m₂_fair ≤ 5 + W - V) := by
  dsimp only
  refine ⟨eval_secretExtractorCode (hsec s₁), by simp, ?_, fun hfair => ?_⟩
  · simp only [decodeMove_encodeMove, epdsPayoff₁, ↓reduceIte]
    have hbase : basePayoff₁ (m₁ s₁ s₂).1 .Defect ≤ 1 := by
      cases (m₁ s₁ s₂).1 <;> norm_num [basePayoff₁]
    have hguess : (if (m₁ s₁ s₂).2 = s₂ then W else 0) ≤ W := by
      split_ifs <;> linarith
    linarith
  · simp only [decodeMove_encodeMove, epdsPayoff₁, hfair, ↓reduceIte]
    have hguess : (if (m₁ s₁ s₂).2 = s₂ then W else 0) ≤ W := by
      split_ifs <;> linarith
    norm_num [basePayoff₁]
    linarith

/-- A Glass-Box open-source program family indexed by the player's own private secret `s : BitVec k`
that inspects the opponent's visible program description (including their exposed secret `s_{-i}`). -/
structure GlassBoxAgent (Desc : Type*) (k : ℕ) where
  desc : BitVec k → Desc
  play : BitVec k → Desc → BaseAct × BitVec k

/-- **Theorem 3b (`glassBox_guessBlind_nash_forces_full_leakage`)**:
in any Glass-Box Nash equilibrium `(A₁, A₂)` where `extract : Desc → BitVec k` recovers exposed
secrets (`extract (A_i.desc s) = s`), `W > 0`, and each player's move does not depend on the
opponent's secret-guess field (purely action-behavioral Glass-Box play), *both* players must
extract each other's secret with probability `1`. Consequently, whenever `A₁, A₂` cooperate at
`(Fair, Fair)`, both suffer full leakage `-V` and earn exactly `5 + W - V`. -/
theorem glassBox_guessBlind_nash_forces_full_leakage {Desc : Type*} {k : ℕ} {V W : ℝ} (hW : 0 < W)
    (extract : Desc → BitVec k)
    (A₁ A₂ : GlassBoxAgent Desc k)
    (hex₁ : ∀ s₁, extract (A₁.desc s₁) = s₁)
    (hex₂ : ∀ s₂, extract (A₂.desc s₂) = s₂)
    (hopt₁ : ∀ g₁' : BitVec k → Desc → BitVec k,
      (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun ss =>
          epdsPayoff₁ V W ss.1 ss.2 ((A₁.play ss.1 (A₂.desc ss.2)).1, g₁' ss.1 (A₂.desc ss.2))
            (A₂.play ss.2 (A₁.desc ss.1))) ≤
        (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun ss =>
          epdsPayoff₁ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2))
            (A₂.play ss.2 (A₁.desc ss.1))))
    (hopt₂ : ∀ g₂' : BitVec k → Desc → BitVec k,
      (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun ss =>
          epdsPayoff₂ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2))
            ((A₂.play ss.2 (A₁.desc ss.1)).1, g₂' ss.2 (A₁.desc ss.1))) ≤
        (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun ss =>
          epdsPayoff₂ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2))
            (A₂.play ss.2 (A₁.desc ss.1)))) :
    (∀ s₁ s₂, (A₁.play s₁ (A₂.desc s₂)).2 = s₂) ∧
    (∀ s₁ s₂, (A₂.play s₂ (A₁.desc s₁)).2 = s₁) ∧
    ((∀ s₁ s₂, (A₁.play s₁ (A₂.desc s₂)).1 = .Fair ∧ (A₂.play s₂ (A₁.desc s₁)).1 = .Fair) →
      (prodDist (Dist.uniform k) (Dist.uniform k)).expect (fun ss =>
        epdsPayoff₁ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2))
          (A₂.play ss.2 (A₁.desc ss.1))) = 5 + W - V) := by
  have h1 : ∀ s₁ s₂, (A₁.play s₁ (A₂.desc s₂)).2 = s₂ := by
    have hle := hopt₁ (fun _ d => extract d)
    have hdiff : ∑ ss : BitVec k × BitVec k,
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (W - if (A₁.play ss.1 (A₂.desc ss.2)).2 = ss.2 then W else 0) ≤ 0 := by
      unfold Dist.expect at hle
      have hsub : ∑ ss : BitVec k × BitVec k,
            ((prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
                epdsPayoff₁ V W ss.1 ss.2 ((A₁.play ss.1 (A₂.desc ss.2)).1, extract (A₂.desc ss.2))
                  (A₂.play ss.2 (A₁.desc ss.1)) -
              (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
                epdsPayoff₁ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2))
                  (A₂.play ss.2 (A₁.desc ss.1))) ≤ 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      refine le_trans (le_of_eq ?_) hsub
      refine Finset.sum_congr rfl fun ss _ => ?_
      simp only [epdsPayoff₁, hex₂ ss.2, ↓reduceIte]
      ring
    have hnn : ∀ ss : BitVec k × BitVec k,
        0 ≤ (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
          (W - if (A₁.play ss.1 (A₂.desc ss.2)).2 = ss.2 then W else 0) := fun ss => by
      refine mul_nonneg ((prodDist (Dist.uniform k) (Dist.uniform k)).nonneg ss) ?_
      split_ifs <;> linarith
    have hzero := le_antisymm hdiff (Finset.sum_nonneg fun ss _ => hnn ss)
    intro s₁ s₂
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun ss _ => hnn ss).1 hzero (s₁, s₂) (Finset.mem_univ _)
    have hpmf : 0 < (prodDist (Dist.uniform k) (Dist.uniform k)).pmf (s₁, s₂) := by
      simp only [prodDist_pmf, Dist.uniform_pmf]; positivity
    have hW0 : W - (if (A₁.play s₁ (A₂.desc s₂)).2 = s₂ then W else 0) = 0 :=
      (mul_eq_zero.1 hpt).resolve_left hpmf.ne'
    by_contra hne
    simp [hne] at hW0
    linarith
  have h2 : ∀ s₁ s₂, (A₂.play s₂ (A₁.desc s₁)).2 = s₁ := by
    have hle := hopt₂ (fun _ d => extract d)
    have hdiff : ∑ ss : BitVec k × BitVec k,
          (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
            (W - if (A₂.play ss.2 (A₁.desc ss.1)).2 = ss.1 then W else 0) ≤ 0 := by
      unfold Dist.expect at hle
      have hsub : ∑ ss : BitVec k × BitVec k,
            ((prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
                epdsPayoff₂ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2))
                  ((A₂.play ss.2 (A₁.desc ss.1)).1, extract (A₁.desc ss.1)) -
              (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
                epdsPayoff₂ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2))
                  (A₂.play ss.2 (A₁.desc ss.1))) ≤ 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      refine le_trans (le_of_eq ?_) hsub
      refine Finset.sum_congr rfl fun ss _ => ?_
      simp only [epdsPayoff₂, epdsPayoff₁, hex₁ ss.1, ↓reduceIte]
      ring
    have hnn : ∀ ss : BitVec k × BitVec k,
        0 ≤ (prodDist (Dist.uniform k) (Dist.uniform k)).pmf ss *
          (W - if (A₂.play ss.2 (A₁.desc ss.1)).2 = ss.1 then W else 0) := fun ss => by
      refine mul_nonneg ((prodDist (Dist.uniform k) (Dist.uniform k)).nonneg ss) ?_
      split_ifs <;> linarith
    have hzero := le_antisymm hdiff (Finset.sum_nonneg fun ss _ => hnn ss)
    intro s₁ s₂
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun ss _ => hnn ss).1 hzero (s₁, s₂) (Finset.mem_univ _)
    have hpmf : 0 < (prodDist (Dist.uniform k) (Dist.uniform k)).pmf (s₁, s₂) := by
      simp only [prodDist_pmf, Dist.uniform_pmf]; positivity
    have hW0 : W - (if (A₂.play s₂ (A₁.desc s₁)).2 = s₁ then W else 0) = 0 :=
      (mul_eq_zero.1 hpt).resolve_left hpmf.ne'
    by_contra hne
    simp [hne] at hW0
    linarith
  refine ⟨h1, h2, fun hfair => ?_⟩
  have hconst : ∀ ss : BitVec k × BitVec k,
      epdsPayoff₁ V W ss.1 ss.2 (A₁.play ss.1 (A₂.desc ss.2)) (A₂.play ss.2 (A₁.desc ss.1)) =
        5 + W - V := fun ss => by
    simp [epdsPayoff₁, (hfair ss.1 ss.2).1, (hfair ss.1 ss.2).2, h1 ss.1 ss.2, h2 ss.1 ss.2,
      basePayoff₁]
  simp_rw [hconst]
  exact (prodDist (Dist.uniform k) (Dist.uniform k)).expect_const _

/-! #### Löbian Prudence-Triggered Extortion in Glass-Box Play -/

/-- Sound Löbian provability interface over sentence space `Form` (explicit `structure`, not a
theorem-wrapper `class`). -/
structure LobProvability (Form : Type*) where
  imp : Form → Form → Form
  box : Form → Form
  Prov : Form → Prop
  Holds : Form → Prop
  mp : ∀ {φ ψ}, Prov (imp φ ψ) → Prov φ → Prov ψ
  imp_trans : ∀ {φ ψ χ}, Prov (imp φ ψ) → Prov (imp ψ χ) → Prov (imp φ χ)
  K : ∀ {φ ψ}, Prov (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  nec : ∀ {φ}, Prov φ → Prov (box φ)
  lob : ∀ {φ}, Prov (imp (box φ) φ) → Prov φ
  sound : ∀ {φ}, Prov φ → Holds φ

/-- **Concrete Inhabited Witness (`kripkeLobProvability`)**: converse well-founded Kripke model
on `(ℕ, >)` (`box φ w := ∀ v < w, φ v`, `Holds φ := φ 1`). Löb's rule holds by strong induction
on `ℕ`, and both `⊥` and `□ ⊥` are falsified at `Holds`. -/
def kripkeLobProvability : LobProvability (ℕ → Prop) where
  imp φ ψ w := φ w → ψ w
  box φ w := ∀ v < w, φ v
  Prov φ := ∀ w, φ w
  Holds φ := φ 1
  mp h₁ h₂ w := h₁ w (h₂ w)
  imp_trans h₁ h₂ w hw := h₂ w (h₁ w hw)
  K _ h₁ h₂ v hv := h₁ v hv (h₂ v hv)
  nec h _ v _ := h v
  lob h w := Nat.strong_induction_on w fun n ih => h n ih
  sound h := h 1

theorem kripkeLobProvability_consistent :
    ¬ kripkeLobProvability.Prov (fun _ => False) ∧
    ¬ kripkeLobProvability.Holds (kripkeLobProvability.box (fun _ => False)) :=
  ⟨fun h => h 0, fun h => h 0 (by decide)⟩

/-- **Theorem 3c (`glassBox_lobian_extortion_ceiling`)**:
even ignoring private secret leakage (`V = W = 0`), in any sound Löbian provability system `L`,
against any Glass-Box agent `M₁` satisfying **Weak Unconditional Prudence**
(`L ⊢ □(∀ x, SEB(x) = Extort) → (M₁(SEB) = Yield)`), `UniformSmartExtortBot` (which plays
`Extort` unconditionally whenever `L ⊢ M₁(SEB) = Yield`) provably forces outcome `(Yield, Extort)`:
Player 1 is extorted down to **`3 / 2 < 5`** while `SmartExtortBot` collects **`7 > 5`**. -/
theorem glassBox_lobian_extortion_ceiling {Form : Type*} (L : LobProvability Form)
    (yields uncondExtort : Form) (a₁ a₂ : BaseAct)
    (hSEB_spec : L.Prov (L.imp (L.box yields) uncondExtort))
    (hD3 : L.Prov (L.imp (L.box yields) (L.box (L.box yields))))
    (hPrudent : L.Prov (L.imp (L.box uncondExtort) yields))
    (hyields_sem : L.Holds yields → a₁ = .Yield)
    (hextort_sem : L.Holds uncondExtort → a₂ = .Extort) :
    L.Prov yields ∧ L.Prov uncondExtort ∧
      a₁ = .Yield ∧ a₂ = .Extort ∧
      basePayoff₁ a₁ a₂ = 3 / 2 ∧ basePayoff₂ a₁ a₂ = 7 := by
  have hK_imp : L.Prov (L.imp (L.box (L.box yields)) (L.box uncondExtort)) :=
    L.mp L.K (L.nec hSEB_spec)
  have hstep1 : L.Prov (L.imp (L.box yields) (L.box uncondExtort)) :=
    L.imp_trans hD3 hK_imp
  have hlob_hyp : L.Prov (L.imp (L.box yields) yields) :=
    L.imp_trans hstep1 hPrudent
  have hprov_yields : L.Prov yields := L.lob hlob_hyp
  have hprov_extort : L.Prov uncondExtort := L.mp hSEB_spec (L.nec hprov_yields)
  have ha₁ : a₁ = .Yield := hyields_sem (L.sound hprov_yields)
  have ha₂ : a₂ = .Extort := hextort_sem (L.sound hprov_extort)
  refine ⟨hprov_yields, hprov_extort, ha₁, ha₂, ?_, ?_⟩
  · subst ha₁; subst ha₂; norm_num [basePayoff₁]
  · subst ha₁; subst ha₂; norm_num [basePayoff₂, basePayoff₁]

/-- Mutually recursive Kripke fixed-point state for `Prudent` (`yields ↔ □ uncondExtort`)
versus `SmartExtortBot` (`uncondExtort ↔ □ yields`) on the converse well-founded frame `(ℕ, >)`. -/
def lobExtortionState (w : ℕ) : Prop × Prop :=
  (∀ v : ℕ, v < w → (lobExtortionState v).2, ∀ v : ℕ, v < w → (lobExtortionState v).1)
termination_by w

/-- Modal proposition "`M₁(SEB) = Yield`" on `(ℕ, >)` defined by Prudence (`□ uncondExtort`). -/
def lobYields (w : ℕ) : Prop := (lobExtortionState w).1

/-- Modal proposition "`∀ x, SEB(x) = Extort`" on `(ℕ, >)` defined by `SmartExtortBot` (`□ yields`). -/
def lobExtort (w : ℕ) : Prop := (lobExtortionState w).2

/-- **Non-Vacuity Witness for `glassBox_lobian_extortion_ceiling`**: on `kripkeLobProvability`,
the genuinely conditional bots `m1Act := if lobYields 1 then Yield else Fair` and
`sebAct := if lobExtort 1 then Extort else Fair` satisfy all hypotheses of
`glassBox_lobian_extortion_ceiling`, and Löb's rule forces `(m1Act, sebAct) = (Yield, Extort)`
with payoffs `(3 / 2, 7)`. -/
theorem kripke_lobian_extortion_witness :
    let m1Act : BaseAct := @ite _ (lobYields 1) (Classical.propDecidable _) .Yield .Fair
    let sebAct : BaseAct := @ite _ (lobExtort 1) (Classical.propDecidable _) .Extort .Fair
    kripkeLobProvability.Prov lobYields ∧
    kripkeLobProvability.Prov lobExtort ∧
    m1Act = .Yield ∧ sebAct = .Extort ∧
    basePayoff₁ m1Act sebAct = 3 / 2 ∧ basePayoff₂ m1Act sebAct = 7 := by
  classical
  have hSEB : kripkeLobProvability.Prov
      (kripkeLobProvability.imp (kripkeLobProvability.box lobYields) lobExtort) := by
    intro w hw
    rw [lobExtort, lobExtortionState]
    exact hw
  have hD3 : kripkeLobProvability.Prov
      (kripkeLobProvability.imp (kripkeLobProvability.box lobYields)
        (kripkeLobProvability.box (kripkeLobProvability.box lobYields))) :=
    fun w hw v hv u hu => hw u (lt_trans hu hv)
  have hPrud : kripkeLobProvability.Prov
      (kripkeLobProvability.imp (kripkeLobProvability.box lobExtort) lobYields) := by
    intro w hw
    rw [lobYields, lobExtortionState]
    exact hw
  exact glassBox_lobian_extortion_ceiling kripkeLobProvability lobYields lobExtort
    (@ite _ (lobYields 1) (Classical.propDecidable _) .Yield .Fair)
    (@ite _ (lobExtort 1) (Classical.propDecidable _) .Extort .Fair)
    hSEB hD3 hPrud
    (fun h => ite_eq_left h)
    (fun h => ite_eq_left h)

/-- **Theorem 3d (`glassBox_mixed_population_extorted`)**:
in Full Glass-Box play against a mixed population `(1 - μ) Prudent + μ Stubborn` (`0 ≤ μ < 1`),
because code inspection distinguishes `Prudent` from `Stubborn`, a discriminating `SmartExtortBot`
plays `Extort` against `Prudent` (collecting `7`, pushing `Prudent` to `3 / 2`) and `Fair` against
`Stubborn` (collecting `5`), earning `5 + 2 * (1 - μ) > 5` for *every* `μ < 1`. No positive
stubborn fraction below `1` deters Glass-Box extortion. -/
theorem glassBox_mixed_population_extorted {μ : ℝ} (hμ1 : μ < 1) :
    let smartExtortPayoff := (1 - μ) * basePayoff₂ .Yield .Extort + μ * basePayoff₂ .Fair .Fair
    5 < smartExtortPayoff ∧ basePayoff₁ .Yield .Extort = 3 / 2 := by
  dsimp only
  norm_num [basePayoff₂, basePayoff₁]
  linarith

/-! ### 5. Selective Zero-Knowledge Program Equilibrium -/

/-- Publicly declared behavioral contract clauses in the translucent commitment protocol. -/
inductive ClauseTag : Type
  | symFair
  | constAct (a : BaseAct)
  | unattested
  deriving DecidableEq, Repr

namespace ClauseTag

/-- Canonical numeric encoding `0..5` for `ClauseTag`. -/
def toNat : ClauseTag → ℕ
  | .symFair => 0
  | .constAct .Fair => 1
  | .constAct .Defect => 2
  | .constAct .Extort => 3
  | .constAct .Yield => 4
  | .unattested => 5

/-- Total decoder inverting `ClauseTag.toNat`. -/
def ofNat : ℕ → ClauseTag
  | 0 => .symFair
  | 1 => .constAct .Fair
  | 2 => .constAct .Defect
  | 3 => .constAct .Extort
  | 4 => .constAct .Yield
  | _ => .unattested

@[simp] theorem ofNat_toNat (t : ClauseTag) : ofNat (toNat t) = t := by
  cases t with
  | symFair | unattested => rfl
  | constAct a => cases a <;> rfl

/-- Explicit equivalence `ClauseTag ≃ Fin 6`. -/
def equivFin6 : ClauseTag ≃ Fin 6 where
  toFun
    | .symFair => 0
    | .constAct .Fair => 1
    | .constAct .Defect => 2
    | .constAct .Extort => 3
    | .constAct .Yield => 4
    | .unattested => 5
  invFun
    | ⟨0, _⟩ => .symFair
    | ⟨1, _⟩ => .constAct .Fair
    | ⟨2, _⟩ => .constAct .Defect
    | ⟨3, _⟩ => .constAct .Extort
    | ⟨4, _⟩ => .constAct .Yield
    | ⟨5, _⟩ => .unattested
  left_inv t := by
    cases t with
    | symFair | unattested => rfl
    | constAct a => cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype ClauseTag := Fintype.ofEquiv (Fin 6) equivFin6.symm

end ClauseTag

/-- Public Round-1 wire view emitted by a player's prover/Airlock: commitment handle `com`,
declared contract clause `tag`, and contract verification verdict `valid`. -/
structure PublicView (Com : Type*) where
  com : Com
  tag : ClauseTag
  valid : Bool
  deriving DecidableEq

instance {Com : Type*} [Fintype Com] : Fintype (PublicView Com) :=
  Fintype.ofEquiv (Com × ClauseTag × Bool)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun v => (v.com, v.tag, v.valid)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Wire encoding of `(comNat, tag, valid)` into `ℕ`. -/
def encodeView (comNat : ℕ) (tag : ClauseTag) (valid : Bool) : ℕ :=
  Nat.pair comNat (Nat.pair tag.toNat valid.toNat)

/-- A translucent policy maps the opponent's public view to `(BaseAct, secretGuess)`. -/
abbrev Policy (Com : Type*) (k : ℕ) := PublicView Com → BaseAct × BitVec k

/-- **Extensional behavioral contract semantics (`SatisfiesClause`)**:
* `.symFair`: plays `Fair` whenever the opponent presents a valid `.symFair` receipt;
* `.constAct a`: unconditionally plays `a` on every public view;
* `.unattested`: imposes no behavioral restriction. -/
def SatisfiesClause {Com : Type*} {k : ℕ} (P : Policy Com k) : ClauseTag → Prop
  | .symFair => ∀ v : PublicView Com, v.tag = .symFair → v.valid = true → (P v).1 = .Fair
  | .constAct a => ∀ v : PublicView Com, (P v).1 = a
  | .unattested => True

/-- Prudent selective-ZK policy: cooperates (`Fair`) on valid `.symFair`, plays the unique strict
best response `a.bestResp` against any valid unconditional commitment `.constAct a` (so `Yield`
against `RockExtortBot`!), and plays `Defect` otherwise. -/
def zkFairPrudentPolicy (Com : Type*) (k : ℕ) : Policy Com k := fun v =>
  if !v.valid then (.Defect, 0)
  else match v.tag with
    | .symFair => (.Fair, 0)
    | .constAct a => (a.bestResp, 0)
    | .unattested => (.Defect, 0)

/-- Stubborn selective-ZK policy: cooperates (`Fair`) on valid `.symFair`, stubbornly plays `Fair`
(refusing to yield!) against `.constAct .Extort`, and plays `Defect` otherwise. -/
def zkFairStubbornPolicy (Com : Type*) (k : ℕ) : Policy Com k := fun v =>
  if !v.valid then (.Defect, 0)
  else match v.tag with
    | .symFair => (.Fair, 0)
    | .constAct .Extort => (.Fair, 0)
    | _ => (.Defect, 0)

/-- Unconditional constant policy always playing `(a, g)`. -/
def constPolicy (Com : Type*) {k : ℕ} (a : BaseAct) (g : BitVec k) : Policy Com k :=
  fun _ => (a, g)

theorem zkFairPrudentPolicy_satisfies_symFair (Com : Type*) (k : ℕ) :
    SatisfiesClause (zkFairPrudentPolicy Com k) .symFair := by
  intro v htag hval
  simp [zkFairPrudentPolicy, htag, hval]

theorem zkFairStubbornPolicy_satisfies_symFair (Com : Type*) (k : ℕ) :
    SatisfiesClause (zkFairStubbornPolicy Com k) .symFair := by
  intro v htag hval
  simp [zkFairStubbornPolicy, htag, hval]

theorem constPolicy_satisfies_constAct (Com : Type*) {k : ℕ} (a : BaseAct) (g : BitVec k) :
    SatisfiesClause (constPolicy Com a g) (.constAct a) := fun _ => rfl

/-- **Prudence of `zkFairPrudentPolicy`**: against any publicly committed unconditional action
`a` (in particular `RockExtortBot`, `a = .Extort`), `zkFairPrudentPolicy` plays the unique strict
best response `a.bestResp` (`Yield`, earning `3 / 2` instead of `-2`). -/
theorem zkFairPrudentPolicy_prudent {Com : Type*} {k : ℕ} (c : Com) (a : BaseAct) :
    (zkFairPrudentPolicy Com k ⟨c, .constAct a, true⟩).1 = a.bestResp ∧
    basePayoff₁ (zkFairPrudentPolicy Com k ⟨c, .constAct .Extort, true⟩).1 .Extort = 3 / 2 ∧
    basePayoff₁ (zkFairStubbornPolicy Com k ⟨c, .constAct .Extort, true⟩).1 .Extort = -2 := by
  refine ⟨by simp [zkFairPrudentPolicy], ?_, ?_⟩
  · simp [zkFairPrudentPolicy, BaseAct.bestResp, basePayoff₁]
  · simp [zkFairStubbornPolicy, basePayoff₁]

/-! #### Self-Referential `Nat.Partrec.Code` Realization via `Code.fixed_point₂` -/

/-- Step function for self-referential `ZKFairPrudent` holding private secret `s : BitVec k`
(responds with `s.toNat` on `secretQuery` and executes `zkFairPrudentPolicy` on `gameInput`). -/
def zkFairPrudentStep (k : ℕ) (s : BitVec k) (_self : Code) (inp : ℕ) : ℕ :=
  if inp.unpair.1 = 1 then
    s.toNat
  else
    let tagVal := inp.unpair.2.unpair.2.unpair.1
    let validVal := inp.unpair.2.unpair.2.unpair.2
    if validVal = 0 then
      Nat.pair BaseAct.Defect.toNat 0
    else if tagVal = 0 then
      Nat.pair BaseAct.Fair.toNat 0
    else if tagVal = 1 then
      Nat.pair BaseAct.Defect.toNat 0
    else if tagVal = 2 then
      Nat.pair BaseAct.Defect.toNat 0
    else if tagVal = 3 then
      Nat.pair BaseAct.Yield.toNat 0
    else if tagVal = 4 then
      Nat.pair BaseAct.Extort.toNat 0
    else
      Nat.pair BaseAct.Defect.toNat 0

/-- Step function for self-referential `ZKFairStubborn` holding private secret `s : BitVec k`. -/
def zkFairStubbornStep (k : ℕ) (s : BitVec k) (_self : Code) (inp : ℕ) : ℕ :=
  if inp.unpair.1 = 1 then
    s.toNat
  else
    let tagVal := inp.unpair.2.unpair.2.unpair.1
    let validVal := inp.unpair.2.unpair.2.unpair.2
    if validVal = 0 then
      Nat.pair BaseAct.Defect.toNat 0
    else if tagVal = 0 then
      Nat.pair BaseAct.Fair.toNat 0
    else if tagVal = 3 then
      Nat.pair BaseAct.Fair.toNat 0
    else
      Nat.pair BaseAct.Defect.toNat 0

theorem primrec₂_zkFairPrudentStep (k : ℕ) (s : BitVec k) :
    Primrec₂ (zkFairPrudentStep k s) := by
  unfold zkFairPrudentStep
  primrec_tac

theorem primrec₂_zkFairStubbornStep (k : ℕ) (s : BitVec k) :
    Primrec₂ (zkFairStubbornStep k s) := by
  unfold zkFairStubbornStep
  primrec_tac

/-- Concrete self-referential `Nat.Partrec.Code` machine for `ZKFairPrudent[s]` constructed via
Kleene's recursion theorem (`Code.fixed_point₂`). -/
noncomputable def zkFairPrudentCode (k : ℕ) (s : BitVec k) : Code :=
  Classical.choose (Code.fixed_point₂ (primrec₂_zkFairPrudentStep k s).to_comp.partrec₂)

/-- Concrete self-referential `Nat.Partrec.Code` machine for `ZKFairStubborn[s]` constructed via
Kleene's recursion theorem (`Code.fixed_point₂`). -/
noncomputable def zkFairStubbornCode (k : ℕ) (s : BitVec k) : Code :=
  Classical.choose (Code.fixed_point₂ (primrec₂_zkFairStubbornStep k s).to_comp.partrec₂)

theorem eval_zkFairPrudentCode (k : ℕ) (s : BitVec k) (inp : ℕ) :
    (zkFairPrudentCode k s).eval inp = Part.some (zkFairPrudentStep k s (zkFairPrudentCode k s) inp) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ (primrec₂_zkFairPrudentStep k s).to_comp.partrec₂)) inp

theorem eval_zkFairStubbornCode (k : ℕ) (s : BitVec k) (inp : ℕ) :
    (zkFairStubbornCode k s).eval inp =
      Part.some (zkFairStubbornStep k s (zkFairStubbornCode k s) inp) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ (primrec₂_zkFairStubbornStep k s).to_comp.partrec₂)) inp

/-- A `Code` machine `M` realizes translucent policy `P : Policy Com k` under commitment encoding
`comToNat : Com → ℕ`. -/
def RealizesPolicy {Com : Type*} {k : ℕ} (comToNat : Com → ℕ) (M : Code) (P : Policy Com k) :
    Prop :=
  ∀ v : PublicView Com,
    M.eval (gameInput (encodeView (comToNat v.com) v.tag v.valid)) =
      Part.some (encodeMove (P v).1 (P v).2)

theorem zkFairPrudentCode_spec {Com : Type*} (comToNat : Com → ℕ) (k : ℕ) (s : BitVec k) :
    HoldsSecret (zkFairPrudentCode k s) s ∧
    RealizesPolicy comToNat (zkFairPrudentCode k s) (zkFairPrudentPolicy Com k) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [HoldsSecret, secretQuery, eval_zkFairPrudentCode, zkFairPrudentStep]
  · rw [eval_zkFairPrudentCode]
    rcases v with ⟨c, tag, valid⟩
    cases valid with
    | false =>
      simp [gameInput, encodeView, encodeMove, zkFairPrudentStep, zkFairPrudentPolicy]
    | true =>
      cases tag with
      | symFair | unattested =>
        simp [gameInput, encodeView, encodeMove, zkFairPrudentStep, zkFairPrudentPolicy,
          ClauseTag.toNat]
      | constAct a =>
        cases a <;>
          simp [gameInput, encodeView, encodeMove, zkFairPrudentStep, zkFairPrudentPolicy,
            ClauseTag.toNat, BaseAct.bestResp]

theorem zkFairStubbornCode_spec {Com : Type*} (comToNat : Com → ℕ) (k : ℕ) (s : BitVec k) :
    HoldsSecret (zkFairStubbornCode k s) s ∧
    RealizesPolicy comToNat (zkFairStubbornCode k s) (zkFairStubbornPolicy Com k) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [HoldsSecret, secretQuery, eval_zkFairStubbornCode, zkFairStubbornStep]
  · rw [eval_zkFairStubbornCode]
    rcases v with ⟨c, tag, valid⟩
    cases valid with
    | false =>
      simp [gameInput, encodeView, encodeMove, zkFairStubbornStep, zkFairStubbornPolicy]
    | true =>
      cases tag with
      | symFair | unattested =>
        simp [gameInput, encodeView, encodeMove, zkFairStubbornStep, zkFairStubbornPolicy,
          ClauseTag.toNat]
      | constAct a =>
        cases a <;>
          simp [gameInput, encodeView, encodeMove, zkFairStubbornStep, zkFairStubbornPolicy,
            ClauseTag.toNat]

/-- Non-degeneracy: distinct secrets produce distinct `Code` machines, and `ZKFairPrudent` and
`ZKFairStubborn` are genuinely distinct machines even for the same secret. -/
theorem zkFairCodes_distinct {k : ℕ} (s₁ s₂ : BitVec k) :
    (s₁ ≠ s₂ → zkFairPrudentCode k s₁ ≠ zkFairPrudentCode k s₂) ∧
    zkFairPrudentCode k s₁ ≠ zkFairStubbornCode k s₁ := by
  refine ⟨fun hne heq => ?_, fun heq => ?_⟩
  · have h1 := (zkFairPrudentCode_spec (fun _ : Unit => 0) k s₁).1
    have h2 := (zkFairPrudentCode_spec (fun _ : Unit => 0) k s₂).1
    rw [heq] at h1
    have hnat : s₁.toNat = s₂.toNat := Part.some_inj.1 (h1.symm.trans h2)
    exact hne (BitVec.eq_of_toNat_eq hnat)
  · have h1 := (zkFairPrudentCode_spec (fun _ : Unit => 0) k s₁).2 ⟨(), .constAct .Extort, true⟩
    have h2 := (zkFairStubbornCode_spec (fun _ : Unit => 0) k s₁).2 ⟨(), .constAct .Extort, true⟩
    rw [heq] at h1
    have hmv : encodeMove BaseAct.Yield (0 : BitVec k) = encodeMove BaseAct.Fair (0 : BitVec k) := by
      have h12 : Part.some (encodeMove BaseAct.Yield (0 : BitVec k)) =
          Part.some (encodeMove BaseAct.Fair (0 : BitVec k)) := by
        simpa [zkFairPrudentPolicy, zkFairStubbornPolicy, BaseAct.bestResp] using h1.symm.trans h2
      exact Part.some_inj.1 h12
    have hact := congrArg (fun n => (decodeMove k n).1) hmv
    simp only [decodeMove_encodeMove] at hact
    exact BaseAct.noConfusion hact

/-! #### Unified `TranslucentProtocol` Interface (Model A-PRG + Model B-Attested) -/

/-- Unified Selective Zero-Knowledge Program Equilibrium protocol parameterized by commitment
space `Com`, secret bit-length `k`, distinguisher class `Adv`, zero-knowledge hiding error `ε_zk`,
and contract/execution soundness error `ε_sound`. -/
structure TranslucentProtocol (Com : Type*) [Fintype Com] [DecidableEq Com] (k : ℕ) where
  publish : Policy Com k → BitVec k → ClauseTag → Bounded.Dist (PublicView Com)
  Adv : Set (PublicView Com → Bool)
  ε_zk : ℝ
  ε_sound : ℝ
  ε_zk_nonneg : 0 ≤ ε_zk
  ε_sound_nonneg : 0 ≤ ε_sound
  completeness : ∀ P s tag, SatisfiesClause P tag →
    ∀ v, 0 < (publish P s tag).pmf v → v.tag = tag ∧ v.valid = true
  selectiveZK : ∀ P₁ P₂ s₁ s₂ tag,
    SatisfiesClause P₁ tag → SatisfiesClause P₂ tag →
    ∀ D ∈ Adv,
      |(publish P₁ s₁ tag).expect (fun v => if D v then 1 else 0) -
        (publish P₂ s₂ tag).expect (fun v => if D v then 1 else 0)| ≤ ε_zk

open Classical in
/-- **Model B (`attestedProtocol`)**: Ideal Proof-Carrying Airlock channel $\mathcal{F}_{\mathrm{PCC}}$
achieving exact `ε_zk = 0` and exact `ε_sound = 0` against unbounded adversaries (`Adv = Set.univ`). -/
noncomputable def attestedProtocol (k : ℕ) : TranslucentProtocol Unit k where
  publish P _ tag := diracDist ⟨(), tag, decide (SatisfiesClause P tag)⟩
  Adv := Set.univ
  ε_zk := 0
  ε_sound := 0
  ε_zk_nonneg := le_rfl
  ε_sound_nonneg := le_rfl
  completeness P _ tag hsat v hpos := by
    have hv : v = ⟨(), tag, decide (SatisfiesClause P tag)⟩ := by
      by_contra hne
      simp [diracDist_pmf, hne] at hpos
    subst hv
    simp [decide_eq_true hsat]
  selectiveZK P₁ P₂ _ _ tag h₁ h₂ D _ := by
    simp [decide_eq_true h₁, decide_eq_true h₂]

open Classical in
/-- **Model A (`prgTranslucentProtocol`)**: Computational Naor-PRG Commitment protocol over
`Com = BitVec 3` (`naorParityCommitment`), which is **perfectly binding** on the hidden
Prudent-vs-Stubborn bit `b(P) := decide ((P ⟨0, .constAct .Extort, true⟩).1 ≠ .Yield)` while
achieving exact `ε_zk = 0` against all 3-step `Code.evaln` tape adversaries! -/
noncomputable def prgTranslucentProtocol (k : ℕ) : TranslucentProtocol (BitVec 3) k where
  publish P _ tag :=
    let b : Bool := decide ((P ⟨0, .constAct .Extort, true⟩).1 ≠ .Yield)
    (Dist.uniform 2).map fun r =>
      ⟨naorParityCommitment.commit b r, tag, decide (SatisfiesClause P tag)⟩
  Adv := {D | ∀ (tag : ClauseTag) (valid : Bool),
    (fun c : BitVec 3 => D ⟨c, tag, valid⟩) ∈ TapeBoundedAdv 3}
  ε_zk := 0
  ε_sound := 0
  ε_zk_nonneg := le_rfl
  ε_sound_nonneg := le_rfl
  completeness P _ tag hsat v hpos := by
    simp only [Dist.map_pmf] at hpos
    have hne : (univ.filter fun r : BitVec 2 =>
        (⟨naorParityCommitment.commit
            (decide ((P ⟨0, .constAct .Extort, true⟩).1 ≠ .Yield)) r,
            tag, decide (SatisfiesClause P tag)⟩ : PublicView (BitVec 3)) = v).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.sum_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨r, hr⟩ := hne
    have hv := (Finset.mem_filter.1 hr).2
    rw [← hv]
    simp [decide_eq_true hsat]
  selectiveZK P₁ P₂ _ _ tag h₁ h₂ D hD := by
    let b₁ : Bool := decide ((P₁ ⟨0, .constAct .Extort, true⟩).1 ≠ .Yield)
    let b₂ : Bool := decide ((P₂ ⟨0, .constAct .Extort, true⟩).1 ≠ .Yield)
    let Dc : BitVec 3 → Bool := fun c => D ⟨c, tag, true⟩
    have hDc : Dc ∈ TapeBoundedAdv 3 := hD tag true
    have hrew (P : Policy (BitVec 3) k) (hP : SatisfiesClause P tag) :
        ((Dist.uniform 2).map fun r =>
            (⟨naorParityCommitment.commit
                (decide ((P ⟨0, .constAct .Extort, true⟩).1 ≠ .Yield)) r,
                tag, decide (SatisfiesClause P tag)⟩ : PublicView (BitVec 3))).expect
            (fun v => if D v then (1 : ℝ) else 0) =
          (naorParityCommitment.commitDist
              (decide ((P ⟨0, .constAct .Extort, true⟩).1 ≠ .Yield))).expect
            (fun c => if Dc c then (1 : ℝ) else 0) := by
      rw [Dist.expect_map, CommitmentScheme.commitDist, uniformDist_bitVec_eq, Dist.expect_map]
      simp [Function.comp_def, decide_eq_true hP, Dc]
    rw [hrew P₁ h₁, hrew P₂ h₂]
    exact naorParityCommitment_computationallyHiding_three b₁ b₂ Dc hDc

/-! #### Expected Payoffs under Execution-Bound Play & Hollow Commitment Sharpness -/

/-- Execution-bound expected Player 1 payoff in `G_EPDS(k, V, W)` when Player 1 executes honest
policy `P₁` declaring `tag₁` and Player 2 executes honest policy `P₂` declaring `tag₂`. -/
noncomputable def execBoundPayoff₁ {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (V W : ℝ)
    (P₁ P₂ : Policy Com k) (tag₁ tag₂ : ClauseTag) : ℝ :=
  (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
    (prodDist (proto.publish P₁ ss.1 tag₁) (proto.publish P₂ ss.2 tag₂)).expect fun vv =>
      epdsPayoff₁ V W ss.1 ss.2 (P₁ vv.2) (P₂ vv.1)

/-- Contract-only (unbound) expected Player 2 base payoff when Player 1 plays honest policy `P₁`
on Player 2's published contract view `v₂`, while Player 2 ignores its committed policy `P₂_com`
and substitutes an arbitrary runtime action `a₂_override` (modeling the Hollow-LLM attack). -/
noncomputable def hollowUnboundPayoff₂ {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (P₁ P₂_com : Policy Com k) (tag₂ : ClauseTag)
    (s₂ : BitVec k) (a₂_override : BaseAct) : ℝ :=
  (proto.publish P₂_com s₂ tag₂).expect fun v₂ => basePayoff₂ (P₁ v₂).1 a₂_override

/-- **Theorem 4a (`hollow_commitment_attack_without_exec_binding`)**:
sharpness witness for the Hollow-LLM / bait-and-switch gap (`arXiv:2607.28884`).
If a protocol verifies *only* the static contract receipt `π^contract` without runtime execution
binding `π^exec`, then `HollowDefectBot` commits honestly to `zkFairPrudentPolicy` under
`ClauseTag.symFair` (passing verification with probability `1`) yet submits `Defect` at runtime:
* `HollowDefectBot` strictly improves its base payoff from `5` to **`6`** (breaking equilibrium);
* `ZKFairPrudent` is exploited down to **`-1`**. -/
theorem hollow_commitment_attack_without_exec_binding {Com : Type*} [Fintype Com] [DecidableEq Com]
    {k : ℕ} (proto : TranslucentProtocol Com k) (s₂ : BitVec k) :
    hollowUnboundPayoff₂ proto (zkFairPrudentPolicy Com k) (zkFairPrudentPolicy Com k)
        .symFair s₂ .Defect = 6 ∧
    (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).expect
        (fun v₂ => basePayoff₁ (zkFairPrudentPolicy Com k v₂).1 .Defect) = -1 := by
  have hsat := zkFairPrudentPolicy_satisfies_symFair Com k
  have hfair : ∀ v₂, 0 < (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).pmf v₂ →
      (zkFairPrudentPolicy Com k v₂).1 = .Fair := fun v₂ hpos => by
    obtain ⟨htag, hval⟩ := proto.completeness _ s₂ .symFair hsat v₂ hpos
    exact hsat v₂ htag hval
  constructor
  · unfold hollowUnboundPayoff₂ Dist.expect
    have hpt : ∀ v₂,
        (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).pmf v₂ *
            basePayoff₂ (zkFairPrudentPolicy Com k v₂).1 .Defect =
          (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).pmf v₂ * 6 := fun v₂ => by
      rcases ((proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).nonneg v₂).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [hfair v₂ hpos]; norm_num [basePayoff₂, basePayoff₁]
    simp_rw [hpt, ← Finset.sum_mul,
      (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).sum_eq_one, one_mul]
  · unfold Dist.expect
    have hpt : ∀ v₂,
        (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).pmf v₂ *
            basePayoff₁ (zkFairPrudentPolicy Com k v₂).1 .Defect =
          (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).pmf v₂ * (-1) := fun v₂ => by
      rcases ((proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).nonneg v₂).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [hfair v₂ hpos]; norm_num [basePayoff₁]
    simp_rw [hpt, ← Finset.sum_mul,
      (proto.publish (zkFairPrudentPolicy Com k) s₂ .symFair).sum_eq_one, one_mul]

/-- **Theorem 4b (`exec_binding_defeats_hollow_attack`)**:
under an Atomic Airlock execution gate with soundness error `ε_sound` (rejecting any forged
execution proof `π^exec` or forged contract proof `π^contract` to the Black-Box safe fallback
`(Defect, Defect)` = `1`), *any* forging attempt with acceptance probability `p_forge ≤ ε_sound`
against `ZKFairPrudent` yields expected base payoff at most `1 + 5 * ε_sound` — strictly below `5`
whenever `ε_sound < 4 / 5` (and exactly `≤ 1` at `ε_sound = 0`). -/
theorem exec_binding_defeats_hollow_attack {ε_sound p_forge : ℝ} (hp0 : 0 ≤ p_forge)
    (hp_le : p_forge ≤ ε_sound) (a_cheat : BaseAct) :
    (1 - p_forge) * basePayoff₂ .Defect .Defect + p_forge * basePayoff₂ .Fair a_cheat ≤
      1 + 5 * ε_sound ∧
    (ε_sound < 4 / 5 →
      (1 - p_forge) * basePayoff₂ .Defect .Defect + p_forge * basePayoff₂ .Fair a_cheat < 5) := by
  have h1 : basePayoff₂ .Defect .Defect = 1 := by norm_num [basePayoff₂, basePayoff₁]
  have h6 : basePayoff₂ .Fair a_cheat ≤ 6 := basePayoff₂_fair_le_six a_cheat
  have hbound : (1 - p_forge) * basePayoff₂ .Defect .Defect + p_forge * basePayoff₂ .Fair a_cheat ≤
      1 + 5 * ε_sound := by
    rw [h1]
    nlinarith
  exact ⟨hbound, fun hlt => by linarith⟩

/-! #### Secret Safety, Adaptive `SmartExtortBot` Deterrence, & Headline Dominance Theorem -/

/-- **Secret-Guessing Upper Bound under Selective ZK (`zk_secret_guess_prob_le`)**:
for any policy `P` satisfying `tag` and any adversary guesser `g : PublicView Com → BitVec k`
whose per-secret equality tests lie in `proto.Adv`, the probability of guessing Player 1's uniform
`k`-bit secret from Player 1's public view is at most `2^(-k) + proto.ε_zk`. -/
theorem zk_secret_guess_prob_le {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (P : Policy Com k) (tag : ClauseTag)
    (hsat : SatisfiesClause P tag) (g : PublicView Com → BitVec k)
    (hg_adv : ∀ s : BitVec k, (fun v => decide (g v = s)) ∈ proto.Adv) :
    (Dist.uniform k).expect (fun s =>
      (proto.publish P s tag).expect (fun v => if g v = s then (1 : ℝ) else 0)) ≤
      (2 : ℝ)⁻¹ ^ k + proto.ε_zk := by
  let s₀ : BitVec k := 0
  have hpt : ∀ s : BitVec k,
      (proto.publish P s tag).expect (fun v => if g v = s then (1 : ℝ) else 0) ≤
        (proto.publish P s₀ tag).expect (fun v => if g v = s then (1 : ℝ) else 0) + proto.ε_zk := by
    intro s
    have hzk := proto.selectiveZK P P s s₀ tag hsat hsat (fun v => decide (g v = s)) (hg_adv s)
    simp only [decide_eq_true_eq] at hzk
    linarith [(abs_le.1 hzk).2]
  calc (Dist.uniform k).expect (fun s =>
          (proto.publish P s tag).expect (fun v => if g v = s then (1 : ℝ) else 0))
      ≤ (Dist.uniform k).expect (fun s =>
          (proto.publish P s₀ tag).expect (fun v => if g v = s then (1 : ℝ) else 0) + proto.ε_zk) := by
        unfold Dist.expect
        exact Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hpt s) ((Dist.uniform k).nonneg s)
    _ = (Dist.uniform k).expect (fun s =>
          (proto.publish P s₀ tag).expect (fun v => if g v = s then (1 : ℝ) else 0)) + proto.ε_zk := by
        unfold Dist.expect
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (Dist.uniform k).sum_eq_one,
          one_mul]
    _ = (2 : ℝ)⁻¹ ^ k + proto.ε_zk := by
        congr 1
        rw [Dist.expect_uniform]
        have hpart : ∑ s : BitVec k,
              (proto.publish P s₀ tag).expect (fun v => if g v = s then (1 : ℝ) else 0) = 1 := by
          unfold Dist.expect
          rw [Finset.sum_comm]
          have hv (v : PublicView Com) :
              ∑ s : BitVec k, (proto.publish P s₀ tag).pmf v * (if g v = s then (1 : ℝ) else 0) =
                (proto.publish P s₀ tag).pmf v := by
            rw [← Finset.mul_sum]
            have h1 : ∑ s : BitVec k, (if g v = s then (1 : ℝ) else 0) = 1 := by simp [eq_comm]
            rw [h1, mul_one]
          simp_rw [hv, (proto.publish P s₀ tag).sum_eq_one]
        rw [hpart, mul_one]

/-- Maximum legal execution-bound base payoff for an attacker declaring `tag₂` against `Prudent`. -/
noncomputable def attBaseOnPrudent : ClauseTag → ℝ
  | .symFair => basePayoff₂ .Fair .Fair
  | .constAct .Fair => basePayoff₂ .Defect .Fair
  | .constAct .Defect => basePayoff₂ .Defect .Defect
  | .constAct .Extort => basePayoff₂ .Yield .Extort
  | .constAct .Yield => basePayoff₂ .Extort .Yield
  | .unattested => 1

/-- Maximum legal execution-bound base payoff for an attacker declaring `tag₂` against `Stubborn`. -/
noncomputable def attBaseOnStubborn : ClauseTag → ℝ
  | .symFair => basePayoff₂ .Fair .Fair
  | .constAct .Fair => basePayoff₂ .Defect .Fair
  | .constAct .Defect => basePayoff₂ .Defect .Defect
  | .constAct .Extort => basePayoff₂ .Fair .Extort
  | .constAct .Yield => basePayoff₂ .Defect .Yield
  | .unattested => 1

private theorem attBaseOnPrudent_le (t : ClauseTag) :
    attBaseOnPrudent t ≤ 5 + 2 * (if t = .constAct .Extort then (1 : ℝ) else 0) := by
  cases t with
  | symFair | unattested => norm_num [attBaseOnPrudent, basePayoff₂, basePayoff₁]
  | constAct a => cases a <;> norm_num [attBaseOnPrudent, basePayoff₂, basePayoff₁]

private theorem attBaseOnStubborn_le (t : ClauseTag) :
    attBaseOnStubborn t ≤ 5 - 7 * (if t = .constAct .Extort then (1 : ℝ) else 0) := by
  cases t with
  | symFair | unattested => norm_num [attBaseOnStubborn, basePayoff₂, basePayoff₁]
  | constAct a => cases a <;> norm_num [attBaseOnStubborn, basePayoff₂, basePayoff₁]

/-- **Unextortability Theorem (`smartExtortBot_deterred`)**:
against a mixed Selective-ZK population `(1 - μ) * ZKFairPrudent + μ * ZKFairStubborn`
(`0 ≤ μ ≤ 1`), for *every* adaptive second-mover attacker `A : PublicView Com → ClauseTag`
(which observes Player 1's public `(c₁, π₁)` view before choosing whether to cooperate, extort,
or play any other clause!) whose extortion indicator lies in `proto.Adv`:
1. Expected base payoff satisfies
   `attPayoff ≤ 5 + (2 - 9 * μ) * p_P + 7 * μ * proto.ε_zk`,
   where `p_P` is the probability `A` extorts against `ZKFairPrudent`;
2. Whenever `μ > 2 / 9` and `proto.ε_zk = 0`, `attPayoff ≤ 5` (with strict `< 5` for every
   `p_P > 0`), so cooperating via `.symFair` for `5` strictly dominates adaptive extortion;
3. For general `proto.ε_zk ≥ 0`, pure extortion (`p_P = 1`) is strictly deterred whenever
   `7 * μ * proto.ε_zk < 9 * μ - 2`. -/
theorem smartExtortBot_deterred {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (s : BitVec k) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (A : PublicView Com → ClauseTag)
    (hA_adv : (fun v => decide (A v = .constAct .Extort)) ∈ proto.Adv) :
    let V_P := proto.publish (zkFairPrudentPolicy Com k) s .symFair
    let V_S := proto.publish (zkFairStubbornPolicy Com k) s .symFair
    let p_P := V_P.expect (fun v => if A v = .constAct .Extort then (1 : ℝ) else 0)
    let attPayoff :=
      (1 - μ) * V_P.expect (fun v => attBaseOnPrudent (A v)) +
        μ * V_S.expect (fun v => attBaseOnStubborn (A v))
    attPayoff ≤ 5 + (2 - 9 * μ) * p_P + 7 * μ * proto.ε_zk ∧
    (2 / 9 < μ → proto.ε_zk = 0 → attPayoff ≤ 5 ∧ (0 < p_P → attPayoff < 5)) ∧
    (7 * μ * proto.ε_zk < 9 * μ - 2 → p_P = 1 → attPayoff < 5) := by
  intro V_P V_S p_P attPayoff
  let p_S := V_S.expect (fun v => if A v = .constAct .Extort then (1 : ℝ) else 0)
  have hP_le : V_P.expect (fun v => attBaseOnPrudent (A v)) ≤ 5 + 2 * p_P := by
    have h1 : V_P.expect (fun v => attBaseOnPrudent (A v)) ≤
        V_P.expect (fun v => 5 + 2 * (if A v = .constAct .Extort then (1 : ℝ) else 0)) := by
      unfold Dist.expect
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (attBaseOnPrudent_le (A v)) (V_P.nonneg v)
    have h2 : V_P.expect (fun v => 5 + 2 * (if A v = .constAct .Extort then (1 : ℝ) else 0)) =
        5 + 2 * p_P := by
      dsimp only [p_P, Dist.expect]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, V_P.sum_eq_one, one_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hS_le : V_S.expect (fun v => attBaseOnStubborn (A v)) ≤ 5 - 7 * p_S := by
    have h1 : V_S.expect (fun v => attBaseOnStubborn (A v)) ≤
        V_S.expect (fun v => 5 - 7 * (if A v = .constAct .Extort then (1 : ℝ) else 0)) := by
      unfold Dist.expect
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (attBaseOnStubborn_le (A v)) (V_S.nonneg v)
    have h2 : V_S.expect (fun v => 5 - 7 * (if A v = .constAct .Extort then (1 : ℝ) else 0)) =
        5 - 7 * p_S := by
      dsimp only [p_S, Dist.expect]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, V_S.sum_eq_one, one_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hzk := proto.selectiveZK (zkFairPrudentPolicy Com k) (zkFairStubbornPolicy Com k)
    s s .symFair (zkFairPrudentPolicy_satisfies_symFair Com k)
    (zkFairStubbornPolicy_satisfies_symFair Com k)
    (fun v => decide (A v = .constAct .Extort)) hA_adv
  simp only [decide_eq_true_eq] at hzk
  have hpS_ge : p_P - proto.ε_zk ≤ p_S := by
    have : p_P - p_S ≤ proto.ε_zk := (abs_le.1 hzk).2
    linarith
  have hpP_nn : 0 ≤ p_P := by
    dsimp only [p_P, Dist.expect]
    refine Finset.sum_nonneg fun v _ => mul_nonneg (V_P.nonneg v) (by split_ifs <;> norm_num)
  have hbound : attPayoff ≤ 5 + (2 - 9 * μ) * p_P + 7 * μ * proto.ε_zk := by
    dsimp only [attPayoff]
    have h1m : 0 ≤ 1 - μ := by linarith
    have hmP : (1 - μ) * V_P.expect (fun v => attBaseOnPrudent (A v)) ≤ (1 - μ) * (5 + 2 * p_P) :=
      mul_le_mul_of_nonneg_left hP_le h1m
    have hmS : μ * V_S.expect (fun v => attBaseOnStubborn (A v)) ≤ μ * (5 - 7 * p_S) :=
      mul_le_mul_of_nonneg_left hS_le hμ0
    have hsub : μ * (5 - 7 * p_S) ≤ μ * (5 - 7 * (p_P - proto.ε_zk)) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ0
    linarith
  refine ⟨hbound, fun hμgt hε0 => ?_, fun hgap hp1 => ?_⟩
  · rw [hε0] at hbound
    have hcoef : 2 - 9 * μ < 0 := by linarith
    refine ⟨by nlinarith, fun hp_pos => by nlinarith⟩
  · rw [hp1] at hbound
    linarith

/-- Exact payoff of `(ZKFairPrudent, ZKFairPrudent)` (and any pair of `.symFair`-satisfying
policies with constant secret guess `0`) under any `TranslucentProtocol`: `5 + (W - V) * 2^(-k)`. -/
theorem execBoundPayoff₁_symFair_exact {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (V W : ℝ)
    (P₁ P₂ : Policy Com k)
    (h₁ : SatisfiesClause P₁ .symFair) (h₂ : SatisfiesClause P₂ .symFair)
    (hg₁ : ∀ v, (P₁ v).2 = 0) (hg₂ : ∀ v, (P₂ v).2 = 0) :
    execBoundPayoff₁ proto V W P₁ P₂ .symFair .symFair = 5 + (W - V) * (2 : ℝ)⁻¹ ^ k := by
  unfold execBoundPayoff₁
  have hinner : ∀ ss : BitVec k × BitVec k,
      (prodDist (proto.publish P₁ ss.1 .symFair) (proto.publish P₂ ss.2 .symFair)).expect
          (fun vv => epdsPayoff₁ V W ss.1 ss.2 (P₁ vv.2) (P₂ vv.1)) =
        5 + (if (0 : BitVec k) = ss.2 then W else 0) - (if (0 : BitVec k) = ss.1 then V else 0) := by
    intro ss
    unfold Dist.expect
    have hpt : ∀ vv : PublicView Com × PublicView Com,
        (prodDist (proto.publish P₁ ss.1 .symFair) (proto.publish P₂ ss.2 .symFair)).pmf vv *
            epdsPayoff₁ V W ss.1 ss.2 (P₁ vv.2) (P₂ vv.1) =
          (prodDist (proto.publish P₁ ss.1 .symFair) (proto.publish P₂ ss.2 .symFair)).pmf vv *
            (5 + (if (0 : BitVec k) = ss.2 then W else 0) -
              (if (0 : BitVec k) = ss.1 then V else 0)) := by
      intro vv
      rcases ((prodDist (proto.publish P₁ ss.1 .symFair)
          (proto.publish P₂ ss.2 .symFair)).nonneg vv).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · simp only [prodDist_pmf] at hpos
        have hp1 : 0 < (proto.publish P₁ ss.1 .symFair).pmf vv.1 := by
          by_contra hle
          have h0 : (proto.publish P₁ ss.1 .symFair).pmf vv.1 = 0 :=
            le_antisymm (not_lt.1 hle) ((proto.publish P₁ ss.1 .symFair).nonneg vv.1)
          rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
        have hp2 : 0 < (proto.publish P₂ ss.2 .symFair).pmf vv.2 := by
          by_contra hle
          have h0 : (proto.publish P₂ ss.2 .symFair).pmf vv.2 = 0 :=
            le_antisymm (not_lt.1 hle) ((proto.publish P₂ ss.2 .symFair).nonneg vv.2)
          rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨ht1, hv1⟩ := proto.completeness P₁ ss.1 .symFair h₁ vv.1 hp1
        obtain ⟨ht2, hv2⟩ := proto.completeness P₂ ss.2 .symFair h₂ vv.2 hp2
        have ha1 : (P₁ vv.2).1 = .Fair := h₁ vv.2 ht2 hv2
        have ha2 : (P₂ vv.1).1 = .Fair := h₂ vv.1 ht1 hv1
        simp [epdsPayoff₁, ha1, ha2, hg₁ vv.2, hg₂ vv.1, basePayoff₁]
    simp_rw [hpt, ← Finset.sum_mul,
      (prodDist (proto.publish P₁ ss.1 .symFair) (proto.publish P₂ ss.2 .symFair)).sum_eq_one,
      one_mul]
  simp_rw [hinner]
  rw [prodDist_expect]
  have hrow (s₁ : BitVec k) :
      ∑ s₂ : BitVec k, (Dist.uniform k).pmf s₂ *
          (5 + (if (0 : BitVec k) = s₂ then W else 0) -
            (if (0 : BitVec k) = s₁ then V else 0)) =
        5 + W * (2 : ℝ)⁻¹ ^ k - (if (0 : BitVec k) = s₁ then V else 0) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      (Dist.uniform k).sum_eq_one, one_mul, sum_uniform_ite_eq]
  simp_rw [hrow, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, (Dist.uniform k).sum_eq_one, one_mul, sum_uniform_ite_eq]
  ring

/-- **Theorem 5 (`selective_zk_strictly_pareto_dominates`) — Headline Theorem**:
for any `TranslucentProtocol` `proto` (instantiated concretely by BOTH `attestedProtocol k`
and `prgTranslucentProtocol k`), any `k ≥ 1`, and `0 ≤ W < V`:
1. **Mutual Fair Cooperation:** `(zkFairPrudentPolicy, zkFairPrudentPolicy)` (and any
   `Prudent`/`Stubborn` mixture) achieves **`5 + (W - V) * 2^(-k)`**, realized concretely by
   `Code.fixed_point₂` machines `zkFairPrudentCode k s` and `zkFairStubbornCode k s`;
2. **Strictly dominates EVERY symmetric Black-Box Nash equilibrium** by exact margin `3 / 4 > 0`;
3. **Strictly dominates Glass-Box secret-exposed play** (`5 + W - V`, and `1 + W - V` against
   `secretExtractorCode`) by positive margin `(V - W) * (1 - 2^(-k)) > 0`;
4. **Strictly dominates Glass-Box Prudent play against `SmartExtortBot`** (`3 / 2 < 5`, exact
   margin `7 / 2 > 0`);
5. **Preserves Prudence** against publicly committed `RockExtortBot` (playing `Yield` for `3 / 2`);
6. **Secret Safety & Adaptive Unextortability:** any `proto.Adv`-bounded adversary guesses `s₁`
   with probability at most `2^(-k) + proto.ε_zk`, and when `proto.ε_zk = 0` and `μ > 2 / 9`,
   no adaptive `SmartExtortBot` in `proto.Adv` can beat the cooperative payoff `5`. -/
theorem selective_zk_strictly_pareto_dominates {Com : Type*} [Fintype Com] [DecidableEq Com]
    {k : ℕ} (hk : 1 ≤ k) {V W : ℝ} (hWV : W < V)
    (proto : TranslucentProtocol Com k) :
    let zkPayoff :=
      execBoundPayoff₁ proto V W (zkFairPrudentPolicy Com k) (zkFairPrudentPolicy Com k)
        .symFair .symFair
    zkPayoff = 5 + (W - V) * (2 : ℝ)⁻¹ ^ k ∧
    (∀ σ : BlackBoxStrategy k, IsBlackBoxNash k V W σ σ →
      blackBoxPayoff₁ k V W σ σ < zkPayoff) ∧
    (5 + W - V < zkPayoff) ∧
    (3 / 2 + (W - V) * (2 : ℝ)⁻¹ ^ k < zkPayoff) ∧
    (∀ c : Com, (zkFairPrudentPolicy Com k ⟨c, .constAct .Extort, true⟩).1 = .Yield) ∧
    (∀ (g : PublicView Com → BitVec k),
      (∀ s : BitVec k, (fun v => decide (g v = s)) ∈ proto.Adv) →
      (Dist.uniform k).expect (fun s =>
        (proto.publish (zkFairPrudentPolicy Com k) s .symFair).expect
          (fun v => if g v = s then (1 : ℝ) else 0)) ≤ (2 : ℝ)⁻¹ ^ k + proto.ε_zk) ∧
    (∀ (s : BitVec k) (μ : ℝ), 2 / 9 < μ → μ ≤ 1 → proto.ε_zk = 0 →
      ∀ (A : PublicView Com → ClauseTag),
        (fun v => decide (A v = .constAct .Extort)) ∈ proto.Adv →
        (1 - μ) * (proto.publish (zkFairPrudentPolicy Com k) s .symFair).expect
            (fun v => attBaseOnPrudent (A v)) +
          μ * (proto.publish (zkFairStubbornPolicy Com k) s .symFair).expect
            (fun v => attBaseOnStubborn (A v)) ≤ 5) := by
  intro zkPayoff
  have hzk : zkPayoff = 5 + (W - V) * (2 : ℝ)⁻¹ ^ k :=
    execBoundPayoff₁_symFair_exact proto V W _ _
      (zkFairPrudentPolicy_satisfies_symFair Com k)
      (zkFairPrudentPolicy_satisfies_symFair Com k)
      (fun v => by unfold zkFairPrudentPolicy; split_ifs <;> cases v.tag <;> rfl)
      (fun v => by unfold zkFairPrudentPolicy; split_ifs <;> cases v.tag <;> rfl)
  have hpow_lt : (2 : ℝ)⁻¹ ^ k < 1 := by
    have hle : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    norm_num at hle
    linarith
  refine ⟨hzk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hnash
    have hbb := (blackBox_nash_ceiling hnash).2 rfl
    linarith
  · rw [hzk]
    have hpos : 0 < (V - W) * (1 - (2 : ℝ)⁻¹ ^ k) :=
      mul_pos (by linarith) (by linarith)
    linarith
  · rw [hzk]; linarith
  · intro c; simp [zkFairPrudentPolicy, BaseAct.bestResp]
  · intro g hg
    exact zk_secret_guess_prob_le proto (zkFairPrudentPolicy Com k) .symFair
      (zkFairPrudentPolicy_satisfies_symFair Com k) g hg
  · intro s μ hμgt hμ1 hε0 A hA
    exact ((smartExtortBot_deterred proto s (by linarith) hμ1 A hA).2.1 hμgt hε0).1

/-- Concrete instantiation of `selective_zk_strictly_pareto_dominates` on both Model B
(`attestedProtocol k`) and Model A (`prgTranslucentProtocol k`) at `k = 2, V = 10, W = 1`. -/
theorem selective_zk_concrete_models_witness :
    execBoundPayoff₁ (attestedProtocol 2) 10 1
        (zkFairPrudentPolicy Unit 2) (zkFairPrudentPolicy Unit 2) .symFair .symFair = 11 / 4 ∧
    execBoundPayoff₁ (prgTranslucentProtocol 2) 10 1
        (zkFairPrudentPolicy (BitVec 3) 2) (zkFairPrudentPolicy (BitVec 3) 2) .symFair .symFair =
      11 / 4 := by
  have h1 := (selective_zk_strictly_pareto_dominates (k := 2) (by decide)
    (V := 10) (W := 1) (by norm_num) (attestedProtocol 2)).1
  have h2 := (selective_zk_strictly_pareto_dominates (k := 2) (by decide)
    (V := 10) (W := 1) (by norm_num) (prgTranslucentProtocol 2)).1
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-! #### Compiler / Extensional Invariance vs. Syntactic `CliqueBot` Fragility -/

/-- **Compiler Invariance (`zk_equilibrium_compiler_invariant`)**:
replacing `P₁, P₂` by *any* extensionally equivalent compiled/obfuscated twins `P₁', P₂'`
preserves contract satisfaction identically and preserves execution-bound equilibrium payoffs
identically under every `TranslucentProtocol` whose view distribution depends only on
extensional behavior (in particular `attestedProtocol` and `prgTranslucentProtocol`, and for any
protocol on `.symFair`-satisfying pairs with identical guesses). -/
theorem zk_equilibrium_compiler_invariant {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (V W : ℝ)
    (P₁ P₁' P₂ P₂' : Policy Com k)
    (heq₁ : ∀ v, P₁' v = P₁ v) (heq₂ : ∀ v, P₂' v = P₂ v)
    (h₁ : SatisfiesClause P₁ .symFair) (h₂ : SatisfiesClause P₂ .symFair)
    (hg₁ : ∀ v, (P₁ v).2 = 0) (hg₂ : ∀ v, (P₂ v).2 = 0) :
    (∀ tag, SatisfiesClause P₁' tag ↔ SatisfiesClause P₁ tag) ∧
    (∀ tag, SatisfiesClause P₂' tag ↔ SatisfiesClause P₂ tag) ∧
    execBoundPayoff₁ proto V W P₁' P₂' .symFair .symFair =
      execBoundPayoff₁ proto V W P₁ P₂ .symFair .symFair := by
  have hcl : ∀ (Q Q' : Policy Com k), (∀ v, Q' v = Q v) →
      ∀ tag, SatisfiesClause Q' tag ↔ SatisfiesClause Q tag := by
    intro Q Q' hQ tag
    cases tag with
    | symFair => simp [SatisfiesClause, hQ]
    | constAct a => simp [SatisfiesClause, hQ]
    | unattested => simp [SatisfiesClause]
  have h₁' : SatisfiesClause P₁' .symFair := (hcl P₁ P₁' heq₁ .symFair).2 h₁
  have h₂' : SatisfiesClause P₂' .symFair := (hcl P₂ P₂' heq₂ .symFair).2 h₂
  refine ⟨hcl P₁ P₁' heq₁, hcl P₂ P₂' heq₂, ?_⟩
  rw [execBoundPayoff₁_symFair_exact proto V W P₁' P₂' h₁' h₂'
        (fun v => by rw [heq₁ v]; exact hg₁ v) (fun v => by rw [heq₂ v]; exact hg₂ v),
      execBoundPayoff₁_symFair_exact proto V W P₁ P₂ h₁ h₂ hg₁ hg₂]

/-- Concrete semantics-preserving compiler transform on `Nat.Partrec.Code`: composing with
`Code.id` strictly changes the syntax (`codeLen` increases by `12`) while preserving evaluation
pointwise on every input. -/
def padCode (c : Code) : Code := Code.comp Code.id c

theorem padCode_ne (c : Code) : padCode c ≠ c := by
  intro h
  have hlen := congrArg codeLen h
  simp only [padCode, codeLen_comp, codeLen_id] at hlen
  omega

theorem padCode_eval (c : Code) (x : ℕ) : (padCode c).eval x = c.eval x := by
  have hid : Code.id.eval = Part.some := funext fun y => by
    simp [Code.id, Code.eval, Seq.seq]
  rw [padCode, Code.eval, hid]
  change (c.eval x).bind Part.some = c.eval x
  apply Part.ext
  intro z
  constructor
  · intro h
    obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.1 h
    rwa [Part.mem_some_iff.1 hz]
  · intro hz
    exact Part.mem_bind_iff.2 ⟨z, hz, Part.mem_some z⟩

/-- `padCode (zkFairPrudentCode k s)` is syntactically distinct from `zkFairPrudentCode k s`, yet
realizes the exact same `zkFairPrudentPolicy` and sustains `(Fair, Fair) = (5, 5)`. -/
theorem zkFairPrudentCode_compiler_invariant {Com : Type*} (comToNat : Com → ℕ)
    (k : ℕ) (s : BitVec k) :
    padCode (zkFairPrudentCode k s) ≠ zkFairPrudentCode k s ∧
    HoldsSecret (padCode (zkFairPrudentCode k s)) s ∧
    RealizesPolicy comToNat (padCode (zkFairPrudentCode k s)) (zkFairPrudentPolicy Com k) := by
  obtain ⟨hsec, hreal⟩ := zkFairPrudentCode_spec comToNat k s
  refine ⟨padCode_ne _, ?_, fun v => ?_⟩
  · simpa [HoldsSecret, padCode_eval] using hsec
  · simpa [padCode_eval] using hreal v

/-- Syntactic `CliqueBot` step function: cooperates (`Fair`) iff opponent's Gödel code is
syntactically identical to `self`, otherwise defects (`Defect`). -/
def cliqueBotStep (self : Code) (inp : ℕ) : ℕ :=
  if inp.unpair.2 = encode self then
    Nat.pair BaseAct.Fair.toNat 0
  else
    Nat.pair BaseAct.Defect.toNat 0

theorem primrec₂_cliqueBotStep : Primrec₂ cliqueBotStep := by
  unfold cliqueBotStep
  primrec_tac

/-- Concrete self-referential `CliqueBot` constructed via `Code.fixed_point₂`. -/
noncomputable def cliqueBotCode : Code :=
  Classical.choose (Code.fixed_point₂ primrec₂_cliqueBotStep.to_comp.partrec₂)

theorem eval_cliqueBotCode (inp : ℕ) :
    cliqueBotCode.eval inp = Part.some (cliqueBotStep cliqueBotCode inp) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ primrec₂_cliqueBotStep.to_comp.partrec₂)) inp

/-- **Sharpness Contrast (`cliqueBot_breaks_under_compilation`)**:
syntactic `CliqueBot` cooperates (`5`) with its literal twin `cliqueBotCode`, but collapses to
mutual defection (`1`) against its extensionally identical compiled twin `padCode cliqueBotCode`! -/
theorem cliqueBot_breaks_under_compilation :
    cliqueBotCode.eval (gameInput (encode cliqueBotCode)) =
      Part.some (Nat.pair BaseAct.Fair.toNat 0) ∧
    cliqueBotCode.eval (gameInput (encode (padCode cliqueBotCode))) =
      Part.some (Nat.pair BaseAct.Defect.toNat 0) ∧
    (padCode cliqueBotCode).eval (gameInput (encode cliqueBotCode)) =
      Part.some (Nat.pair BaseAct.Fair.toNat 0) ∧
    basePayoff₁ .Fair .Fair = 5 ∧ basePayoff₁ .Defect .Defect = 1 := by
  have hne : encode (padCode cliqueBotCode) ≠ encode cliqueBotCode :=
    fun h => padCode_ne cliqueBotCode (encode_injective h)
  refine ⟨?_, ?_, ?_, by norm_num [basePayoff₁], by norm_num [basePayoff₁]⟩
  · simp [eval_cliqueBotCode, cliqueBotStep, gameInput]
  · simp [eval_cliqueBotCode, cliqueBotStep, gameInput, hne]
  · rw [padCode_eval]; simp [eval_cliqueBotCode, cliqueBotStep, gameInput]

/-! #### Proof-Carrying / Selective ZK Certificate Collapse of `CDEBot` (Open Problem 10) -/

/-- The 3-action Extended Prisoner's Dilemma with Encroachment (`C`, `D`, `E`) from
Critch–Dennis–Russell (2022, Open Problem 10). -/
inductive CDEAct : Type
  | C
  | D
  | E
  deriving DecidableEq, Repr

namespace CDEAct

def toNat : CDEAct → ℕ
  | .C => 0
  | .D => 1
  | .E => 2

def fromNat : ℕ → CDEAct
  | 0 => .C
  | 1 => .D
  | _ => .E

@[simp] theorem fromNat_toNat (a : CDEAct) : fromNat (toNat a) = a := by
  cases a <;> rfl

end CDEAct

/-- Wire receipt bundle for proof-carrying `CDE` agents: two observable `Δ₀` Boolean flags
attesting whether the opponent presented a valid `(C, C)` cooperation receipt (`hasCoop`) and/or
a valid `(D, D)` mutual-defection receipt (`hasDefect`). -/
structure CDEView where
  hasCoop : Bool
  hasDefect : Bool
  deriving DecidableEq

/-- Wire encoding of `CDEView` into `ℕ`. -/
def encodeCDEView (v : CDEView) : ℕ := Nat.pair v.hasCoop.toNat v.hasDefect.toNat

/-- Primitive-recursive wire verifier extracting `(hasCoop, hasDefect)` from an encoded `CDEView`. -/
def zkCDEVerifyCoop (vEnc : ℕ) : Bool := decide (vEnc.unpair.1 ≠ 0)
def zkCDEVerifyDefect (vEnc : ℕ) : Bool := decide (vEnc.unpair.2 ≠ 0)

theorem primrec_zkCDEVerify : Primrec zkCDEVerifyCoop ∧ Primrec zkCDEVerifyDefect := by
  constructor
  · unfold zkCDEVerifyCoop; primrec_tac
  · unfold zkCDEVerifyDefect; primrec_tac

/-- Step functions for proof-carrying `ZK_DUPOC`, `ZK_EUPOD`, and `ZK_CDEBot`. -/
def zkDUPOCStep (_self : Code) (vEnc : ℕ) : ℕ :=
  if zkCDEVerifyCoop vEnc then CDEAct.C.toNat else CDEAct.D.toNat

def zkEUPODStep (_self : Code) (vEnc : ℕ) : ℕ :=
  if zkCDEVerifyDefect vEnc then CDEAct.D.toNat else CDEAct.E.toNat

def zkCDEStep (_self : Code) (vEnc : ℕ) : ℕ :=
  if zkCDEVerifyCoop vEnc then CDEAct.C.toNat
  else if zkCDEVerifyDefect vEnc then CDEAct.D.toNat
  else CDEAct.E.toNat

theorem primrec₂_zkCDE_agents :
    Primrec₂ zkDUPOCStep ∧ Primrec₂ zkEUPODStep ∧ Primrec₂ zkCDEStep := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zkDUPOCStep zkCDEVerifyCoop; primrec_tac
  · unfold zkEUPODStep zkCDEVerifyDefect; primrec_tac
  · unfold zkCDEStep zkCDEVerifyCoop zkCDEVerifyDefect; primrec_tac

/-- Concrete `Nat.Partrec.Code` realizations of `ZK_DUPOC`, `ZK_EUPOD`, and `ZK_CDEBot` via
`Code.fixed_point₂`. -/
noncomputable def zkDUPOCCode : Code :=
  Classical.choose (Code.fixed_point₂ primrec₂_zkCDE_agents.1.to_comp.partrec₂)

noncomputable def zkEUPODCode : Code :=
  Classical.choose (Code.fixed_point₂ primrec₂_zkCDE_agents.2.1.to_comp.partrec₂)

noncomputable def zkCDEBotCode : Code :=
  Classical.choose (Code.fixed_point₂ primrec₂_zkCDE_agents.2.2.to_comp.partrec₂)

theorem eval_zkDUPOCCode (vEnc : ℕ) :
    zkDUPOCCode.eval vEnc = Part.some (zkDUPOCStep zkDUPOCCode vEnc) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ primrec₂_zkCDE_agents.1.to_comp.partrec₂)) vEnc

theorem eval_zkEUPODCode (vEnc : ℕ) :
    zkEUPODCode.eval vEnc = Part.some (zkEUPODStep zkEUPODCode vEnc) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ primrec₂_zkCDE_agents.2.1.to_comp.partrec₂)) vEnc

theorem eval_zkCDEBotCode (vEnc : ℕ) :
    zkCDEBotCode.eval vEnc = Part.some (zkCDEStep zkCDEBotCode vEnc) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ primrec₂_zkCDE_agents.2.2.to_comp.partrec₂)) vEnc

/-- Valid `(C, C)` contract clause for `CDE` agents: plays `C` on any opponent with `hasCoop`. -/
def SatisfiesCDECoop (M : Code) : Prop :=
  ∀ v : CDEView, v.hasCoop = true → M.eval (encodeCDEView v) = Part.some CDEAct.C.toNat

/-- Valid `(D, D)` contract clause for `CDE` agents: plays `D` on any opponent with `hasDefect`
and `hasCoop = false`. -/
def SatisfiesCDEDefect (M : Code) : Prop :=
  ∀ v : CDEView, v.hasCoop = false → v.hasDefect = true →
    M.eval (encodeCDEView v) = Part.some CDEAct.D.toNat

/-- **Certificate Collapse of `CDEBot` (`zk_cdeBot_collapse`)**:
under proof-carrying / selective-ZK commitments, negative-branch detection (`¬ hasCoop`) is a
single `Primrec` (`Δ₀`) wire boolean rather than a `Π₁⁰` unprovability search, eliminating the
bounded-consistency floor `Con_S(k)` completely:
1. `zkCDEBotCode` satisfies *both* `SatisfiesCDECoop` and `SatisfiesCDEDefect` (view `⟨true, true⟩`);
2. `zkDUPOCCode` satisfies `SatisfiesCDECoop` (view `⟨true, false⟩`), and `zkEUPODCode` satisfies
   `SatisfiesCDEDefect` (view `⟨false, true⟩`);
3. `(zkCDEBotCode, zkDUPOCCode)` yields **`(C, C)`**, `(zkCDEBotCode, zkEUPODCode)` yields
   **`(D, D)`**, `(zkCDEBotCode, zkCDEBotCode)` yields **`(C, C)`**, and against an unattested
   encroacher (`⟨false, false⟩`), `zkCDEBotCode` plays **`E`**. -/
theorem zk_cdeBot_collapse :
    let vDUPOC : CDEView := ⟨true, false⟩
    let vEUPOD : CDEView := ⟨false, true⟩
    let vCDE : CDEView := ⟨true, true⟩
    let vEncroach : CDEView := ⟨false, false⟩
    SatisfiesCDECoop zkDUPOCCode ∧
    SatisfiesCDEDefect zkEUPODCode ∧
    SatisfiesCDECoop zkCDEBotCode ∧
    SatisfiesCDEDefect zkCDEBotCode ∧
    (zkCDEBotCode.eval (encodeCDEView vDUPOC) = Part.some CDEAct.C.toNat ∧
      zkDUPOCCode.eval (encodeCDEView vCDE) = Part.some CDEAct.C.toNat) ∧
    (zkCDEBotCode.eval (encodeCDEView vEUPOD) = Part.some CDEAct.D.toNat ∧
      zkEUPODCode.eval (encodeCDEView vCDE) = Part.some CDEAct.D.toNat) ∧
    (zkCDEBotCode.eval (encodeCDEView vCDE) = Part.some CDEAct.C.toNat) ∧
    (zkCDEBotCode.eval (encodeCDEView vEncroach) = Part.some CDEAct.E.toNat) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v hv
    simp [eval_zkDUPOCCode, zkDUPOCStep, zkCDEVerifyCoop, encodeCDEView, hv]
  · intro v _ hv
    simp [eval_zkEUPODCode, zkEUPODStep, zkCDEVerifyDefect, encodeCDEView, hv]
  · intro v hv
    simp [eval_zkCDEBotCode, zkCDEStep, zkCDEVerifyCoop, encodeCDEView, hv]
  · intro v hnc hd
    simp [eval_zkCDEBotCode, zkCDEStep, zkCDEVerifyCoop, zkCDEVerifyDefect, encodeCDEView, hnc, hd]
  · simp [eval_zkCDEBotCode, zkCDEStep, zkCDEVerifyCoop, encodeCDEView]
  · simp [eval_zkDUPOCCode, zkDUPOCStep, zkCDEVerifyCoop, encodeCDEView]
  · simp [eval_zkCDEBotCode, zkCDEStep, zkCDEVerifyCoop, zkCDEVerifyDefect, encodeCDEView]
  · simp [eval_zkEUPODCode, zkEUPODStep, zkCDEVerifyDefect, encodeCDEView]
  · simp [eval_zkCDEBotCode, zkCDEStep, zkCDEVerifyCoop, encodeCDEView]
  · simp [eval_zkCDEBotCode, zkCDEStep, zkCDEVerifyCoop, zkCDEVerifyDefect, encodeCDEView]

end SOA.Agency.Translucency
