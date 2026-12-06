import SOA.Bounded.Dist
import SOA.Bounded.TimeBoundedMDL
import SOA.Solomonoff.Tactic
import SOA.Agency.Nash
import SOA.Logic.ProvabilityLogic
import SOA.Agency.OpenSource.CDEBot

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
* **Commitments (`CommitmentScheme`, `KeyedCommitmentScheme`, `PerfectlyBinding`,
  `StatisticallyBinding`, `ComputationallyBinding`, `StatisticallyHiding`,
  `ComputationallyHiding`)**:
  unified unkeyed and keyed/salted commitment interfaces, inhabited concretely by `otpCommitment`,
  the unconditionally perfectly binding, step-bounded Naor-parity commitments
  `naorParityCommitment` / `naorVecCommitment`, and the Plonky3/BCS-faithful Random-Oracle salted
  hash commitment `roSaltedCommitment` (strictly compressing with `1`-query honest `commit` and
  adaptive `Q`-query birthday collision resistance `((Q + 2) * (Q + 1) / 2) / 2^cLen`).
* **Zero-Knowledge Arguments of Knowledge & Translucent Protocols (`NIZKSystem`,
  `naorCutAndChooseNIZK`, `TranslucentProtocol`, `naorTranslucentProtocol`,
  `CDETranslucentProtocol`, `naorCDEProtocol`)**:
  SNARK-faithful computable NP relations `rel : Stmt → Wit → Bool`, computable randomized provers,
  computable verifiers (zero `Classical.decide` oracles), and public-coin / $\Sigma$-protocol
  adaptive knowledge soundness (`ε_know`) with an explicit straight-line commitment-trapdoor
  witness extractor `naorStraightExtract` achieving `ε_know = 1 / 2^t` and `ε_zk = 0` against
  3-step `runTape` distinguishers.
* **The Strategic Encounter $G_{\mathrm{EPDS}}(k, V, W)$ (`BaseAct`, `basePayoff₁`,
  `epdsPayoff₁`)**:
  Extortionate Prisoner's Dilemma with a `k`-bit private secret channel (`Fair`, `Defect`,
  `Extort`, `Yield`) where `Defect` strictly dominates `Fair`, `Yield` is the unique strict
  best response to `Extort`, and `Extort` is the unique strict best response to `Yield`.
* **Self-Referential `Code` Agents (`zkFairPrudentCode`, `zkFairStubbornCode`,
  `secretExtractorCode`, `cliqueBotCode`, `zkCDEBotCode`, `zkDUPOCCode`, `zkEUPODCode`)**:
  constructed via `Nat.Partrec.Code.fixed_point₂` and `primrec_tac` / `computable_tac`.

## Main theorems

1. `statisticallyBinding_add_statisticallyHiding_ge_one`,
   `no_simultaneous_perfect_binding_and_statistical_hiding`, and
   `roSaltedCommitment_compressing_and_computationallyBinding`:
   no unkeyed commitment scheme on `≥ 2` messages can simultaneously achieve statistical binding
   `ε_bind` and statistical hiding `ε_hide` with `ε_bind + ε_hide < 1`; sharpness is witnessed by
   `otpCommitment`, `naorParityCommitment` / `naorVecCommitment` (perfect binding + exact `0`-hiding
   against 3-step `runTape` tests, broken at 4 steps with advantage `1`), and compressing
   `roSaltedCommitment` (`1`-query honest commit vs adaptive `Q`-query RO birthday bound
   `((Q + 2) * (Q + 1) / 2) / 2^cLen`).
2. `blackBox_nash_ceiling`:
   in every Black-Box Bayesian Nash equilibrium of $G_{\mathrm{EPDS}}(k, V, W)$, `Fair` receives
   probability `0`, average utility is at most `17 / 4 + (W - V) * 2^(-k)`, and every symmetric
   equilibrium earns at most `17 / 4 + (W - V) * 2^(-k)` — attained sharply by `(Extort, Yield)`.
3. `glassBox_code_secret_extraction`, `glassBox_guessBlind_nash_forces_full_leakage`,
   `glassBox_lobian_extortion_ceiling`, `glassBox_gl_lobian_extortion`, and
   `glassBox_mixed_population_extorted`:
   in Full Glass-Box open-source play, `secretExtractorCode` extracts `s₁` with probability `1`
   (pushing Player 1 to `≤ 1 + W - V`), every guess-blind Nash equilibrium pays full leakage `-V`,
   and even at `V = 0` Löbian `SmartExtortBot` (instantiated directly over Gödel–Löb provability
   logic `SOA.Logic.ProvabilityLogic.GLDerivable` via `glLobProvability`) extorts every prudent
   Glass-Box agent down to `3 / 2 < 5`.
4. `hollow_commitment_attack_without_exec_binding`, `exec_binding_defeats_hollow_attack`, and
   `crypto_epds_exec_binding_defeats_hollow_attack`:
   without runtime execution binding (`π^exec`), `HollowDefectBot` passes contract verification
   and collects the sucker payoff `6 > 5`; with 2-round NIZK knowledge soundness + commitment
   binding, explicit witness extraction + collision reduction bounds bait-and-switch forgery by
   `ε_know_c + ε_know_e + ε_bind` (`2 / 2^t` under `naorCutAndChooseNIZK t` + `naorVecCommitment`),
   capping expected payoff at `1 + 5 * (2 * ε_know + ε_bind) < 5`.
5. `selective_zk_strictly_pareto_dominates`, `smartExtortBot_deterred`,
   `zk_equilibrium_compiler_invariant`, `cliqueBot_breaks_under_compilation`,
   `zk_cdeBot_collapse`, `zk_cdeBot_hollow_attack_vs_exec_binding`, `zk_cdeBot_secret_safety`,
   `zk_cdeBot_concrete_models_witness`, and `zk_cdeBot_compiler_invariant`:
   Selective ZK sustains `(Fair, Fair) = 5 + (W - V) * 2^(-k)`, deters adaptive `SmartExtortBot`
   once `μ > 2 / 9`, is invariant under `padCode` compilation, and resolves the 3-action `CDEBot`
   problem (`SOA.Agency.OpenSource.CDEBot.Action3`, `epdPayoff`) via computable 2-round
   `KeyedCommitmentScheme` + `NIZKSystem` transcripts with `2 * ε_know + ε_bind` adversarial
   knowledge-extraction soundness, cryptographic secret hiding, and `padCode` compiler invariance.
-/

namespace SOA.Agency.Translucency

open Finset Real Encodable Denumerable SOA.Bounded SOA.Agency
open SOA.Logic.ProvabilityLogic SOA.Agency.OpenSource.CDEBot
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

theorem prodDist_expect_eq (X : Bounded.Dist α) (Y : Bounded.Dist β) (f : α × β → ℝ) :
    (prodDist X Y).expect f = X.expect (fun a => Y.expect (fun b => f (a, b))) :=
  prodDist_expect X Y f

theorem dist_expect_ite_mem (D : Bounded.Dist α) (A : Finset α) [DecidablePred (· ∈ A)] :
    D.expect (fun x => if x ∈ A then (1 : ℝ) else 0) = D.probSet A := by
  have hb := Dist.expect_boole D (· ∈ A)
  have hflt : univ.filter (· ∈ A) = A := by ext x; simp
  rwa [hflt] at hb

theorem probSet_le_trans_of_imp (D : Bounded.Dist α) (A : Finset α)
    {p : α → Prop} {inst : DecidablePred p} {B : ℝ}
    (hred : D.probSet (@Finset.filter α p inst univ) ≤ B)
    (h : ∀ x ∈ A, p x) :
    D.probSet A ≤ B :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => (@Finset.mem_filter α p inst univ x).2 ⟨Finset.mem_univ x, h x hx⟩)
    fun x _ _ => D.nonneg x).trans hred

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

/-! #### Vectorized Naor Commitments, Keyed / Salted Commitments, & `ComputationallyBinding` -/

/-- Computable construction of `BitVec n` from its bit function `Fin n → Bool`. -/
def bitVecOfFn {n : ℕ} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE ((List.finRange n).map f)).cast (by simp)

@[simp] theorem getLsbD_bitVecOfFn {n : ℕ} (f : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (bitVecOfFn f).getLsbD i = f ⟨i, hi⟩ := by
  rw [bitVecOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [hi])]
  simp [List.getElem_finRange]

@[simp] theorem getElem_bitVecOfFn {n : ℕ} (f : Fin n → Bool) (i : ℕ) (hi : i < n) :
    (bitVecOfFn f)[i] = f ⟨i, hi⟩ := by
  rw [← BitVec.getLsbD_eq_getElem hi, getLsbD_bitVecOfFn f i hi]

/-- Computable equivalence `BitVec a × BitVec b ≃ BitVec (a + b)`. -/
def bitVecProdEquiv (a b : ℕ) : BitVec a × BitVec b ≃ BitVec (a + b) where
  toFun p := bitVecOfFn fun i : Fin (a + b) =>
    if i.val < a then p.1.getLsbD i.val else p.2.getLsbD (i.val - a)
  invFun z :=
    (bitVecOfFn fun i : Fin a => z.getLsbD i.val,
     bitVecOfFn fun j : Fin b => z.getLsbD (a + j.val))
  left_inv p := by
    rcases p with ⟨x, y⟩
    ext i hi
    · dsimp only
      rw [getElem_bitVecOfFn _ i hi, ← BitVec.getLsbD_eq_getElem hi,
        getLsbD_bitVecOfFn _ i (by omega)]
      simp [hi]
    · dsimp only
      rw [getElem_bitVecOfFn _ i hi, ← BitVec.getLsbD_eq_getElem hi,
        getLsbD_bitVecOfFn _ (a + i) (by omega)]
      have hnot : ¬ (a + i < a) := by omega
      simp [hnot]
  right_inv z := by
    ext i hi
    dsimp only
    rw [getElem_bitVecOfFn _ i hi]
    by_cases hlt : i < a
    · simp only [hlt, ↓reduceIte]
      rw [getLsbD_bitVecOfFn _ i hlt, BitVec.getLsbD_eq_getElem hi]
    · have hge : a ≤ i := Nat.le_of_not_lt hlt
      have hsub : i - a < b := by omega
      simp only [hlt, ↓reduceIte]
      rw [getLsbD_bitVecOfFn _ (i - a) hsub, Nat.add_sub_of_le hge, BitVec.getLsbD_eq_getElem hi]

/-- Computable flat bit-packing equivalence `(Fin m → BitVec b) ≃ BitVec (m * b)` storing coordinate
`i`'s `j`-th bit at flat bit index `i * b + j`. -/
def finPiBitVecEquiv (m b : ℕ) : (Fin m → BitVec b) ≃ BitVec (m * b) where
  toFun f :=
    if hb : b = 0 then
      (0#0).cast (by simp [hb])
    else
      bitVecOfFn fun idx : Fin (m * b) =>
        have hlt : idx.val / b < m :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b m]; exact idx.isLt)
        (f ⟨idx.val / b, hlt⟩).getLsbD (idx.val % b)
  invFun v i := bitVecOfFn fun j : Fin b => v.getLsbD (i.val * b + j.val)
  left_inv f := by
    funext i
    ext j hj
    have hb : b ≠ 0 := by omega
    have hidx : i.val * b + j < m * b := by
      have h1 : (i.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b i.isLt
      have h2 : i.val * b + j < (i.val + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    dsimp only
    simp only [hb, ↓reduceDIte]
    rw [getElem_bitVecOfFn _ j hj, getLsbD_bitVecOfFn _ (i.val * b + j) hidx]
    have hdiv : (i.val * b + j) / b = i.val := by
      rw [Nat.mul_comm i.val b, Nat.mul_add_div (Nat.pos_of_ne_zero hb), Nat.div_eq_of_lt hj,
        Nat.add_zero]
    have hmod : (i.val * b + j) % b = j := by
      rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hfin : (⟨(i.val * b + j) / b,
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b m]; exact hidx)⟩ : Fin m) = i :=
      Fin.ext hdiv
    rw [hfin, hmod, BitVec.getLsbD_eq_getElem hj]
  right_inv v := by
    ext idx hidx
    by_cases hb : b = 0
    · subst hb; simp at hidx
    · dsimp only
      simp only [hb, ↓reduceDIte]
      rw [getElem_bitVecOfFn _ idx hidx]
      have hmod : idx % b < b := Nat.mod_lt idx (Nat.pos_of_ne_zero hb)
      rw [getLsbD_bitVecOfFn _ (idx % b) hmod]
      have heq : idx / b * b + idx % b = idx := by
        rw [Nat.mul_comm (idx / b) b, Nat.div_add_mod]
      simp only [heq, BitVec.getLsbD_eq_getElem hidx]

/-- Computable 3-bit XOR parity `b₀ ⊕ b₁ ⊕ b₂`, acting as the commitment-opening trapdoor for
`naorParityCommitment` (`false` on even parity, `true` on odd parity). -/
def parityBit (c : BitVec 3) : Bool :=
  bne (bne (c.getLsbD 0) (c.getLsbD 1)) (c.getLsbD 2)

@[simp] theorem parityBit_naorCommit (b : Bool) (r : BitVec 2) :
    parityBit (naorParityCommitment.commit b r) = b := by
  cases b
  · exact parity_xor_parityPRG r
  · exact parity_xor_shiftedParityPRG r

theorem parityBit_xor (a b : BitVec 3) :
    parityBit (a ^^^ b) = bne (parityBit a) (parityBit b) := by
  revert a b; decide

/-- $\mathbb{F}_2$-linear homomorphism of `naorParityCommitment`: XORing two commitments commits
to the XOR (`bne`) of their bits under the XOR of their seeds! -/
theorem naorCommit_hom (b₁ b₂ : Bool) (r₁ r₂ : BitVec 2) :
    naorParityCommitment.commit (bne b₁ b₂) (r₁ ^^^ r₂) =
      naorParityCommitment.commit b₁ r₁ ^^^ naorParityCommitment.commit b₂ r₂ := by
  revert b₁ b₂ r₁ r₂; decide

/-- Coordinatewise `TapeBoundedAdv 3` class on `(ι → BitVec 3)`: every single-coordinate slice
obtained by fixing all other coordinates belongs to `TapeBoundedAdv 3`. -/
def CoordTapeBoundedAdv3 (ι : Type*) [DecidableEq ι] : Set ((ι → BitVec 3) → Bool) :=
  {D | ∀ (i : ι) (cfg : ι → BitVec 3),
    (fun c : BitVec 3 => D (Function.update cfg i c)) ∈ TapeBoundedAdv 3}

/-- **Multi-Slot Hybrid Indistinguishability Lemma (`naorVec_hybrid_expect_eq`)**:
across any finite index set `ι` of independent `naorParityCommitment` slots, any distinguisher
`D ∈ CoordTapeBoundedAdv3 ι` has **exact `0`** distinguishing advantage between any two committed
bit vectors `b₁, b₂ : ι → Bool`. -/
theorem naorVec_hybrid_expect_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ b₂ : ι → Bool) {D : (ι → BitVec 3) → Bool} (hD : D ∈ CoordTapeBoundedAdv3 ι) :
    ((uniformDist (ι → BitVec 2)).map
        (fun r i => naorParityCommitment.commit (b₁ i) (r i))).expect
        (fun cs => if D cs then (1 : ℝ) else 0) =
      ((uniformDist (ι → BitVec 2)).map
        (fun r i => naorParityCommitment.commit (b₂ i) (r i))).expect
        (fun cs => if D cs then (1 : ℝ) else 0) := by
  -- Single-coordinate swap equality via fiber decomposition over `Function.update r i₀ 0`
  have hstep : ∀ (f : ι → Bool) (i₀ : ι) (v₁ v₂ : Bool),
      ((uniformDist (ι → BitVec 2)).map
          (fun r i => naorParityCommitment.commit (Function.update f i₀ v₁ i) (r i))).expect
          (fun cs => if D cs then (1 : ℝ) else 0) =
        ((uniformDist (ι → BitVec 2)).map
          (fun r i => naorParityCommitment.commit (Function.update f i₀ v₂ i) (r i))).expect
          (fun cs => if D cs then (1 : ℝ) else 0) := by
    intro f i₀ v₁ v₂
    rw [Dist.expect_map, Dist.expect_map]
    let base (r : ι → BitVec 2) : ι → BitVec 2 := Function.update r i₀ 0
    have hrewrite (v : Bool) :
        (uniformDist (ι → BitVec 2)).expect
            (fun r => if D (fun i => naorParityCommitment.commit
              (Function.update f i₀ v i) (r i)) then (1 : ℝ) else 0) =
          ∑ r₀ ∈ univ.filter (fun r₀ : ι → BitVec 2 => r₀ i₀ = 0),
            ((Fintype.card (ι → BitVec 2) : ℝ)⁻¹ * 4) *
              (naorParityCommitment.commitDist v).expect
                (fun c => if D (Function.update
                  (fun i => naorParityCommitment.commit (f i) (r₀ i)) i₀ c) then (1 : ℝ) else 0) := by
      simp_rw [CommitmentScheme.commitDist, Dist.expect_map]
      unfold Dist.expect
      simp_rw [uniformDist_pmf]
      have hpart : (univ : Finset (ι → BitVec 2)) =
          (univ.filter (fun r₀ : ι → BitVec 2 => r₀ i₀ = 0)).biUnion
            (fun r₀ => univ.image fun s : BitVec 2 => Function.update r₀ i₀ s) := by
        ext r
        simp only [mem_univ, mem_biUnion, mem_filter, mem_image, true_and, true_iff]
        refine ⟨Function.update r i₀ 0, by simp, r i₀, ?_⟩
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj]
      have hdisj : ∀ r₁ ∈ univ.filter (fun r₀ : ι → BitVec 2 => r₀ i₀ = 0),
          ∀ r₂ ∈ univ.filter (fun r₀ : ι → BitVec 2 => r₀ i₀ = 0), r₁ ≠ r₂ →
          Disjoint (univ.image fun s : BitVec 2 => Function.update r₁ i₀ s)
            (univ.image fun s : BitVec 2 => Function.update r₂ i₀ s) := by
        intro r₁ hr₁ r₂ hr₂ hne
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.1 hx₁
        obtain ⟨s₂, _, heq⟩ := Finset.mem_image.1 hx₂
        apply hne
        funext j
        by_cases hj : j = i₀
        · subst hj
          rw [(Finset.mem_filter.1 hr₁).2, (Finset.mem_filter.1 hr₂).2]
        · have := congrFun heq j
          simpa [hj] using this.symm
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      have hinj : Function.Injective (fun s : BitVec 2 => Function.update r₀ i₀ s) := by
        intro s₁ s₂ h
        have := congrFun h i₀
        simpa using this
      rw [Finset.sum_image (fun s₁ _ s₂ _ h => hinj h)]
      simp_rw [show (Fintype.card (BitVec 2) : ℝ) = 4 by norm_num [card_bitVec]]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcfg : (fun i => naorParityCommitment.commit (Function.update f i₀ v i)
            (Function.update r₀ i₀ s i)) =
          Function.update (fun i => naorParityCommitment.commit (f i) (r₀ i)) i₀
            (naorParityCommitment.commit v s) := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj]
      rw [Function.comp_apply, hcfg]
      ring
    dsimp only [Function.comp_def]
    rw [hrewrite v₁, hrewrite v₂]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    congr 1
    have hslice := naorParityCommitment_computationallyHiding_three v₁ v₂
      (fun c => D (Function.update (fun i => naorParityCommitment.commit (f i) (r₀ i)) i₀ c))
      (hD i₀ (fun i => naorParityCommitment.commit (f i) (r₀ i)))
    linarith [(abs_le.1 hslice).1, (abs_le.1 hslice).2]
  -- Induct across `S : Finset ι` switching `b₂` to `b₁` one coordinate at a time
  let hyb (S : Finset ι) (i : ι) : Bool := if i ∈ S then b₁ i else b₂ i
  suffices hS : ∀ S : Finset ι,
      ((uniformDist (ι → BitVec 2)).map
          (fun r i => naorParityCommitment.commit (hyb S i) (r i))).expect
          (fun cs => if D cs then (1 : ℝ) else 0) =
        ((uniformDist (ι → BitVec 2)).map
          (fun r i => naorParityCommitment.commit (b₂ i) (r i))).expect
          (fun cs => if D cs then (1 : ℝ) else 0) by
    have huniv : hyb univ = b₁ := by ext i; simp [hyb]
    simpa [huniv] using hS univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hemp : hyb ∅ = b₂ := by ext i; simp [hyb]
    simp [hemp]
  | @insert i₀ T hi₀ ih =>
    have h1 : hyb (insert i₀ T) = Function.update (hyb T) i₀ (b₁ i₀) := by
      ext j; by_cases hj : j = i₀ <;> simp [hyb, hj]
    have h2 : hyb T = Function.update (hyb T) i₀ (b₂ i₀) := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hyb, hi₀]
      · simp [hj]
    rw [h1]
    have hsw := hstep (hyb T) i₀ (b₁ i₀) (b₂ i₀)
    rw [← h2] at hsw
    exact hsw.trans ih

/-- **Multi-Bit Vectorized Naor Commitment (`naorVecCommitment m`)**:
commits an `m`-bit message `BitVec m` coordinatewise via `naorParityCommitment`. Simultaneously
**unconditionally perfectly binding** (`ε_bind = 0`) and **exact `0`-computationally hiding**
against `CoordTapeBoundedAdv3 (Fin m)`. -/
def naorVecCommitment (m : ℕ) : CommitmentScheme (BitVec m) (Fin m → BitVec 2) (Fin m → BitVec 3) where
  commit msg r i := naorParityCommitment.commit (msg.getLsbD i.val) (r i)

theorem naorVecCommitment_perfectlyBinding (m : ℕ) : (naorVecCommitment m).PerfectlyBinding := by
  intro m₁ r₁ m₂ r₂ heq
  ext i hi
  have hpt := congrFun heq ⟨i, hi⟩
  exact naorParityCommitment_perfectlyBinding _ _ _ _ hpt

theorem naorVecCommitment_computationallyHiding_three (m : ℕ) :
    (naorVecCommitment m).ComputationallyHiding (CoordTapeBoundedAdv3 (Fin m)) 0 := by
  intro m₁ m₂ D hD
  have heq := naorVec_hybrid_expect_eq
    (fun i : Fin m => m₁.getLsbD i.val) (fun i : Fin m => m₂.getLsbD i.val) hD
  change |((uniformDist (Fin m → BitVec 2)).map
        (fun r i => naorParityCommitment.commit (m₁.getLsbD i.val) (r i))).expect
        (fun c => if D c then (1 : ℝ) else 0) -
      ((uniformDist (Fin m → BitVec 2)).map
        (fun r i => naorParityCommitment.commit (m₂.getLsbD i.val) (r i))).expect
        (fun c => if D c then (1 : ℝ) else 0)| ≤ 0
  rw [heq, sub_self, abs_zero]

/-- **Keyed / Salted Commitment Scheme (`KeyedCommitmentScheme`)**:
models seeded hash / Merkle-cap commitments (such as Plonky3 salted Poseidon2 commitments) and
Pedersen commitments where collision resistance holds over random public key `hk ~ uniformDist Key`. -/
structure KeyedCommitmentScheme (Key Msg Rand Com : Type*)
    [Fintype Key] [Nonempty Key] [Fintype Rand] [Nonempty Rand]
    [Fintype Com] [DecidableEq Com] where
  commit : Key → Msg → Rand → Com

namespace KeyedCommitmentScheme

variable {Key Msg Rand Com : Type*} [Fintype Key] [Nonempty Key]
  [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]

/-- Commitment distribution at fixed key `hk` under uniform randomness `r ~ uniformDist Rand`. -/
noncomputable def commitDist (kcs : KeyedCommitmentScheme Key Msg Rand Com) (hk : Key) (m : Msg) :
    Bounded.Dist Com :=
  (uniformDist Rand).map (kcs.commit hk m)

/-- **Computational binding against collision-finder class `BindAdv` with error `ε_bind`**:
no collision-finder `A ∈ BindAdv` outputs distinct messages `(m₁, r₁), (m₂, r₂)` colliding under
`hk ~ uniformDist Key` with probability exceeding `ε_bind`. -/
def ComputationallyBinding [DecidableEq Msg]
    (kcs : KeyedCommitmentScheme Key Msg Rand Com)
    (BindAdv : Set (Key → (Msg × Rand) × (Msg × Rand))) (ε_bind : ℝ) : Prop :=
  ∀ A ∈ BindAdv,
    (uniformDist Key).probSet
      (univ.filter fun hk : Key =>
        let ((m₁, r₁), (m₂, r₂)) := A hk
        m₁ ≠ m₂ ∧ kcs.commit hk m₁ r₁ = kcs.commit hk m₂ r₂) ≤ ε_bind

/-- **Per-key statistical hiding (`StatisticallyHiding`)**: for every public key `hk`, any two
messages induce commitment distributions within total variation distance `ε_hide`. -/
def StatisticallyHiding (kcs : KeyedCommitmentScheme Key Msg Rand Com) (ε_hide : ℝ) : Prop :=
  ∀ (hk : Key) (m₁ m₂ : Msg), tvDist (kcs.commitDist hk m₁) (kcs.commitDist hk m₂) ≤ ε_hide

/-- **Computational hiding against `Adv` (`ComputationallyHiding`)**: for every key `hk` and
distinguisher `D` with `D hk ∈ Adv`, commitment expectations differ by at most `ε_hide`. -/
def ComputationallyHiding (kcs : KeyedCommitmentScheme Key Msg Rand Com)
    (Adv : Set (Com → Bool)) (ε_hide : ℝ) : Prop :=
  ∀ (hk : Key) (m₁ m₂ : Msg), ∀ D ∈ Adv,
    |(kcs.commitDist hk m₁).expect (fun c => if D c then (1 : ℝ) else 0) -
      (kcs.commitDist hk m₂).expect (fun c => if D c then (1 : ℝ) else 0)| ≤ ε_hide

/-- Lift any unkeyed `CommitmentScheme` into a `KeyedCommitmentScheme` over `Key = Unit`. -/
def ofUnkeyed (cs : CommitmentScheme Msg Rand Com) :
    KeyedCommitmentScheme Unit Msg Rand Com where
  commit _ := cs.commit

theorem ofUnkeyed_computationallyBinding_zero_of_perfectlyBinding [DecidableEq Msg]
    (cs : CommitmentScheme Msg Rand Com) (hpb : cs.PerfectlyBinding) :
    (ofUnkeyed cs).ComputationallyBinding Set.univ 0 := by
  intro A _
  unfold Dist.probSet
  refine le_of_eq (Finset.sum_eq_zero fun hk hmem => ?_)
  have hc := (Finset.mem_filter.1 hmem).2
  exact False.elim (hc.1 (hpb _ _ _ _ hc.2))

theorem ofUnkeyed_computationallyHiding
    (cs : CommitmentScheme Msg Rand Com) {Adv : Set (Com → Bool)} {ε_hide : ℝ}
    (hhide : cs.ComputationallyHiding Adv ε_hide) :
    (ofUnkeyed cs).ComputationallyHiding Adv ε_hide :=
  fun _ m₁ m₂ D hD => hhide m₁ m₂ D hD

end KeyedCommitmentScheme

/-- Adaptive `Q`-query Random-Oracle algorithm making `Q` sequential adaptive point queries to
`ro : Inp → Out` before returning an answer in `Ans`. -/
inductive ROQueryTree (Inp Out Ans : Type*) : ℕ → Type _
  | leaf : Ans → ROQueryTree Inp Out Ans 0
  | query {q : ℕ} : Inp → (Out → ROQueryTree Inp Out Ans q) → ROQueryTree Inp Out Ans (q + 1)

/-- Evaluate an adaptive `ROQueryTree` against an oracle `ro : Inp → Out`. -/
def evalROQueryTree {Inp Out Ans : Type*} :
    ∀ {q : ℕ}, ROQueryTree Inp Out Ans q → (Inp → Out) → Ans
  | 0, .leaf a, _ => a
  | _ + 1, .query x k, ro => evalROQueryTree (k (ro x)) ro

/-- Post-compose a pure function `f : Ans → Ans'` onto an adaptive `Q`-query `ROQueryTree` with
**`0` extra Random-Oracle queries**! -/
def ROQueryTree.map {Inp Out Ans Ans' : Type*} (f : Ans → Ans') :
    ∀ {q : ℕ}, ROQueryTree Inp Out Ans q → ROQueryTree Inp Out Ans' q
  | 0, .leaf a => .leaf (f a)
  | _ + 1, .query x k => .query x fun out => (k out).map f

@[simp] theorem ROQueryTree.eval_map {Inp Out Ans Ans' : Type*} (f : Ans → Ans') :
    ∀ {q : ℕ} (T : ROQueryTree Inp Out Ans q) (ro : Inp → Out),
      evalROQueryTree (T.map f) ro = f (evalROQueryTree T ro)
  | 0, .leaf _, _ => rfl
  | _ + 1, .query _ k, ro => ROQueryTree.eval_map f (k _) ro

/-- Trace the `Finset Inp` of oracle points queried along an execution of `T` on `ro`. -/
def roVisited {Inp Out Ans : Type*} [DecidableEq Inp] :
    ∀ {q : ℕ}, ROQueryTree Inp Out Ans q → (Inp → Out) → Finset Inp
  | 0, .leaf _, _ => ∅
  | _ + 1, .query x k, ro => insert x (roVisited (k (ro x)) ro)

/-- Class of adaptive `Q`-query Random-Oracle collision-finders for `roSaltedCommitment`.
Note `Q ≥ 1` strictly contains the `1`-query honest committer `ro ↦ ro (msg ++ r)`! -/
def ROQueryBindAdv (m rLen cLen Q : ℕ) :
    Set ((BitVec (m + rLen) → BitVec cLen) →
      (BitVec m × BitVec rLen) × (BitVec m × BitVec rLen)) :=
  {A | ∃ T : ROQueryTree (BitVec (m + rLen)) (BitVec cLen)
        ((BitVec m × BitVec rLen) × (BitVec m × BitVec rLen)) Q,
    A = evalROQueryTree T}

/-- **Plonky3 / BCS-Faithful Salted Random-Oracle Commitment (`roSaltedCommitment m rLen cLen`)**:
commits `msg : BitVec m` with `rLen`-bit salt `r : BitVec rLen` via a **single** Random-Oracle
evaluation `commit ro msg r := ro (msg ++ r) : BitVec cLen`.
* Strictly compressing whenever `cLen < m + rLen` (`|Msg| · |Rand| > |Com|`);
* Honest commitment makes **1** oracle query, whereas *every* adaptive `Q`-query adversary has
  collision probability bounded by the birthday bound `((Q + 2) * (Q + 1) / 2) / 2^cLen`! -/
def roSaltedCommitment (m rLen cLen : ℕ) :
    KeyedCommitmentScheme (BitVec (m + rLen) → BitVec cLen) (BitVec m) (BitVec rLen)
      (BitVec cLen) where
  commit ro msg r := ro (bitVecProdEquiv m rLen (msg, r))

private theorem uniformDist_fn_resample {Inp : Type*} [Fintype Inp] [DecidableEq Inp] {cLen : ℕ}
    (x₀ : Inp) (f : (Inp → BitVec cLen) → ℝ) :
    (uniformDist (Inp → BitVec cLen)).expect f =
      (uniformDist (Inp → BitVec cLen)).expect fun ro =>
        (uniformDist (BitVec cLen)).expect fun u => f (Function.update ro x₀ u) := by
  have hshift : ∀ v : BitVec cLen,
      (uniformDist (Inp → BitVec cLen)).expect f =
        (uniformDist (Inp → BitVec cLen)).expect
          (fun ro => f (Function.update ro x₀ (ro x₀ ^^^ v))) := by
    intro v
    let φ (ro : Inp → BitVec cLen) : Inp → BitVec cLen := Function.update ro x₀ (ro x₀ ^^^ v)
    have hφ : ∀ ro, φ (φ ro) = ro := fun ro => by
      funext y
      by_cases hy : y = x₀
      · subst hy; simp [φ]
      · simp [φ, hy]
    unfold Dist.expect
    refine (Fintype.sum_bijective φ
      ⟨fun a b h => by have := congrArg φ h; rwa [hφ, hφ] at this,
       fun y => ⟨φ y, hφ y⟩⟩ _ _ fun ro => ?_).symm
    simp [uniformDist_pmf, φ]
  have havg : (uniformDist (Inp → BitVec cLen)).expect f =
      (uniformDist (BitVec cLen)).expect fun v =>
        (uniformDist (Inp → BitVec cLen)).expect
          (fun ro => f (Function.update ro x₀ (ro x₀ ^^^ v))) := by
    simp_rw [← hshift]
    exact ((uniformDist (BitVec cLen)).expect_const _).symm
  rw [havg]
  unfold Dist.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ro _ => ?_
  have hswap_mul : ∀ v : BitVec cLen,
      (uniformDist (BitVec cLen)).pmf v *
          ((uniformDist (Inp → BitVec cLen)).pmf ro *
            f (Function.update ro x₀ (ro x₀ ^^^ v))) =
        (uniformDist (Inp → BitVec cLen)).pmf ro *
          ((uniformDist (BitVec cLen)).pmf v *
            f (Function.update ro x₀ (ro x₀ ^^^ v))) := fun _ => by ring
  simp_rw [hswap_mul, ← Finset.mul_sum]
  congr 1
  let ψ (v : BitVec cLen) : BitVec cLen := ro x₀ ^^^ v
  have hψ : ∀ v, ψ (ψ v) = v := fun v => by simp [ψ]
  refine Fintype.sum_bijective ψ
    ⟨fun a b h => by have := congrArg ψ h; rwa [hψ, hψ] at this,
     fun y => ⟨ψ y, hψ y⟩⟩ _ _ fun v => ?_
  simp [uniformDist_pmf, ψ]

private def roPatch {Inp : Type*} [DecidableEq Inp] {cLen : ℕ}
    (S : Finset Inp) (cfg ro : Inp → BitVec cLen) (y : Inp) : BitVec cLen :=
  if y ∈ S then cfg y else ro y

private def hasROColl {Inp : Type*} {cLen : ℕ} (U : Finset Inp) (fn : Inp → BitVec cLen) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ fn a = fn b

open Classical in
private theorem roQueryTree_coll_bound {Inp Ans : Type*} [Fintype Inp] [DecidableEq Inp] {cLen : ℕ} :
    ∀ (q : ℕ) (T : ROQueryTree Inp (BitVec cLen) Ans q)
      (S : Finset Inp) (cfg : Inp → BitVec cLen),
      ¬ hasROColl S cfg →
      (uniformDist (Inp → BitVec cLen)).expect
          (fun ro =>
            let fn := roPatch S cfg ro
            if hasROColl (S ∪ roVisited T fn) fn then (1 : ℝ) else 0) ≤
        (∑ j ∈ Finset.range q, ((S.card + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen
  | 0, .leaf a, S, cfg, hno => by
    have hzero : ∀ ro : Inp → BitVec cLen,
        (let fn := roPatch S cfg ro
         if hasROColl (S ∪ roVisited (.leaf a) fn) fn then (1 : ℝ) else 0) = 0 := by
      intro ro
      have hnot : ¬ hasROColl S (roPatch S cfg ro) := by
        rintro ⟨a, ha, b, hb, hne, heq⟩
        simp only [roPatch, ha, hb, ↓reduceIte] at heq
        exact hno ⟨a, ha, b, hb, hne, heq⟩
      simp [roVisited, hnot]
    simp_rw [hzero, (uniformDist (Inp → BitVec cLen)).expect_const 0, Finset.range_zero,
      Finset.sum_empty, zero_div, le_rfl]
  | q + 1, .query x k, S, cfg, hno => by
    by_cases hx : x ∈ S
    · have hsame : ∀ ro : Inp → BitVec cLen,
          (let fn := roPatch S cfg ro
           if hasROColl (S ∪ roVisited (.query x k) fn) fn then (1 : ℝ) else 0) =
          (let fn := roPatch S cfg ro
           if hasROColl (S ∪ roVisited (k (cfg x)) fn) fn then (1 : ℝ) else 0) := by
        intro ro
        have hfnx : roPatch S cfg ro x = cfg x := by simp [roPatch, hx]
        have hun : S ∪ insert x (roVisited (k (cfg x)) (roPatch S cfg ro)) =
            S ∪ roVisited (k (cfg x)) (roPatch S cfg ro) := by
          ext z; simp only [mem_union, mem_insert]
          constructor
          · rintro (hz | rfl | hz)
            · exact Or.inl hz
            · exact Or.inl hx
            · exact Or.inr hz
          · rintro (hz | hz)
            · exact Or.inl hz
            · exact Or.inr (Or.inr hz)
        simp only [roVisited, hfnx, hun]
      simp_rw [hsame]
      have ih := roQueryTree_coll_bound q (k (cfg x)) S cfg hno
      refine ih.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [Finset.sum_range_succ]
      have hnn : (0 : ℝ) ≤ ((S.card + q : ℕ) : ℝ) := by positivity
      linarith
    · rw [uniformDist_fn_resample x]
      -- Swap expectations so `u : BitVec cLen` is outer and `ro` is inner
      have hcomm : ∀ (f : (Inp → BitVec cLen) → BitVec cLen → ℝ),
          ((uniformDist (Inp → BitVec cLen)).expect fun ro =>
            (uniformDist (BitVec cLen)).expect fun u => f ro u) =
          (uniformDist (BitVec cLen)).expect fun u =>
            (uniformDist (Inp → BitVec cLen)).expect fun ro => f ro u := by
        intro f
        unfold Dist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ro _ => by ring
      rw [hcomm]
      have hpatch_upd : ∀ (ro : Inp → BitVec cLen) (u : BitVec cLen),
          roPatch S cfg (Function.update ro x u) =
            roPatch (insert x S) (Function.update cfg x u) ro := by
        intro ro u
        funext y
        by_cases hy : y = x
        · subst hy; simp [roPatch, hx]
        · simp [roPatch, hy]
      have hun_ins : ∀ (V : Finset Inp), S ∪ insert x V = insert x S ∪ V := by
        intro V; ext z; simp
      let inner (u : BitVec cLen) : ℝ :=
        (uniformDist (Inp → BitVec cLen)).expect fun ro =>
          let fn := roPatch (insert x S) (Function.update cfg x u) ro
          if hasROColl (insert x S ∪ roVisited (k u) fn) fn then (1 : ℝ) else 0
      have hrew_u : ∀ u : BitVec cLen,
          ((uniformDist (Inp → BitVec cLen)).expect fun ro =>
            let fn := roPatch S cfg (Function.update ro x u)
            if hasROColl (S ∪ roVisited (.query x k) fn) fn then (1 : ℝ) else 0) =
          inner u := by
        intro u
        dsimp only [inner]
        refine congrArg (uniformDist (Inp → BitVec cLen)).expect (funext fun ro => ?_)
        have hfnx : roPatch (insert x S) (Function.update cfg x u) ro x = u := by
          simp [roPatch]
        simp only [roVisited, hun_ins, hpatch_upd, hfnx]
      simp_rw [hrew_u]
      have hinner_bd : ∀ u : BitVec cLen,
          inner u ≤ (if u ∈ S.image cfg then (1 : ℝ) else 0) +
            (∑ j ∈ Finset.range q, ((S.card + 1 + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen := by
        intro u
        by_cases hu : u ∈ S.image cfg
        · have hle1 : inner u ≤ 1 := by
            calc inner u
                ≤ (uniformDist (Inp → BitVec cLen)).expect (fun _ => (1 : ℝ)) := by
                  dsimp only [inner]
                  unfold Dist.expect
                  refine Finset.sum_le_sum fun ro _ =>
                    mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> norm_num)
                      ((uniformDist _).nonneg ro)
              _ = 1 := (uniformDist _).expect_const 1
          have hnn : (0 : ℝ) ≤
              (∑ j ∈ Finset.range q, ((S.card + 1 + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen := by
            positivity
          simp only [hu, ↓reduceIte]
          linarith
        · simp only [hu, ↓reduceIte, zero_add]
          have hno' : ¬ hasROColl (insert x S) (Function.update cfg x u) := by
            rintro ⟨a, ha, b, hb, hne, heq⟩
            rcases Finset.mem_insert.1 ha with hax | haS
            · have hbS : b ∈ S := by
                rcases Finset.mem_insert.1 hb with hbx | hbS
                · exact False.elim (hne (hax.trans hbx.symm))
                · exact hbS
              have hne_bx : b ≠ x := fun h => hne (hax.trans h.symm)
              rw [hax] at heq
              simp only [Function.update_self, Function.update_of_ne hne_bx] at heq
              exact hu (Finset.mem_image.2 ⟨b, hbS, heq.symm⟩)
            · have hne_ax : a ≠ x := fun h => hx (h ▸ haS)
              rcases Finset.mem_insert.1 hb with hbx | hbS
              · rw [hbx] at heq
                simp only [Function.update_self, Function.update_of_ne hne_ax] at heq
                exact hu (Finset.mem_image.2 ⟨a, haS, heq⟩)
              · have hne_bx : b ≠ x := fun h => hx (h ▸ hbS)
                simp only [Function.update_of_ne hne_ax, Function.update_of_ne hne_bx] at heq
                exact hno ⟨a, haS, b, hbS, hne, heq⟩
          have ih := roQueryTree_coll_bound q (k u) (insert x S) (Function.update cfg x u) hno'
          rwa [Finset.card_insert_of_notMem hx] at ih
      have hexp_le : (uniformDist (BitVec cLen)).expect inner ≤
          (uniformDist (BitVec cLen)).expect
            (fun u => (if u ∈ S.image cfg then (1 : ℝ) else 0) +
              (∑ j ∈ Finset.range q, ((S.card + 1 + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen) := by
        unfold Dist.expect
        exact Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hinner_bd u) ((uniformDist (BitVec cLen)).nonneg u)
      have hexp_rhs :
          (uniformDist (BitVec cLen)).expect
            (fun u => (if u ∈ S.image cfg then (1 : ℝ) else 0) +
              (∑ j ∈ Finset.range q, ((S.card + 1 + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen) =
          (uniformDist (BitVec cLen)).probSet (S.image cfg) +
            (∑ j ∈ Finset.range q, ((S.card + 1 + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen := by
        rw [← dist_expect_ite_mem]
        unfold Dist.expect
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (uniformDist (BitVec cLen)).sum_eq_one, one_mul]
      have hprob_img : (uniformDist (BitVec cLen)).probSet (S.image cfg) ≤
          ((S.card : ℕ) : ℝ) / (2 : ℝ) ^ cLen := by
        rw [Dist.probSet]
        simp only [uniformDist_pmf, Finset.sum_const, nsmul_eq_mul, card_bitVec, Nat.cast_pow,
          Nat.cast_ofNat]
        have hc : ((S.image cfg).card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        calc ((S.image cfg).card : ℝ) * ((2 : ℝ) ^ cLen)⁻¹
            ≤ (S.card : ℝ) * ((2 : ℝ) ^ cLen)⁻¹ :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (S.card : ℝ) / (2 : ℝ) ^ cLen := by ring
      have hsum_step :
          (S.card : ℝ) / (2 : ℝ) ^ cLen +
              (∑ j ∈ Finset.range q, ((S.card + 1 + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen =
            (∑ j ∈ Finset.range (q + 1), ((S.card + j : ℕ) : ℝ)) / (2 : ℝ) ^ cLen := by
        rw [← add_div, Finset.sum_range_succ']
        congr 1
        have hsum_eq : (∑ k_1 ∈ Finset.range q, ((S.card + (k_1 + 1) : ℕ) : ℝ)) =
            ∑ j ∈ Finset.range q, ((S.card + 1 + j : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hsum_eq]
        push_cast
        ring
      linarith

private def appendVerifyQueries {Inp Out Ans : Type*} (f : Ans → Inp × Inp) :
    ∀ {q : ℕ}, ROQueryTree Inp Out Ans q → ROQueryTree Inp Out Ans (q + 2)
  | 0, .leaf a =>
    let (x₁, x₂) := f a
    .query x₁ fun _ => .query x₂ fun _ => .leaf a
  | _ + 1, .query x k => .query x fun out => appendVerifyQueries f (k out)

private theorem eval_appendVerifyQueries {Inp Out Ans : Type*} (f : Ans → Inp × Inp) :
    ∀ {q : ℕ} (T : ROQueryTree Inp Out Ans q) (ro : Inp → Out),
      evalROQueryTree (appendVerifyQueries f T) ro = evalROQueryTree T ro
  | 0, .leaf _, _ => rfl
  | _ + 1, .query _ k, ro => eval_appendVerifyQueries f (k _) ro

private theorem mem_roVisited_appendVerifyQueries {Inp Out Ans : Type*} [DecidableEq Inp]
    (f : Ans → Inp × Inp) :
    ∀ {q : ℕ} (T : ROQueryTree Inp Out Ans q) (ro : Inp → Out),
      (f (evalROQueryTree T ro)).1 ∈ roVisited (appendVerifyQueries f T) ro ∧
      (f (evalROQueryTree T ro)).2 ∈ roVisited (appendVerifyQueries f T) ro
  | 0, .leaf a, _ => by
    dsimp only [appendVerifyQueries, evalROQueryTree, roVisited]
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  | _ + 1, .query x k, ro => by
    obtain ⟨h1, h2⟩ := mem_roVisited_appendVerifyQueries f (k (ro x)) ro
    exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩

private theorem sum_range_id_eq (K : ℕ) :
    (∑ j ∈ Finset.range K, (j : ℝ)) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Compressing & Adaptive Random-Oracle Collision Resistance of `roSaltedCommitment`**:
1. **Strictly Compressing (`¬ PerfectlyBinding`)**: whenever `cLen < m`, for *every* oracle `ro`
   and salt `r`, pigeonhole forces distinct messages `m₁ ≠ m₂` colliding under `commit ro · r`;
2. **Honest `1`-Query Efficiency**: for every `(msg, r)`, `ro ↦ commit ro msg r` is a `1`-query
   tree;
3. **Adaptive `Q`-Query Birthday Bound**: for *every* `Q : ℕ`, `roSaltedCommitment m rLen cLen` is
   `ComputationallyBinding` against `ROQueryBindAdv m rLen cLen Q` with collision probability at
   most **`((Q + 2) * (Q + 1) / 2) / 2^cLen`**! -/
theorem roSaltedCommitment_compressing_and_computationallyBinding (m rLen cLen Q : ℕ) :
    (cLen < m → ∀ (ro : BitVec (m + rLen) → BitVec cLen) (r : BitVec rLen),
      ∃ m₁ m₂ : BitVec m, m₁ ≠ m₂ ∧
        (roSaltedCommitment m rLen cLen).commit ro m₁ r =
          (roSaltedCommitment m rLen cLen).commit ro m₂ r) ∧
    (∀ (msg : BitVec m) (r : BitVec rLen),
      ∃ T : ROQueryTree (BitVec (m + rLen)) (BitVec cLen) (BitVec cLen) 1,
        ∀ ro, evalROQueryTree T ro = (roSaltedCommitment m rLen cLen).commit ro msg r) ∧
    (roSaltedCommitment m rLen cLen).ComputationallyBinding
      (ROQueryBindAdv m rLen cLen Q)
      (((Q + 2 : ℝ) * (Q + 1) / 2) / (2 : ℝ) ^ cLen) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro hlt ro r
    have hcard : Fintype.card (BitVec cLen) < Fintype.card (BitVec m) := by
      simp only [card_bitVec]
      exact Nat.pow_lt_pow_right (by decide) hlt
    exact Fintype.exists_ne_map_eq_of_card_lt
      (fun msg => (roSaltedCommitment m rLen cLen).commit ro msg r) hcard
  · intro msg r
    exact ⟨.query (bitVecProdEquiv m rLen (msg, r)) fun out => .leaf out, fun _ => rfl⟩
  · rintro A ⟨T, rfl⟩
    let pairInp (ans : (BitVec m × BitVec rLen) × (BitVec m × BitVec rLen)) :=
      (bitVecProdEquiv m rLen ans.1, bitVecProdEquiv m rLen ans.2)
    let T_ext := appendVerifyQueries pairInp T
    have hno0 : ¬ hasROColl (∅ : Finset (BitVec (m + rLen))) (fun _ => (0 : BitVec cLen)) := by
      rintro ⟨a, ha, _⟩; exact Finset.notMem_empty a ha
    have hbd := roQueryTree_coll_bound (Q + 2) T_ext ∅ (fun _ => (0 : BitVec cLen)) hno0
    have hpatch0 : ∀ ro : BitVec (m + rLen) → BitVec cLen,
        roPatch ∅ (fun _ => (0 : BitVec cLen)) ro = ro := by
      intro ro; funext y; simp [roPatch]
    simp_rw [hpatch0, Finset.empty_union, Finset.card_empty, zero_add] at hbd
    rw [← dist_expect_ite_mem]
    have hle_exp :
        (uniformDist (BitVec (m + rLen) → BitVec cLen)).expect
          (fun ro =>
            if ro ∈ univ.filter (fun ro =>
                let ((m₁, r₁), (m₂, r₂)) := evalROQueryTree T ro
                m₁ ≠ m₂ ∧
                  (roSaltedCommitment m rLen cLen).commit ro m₁ r₁ =
                    (roSaltedCommitment m rLen cLen).commit ro m₂ r₂)
            then (1 : ℝ) else 0) ≤
        (uniformDist (BitVec (m + rLen) → BitVec cLen)).expect
          (fun ro => if hasROColl (roVisited T_ext ro) ro then (1 : ℝ) else 0) := by
      unfold Dist.expect
      refine Finset.sum_le_sum fun ro _ => mul_le_mul_of_nonneg_left ?_ ((uniformDist _).nonneg ro)
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hm := (Finset.mem_filter.1 h1).2
        rcases hev : evalROQueryTree T ro with ⟨⟨m₁, r₁⟩, ⟨m₂, r₂⟩⟩
        rw [hev] at hm
        obtain ⟨hne_m, hcol⟩ := hm
        obtain ⟨hv1, hv2⟩ := mem_roVisited_appendVerifyQueries pairInp T ro
        rw [hev] at hv1 hv2
        have hne_inp : bitVecProdEquiv m rLen (m₁, r₁) ≠ bitVecProdEquiv m rLen (m₂, r₂) := by
          intro heq
          have hp := (bitVecProdEquiv m rLen).injective heq
          exact hne_m (congrArg Prod.fst hp)
        exact h2 ⟨_, hv1, _, hv2, hne_inp, hcol⟩
      · norm_num
      · exact le_rfl
    have hrhs : (∑ j ∈ Finset.range (Q + 2), (j : ℝ)) / (2 : ℝ) ^ cLen =
        ((Q + 2 : ℝ) * (Q + 1) / 2) / (2 : ℝ) ^ cLen := by
      rw [sum_range_id_eq (Q + 2)]
      push_cast
      ring
    linarith

/-! ### 2. Non-Interactive Zero-Knowledge Arguments of Knowledge (`NIZKSystem`) -/

/-- A SNARK-faithful **Non-Interactive / Public-Coin Zero-Knowledge Argument of Knowledge
(`NIZKSystem`)** over a **computable** NP relation `rel : Stmt → Wit → Bool`, public setup /
public-coin challenge space `Setup`, prover randomness space `ProverRand`, and proof space `Proof`:
* `prove : Setup → Stmt → Wit → ProverRand → Proof` is computable and randomized;
* `verify : Setup → Stmt → Proof → Bool` is computable (zero `Classical` oracle cheats);
* **Completeness**: valid witnesses produce accepting proofs for all `(pp, r_P)`;
* **Adaptive Knowledge Soundness (`ε_know`)**: for every malicious prover `p ∈ ProverAdv`
  (`p : Setup → Stmt × Proof`), there exists a witness extractor `ext : Setup → Wit` such that
  `verify pp x prf = true ∧ rel x (ext pp) = false` occurs with probability at most `ε_know` over
  `pp ~ uniformDist Setup`;
* **Zero-Knowledge (`ε_zk`)**: for every valid `(x, w)` and `D ∈ Adv`, the real `(pp, prf)` view
  is within `ε_zk` of `sim x`. -/
structure NIZKSystem (Stmt Wit Setup ProverRand Proof : Type*)
    [Fintype Setup] [Nonempty Setup] [DecidableEq Setup]
    [Fintype ProverRand] [Nonempty ProverRand]
    [Fintype Proof] [DecidableEq Proof]
    (rel : Stmt → Wit → Bool) where
  prove : Setup → Stmt → Wit → ProverRand → Proof
  verify : Setup → Stmt → Proof → Bool
  sim : Stmt → Bounded.Dist (Setup × Proof)
  Adv : Set (Setup × Proof → Bool)
  ProverAdv : Set (Setup → Stmt × Proof)
  ε_know : ℝ
  ε_zk : ℝ
  ε_know_nonneg : 0 ≤ ε_know
  ε_zk_nonneg : 0 ≤ ε_zk
  completeness : ∀ pp x w r_P, rel x w = true → verify pp x (prove pp x w r_P) = true
  knowledgeSoundness : ∀ p ∈ ProverAdv, ∃ ext : Setup → Wit,
    (uniformDist Setup).probSet
      (univ.filter fun pp =>
        let (x, prf) := p pp
        verify pp x prf = true ∧ rel x (ext pp) = false) ≤ ε_know
  zeroKnowledge : ∀ x w, rel x w = true → ∀ D ∈ Adv,
    |((prodDist (uniformDist Setup) (uniformDist ProverRand)).map
        (fun pr => (pr.1, prove pr.1 x w pr.2))).expect (fun sp => if D sp then (1 : ℝ) else 0) -
      (sim x).expect (fun sp => if D sp then (1 : ℝ) else 0)| ≤ ε_zk

/-- Standard language soundness derived directly from `knowledgeSoundness`: if `x` has no valid
witness (`∀ w, rel x w = false`), any forger `f` with `(fun pp => (x, f pp)) ∈ N.ProverAdv` passes
verification with probability at most `N.ε_know`. -/
theorem NIZKSystem.languageSoundness {Stmt Wit Setup ProverRand Proof : Type*}
    [Fintype Setup] [Nonempty Setup] [DecidableEq Setup]
    [Fintype ProverRand] [Nonempty ProverRand]
    [Fintype Proof] [DecidableEq Proof] {rel : Stmt → Wit → Bool}
    (N : NIZKSystem Stmt Wit Setup ProverRand Proof rel)
    {x : Stmt} (hfalse : ∀ w, rel x w = false)
    {f : Setup → Proof} (hf : (fun pp => (x, f pp)) ∈ N.ProverAdv) :
    (uniformDist Setup).probSet (univ.filter fun pp => N.verify pp x (f pp) = true) ≤ N.ε_know := by
  obtain ⟨ext, hext⟩ := N.knowledgeSoundness (fun pp => (x, f pp)) hf
  have hfilt : (univ.filter fun pp => N.verify pp x (f pp) = true) =
      univ.filter (fun pp => N.verify pp x (f pp) = true ∧ rel x (ext pp) = false) := by
    ext pp; simp [hfalse (ext pp)]
  rw [hfilt]
  exact hext

/-- Witness indistinguishability corollary: any two valid witnesses `w₁, w₂` of the same statement
`x` are `2 * N.ε_zk`-indistinguishable to every distinguisher in `N.Adv`. -/
theorem NIZKSystem.witnessIndistinguishable {Stmt Wit Setup ProverRand Proof : Type*}
    [Fintype Setup] [Nonempty Setup] [DecidableEq Setup]
    [Fintype ProverRand] [Nonempty ProverRand]
    [Fintype Proof] [DecidableEq Proof] {rel : Stmt → Wit → Bool}
    (N : NIZKSystem Stmt Wit Setup ProverRand Proof rel) {x : Stmt} {w₁ w₂ : Wit}
    (h₁ : rel x w₁ = true) (h₂ : rel x w₂ = true) {D : Setup × Proof → Bool} (hD : D ∈ N.Adv) :
    |((prodDist (uniformDist Setup) (uniformDist ProverRand)).map
        (fun pr => (pr.1, N.prove pr.1 x w₁ pr.2))).expect (fun sp => if D sp then (1 : ℝ) else 0) -
      ((prodDist (uniformDist Setup) (uniformDist ProverRand)).map
        (fun pr => (pr.1, N.prove pr.1 x w₂ pr.2))).expect (fun sp => if D sp then (1 : ℝ) else 0)| ≤
      2 * N.ε_zk := by
  have hz₁ := N.zeroKnowledge x w₁ h₁ D hD
  have hz₂ := N.zeroKnowledge x w₂ h₂ D hD
  have htri := abs_sub_le
    (((prodDist (uniformDist Setup) (uniformDist ProverRand)).map
      (fun pr => (pr.1, N.prove pr.1 x w₁ pr.2))).expect (fun sp => if D sp then (1 : ℝ) else 0))
    ((N.sim x).expect (fun sp => if D sp then (1 : ℝ) else 0))
    (((prodDist (uniformDist Setup) (uniformDist ProverRand)).map
      (fun pr => (pr.1, N.prove pr.1 x w₂ pr.2))).expect (fun sp => if D sp then (1 : ℝ) else 0))
  rw [abs_sub_comm ((N.sim x).expect _)] at htri
  linarith

/-- Computable witness-type transport of an `NIZKSystem` along any computable equivalence
`e : Wit ≃ Wit'`. -/
def NIZKSystem.ofWitEquiv {Stmt Wit Wit' Setup ProverRand Proof : Type*}
    [Fintype Setup] [Nonempty Setup] [DecidableEq Setup]
    [Fintype ProverRand] [Nonempty ProverRand]
    [Fintype Proof] [DecidableEq Proof]
    {rel : Stmt → Wit → Bool} (e : Wit ≃ Wit')
    (N : NIZKSystem Stmt Wit' Setup ProverRand Proof (fun x w' => rel x (e.symm w'))) :
    NIZKSystem Stmt Wit Setup ProverRand Proof rel where
  prove pp x w r_P := N.prove pp x (e w) r_P
  verify := N.verify
  sim := N.sim
  Adv := N.Adv
  ProverAdv := N.ProverAdv
  ε_know := N.ε_know
  ε_zk := N.ε_zk
  ε_know_nonneg := N.ε_know_nonneg
  ε_zk_nonneg := N.ε_zk_nonneg
  completeness pp x w r_P h := N.completeness pp x (e w) r_P (by simpa using h)
  knowledgeSoundness p hp := by
    obtain ⟨ext', hext'⟩ := N.knowledgeSoundness p hp
    exact ⟨fun pp => e.symm (ext' pp), hext'⟩
  zeroKnowledge x w h D hD := N.zeroKnowledge x (e w) (by simpa using h) D hD

/-! #### Concrete 100% Computable Homomorphic Cut-and-Choose SNARK (`naorCutAndChooseNIZK`) -/

/-- Prover randomness for `t`-round homomorphic cut-and-choose over `naorParityCommitment` on
`BitVec n` witnesses:
* `rW : Fin n → BitVec 2` — randomness for the shared witness commitment `comW`;
* `masks : Fin t → BitVec n` — per-round shift masks `δ_i`;
* `rMasks : Fin t → Fin n → BitVec 2` — per-round mask commitment randomness;
* `rTables : Fin t → BitVec n → BitVec 2` — per-round shifted truth-table commitment randomness. -/
abbrev NaorProverRand (t n : ℕ) :=
  (Fin n → BitVec 2) × (Fin t → BitVec n) × (Fin t → Fin n → BitVec 2) ×
    (Fin t → BitVec n → BitVec 2)

/-- Per-round response in `naorCutAndChooseNIZK`:
* `Sum.inl (δ, rMask, rTable)` when challenge bit `ch = false` (opens full shifted table);
* `Sum.inr (zStar, rZ, rStar)` when challenge bit `ch = true` (opens `zStar = w ^^^ δ` via XOR
  homomorphism `rZ = rW ^^^ rMask` plus truth-table satisfaction at `zStar`). -/
abbrev NaorRoundResp (n : ℕ) :=
  (BitVec n × (Fin n → BitVec 2) × (BitVec n → BitVec 2)) ⊕
    (BitVec n × (Fin n → BitVec 2) × BitVec 2)

/-- Per-round commitments and challenge response in `naorCutAndChooseNIZK`. -/
structure NaorRoundProof (n : ℕ) where
  comMask : Fin n → BitVec 3
  comTable : BitVec n → BitVec 3
  resp : NaorRoundResp n
  deriving DecidableEq

instance (n : ℕ) : Fintype (NaorRoundProof n) :=
  Fintype.ofEquiv ((Fin n → BitVec 3) × (BitVec n → BitVec 3) × NaorRoundResp n)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun rp => (rp.comMask, rp.comTable, rp.resp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Complete `t`-round proof carrying the shared witness commitment `comW` and `t` round proofs. -/
structure NaorProof (t n : ℕ) where
  comW : Fin n → BitVec 3
  rounds : Fin t → NaorRoundProof n
  deriving DecidableEq

instance (t n : ℕ) : Fintype (NaorProof t n) :=
  Fintype.ofEquiv ((Fin n → BitVec 3) × (Fin t → NaorRoundProof n))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun prf => (prf.comW, prf.rounds)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **100% Computable Prover (`naorProve`)**: commits to `w` in `comW` and answers all `t`
challenge bits of `pp : BitVec t`. -/
def naorProve {Stmt : Type*} (t n : ℕ) (rel : Stmt → BitVec n → Bool)
    (pp : BitVec t) (x : Stmt) (w : BitVec n) (rP : NaorProverRand t n) : NaorProof t n :=
  let (rW, masks, rMasks, rTables) := rP
  { comW := fun j => naorParityCommitment.commit (w.getLsbD j.val) (rW j)
    rounds := fun i =>
      let δ := masks i
      let rM := rMasks i
      let rT := rTables i
      { comMask := fun j => naorParityCommitment.commit (δ.getLsbD j.val) (rM j)
        comTable := fun z => naorParityCommitment.commit (rel x (z ^^^ δ)) (rT z)
        resp :=
          if pp.getLsbD i.val then
            .inr (w ^^^ δ, fun j => rW j ^^^ rM j, rT (w ^^^ δ))
          else
            .inl (δ, rM, rT) } }

/-- **100% Computable Single-Round Verifier (`naorVerifyRound`)** — zero `Classical`!
Note: the `ch = false` cut-and-choose branch scans the `2^n`-entry shifted truth table (constant /
polynomial work for fixed witness bit-width `n`). -/
def naorVerifyRound {Stmt : Type*} (n : ℕ) (rel : Stmt → BitVec n → Bool)
    (ch : Bool) (x : Stmt) (comW : Fin n → BitVec 3) (rp : NaorRoundProof n) : Bool :=
  if ch then
    match rp.resp with
    | .inr (zStar, rZ, rStar) =>
      ((List.finRange n).all fun j =>
        naorParityCommitment.commit (zStar.getLsbD j.val) (rZ j) == (comW j ^^^ rp.comMask j)) &&
      (naorParityCommitment.commit true rStar == rp.comTable zStar)
    | .inl _ => false
  else
    match rp.resp with
    | .inl (δ, rM, rT) =>
      ((List.finRange n).all fun j =>
        naorParityCommitment.commit (δ.getLsbD j.val) (rM j) == rp.comMask j) &&
      ((List.finRange (2 ^ n)).all fun k =>
        let z := BitVec.ofNat n k.val
        naorParityCommitment.commit (rel x (z ^^^ δ)) (rT z) == rp.comTable z)
    | .inr _ => false

/-- **100% Computable `t`-Round Verifier (`naorVerify`)** — zero `Classical`! -/
def naorVerify {Stmt : Type*} (t n : ℕ) (rel : Stmt → BitVec n → Bool)
    (pp : BitVec t) (x : Stmt) (prf : NaorProof t n) : Bool :=
  (List.finRange t).all fun i =>
    naorVerifyRound n rel (pp.getLsbD i.val) x prf.comW (prf.rounds i)

/-- **100% Computable Straight-Line Witness Extractor (`naorStraightExtract`)**:
recovers the committed witness directly from `prf.comW` in $O(n)$ bit operations via `parityBit`,
completely independent of `x`, `rel`, and `pp`! -/
def naorStraightExtract {t n : ℕ} (prf : NaorProof t n) : BitVec n :=
  bitVecOfFn fun j : Fin n => parityBit (prf.comW j)

/-- **2-Special Soundness of `naorVerifyRound`**: if a round's commitments `(comW, comMask, comTable)`
admit valid responses to *both* `ch = false` and `ch = true`, then
`rel x (bitVecOfFn fun j => parityBit (comW j)) = true`! -/
theorem naorVerifyRound_special_soundness {Stmt : Type*} {n : ℕ}
    (rel : Stmt → BitVec n → Bool) (x : Stmt)
    (comW comMask : Fin n → BitVec 3) (comTable : BitVec n → BitVec 3)
    (respF respT : NaorRoundResp n)
    (hF : naorVerifyRound n rel false x comW ⟨comMask, comTable, respF⟩ = true)
    (hT : naorVerifyRound n rel true x comW ⟨comMask, comTable, respT⟩ = true) :
    rel x (bitVecOfFn fun j : Fin n => parityBit (comW j)) = true := by
  simp only [naorVerifyRound, Bool.false_eq_true, ↓reduceIte] at hF hT
  rcases respF with ⟨δ, rM, rT⟩ | _
  · rcases respT with _ | ⟨zStar, rZ, rStar⟩
    · cases hT
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        beq_iff_eq] at hF hT
      obtain ⟨hMask, hTab⟩ := hF
      obtain ⟨hHom, hSat⟩ := hT
      let wExt : BitVec n := bitVecOfFn fun j : Fin n => parityBit (comW j)
      have hz_eq : zStar = wExt ^^^ δ := by
        ext j hj
        rw [← BitVec.getLsbD_eq_getElem hj, ← BitVec.getLsbD_eq_getElem hj,
          BitVec.getLsbD_xor, getLsbD_bitVecOfFn _ j hj]
        have hm := congrArg parityBit (hMask ⟨j, hj⟩)
        rw [parityBit_naorCommit] at hm
        have hh := congrArg parityBit (hHom ⟨j, hj⟩)
        rw [parityBit_naorCommit, parityBit_xor, ← hm] at hh
        exact hh
      have htab_z := congrArg parityBit (hTab ⟨zStar.toNat, zStar.isLt⟩)
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, parityBit_naorCommit] at htab_z
      have hsat_p := congrArg parityBit hSat
      rw [parityBit_naorCommit] at hsat_p
      have hxor : zStar ^^^ δ = wExt := by
        rw [hz_eq]; simp
      rw [hxor, ← hsat_p] at htab_z
      exact htab_z
  · cases hF

/-- Class of 3-move Commit–Challenge–Respond parallel $\Sigma$-protocol malicious provers
(Fiat–Shamir ROM target): the prover commits to `(x₀, comW, comM, comT)` in Move 1, receives the
uniform `t`-bit public-coin challenge `pp : BitVec t` in Move 2, and computes per-round Move-3
responses `resps pp i` **adaptively across the entire `t`-bit challenge vector `pp`**. -/
def NaorProverAdv (Stmt : Type*) (t n : ℕ) : Set (BitVec t → Stmt × NaorProof t n) :=
  {p | ∃ (x₀ : Stmt) (comW : Fin n → BitVec 3)
      (comM : Fin t → Fin n → BitVec 3) (comT : Fin t → BitVec n → BitVec 3)
      (resps : BitVec t → Fin t → NaorRoundResp n),
    p = fun pp =>
      (x₀, ⟨comW, fun i => ⟨comM i, comT i, resps pp i⟩⟩)}

/-- **100% Computable Zero-Knowledge Simulator (`naorSimSample`)**: simulates `(pp, prf)` without
any witness `w`! -/
def naorSimSample {Stmt : Type*} (t n : ℕ) (rel : Stmt → BitVec n → Bool)
    (x : Stmt) (pp : BitVec t) (rS : NaorProverRand t n) : BitVec t × NaorProof t n :=
  let (rW, zStars, rZs, rTables) := rS
  let comW : Fin n → BitVec 3 := fun j => naorParityCommitment.commit false (rW j)
  (pp,
   { comW := comW
     rounds := fun i =>
       let zS := zStars i
       let rZ := rZs i
       let rT := rTables i
       if pp.getLsbD i.val then
         { comMask := fun j => comW j ^^^ naorParityCommitment.commit (zS.getLsbD j.val) (rZ j)
           comTable := fun z => naorParityCommitment.commit (z == zS) (rT z)
           resp := .inr (zS, rZ, rT zS) }
       else
         { comMask := fun j => naorParityCommitment.commit (zS.getLsbD j.val) (rZ j)
           comTable := fun z => naorParityCommitment.commit (rel x (z ^^^ zS)) (rT z)
           resp := .inl (zS, rZ, rT) } })

/-- Unopened commitment slot index type for `naorCutAndChooseNIZK`: `Fin n` indexes `comW`, and
`Fin t × BitVec n` indexes `comTable_i z` on `ch_i = true` rounds (`z ≠ zStar_i`). -/
abbrev NaorUnopenedIdx (t n : ℕ) := Fin n ⊕ (Fin t × BitVec n)

/-- Reassemble a `(pp, NaorProof t n)` view from fixed opened randomness `(pp, zStars, rZs, rOpen)`
and the vector of commitments `unopComs : NaorUnopenedIdx t n → BitVec 3` at unopened slots. -/
def assembleNaorView {Stmt : Type*} (t n : ℕ) (rel : Stmt → BitVec n → Bool)
    (x : Stmt) (pp : BitVec t) (zStars : Fin t → BitVec n)
    (rZs : Fin t → Fin n → BitVec 2) (rOpen : Fin t → BitVec n → BitVec 2)
    (unopComs : NaorUnopenedIdx t n → BitVec 3) : BitVec t × NaorProof t n :=
  let comW : Fin n → BitVec 3 := fun j => unopComs (.inl j)
  (pp,
   { comW := comW
     rounds := fun i =>
       let zS := zStars i
       let rZ := rZs i
       if pp.getLsbD i.val then
         { comMask := fun j => comW j ^^^ naorParityCommitment.commit (zS.getLsbD j.val) (rZ j)
           comTable := fun z =>
             if z = zS then naorParityCommitment.commit true (rOpen i zS)
             else unopComs (.inr (i, z))
           resp := .inr (zS, rZ, rOpen i zS) }
       else
         { comMask := fun j => naorParityCommitment.commit (zS.getLsbD j.val) (rZ j)
           comTable := fun z => naorParityCommitment.commit (rel x (z ^^^ zS)) (rOpen i z)
           resp := .inl (zS, rZ, rOpen i) } })

/-- Distinguisher class for `naorCutAndChooseNIZK`: every single unopened `BitVec 3` commitment
slice of `D` belongs to `TapeBoundedAdv 3`. -/
def NaorZKAdv {Stmt : Type*} (t n : ℕ) (rel : Stmt → BitVec n → Bool) :
    Set (BitVec t × NaorProof t n → Bool) :=
  {D | ∀ (x : Stmt) (pp : BitVec t) (zStars : Fin t → BitVec n)
      (rZs : Fin t → Fin n → BitVec 2) (rOpen : Fin t → BitVec n → BitVec 2),
    (fun unopComs => D (assembleNaorView t n rel x pp zStars rZs rOpen unopComs)) ∈
      CoordTapeBoundedAdv3 (NaorUnopenedIdx t n)}

/-- **Explicit `0`-Query Straight-Line Extraction Soundness (`naorStraightExtract_soundness`)**:
for *every* malicious $\Sigma$-protocol prover `p ∈ NaorProverAdv Stmt t n`, the 100% computable
straight-line extractor `fun pp => naorStraightExtract (p pp).2` (which reads `parityBit (prf.comW j)`
directly from `prf` with **`0` oracle queries**!) achieves knowledge soundness error `≤ 1 / 2^t`! -/
theorem naorStraightExtract_soundness {Stmt : Type*} (t n : ℕ) (rel : Stmt → BitVec n → Bool)
    (p : BitVec t → Stmt × NaorProof t n) (hp : p ∈ NaorProverAdv Stmt t n) :
    (uniformDist (BitVec t)).probSet
      (univ.filter fun pp =>
        let (x, prf) := p pp
        naorVerify t n rel pp x prf = true ∧
          rel x (naorStraightExtract prf) = false) ≤
      1 / (2 : ℝ) ^ t := by
  rcases hp with ⟨x₀, comW, comM, comT, resps, rfl⟩
  let wExt : BitVec n := bitVecOfFn fun j : Fin n => parityBit (comW j)
  change (uniformDist (BitVec t)).probSet
    (univ.filter fun pp =>
      naorVerify t n rel pp x₀ ⟨comW, fun i => ⟨comM i, comT i, resps pp i⟩⟩ = true ∧
        rel x₀ wExt = false) ≤ 1 / (2 : ℝ) ^ t
  by_cases hvalid : rel x₀ wExt = true
  · have hemp : (univ.filter fun pp : BitVec t =>
        naorVerify t n rel pp x₀ ⟨comW, fun i => ⟨comM i, comT i, resps pp i⟩⟩ = true ∧
          rel x₀ wExt = false) = ∅ := by
      ext pp; simp [hvalid]
    rw [Dist.probSet, hemp, Finset.sum_empty]
    positivity
  · simp only [Bool.not_eq_true] at hvalid
    -- At most one challenge string `pp : BitVec t` can pass all `t` rounds when `rel x₀ wExt = false`
    let S := univ.filter fun pp : BitVec t =>
      naorVerify t n rel pp x₀ ⟨comW, fun i => ⟨comM i, comT i, resps pp i⟩⟩ = true ∧
        rel x₀ wExt = false
    have hcard_le : S.card ≤ 1 := by
      refine Finset.card_le_one.2 fun pp₁ h₁ pp₂ h₂ => ?_
      have hv₁ := (Finset.mem_filter.1 h₁).2.1
      have hv₂ := (Finset.mem_filter.1 h₂).2.1
      simp only [naorVerify, List.all_eq_true, List.mem_finRange, true_implies] at hv₁ hv₂
      ext i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      have hr₁ := hv₁ ⟨i, hi⟩
      have hr₂ := hv₂ ⟨i, hi⟩
      cases hb₁ : pp₁.getLsbD i <;> cases hb₂ : pp₂.getLsbD i
      · rfl
      · exfalso
        rw [hb₁] at hr₁; rw [hb₂] at hr₂
        have htrue := naorVerifyRound_special_soundness rel x₀ comW (comM ⟨i, hi⟩)
          (comT ⟨i, hi⟩) (resps pp₁ ⟨i, hi⟩) (resps pp₂ ⟨i, hi⟩) hr₁ hr₂
        dsimp only [wExt] at hvalid
        rw [hvalid] at htrue; cases htrue
      · exfalso
        rw [hb₁] at hr₁; rw [hb₂] at hr₂
        have htrue := naorVerifyRound_special_soundness rel x₀ comW (comM ⟨i, hi⟩)
          (comT ⟨i, hi⟩) (resps pp₂ ⟨i, hi⟩) (resps pp₁ ⟨i, hi⟩) hr₂ hr₁
        dsimp only [wExt] at hvalid
        rw [hvalid] at htrue; cases htrue
      · rfl
    rw [Dist.probSet]
    simp only [uniformDist_pmf, Finset.sum_const, nsmul_eq_mul, card_bitVec, Nat.cast_pow,
      Nat.cast_ofNat]
    have hsc : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
    have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ := by positivity
    calc (S.card : ℝ) * ((2 : ℝ) ^ t)⁻¹
        ≤ 1 * ((2 : ℝ) ^ t)⁻¹ := mul_le_mul_of_nonneg_right hsc hinv_nn
      _ = 1 / (2 : ℝ) ^ t := by ring

/-- **Concrete 100% Computable Public-Coin Argument of Knowledge (`naorCutAndChooseNIZK`)**:
3-move Commit–Challenge–Respond parallel $\Sigma$-protocol (`Setup = BitVec t` public-coin
challenge / Fiat–Shamir ROM target) over any computable NP relation `rel : Stmt → BitVec n → Bool`:
* `prove` and `verify` are 100% computable `def`s (zero `Classical`!; `ch = false` scans `2^n`
  entries, polynomial/constant for fixed witness bit-width `n`);
* Adaptive $\Sigma$-protocol knowledge soundness error `ε_know = 1 / 2^t` against `NaorProverAdv`
  via straight-line `naorStraightExtract`;
* Exact `ε_zk = 0` simulator zero-knowledge against `NaorZKAdv t n rel` (`TapeBoundedAdv 3`). -/
noncomputable def naorCutAndChooseNIZK {Stmt : Type*} (t n : ℕ) (rel : Stmt → BitVec n → Bool) :
    NIZKSystem Stmt (BitVec n) (BitVec t) (NaorProverRand t n) (NaorProof t n) rel where
  prove := naorProve t n rel
  verify := naorVerify t n rel
  sim x := (prodDist (uniformDist (BitVec t)) (uniformDist (NaorProverRand t n))).map
    (fun pr => naorSimSample t n rel x pr.1 pr.2)
  Adv := NaorZKAdv t n rel
  ProverAdv := NaorProverAdv Stmt t n
  ε_know := 1 / (2 : ℝ) ^ t
  ε_zk := 0
  ε_know_nonneg := by positivity
  ε_zk_nonneg := le_rfl
  completeness pp x w rP hrel := by
    rcases rP with ⟨rW, masks, rMasks, rTables⟩
    simp only [naorVerify, List.all_eq_true, List.mem_finRange, true_implies]
    intro i
    cases hch : pp.getLsbD i.val
    · simp only [naorProve, naorVerifyRound, hch, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
      exact ⟨fun _ => trivial, fun _ => trivial⟩
    · simp only [naorProve, naorVerifyRound, hch, ↓reduceIte, Bool.and_eq_true,
        List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
      refine ⟨fun j => ?_, ?_⟩
      · rw [BitVec.getLsbD_xor, naorCommit_hom]
      · have hxor : (w ^^^ masks i) ^^^ masks i = w := by simp
        rw [hxor, hrel]
  knowledgeSoundness p hp :=
    ⟨fun pp => naorStraightExtract (p pp).2, naorStraightExtract_soundness t n rel p hp⟩
  zeroKnowledge x w hrel D hD := by
    -- Bijection on `NaorProverRand t n` aligning `(masks, rMasks)` with `(zStars, rZs)` per `pp`
    rw [Dist.expect_map, Dist.expect_map, Dist.expect, Dist.expect,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [prodDist_pmf, Function.comp_apply]
    have hpp_eq : ∀ pp : BitVec t,
        (∑ rP : NaorProverRand t n,
            (uniformDist (BitVec t)).pmf pp * (uniformDist (NaorProverRand t n)).pmf rP *
              (if D (pp, naorProve t n rel pp x w rP) then (1 : ℝ) else 0)) =
          (∑ rS : NaorProverRand t n,
            (uniformDist (BitVec t)).pmf pp * (uniformDist (NaorProverRand t n)).pmf rS *
              (if D (naorSimSample t n rel x pp rS) then (1 : ℝ) else 0)) := by
      intro pp
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      -- Apply involutive bijection `φ` on `NaorProverRand t n`
      let φ (rS : NaorProverRand t n) : NaorProverRand t n :=
        let (rW, zStars, rZs, rTables) := rS
        (rW,
         fun i => if pp.getLsbD i.val then w ^^^ zStars i else zStars i,
         fun i j => if pp.getLsbD i.val then rW j ^^^ rZs i j else rZs i j,
         rTables)
      have hφ_invol : ∀ r : NaorProverRand t n, φ (φ r) = r := by
        rintro ⟨rW, zS, rZ, rT⟩
        simp only [φ, Prod.mk.injEq, true_and, and_true]
        refine ⟨?_, ?_⟩
        · funext i
          cases pp.getLsbD i.val <;> simp
        · funext i j
          cases pp.getLsbD i.val <;> simp
      have hbij_sum :
          ∑ rP : NaorProverRand t n,
              (uniformDist (NaorProverRand t n)).pmf rP *
                (if D (pp, naorProve t n rel pp x w rP) then (1 : ℝ) else 0) =
            ∑ rS : NaorProverRand t n,
              (uniformDist (NaorProverRand t n)).pmf rS *
                (if D (pp, naorProve t n rel pp x w (φ rS)) then (1 : ℝ) else 0) := by
        refine (Fintype.sum_bijective φ
          ⟨fun a b h => by have := congrArg φ h; rwa [hφ_invol, hφ_invol] at this,
           fun y => ⟨φ y, hφ_invol y⟩⟩ _ _ fun rS => ?_).symm
        simp [uniformDist_pmf]
      rw [hbij_sum]
      -- Express both `naorProve (φ rS)` and `naorSimSample rS` via `assembleNaorView`!
      let bReal (zStars : Fin t → BitVec n) : NaorUnopenedIdx t n → Bool
        | .inl j => w.getLsbD j.val
        | .inr (i, z) => rel x (z ^^^ (w ^^^ zStars i))
      let bSim : NaorUnopenedIdx t n → Bool
        | .inl _ => false
        | .inr _ => false
      have hasm_real : ∀ rS : NaorProverRand t n,
          (pp, naorProve t n rel pp x w (φ rS)) =
            assembleNaorView t n rel x pp rS.2.1 rS.2.2.1 rS.2.2.2
              (fun u => naorParityCommitment.commit (bReal rS.2.1 u)
                (match u with | .inl j => rS.1 j | .inr (i, z) => rS.2.2.2 i z)) := by
        rintro ⟨rW, zStars, rZs, rTables⟩
        simp only [naorProve, φ, assembleNaorView, bReal, Prod.mk.injEq, true_and]
        congr 1
        funext i
        cases hch : pp.getLsbD i.val
        · simp
        · simp only [↓reduceIte, NaorRoundProof.mk.injEq]
          refine ⟨?_, ?_, ?_⟩
          · funext j
            rw [BitVec.getLsbD_xor, naorCommit_hom]
          · funext z
            rcases eq_or_ne z (zStars i) with rfl | hz
            · have hxor : zStars i ^^^ (w ^^^ zStars i) = w := by
                rw [← BitVec.xor_assoc, BitVec.xor_comm (zStars i) w, BitVec.xor_assoc,
                  BitVec.xor_self, BitVec.xor_zero]
              simp only [↓reduceIte, hxor, hrel]
            · simp [hz]
          · have h1 : w ^^^ (w ^^^ zStars i) = zStars i := by simp
            simp [h1]
      have hasm_sim : ∀ rS : NaorProverRand t n,
          naorSimSample t n rel x pp rS =
            assembleNaorView t n rel x pp rS.2.1 rS.2.2.1 rS.2.2.2
              (fun u => naorParityCommitment.commit (bSim u)
                (match u with | .inl j => rS.1 j | .inr (i, z) => rS.2.2.2 i z)) := by
        rintro ⟨rW, zStars, rZs, rTables⟩
        simp only [naorSimSample, assembleNaorView, bSim, Prod.mk.injEq, true_and]
        congr 1
        funext i
        cases hch : pp.getLsbD i.val
        · simp
        · simp only [↓reduceIte, NaorRoundProof.mk.injEq, true_and, and_true]
          funext z
          rcases eq_or_ne z (zStars i) with rfl | hz
          · simp
          · simp [hz, beq_eq_false_iff_ne.2 hz]
      simp_rw [hasm_real, hasm_sim]
      -- Split `rS = (rW, zStars, rZs, rTables)` into `(zStars, rZs)` + `(rW, rTables)`
      let OpenSeeds := (Fin t → BitVec n) × (Fin t → Fin n → BitVec 2) ×
        (Fin t → BitVec n → BitVec 2)
      let dummyEval (bFn : (Fin t → BitVec n) → NaorUnopenedIdx t n → Bool)
          (zStars : Fin t → BitVec n) (rZs : Fin t → Fin n → BitVec 2)
          (rOpen : Fin t → BitVec n → BitVec 2)
          (uSeeds : NaorUnopenedIdx t n → BitVec 2) : ℝ :=
        if D (assembleNaorView t n rel x pp zStars rZs rOpen
            (fun u => naorParityCommitment.commit (bFn zStars u) (uSeeds u))) then 1 else 0
      have hfactor_unop (bFn : (Fin t → BitVec n) → NaorUnopenedIdx t n → Bool) :
          ∑ rS : NaorProverRand t n,
              (uniformDist (NaorProverRand t n)).pmf rS *
                (if D (assembleNaorView t n rel x pp rS.2.1 rS.2.2.1 rS.2.2.2
                  (fun u => naorParityCommitment.commit (bFn rS.2.1 u)
                    (match u with | .inl j => rS.1 j | .inr (i, z) => rS.2.2.2 i z)))
                then (1 : ℝ) else 0) =
            (uniformDist OpenSeeds).expect fun os =>
              (uniformDist (NaorUnopenedIdx t n → BitVec 2)).expect
                (dummyEval bFn os.1 os.2.1 os.2.2) := by
        let Big := OpenSeeds × (NaorUnopenedIdx t n → BitVec 2)
        have hconst_dummy : ∀ (os : OpenSeeds) (rW : Fin n → BitVec 2)
            (uExtra : Fin t × BitVec n → BitVec 2),
            let rTabReal : Fin t → BitVec n → BitVec 2 := fun i z =>
              if pp.getLsbD i.val && (z != os.1 i) then uExtra (i, z) else os.2.2 i z
            let uSeeds : NaorUnopenedIdx t n → BitVec 2 := fun u =>
              match u with
              | .inl j => rW j
              | .inr (i, z) => if pp.getLsbD i.val && (z != os.1 i) then uExtra (i, z) else os.2.2 i z
            assembleNaorView t n rel x pp os.1 os.2.1 rTabReal
                (fun u => naorParityCommitment.commit (bFn os.1 u) (uSeeds u)) =
              assembleNaorView t n rel x pp os.1 os.2.1 os.2.2
                (fun u => naorParityCommitment.commit (bFn os.1 u)
                  (match u with | .inl j => rW j | .inr (i, z) => uExtra (i, z))) := by
          intro ⟨zStars, rZs, rOpen⟩ rW uExtra rTabReal uSeeds
          simp only [assembleNaorView, Prod.mk.injEq, true_and]
          dsimp only [uSeeds]
          congr 1
          funext i
          cases hch : pp.getLsbD i.val
          · have hr : rTabReal i = rOpen i := by
              funext z; dsimp only [rTabReal]; rw [hch]; simp
            simp [hr]
          · simp only [↓reduceIte, NaorRoundProof.mk.injEq, true_and]
            have hopen_zS : rTabReal i (zStars i) = rOpen i (zStars i) := by
              dsimp only [rTabReal]; rw [hch]; simp
            refine ⟨funext fun z => ?_, by simp [hopen_zS]⟩
            rcases eq_or_ne z (zStars i) with rfl | hz
            · simp [hopen_zS]
            · dsimp only [rTabReal]; rw [hch]; simp [hz]
        let ψ : Big → Big := fun ⟨⟨zStars, rZs, rOpen⟩, uSeeds⟩ =>
          ((zStars, rZs,
            fun i z => if pp.getLsbD i.val && (z != zStars i) then uSeeds (.inr (i, z)) else rOpen i z),
           fun u => match u with
             | .inl j => uSeeds (.inl j)
             | .inr (i, z) => if pp.getLsbD i.val && (z != zStars i) then rOpen i z else uSeeds (.inr (i, z)))
        have hψ_invol : ∀ bg : Big, ψ (ψ bg) = bg := by
          rintro ⟨⟨zStars, rZs, rOpen⟩, uSeeds⟩
          refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun z => ?_)))
            (funext fun u => ?_)
          · dsimp only [ψ]
            cases (pp.getLsbD i.val && (z != zStars i)) <;> simp
          · cases u with
            | inl j => rfl
            | inr iz =>
              rcases iz with ⟨i, z⟩
              dsimp only [ψ]
              cases (pp.getLsbD i.val && (z != zStars i)) <;> simp
        let g (rS : NaorProverRand t n) : ℝ :=
          if D (assembleNaorView t n rel x pp rS.2.1 rS.2.2.1 rS.2.2.2
            (fun u => naorParityCommitment.commit (bFn rS.2.1 u)
              (match u with | .inl j => rS.1 j | .inr (i, z) => rS.2.2.2 i z)))
          then 1 else 0
        change (uniformDist (NaorProverRand t n)).expect g = _
        have hlift : (uniformDist (NaorProverRand t n)).expect g =
            (uniformDist Big).expect (fun bg =>
              g (bg.2 ∘ Sum.inl, bg.1.1, bg.1.2.1, bg.1.2.2)) := by
          let eBig : Big ≃ NaorProverRand t n × (Fin t × BitVec n → BitVec 2) :=
            { toFun := fun ⟨⟨zS, rZ, rO⟩, uS⟩ => ((uS ∘ Sum.inl, zS, rZ, rO), uS ∘ Sum.inr)
              invFun := fun ⟨⟨rW, zS, rZ, rO⟩, uE⟩ =>
                ((zS, rZ, rO), fun u => match u with | .inl j => rW j | .inr iz => uE iz)
              left_inv := fun ⟨⟨_, _, _⟩, uS⟩ => by
                refine Prod.ext rfl (funext fun u => ?_)
                cases u <;> rfl
              right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
          unfold Dist.expect
          have hcard_eq : (Fintype.card Big : ℝ) =
              (Fintype.card (NaorProverRand t n) : ℝ) *
                (Fintype.card (Fin t × BitVec n → BitVec 2) : ℝ) := by
            rw [Fintype.card_congr eBig, Fintype.card_prod, Nat.cast_mul]
          have hsum_e : ∑ bg : Big,
                (uniformDist Big).pmf bg * g (bg.2 ∘ Sum.inl, bg.1.1, bg.1.2.1, bg.1.2.2) =
              ∑ p : NaorProverRand t n × (Fin t × BitVec n → BitVec 2),
                (uniformDist Big).pmf (eBig.symm p) * g p.1 := by
            refine Fintype.sum_equiv eBig _ _ fun bg => ?_
            rcases bg with ⟨⟨zS, rZ, rO⟩, uS⟩
            simp [eBig]
          rw [hsum_e]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun rS _ => ?_
          simp_rw [uniformDist_pmf, hcard_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hpos : (0 : ℝ) < Fintype.card (Fin t × BitVec n → BitVec 2) :=
            Nat.cast_pos.2 Fintype.card_pos
          field_simp [hpos.ne']
        rw [hlift]
        have hψ_sum : (uniformDist Big).expect (fun bg =>
              g (bg.2 ∘ Sum.inl, bg.1.1, bg.1.2.1, bg.1.2.2)) =
            (uniformDist Big).expect (fun bg =>
              let b' := ψ bg
              g (b'.2 ∘ Sum.inl, b'.1.1, b'.1.2.1, b'.1.2.2)) := by
          unfold Dist.expect
          refine (Fintype.sum_bijective ψ
            ⟨fun a b h => by have := congrArg ψ h; rwa [hψ_invol, hψ_invol] at this,
             fun y => ⟨ψ y, hψ_invol y⟩⟩ _ _ fun bg => ?_).symm
          simp [uniformDist_pmf]
        rw [hψ_sum]
        have hpoint : ∀ bg : Big,
            (let b' := ψ bg; g (b'.2 ∘ Sum.inl, b'.1.1, b'.1.2.1, b'.1.2.2)) =
              dummyEval bFn bg.1.1 bg.1.2.1 bg.1.2.2 bg.2 := by
          rintro ⟨⟨zStars, rZs, rOpen⟩, uSeeds⟩
          have hc := hconst_dummy (zStars, rZs, rOpen) (uSeeds ∘ Sum.inl) (uSeeds ∘ Sum.inr)
          dsimp only at hc
          dsimp only [ψ, g, dummyEval, Function.comp_def] at hc ⊢
          have hu_eq : (fun u : NaorUnopenedIdx t n =>
              naorParityCommitment.commit (bFn zStars u)
                (match u with | .inl j => uSeeds (.inl j) | .inr (i, z) => uSeeds (.inr (i, z)))) =
              (fun u => naorParityCommitment.commit (bFn zStars u) (uSeeds u)) := by
            funext u; rcases u with j | ⟨i, z⟩ <;> rfl
          rw [hc, hu_eq]
        simp_rw [hpoint]
        unfold Dist.expect
        rw [Fintype.sum_prod_type]
        have hcard_big : (Fintype.card Big : ℝ)⁻¹ =
            (Fintype.card OpenSeeds : ℝ)⁻¹ *
              (Fintype.card (NaorUnopenedIdx t n → BitVec 2) : ℝ)⁻¹ := by
          rw [Fintype.card_prod, Nat.cast_mul, mul_inv]
        refine Finset.sum_congr rfl fun os _ => ?_
        simp_rw [uniformDist_pmf, hcard_big, mul_assoc, ← Finset.mul_sum]
      rw [hfactor_unop bReal, hfactor_unop (fun _ => bSim)]
      unfold Dist.expect
      refine Finset.sum_congr rfl fun os _ => ?_
      congr 1
      have hhyb := naorVec_hybrid_expect_eq (bReal os.1) bSim (hD x pp os.1 os.2.1 os.2.2)
      rw [Dist.expect_map, Dist.expect_map] at hhyb
      exact hhyb
    rw [Finset.sum_congr rfl fun pp _ => hpp_eq pp, sub_self, abs_zero]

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

/-- Standard two-world irreflexive transitive `GL` frame `0 → 1` (`Fin 2`, `i < j`), providing
canonical root evaluation `Holds` at world `0` where both `⊥` and `□ ⊥` are false. -/
def glStdFrame : FiniteGLFrame.{0} where
  W := Fin 2
  R i j := i.val < j.val
  irrefl w h := Nat.lt_irrefl w.val h
  trans _ _ _ h₁ h₂ := Nat.lt_trans h₁ h₂

/-- Standard finite `GL` model over `glStdFrame` with empty atomic valuation. -/
def glStdModel (α : Type*) : FiniteGLModel α where
  frame := glStdFrame
  val _ _ := False

/-- **Concrete Gödel–Löb Provability Instance (`glLobProvability`)**:
instantiates `LobProvability` directly over `SOA.Logic.ProvabilityLogic.ModalForm α` and Hilbert
derivability `GLDerivable`, using `gl_comp`, `GLDerivable.ax_K`, `GLDerivable.nec`, `gl_lob_rule`,
and Kripke soundness `gl_sound` at root world `0` of `glStdModel α`. -/
def glLobProvability {α : Type*} : LobProvability (ModalForm α) where
  imp := ModalForm.imp
  box := ModalForm.box
  Prov := GLDerivable
  Holds := forces (glStdModel α) (0 : Fin 2)
  mp := GLDerivable.mp
  imp_trans := gl_comp
  K {φ ψ} := GLDerivable.ax_K φ ψ
  nec := GLDerivable.nec
  lob := gl_lob_rule
  sound h := gl_sound h (glStdModel α) (0 : Fin 2)

/-- **Consistency & Unprovability of Consistency for `glLobProvability`**:
using `gl_not_derivable_consistency` and `gl_box_mono`, `GLDerivable` neither proves `⊥` nor
proves its own consistency `∼ □ ⊥`, and both `⊥` and `□ ⊥` fail at `glLobProvability.Holds`. -/
theorem glLobProvability_consistent :
    ¬ (@glLobProvability ℕ).Prov .bot ∧
    ¬ (@glLobProvability ℕ).Prov (ModalForm.neg (.box .bot)) ∧
    ¬ (@glLobProvability ℕ).Holds .bot ∧
    ¬ (@glLobProvability ℕ).Holds (.box .bot) := by
  refine ⟨?_, ?_, fun h => h, fun h => h (1 : Fin 2) Nat.zero_lt_one⟩
  · intro hbot
    exact gl_not_derivable_consistency (GLDerivable.mp (gl_efq _) hbot)
  · intro hcon
    have hntop_bot : GLDerivable (ModalForm.imp (ModalForm.neg (ModalForm.top : ModalForm ℕ)) .bot) :=
      gl_of_propTaut _ fun v => by
        cases hv : propEval v .bot <;> simp [ModalForm.neg, ModalForm.top, propEval]
    have hbox : GLDerivable (ModalForm.imp (.box (ModalForm.neg ModalForm.top)) (.box .bot)) :=
      gl_box_mono hntop_bot
    have hdia : GLDerivable (ModalForm.imp (ModalForm.neg (.box .bot)) (ModalForm.dia ModalForm.top)) :=
      GLDerivable.mp (gl_contra_rev _ _) hbox
    exact gl_not_derivable_consistency (GLDerivable.mp hdia hcon)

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

/-- **Glass-Box Löbian Extortion over `GLDerivable` (`glassBox_gl_lobian_extortion`)**:
specializes `glassBox_lobian_extortion_ceiling` directly to Gödel–Löb provability logic
`SOA.Logic.ProvabilityLogic.GLDerivable`, discharging axiom `4` (`□ φ → □ □ φ`) automatically
via `gl_four`. -/
theorem glassBox_gl_lobian_extortion {α : Type*}
    (yields uncondExtort : ModalForm α) (a₁ a₂ : BaseAct)
    (hSEB_spec : GLDerivable (.imp (.box yields) uncondExtort))
    (hPrudent : GLDerivable (.imp (.box uncondExtort) yields))
    (hyields_sem : glLobProvability.Holds yields → a₁ = .Yield)
    (hextort_sem : glLobProvability.Holds uncondExtort → a₂ = .Extort) :
    GLDerivable yields ∧ GLDerivable uncondExtort ∧
      a₁ = .Yield ∧ a₂ = .Extort ∧
      basePayoff₁ a₁ a₂ = 3 / 2 ∧ basePayoff₂ a₁ a₂ = 7 :=
  glassBox_lobian_extortion_ceiling glLobProvability yields uncondExtort a₁ a₂
    hSEB_spec (gl_four yields) hPrudent hyields_sem hextort_sem

/-- Syntactic de Jongh–Sambin modal fixed point `yields ⟷ □ (□ yields)` in `ModalForm ℕ`
representing `Prudent` (`yields ⟷ □ uncondExtort`) facing `SmartExtortBot`
(`uncondExtort := □ yields`). -/
def glLobYields : ModalForm ℕ :=
  modalFixedPoint 0 (.box (.box (.atom 0)))

/-- Syntactic `SmartExtortBot` modal sentence `□ glLobYields` in `ModalForm ℕ`. -/
def glLobExtort : ModalForm ℕ :=
  .box glLobYields

/-- **Concrete `GLDerivable` Witness for `glassBox_lobian_extortion_ceiling`
(`gl_lobian_extortion_witness`)**:
over genuine Gödel–Löb provability logic `GLDerivable` (`¬ ⊢_GL ⊥` by
`gl_not_derivable_consistency`), the de Jongh–Sambin fixed-point sentences `glLobYields` and
`glLobExtort` satisfy the exact `Prudent` and `SmartExtortBot` modal biconditionals
`⊢_GL (glLobYields ⟷ □ glLobExtort)` and `⊢_GL (glLobExtort ⟷ □ glLobYields)`, are both
`GL`-derivable (and accepted by the computable `decideGL` prover), and force the conditional
agents `(m1Act, sebAct)` to `(Yield, Extort)` with payoffs `(3 / 2, 7)`. -/
theorem gl_lobian_extortion_witness :
    let m1Act : BaseAct :=
      @ite _ (glLobProvability.Holds glLobYields) (Classical.propDecidable _) .Yield .Fair
    let sebAct : BaseAct :=
      @ite _ (glLobProvability.Holds glLobExtort) (Classical.propDecidable _) .Extort .Fair
    ¬ GLDerivable (.bot : ModalForm ℕ) ∧
    GLDerivable (ModalForm.iff glLobYields (.box glLobExtort)) ∧
    GLDerivable (ModalForm.iff glLobExtort (.box glLobYields)) ∧
    GLDerivable glLobYields ∧
    GLDerivable glLobExtort ∧
    decideGL glLobYields = true ∧
    decideGL glLobExtort = true ∧
    (glLobProvability.Holds glLobYields ↔ m1Act = .Yield) ∧
    (glLobProvability.Holds glLobExtort ↔ sebAct = .Extort) ∧
    m1Act = .Yield ∧ sebAct = .Extort ∧
    basePayoff₁ m1Act sebAct = 3 / 2 ∧ basePayoff₂ m1Act sebAct = 7 := by
  classical
  have hfp : GLDerivable (ModalForm.iff glLobYields (.box glLobExtort)) := by
    simpa [glLobYields, glLobExtort, ModalForm.subst] using
      (gl_modal_fixed_point (x := (0 : ℕ)) (φ := .box (.box (.atom 0))) rfl).2
  have hseb_iff : GLDerivable (ModalForm.iff glLobExtort (.box glLobYields)) :=
    gl_iff_refl (.box glLobYields)
  let m1Act : BaseAct :=
    @ite _ (glLobProvability.Holds glLobYields) (Classical.propDecidable _) .Yield .Fair
  let sebAct : BaseAct :=
    @ite _ (glLobProvability.Holds glLobExtort) (Classical.propDecidable _) .Extort .Fair
  have hm1_iff : glLobProvability.Holds glLobYields ↔ m1Act = .Yield := by
    dsimp only [m1Act]
    split_ifs with h
    · exact ⟨fun _ => rfl, fun _ => h⟩
    · exact ⟨fun hh => False.elim (h hh), fun heq => by cases heq⟩
  have hseb_sem : glLobProvability.Holds glLobExtort ↔ sebAct = .Extort := by
    dsimp only [sebAct]
    split_ifs with h
    · exact ⟨fun _ => rfl, fun _ => h⟩
    · exact ⟨fun hh => False.elim (h hh), fun heq => by cases heq⟩
  obtain ⟨hpy, hpe, ha₁, ha₂, hu₁, hu₂⟩ :=
    glassBox_gl_lobian_extortion glLobYields glLobExtort m1Act sebAct
      (gl_iff_mpr hseb_iff) (gl_iff_mpr hfp) hm1_iff.1 hseb_sem.1
  exact ⟨glLobProvability_consistent.1, hfp, hseb_iff, hpy, hpe,
    (decideGL_iff_derivable glLobYields).2 hpy,
    (decideGL_iff_derivable glLobExtort).2 hpe,
    hm1_iff, hseb_sem, ha₁, ha₂, hu₁, hu₂⟩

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

/-- Computable 12-entry commitment-oblivious bounded behavioral policy
`(ClauseTag, valid) → BaseAct × BitVec k`. Evaluating only `(v.tag, v.valid)` (never branching on
raw commitment bytes `v.com`) eliminates commitment-dependent split-brain policies by type! -/
abbrev BoundedPolicy (k : ℕ) := ClauseTag → Bool → BaseAct × BitVec k

/-- Evaluate a `BoundedPolicy k` on an opponent's `PublicView Com`. -/
def evalBoundedPolicy {Com : Type*} {k : ℕ} (P : BoundedPolicy k) (v : PublicView Com) :
    BaseAct × BitVec k :=
  P v.tag v.valid

/-- **Extensional behavioral contract semantics (`SatisfiesClause`)** on `BoundedPolicy k`:
* `.symFair`: plays `Fair` whenever the opponent presents a valid `.symFair` receipt;
* `.constAct a`: unconditionally plays `a` on every `(tag, valid)` pair;
* `.unattested`: imposes no behavioral restriction. -/
def SatisfiesClause {k : ℕ} (P : BoundedPolicy k) : ClauseTag → Prop
  | .symFair => (P .symFair true).1 = .Fair
  | .constAct a => ∀ (t : ClauseTag) (val : Bool), (P t val).1 = a
  | .unattested => True

/-- **100% Computable Boolean Clause Checker (`checkBoundedClause`)** — zero `Classical`! -/
def checkBoundedClause {k : ℕ} (B : BoundedPolicy k) : ClauseTag → Bool
  | .symFair => (B .symFair true).1 == .Fair
  | .constAct a =>
    (List.finRange 6).all fun i =>
      let t := ClauseTag.equivFin6.symm i
      ((B t true).1 == a) && ((B t false).1 == a)
  | .unattested => true

/-- Exact decidability equivalence between `checkBoundedClause` and `SatisfiesClause`. -/
theorem checkBoundedClause_eq_true_iff {k : ℕ} (P : BoundedPolicy k) (tag : ClauseTag) :
    checkBoundedClause P tag = true ↔ SatisfiesClause P tag := by
  cases tag with
  | symFair =>
    simp [checkBoundedClause, SatisfiesClause]
  | constAct a =>
    simp only [checkBoundedClause, SatisfiesClause, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h t val
      have hi := h (ClauseTag.equivFin6 t)
      simp only [Equiv.symm_apply_apply] at hi
      cases val
      · exact hi.2
      · exact hi.1
    · intro h i
      exact ⟨h _ true, h _ false⟩
  | unattested =>
    simp [checkBoundedClause, SatisfiesClause]

/-- Prudent selective-ZK policy: cooperates (`Fair`) on valid `.symFair`, plays the unique strict
best response `a.bestResp` against any valid unconditional commitment `.constAct a` (so `Yield`
against `RockExtortBot`!), and plays `Defect` otherwise. -/
def zkFairPrudentPolicy (k : ℕ) : BoundedPolicy k := fun tag valid =>
  if !valid then (.Defect, 0)
  else match tag with
    | .symFair => (.Fair, 0)
    | .constAct a => (a.bestResp, 0)
    | .unattested => (.Defect, 0)

/-- Stubborn selective-ZK policy: cooperates (`Fair`) on valid `.symFair`, stubbornly plays `Fair`
(refusing to yield!) against `.constAct .Extort`, and plays `Defect` otherwise. -/
def zkFairStubbornPolicy (k : ℕ) : BoundedPolicy k := fun tag valid =>
  if !valid then (.Defect, 0)
  else match tag with
    | .symFair => (.Fair, 0)
    | .constAct .Extort => (.Fair, 0)
    | _ => (.Defect, 0)

/-- Unconditional constant policy always playing `(a, g)`. -/
def constPolicy {k : ℕ} (a : BaseAct) (g : BitVec k) : BoundedPolicy k :=
  fun _ _ => (a, g)

theorem zkFairPrudentPolicy_satisfies_symFair (k : ℕ) :
    SatisfiesClause (zkFairPrudentPolicy k) .symFair := rfl

theorem zkFairStubbornPolicy_satisfies_symFair (k : ℕ) :
    SatisfiesClause (zkFairStubbornPolicy k) .symFair := rfl

theorem constPolicy_satisfies_constAct {k : ℕ} (a : BaseAct) (g : BitVec k) :
    SatisfiesClause (constPolicy a g) (.constAct a) := fun _ _ => rfl

/-- **Prudence of `zkFairPrudentPolicy`**: against any publicly committed unconditional action
`a` (in particular `RockExtortBot`, `a = .Extort`), `zkFairPrudentPolicy` plays the unique strict
best response `a.bestResp` (`Yield`, earning `3 / 2` instead of `-2`). -/
theorem zkFairPrudentPolicy_prudent {Com : Type*} {k : ℕ} (c : Com) (a : BaseAct) :
    (evalBoundedPolicy (zkFairPrudentPolicy k) ⟨c, .constAct a, true⟩).1 = a.bestResp ∧
    basePayoff₁ (evalBoundedPolicy (zkFairPrudentPolicy k) ⟨c, .constAct .Extort, true⟩).1
      .Extort = 3 / 2 ∧
    basePayoff₁ (evalBoundedPolicy (zkFairStubbornPolicy k) ⟨c, .constAct .Extort, true⟩).1
      .Extort = -2 := by
  refine ⟨by simp [evalBoundedPolicy, zkFairPrudentPolicy], ?_, ?_⟩
  · simp [evalBoundedPolicy, zkFairPrudentPolicy, BaseAct.bestResp, basePayoff₁]
  · simp [evalBoundedPolicy, zkFairStubbornPolicy, basePayoff₁]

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

/-- A `Code` machine `M` realizes commitment-oblivious policy `P : BoundedPolicy k` under commitment
encoding `comToNat : Com → ℕ`. -/
def RealizesPolicy {Com : Type*} {k : ℕ} (comToNat : Com → ℕ) (M : Code) (P : BoundedPolicy k) :
    Prop :=
  ∀ v : PublicView Com,
    M.eval (gameInput (encodeView (comToNat v.com) v.tag v.valid)) =
      Part.some (encodeMove (evalBoundedPolicy P v).1 (evalBoundedPolicy P v).2)

theorem zkFairPrudentCode_spec {Com : Type*} (comToNat : Com → ℕ) (k : ℕ) (s : BitVec k) :
    HoldsSecret (zkFairPrudentCode k s) s ∧
    RealizesPolicy comToNat (zkFairPrudentCode k s) (zkFairPrudentPolicy k) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [HoldsSecret, secretQuery, eval_zkFairPrudentCode, zkFairPrudentStep]
  · rw [eval_zkFairPrudentCode]
    rcases v with ⟨c, tag, valid⟩
    cases valid with
    | false =>
      simp [gameInput, encodeView, encodeMove, zkFairPrudentStep, evalBoundedPolicy,
        zkFairPrudentPolicy]
    | true =>
      cases tag with
      | symFair | unattested =>
        simp [gameInput, encodeView, encodeMove, zkFairPrudentStep, evalBoundedPolicy,
          zkFairPrudentPolicy, ClauseTag.toNat]
      | constAct a =>
        cases a <;>
          simp [gameInput, encodeView, encodeMove, zkFairPrudentStep, evalBoundedPolicy,
            zkFairPrudentPolicy, ClauseTag.toNat, BaseAct.bestResp]

theorem zkFairStubbornCode_spec {Com : Type*} (comToNat : Com → ℕ) (k : ℕ) (s : BitVec k) :
    HoldsSecret (zkFairStubbornCode k s) s ∧
    RealizesPolicy comToNat (zkFairStubbornCode k s) (zkFairStubbornPolicy k) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [HoldsSecret, secretQuery, eval_zkFairStubbornCode, zkFairStubbornStep]
  · rw [eval_zkFairStubbornCode]
    rcases v with ⟨c, tag, valid⟩
    cases valid with
    | false =>
      simp [gameInput, encodeView, encodeMove, zkFairStubbornStep, evalBoundedPolicy,
        zkFairStubbornPolicy]
    | true =>
      cases tag with
      | symFair | unattested =>
        simp [gameInput, encodeView, encodeMove, zkFairStubbornStep, evalBoundedPolicy,
          zkFairStubbornPolicy, ClauseTag.toNat]
      | constAct a =>
        cases a <;>
          simp [gameInput, encodeView, encodeMove, zkFairStubbornStep, evalBoundedPolicy,
            zkFairStubbornPolicy, ClauseTag.toNat]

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
        simpa [evalBoundedPolicy, zkFairPrudentPolicy, zkFairStubbornPolicy, BaseAct.bestResp]
          using h1.symm.trans h2
      exact Part.some_inj.1 h12
    have hact := congrArg (fun n => (decodeMove k n).1) hmv
    simp only [decodeMove_encodeMove] at hact
    exact BaseAct.noConfusion hact

/-! #### Unified `TranslucentProtocol` Interface & Computable Commit-and-Prove Instantiation -/

/-- Unified Selective Zero-Knowledge Program Equilibrium protocol over commitment-oblivious
`BoundedPolicy k`, parameterized by commitment space `Com`, secret bit-length `k`, distinguisher
class `Adv`, zero-knowledge hiding error `ε_zk`, and contract/execution soundness error `ε_sound`. -/
structure TranslucentProtocol (Com : Type*) [Fintype Com] [DecidableEq Com] (k : ℕ) where
  publish : BoundedPolicy k → BitVec k → ClauseTag → Bounded.Dist (PublicView Com)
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

/-- Computable equivalence `BaseAct ≃ BitVec 2`. -/
def baseActEquivBitVec2 : BaseAct ≃ BitVec 2 where
  toFun
    | .Fair => 0#2
    | .Defect => 1#2
    | .Extort => 2#2
    | .Yield => 3#2
  invFun v :=
    if v == 0#2 then .Fair
    else if v == 1#2 then .Defect
    else if v == 2#2 then .Extort
    else .Yield
  left_inv a := by cases a <;> decide
  right_inv v := by revert v; decide

/-- Computable equivalence `(ClauseTag × Bool) ≃ Fin 12`. -/
def clauseValidEquivFin12 : ClauseTag × Bool ≃ Fin 12 where
  toFun p := ⟨2 * (ClauseTag.equivFin6 p.1).val + p.2.toNat, by
    have h := (ClauseTag.equivFin6 p.1).isLt
    cases p.2 <;> simp <;> omega⟩
  invFun i := (ClauseTag.equivFin6.symm ⟨i.val / 2, by omega⟩, i.val % 2 == 1)
  left_inv p := by
    rcases p with ⟨t, b⟩
    cases t with
    | symFair | unattested => cases b <;> rfl
    | constAct a => cases a <;> cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Bit-width `12 * (2 + k) + k` of a committed `(BoundedPolicy k, BitVec k)` message. -/
abbrev epdsMsgBits (k : ℕ) : ℕ := 12 * (2 + k) + k

/-- Computable lossless encoding `(BoundedPolicy k × BitVec k) ≃ BitVec (epdsMsgBits k)`. -/
def epdsMsgEquiv (k : ℕ) : BoundedPolicy k × BitVec k ≃ BitVec (epdsMsgBits k) :=
  let eMove : BaseAct × BitVec k ≃ BitVec (2 + k) :=
    (baseActEquivBitVec2.prodCongr (Equiv.refl (BitVec k))).trans (bitVecProdEquiv 2 k)
  let ePol : BoundedPolicy k ≃ (Fin 12 → BitVec (2 + k)) :=
    { toFun := fun B i =>
        let tb := clauseValidEquivFin12.symm i
        eMove (B tb.1 tb.2)
      invFun := fun f t b => eMove.symm (f (clauseValidEquivFin12 (t, b)))
      left_inv := fun B => funext fun t => funext fun b => by simp
      right_inv := fun f => funext fun i => by simp }
  ((ePol.trans (finPiBitVecEquiv 12 (2 + k))).prodCongr (Equiv.refl (BitVec k))).trans
    (bitVecProdEquiv (12 * (2 + k)) k)

/-- Round-1 contract statement `(hk, com, tag)` for `G_EPDS`. -/
structure EPDSContractStmt (Key Com : Type*) where
  hk : Key
  com : Com
  tag : ClauseTag
  deriving DecidableEq

/-- Round-2 execution-binding statement `(hk, com, oppView, move)` for `G_EPDS`, binding `move`
to `evalBoundedPolicy B oppView` on the **actual** opponent `PublicView Com`! -/
structure EPDSExecStmt (Key Com : Type*) (k : ℕ) where
  hk : Key
  com : Com
  oppView : PublicView Com
  move : BaseAct × BitVec k
  deriving DecidableEq

/-- **100% Computable Round-1 Contract NP Relation (`epdsContractRel`)**:
verifies `kcs.commit hk (encode (B, s)) r == com && checkBoundedClause B tag`! -/
def epdsContractRel {Key Rand Com : Type*} [Fintype Key] [Nonempty Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com] {k : ℕ}
    (kcs : KeyedCommitmentScheme Key (BitVec (epdsMsgBits k)) Rand Com)
    (stmt : EPDSContractStmt Key Com)
    (w : (BoundedPolicy k × BitVec k) × Rand) : Bool :=
  (kcs.commit stmt.hk (epdsMsgEquiv k w.1) w.2 == stmt.com) &&
  checkBoundedClause w.1.1 stmt.tag

/-- **100% Computable Round-2 Execution-Binding NP Relation (`epdsExecRel`)**:
verifies `kcs.commit hk (encode (B, s)) r == com && (evalBoundedPolicy B oppView == move)`! -/
def epdsExecRel {Key Rand Com : Type*} [Fintype Key] [Nonempty Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com] {k : ℕ}
    (kcs : KeyedCommitmentScheme Key (BitVec (epdsMsgBits k)) Rand Com)
    (stmt : EPDSExecStmt Key Com k)
    (w : (BoundedPolicy k × BitVec k) × Rand) : Bool :=
  (kcs.commit stmt.hk (epdsMsgEquiv k w.1) w.2 == stmt.com) &&
  (evalBoundedPolicy w.1.1 stmt.oppView == stmt.move)

/-- Computable witness-packing equivalence for `naorVecCommitment (epdsMsgBits k)`. -/
def epdsNaorWitEquiv (k : ℕ) :
    ((BoundedPolicy k × BitVec k) × (Fin (epdsMsgBits k) → BitVec 2)) ≃
      BitVec (epdsMsgBits k + epdsMsgBits k * 2) :=
  ((epdsMsgEquiv k).prodCongr (finPiBitVecEquiv (epdsMsgBits k) 2)).trans
    (bitVecProdEquiv (epdsMsgBits k) (epdsMsgBits k * 2))

/-- **Concrete Computable Commit-and-Prove Protocol (`naorTranslucentProtocol`)**:
100% computable, zero-`Classical` commit-and-prove instantiation committing directly to `(P, s)` via
`naorVecCommitment (epdsMsgBits k)` (`PerfectlyBinding` against `Set.univ`, `ε_bind = 0`), proving
`epdsContractRel` via `naorCutAndChooseNIZK t`, and setting `valid` via the **computable** verifier
`naorVerify`, achieving exact `ε_zk = 0` against `CoordTapeBoundedAdv3` and `2 / 2^t` two-round
execution-bound soundness error! -/
noncomputable def naorTranslucentProtocol (t k : ℕ) :
    TranslucentProtocol (Fin (epdsMsgBits k) → BitVec 3) k where
  publish P s tag :=
    let msg := epdsMsgEquiv k (P, s)
    let kcs := KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (epdsMsgBits k))
    let N := NIZKSystem.ofWitEquiv (epdsNaorWitEquiv k)
      (naorCutAndChooseNIZK t (epdsMsgBits k + epdsMsgBits k * 2)
        (fun st wBits => epdsContractRel kcs st ((epdsNaorWitEquiv k).symm wBits)))
    (prodDist (uniformDist (Fin (epdsMsgBits k) → BitVec 2))
      (prodDist (uniformDist (BitVec t))
        (uniformDist (NaorProverRand t (epdsMsgBits k + epdsMsgBits k * 2))))).map
      fun ⟨rCom, pp, rP⟩ =>
        let com := (naorVecCommitment (epdsMsgBits k)).commit msg rCom
        let stmt : EPDSContractStmt Unit (Fin (epdsMsgBits k) → BitVec 3) := ⟨(), com, tag⟩
        let prf := N.prove pp stmt ((P, s), rCom) rP
        ⟨com, tag, N.verify pp stmt prf⟩
  Adv := {D | ∀ (tag : ClauseTag) (valid : Bool),
    (fun c : Fin (epdsMsgBits k) → BitVec 3 => D ⟨c, tag, valid⟩) ∈
      CoordTapeBoundedAdv3 (Fin (epdsMsgBits k))}
  ε_zk := 0
  ε_sound := 2 / (2 : ℝ) ^ t
  ε_zk_nonneg := le_rfl
  ε_sound_nonneg := by positivity
  completeness P s tag hsat v hpos := by
    let msg := epdsMsgEquiv k (P, s)
    let kcs := KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (epdsMsgBits k))
    let N := NIZKSystem.ofWitEquiv (epdsNaorWitEquiv k)
      (naorCutAndChooseNIZK t (epdsMsgBits k + epdsMsgBits k * 2)
        (fun st wBits => epdsContractRel kcs st ((epdsNaorWitEquiv k).symm wBits)))
    simp only [Dist.map_pmf] at hpos
    have hne : (univ.filter fun tup : (Fin (epdsMsgBits k) → BitVec 2) ×
          BitVec t × NaorProverRand t (epdsMsgBits k + epdsMsgBits k * 2) =>
        (let com := (naorVecCommitment (epdsMsgBits k)).commit msg tup.1
         let stmt : EPDSContractStmt Unit (Fin (epdsMsgBits k) → BitVec 3) := ⟨(), com, tag⟩
         (⟨com, tag, N.verify tup.2.1 stmt (N.prove tup.2.1 stmt ((P, s), tup.1) tup.2.2)⟩ :
           PublicView (Fin (epdsMsgBits k) → BitVec 3))) = v).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.sum_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨⟨rCom, pp, rP⟩, hmem⟩ := hne
    have hv := (Finset.mem_filter.1 hmem).2
    rw [← hv]
    have hchk := (checkBoundedClause_eq_true_iff P tag).2 hsat
    have hrel : epdsContractRel kcs ⟨(), (naorVecCommitment (epdsMsgBits k)).commit msg rCom, tag⟩
        ((P, s), rCom) = true := by
      simp [epdsContractRel, kcs, KeyedCommitmentScheme.ofUnkeyed, msg, hchk]
    exact ⟨rfl, N.completeness pp _ ((P, s), rCom) rP hrel⟩
  selectiveZK P₁ P₂ s₁ s₂ tag h₁ h₂ D hD := by
    let kcs := KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (epdsMsgBits k))
    let N := NIZKSystem.ofWitEquiv (epdsNaorWitEquiv k)
      (naorCutAndChooseNIZK t (epdsMsgBits k + epdsMsgBits k * 2)
        (fun st wBits => epdsContractRel kcs st ((epdsNaorWitEquiv k).symm wBits)))
    let Dc : (Fin (epdsMsgBits k) → BitVec 3) → Bool := fun c => D ⟨c, tag, true⟩
    have hDc : Dc ∈ CoordTapeBoundedAdv3 (Fin (epdsMsgBits k)) := hD tag true
    have hrew (P : BoundedPolicy k) (s : BitVec k) (hP : SatisfiesClause P tag) :
        ((prodDist (uniformDist (Fin (epdsMsgBits k) → BitVec 2))
          (prodDist (uniformDist (BitVec t))
            (uniformDist (NaorProverRand t (epdsMsgBits k + epdsMsgBits k * 2))))).map
          fun ⟨rCom, pp, rP⟩ =>
            let msg := epdsMsgEquiv k (P, s)
            let com := (naorVecCommitment (epdsMsgBits k)).commit msg rCom
            let stmt : EPDSContractStmt Unit (Fin (epdsMsgBits k) → BitVec 3) := ⟨(), com, tag⟩
            let prf := N.prove pp stmt ((P, s), rCom) rP
            (⟨com, tag, N.verify pp stmt prf⟩ :
              PublicView (Fin (epdsMsgBits k) → BitVec 3))).expect
          (fun v => if D v then (1 : ℝ) else 0) =
        ((naorVecCommitment (epdsMsgBits k)).commitDist (epdsMsgEquiv k (P, s))).expect
          (fun c => if Dc c then (1 : ℝ) else 0) := by
      rw [Dist.expect_map, CommitmentScheme.commitDist, Dist.expect_map]
      have hchk := (checkBoundedClause_eq_true_iff P tag).2 hP
      have hver : ∀ (rCom : Fin (epdsMsgBits k) → BitVec 2) (pp : BitVec t)
          (rP : NaorProverRand t (epdsMsgBits k + epdsMsgBits k * 2)),
          let msg := epdsMsgEquiv k (P, s)
          let com := (naorVecCommitment (epdsMsgBits k)).commit msg rCom
          let stmt : EPDSContractStmt Unit (Fin (epdsMsgBits k) → BitVec 3) := ⟨(), com, tag⟩
          N.verify pp stmt (N.prove pp stmt ((P, s), rCom) rP) = true := by
        intro rCom pp rP msg com stmt
        refine N.completeness pp stmt ((P, s), rCom) rP ?_
        simp [epdsContractRel, kcs, KeyedCommitmentScheme.ofUnkeyed, msg, com, stmt, hchk]
      rw [prodDist_expect]
      unfold Dist.expect
      refine Finset.sum_congr rfl fun rCom _ => ?_
      have hconst : ∀ pr : BitVec t × NaorProverRand t (epdsMsgBits k + epdsMsgBits k * 2),
          (let msg := epdsMsgEquiv k (P, s)
           let com := (naorVecCommitment (epdsMsgBits k)).commit msg rCom
           let stmt : EPDSContractStmt Unit (Fin (epdsMsgBits k) → BitVec 3) := ⟨(), com, tag⟩
           if D ⟨com, tag, N.verify pr.1 stmt (N.prove pr.1 stmt ((P, s), rCom) pr.2)⟩
           then (1 : ℝ) else 0) =
          (if Dc ((naorVecCommitment (epdsMsgBits k)).commit (epdsMsgEquiv k (P, s)) rCom)
           then (1 : ℝ) else 0) := by
        intro ⟨pp, rP⟩
        dsimp only [Dc]
        rw [hver rCom pp rP]
      simp_rw [Function.comp_apply, hconst, ← Finset.sum_mul,
        (prodDist (uniformDist (BitVec t))
          (uniformDist (NaorProverRand t (epdsMsgBits k + epdsMsgBits k * 2)))).sum_eq_one,
        one_mul]
    rw [hrew P₁ s₁ h₁, hrew P₂ s₂ h₂]
    exact naorVecCommitment_computationallyHiding_three (epdsMsgBits k) _ _ Dc hDc

/-! #### Expected Payoffs under Execution-Bound Play & Hollow Commitment Sharpness -/

/-- Execution-bound expected Player 1 payoff in `G_EPDS(k, V, W)` when Player 1 executes honest
policy `P₁` declaring `tag₁` and Player 2 executes honest policy `P₂` declaring `tag₂`. -/
noncomputable def execBoundPayoff₁ {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (V W : ℝ)
    (P₁ P₂ : BoundedPolicy k) (tag₁ tag₂ : ClauseTag) : ℝ :=
  (prodDist (Dist.uniform k) (Dist.uniform k)).expect fun ss =>
    (prodDist (proto.publish P₁ ss.1 tag₁) (proto.publish P₂ ss.2 tag₂)).expect fun vv =>
      epdsPayoff₁ V W ss.1 ss.2 (evalBoundedPolicy P₁ vv.2) (evalBoundedPolicy P₂ vv.1)

/-- Contract-only (unbound) expected Player 2 base payoff when Player 1 plays honest policy `P₁`
on Player 2's published contract view `v₂`, while Player 2 ignores its committed policy `P₂_com`
and substitutes an arbitrary runtime action `a₂_override` (modeling the Hollow-LLM attack). -/
noncomputable def hollowUnboundPayoff₂ {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (P₁ P₂_com : BoundedPolicy k) (tag₂ : ClauseTag)
    (s₂ : BitVec k) (a₂_override : BaseAct) : ℝ :=
  (proto.publish P₂_com s₂ tag₂).expect fun v₂ => basePayoff₂ (evalBoundedPolicy P₁ v₂).1 a₂_override

/-- **Theorem 4a (`hollow_commitment_attack_without_exec_binding`)**:
sharpness witness for the Hollow-LLM / bait-and-switch gap (`arXiv:2607.28884`).
If a protocol verifies *only* the static contract receipt without runtime execution binding, then
`HollowDefectBot` commits honestly to `zkFairPrudentPolicy` under `ClauseTag.symFair` (passing
verification with probability `1`) yet submits `Defect` at runtime:
* `HollowDefectBot` strictly improves its base payoff from `5` to **`6`** (breaking equilibrium);
* `ZKFairPrudent` is exploited down to **`-1`**. -/
theorem hollow_commitment_attack_without_exec_binding {Com : Type*} [Fintype Com] [DecidableEq Com]
    {k : ℕ} (proto : TranslucentProtocol Com k) (s₂ : BitVec k) :
    hollowUnboundPayoff₂ proto (zkFairPrudentPolicy k) (zkFairPrudentPolicy k)
        .symFair s₂ .Defect = 6 ∧
    (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).expect
        (fun v₂ => basePayoff₁ (evalBoundedPolicy (zkFairPrudentPolicy k) v₂).1 .Defect) = -1 := by
  have hsat := zkFairPrudentPolicy_satisfies_symFair k
  have hfair : ∀ v₂, 0 < (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).pmf v₂ →
      (evalBoundedPolicy (zkFairPrudentPolicy k) v₂).1 = .Fair := fun v₂ hpos => by
    obtain ⟨htag, hval⟩ := proto.completeness _ s₂ .symFair hsat v₂ hpos
    simp [evalBoundedPolicy, htag, hval, zkFairPrudentPolicy]
  constructor
  · unfold hollowUnboundPayoff₂ Dist.expect
    have hpt : ∀ v₂,
        (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).pmf v₂ *
            basePayoff₂ (evalBoundedPolicy (zkFairPrudentPolicy k) v₂).1 .Defect =
          (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).pmf v₂ * 6 := fun v₂ => by
      rcases ((proto.publish (zkFairPrudentPolicy k) s₂ .symFair).nonneg v₂).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [hfair v₂ hpos]; norm_num [basePayoff₂, basePayoff₁]
    simp_rw [hpt, ← Finset.sum_mul,
      (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).sum_eq_one, one_mul]
  · unfold Dist.expect
    have hpt : ∀ v₂,
        (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).pmf v₂ *
            basePayoff₁ (evalBoundedPolicy (zkFairPrudentPolicy k) v₂).1 .Defect =
          (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).pmf v₂ * (-1) := fun v₂ => by
      rcases ((proto.publish (zkFairPrudentPolicy k) s₂ .symFair).nonneg v₂).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [hfair v₂ hpos]; norm_num [basePayoff₁]
    simp_rw [hpt, ← Finset.sum_mul,
      (proto.publish (zkFairPrudentPolicy k) s₂ .symFair).sum_eq_one, one_mul]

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

open Classical in
/-- **Explicit-Extractor 2-Round Knowledge-Extraction + Commitment-Binding Lemma
(`two_round_explicit_extractor_binding_bound`)**:
given any `KeyedCommitmentScheme Key Msg Rand Com` with `kcs.ComputationallyBinding BindAdv ε_bind`
(**without** requiring `BindAdv = Set.univ`!), two `NIZKSystem`s `N_c` (Round 1) and `N_e`
(Round 2) whose computable relations both verify `kcs.commit hk msg r = com`, and **explicit
witness extractors** `ext1` and `ext2` whose induced collision-finder
`fun hk => (ext1 hk pp_c, ext2 hk pp_c pp_e)` lies in `BindAdv` for each fixed `(pp_c, pp_e)`,
the probability over `(hk, pp_c, pp_e)` that *both* `N_c.verify` and `N_e.verify` accept without a
single consistent message `m : Msg` opening both relations simultaneously is at most
**`N_c.ε_know + N_e.ε_know + ε_bind`**! -/
theorem two_round_explicit_extractor_binding_bound
    {Key Msg Rand Com StmtC StmtE SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [DecidableEq Msg] [Fintype Rand] [Nonempty Rand]
    [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE]
    (kcs : KeyedCommitmentScheme Key Msg Rand Com)
    {BindAdv : Set (Key → (Msg × Rand) × (Msg × Rand))} {ε_bind : ℝ}
    (hbind : kcs.ComputationallyBinding BindAdv ε_bind)
    {rel_c : StmtC → Msg × Rand → Bool} {rel_e : StmtE → Msg × Rand → Bool}
    (stmtKeyC : StmtC → Key) (stmtComC : StmtC → Com)
    (stmtKeyE : StmtE → Key) (stmtComE : StmtE → Com)
    (hopen_c : ∀ x w, rel_c x w = true → kcs.commit (stmtKeyC x) w.1 w.2 = stmtComC x)
    (hopen_e : ∀ y w, rel_e y w = true → kcs.commit (stmtKeyE y) w.1 w.2 = stmtComE y)
    (N_c : NIZKSystem StmtC (Msg × Rand) SetupC RandC ProofC rel_c)
    (N_e : NIZKSystem StmtE (Msg × Rand) SetupE RandE ProofE rel_e)
    (adv1 : Key → SetupC → StmtC × ProofC)
    (adv2 : Key → SetupC → SetupE → StmtE × ProofE)
    (ext1 : Key → SetupC → Msg × Rand)
    (ext2 : Key → SetupC → SetupE → Msg × Rand)
    (hext1 : ∀ hk, (uniformDist SetupC).probSet
      (univ.filter fun pp_c =>
        let (x, prf) := adv1 hk pp_c
        N_c.verify pp_c x prf = true ∧ rel_c x (ext1 hk pp_c) = false) ≤ N_c.ε_know)
    (hext2 : ∀ hk pp_c, (uniformDist SetupE).probSet
      (univ.filter fun pp_e =>
        let (y, prf) := adv2 hk pp_c pp_e
        N_e.verify pp_e y prf = true ∧ rel_e y (ext2 hk pp_c pp_e) = false) ≤ N_e.ε_know)
    (hsame_com : ∀ hk pp_c pp_e,
      stmtKeyC (adv1 hk pp_c).1 = hk ∧ stmtKeyE (adv2 hk pp_c pp_e).1 = hk ∧
      stmtComE (adv2 hk pp_c pp_e).1 = stmtComC (adv1 hk pp_c).1)
    (hcoll_in : ∀ pp_c pp_e, (fun hk => (ext1 hk pp_c, ext2 hk pp_c pp_e)) ∈ BindAdv) :
    (prodDist (uniformDist Key) (prodDist (uniformDist SetupC) (uniformDist SetupE))).probSet
      (univ.filter fun t =>
        let xc := adv1 t.1 t.2.1
        let ye := adv2 t.1 t.2.1 t.2.2
        N_c.verify t.2.1 xc.1 xc.2 = true ∧
        N_e.verify t.2.2 ye.1 ye.2 = true ∧
        ¬ ∃ (m : Msg) (r₁ r₂ : Rand), rel_c xc.1 (m, r₁) = true ∧ rel_e ye.1 (m, r₂) = true) ≤
      N_c.ε_know + N_e.ε_know + ε_bind := by
  let Joint := prodDist (uniformDist Key) (prodDist (uniformDist SetupC) (uniformDist SetupE))
  let Bad (t : Key × SetupC × SetupE) : Prop :=
    let xc := adv1 t.1 t.2.1
    let ye := adv2 t.1 t.2.1 t.2.2
    N_c.verify t.2.1 xc.1 xc.2 = true ∧ N_e.verify t.2.2 ye.1 ye.2 = true ∧
      ¬ ∃ (m : Msg) (r₁ r₂ : Rand), rel_c xc.1 (m, r₁) = true ∧ rel_e ye.1 (m, r₂) = true
  let indC (hk : Key) (pp_c : SetupC) : ℝ :=
    if N_c.verify pp_c (adv1 hk pp_c).1 (adv1 hk pp_c).2 = true ∧
        rel_c (adv1 hk pp_c).1 (ext1 hk pp_c) = false then 1 else 0
  let indE (hk : Key) (pp_c : SetupC) (pp_e : SetupE) : ℝ :=
    if N_e.verify pp_e (adv2 hk pp_c pp_e).1 (adv2 hk pp_c pp_e).2 = true ∧
        rel_e (adv2 hk pp_c pp_e).1 (ext2 hk pp_c pp_e) = false then 1 else 0
  let indB (hk : Key) (pp_c : SetupC) (pp_e : SetupE) : ℝ :=
    if (ext1 hk pp_c).1 ≠ (ext2 hk pp_c pp_e).1 ∧
        kcs.commit hk (ext1 hk pp_c).1 (ext1 hk pp_c).2 =
          kcs.commit hk (ext2 hk pp_c pp_e).1 (ext2 hk pp_c pp_e).2 then 1 else 0
  have hpt : ∀ t : Key × SetupC × SetupE,
      (if Bad t then (1 : ℝ) else 0) ≤
        indC t.1 t.2.1 + indE t.1 t.2.1 t.2.2 + indB t.1 t.2.1 t.2.2 := by
    rintro ⟨hk, pp_c, pp_e⟩
    by_cases hbad : Bad (hk, pp_c, pp_e)
    · simp only [hbad, ↓reduceIte]
      obtain ⟨hvc, hve, hnowit⟩ := hbad
      by_cases hrc : rel_c (adv1 hk pp_c).1 (ext1 hk pp_c) = false
      · have hc1 : indC hk pp_c = 1 := by simp [indC, hvc, hrc]
        have he0 : 0 ≤ indE hk pp_c pp_e := by dsimp only [indE]; split_ifs <;> norm_num
        have hb0 : 0 ≤ indB hk pp_c pp_e := by dsimp only [indB]; split_ifs <;> norm_num
        linarith
      · by_cases hre : rel_e (adv2 hk pp_c pp_e).1 (ext2 hk pp_c pp_e) = false
        · have he1 : indE hk pp_c pp_e = 1 := by simp [indE, hve, hre]
          have hc0 : 0 ≤ indC hk pp_c := by dsimp only [indC]; split_ifs <;> norm_num
          have hb0 : 0 ≤ indB hk pp_c pp_e := by dsimp only [indB]; split_ifs <;> norm_num
          linarith
        · simp only [Bool.not_eq_false] at hrc hre
          obtain ⟨hkc, hke, hcom_eq⟩ := hsame_com hk pp_c pp_e
          have hop1 := hopen_c _ _ hrc
          have hop2 := hopen_e _ _ hre
          rw [hkc] at hop1
          rw [hke, hcom_eq] at hop2
          have hcol : kcs.commit hk (ext1 hk pp_c).1 (ext1 hk pp_c).2 =
              kcs.commit hk (ext2 hk pp_c pp_e).1 (ext2 hk pp_c pp_e).2 :=
            hop1.trans hop2.symm
          have hne_msg : (ext1 hk pp_c).1 ≠ (ext2 hk pp_c pp_e).1 := by
            intro heq
            apply hnowit
            refine ⟨(ext1 hk pp_c).1, (ext1 hk pp_c).2, (ext2 hk pp_c pp_e).2, ?_, ?_⟩
            · simpa using hrc
            · rw [heq]; simpa using hre
          have hb1 : indB hk pp_c pp_e = 1 := by simp [indB, hne_msg, hcol]
          have hc0 : 0 ≤ indC hk pp_c := by dsimp only [indC]; split_ifs <;> norm_num
          have he0 : 0 ≤ indE hk pp_c pp_e := by dsimp only [indE]; split_ifs <;> norm_num
          linarith
    · simp only [hbad, ↓reduceIte]
      have hc0 : 0 ≤ indC hk pp_c := by dsimp only [indC]; split_ifs <;> norm_num
      have he0 : 0 ≤ indE hk pp_c pp_e := by dsimp only [indE]; split_ifs <;> norm_num
      have hb0 : 0 ≤ indB hk pp_c pp_e := by dsimp only [indB]; split_ifs <;> norm_num
      linarith
  rw [← dist_expect_ite_mem]
  have hsum_le : Joint.expect (fun t => if t ∈ univ.filter Bad then (1 : ℝ) else 0) ≤
      Joint.expect (fun t => indC t.1 t.2.1 + indE t.1 t.2.1 t.2.2 + indB t.1 t.2.1 t.2.2) := by
    unfold Dist.expect
    refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Joint.nonneg t)
    simpa using hpt t
  have hexp_split :
      Joint.expect (fun t => indC t.1 t.2.1 + indE t.1 t.2.1 t.2.2 + indB t.1 t.2.1 t.2.2) =
        Joint.expect (fun t => indC t.1 t.2.1) +
        Joint.expect (fun t => indE t.1 t.2.1 t.2.2) +
        Joint.expect (fun t => indB t.1 t.2.1 t.2.2) := by
    unfold Dist.expect
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hboundC : Joint.expect (fun t => indC t.1 t.2.1) ≤ N_c.ε_know := by
    dsimp only [Joint]
    rw [prodDist_expect]
    have hhk (hk : Key) :
        ∑ ce : SetupC × SetupE,
            (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * indC hk ce.1 ≤
          N_c.ε_know := by
      rw [Fintype.sum_prod_type]
      have hce (pp_c : SetupC) :
          ∑ pp_e : SetupE,
              (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf (pp_c, pp_e) * indC hk pp_c =
            (uniformDist SetupC).pmf pp_c * indC hk pp_c := by
        calc ∑ pp_e : SetupE,
              (uniformDist SetupC).pmf pp_c * (uniformDist SetupE).pmf pp_e * indC hk pp_c
            = (∑ pp_e : SetupE, (uniformDist SetupE).pmf pp_e) *
                ((uniformDist SetupC).pmf pp_c * indC hk pp_c) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ => by ring
          _ = (uniformDist SetupC).pmf pp_c * indC hk pp_c := by
              rw [(uniformDist SetupE).sum_eq_one, one_mul]
      simp_rw [hce]
      have hprob := hext1 hk
      rw [← Dist.expect_boole] at hprob
      simpa [Dist.expect, indC] using hprob
    calc ∑ hk : Key, (uniformDist Key).pmf hk *
            ∑ ce, (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * indC hk ce.1
        ≤ ∑ hk : Key, (uniformDist Key).pmf hk * N_c.ε_know :=
          Finset.sum_le_sum fun hk _ =>
            mul_le_mul_of_nonneg_left (hhk hk) ((uniformDist Key).nonneg hk)
      _ = N_c.ε_know := by rw [← Finset.sum_mul, (uniformDist Key).sum_eq_one, one_mul]
  have hboundE : Joint.expect (fun t => indE t.1 t.2.1 t.2.2) ≤ N_e.ε_know := by
    dsimp only [Joint]
    rw [prodDist_expect]
    have hhk (hk : Key) :
        ∑ ce : SetupC × SetupE,
            (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * indE hk ce.1 ce.2 ≤
          N_e.ε_know := by
      rw [Fintype.sum_prod_type]
      have hce (pp_c : SetupC) :
          ∑ pp_e : SetupE,
              (uniformDist SetupC).pmf pp_c * (uniformDist SetupE).pmf pp_e * indE hk pp_c pp_e ≤
            (uniformDist SetupC).pmf pp_c * N_e.ε_know := by
        have hfact : ∑ pp_e : SetupE,
              (uniformDist SetupC).pmf pp_c * (uniformDist SetupE).pmf pp_e * indE hk pp_c pp_e =
            (uniformDist SetupC).pmf pp_c *
              ∑ pp_e : SetupE, (uniformDist SetupE).pmf pp_e * indE hk pp_c pp_e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hfact]
        refine mul_le_mul_of_nonneg_left ?_ ((uniformDist SetupC).nonneg pp_c)
        have hprob := hext2 hk pp_c
        rw [← Dist.expect_boole] at hprob
        simpa [Dist.expect, indE] using hprob
      calc ∑ pp_c : SetupC, ∑ pp_e : SetupE,
              (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf (pp_c, pp_e) *
                indE hk pp_c pp_e
          ≤ ∑ pp_c : SetupC, (uniformDist SetupC).pmf pp_c * N_e.ε_know :=
            Finset.sum_le_sum fun pp_c _ => hce pp_c
        _ = N_e.ε_know := by rw [← Finset.sum_mul, (uniformDist SetupC).sum_eq_one, one_mul]
    calc ∑ hk : Key, (uniformDist Key).pmf hk *
            ∑ ce, (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * indE hk ce.1 ce.2
        ≤ ∑ hk : Key, (uniformDist Key).pmf hk * N_e.ε_know :=
          Finset.sum_le_sum fun hk _ =>
            mul_le_mul_of_nonneg_left (hhk hk) ((uniformDist Key).nonneg hk)
      _ = N_e.ε_know := by rw [← Finset.sum_mul, (uniformDist Key).sum_eq_one, one_mul]
  have hboundB : Joint.expect (fun t => indB t.1 t.2.1 t.2.2) ≤ ε_bind := by
    dsimp only [Joint]
    rw [prodDist_expect]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hce (ce : SetupC × SetupE) :
        ∑ hk : Key, (uniformDist Key).pmf hk *
            ((prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * indB hk ce.1 ce.2) ≤
          (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * ε_bind := by
      have hfact : ∑ hk : Key, (uniformDist Key).pmf hk *
            ((prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * indB hk ce.1 ce.2) =
          (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce *
            ∑ hk : Key, (uniformDist Key).pmf hk * indB hk ce.1 ce.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfact]
      refine mul_le_mul_of_nonneg_left ?_
        ((prodDist (uniformDist SetupC) (uniformDist SetupE)).nonneg ce)
      have hprob := hbind (fun hk => (ext1 hk ce.1, ext2 hk ce.1 ce.2)) (hcoll_in ce.1 ce.2)
      rw [← Dist.expect_boole] at hprob
      simpa [Dist.expect, indB] using hprob
    calc ∑ ce : SetupC × SetupE, ∑ hk : Key, (uniformDist Key).pmf hk *
            ((prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * indB hk ce.1 ce.2)
        ≤ ∑ ce : SetupC × SetupE,
            (prodDist (uniformDist SetupC) (uniformDist SetupE)).pmf ce * ε_bind :=
          Finset.sum_le_sum fun ce _ => hce ce
      _ = ε_bind := by
          rw [← Finset.sum_mul,
            (prodDist (uniformDist SetupC) (uniformDist SetupE)).sum_eq_one, one_mul]
  linarith [hsum_le, hexp_split, hboundC, hboundE, hboundB]

open Classical in
/-- **General 2-Round Knowledge-Extraction + Commitment-Binding Lemma
(`two_round_extraction_binding_bound`)**:
corollary of `two_round_explicit_extractor_binding_bound` obtaining witness extractors existentially
from `N_c.knowledgeSoundness` and `N_e.knowledgeSoundness`. -/
theorem two_round_extraction_binding_bound
    {Key Msg Rand Com StmtC StmtE SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [DecidableEq Msg] [Fintype Rand] [Nonempty Rand]
    [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE]
    (kcs : KeyedCommitmentScheme Key Msg Rand Com)
    {BindAdv : Set (Key → (Msg × Rand) × (Msg × Rand))} {ε_bind : ℝ}
    (hbind : kcs.ComputationallyBinding BindAdv ε_bind)
    {rel_c : StmtC → Msg × Rand → Bool} {rel_e : StmtE → Msg × Rand → Bool}
    (stmtKeyC : StmtC → Key) (stmtComC : StmtC → Com)
    (stmtKeyE : StmtE → Key) (stmtComE : StmtE → Com)
    (hopen_c : ∀ x w, rel_c x w = true → kcs.commit (stmtKeyC x) w.1 w.2 = stmtComC x)
    (hopen_e : ∀ y w, rel_e y w = true → kcs.commit (stmtKeyE y) w.1 w.2 = stmtComE y)
    (N_c : NIZKSystem StmtC (Msg × Rand) SetupC RandC ProofC rel_c)
    (N_e : NIZKSystem StmtE (Msg × Rand) SetupE RandE ProofE rel_e)
    (adv1 : Key → SetupC → StmtC × ProofC)
    (adv2 : Key → SetupC → SetupE → StmtE × ProofE)
    (hadv1 : ∀ hk, adv1 hk ∈ N_c.ProverAdv)
    (hadv2 : ∀ hk pp_c, adv2 hk pp_c ∈ N_e.ProverAdv)
    (hsame_com : ∀ hk pp_c pp_e,
      stmtKeyC (adv1 hk pp_c).1 = hk ∧ stmtKeyE (adv2 hk pp_c pp_e).1 = hk ∧
      stmtComE (adv2 hk pp_c pp_e).1 = stmtComC (adv1 hk pp_c).1)
    (hcoll_in : ∀ (ext1 : Key → SetupC → Msg × Rand) (ext2 : Key → SetupC → SetupE → Msg × Rand),
      ∀ pp_c pp_e, (fun hk => (ext1 hk pp_c, ext2 hk pp_c pp_e)) ∈ BindAdv) :
    (prodDist (uniformDist Key) (prodDist (uniformDist SetupC) (uniformDist SetupE))).probSet
      (univ.filter fun t =>
        let xc := adv1 t.1 t.2.1
        let ye := adv2 t.1 t.2.1 t.2.2
        N_c.verify t.2.1 xc.1 xc.2 = true ∧
        N_e.verify t.2.2 ye.1 ye.2 = true ∧
        ¬ ∃ (m : Msg) (r₁ r₂ : Rand), rel_c xc.1 (m, r₁) = true ∧ rel_e ye.1 (m, r₂) = true) ≤
      N_c.ε_know + N_e.ε_know + ε_bind := by
  choose ext1 hext1 using fun hk => N_c.knowledgeSoundness (adv1 hk) (hadv1 hk)
  choose ext2 hext2 using fun hk pp_c => N_e.knowledgeSoundness (adv2 hk pp_c) (hadv2 hk pp_c)
  exact two_round_explicit_extractor_binding_bound kcs hbind stmtKeyC stmtComC stmtKeyE stmtComE
    hopen_c hopen_e N_c N_e adv1 adv2 ext1 ext2 hext1 hext2 hsame_com (hcoll_in ext1 ext2)

open Classical in
/-- **End-to-End Compressing Random-Oracle + `naorCutAndChooseNIZK` 2-Round Execution-Binding
Theorem (`roSalted_naor_two_round_binding_bound`)**:
pairs the strictly compressing Plonky3/BCS-faithful Random-Oracle commitment
`roSaltedCommitment m rLen cLen` (`cLen < m`, `BindAdv = ROQueryBindAdv m rLen cLen Q ⊊ Set.univ`)
with `naorCutAndChooseNIZK t_c` and `naorCutAndChooseNIZK t_e` via `NIZKSystem.ofWitEquiv`:
1. **Strict Non-Universality (`ROQueryBindAdv m rLen cLen Q ≠ Set.univ`)**: whenever `cLen < m` and
   `(Q + 2) * (Q + 1) / 2 < 2^cLen`, `ROQueryBindAdv m rLen cLen Q` is a **strict proper subset** of
   `Set.univ` (an unbounded oracle-snooping adversary finds a collision on `100%` of oracles);
2. **Concrete `0`-Query Straight-Line Extraction + `Q`-Query Birthday Binding**: for *every*
   `Q`-query adaptive RO adversary tree `advTree`, post-composing `naorStraightExtract` via
   `ROQueryTree.map` adds **`0` extra RO queries**, placing `(fun ro => (ext1 ro pp_c, ext2 ro pp_c pp_e))`
   genuinely inside `ROQueryBindAdv m rLen cLen Q` and proving total two-round forgery probability
   **`≤ 1 / 2^t_c + 1 / 2^t_e + ((Q + 2) * (Q + 1) / 2) / 2^cLen`**! -/
theorem roSalted_naor_two_round_binding_bound
    {StmtC StmtE : Type*}
    (m rLen cLen Q t_c t_e : ℕ)
    {rel_c : StmtC → BitVec m × BitVec rLen → Bool}
    {rel_e : StmtE → BitVec m × BitVec rLen → Bool}
    (stmtKeyC : StmtC → (BitVec (m + rLen) → BitVec cLen))
    (stmtComC : StmtC → BitVec cLen)
    (stmtKeyE : StmtE → (BitVec (m + rLen) → BitVec cLen))
    (stmtComE : StmtE → BitVec cLen)
    (hopen_c : ∀ x w, rel_c x w = true →
      (roSaltedCommitment m rLen cLen).commit (stmtKeyC x) w.1 w.2 = stmtComC x)
    (hopen_e : ∀ y w, rel_e y w = true →
      (roSaltedCommitment m rLen cLen).commit (stmtKeyE y) w.1 w.2 = stmtComE y)
    (advTree : ROQueryTree (BitVec (m + rLen)) (BitVec cLen)
      ((BitVec t_c → StmtC × NaorProof t_c (m + rLen)) ×
        (BitVec t_c → BitVec t_e → StmtE × NaorProof t_e (m + rLen))) Q)
    (hadv1 : ∀ ro, (evalROQueryTree advTree ro).1 ∈ NaorProverAdv StmtC t_c (m + rLen))
    (hadv2 : ∀ ro pp_c, (evalROQueryTree advTree ro).2 pp_c ∈ NaorProverAdv StmtE t_e (m + rLen))
    (hsame_com : ∀ ro pp_c pp_e,
      stmtKeyC ((evalROQueryTree advTree ro).1 pp_c).1 = ro ∧
      stmtKeyE ((evalROQueryTree advTree ro).2 pp_c pp_e).1 = ro ∧
      stmtComE ((evalROQueryTree advTree ro).2 pp_c pp_e).1 =
        stmtComC ((evalROQueryTree advTree ro).1 pp_c).1) :
    let N_c := NIZKSystem.ofWitEquiv (bitVecProdEquiv m rLen)
      (naorCutAndChooseNIZK t_c (m + rLen)
        (fun x wB => rel_c x ((bitVecProdEquiv m rLen).symm wB)))
    let N_e := NIZKSystem.ofWitEquiv (bitVecProdEquiv m rLen)
      (naorCutAndChooseNIZK t_e (m + rLen)
        (fun y wB => rel_e y ((bitVecProdEquiv m rLen).symm wB)))
    (cLen < m → (Q + 2 : ℝ) * (Q + 1) / 2 < (2 : ℝ) ^ cLen →
      ROQueryBindAdv m rLen cLen Q ≠ Set.univ) ∧
    (prodDist (uniformDist (BitVec (m + rLen) → BitVec cLen))
      (prodDist (uniformDist (BitVec t_c)) (uniformDist (BitVec t_e)))).probSet
      (univ.filter fun t =>
        let strat := evalROQueryTree advTree t.1
        let xc := strat.1 t.2.1
        let ye := strat.2 t.2.1 t.2.2
        N_c.verify t.2.1 xc.1 xc.2 = true ∧
        N_e.verify t.2.2 ye.1 ye.2 = true ∧
        ¬ ∃ (msg : BitVec m) (r₁ r₂ : BitVec rLen),
          rel_c xc.1 (msg, r₁) = true ∧ rel_e ye.1 (msg, r₂) = true) ≤
      1 / (2 : ℝ) ^ t_c + 1 / (2 : ℝ) ^ t_e +
        (((Q + 2 : ℝ) * (Q + 1) / 2) / (2 : ℝ) ^ cLen) := by
  intro N_c N_e
  refine ⟨?_, ?_⟩
  · intro hlt hq_lt huniv
    obtain ⟨hcomp, _, hbind⟩ :=
      roSaltedCommitment_compressing_and_computationallyBinding m rLen cLen Q
    choose m₁ m₂ hm_ne hm_eq using fun ro => hcomp hlt ro (0 : BitVec rLen)
    let A_all : (BitVec (m + rLen) → BitVec cLen) →
        (BitVec m × BitVec rLen) × (BitVec m × BitVec rLen) :=
      fun ro => ((m₁ ro, 0), (m₂ ro, 0))
    have hmem : A_all ∈ ROQueryBindAdv m rLen cLen Q := by rw [huniv]; trivial
    have hprob_le := hbind A_all hmem
    have hall : (univ.filter fun ro : BitVec (m + rLen) → BitVec cLen =>
        let ((x₁, r₁), (x₂, r₂)) := A_all ro
        x₁ ≠ x₂ ∧
          (roSaltedCommitment m rLen cLen).commit ro x₁ r₁ =
            (roSaltedCommitment m rLen cLen).commit ro x₂ r₂) = univ := by
      ext ro
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A_all]
      exact ⟨hm_ne ro, hm_eq ro⟩
    rw [hall, Dist.probSet, (uniformDist _).sum_eq_one] at hprob_le
    have hlt1 : (((Q + 2 : ℝ) * (Q + 1) / 2) / (2 : ℝ) ^ cLen) < 1 :=
      (div_lt_one (by positivity)).2 hq_lt
    linarith
  · let adv1 (ro : BitVec (m + rLen) → BitVec cLen) (pp_c : BitVec t_c) :=
      (evalROQueryTree advTree ro).1 pp_c
    let adv2 (ro : BitVec (m + rLen) → BitVec cLen) (pp_c : BitVec t_c) (pp_e : BitVec t_e) :=
      (evalROQueryTree advTree ro).2 pp_c pp_e
    let ext1 (ro : BitVec (m + rLen) → BitVec cLen) (pp_c : BitVec t_c) :
        BitVec m × BitVec rLen :=
      (bitVecProdEquiv m rLen).symm (naorStraightExtract (adv1 ro pp_c).2)
    let ext2 (ro : BitVec (m + rLen) → BitVec cLen) (pp_c : BitVec t_c) (pp_e : BitVec t_e) :
        BitVec m × BitVec rLen :=
      (bitVecProdEquiv m rLen).symm (naorStraightExtract (adv2 ro pp_c pp_e).2)
    have hext1 : ∀ ro, (uniformDist (BitVec t_c)).probSet
        (univ.filter fun pp_c =>
          let (x, prf) := adv1 ro pp_c
          N_c.verify pp_c x prf = true ∧ rel_c x (ext1 ro pp_c) = false) ≤ N_c.ε_know :=
      fun ro => naorStraightExtract_soundness t_c (m + rLen)
        (fun x wB => rel_c x ((bitVecProdEquiv m rLen).symm wB)) (adv1 ro) (hadv1 ro)
    have hext2 : ∀ ro pp_c, (uniformDist (BitVec t_e)).probSet
        (univ.filter fun pp_e =>
          let (y, prf) := adv2 ro pp_c pp_e
          N_e.verify pp_e y prf = true ∧ rel_e y (ext2 ro pp_c pp_e) = false) ≤ N_e.ε_know :=
      fun ro pp_c => naorStraightExtract_soundness t_e (m + rLen)
        (fun y wB => rel_e y ((bitVecProdEquiv m rLen).symm wB)) (adv2 ro pp_c) (hadv2 ro pp_c)
    have hcoll_in : ∀ pp_c pp_e,
        (fun ro => (ext1 ro pp_c, ext2 ro pp_c pp_e)) ∈ ROQueryBindAdv m rLen cLen Q := by
      intro pp_c pp_e
      refine ⟨advTree.map (fun strat =>
        ((bitVecProdEquiv m rLen).symm (naorStraightExtract (strat.1 pp_c).2),
         (bitVecProdEquiv m rLen).symm (naorStraightExtract (strat.2 pp_c pp_e).2))), ?_⟩
      funext ro
      simp only [ROQueryTree.eval_map, ext1, ext2, adv1, adv2]
    have hbind := (roSaltedCommitment_compressing_and_computationallyBinding m rLen cLen Q).2.2
    have hred := two_round_explicit_extractor_binding_bound (roSaltedCommitment m rLen cLen) hbind
      stmtKeyC stmtComC stmtKeyE stmtComE hopen_c hopen_e N_c N_e adv1 adv2 ext1 ext2
      hext1 hext2 hsame_com hcoll_in
    exact probSet_le_trans_of_imp _ _ hred fun t ht => (Finset.mem_filter.1 ht).2

/-- **Theorem 4c (`crypto_epds_exec_binding_defeats_hollow_attack`) — Real Cryptographic
Knowledge-Extraction + Commitment-Binding Reduction in `G_EPDS`**:
when Player 1 (`ZKFairPrudent`) publishes an actual valid `.symFair` view `v₁ hk` (arbitrary
commitment handle `(v₁ hk).com`) and Player 2 publishes `(com₂, .symFair, pi_c)` in Round 1 and
`(move₂, pi_e)` against `v₁ hk` in Round 2 (checked by computable `N_c.verify` and `N_e.verify`,
falling back to `(Defect, Defect)` = `1` if either proof rejects):
1. By `two_round_extraction_binding_bound`, the probability over `(hk, pp_c, pp_e)` that *both*
   verifiers accept while `move₂.1 ≠ .Fair` is at most **`N_c.ε_know + N_e.ε_know + ε_bind`**;
2. Every unrestricted strategy earns expected base payoff at most
   `5 + (N_c.ε_know + N_e.ε_know + ε_bind)`, and every bait-and-switch cheater (`move₂.1 ≠ .Fair`,
   e.g. `HollowDefectBot` playing `.Defect`) earns at most
   **`1 + 5 * (N_c.ε_know + N_e.ε_know + ε_bind)`** (`≤ 1 + 10 / 2^t < 5` for `t ≥ 2` under
   `naorVecCommitment` + `naorCutAndChooseNIZK t`!). -/
theorem crypto_epds_exec_binding_defeats_hollow_attack
    {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (kcs : KeyedCommitmentScheme Key (BitVec (epdsMsgBits k)) Rand Com)
    {BindAdv : Set (Key → ((BoundedPolicy k × BitVec k) × Rand) ×
      ((BoundedPolicy k × BitVec k) × Rand))} {ε_bind : ℝ}
    (hbind : kcs.ComputationallyBinding
      (Set.image (fun A hk =>
        let (w₁, w₂) := A hk
        ((epdsMsgEquiv k w₁.1, w₁.2), (epdsMsgEquiv k w₂.1, w₂.2))) BindAdv) ε_bind)
    (N_c : NIZKSystem (EPDSContractStmt Key Com) ((BoundedPolicy k × BitVec k) × Rand)
      SetupC RandC ProofC (epdsContractRel kcs))
    (N_e : NIZKSystem (EPDSExecStmt Key Com k) ((BoundedPolicy k × BitVec k) × Rand)
      SetupE RandE ProofE (epdsExecRel kcs))
    (v₁ : Key → PublicView Com)
    (hv₁ : ∀ hk, (v₁ hk).tag = .symFair ∧ (v₁ hk).valid = true)
    (com₂ : Key → SetupC → Com)
    (pi_c : Key → SetupC → ProofC)
    (move₂ : Key → SetupC → SetupE → BaseAct × BitVec k)
    (pi_e : Key → SetupC → SetupE → ProofE)
    (hadv1 : ∀ hk, (fun pp_c => (⟨hk, com₂ hk pp_c, .symFair⟩, pi_c hk pp_c)) ∈ N_c.ProverAdv)
    (hadv2 : ∀ hk pp_c,
      (fun pp_e => (⟨hk, com₂ hk pp_c, v₁ hk, move₂ hk pp_c pp_e⟩,
        pi_e hk pp_c pp_e)) ∈ N_e.ProverAdv)
    (hcoll_in : ∀ (ext1 : Key → SetupC → (BoundedPolicy k × BitVec k) × Rand)
        (ext2 : Key → SetupC → SetupE → (BoundedPolicy k × BitVec k) × Rand),
      ∀ pp_c pp_e, (fun hk => (ext1 hk pp_c, ext2 hk pp_c pp_e)) ∈ BindAdv) :
    let Joint := prodDist (uniformDist Key) (prodDist (uniformDist SetupC) (uniformDist SetupE))
    let ForgeEvent := univ.filter fun t : Key × SetupC × SetupE =>
      N_c.verify t.2.1 ⟨t.1, com₂ t.1 t.2.1, .symFair⟩ (pi_c t.1 t.2.1) = true ∧
      N_e.verify t.2.2 ⟨t.1, com₂ t.1 t.2.1, v₁ t.1, move₂ t.1 t.2.1 t.2.2⟩
        (pi_e t.1 t.2.1 t.2.2) = true ∧
      (move₂ t.1 t.2.1 t.2.2).1 ≠ .Fair
    let u₂ (t : Key × SetupC × SetupE) : ℝ :=
      if N_c.verify t.2.1 ⟨t.1, com₂ t.1 t.2.1, .symFair⟩ (pi_c t.1 t.2.1) &&
          N_e.verify t.2.2 ⟨t.1, com₂ t.1 t.2.1, v₁ t.1, move₂ t.1 t.2.1 t.2.2⟩
            (pi_e t.1 t.2.1 t.2.2) then
        basePayoff₂ .Fair (move₂ t.1 t.2.1 t.2.2).1
      else
        basePayoff₂ .Defect .Defect
    Joint.probSet ForgeEvent ≤ N_c.ε_know + N_e.ε_know + ε_bind ∧
    Joint.expect u₂ ≤ 5 + (N_c.ε_know + N_e.ε_know + ε_bind) ∧
    ((∀ hk pp_c pp_e, (move₂ hk pp_c pp_e).1 ≠ .Fair) →
      Joint.expect u₂ ≤ 1 + 5 * (N_c.ε_know + N_e.ε_know + ε_bind)) := by
  classical
  intro Joint ForgeEvent u₂
  let kcsPol : KeyedCommitmentScheme Key (BoundedPolicy k × BitVec k) Rand Com :=
    ⟨fun hk ps r => kcs.commit hk (epdsMsgEquiv k ps) r⟩
  have hbindPol : kcsPol.ComputationallyBinding BindAdv ε_bind := by
    intro A hA
    have himg := hbind _ ⟨A, hA, rfl⟩
    refine probSet_le_trans_of_imp (uniformDist Key) _ himg ?_
    intro hk hmem
    obtain ⟨hne, hcol⟩ := (Finset.mem_filter.1 hmem).2
    refine ⟨?_, hcol⟩
    intro heq
    exact hne ((epdsMsgEquiv k).injective heq)
  have hred := two_round_extraction_binding_bound kcsPol hbindPol
    (rel_c := epdsContractRel kcs) (rel_e := epdsExecRel kcs)
    (fun s => s.hk) (fun s => s.com) (fun s => s.hk) (fun s => s.com)
    (fun x w h => by
      simp only [epdsContractRel, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1)
    (fun y w h => by
      simp only [epdsExecRel, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1)
    N_c N_e
    (fun hk pp_c => (⟨hk, com₂ hk pp_c, .symFair⟩, pi_c hk pp_c))
    (fun hk pp_c pp_e => (⟨hk, com₂ hk pp_c, v₁ hk, move₂ hk pp_c pp_e⟩,
      pi_e hk pp_c pp_e))
    hadv1 hadv2
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
    hcoll_in
  have hp_forge : Joint.probSet ForgeEvent ≤ N_c.ε_know + N_e.ε_know + ε_bind := by
    refine probSet_le_trans_of_imp Joint ForgeEvent hred ?_
    rintro ⟨hk, pp_c, pp_e⟩ hmem
    obtain ⟨hvc, hve, hneF⟩ := (Finset.mem_filter.1 hmem).2
    refine ⟨hvc, hve, ?_⟩
    rintro ⟨⟨B, s⟩, r₁, r₂, hc, he⟩
    simp only [epdsContractRel, checkBoundedClause, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [epdsExecRel, evalBoundedPolicy, (hv₁ hk).1, (hv₁ hk).2, Bool.and_eq_true,
      beq_iff_eq] at he
    rw [← he.2] at hneF
    exact hneF hc.2
  refine ⟨hp_forge, ?_, fun hcheat => ?_⟩
  · have hpt : ∀ t : Key × SetupC × SetupE,
        u₂ t ≤ 5 + (if t ∈ ForgeEvent then (1 : ℝ) else 0) := by
      rintro ⟨hk, pp_c, pp_e⟩
      dsimp only [u₂]
      by_cases hok : (N_c.verify pp_c ⟨hk, com₂ hk pp_c, .symFair⟩ (pi_c hk pp_c) &&
          N_e.verify pp_e ⟨hk, com₂ hk pp_c, v₁ hk, move₂ hk pp_c pp_e⟩
            (pi_e hk pp_c pp_e)) = true
      · simp only [hok, ↓reduceIte]
        by_cases hF : (move₂ hk pp_c pp_e).1 = .Fair
        · have hnot : (hk, pp_c, pp_e) ∉ ForgeEvent := by simp [ForgeEvent, hF]
          simp only [hnot, ↓reduceIte, hF]
          norm_num [basePayoff₂, basePayoff₁]
        · have hand := Bool.and_eq_true_iff.1 hok
          have hmem : (hk, pp_c, pp_e) ∈ ForgeEvent :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hand.1, hand.2, hF⟩
          simp only [hmem, ↓reduceIte]
          linarith [basePayoff₂_fair_le_six (move₂ hk pp_c pp_e).1]
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ if (hk, pp_c, pp_e) ∈ ForgeEvent then 1 else 0 := by
          split_ifs <;> norm_num
        norm_num [basePayoff₂, basePayoff₁]
        linarith
    have hsum : Joint.expect u₂ ≤
        Joint.expect (fun t => 5 + (if t ∈ ForgeEvent then (1 : ℝ) else 0)) := by
      unfold Dist.expect
      exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) (Joint.nonneg t)
    have hlin : Joint.expect (fun t => 5 + (if t ∈ ForgeEvent then (1 : ℝ) else 0)) =
        5 + Joint.probSet ForgeEvent := by
      have hb := dist_expect_ite_mem Joint ForgeEvent
      unfold Dist.expect at hb ⊢
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Joint.sum_eq_one, one_mul, hb]
    linarith
  · have hpt : ∀ t : Key × SetupC × SetupE,
        u₂ t ≤ 1 + 5 * (if t ∈ ForgeEvent then (1 : ℝ) else 0) := by
      rintro ⟨hk, pp_c, pp_e⟩
      dsimp only [u₂]
      by_cases hok : (N_c.verify pp_c ⟨hk, com₂ hk pp_c, .symFair⟩ (pi_c hk pp_c) &&
          N_e.verify pp_e ⟨hk, com₂ hk pp_c, v₁ hk, move₂ hk pp_c pp_e⟩
            (pi_e hk pp_c pp_e)) = true
      · have hand := Bool.and_eq_true_iff.1 hok
        have hmem : (hk, pp_c, pp_e) ∈ ForgeEvent :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hand.1, hand.2, hcheat hk pp_c pp_e⟩
        simp only [hok, hmem, ↓reduceIte]
        linarith [basePayoff₂_fair_le_six (move₂ hk pp_c pp_e).1]
      · have hnot : (hk, pp_c, pp_e) ∉ ForgeEvent := by
          intro hm
          obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.1 hm).2
          exact hok (Bool.and_eq_true_iff.2 ⟨h1, h2⟩)
        simp only [hok, Bool.false_eq_true, hnot, ↓reduceIte]
        norm_num [basePayoff₂, basePayoff₁]
    have hsum : Joint.expect u₂ ≤
        Joint.expect (fun t => 1 + 5 * (if t ∈ ForgeEvent then (1 : ℝ) else 0)) := by
      unfold Dist.expect
      exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hpt t) (Joint.nonneg t)
    have hlin : Joint.expect (fun t => 1 + 5 * (if t ∈ ForgeEvent then (1 : ℝ) else 0)) =
        1 + 5 * Joint.probSet ForgeEvent := by
      have hb := dist_expect_ite_mem Joint ForgeEvent
      unfold Dist.expect at hb ⊢
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Joint.sum_eq_one, one_mul]
      congr 1
      rw [← hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    linarith

/-! #### Secret Safety, Adaptive `SmartExtortBot` Deterrence, & Headline Dominance Theorem -/

/-- **Secret-Guessing Upper Bound under Selective ZK (`zk_secret_guess_prob_le`)**:
for any policy `P` satisfying `tag` and any adversary guesser `g : PublicView Com → BitVec k`
whose per-secret equality tests lie in `proto.Adv`, the probability of guessing Player 1's uniform
`k`-bit secret from Player 1's public view is at most `2^(-k) + proto.ε_zk`. -/
theorem zk_secret_guess_prob_le {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (P : BoundedPolicy k) (tag : ClauseTag)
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
    let V_P := proto.publish (zkFairPrudentPolicy k) s .symFair
    let V_S := proto.publish (zkFairStubbornPolicy k) s .symFair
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
  have hzk := proto.selectiveZK (zkFairPrudentPolicy k) (zkFairStubbornPolicy k)
    s s .symFair (zkFairPrudentPolicy_satisfies_symFair k)
    (zkFairStubbornPolicy_satisfies_symFair k)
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
    (P₁ P₂ : BoundedPolicy k)
    (h₁ : SatisfiesClause P₁ .symFair) (h₂ : SatisfiesClause P₂ .symFair)
    (hg₁ : ∀ t val, (P₁ t val).2 = 0) (hg₂ : ∀ t val, (P₂ t val).2 = 0) :
    execBoundPayoff₁ proto V W P₁ P₂ .symFair .symFair = 5 + (W - V) * (2 : ℝ)⁻¹ ^ k := by
  unfold execBoundPayoff₁
  have hinner : ∀ ss : BitVec k × BitVec k,
      (prodDist (proto.publish P₁ ss.1 .symFair) (proto.publish P₂ ss.2 .symFair)).expect
          (fun vv => epdsPayoff₁ V W ss.1 ss.2
            (evalBoundedPolicy P₁ vv.2) (evalBoundedPolicy P₂ vv.1)) =
        5 + (if (0 : BitVec k) = ss.2 then W else 0) - (if (0 : BitVec k) = ss.1 then V else 0) := by
    intro ss
    unfold Dist.expect
    have hpt : ∀ vv : PublicView Com × PublicView Com,
        (prodDist (proto.publish P₁ ss.1 .symFair) (proto.publish P₂ ss.2 .symFair)).pmf vv *
            epdsPayoff₁ V W ss.1 ss.2 (evalBoundedPolicy P₁ vv.2) (evalBoundedPolicy P₂ vv.1) =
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
        have ha1 : (evalBoundedPolicy P₁ vv.2).1 = .Fair := by
          simp [evalBoundedPolicy, ht2, hv2]; exact h₁
        have ha2 : (evalBoundedPolicy P₂ vv.1).1 = .Fair := by
          simp [evalBoundedPolicy, ht1, hv1]; exact h₂
        have hev1 : evalBoundedPolicy P₁ vv.2 = (.Fair, 0) := Prod.ext ha1 (hg₁ _ _)
        have hev2 : evalBoundedPolicy P₂ vv.1 = (.Fair, 0) := Prod.ext ha2 (hg₂ _ _)
        rw [hev1, hev2]
        simp [epdsPayoff₁, basePayoff₁]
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
for any `TranslucentProtocol` `proto` (inhabited concretely by `naorTranslucentProtocol t k` with
zero `Classical` oracles), any `k ≥ 1`, and `0 ≤ W < V`:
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
      execBoundPayoff₁ proto V W (zkFairPrudentPolicy k) (zkFairPrudentPolicy k) .symFair .symFair
    zkPayoff = 5 + (W - V) * (2 : ℝ)⁻¹ ^ k ∧
    (∀ σ : BlackBoxStrategy k, IsBlackBoxNash k V W σ σ →
      blackBoxPayoff₁ k V W σ σ < zkPayoff) ∧
    (5 + W - V < zkPayoff) ∧
    (3 / 2 + (W - V) * (2 : ℝ)⁻¹ ^ k < zkPayoff) ∧
    (∀ c : Com, (evalBoundedPolicy (zkFairPrudentPolicy k) ⟨c, .constAct .Extort, true⟩).1 =
      .Yield) ∧
    (∀ (g : PublicView Com → BitVec k),
      (∀ s : BitVec k, (fun v => decide (g v = s)) ∈ proto.Adv) →
      (Dist.uniform k).expect (fun s =>
        (proto.publish (zkFairPrudentPolicy k) s .symFair).expect
          (fun v => if g v = s then (1 : ℝ) else 0)) ≤ (2 : ℝ)⁻¹ ^ k + proto.ε_zk) ∧
    (∀ (s : BitVec k) (μ : ℝ), 2 / 9 < μ → μ ≤ 1 → proto.ε_zk = 0 →
      ∀ (A : PublicView Com → ClauseTag),
        (fun v => decide (A v = .constAct .Extort)) ∈ proto.Adv →
        (1 - μ) * (proto.publish (zkFairPrudentPolicy k) s .symFair).expect
            (fun v => attBaseOnPrudent (A v)) +
          μ * (proto.publish (zkFairStubbornPolicy k) s .symFair).expect
            (fun v => attBaseOnStubborn (A v)) ≤ 5) := by
  intro zkPayoff
  have hzk : zkPayoff = 5 + (W - V) * (2 : ℝ)⁻¹ ^ k :=
    execBoundPayoff₁_symFair_exact proto V W _ _
      (zkFairPrudentPolicy_satisfies_symFair k)
      (zkFairPrudentPolicy_satisfies_symFair k)
      (fun t val => by unfold zkFairPrudentPolicy; split_ifs <;> cases t <;> rfl)
      (fun t val => by unfold zkFairPrudentPolicy; split_ifs <;> cases t <;> rfl)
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
  · intro c; simp [evalBoundedPolicy, zkFairPrudentPolicy, BaseAct.bestResp]
  · intro g hg
    exact zk_secret_guess_prob_le proto (zkFairPrudentPolicy k) .symFair
      (zkFairPrudentPolicy_satisfies_symFair k) g hg
  · intro s μ hμgt hμ1 hε0 A hA
    exact ((smartExtortBot_deterred proto s (by linarith) hμ1 A hA).2.1 hμgt hε0).1

/-- Concrete instantiation of `selective_zk_strictly_pareto_dominates` on the computable
commit-and-prove `naorTranslucentProtocol t 2` at `k = 2, V = 10, W = 1` (`ε_zk = 0`,
`ε_sound = 2 / 2^t`). -/
theorem selective_zk_concrete_models_witness (t : ℕ) :
    execBoundPayoff₁ (naorTranslucentProtocol t 2) 10 1
        (zkFairPrudentPolicy 2) (zkFairPrudentPolicy 2) .symFair .symFair = 11 / 4 ∧
    (naorTranslucentProtocol t 2).ε_zk = 0 ∧
    (naorTranslucentProtocol t 2).ε_sound = 2 / (2 : ℝ) ^ t := by
  have h := (selective_zk_strictly_pareto_dominates (k := 2) (by decide)
    (V := 10) (W := 1) (by norm_num) (naorTranslucentProtocol t 2)).1
  norm_num at h
  exact ⟨h, rfl, rfl⟩

/-! #### Compiler / Extensional Invariance vs. Syntactic `CliqueBot` Fragility -/

/-- **Compiler Invariance (`zk_equilibrium_compiler_invariant`)**:
replacing `P₁, P₂` by *any* extensionally equivalent policies `P₁', P₂'` preserves contract
satisfaction identically and preserves execution-bound equilibrium payoffs identically under every
`TranslucentProtocol` (including `naorTranslucentProtocol`). -/
theorem zk_equilibrium_compiler_invariant {Com : Type*} [Fintype Com] [DecidableEq Com] {k : ℕ}
    (proto : TranslucentProtocol Com k) (V W : ℝ)
    (P₁ P₁' P₂ P₂' : BoundedPolicy k)
    (heq₁ : ∀ t val, P₁' t val = P₁ t val) (heq₂ : ∀ t val, P₂' t val = P₂ t val)
    (h₁ : SatisfiesClause P₁ .symFair) (h₂ : SatisfiesClause P₂ .symFair)
    (hg₁ : ∀ t val, (P₁ t val).2 = 0) (hg₂ : ∀ t val, (P₂ t val).2 = 0) :
    (∀ tag, SatisfiesClause P₁' tag ↔ SatisfiesClause P₁ tag) ∧
    (∀ tag, SatisfiesClause P₂' tag ↔ SatisfiesClause P₂ tag) ∧
    execBoundPayoff₁ proto V W P₁' P₂' .symFair .symFair =
      execBoundPayoff₁ proto V W P₁ P₂ .symFair .symFair := by
  have hcl : ∀ (Q Q' : BoundedPolicy k), (∀ t val, Q' t val = Q t val) →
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
        (fun t val => by rw [heq₁ t val]; exact hg₁ t val)
        (fun t val => by rw [heq₂ t val]; exact hg₂ t val),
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
    RealizesPolicy comToNat (padCode (zkFairPrudentCode k s)) (zkFairPrudentPolicy k) := by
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

/-! ### 6. SNARK-Faithful 3-Action `CDEBot` over `Action3`, `KeyedCommitmentScheme`, & `NIZKSystem` -/

/-- Canonical numeric tag `0..2` for `SOA.Agency.OpenSource.CDEBot.Action3`. -/
def action3ToNat : Action3 → ℕ
  | .C => 0
  | .D => 1
  | .E => 2

/-- Total numeric decoder inverting `action3ToNat`. -/
def action3OfNat : ℕ → Action3
  | 0 => .C
  | 1 => .D
  | _ => .E

@[simp] theorem action3OfNat_toNat (a : Action3) : action3OfNat (action3ToNat a) = a := by
  cases a <;> rfl

/-- Explicit equivalence `Action3 ≃ Fin 3`. -/
def action3EquivFin3 : Action3 ≃ Fin 3 where
  toFun
    | .C => 0
    | .D => 1
    | .E => 2
  invFun
    | ⟨0, _⟩ => .C
    | ⟨1, _⟩ => .D
    | ⟨2, _⟩ => .E
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Action3 := Fintype.ofEquiv (Fin 3) action3EquivFin3.symm

theorem epdPayoff_fst_ge_neg_two (a b : Action3) : (-2 : ℤ) ≤ (epdPayoff a b).1 := by
  cases a <;> cases b <;> decide

theorem epdPayoff_encroach_nonneg (b : Action3) : (0 : ℤ) ≤ (epdPayoff .E b).1 := by
  cases b <;> decide

/-! #### Computable 8-Bit 3-Action Policy Circuits (`CDEPol`) & Clause Checkers -/

/-- Compact 8-bit policy table encoding `(oppCoop, oppDefect) → Action3` (`2` bits per input pair). -/
abbrev CDEPol := BitVec 8

/-- Computably evaluate an 8-bit `CDEPol` on verified opponent contract flags `(oppCoop, oppDefect)`. -/
def evalCDEPol (pol : CDEPol) (oppCoop oppDefect : Bool) : Action3 :=
  let base := 4 * oppCoop.toNat + 2 * oppDefect.toNat
  action3OfNat ((pol.getLsbD base).toNat + 2 * (pol.getLsbD (base + 1)).toNat)

/-- Encode a 2-bit `Action3` pair at bits `(b₀, b₁)`. -/
private def action3Bits : Action3 → Bool × Bool
  | .C => (false, false)
  | .D => (true, false)
  | .E => (false, true)

/-- Pack any finite 3-action response table `(Bool → Bool → Action3)` into `CDEPol` (`BitVec 8`). -/
def mkCDEPol (f : Bool → Bool → Action3) : CDEPol :=
  bitVecOfFn fun idx : Fin 8 =>
    let hc := decide (4 ≤ idx.val)
    let hd := decide ((idx.val / 2) % 2 = 1)
    let p := action3Bits (f hc hd)
    if idx.val % 2 = 0 then p.1 else p.2

@[simp] theorem evalCDEPol_mkCDEPol (f : Bool → Bool → Action3) (hc hd : Bool) :
    evalCDEPol (mkCDEPol f) hc hd = f hc hd := by
  cases hc <;> cases hd
  · change action3OfNat (((mkCDEPol f).getLsbD 0).toNat + 2 * ((mkCDEPol f).getLsbD 1).toNat) =
      f false false
    unfold mkCDEPol
    rw [getLsbD_bitVecOfFn _ 0 (by decide), getLsbD_bitVecOfFn _ 1 (by decide)]
    change action3OfNat ((action3Bits (f false false)).1.toNat +
      2 * (action3Bits (f false false)).2.toNat) = f false false
    cases f false false <;> rfl
  · change action3OfNat (((mkCDEPol f).getLsbD 2).toNat + 2 * ((mkCDEPol f).getLsbD 3).toNat) =
      f false true
    unfold mkCDEPol
    rw [getLsbD_bitVecOfFn _ 2 (by decide), getLsbD_bitVecOfFn _ 3 (by decide)]
    change action3OfNat ((action3Bits (f false true)).1.toNat +
      2 * (action3Bits (f false true)).2.toNat) = f false true
    cases f false true <;> rfl
  · change action3OfNat (((mkCDEPol f).getLsbD 4).toNat + 2 * ((mkCDEPol f).getLsbD 5).toNat) =
      f true false
    unfold mkCDEPol
    rw [getLsbD_bitVecOfFn _ 4 (by decide), getLsbD_bitVecOfFn _ 5 (by decide)]
    change action3OfNat ((action3Bits (f true false)).1.toNat +
      2 * (action3Bits (f true false)).2.toNat) = f true false
    cases f true false <;> rfl
  · change action3OfNat (((mkCDEPol f).getLsbD 6).toNat + 2 * ((mkCDEPol f).getLsbD 7).toNat) =
      f true true
    unfold mkCDEPol
    rw [getLsbD_bitVecOfFn _ 6 (by decide), getLsbD_bitVecOfFn _ 7 (by decide)]
    change action3OfNat ((action3Bits (f true true)).1.toNat +
      2 * (action3Bits (f true true)).2.toNat) = f true true
    cases f true true <;> rfl

/-- Canonical 8-bit `zkDUPOC` policy (`C` iff opponent has valid `coopClause`, else `D`). -/
def zkDUPOCPol : CDEPol := mkCDEPol fun hc _ => if hc then .C else .D

/-- Canonical 8-bit `zkEUPOD` policy (`D` iff opponent has valid `defectClause`, else `E`). -/
def zkEUPODPol : CDEPol := mkCDEPol fun _ hd => if hd then .D else .E

/-- Canonical 8-bit `zkCDEBot` policy (`C` on valid `coopClause`, else `D` on valid `defectClause`,
else `E`). -/
def zkCDEBotPol : CDEPol := mkCDEPol fun hc hd => if hc then .C else if hd then .D else .E

/-- Canonical 8-bit unconditional `Encroacher` policy (`E` everywhere). -/
def encroachPol : CDEPol := mkCDEPol fun _ _ => .E

/-- **100% Computable `coopClause` Checker (`checkCDECoopPol`)** — zero `Classical`! -/
def checkCDECoopPol (pol : CDEPol) : Bool :=
  (evalCDEPol pol true true == .C) && (evalCDEPol pol true false == .C)

/-- **100% Computable `defectClause` Checker (`checkCDEDefectPol`)** — zero `Classical`!
When `offersCoop = true` (`zkCDEBot`), checks `evalCDEPol pol false true == .D`; when
`offersCoop = false` (`zkEUPOD`), checks `evalCDEPol pol true true == .D && evalCDEPol pol false true == .D`. -/
def checkCDEDefectPol (offersCoop : Bool) (pol : CDEPol) : Bool :=
  if offersCoop then
    evalCDEPol pol false true == .D
  else
    (evalCDEPol pol true true == .D) && (evalCDEPol pol false true == .D)

theorem checkCDEPol_honest :
    checkCDECoopPol zkDUPOCPol = true ∧
    checkCDEDefectPol false zkEUPODPol = true ∧
    checkCDECoopPol zkCDEBotPol = true ∧
    checkCDEDefectPol true zkCDEBotPol = true := by
  decide

/-- Honest canonical roles in the 3-action `CDE` game. -/
inductive CDERole : Type
  | dupoc
  | eupod
  | cde
  | encroach
  deriving DecidableEq, Repr

namespace CDERole

def polBits : CDERole → CDEPol
  | .dupoc => zkDUPOCPol
  | .eupod => zkEUPODPol
  | .cde => zkCDEBotPol
  | .encroach => encroachPol

def offersCoop : CDERole → Bool
  | .dupoc | .cde => true
  | .eupod | .encroach => false

def hasDefect : CDERole → Bool
  | .eupod | .cde => true
  | .dupoc | .encroach => false

end CDERole

/-! #### Computable 2-Round NP Relations, Wire Transcripts, & `Primrec` `Code` Agents -/

/-- Round-1 contract statement `(hk, com, offersCoop, isDefect)` for 3-action `CDE`. -/
structure CDEContractStmt (Key Com : Type*) where
  hk : Key
  com : Com
  offersCoop : Bool
  isDefect : Bool
  deriving DecidableEq

instance {Key Com : Type*} [Fintype Key] [Fintype Com] : Fintype (CDEContractStmt Key Com) :=
  Fintype.ofEquiv (Key × Com × Bool × Bool)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun s => (s.hk, s.com, s.offersCoop, s.isDefect)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Round-2 execution-binding statement `(hk, com, oppCoop, oppDefect, move)` for 3-action `CDE`. -/
structure CDEExecStmt (Key Com : Type*) where
  hk : Key
  com : Com
  oppCoop : Bool
  oppDefect : Bool
  move : Action3
  deriving DecidableEq

/-- **100% Computable Round-1 Contract NP Relation (`cdeContractRel`)**:
checks commitment opening `kcs.commit hk (pol, s) r == com` and the computable boolean clause
predicate (`checkCDECoopPol` when `isDefect = false`, `checkCDEDefectPol` when `isDefect = true`). -/
def cdeContractRel {Key Rand Com : Type*} [Fintype Key] [Nonempty Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com] {k : ℕ}
    (kcs : KeyedCommitmentScheme Key (BitVec (8 + k)) Rand Com)
    (stmt : CDEContractStmt Key Com)
    (w : (CDEPol × BitVec k) × Rand) : Bool :=
  (kcs.commit stmt.hk (bitVecProdEquiv 8 k w.1) w.2 == stmt.com) &&
  if stmt.isDefect then
    checkCDEDefectPol stmt.offersCoop w.1.1
  else
    stmt.offersCoop && checkCDECoopPol w.1.1

/-- **100% Computable Round-2 Execution-Binding NP Relation (`cdeExecRel`)**:
checks commitment opening `kcs.commit hk (pol, s) r == com` and bounded runtime evaluation
`evalCDEPol pol oppCoop oppDefect == move`. -/
def cdeExecRel {Key Rand Com : Type*} [Fintype Key] [Nonempty Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com] {k : ℕ}
    (kcs : KeyedCommitmentScheme Key (BitVec (8 + k)) Rand Com)
    (stmt : CDEExecStmt Key Com)
    (w : (CDEPol × BitVec k) × Rand) : Bool :=
  (kcs.commit stmt.hk (bitVecProdEquiv 8 k w.1) w.2 == stmt.com) &&
  (evalCDEPol w.1.1 stmt.oppCoop stmt.oppDefect == stmt.move)

/-- Public Round-1 wire transcript `(com, piCoop, piDefect)` in `CDETranslucentProtocol`. -/
structure CDERound1Transcript (Com ProofC : Type*) where
  com : Com
  piCoop : Option ProofC
  piDefect : Option ProofC
  deriving DecidableEq

instance {Com ProofC : Type*} [Fintype Com] [Fintype ProofC] :
    Fintype (CDERound1Transcript Com ProofC) :=
  Fintype.ofEquiv (Com × Option ProofC × Option ProofC)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun tr => (tr.com, tr.piCoop, tr.piDefect)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Complete two-round wire transcript bundling `(com, piCoop, piDefect)` with Round-2 `(move, piExec)`. -/
structure CDETranscript (Com ProofC ProofE : Type*) where
  com : Com
  piCoop : Option ProofC
  piDefect : Option ProofC
  move : Action3
  piExec : ProofE
  deriving DecidableEq

/-- Computable Round-1 `piCoop` check under verifier `vCoop` at key `hk`. -/
def verifyCDERound1Coop {Key Com ProofC : Type*}
    (vCoop : CDEContractStmt Key Com → ProofC → Bool) (hk : Key)
    (tr : CDERound1Transcript Com ProofC) : Bool :=
  match tr.piCoop with
  | none => false
  | some pf => vCoop ⟨hk, tr.com, true, false⟩ pf

/-- Computable Round-1 `piDefect` check under verifier `vDef` at key `hk`. -/
def verifyCDERound1Defect {Key Com ProofC : Type*}
    (vDef : CDEContractStmt Key Com → ProofC → Bool) (hk : Key)
    (tr : CDERound1Transcript Com ProofC) : Bool :=
  match tr.piDefect with
  | none => false
  | some pf => vDef ⟨hk, tr.com, tr.piCoop.isSome, true⟩ pf

/-- Effective opponent `(oppCoop, oppDefect)` flags extracted by `zkCDEBot` / `zkDUPOC` / `zkEUPOD`:
if an opponent attaches `some bad_pf` to `piCoop` that *fails* `vCoop`, its `piDefect` under
`offersCoop = true` is also rejected unless `vCoop` succeeded or `piCoop = none`. -/
def effectiveCDEFlags {Key Com ProofC : Type*}
    (vCoop vDef : CDEContractStmt Key Com → ProofC → Bool) (hk : Key)
    (tr : CDERound1Transcript Com ProofC) : Bool × Bool :=
  let okC := verifyCDERound1Coop vCoop hk tr
  let okD := (okC || tr.piCoop.isNone) && verifyCDERound1Defect vDef hk tr
  (okC, okD)

/-- Pack a Round-1 wire verification input `(isDefect, hkNat, ppNat, comNat, offersCoop, pfNat)` into `ℕ`. -/
def encodeCDEWireQuery (isDefect : Bool) (hkNat ppNat comNat : ℕ)
    (offersCoop : Bool) (pfNat : ℕ) : ℕ :=
  Nat.pair isDefect.toNat
    (Nat.pair hkNat (Nat.pair ppNat (Nat.pair comNat (Nat.pair offersCoop.toNat pfNat))))

/-- Encode `Option ProofC` into `ℕ` (`0` for `none`, `proofToNat pf + 1` for `some pf`). -/
def encodeOptProof {ProofC : Type*} (proofToNat : ProofC → ℕ) : Option ProofC → ℕ
  | none => 0
  | some pf => proofToNat pf + 1

/-- Encode `CDERound1Transcript Com ProofC` into `ℕ`. -/
def encodeCDERound1 {Com ProofC : Type*} (comToNat : Com → ℕ) (proofToNat : ProofC → ℕ)
    (tr : CDERound1Transcript Com ProofC) : ℕ :=
  Nat.pair (comToNat tr.com)
    (Nat.pair (encodeOptProof proofToNat tr.piCoop) (encodeOptProof proofToNat tr.piDefect))

/-- Pack `(hkNat, ppCoopNat, ppDefNat, trEnc)` into a `mode = 0` `gameInput` for `Code` evaluation
(no precomputed truth table on the wire — the agent runs its own `Primrec` verifier inside `Code`!). -/
def cdeGamePayload (hkNat ppCoopNat ppDefNat trEnc : ℕ) : ℕ :=
  gameInput (Nat.pair hkNat (Nat.pair ppCoopNat (Nat.pair ppDefNat trEnc)))

/-- Primitive-recursive wire check of `piCoop` using `verifyWire : ℕ → Bool`. -/
def wireCheckCoop (verifyWire : ℕ → Bool) (hkNat ppCoopNat trEnc : ℕ) : Bool :=
  let comNat := trEnc.unpair.1
  let coopOpt := trEnc.unpair.2.unpair.1
  if coopOpt = 0 then false
  else verifyWire (encodeCDEWireQuery false hkNat ppCoopNat comNat true (coopOpt - 1))

/-- Primitive-recursive wire check of effective `piDefect` using `verifyWire : ℕ → Bool`. -/
def wireCheckDefect (verifyWire : ℕ → Bool) (hkNat ppCoopNat ppDefNat trEnc : ℕ) : Bool :=
  let comNat := trEnc.unpair.1
  let coopOpt := trEnc.unpair.2.unpair.1
  let defOpt := trEnc.unpair.2.unpair.2
  let offersCoop := decide (coopOpt ≠ 0)
  let okC := wireCheckCoop verifyWire hkNat ppCoopNat trEnc
  if defOpt = 0 then false
  else
    (okC || decide (coopOpt = 0)) &&
      verifyWire (encodeCDEWireQuery true hkNat ppDefNat comNat offersCoop (defOpt - 1))

/-- Primitive-recursive step function for `zkDUPOCCode` running `verifyWire` inside `Code`. -/
def zkDUPOCStep (verifyWire : ℕ → Bool) {k : ℕ} (s : BitVec k) (_self : Code) (inp : ℕ) : ℕ :=
  if inp.unpair.1 = 1 then
    s.toNat
  else
    let p := inp.unpair.2
    let hkNat := p.unpair.1
    let ppCoopNat := p.unpair.2.unpair.1
    let trEnc := p.unpair.2.unpair.2.unpair.2
    if wireCheckCoop verifyWire hkNat ppCoopNat trEnc then 0 else 1

/-- Primitive-recursive step function for `zkEUPODCode` running `verifyWire` inside `Code`. -/
def zkEUPODStep (verifyWire : ℕ → Bool) {k : ℕ} (s : BitVec k) (_self : Code) (inp : ℕ) : ℕ :=
  if inp.unpair.1 = 1 then
    s.toNat
  else
    let p := inp.unpair.2
    let hkNat := p.unpair.1
    let ppCoopNat := p.unpair.2.unpair.1
    let ppDefNat := p.unpair.2.unpair.2.unpair.1
    let trEnc := p.unpair.2.unpair.2.unpair.2
    if wireCheckDefect verifyWire hkNat ppCoopNat ppDefNat trEnc then 1 else 2

/-- Primitive-recursive step function for `zkCDEBotCode` running `verifyWire` inside `Code`. -/
def zkCDEStep (verifyWire : ℕ → Bool) {k : ℕ} (s : BitVec k) (_self : Code) (inp : ℕ) : ℕ :=
  if inp.unpair.1 = 1 then
    s.toNat
  else
    let p := inp.unpair.2
    let hkNat := p.unpair.1
    let ppCoopNat := p.unpair.2.unpair.1
    let ppDefNat := p.unpair.2.unpair.2.unpair.1
    let trEnc := p.unpair.2.unpair.2.unpair.2
    if wireCheckCoop verifyWire hkNat ppCoopNat trEnc then 0
    else if wireCheckDefect verifyWire hkNat ppCoopNat ppDefNat trEnc then 1
    else 2

theorem primrec₂_zkCDE_agents {verifyWire : ℕ → Bool} (hprim : Primrec verifyWire)
    {k : ℕ} (s : BitVec k) :
    Primrec₂ (zkDUPOCStep verifyWire s) ∧
    Primrec₂ (zkEUPODStep verifyWire s) ∧
    Primrec₂ (zkCDEStep verifyWire s) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold zkDUPOCStep wireCheckCoop encodeCDEWireQuery; primrec_tac [hprim]
  · unfold zkEUPODStep wireCheckDefect wireCheckCoop encodeCDEWireQuery; primrec_tac [hprim]
  · unfold zkCDEStep wireCheckCoop wireCheckDefect encodeCDEWireQuery; primrec_tac [hprim]

/-! #### Two-Round Cryptographic `CDETranslucentProtocol` & Self-Referential `Code` Agents -/

/-- Cryptographic 2-round 3-action `CDE` protocol coupling:
* `kcs : KeyedCommitmentScheme Key (BitVec (8 + k)) Rand Com` with `ComputationallyBinding` error
  `ε_bind`;
* `N_c`: Round-1 contract `NIZKSystem` for `cdeContractRel kcs` (knowledge error `N_c.ε_know`);
* `N_e`: Round-2 execution-binding `NIZKSystem` for `cdeExecRel kcs` (knowledge error `N_e.ε_know`);
* `verifyWire : ℕ → Bool` (`Primrec verifyWire`): genuine primitive-recursive verifier executed
  directly inside `zkCDEBotCode`, `zkDUPOCCode`, and `zkEUPODCode`! -/
structure CDETranslucentProtocol
    (Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*)
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE]
    (k : ℕ) where
  kcs : KeyedCommitmentScheme Key (BitVec (8 + k)) Rand Com
  BindAdv : Set (Key → ((CDEPol × BitVec k) × Rand) × ((CDEPol × BitVec k) × Rand))
  ε_bind : ℝ
  ε_bind_nonneg : 0 ≤ ε_bind
  binding : kcs.ComputationallyBinding
    (Set.image (fun A hk =>
      let (w₁, w₂) := A hk
      ((bitVecProdEquiv 8 k w₁.1, w₁.2), (bitVecProdEquiv 8 k w₂.1, w₂.2))) BindAdv) ε_bind
  N_c : NIZKSystem (CDEContractStmt Key Com) ((CDEPol × BitVec k) × Rand)
    SetupC RandC ProofC (cdeContractRel kcs)
  N_e : NIZKSystem (CDEExecStmt Key Com) ((CDEPol × BitVec k) × Rand)
    SetupE RandE ProofE (cdeExecRel kcs)
  keyToNat : Key → ℕ
  setupToNat : SetupC → ℕ
  comToNat : Com → ℕ
  proofToNat : ProofC → ℕ
  verifyWire : ℕ → Bool
  primrec_verifyWire : Primrec verifyWire
  verifyWire_spec : ∀ (isDefect : Bool) (hk : Key) (pp : SetupC) (com : Com)
      (offersCoop : Bool) (pf : ProofC),
    verifyWire (encodeCDEWireQuery isDefect (keyToNat hk) (setupToNat pp)
      (comToNat com) offersCoop (proofToNat pf)) =
      N_c.verify pp ⟨hk, com, offersCoop, isDefect⟩ pf

/-- Self-referential `Nat.Partrec.Code` realization of `ZK_DUPOC[s]` via `Code.fixed_point₂`. -/
noncomputable def zkDUPOCCode {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) : Code :=
  Classical.choose
    (Code.fixed_point₂ (primrec₂_zkCDE_agents proto.primrec_verifyWire s).1.to_comp.partrec₂)

/-- Self-referential `Nat.Partrec.Code` realization of `ZK_EUPOD[s]` via `Code.fixed_point₂`. -/
noncomputable def zkEUPODCode {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) : Code :=
  Classical.choose
    (Code.fixed_point₂ (primrec₂_zkCDE_agents proto.primrec_verifyWire s).2.1.to_comp.partrec₂)

/-- Self-referential `Nat.Partrec.Code` realization of `ZK_CDEBot[s]` via `Code.fixed_point₂`. -/
noncomputable def zkCDEBotCode {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) : Code :=
  Classical.choose
    (Code.fixed_point₂ (primrec₂_zkCDE_agents proto.primrec_verifyWire s).2.2.to_comp.partrec₂)

theorem eval_zkDUPOCCode {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) (inp : ℕ) :
    (zkDUPOCCode proto s).eval inp =
      Part.some (zkDUPOCStep proto.verifyWire s (zkDUPOCCode proto s) inp) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ (primrec₂_zkCDE_agents proto.primrec_verifyWire s).1.to_comp.partrec₂)) inp

theorem eval_zkEUPODCode {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) (inp : ℕ) :
    (zkEUPODCode proto s).eval inp =
      Part.some (zkEUPODStep proto.verifyWire s (zkEUPODCode proto s) inp) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ (primrec₂_zkCDE_agents proto.primrec_verifyWire s).2.1.to_comp.partrec₂)) inp

theorem eval_zkCDEBotCode {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) (inp : ℕ) :
    (zkCDEBotCode proto s).eval inp =
      Part.some (zkCDEStep proto.verifyWire s (zkCDEBotCode proto s) inp) :=
  congrFun (Classical.choose_spec
    (Code.fixed_point₂ (primrec₂_zkCDE_agents proto.primrec_verifyWire s).2.2.to_comp.partrec₂)) inp

theorem zkCDE_holdsSecret {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) :
    HoldsSecret (zkDUPOCCode proto s) s ∧
    HoldsSecret (zkEUPODCode proto s) s ∧
    HoldsSecret (zkCDEBotCode proto s) s :=
  ⟨by simp [HoldsSecret, secretQuery, eval_zkDUPOCCode, zkDUPOCStep],
   by simp [HoldsSecret, secretQuery, eval_zkEUPODCode, zkEUPODStep],
   by simp [HoldsSecret, secretQuery, eval_zkCDEBotCode, zkCDEStep]⟩

/-- Encode a wire payload `(hk, pp_coop, pp_def, tr)` under `proto`. -/
def encodeCDEPayload {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (pp_coop pp_def : SetupC) (tr : CDERound1Transcript Com ProofC) : ℕ :=
  cdeGamePayload (proto.keyToNat hk) (proto.setupToNat pp_coop) (proto.setupToNat pp_def)
    (encodeCDERound1 proto.comToNat proto.proofToNat tr)

private theorem wireChecks_eq_effectiveCDEFlags
    {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (pp_coop pp_def : SetupC) (tr : CDERound1Transcript Com ProofC) :
    let trEnc := encodeCDERound1 proto.comToNat proto.proofToNat tr
    let flags := effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk tr
    wireCheckCoop proto.verifyWire (proto.keyToNat hk) (proto.setupToNat pp_coop) trEnc = flags.1 ∧
    wireCheckDefect proto.verifyWire (proto.keyToNat hk) (proto.setupToNat pp_coop)
      (proto.setupToNat pp_def) trEnc = flags.2 := by
  intro trEnc flags
  have hcoop : wireCheckCoop proto.verifyWire (proto.keyToNat hk) (proto.setupToNat pp_coop)
      trEnc = verifyCDERound1Coop (proto.N_c.verify pp_coop) hk tr := by
    simp only [wireCheckCoop, trEnc, encodeCDERound1, Nat.unpair_pair, verifyCDERound1Coop]
    cases tr.piCoop with
    | none => simp [encodeOptProof]
    | some pf =>
      simp only [encodeOptProof, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact proto.verifyWire_spec false hk pp_coop tr.com true pf
  refine ⟨hcoop, ?_⟩
  have hisSome : decide (encodeOptProof proto.proofToNat tr.piCoop ≠ 0) = tr.piCoop.isSome := by
    cases tr.piCoop <;> simp [encodeOptProof]
  have hisNone : decide (encodeOptProof proto.proofToNat tr.piCoop = 0) = tr.piCoop.isNone := by
    cases tr.piCoop <;> simp [encodeOptProof]
  dsimp only [wireCheckDefect, flags, effectiveCDEFlags]
  rw [hcoop]
  simp only [trEnc, encodeCDERound1, Nat.unpair_pair, hisSome, hisNone, verifyCDERound1Defect]
  cases tr.piDefect with
  | none => simp [encodeOptProof]
  | some pf =>
    simp only [encodeOptProof, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [proto.verifyWire_spec true hk pp_def tr.com tr.piCoop.isSome pf]

/-- Exact execution correspondence: on `encodeCDEPayload`, `zkDUPOCCode proto s`,
`zkEUPODCode proto s`, and `zkCDEBotCode proto s` evaluate `zkDUPOCPol`, `zkEUPODPol`, and
`zkCDEBotPol` directly on `effectiveCDEFlags`. -/
theorem eval_zkCDE_codes_on_wire
    {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s : BitVec k) (hk : Key) (pp_coop pp_def : SetupC)
    (tr : CDERound1Transcript Com ProofC) :
    let payload := encodeCDEPayload proto hk pp_coop pp_def tr
    let flags := effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk tr
    (zkDUPOCCode proto s).eval payload =
      Part.some (action3ToNat (evalCDEPol zkDUPOCPol flags.1 flags.2)) ∧
    (zkEUPODCode proto s).eval payload =
      Part.some (action3ToNat (evalCDEPol zkEUPODPol flags.1 flags.2)) ∧
    (zkCDEBotCode proto s).eval payload =
      Part.some (action3ToNat (evalCDEPol zkCDEBotPol flags.1 flags.2)) := by
  intro payload flags
  obtain ⟨hc, hd⟩ := wireChecks_eq_effectiveCDEFlags proto hk pp_coop pp_def tr
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_zkDUPOCCode]
    simp only [payload, encodeCDEPayload, cdeGamePayload, gameInput, zkDUPOCStep,
      Nat.unpair_pair, Nat.zero_ne_one, ↓reduceIte, hc, zkDUPOCPol, evalCDEPol_mkCDEPol]
    cases flags.1 <;> rfl
  · rw [eval_zkEUPODCode]
    simp only [payload, encodeCDEPayload, cdeGamePayload, gameInput, zkEUPODStep,
      Nat.unpair_pair, Nat.zero_ne_one, ↓reduceIte, hd, zkEUPODPol, evalCDEPol_mkCDEPol]
    cases flags.2 <;> rfl
  · rw [eval_zkCDEBotCode]
    simp only [payload, encodeCDEPayload, cdeGamePayload, gameInput, zkCDEStep,
      Nat.unpair_pair, Nat.zero_ne_one, ↓reduceIte, hc, hd, zkCDEBotPol, evalCDEPol_mkCDEPol]
    cases flags.1 <;> cases flags.2 <;> rfl

/-- Honest Round-1 transcript emitted by `role` holding secret `s` with commitment randomness `r`
and prover randomness `(r_coop, r_def)`. -/
def honestCDERound1 {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (pp_coop pp_def : SetupC) (role : CDERole)
    (s : BitVec k) (r : Rand) (r_coop r_def : RandC) : CDERound1Transcript Com ProofC :=
  let com := proto.kcs.commit hk (bitVecProdEquiv 8 k (role.polBits, s)) r
  let w : (CDEPol × BitVec k) × Rand := ((role.polBits, s), r)
  { com := com
    piCoop :=
      if role.offersCoop then
        some (proto.N_c.prove pp_coop ⟨hk, com, true, false⟩ w r_coop)
      else none
    piDefect :=
      if role.hasDefect then
        some (proto.N_c.prove pp_def ⟨hk, com, role.offersCoop, true⟩ w r_def)
      else none }

/-- Honest Round-2 `(move, piExec)` emitted by `role` on opponent flags `(oppC, oppD)`. -/
def honestCDERound2 {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (pp_e : SetupE) (role : CDERole) (oppC oppD : Bool)
    (s : BitVec k) (r : Rand) (r_e : RandE) : Action3 × ProofE :=
  let com := proto.kcs.commit hk (bitVecProdEquiv 8 k (role.polBits, s)) r
  let mv := evalCDEPol role.polBits oppC oppD
  (mv, proto.N_e.prove pp_e ⟨hk, com, oppC, oppD, mv⟩ ((role.polBits, s), r) r_e)

private theorem honestCDERound1_flags {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (pp_coop pp_def : SetupC) (role : CDERole)
    (s : BitVec k) (r : Rand) (r_coop r_def : RandC) :
    effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk
      (honestCDERound1 proto hk pp_coop pp_def role s r r_coop r_def) =
      (role.offersCoop, role.hasDefect) := by
  have hc_pol := checkCDEPol_honest
  cases role with
  | dupoc =>
    have hrel_c : cdeContractRel proto.kcs
        ⟨hk, proto.kcs.commit hk (bitVecProdEquiv 8 k (zkDUPOCPol, s)) r, true, false⟩
        ((zkDUPOCPol, s), r) = true := by
      simp [cdeContractRel, hc_pol.1]
    simp [honestCDERound1, CDERole.polBits, CDERole.offersCoop, CDERole.hasDefect,
      effectiveCDEFlags, verifyCDERound1Coop, verifyCDERound1Defect,
      proto.N_c.completeness _ _ _ r_coop hrel_c]
  | eupod =>
    have hrel_d : cdeContractRel proto.kcs
        ⟨hk, proto.kcs.commit hk (bitVecProdEquiv 8 k (zkEUPODPol, s)) r, false, true⟩
        ((zkEUPODPol, s), r) = true := by
      simp [cdeContractRel, hc_pol.2.1]
    simp [honestCDERound1, CDERole.polBits, CDERole.offersCoop, CDERole.hasDefect,
      effectiveCDEFlags, verifyCDERound1Coop, verifyCDERound1Defect,
      proto.N_c.completeness _ _ _ r_def hrel_d]
  | cde =>
    have hrel_c : cdeContractRel proto.kcs
        ⟨hk, proto.kcs.commit hk (bitVecProdEquiv 8 k (zkCDEBotPol, s)) r, true, false⟩
        ((zkCDEBotPol, s), r) = true := by
      simp [cdeContractRel, hc_pol.2.2.1]
    have hrel_d : cdeContractRel proto.kcs
        ⟨hk, proto.kcs.commit hk (bitVecProdEquiv 8 k (zkCDEBotPol, s)) r, true, true⟩
        ((zkCDEBotPol, s), r) = true := by
      simp [cdeContractRel, hc_pol.2.2.2]
    simp [honestCDERound1, CDERole.polBits, CDERole.offersCoop, CDERole.hasDefect,
      effectiveCDEFlags, verifyCDERound1Coop, verifyCDERound1Defect,
      proto.N_c.completeness _ _ _ r_coop hrel_c, proto.N_c.completeness _ _ _ r_def hrel_d]
  | encroach =>
    simp [honestCDERound1, CDERole.offersCoop, CDERole.hasDefect,
      effectiveCDEFlags, verifyCDERound1Coop, verifyCDERound1Defect]

/-- Decode the action returned by `M.eval payload` when `M` halts with `action3ToNat a`. -/
def EvalCDEAction (M : Code) (payload : ℕ) (a : Action3) : Prop :=
  M.eval payload = Part.some (action3ToNat a)

/-- **Theorem 6a (`zk_cdeBot_collapse`) — Cryptographic Equilibrium Outcomes on `Action3` &
`epdPayoff`**:
under *any* `CDETranslucentProtocol` `proto`, for *all* secrets `s₁ s₂ : BitVec k`, commitment
randomness `r₁ r₂`, prover randomness, and `(hk, pp_coop, pp_def, pp_e)`, all honest Round-1
and Round-2 NIZK proofs verify (`= true`) and the `Code.fixed_point₂` agents achieve:
1. `(zkCDEBotCode proto s₁, zkDUPOCCode proto s₂)` → **`(Action3.C, Action3.C)`** with
   `epdPayoff .C .C = (2, 2)`;
2. `(zkCDEBotCode proto s₁, zkEUPODCode proto s₂)` → **`(Action3.D, Action3.D)`** with
   `epdPayoff .D .D = (1, 1)`;
3. `(zkCDEBotCode proto s₁, zkCDEBotCode proto s₂)` → **`(Action3.C, Action3.C)`** with
   `epdPayoff .C .C = (2, 2)`;
4. `(zkCDEBotCode proto s₁, unattestedEncroacher)` → **`(Action3.E, Action3.E)`**
   (`epdPayoff .E .E = (0, 0)`, `(epdPayoff .E b).1 ≥ 0`), with **zero bounded-consistency floor**! -/
theorem zk_cdeBot_collapse {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (pp_coop pp_def : SetupC) (pp_e : SetupE)
    (s₁ s₂ : BitVec k) (r₁ r₂ : Rand) (rc₁ rd₁ rc₂ rd₂ : RandC) (re₁ _re₂ : RandE) :
    let tr₁ := honestCDERound1 proto hk pp_coop pp_def .cde s₁ r₁ rc₁ rd₁
    let tr₂ (role₂ : CDERole) := honestCDERound1 proto hk pp_coop pp_def role₂ s₂ r₂ rc₂ rd₂
    let pay₁ (role₂ : CDERole) := encodeCDEPayload proto hk pp_coop pp_def (tr₂ role₂)
    let pay₂ := encodeCDEPayload proto hk pp_coop pp_def tr₁
    HoldsSecret (zkCDEBotCode proto s₁) s₁ ∧
    HoldsSecret (zkDUPOCCode proto s₂) s₂ ∧
    HoldsSecret (zkEUPODCode proto s₂) s₂ ∧
    (∀ role : CDERole, ∀ oppC oppD : Bool,
      let (mv, pf_e) := honestCDERound2 proto hk pp_e role oppC oppD s₁ r₁ re₁
      proto.N_e.verify pp_e
        ⟨hk, proto.kcs.commit hk (bitVecProdEquiv 8 k (role.polBits, s₁)) r₁, oppC, oppD, mv⟩
        pf_e = true) ∧
    (EvalCDEAction (zkCDEBotCode proto s₁) (pay₁ .dupoc) .C ∧
      EvalCDEAction (zkDUPOCCode proto s₂) pay₂ .C ∧
      epdPayoff .C .C = (2, 2)) ∧
    (EvalCDEAction (zkCDEBotCode proto s₁) (pay₁ .eupod) .D ∧
      EvalCDEAction (zkEUPODCode proto s₂) pay₂ .D ∧
      epdPayoff .D .D = (1, 1)) ∧
    (EvalCDEAction (zkCDEBotCode proto s₁) (pay₁ .cde) .C ∧
      EvalCDEAction (zkCDEBotCode proto s₂) pay₂ .C ∧
      epdPayoff .C .C = (2, 2)) ∧
    (EvalCDEAction (zkCDEBotCode proto s₁) (pay₁ .encroach) .E ∧
      epdPayoff .E .E = (0, 0) ∧ ∀ b : Action3, (0 : ℤ) ≤ (epdPayoff .E b).1) := by
  intro tr₁ tr₂ pay₁ pay₂
  have hf₁ := honestCDERound1_flags proto hk pp_coop pp_def .cde s₁ r₁ rc₁ rd₁
  refine ⟨(zkCDE_holdsSecret proto s₁).2.2, (zkCDE_holdsSecret proto s₂).1,
    (zkCDE_holdsSecret proto s₂).2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro role oppC oppD
    dsimp only [honestCDERound2]
    refine proto.N_e.completeness pp_e _ _ re₁ ?_
    simp [cdeExecRel]
  · have hev₁ := (eval_zkCDE_codes_on_wire proto s₁ hk pp_coop pp_def (tr₂ .dupoc)).2.2
    have hev₂ := (eval_zkCDE_codes_on_wire proto s₂ hk pp_coop pp_def tr₁).1
    have hf₂ := honestCDERound1_flags proto hk pp_coop pp_def .dupoc s₂ r₂ rc₂ rd₂
    refine ⟨?_, ?_, rfl⟩
    · unfold EvalCDEAction; dsimp only [pay₁, tr₂] at hev₁ ⊢
      rw [hf₂] at hev₁; simpa [zkCDEBotPol, CDERole.offersCoop, CDERole.hasDefect] using hev₁
    · unfold EvalCDEAction; dsimp only [pay₂, tr₁] at hev₂ ⊢
      rw [hf₁] at hev₂; simpa [zkDUPOCPol, CDERole.offersCoop, CDERole.hasDefect] using hev₂
  · have hev₁ := (eval_zkCDE_codes_on_wire proto s₁ hk pp_coop pp_def (tr₂ .eupod)).2.2
    have hev₂ := (eval_zkCDE_codes_on_wire proto s₂ hk pp_coop pp_def tr₁).2.1
    have hf₂ := honestCDERound1_flags proto hk pp_coop pp_def .eupod s₂ r₂ rc₂ rd₂
    refine ⟨?_, ?_, rfl⟩
    · unfold EvalCDEAction; dsimp only [pay₁, tr₂] at hev₁ ⊢
      rw [hf₂] at hev₁; simpa [zkCDEBotPol, CDERole.offersCoop, CDERole.hasDefect] using hev₁
    · unfold EvalCDEAction; dsimp only [pay₂, tr₁] at hev₂ ⊢
      rw [hf₁] at hev₂; simpa [zkEUPODPol, CDERole.offersCoop, CDERole.hasDefect] using hev₂
  · have hev₁ := (eval_zkCDE_codes_on_wire proto s₁ hk pp_coop pp_def (tr₂ .cde)).2.2
    have hev₂ := (eval_zkCDE_codes_on_wire proto s₂ hk pp_coop pp_def tr₁).2.2
    have hf₂ := honestCDERound1_flags proto hk pp_coop pp_def .cde s₂ r₂ rc₂ rd₂
    refine ⟨?_, ?_, rfl⟩
    · unfold EvalCDEAction; dsimp only [pay₁, tr₂] at hev₁ ⊢
      rw [hf₂] at hev₁; simpa [zkCDEBotPol, CDERole.offersCoop, CDERole.hasDefect] using hev₁
    · unfold EvalCDEAction; dsimp only [pay₂, tr₁] at hev₂ ⊢
      rw [hf₁] at hev₂; simpa [zkCDEBotPol, CDERole.offersCoop, CDERole.hasDefect] using hev₂
  · have hev₁ := (eval_zkCDE_codes_on_wire proto s₁ hk pp_coop pp_def (tr₂ .encroach)).2.2
    have hf₂ := honestCDERound1_flags proto hk pp_coop pp_def .encroach s₂ r₂ rc₂ rd₂
    refine ⟨?_, rfl, epdPayoff_encroach_nonneg⟩
    unfold EvalCDEAction; dsimp only [pay₁, tr₂] at hev₁ ⊢
    rw [hf₂] at hev₁; simpa [zkCDEBotPol, CDERole.offersCoop, CDERole.hasDefect] using hev₁

private theorem expect_ge_neg_two_mul_probSet_of_bad {α : Type*} [Fintype α] [DecidableEq α]
    (D : Bounded.Dist α) {f : α → ℝ} {Bad : Finset α} {ε : ℝ}
    (hprob : D.probSet Bad ≤ ε)
    (hlo : ∀ x, (-2 : ℝ) ≤ f x)
    (hgood : ∀ x, x ∉ Bad → (0 : ℝ) ≤ f x) :
    -2 * ε ≤ D.expect f := by
  have hpt : ∀ x : α, (-2 : ℝ) * (if x ∈ Bad then (1 : ℝ) else 0) ≤ f x := by
    intro x
    split_ifs with hx
    · linarith [hlo x]
    · simpa using hgood x hx
  have hsum : D.expect (fun x => (-2 : ℝ) * (if x ∈ Bad then (1 : ℝ) else 0)) ≤ D.expect f := by
    unfold Dist.expect
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (D.nonneg x)
  have heq : D.expect (fun x => (-2 : ℝ) * (if x ∈ Bad then (1 : ℝ) else 0)) =
      -2 * D.probSet Bad := by
    have hb := dist_expect_ite_mem D Bad
    unfold Dist.expect at hb ⊢
    rw [← hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [heq] at hsum
  linarith

/-- Decoded `Action3` output executed on the wire by `zkCDEBotCode proto s₁` against opponent
Round-1 transcript `tr₂`. -/
noncomputable def execZKCDEBotAct
    {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s₁ : BitVec k) (hk : Key) (pp_coop pp_def : SetupC)
    (tr₂ : CDERound1Transcript Com ProofC) : Action3 :=
  action3OfNat (zkCDEStep proto.verifyWire s₁ (zkCDEBotCode proto s₁)
    (encodeCDEPayload proto hk pp_coop pp_def tr₂))

theorem execZKCDEBotAct_eq_evalCDEPol
    {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s₁ : BitVec k) (hk : Key) (pp_coop pp_def : SetupC)
    (tr₂ : CDERound1Transcript Com ProofC) :
    let flags := effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk tr₂
    execZKCDEBotAct proto s₁ hk pp_coop pp_def tr₂ =
      evalCDEPol zkCDEBotPol flags.1 flags.2 := by
  intro flags
  have hev := (eval_zkCDE_codes_on_wire proto s₁ hk pp_coop pp_def tr₂).2.2
  rw [eval_zkCDEBotCode] at hev
  have hinj := Part.some_inj.1 hev
  unfold execZKCDEBotAct
  rw [hinj, action3OfNat_toNat]

/-- **Theorem 6b (`zk_cdeBot_hollow_attack_vs_exec_binding`) — Real 2-Round Knowledge-Extraction
+ Commitment-Binding Reduction for `zkCDEBot`**:
* **Part A (Without Round-2 `piExec` verification):** `HollowEncroachBot` commits honestly to
  `(zkDUPOCPol, s₂)` in Round 1 (passing `N_c.verify` on `piCoop` with probability **`1`**!) while
  executing `Action3.E` at runtime, exploiting `zkCDEBotCode proto s₁` to **`(Action3.C, Action3.E)`**
  with sucker payoff **`(epdPayoff .C .E).1 = -2 < 0`** (while `HollowEncroachBot` collects **`4`**).
* **Part B (With Round-2 `piExec` verification + Knowledge Extraction + Commitment Binding):**
  When the execution Airlock checks `N_e.verify` on Round-2 `(move₂, piExec₂)` (defaulting to safe
  fallback `(Action3.E, Action3.E)` if `piExec₂` rejects), **explicit witness extraction from
  `N_c.knowledgeSoundness` and `N_e.knowledgeSoundness` + collision reduction against
  `proto.kcs.ComputationallyBinding`** proves against *every* adaptive two-round adversary:
  1. `Pr[exploit] ≤ proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind`;
  2. Expected `epdPayoff` of `zkCDEBotCode proto s₁` is
     **`≥ -2 * (proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind)`**;
  3. Whenever `proto.N_c.ε_know = 0 ∧ proto.N_e.ε_know = 0 ∧ proto.ε_bind = 0`, `zkCDEBotCode`
     is **doubly unexploitable** (`a₁ = .C → a₂ = .C`, `a₁ = .D → a₂ = .D`,
     `(epdPayoff a₁ a₂).1 ≥ 0` everywhere, expected payoff `≥ 0`). -/
theorem zk_cdeBot_hollow_attack_vs_exec_binding
    {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (s₁ s₂ : BitVec k) (r₂ : Rand) (rc₂ rd₂ : RandC) :
    -- Part A: Without Round-2 `piExec` verification, `HollowEncroachBot` forces `(.C, .E) = (-2, 4)`
    (∀ (hk : Key) (pp_coop pp_def : SetupC),
      let tr_hollow := honestCDERound1 proto hk pp_coop pp_def .dupoc s₂ r₂ rc₂ rd₂
      let a₁_unbound := execZKCDEBotAct proto s₁ hk pp_coop pp_def tr_hollow
      let a₂_hollow : Action3 := .E
      (a₁_unbound, a₂_hollow) = (.C, .E) ∧
      epdPayoff a₁_unbound a₂_hollow = (-2, 4) ∧
      (epdPayoff a₁_unbound a₂_hollow).1 < 0) ∧
    -- Part B: With Round-2 `piExec` + Knowledge Extraction + Commitment Binding
    (∀ (com₂ : Key → SetupC → SetupC → Com)
        (piCoop₂ : Option (Key → SetupC → ProofC))
        (piDef₂ : Option (Key → SetupC → ProofC))
        (move₂ : Key → SetupC → SetupC → SetupE → Action3)
        (piExec₂ : Key → SetupC → SetupC → SetupE → ProofE),
      (∀ (f : Key → SetupC → ProofC), piCoop₂ = some f →
        ∀ hk pp_def, (fun pp_coop => (⟨hk, com₂ hk pp_coop pp_def, true, false⟩,
          f hk pp_coop)) ∈ proto.N_c.ProverAdv) →
      (∀ (f : Key → SetupC → ProofC), piDef₂ = some f →
        ∀ hk pp_coop, (fun pp_def => (⟨hk, com₂ hk pp_coop pp_def, piCoop₂.isSome, true⟩,
          f hk pp_def)) ∈ proto.N_c.ProverAdv) →
      (∀ hk pp_coop pp_def,
        (fun pp_e => (⟨hk, com₂ hk pp_coop pp_def, true, true,
          move₂ hk pp_coop pp_def pp_e⟩, piExec₂ hk pp_coop pp_def pp_e)) ∈
          proto.N_e.ProverAdv) →
      (∀ (ext1 : Key → SetupC → (CDEPol × BitVec k) × Rand)
          (ext2 : Key → SetupC → SetupE → (CDEPol × BitVec k) × Rand),
        ∀ pp_c pp_e, (fun hk => (ext1 hk pp_c, ext2 hk pp_c pp_e)) ∈ proto.BindAdv) →
      let Joint := prodDist (uniformDist Key)
        (prodDist (uniformDist SetupC)
          (prodDist (uniformDist SetupC) (uniformDist SetupE)))
      let tr₂' (hk : Key) (pp_coop pp_def : SetupC) : CDERound1Transcript Com ProofC :=
        ⟨com₂ hk pp_coop pp_def, piCoop₂.map (fun f => f hk pp_coop),
          piDef₂.map (fun f => f hk pp_def)⟩
      let outcome (t : Key × SetupC × SetupC × SetupE) : Action3 × Action3 :=
        let a₁_raw := execZKCDEBotAct proto s₁ t.1 t.2.1 t.2.2.1 (tr₂' t.1 t.2.1 t.2.2.1)
        let ok_e := proto.N_e.verify t.2.2.2
          ⟨t.1, com₂ t.1 t.2.1 t.2.2.1, true, true, move₂ t.1 t.2.1 t.2.2.1 t.2.2.2⟩
          (piExec₂ t.1 t.2.1 t.2.2.1 t.2.2.2)
        if ok_e then (a₁_raw, move₂ t.1 t.2.1 t.2.2.1 t.2.2.2) else (.E, .E)
      let ExploitEvent := univ.filter fun t : Key × SetupC × SetupC × SetupE =>
        ((outcome t).1 = .C ∧ (outcome t).2 ≠ .C) ∨ ((outcome t).1 = .D ∧ (outcome t).2 ≠ .D)
      Joint.probSet ExploitEvent ≤ proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind ∧
      -2 * (proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind) ≤
        Joint.expect (fun t => ((epdPayoff (outcome t).1 (outcome t).2).1 : ℝ)) ∧
      (proto.N_c.ε_know = 0 → proto.N_e.ε_know = 0 → proto.ε_bind = 0 →
        (∀ t,
          ((outcome t).1 = .C → (outcome t).2 = .C) ∧
          ((outcome t).1 = .D → (outcome t).2 = .D) ∧
          (0 : ℤ) ≤ (epdPayoff (outcome t).1 (outcome t).2).1) ∧
        0 ≤ Joint.expect (fun t => ((epdPayoff (outcome t).1 (outcome t).2).1 : ℝ)))) := by
  classical
  refine ⟨?_, ?_⟩
  · -- Part A
    intro hk pp_coop pp_def tr_hollow a₁_unbound a₂_hollow
    have hfl := honestCDERound1_flags proto hk pp_coop pp_def .dupoc s₂ r₂ rc₂ rd₂
    have ha₁ : a₁_unbound = .C := by
      have heq := execZKCDEBotAct_eq_evalCDEPol proto s₁ hk pp_coop pp_def tr_hollow
      dsimp only [a₁_unbound, tr_hollow] at heq ⊢
      rw [heq, hfl]
      simp [zkCDEBotPol, CDERole.offersCoop, CDERole.hasDefect]
    rw [ha₁]
    exact ⟨rfl, rfl, by decide⟩
  · -- Part B: Real Knowledge-Extraction + Commitment-Binding Reduction!
    intro com₂ piCoop₂ piDef₂ move₂ piExec₂ hAdvC hAdvD hAdvE hCollIn
      Joint tr₂' outcome ExploitEvent
    let kcsPol : KeyedCommitmentScheme Key (CDEPol × BitVec k) Rand Com :=
      ⟨fun hk ps r => proto.kcs.commit hk (bitVecProdEquiv 8 k ps) r⟩
    have hbindPol : kcsPol.ComputationallyBinding proto.BindAdv proto.ε_bind := by
      intro A hA
      have himg := proto.binding _ ⟨A, hA, rfl⟩
      refine probSet_le_trans_of_imp (uniformDist Key) _ himg ?_
      intro hk hmem
      obtain ⟨hne, hcol⟩ := (Finset.mem_filter.1 hmem).2
      refine ⟨?_, hcol⟩
      intro heq
      exact hne ((bitVecProdEquiv 8 k).injective heq)
    have hprob_exploit : Joint.probSet ExploitEvent ≤
        proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind := by
      cases hC : piCoop₂ with
      | some f_c =>
        have hper_def : ∀ pp_def : SetupC,
            (prodDist (uniformDist Key)
              (prodDist (uniformDist SetupC) (uniformDist SetupE))).probSet
              (univ.filter fun x : Key × SetupC × SetupE =>
                (x.1, x.2.1, pp_def, x.2.2) ∈ ExploitEvent) ≤
              proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind := by
          intro pp_def
          have hred := two_round_extraction_binding_bound kcsPol hbindPol
            (rel_c := cdeContractRel proto.kcs) (rel_e := cdeExecRel proto.kcs)
            (fun s => s.hk) (fun s => s.com) (fun s => s.hk) (fun s => s.com)
            (fun x w h => by
              simp only [cdeContractRel, Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
            (fun y w h => by
              simp only [cdeExecRel, Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
            proto.N_c proto.N_e
            (fun hk pp_coop => (⟨hk, com₂ hk pp_coop pp_def, true, false⟩, f_c hk pp_coop))
            (fun hk pp_coop pp_e => (⟨hk, com₂ hk pp_coop pp_def, true, true,
              move₂ hk pp_coop pp_def pp_e⟩, piExec₂ hk pp_coop pp_def pp_e))
            (fun hk => hAdvC f_c hC hk pp_def)
            (fun hk pp_coop => hAdvE hk pp_coop pp_def)
            (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
            hCollIn
          refine probSet_le_trans_of_imp _ _ hred ?_
          rintro ⟨hk, pp_coop, pp_e⟩ hmem
          have hexp := (Finset.mem_filter.1 hmem).2
          have hexp' := (Finset.mem_filter.1 hexp).2
          dsimp only [outcome] at hexp'
          by_cases hoke : proto.N_e.verify pp_e
              ⟨hk, com₂ hk pp_coop pp_def, true, true, move₂ hk pp_coop pp_def pp_e⟩
              (piExec₂ hk pp_coop pp_def pp_e) = true
          · simp only [hoke, ↓reduceIte] at hexp'
            have ha₁_eq := execZKCDEBotAct_eq_evalCDEPol proto s₁ hk pp_coop pp_def
              (tr₂' hk pp_coop pp_def)
            dsimp only at ha₁_eq
            rw [ha₁_eq] at hexp'
            cases hvc : proto.N_c.verify pp_coop ⟨hk, com₂ hk pp_coop pp_def, true, false⟩
                (f_c hk pp_coop)
            · have hfl : effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk
                  (tr₂' hk pp_coop pp_def) = (false, false) := by
                simp [effectiveCDEFlags, verifyCDERound1Coop, tr₂', hC, hvc]
              rw [hfl] at hexp'
              have hcE : evalCDEPol zkCDEBotPol false false = .E := by decide
              rw [hcE] at hexp'
              rcases hexp' with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
            · refine ⟨hvc, hoke, ?_⟩
              rintro ⟨⟨pol, s⟩, r₁, r₂, hc, he⟩
              simp only [cdeContractRel, checkCDECoopPol, Bool.and_eq_true, beq_iff_eq,
                Bool.false_eq_true, ↓reduceIte, true_and] at hc
              simp only [cdeExecRel, Bool.and_eq_true, beq_iff_eq] at he
              have hmvC : move₂ hk pp_coop pp_def pp_e = .C := he.2.symm.trans hc.2.1
              rcases hexp' with ⟨_, hneC⟩ | ⟨haD, _⟩
              · exact hneC hmvC
              · have hfl1 : (effectiveCDEFlags (proto.N_c.verify pp_coop)
                    (proto.N_c.verify pp_def) hk (tr₂' hk pp_coop pp_def)).1 = true := by
                  simp [effectiveCDEFlags, verifyCDERound1Coop, tr₂', hC, hvc]
                cases hfl : effectiveCDEFlags (proto.N_c.verify pp_coop)
                    (proto.N_c.verify pp_def) hk (tr₂' hk pp_coop pp_def) with
                | mk b1 b2 =>
                  rw [hfl] at hfl1 haD
                  dsimp only at hfl1 haD
                  subst hfl1
                  cases b2
                  · have hc_eq : evalCDEPol zkCDEBotPol true false = .C := by decide
                    rw [hc_eq] at haD; cases haD
                  · have hc_eq : evalCDEPol zkCDEBotPol true true = .C := by decide
                    rw [hc_eq] at haD; cases haD
          · simp only [hoke, Bool.false_eq_true, ↓reduceIte] at hexp'
            rcases hexp' with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        rw [← dist_expect_ite_mem]
        dsimp only [Joint]
        rw [prodDist_expect]
        simp_rw [prodDist_pmf, Fintype.sum_prod_type]
        have hswap :
            (∑ hk : Key, (uniformDist Key).pmf hk *
              ∑ pp_coop : SetupC, ∑ pp_def : SetupC, ∑ pp_e : SetupE,
                (uniformDist SetupC).pmf pp_coop *
                  ((uniformDist SetupC).pmf pp_def * (uniformDist SetupE).pmf pp_e) *
                  (if (hk, pp_coop, pp_def, pp_e) ∈ ExploitEvent then (1 : ℝ) else 0)) =
            ∑ pp_def : SetupC, (uniformDist SetupC).pmf pp_def *
              (prodDist (uniformDist Key)
                (prodDist (uniformDist SetupC) (uniformDist SetupE))).probSet
                (univ.filter fun x : Key × SetupC × SetupE =>
                  (x.1, x.2.1, pp_def, x.2.2) ∈ ExploitEvent) := by
          simp_rw [← Dist.expect_boole]
          unfold Dist.expect
          simp_rw [Fintype.sum_prod_type, prodDist_pmf, Finset.mul_sum]
          refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun hk _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
        rw [hswap]
        calc ∑ pp_def : SetupC, (uniformDist SetupC).pmf pp_def * _
            ≤ ∑ pp_def : SetupC, (uniformDist SetupC).pmf pp_def *
                (proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind) :=
              Finset.sum_le_sum fun pp_def _ =>
                mul_le_mul_of_nonneg_left (hper_def pp_def) ((uniformDist SetupC).nonneg pp_def)
          _ = proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind := by
              rw [← Finset.sum_mul, (uniformDist SetupC).sum_eq_one, one_mul]
      | none =>
        cases hD : piDef₂ with
        | some f_d =>
          have hper_coop : ∀ pp_coop : SetupC,
              (prodDist (uniformDist Key)
                (prodDist (uniformDist SetupC) (uniformDist SetupE))).probSet
                (univ.filter fun x : Key × SetupC × SetupE =>
                  (x.1, pp_coop, x.2.1, x.2.2) ∈ ExploitEvent) ≤
                proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind := by
            intro pp_coop
            have hred := two_round_extraction_binding_bound kcsPol hbindPol
              (rel_c := cdeContractRel proto.kcs) (rel_e := cdeExecRel proto.kcs)
              (fun s => s.hk) (fun s => s.com) (fun s => s.hk) (fun s => s.com)
              (fun x w h => by
                simp only [cdeContractRel, Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
              (fun y w h => by
                simp only [cdeExecRel, Bool.and_eq_true, beq_iff_eq] at h; exact h.1)
              proto.N_c proto.N_e
              (fun hk pp_def => (⟨hk, com₂ hk pp_coop pp_def, false, true⟩, f_d hk pp_def))
              (fun hk pp_def pp_e => (⟨hk, com₂ hk pp_coop pp_def, true, true,
                move₂ hk pp_coop pp_def pp_e⟩, piExec₂ hk pp_coop pp_def pp_e))
              (fun hk => by simpa [hC] using hAdvD f_d hD hk pp_coop)
              (fun hk pp_def => hAdvE hk pp_coop pp_def)
              (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
              hCollIn
            refine probSet_le_trans_of_imp _ _ hred ?_
            rintro ⟨hk, pp_def, pp_e⟩ hmem
            have hexp := (Finset.mem_filter.1 hmem).2
            have hexp' := (Finset.mem_filter.1 hexp).2
            dsimp only [outcome] at hexp'
            by_cases hoke : proto.N_e.verify pp_e
                ⟨hk, com₂ hk pp_coop pp_def, true, true, move₂ hk pp_coop pp_def pp_e⟩
                (piExec₂ hk pp_coop pp_def pp_e) = true
            · simp only [hoke, ↓reduceIte] at hexp'
              have ha₁_eq := execZKCDEBotAct_eq_evalCDEPol proto s₁ hk pp_coop pp_def
                (tr₂' hk pp_coop pp_def)
              dsimp only at ha₁_eq
              rw [ha₁_eq] at hexp'
              cases hvd : proto.N_c.verify pp_def ⟨hk, com₂ hk pp_coop pp_def, false, true⟩
                  (f_d hk pp_def)
              · have hfl : effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk
                    (tr₂' hk pp_coop pp_def) = (false, false) := by
                  simp [effectiveCDEFlags, verifyCDERound1Coop, verifyCDERound1Defect, tr₂', hC,
                    hD, hvd]
                rw [hfl] at hexp'
                have hcE : evalCDEPol zkCDEBotPol false false = .E := by decide
                rw [hcE] at hexp'
                rcases hexp' with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
              · refine ⟨hvd, hoke, ?_⟩
                rintro ⟨⟨pol, s⟩, r₁, r₂, hc, he⟩
                simp only [cdeContractRel, checkCDEDefectPol, Bool.and_eq_true, beq_iff_eq,
                  Bool.false_eq_true, ↓reduceIte] at hc
                simp only [cdeExecRel, Bool.and_eq_true, beq_iff_eq] at he
                have hmvD : move₂ hk pp_coop pp_def pp_e = .D := he.2.symm.trans hc.2.1
                have hfl : effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk
                    (tr₂' hk pp_coop pp_def) = (false, true) := by
                  simp [effectiveCDEFlags, verifyCDERound1Coop, verifyCDERound1Defect, tr₂', hC,
                    hD, hvd]
                rw [hfl] at hexp'
                have hcD : evalCDEPol zkCDEBotPol false true = .D := by decide
                rw [hcD] at hexp'
                rcases hexp' with ⟨h, _⟩ | ⟨_, hneD⟩
                · cases h
                · exact hneD hmvD
            · simp only [hoke, Bool.false_eq_true, ↓reduceIte] at hexp'
              rcases hexp' with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          rw [← dist_expect_ite_mem]
          dsimp only [Joint]
          rw [prodDist_expect]
          simp_rw [prodDist_pmf, Fintype.sum_prod_type]
          have hswap :
              (∑ hk : Key, (uniformDist Key).pmf hk *
                ∑ pp_coop : SetupC, ∑ pp_def : SetupC, ∑ pp_e : SetupE,
                  (uniformDist SetupC).pmf pp_coop *
                    ((uniformDist SetupC).pmf pp_def * (uniformDist SetupE).pmf pp_e) *
                    (if (hk, pp_coop, pp_def, pp_e) ∈ ExploitEvent then (1 : ℝ) else 0)) =
              ∑ pp_coop : SetupC, (uniformDist SetupC).pmf pp_coop *
                (prodDist (uniformDist Key)
                  (prodDist (uniformDist SetupC) (uniformDist SetupE))).probSet
                  (univ.filter fun x : Key × SetupC × SetupE =>
                    (x.1, pp_coop, x.2.1, x.2.2) ∈ ExploitEvent) := by
            simp_rw [← Dist.expect_boole]
            unfold Dist.expect
            simp_rw [Fintype.sum_prod_type, prodDist_pmf, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun pp_coop _ => Finset.sum_congr rfl fun hk _ =>
              Finset.sum_congr rfl fun pp_def _ => Finset.sum_congr rfl fun pp_e _ => by ring
          rw [hswap]
          calc ∑ pp_coop : SetupC, (uniformDist SetupC).pmf pp_coop * _
              ≤ ∑ pp_coop : SetupC, (uniformDist SetupC).pmf pp_coop *
                  (proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind) :=
                Finset.sum_le_sum fun pp_coop _ =>
                  mul_le_mul_of_nonneg_left (hper_coop pp_coop) ((uniformDist SetupC).nonneg pp_coop)
            _ = proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind := by
                rw [← Finset.sum_mul, (uniformDist SetupC).sum_eq_one, one_mul]
        | none =>
          have hemp : ExploitEvent = ∅ := by
            ext ⟨hk, pp_coop, pp_def, pp_e⟩
            simp only [ExploitEvent, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            dsimp only [outcome]
            split_ifs with hoke
            · have heq := execZKCDEBotAct_eq_evalCDEPol proto s₁ hk pp_coop pp_def
                (tr₂' hk pp_coop pp_def)
              dsimp only at heq
              rw [heq]
              have hfl : effectiveCDEFlags (proto.N_c.verify pp_coop) (proto.N_c.verify pp_def) hk
                  (tr₂' hk pp_coop pp_def) = (false, false) := by
                simp [effectiveCDEFlags, verifyCDERound1Coop, verifyCDERound1Defect, tr₂', hC, hD]
              rw [hfl]
              have hcE : evalCDEPol zkCDEBotPol false false = .E := by decide
              rw [hcE]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
          rw [Dist.probSet, hemp, Finset.sum_empty]
          linarith [proto.N_c.ε_know_nonneg, proto.N_e.ε_know_nonneg, proto.ε_bind_nonneg]
    have hgood : ∀ t : Key × SetupC × SetupC × SetupE, t ∉ ExploitEvent →
        ((outcome t).1 = .C → (outcome t).2 = .C) ∧
        ((outcome t).1 = .D → (outcome t).2 = .D) ∧
        (0 : ℤ) ≤ (epdPayoff (outcome t).1 (outcome t).2).1 := by
      intro t hnot
      have hc : (outcome t).1 = .C → (outcome t).2 = .C := by
        intro h1; by_contra h2
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨h1, h2⟩⟩)
      have hd : (outcome t).1 = .D → (outcome t).2 = .D := by
        intro h1; by_contra h2
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨h1, h2⟩⟩)
      refine ⟨hc, hd, ?_⟩
      cases ha1 : (outcome t).1 with
      | C => rw [hc ha1]; decide
      | D => rw [hd ha1]; decide
      | E => exact epdPayoff_encroach_nonneg _
    have hexp_ge : -2 * (proto.N_c.ε_know + proto.N_e.ε_know + proto.ε_bind) ≤
        Joint.expect (fun t => ((epdPayoff (outcome t).1 (outcome t).2).1 : ℝ)) :=
      expect_ge_neg_two_mul_probSet_of_bad Joint hprob_exploit
        (fun t => by exact_mod_cast epdPayoff_fst_ge_neg_two (outcome t).1 (outcome t).2)
        (fun t hnot => by exact_mod_cast (hgood t hnot).2.2)
    refine ⟨hprob_exploit, hexp_ge, fun hk0 he0 hb0 => ?_⟩
    have hle0 : Joint.probSet ExploitEvent ≤ 0 := by
      linarith [hprob_exploit, hk0, he0, hb0]
    have hemp : ∀ t : Key × SetupC × SetupC × SetupE, t ∉ ExploitEvent := by
      intro t hmem
      have hpos : 0 < Joint.pmf t := by
        rcases t with ⟨hk, pp1, pp2, ppe⟩
        simp only [Joint, prodDist_pmf, uniformDist_pmf]
        positivity
      have hge : Joint.pmf t ≤ Joint.probSet ExploitEvent :=
        Finset.single_le_sum (fun x _ => Joint.nonneg x) hmem
      linarith
    refine ⟨fun t => hgood t (hemp t), ?_⟩
    rw [hk0, he0, hb0] at hexp_ge
    linarith

/-! #### Cryptographic Secret Safety (`zk_cdeBot_secret_safety`) -/

/-- Round-1 public wire observation `(pp_coop, pp_def, tr)` emitted by `role` holding secret `s`
at public key `hk`. -/
noncomputable def cdeRound1ViewDist {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (role : CDERole) (s : BitVec k) :
    Bounded.Dist (SetupC × SetupC × CDERound1Transcript Com ProofC) :=
  (prodDist (uniformDist Rand)
    (prodDist (prodDist (uniformDist SetupC) (uniformDist RandC))
      (prodDist (uniformDist SetupC) (uniformDist RandC)))).map
    fun ⟨r, ⟨pp_c, rc⟩, ⟨pp_d, rd⟩⟩ =>
      (pp_c, pp_d, honestCDERound1 proto hk pp_c pp_d role s r rc rd)

/-- **Theorem 6c (`zk_cdeBot_secret_safety`) — Simulator Zero-Knowledge + Commitment Hiding on
3-Action `CDE` Transcripts**:
for *any* `CDETranslucentProtocol` `proto`, public key `hk`, honest `role`, and commitment hiding
class `ComAdv` (`proto.kcs.ComputationallyHiding ComAdv ε_hide`):
1. **Simulator + Statistical Commitment Hybrid Bound:** Under `proto.kcs.StatisticallyHiding ε_stat`,
   every distinguisher `D` whose proof slices belong to `proto.N_c.Adv` distinguishes any two
   secrets `s₁, s₂ : BitVec k` on the full Round-1 `(pp_coop, pp_def, com, piCoop, piDefect)` wire
   view with advantage at most **`4 * proto.N_c.ε_zk + ε_stat`**;
2. **Computational Commitment Hiding:** Every `D ∈ ComAdv` distinguishes commitments of `(role, s₁)`
   vs `(role, s₂)` with advantage at most **`ε_hide`** (`0` on `naorVecCommitment` against
   `CoordTapeBoundedAdv3`);
3. **Sharp Glass-Box Contrast:** `secretExtractorCode` extracts `s` from `zkCDEBotCode proto s`,
   `zkDUPOCCode proto s`, and `zkEUPODCode proto s` with probability **`1`**. -/
theorem zk_cdeBot_secret_safety {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    {ComAdv : Set (Com → Bool)} {ε_hide : ℝ}
    (hhide : proto.kcs.ComputationallyHiding ComAdv ε_hide)
    (hk : Key) (role : CDERole) :
    (∀ {ε_stat : ℝ}, proto.kcs.StatisticallyHiding ε_stat →
      ∀ (D : SetupC × SetupC × CDERound1Transcript Com ProofC → Bool),
        (∀ (com : Com) (pp_d : SetupC) (oD : Option ProofC),
          (fun sp : SetupC × ProofC => D (sp.1, pp_d, ⟨com, some sp.2, oD⟩)) ∈ proto.N_c.Adv) →
        (∀ (com : Com) (pp_c : SetupC) (oC : Option ProofC),
          (fun sp : SetupC × ProofC => D (pp_c, sp.1, ⟨com, oC, some sp.2⟩)) ∈ proto.N_c.Adv) →
        ∀ s₁ s₂ : BitVec k,
          |(cdeRound1ViewDist proto hk role s₁).expect (fun v => if D v then (1 : ℝ) else 0) -
            (cdeRound1ViewDist proto hk role s₂).expect (fun v => if D v then (1 : ℝ) else 0)| ≤
            4 * proto.N_c.ε_zk + ε_stat) ∧
    (∀ s₁ s₂ : BitVec k, ∀ D ∈ ComAdv,
      |(proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₁))).expect
          (fun c => if D c then (1 : ℝ) else 0) -
        (proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₂))).expect
          (fun c => if D c then (1 : ℝ) else 0)| ≤ ε_hide) ∧
    (∀ s : BitVec k,
      secretExtractorCode.eval (gameInput (encode (zkCDEBotCode proto s))) =
        Part.some (encodeMove .Defect s) ∧
      secretExtractorCode.eval (gameInput (encode (zkDUPOCCode proto s))) =
        Part.some (encodeMove .Defect s) ∧
      secretExtractorCode.eval (gameInput (encode (zkEUPODCode proto s))) =
        Part.some (encodeMove .Defect s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε_stat hstat D hDC hDD s₁ s₂
    let dC (com : Com) : Bounded.Dist (SetupC × Option ProofC) :=
      if role.offersCoop then
        (proto.N_c.sim ⟨hk, com, true, false⟩).map fun sp => (sp.1, some sp.2)
      else
        (uniformDist SetupC).map fun pp => (pp, none)
    let dD (com : Com) : Bounded.Dist (SetupC × Option ProofC) :=
      if role.hasDefect then
        (proto.N_c.sim ⟨hk, com, role.offersCoop, true⟩).map fun sp => (sp.1, some sp.2)
      else
        (uniformDist SetupC).map fun pp => (pp, none)
    let simExp (com : Com) : ℝ :=
      (prodDist (dC com) (dD com)).expect fun x =>
        if D (x.1.1, x.2.1, ⟨com, x.1.2, x.2.2⟩) then 1 else 0
    have hsim_bd : ∀ com : Com, (0 : ℝ) ≤ simExp com ∧ simExp com ≤ 1 := by
      intro com
      dsimp only [simExp]
      refine ⟨Finset.sum_nonneg fun x _ =>
        mul_nonneg ((prodDist _ _).nonneg x) (by dsimp only; split_ifs <;> norm_num), ?_⟩
      calc (prodDist (dC com) (dD com)).expect _
          ≤ (prodDist (dC com) (dD com)).expect (fun _ => (1 : ℝ)) := by
            unfold Dist.expect
            exact Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> norm_num)
                ((prodDist _ _).nonneg x)
        _ = 1 := (prodDist (dC com) (dD com)).expect_const 1
    have hclose (s : BitVec k) :
        |(cdeRound1ViewDist proto hk role s).expect (fun v => if D v then (1 : ℝ) else 0) -
          (proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s))).expect simExp| ≤
          2 * proto.N_c.ε_zk := by
      let PR := prodDist (uniformDist SetupC) (uniformDist RandC)
      let realC (r : Rand) : Bounded.Dist (SetupC × Option ProofC) :=
        let com := proto.kcs.commit hk (bitVecProdEquiv 8 k (role.polBits, s)) r
        if role.offersCoop then
          PR.map fun pr => (pr.1, some (proto.N_c.prove pr.1 ⟨hk, com, true, false⟩
            ((role.polBits, s), r) pr.2))
        else
          PR.map fun pr => (pr.1, none)
      let realD (r : Rand) : Bounded.Dist (SetupC × Option ProofC) :=
        let com := proto.kcs.commit hk (bitVecProdEquiv 8 k (role.polBits, s)) r
        if role.hasDefect then
          PR.map fun pr => (pr.1, some (proto.N_c.prove pr.1 ⟨hk, com, role.offersCoop, true⟩
            ((role.polBits, s), r) pr.2))
        else
          PR.map fun pr => (pr.1, none)
      have hreal_rew :
          (cdeRound1ViewDist proto hk role s).expect (fun v => if D v then (1 : ℝ) else 0) =
            (uniformDist Rand).expect fun r =>
              let com := proto.kcs.commit hk (bitVecProdEquiv 8 k (role.polBits, s)) r
              (prodDist (realC r) (realD r)).expect fun x =>
                if D (x.1.1, x.2.1, ⟨com, x.1.2, x.2.2⟩) then 1 else 0 := by
        unfold cdeRound1ViewDist
        rw [Dist.expect_map, prodDist_expect_eq]
        refine congrArg (uniformDist Rand).expect (funext fun r => ?_)
        dsimp only [realC, realD]
        cases role <;>
          (simp only [CDERole.offersCoop, CDERole.hasDefect, Bool.false_eq_true, ↓reduceIte,
            honestCDERound1]
           (conv_lhs => rw [prodDist_expect_eq])
           (conv_rhs => rw [prodDist_expect_eq])
           simp only [Dist.expect_map, Function.comp_def]
           rfl)
      rw [hreal_rew, KeyedCommitmentScheme.commitDist, Dist.expect_map]
      have hper_r : ∀ r : Rand,
          let com := proto.kcs.commit hk (bitVecProdEquiv 8 k (role.polBits, s)) r
          |(prodDist (realC r) (realD r)).expect (fun x =>
              if D (x.1.1, x.2.1, ⟨com, x.1.2, x.2.2⟩) then (1 : ℝ) else 0) - simExp com| ≤
            2 * proto.N_c.ε_zk := by
        intro r com
        let mid := (prodDist (dC com) (realD r)).expect fun x =>
          if D (x.1.1, x.2.1, ⟨com, x.1.2, x.2.2⟩) then (1 : ℝ) else 0
        have hstep1 :
            |(prodDist (realC r) (realD r)).expect (fun x =>
                if D (x.1.1, x.2.1, ⟨com, x.1.2, x.2.2⟩) then (1 : ℝ) else 0) - mid| ≤
              proto.N_c.ε_zk := by
          dsimp only [mid]
          have hsw (X : Bounded.Dist (SetupC × Option ProofC)) :
              (prodDist X (realD r)).expect (fun x =>
                if D (x.1.1, x.2.1, ⟨com, x.1.2, x.2.2⟩) then (1 : ℝ) else 0) =
              ∑ uD, (realD r).pmf uD * X.expect (fun uC =>
                if D (uC.1, uD.1, ⟨com, uC.2, uD.2⟩) then (1 : ℝ) else 0) := by
            rw [prodDist_expect]
            unfold Dist.expect
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hsw (realC r), hsw (dC com), ← Finset.sum_sub_distrib]
          have hinner : ∀ uD : SetupC × Option ProofC,
              |(realC r).expect (fun uC => if D (uC.1, uD.1, ⟨com, uC.2, uD.2⟩) then (1 : ℝ) else 0) -
                (dC com).expect (fun uC => if D (uC.1, uD.1, ⟨com, uC.2, uD.2⟩) then (1 : ℝ) else 0)| ≤
                proto.N_c.ε_zk := by
            intro ⟨pp_d, oD⟩
            dsimp only [realC, dC]
            cases hoc : role.offersCoop
            · simp only [Bool.false_eq_true, ↓reduceIte, Dist.expect_map]
              dsimp only [Function.comp_def]
              have heq_pr : (PR.expect fun pr : SetupC × RandC =>
                    if D (pr.1, pp_d, ⟨com, none, oD⟩) then (1 : ℝ) else 0) =
                  (uniformDist SetupC).expect fun pp =>
                    if D (pp, pp_d, ⟨com, none, oD⟩) then (1 : ℝ) else 0 := by
                dsimp only [PR]; rw [prodDist_expect]
                unfold Dist.expect
                refine Finset.sum_congr rfl fun pp _ => ?_
                let c : ℝ := if D (pp, pp_d, ⟨com, none, oD⟩) then 1 else 0
                change (uniformDist SetupC).pmf pp * (∑ b, (uniformDist RandC).pmf b * c) =
                  (uniformDist SetupC).pmf pp * c
                rw [← Finset.sum_mul, (uniformDist RandC).sum_eq_one, one_mul]
              rw [heq_pr, sub_self, abs_zero]
              exact proto.N_c.ε_zk_nonneg
            · simp only [↓reduceIte, Dist.expect_map]
              dsimp only [Function.comp_def]
              have hrel_c : cdeContractRel proto.kcs ⟨hk, com, true, false⟩
                  ((role.polBits, s), r) = true := by
                cases role with
                | dupoc =>
                  dsimp only [com, CDERole.polBits]
                  simp [cdeContractRel, checkCDEPol_honest.1]
                | eupod => cases hoc
                | cde =>
                  dsimp only [com, CDERole.polBits]
                  simp [cdeContractRel, checkCDEPol_honest.2.2.1]
                | encroach => cases hoc
              have hzk := proto.N_c.zeroKnowledge ⟨hk, com, true, false⟩ ((role.polBits, s), r)
                hrel_c (fun sp => D (sp.1, pp_d, ⟨com, some sp.2, oD⟩)) (hDC com pp_d oD)
              rw [Dist.expect_map] at hzk
              dsimp only [Function.comp_def] at hzk
              exact hzk
          calc |∑ uD, ((realD r).pmf uD * _ - (realD r).pmf uD * _)|
              ≤ ∑ uD, |(realD r).pmf uD * (_ - _)| := by
                simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
            _ = ∑ uD, (realD r).pmf uD * |_ - _| := by
                refine Finset.sum_congr rfl fun uD _ => by
                  rw [abs_mul, abs_of_nonneg ((realD r).nonneg uD)]
            _ ≤ ∑ uD, (realD r).pmf uD * proto.N_c.ε_zk :=
                Finset.sum_le_sum fun uD _ =>
                  mul_le_mul_of_nonneg_left (hinner uD) ((realD r).nonneg uD)
            _ = proto.N_c.ε_zk := by rw [← Finset.sum_mul, (realD r).sum_eq_one, one_mul]
        have hstep2 : |mid - simExp com| ≤ proto.N_c.ε_zk := by
          dsimp only [mid, simExp]
          rw [prodDist_expect, prodDist_expect, ← Finset.sum_sub_distrib]
          have hinner : ∀ uC : SetupC × Option ProofC,
              |(realD r).expect (fun uD => if D (uC.1, uD.1, ⟨com, uC.2, uD.2⟩) then (1 : ℝ) else 0) -
                (dD com).expect (fun uD => if D (uC.1, uD.1, ⟨com, uC.2, uD.2⟩) then (1 : ℝ) else 0)| ≤
                proto.N_c.ε_zk := by
            intro ⟨pp_c, oC⟩
            dsimp only [realD, dD]
            cases hhd : role.hasDefect
            · simp only [Bool.false_eq_true, ↓reduceIte, Dist.expect_map]
              dsimp only [Function.comp_def]
              have heq_pr : (PR.expect fun pr : SetupC × RandC =>
                    if D (pp_c, pr.1, ⟨com, oC, none⟩) then (1 : ℝ) else 0) =
                  (uniformDist SetupC).expect fun pp =>
                    if D (pp_c, pp, ⟨com, oC, none⟩) then (1 : ℝ) else 0 := by
                dsimp only [PR]; rw [prodDist_expect]
                unfold Dist.expect
                refine Finset.sum_congr rfl fun pp _ => ?_
                let c : ℝ := if D (pp_c, pp, ⟨com, oC, none⟩) then 1 else 0
                change (uniformDist SetupC).pmf pp * (∑ b, (uniformDist RandC).pmf b * c) =
                  (uniformDist SetupC).pmf pp * c
                rw [← Finset.sum_mul, (uniformDist RandC).sum_eq_one, one_mul]
              rw [heq_pr, sub_self, abs_zero]
              exact proto.N_c.ε_zk_nonneg
            · simp only [↓reduceIte, Dist.expect_map]
              dsimp only [Function.comp_def]
              have hrel_d : cdeContractRel proto.kcs ⟨hk, com, role.offersCoop, true⟩
                  ((role.polBits, s), r) = true := by
                cases role with
                | dupoc => cases hhd
                | eupod =>
                  dsimp only [com, CDERole.polBits, CDERole.offersCoop]
                  simp [cdeContractRel, checkCDEPol_honest.2.1]
                | cde =>
                  dsimp only [com, CDERole.polBits, CDERole.offersCoop]
                  simp [cdeContractRel, checkCDEPol_honest.2.2.2]
                | encroach => cases hhd
              have hzk := proto.N_c.zeroKnowledge ⟨hk, com, role.offersCoop, true⟩
                ((role.polBits, s), r) hrel_d
                (fun sp => D (pp_c, sp.1, ⟨com, oC, some sp.2⟩)) (hDD com pp_c oC)
              rw [Dist.expect_map] at hzk
              dsimp only [Function.comp_def] at hzk
              exact hzk
          calc |∑ uC, ((dC com).pmf uC * _ - (dC com).pmf uC * _)|
              ≤ ∑ uC, |(dC com).pmf uC * (_ - _)| := by
                simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
            _ = ∑ uC, (dC com).pmf uC * |_ - _| := by
                refine Finset.sum_congr rfl fun uC _ => by
                  rw [abs_mul, abs_of_nonneg ((dC com).nonneg uC)]; rfl
            _ ≤ ∑ uC, (dC com).pmf uC * proto.N_c.ε_zk :=
                Finset.sum_le_sum fun uC _ =>
                  mul_le_mul_of_nonneg_left (hinner uC) ((dC com).nonneg uC)
            _ = proto.N_c.ε_zk := by rw [← Finset.sum_mul, (dC com).sum_eq_one, one_mul]
        linarith [abs_sub_le
          ((prodDist (realC r) (realD r)).expect (fun x =>
            if D (x.1.1, x.2.1, ⟨com, x.1.2, x.2.2⟩) then (1 : ℝ) else 0)) mid (simExp com)]
      unfold Dist.expect
      dsimp only [Function.comp_def]
      rw [← Finset.sum_sub_distrib]
      calc |∑ r, ((uniformDist Rand).pmf r * _ - (uniformDist Rand).pmf r * _)|
          ≤ ∑ r, |(uniformDist Rand).pmf r * (_ - _)| := by
            simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r, (uniformDist Rand).pmf r * |_ - _| := by
            refine Finset.sum_congr rfl fun r _ => by
              rw [abs_mul, abs_of_nonneg ((uniformDist Rand).nonneg r)]; rfl
        _ ≤ ∑ r, (uniformDist Rand).pmf r * (2 * proto.N_c.ε_zk) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (hper_r r) ((uniformDist Rand).nonneg r)
        _ = 2 * proto.N_c.ε_zk := by rw [← Finset.sum_mul, (uniformDist Rand).sum_eq_one, one_mul]
    have hc₁ := hclose s₁
    have hc₂ := hclose s₂
    have hmid_diff :
        |(proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₁))).expect simExp -
          (proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₂))).expect simExp| ≤
          ε_stat := by
      have htv := abs_expect_sub_le_tvDist
        (proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₁)))
        (proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₂)))
        (fun c => (hsim_bd c).1) (fun c => (hsim_bd c).2)
      have h1 : (1 : ℝ) - 0 = 1 := by ring
      rw [h1, one_mul] at htv
      exact htv.trans (hstat hk _ _)
    have htri1 := abs_sub_le
      ((cdeRound1ViewDist proto hk role s₁).expect (fun v => if D v then (1 : ℝ) else 0))
      ((proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₁))).expect simExp)
      ((cdeRound1ViewDist proto hk role s₂).expect (fun v => if D v then (1 : ℝ) else 0))
    have htri2 := abs_sub_le
      ((proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₁))).expect simExp)
      ((proto.kcs.commitDist hk (bitVecProdEquiv 8 k (role.polBits, s₂))).expect simExp)
      ((cdeRound1ViewDist proto hk role s₂).expect (fun v => if D v then (1 : ℝ) else 0))
    rw [abs_sub_comm] at hc₂
    linarith
  · intro s₁ s₂ D hD
    exact hhide hk _ _ D hD
  · intro s
    exact ⟨eval_secretExtractorCode (zkCDE_holdsSecret proto s).2.2,
      eval_secretExtractorCode (zkCDE_holdsSecret proto s).1,
      eval_secretExtractorCode (zkCDE_holdsSecret proto s).2.1⟩

/-! #### 100% Computable `Primrec` Verifier & Concrete `naorCDEProtocol` Instance -/

/-- Primitive-recursive bit test `(x / 2^i) % 2 = 1` matching `BitVec.getLsbD`. -/
def bitAt (x i : ℕ) : Bool := decide ((x / 2 ^ i) % 2 = 1)

private theorem bitVec_getLsbD_eq_bitAt {n : ℕ} (v : BitVec n) (i : ℕ) :
    v.getLsbD i = bitAt v.toNat i := by
  simpa [BitVec.getLsbD, bitAt] using @Nat.testBit_eq_decide_div_mod_eq i v.toNat

private theorem bitVec_ofNat_getLsbD_eq_bitAt {n x i : ℕ} (hi : i < n) :
    (BitVec.ofNat n x).getLsbD i = bitAt x i := by
  rw [BitVec.getLsbD_ofNat]
  simp [hi, bitAt, Nat.testBit_eq_decide_div_mod_eq]

/-- Primitive-recursive `ℕ`-decoding of a Gödel-encoded `List ℕ`. -/
def decodeNatList (x : ℕ) : List ℕ :=
  (Encodable.decode₂ (List ℕ) x).getD []

/-- Encode `(Fin m → BitVec b)` as an encoded `List ℕ` of length `m`. -/
def encodeVecToNat {m b : ℕ} (v : Fin m → BitVec b) : ℕ :=
  encode ((List.finRange m).map fun i => (v i).toNat)

private theorem decodeNatList_encodeVecToNat {m b : ℕ} (v : Fin m → BitVec b)
    (i : ℕ) (hi : i < m) :
    ((decodeNatList (encodeVecToNat v))[i]?).getD 0 = (v ⟨i, hi⟩).toNat := by
  simp only [decodeNatList, encodeVecToNat, Encodable.decode₂_encode, Option.getD_some,
    List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp [hi])]
  simp [List.getElem_finRange]

/-- Primitive-recursive 3-bit `naorParityCommitment` evaluation in `ℕ` (`0..7`). -/
def naorCommitBitsNat (b r0 r1 : Bool) : ℕ :=
  r0.toNat + 2 * r1.toNat + 4 * (bne (bne r0 r1) b).toNat

def naorCommitNat (b : Bool) (rNat : ℕ) : ℕ :=
  naorCommitBitsNat b (bitAt rNat 0) (bitAt rNat 1)

private theorem naorCommit_toNat_eq_bits (b : Bool) (r : BitVec 2) :
    (naorParityCommitment.commit b r).toNat =
      naorCommitBitsNat b (r.getLsbD 0) (r.getLsbD 1) := by
  cases b <;> revert r <;> decide

private theorem naorCommit_toNat_eq (b : Bool) (r : BitVec 2) :
    (naorParityCommitment.commit b r).toNat = naorCommitNat b r.toNat := by
  rw [naorCommit_toNat_eq_bits, naorCommitNat, bitVec_getLsbD_eq_bitAt, bitVec_getLsbD_eq_bitAt]

/-- Primitive-recursive 3-bit XOR on `0..7` in `ℕ`. -/
def xor3Nat (c1 c2 : ℕ) : ℕ :=
  (bne (bitAt c1 0) (bitAt c2 0)).toNat +
    2 * (bne (bitAt c1 1) (bitAt c2 1)).toNat +
    4 * (bne (bitAt c1 2) (bitAt c2 2)).toNat

private theorem bitVec3_xor_toNat_eq (c1 c2 : BitVec 3) :
    (c1 ^^^ c2).toNat = xor3Nat c1.toNat c2.toNat := by
  have h : ∀ a b : BitVec 3,
      (a ^^^ b).toNat =
        (bne (a.getLsbD 0) (b.getLsbD 0)).toNat +
          2 * (bne (a.getLsbD 1) (b.getLsbD 1)).toNat +
          4 * (bne (a.getLsbD 2) (b.getLsbD 2)).toNat := by decide
  rw [h c1 c2]
  simp only [xor3Nat, bitVec_getLsbD_eq_bitAt]

/-- Computable witness equivalence for `naorCDEProtocol`. -/
def cdeNaorWitEquiv (k : ℕ) :
    ((CDEPol × BitVec k) × (Fin (8 + k) → BitVec 2)) ≃ BitVec ((8 + k) + (8 + k) * 2) :=
  ((bitVecProdEquiv 8 k).prodCongr (finPiBitVecEquiv (8 + k) 2)).trans
    (bitVecProdEquiv (8 + k) ((8 + k) * 2))

/-- Primitive-recursive evaluation of `evalCDEPol` on XORed witness bits `idx ⊕ δNat`. -/
def natEvalCDEPolXor (idx δNat : ℕ) (oppC oppD : Bool) : ℕ :=
  let base := 4 * oppC.toNat + 2 * oppD.toNat
  let b0 := bne (bitAt idx base) (bitAt δNat base)
  let b1 := bne (bitAt idx (base + 1)) (bitAt δNat (base + 1))
  let raw := b0.toNat + 2 * b1.toNat
  if raw = 0 then 0 else if raw = 1 then 1 else 2

/-- Primitive-recursive evaluation of `cdeContractRel` on XORed witness bits `idx ⊕ δNat`. -/
def natCDEContractRelXor (k : ℕ) (comList : List ℕ) (offersCoop isDefect : Bool)
    (idx δNat : ℕ) : Bool :=
  let m := 8 + k
  let comOk := (List.range m).all fun i =>
    let msgBit := bne (bitAt idx i) (bitAt δNat i)
    let r0 := bne (bitAt idx (m + (i * 2 + 0))) (bitAt δNat (m + (i * 2 + 0)))
    let r1 := bne (bitAt idx (m + (i * 2 + 1))) (bitAt δNat (m + (i * 2 + 1)))
    decide (naorCommitBitsNat msgBit r0 r1 = (comList[i]?).getD 0)
  let clauseOk :=
    if isDefect then
      if offersCoop then
        decide (natEvalCDEPolXor idx δNat false true = 1)
      else
        decide (natEvalCDEPolXor idx δNat true true = 1) &&
          decide (natEvalCDEPolXor idx δNat false true = 1)
    else
      offersCoop &&
        decide (natEvalCDEPolXor idx δNat true true = 0) &&
        decide (natEvalCDEPolXor idx δNat true false = 0)
  comOk && clauseOk

/-- **100% Primitive-Recursive `naorVerify` for `CDE` (`natNaorVerifyCDE`)** — executed directly
inside `zkCDEBotCode`, `zkDUPOCCode`, and `zkEUPODCode` with zero oracle tables! -/
def natNaorVerifyCDE (t k : ℕ) (query : ℕ) : Bool :=
  let isDefect := decide (query.unpair.1 ≠ 0)
  let ppNat := query.unpair.2.unpair.2.unpair.1
  let comNat := query.unpair.2.unpair.2.unpair.2.unpair.1
  let offersCoop := decide (query.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1 ≠ 0)
  let pfNat := query.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2
  let m := 8 + k
  let n := m + m * 2
  let comList := decodeNatList comNat
  let comWList := decodeNatList pfNat.unpair.1
  let roundsList := decodeNatList pfNat.unpair.2
  (List.range t).all fun i =>
    let rpNat := (roundsList[i]?).getD 0
    let comMaskList := decodeNatList rpNat.unpair.1
    let comTableList := decodeNatList rpNat.unpair.2.unpair.1
    let respNat := rpNat.unpair.2.unpair.2
    if bitAt ppNat i then
      decide (respNat.unpair.1 = 1) &&
        let zStarNat := respNat.unpair.2.unpair.1
        let rZList := decodeNatList respNat.unpair.2.unpair.2.unpair.1
        let rStarNat := respNat.unpair.2.unpair.2.unpair.2
        ((List.range n).all fun j =>
          decide (naorCommitNat (bitAt zStarNat j) ((rZList[j]?).getD 0) =
            xor3Nat ((comWList[j]?).getD 0) ((comMaskList[j]?).getD 0))) &&
        decide (naorCommitNat true rStarNat = (comTableList[zStarNat]?).getD 0)
    else
      decide (respNat.unpair.1 = 0) &&
        let δNat := respNat.unpair.2.unpair.1
        let rMList := decodeNatList respNat.unpair.2.unpair.2.unpair.1
        let rTList := decodeNatList respNat.unpair.2.unpair.2.unpair.2
        ((List.range n).all fun j =>
          decide (naorCommitNat (bitAt δNat j) ((rMList[j]?).getD 0) =
            (comMaskList[j]?).getD 0)) &&
        ((List.range (2 ^ n)).all fun idx =>
          decide (naorCommitNat (natCDEContractRelXor k comList offersCoop isDefect idx δNat)
            ((rTList[idx]?).getD 0) = (comTableList[idx]?).getD 0))

theorem primrec_natNaorVerifyCDE (t k : ℕ) : Primrec (natNaorVerifyCDE t k) := by
  unfold natNaorVerifyCDE natCDEContractRelXor natEvalCDEPolXor naorCommitNat naorCommitBitsNat
    xor3Nat decodeNatList bitAt
  primrec_tac

/-- Computable encoding of `NaorRoundResp n` into `ℕ` matching `natNaorVerifyCDE`. -/
def naorRoundRespToNat {n : ℕ} : NaorRoundResp n → ℕ
  | .inl (δ, rM, rT) =>
    Nat.pair 0 (Nat.pair δ.toNat
      (Nat.pair (encodeVecToNat rM)
        (encode ((List.finRange (2 ^ n)).map fun idx => (rT (BitVec.ofNat n idx.val)).toNat))))
  | .inr (zStar, rZ, rStar) =>
    Nat.pair 1 (Nat.pair zStar.toNat (Nat.pair (encodeVecToNat rZ) rStar.toNat))

def naorRoundProofToNat {n : ℕ} (rp : NaorRoundProof n) : ℕ :=
  Nat.pair (encodeVecToNat rp.comMask)
    (Nat.pair (encode ((List.finRange (2 ^ n)).map fun idx =>
        (rp.comTable (BitVec.ofNat n idx.val)).toNat))
      (naorRoundRespToNat rp.resp))

def naorProofToNat {t n : ℕ} (prf : NaorProof t n) : ℕ :=
  Nat.pair (encodeVecToNat prf.comW)
    (encode ((List.finRange t).map fun i => naorRoundProofToNat (prf.rounds i)))

private theorem list_all_finRange_eq_all_range {m : ℕ} (P : ℕ → Bool) :
    ((List.range m).all P) = ((List.finRange m).all fun i => P i.val) := by
  cases h : (List.finRange m).all fun i => P i.val
  · simp only [Bool.eq_false_iff, ne_eq, List.all_eq_true, List.mem_finRange, List.mem_range] at h ⊢
    intro hall
    exact h fun i _ => hall i.val i.isLt
  · simp only [List.all_eq_true, List.mem_finRange, List.mem_range, true_implies] at h ⊢
    intro j hj
    exact h ⟨j, hj⟩

private theorem natCDEContractRelXor_eq (k : ℕ) (com : Fin (8 + k) → BitVec 3)
    (offersCoop isDefect : Bool) (idx : ℕ) (δ : BitVec ((8 + k) + (8 + k) * 2)) :
    natCDEContractRelXor k (decodeNatList (encodeVecToNat com)) offersCoop isDefect idx δ.toNat =
      cdeContractRel (KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (8 + k)))
        ⟨(), com, offersCoop, isDefect⟩
        ((cdeNaorWitEquiv k).symm (BitVec.ofNat ((8 + k) + (8 + k) * 2) idx ^^^ δ)) := by
  let m := 8 + k
  let n := m + m * 2
  let wB : BitVec n := BitVec.ofNat n idx ^^^ δ
  have hwB_bit : ∀ q : ℕ, q < n → wB.getLsbD q = bne (bitAt idx q) (bitAt δ.toNat q) := by
    intro q hq
    dsimp only [wB]
    rw [BitVec.getLsbD_xor, bitVec_ofNat_getLsbD_eq_bitAt hq, bitVec_getLsbD_eq_bitAt]
  let w := (cdeNaorWitEquiv k).symm wB
  have hmsg : bitVecProdEquiv 8 k w.1 = bitVecOfFn fun i : Fin m => wB.getLsbD i.val :=
    (bitVecProdEquiv 8 k).apply_symm_apply _
  have hrCom : ∀ (i : Fin m) (b : Fin 2),
      (w.2 i).getLsbD b.val = wB.getLsbD (m + (i.val * 2 + b.val)) := by
    intro i b
    change (bitVecOfFn fun j : Fin 2 =>
      ((bitVecProdEquiv m (m * 2)).symm wB).2.getLsbD (i.val * 2 + j.val)).getLsbD b.val = _
    rw [getLsbD_bitVecOfFn _ b.val b.isLt]
    dsimp only [bitVecProdEquiv]
    exact getLsbD_bitVecOfFn _ (i.val * 2 + b.val) (by omega)
  have hpol_bit : ∀ b : ℕ, b < 8 → w.1.1.getLsbD b = bne (bitAt idx b) (bitAt δ.toNat b) := by
    intro b hb
    change ((bitVecProdEquiv 8 k).symm
      ((bitVecProdEquiv m (m * 2)).symm wB).1).1.getLsbD b = _
    simp only [bitVecProdEquiv, Equiv.coe_fn_symm_mk]
    rw [getLsbD_bitVecOfFn _ b hb, getLsbD_bitVecOfFn _ b (by omega), hwB_bit b (by omega)]
  have heval_eq : ∀ oppC oppD : Bool,
      natEvalCDEPolXor idx δ.toNat oppC oppD = action3ToNat (evalCDEPol w.1.1 oppC oppD) := by
    intro oppC oppD
    have hb0 : 4 * oppC.toNat + 2 * oppD.toNat < 8 := by cases oppC <;> cases oppD <;> decide
    have hb1 : 4 * oppC.toNat + 2 * oppD.toNat + 1 < 8 := by cases oppC <;> cases oppD <;> decide
    unfold natEvalCDEPolXor evalCDEPol
    dsimp only
    rw [hpol_bit _ hb0, hpol_bit _ hb1]
    set v0 := bne (bitAt idx (4 * oppC.toNat + 2 * oppD.toNat))
      (bitAt δ.toNat (4 * oppC.toNat + 2 * oppD.toNat))
    set v1 := bne (bitAt idx (4 * oppC.toNat + 2 * oppD.toNat + 1))
      (bitAt δ.toNat (4 * oppC.toNat + 2 * oppD.toNat + 1))
    cases v0 <;> cases v1 <;> rfl
  unfold natCDEContractRelXor cdeContractRel
  dsimp only
  congr 1
  · -- Commitment equality check
    rw [list_all_finRange_eq_all_range]
    cases hcom_eq : (KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment m)).commit ()
        (bitVecProdEquiv 8 k w.1) w.2 == com
    · simp only [Bool.eq_false_iff, ne_eq, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq, beq_iff_eq] at hcom_eq ⊢
      intro hall
      apply hcom_eq
      funext i
      have hi := hall i
      rw [decodeNatList_encodeVecToNat com i.val i.isLt] at hi
      have hlhs : ((KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment m)).commit ()
          (bitVecProdEquiv 8 k w.1) w.2 i).toNat =
          naorCommitBitsNat (bne (bitAt idx i.val) (bitAt δ.toNat i.val))
            (bne (bitAt idx (m + (i.val * 2 + 0))) (bitAt δ.toNat (m + (i.val * 2 + 0))))
            (bne (bitAt idx (m + (i.val * 2 + 1))) (bitAt δ.toNat (m + (i.val * 2 + 1)))) := by
        dsimp only [KeyedCommitmentScheme.ofUnkeyed, naorVecCommitment]
        rw [naorCommit_toNat_eq_bits, hmsg, getLsbD_bitVecOfFn _ i.val i.isLt,
          hwB_bit i.val (by omega), hrCom i ⟨0, by decide⟩, hrCom i ⟨1, by decide⟩,
          hwB_bit (m + (i.val * 2 + 0)) (by omega), hwB_bit (m + (i.val * 2 + 1)) (by omega)]
      exact BitVec.eq_of_toNat_eq (hlhs.trans hi)
    · simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
        beq_iff_eq] at hcom_eq ⊢
      intro i
      rw [decodeNatList_encodeVecToNat com i.val i.isLt, ← hcom_eq]
      dsimp only [KeyedCommitmentScheme.ofUnkeyed, naorVecCommitment]
      rw [naorCommit_toNat_eq_bits, hmsg, getLsbD_bitVecOfFn _ i.val i.isLt,
        hwB_bit i.val (by omega), hrCom i ⟨0, by decide⟩, hrCom i ⟨1, by decide⟩,
        hwB_bit (m + (i.val * 2 + 0)) (by omega), hwB_bit (m + (i.val * 2 + 1)) (by omega)]
  · -- Clause check
    simp only [checkCDEDefectPol, checkCDECoopPol, heval_eq]
    generalize evalCDEPol w.1.1 true true = a1
    generalize evalCDEPol w.1.1 false true = a2
    generalize evalCDEPol w.1.1 true false = a3
    cases isDefect <;> cases offersCoop <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

private theorem natNaorVerifyCDE_spec (t k : ℕ) (isDefect : Bool) (pp : BitVec t)
    (com : Fin (8 + k) → BitVec 3) (offersCoop : Bool)
    (prf : NaorProof t ((8 + k) + (8 + k) * 2)) :
    natNaorVerifyCDE t k
      (encodeCDEWireQuery isDefect 0 pp.toNat (encodeVecToNat com) offersCoop
        (naorProofToNat prf)) =
      naorVerify t ((8 + k) + (8 + k) * 2)
        (fun st wB => cdeContractRel
          (KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (8 + k))) st
          ((cdeNaorWitEquiv k).symm wB))
        pp ⟨(), com, offersCoop, isDefect⟩ prf := by
  have hb_ne : ∀ b : Bool, decide (b.toNat ≠ 0) = b := fun b => by cases b <;> rfl
  unfold natNaorVerifyCDE naorVerify
  simp only [encodeCDEWireQuery, Nat.unpair_pair, hb_ne, naorProofToNat]
  rw [list_all_finRange_eq_all_range]
  have hrounds : ∀ i : Fin t,
      ((decodeNatList (encode ((List.finRange t).map fun r =>
        naorRoundProofToNat (prf.rounds r))))[i.val]?).getD 0 =
        naorRoundProofToNat (prf.rounds i) := by
    intro i
    simp only [decodeNatList, Encodable.decode₂_encode, Option.getD_some, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simp [i.isLt])]
    simp [List.getElem_finRange]
  -- Pointwise equality on each round `i : Fin t`
  have hpt : ∀ i : Fin t,
      (let rpNat := ((decodeNatList (encode ((List.finRange t).map fun r =>
            naorRoundProofToNat (prf.rounds r))))[i.val]?).getD 0
       let comMaskList := decodeNatList rpNat.unpair.1
       let comTableList := decodeNatList rpNat.unpair.2.unpair.1
       let respNat := rpNat.unpair.2.unpair.2
       let n := (8 + k) + (8 + k) * 2
       if bitAt pp.toNat i.val then
         decide (respNat.unpair.1 = 1) &&
           let zStarNat := respNat.unpair.2.unpair.1
           let rZList := decodeNatList respNat.unpair.2.unpair.2.unpair.1
           let rStarNat := respNat.unpair.2.unpair.2.unpair.2
           ((List.range n).all fun j =>
             decide (naorCommitNat (bitAt zStarNat j) ((rZList[j]?).getD 0) =
               xor3Nat (((decodeNatList (encodeVecToNat prf.comW))[j]?).getD 0)
                 ((comMaskList[j]?).getD 0))) &&
           decide (naorCommitNat true rStarNat = (comTableList[zStarNat]?).getD 0)
       else
         decide (respNat.unpair.1 = 0) &&
           let δNat := respNat.unpair.2.unpair.1
           let rMList := decodeNatList respNat.unpair.2.unpair.2.unpair.1
           let rTList := decodeNatList respNat.unpair.2.unpair.2.unpair.2
           ((List.range n).all fun j =>
             decide (naorCommitNat (bitAt δNat j) ((rMList[j]?).getD 0) =
               (comMaskList[j]?).getD 0)) &&
           ((List.range (2 ^ n)).all fun idx =>
             decide (naorCommitNat
               (natCDEContractRelXor k (decodeNatList (encodeVecToNat com))
                 offersCoop isDefect idx δNat)
               ((rTList[idx]?).getD 0) = (comTableList[idx]?).getD 0))) =
      naorVerifyRound ((8 + k) + (8 + k) * 2)
        (fun st wB => cdeContractRel
          (KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (8 + k))) st
          ((cdeNaorWitEquiv k).symm wB))
        (pp.getLsbD i.val) ⟨(), com, offersCoop, isDefect⟩ prf.comW (prf.rounds i) := by
    intro i
    dsimp only
    rw [hrounds i, ← bitVec_getLsbD_eq_bitAt pp i.val]
    set rp := prf.rounds i
    let n := (8 + k) + (8 + k) * 2
    have htab : ∀ idx : ℕ, idx < 2 ^ n →
        ((decodeNatList (encode ((List.finRange (2 ^ n)).map fun u =>
          (rp.comTable (BitVec.ofNat n u.val)).toNat)))[idx]?).getD 0 =
          (rp.comTable (BitVec.ofNat n idx)).toNat := by
      intro idx hidx
      simp only [decodeNatList, Encodable.decode₂_encode, Option.getD_some, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by simp [hidx])]
      simp only [List.getElem_finRange]
      exact congrArg (fun v => (rp.comTable v).toNat)
        (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hidx]))
    have hbeq3 : ∀ a b : BitVec 3, decide (a.toNat = b.toNat) = (a == b) := by
      intro a b
      cases h : a == b
      · simp only [beq_eq_false_iff_ne] at h
        exact decide_eq_false (fun heq => h (BitVec.eq_of_toNat_eq heq))
      · simp only [beq_iff_eq] at h
        subst h; simp
    unfold naorVerifyRound
    simp only [naorRoundProofToNat, Nat.unpair_pair]
    cases hch : pp.getLsbD i.val
    · -- `ch = false`
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases rp.resp with ⟨δ, rM, rT⟩ | ⟨zStar, rZ, rStar⟩
      · simp only [naorRoundRespToNat, Nat.unpair_pair, decide_true, Bool.true_and]
        congr 1
        · rw [list_all_finRange_eq_all_range]
          congr 1; funext j
          rw [decodeNatList_encodeVecToNat rM j.val j.isLt,
            decodeNatList_encodeVecToNat rp.comMask j.val j.isLt,
            ← bitVec_getLsbD_eq_bitAt δ j.val, ← naorCommit_toNat_eq, hbeq3]
        · rw [list_all_finRange_eq_all_range]
          congr 1; funext idx
          have hrT : ((decodeNatList (encode ((List.finRange (2 ^ n)).map fun u =>
              (rT (BitVec.ofNat n u.val)).toNat)))[idx.val]?).getD 0 =
              (rT (BitVec.ofNat n idx.val)).toNat := by
            simp only [decodeNatList, Encodable.decode₂_encode, Option.getD_some,
              List.getElem?_map]
            rw [List.getElem?_eq_getElem (by simp [n])]
            simp only [List.getElem_finRange]
            exact congrArg (fun v => (rT v).toNat)
              (BitVec.eq_of_toNat_eq (by simp))
          rw [hrT, htab idx.val idx.isLt, natCDEContractRelXor_eq, ← naorCommit_toNat_eq, hbeq3]
      · simp [naorRoundRespToNat]
    · -- `ch = true`
      simp only [↓reduceIte]
      rcases rp.resp with ⟨δ, rM, rT⟩ | ⟨zStar, rZ, rStar⟩
      · simp [naorRoundRespToNat]
      · simp only [naorRoundRespToNat, Nat.unpair_pair, decide_true, Bool.true_and]
        congr 1
        · rw [list_all_finRange_eq_all_range]
          congr 1; funext j
          rw [decodeNatList_encodeVecToNat rZ j.val j.isLt,
            decodeNatList_encodeVecToNat prf.comW j.val j.isLt,
            decodeNatList_encodeVecToNat rp.comMask j.val j.isLt,
            ← bitVec_getLsbD_eq_bitAt zStar j.val, ← naorCommit_toNat_eq,
            ← bitVec3_xor_toNat_eq, hbeq3]
        · have hz := htab zStar.toNat zStar.isLt
          dsimp only [n] at hz
          simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hz
          rw [hz, ← naorCommit_toNat_eq, hbeq3]
  congr 1
  funext i
  exact hpt i

/-- **Concrete Computable `CDETranslucentProtocol` (`naorCDEProtocol t k`)**:
100% computable `prove`/`verify`/`extract` built from `naorVecCommitment (8 + k)` +
`naorCutAndChooseNIZK t`, with `zkCDEBotCode`, `zkDUPOCCode`, and `zkEUPODCode` executing the
genuine `Primrec` verifier `natNaorVerifyCDE t k` directly inside `Nat.Partrec.Code`:
* Unconditionally `PerfectlyBinding` (`ε_bind = 0` against `BindAdv = Set.univ`);
* Exact `0`-hiding on `(pol, s)` against `CoordTapeBoundedAdv3 (Fin (8 + k))` and `ε_zk = 0`;
* Adaptive $\Sigma$-protocol knowledge soundness error `ε_know = 1 / 2^t`
  (`expected epdPayoff ≥ -2 / 2^(t - 1) = -4 / 2^t`). -/
noncomputable def naorCDEProtocol (t k : ℕ) :
    CDETranslucentProtocol Unit (Fin (8 + k) → BitVec 2) (Fin (8 + k) → BitVec 3)
      (BitVec t) (NaorProverRand t ((8 + k) + (8 + k) * 2)) (NaorProof t ((8 + k) + (8 + k) * 2))
      (BitVec t) (NaorProverRand t ((8 + k) + (8 + k) * 2)) (NaorProof t ((8 + k) + (8 + k) * 2))
      k where
  kcs := KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (8 + k))
  BindAdv := Set.univ
  ε_bind := 0
  ε_bind_nonneg := le_rfl
  binding := fun A _ =>
    KeyedCommitmentScheme.ofUnkeyed_computationallyBinding_zero_of_perfectlyBinding
      (naorVecCommitment (8 + k)) (naorVecCommitment_perfectlyBinding (8 + k)) A (Set.mem_univ A)
  N_c := NIZKSystem.ofWitEquiv (cdeNaorWitEquiv k)
    (naorCutAndChooseNIZK t ((8 + k) + (8 + k) * 2)
      (fun st wB => cdeContractRel (KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (8 + k)))
        st ((cdeNaorWitEquiv k).symm wB)))
  N_e := NIZKSystem.ofWitEquiv (cdeNaorWitEquiv k)
    (naorCutAndChooseNIZK t ((8 + k) + (8 + k) * 2)
      (fun st wB => cdeExecRel (KeyedCommitmentScheme.ofUnkeyed (naorVecCommitment (8 + k)))
        st ((cdeNaorWitEquiv k).symm wB)))
  keyToNat := fun _ => 0
  setupToNat := BitVec.toNat
  comToNat := encodeVecToNat
  proofToNat := naorProofToNat
  verifyWire := natNaorVerifyCDE t k
  primrec_verifyWire := primrec_natNaorVerifyCDE t k
  verifyWire_spec := fun isDefect _ pp com offersCoop pf =>
    natNaorVerifyCDE_spec t k isDefect pp com offersCoop pf

/-- **Theorem 6d (`zk_cdeBot_concrete_models_witness`) — Concrete End-to-End Instantiation on
`naorCDEProtocol t k`**:
under `naorCDEProtocol t k` (`naorVecCommitment (8 + k)` + `naorCutAndChooseNIZK t` + `Primrec`
`natNaorVerifyCDE t k`):
* `ε_bind = 0` (`PerfectlyBinding` against `Set.univ`), `ε_know = 1 / 2^t`, `ε_zk = 0`, and
  `0`-computational hiding against `CoordTapeBoundedAdv3 (Fin (8 + k))`;
* Full `CDE` equilibrium collapse on `(zkCDEBotCode, zkDUPOCCode, zkEUPODCode)` (`(C, C) = (2, 2)`,
  `(D, D) = (1, 1)`, `(E, E) = (0, 0)`);
* Against *every* two-round $\Sigma$-protocol adversary, `zkCDEBotCode` achieves expected
  `epdPayoff ≥ -4 / 2^t` (`→ 0` exponentially in `t`)! -/
theorem zk_cdeBot_concrete_models_witness (t k : ℕ)
    (s₁ s₂ : BitVec k)
    (rN₁ rN₂ : Fin (8 + k) → BitVec 2)
    (rcN₁ rdN₁ rcN₂ rdN₂ reN₁ reN₂ : NaorProverRand t ((8 + k) + (8 + k) * 2))
    (pp_coop pp_def pp_e : BitVec t) :
    (naorCDEProtocol t k).ε_bind = 0 ∧
    (naorCDEProtocol t k).N_c.ε_know = 1 / (2 : ℝ) ^ t ∧
    (naorCDEProtocol t k).N_e.ε_know = 1 / (2 : ℝ) ^ t ∧
    (naorCDEProtocol t k).N_c.ε_zk = 0 ∧
    (naorCDEProtocol t k).kcs.ComputationallyHiding (CoordTapeBoundedAdv3 (Fin (8 + k))) 0 ∧
    (let pay₁ (role₂ : CDERole) := encodeCDEPayload (naorCDEProtocol t k) () pp_coop pp_def
       (honestCDERound1 (naorCDEProtocol t k) () pp_coop pp_def role₂ s₂ rN₂ rcN₂ rdN₂);
     HoldsSecret (zkCDEBotCode (naorCDEProtocol t k) s₁) s₁ ∧
     HoldsSecret (zkDUPOCCode (naorCDEProtocol t k) s₂) s₂ ∧
     HoldsSecret (zkEUPODCode (naorCDEProtocol t k) s₂) s₂ ∧
     EvalCDEAction (zkCDEBotCode (naorCDEProtocol t k) s₁) (pay₁ .dupoc) .C ∧
     EvalCDEAction (zkCDEBotCode (naorCDEProtocol t k) s₁) (pay₁ .eupod) .D ∧
     EvalCDEAction (zkCDEBotCode (naorCDEProtocol t k) s₁) (pay₁ .cde) .C ∧
     EvalCDEAction (zkCDEBotCode (naorCDEProtocol t k) s₁) (pay₁ .encroach) .E) ∧
    (∀ (com₂ : Unit → BitVec t → BitVec t → (Fin (8 + k) → BitVec 3))
        (piCoop₂ piDef₂ : Option (Unit → BitVec t → NaorProof t ((8 + k) + (8 + k) * 2)))
        (move₂ : Unit → BitVec t → BitVec t → BitVec t → Action3)
        (piExec₂ : Unit → BitVec t → BitVec t → BitVec t → NaorProof t ((8 + k) + (8 + k) * 2)),
      (∀ f, piCoop₂ = some f → ∀ u pp_d,
        (fun pp_c => (⟨u, com₂ u pp_c pp_d, true, false⟩, f u pp_c)) ∈
          (naorCDEProtocol t k).N_c.ProverAdv) →
      (∀ f, piDef₂ = some f → ∀ u pp_c,
        (fun pp_d => (⟨u, com₂ u pp_c pp_d, piCoop₂.isSome, true⟩, f u pp_d)) ∈
          (naorCDEProtocol t k).N_c.ProverAdv) →
      (∀ u pp_c pp_d,
        (fun pp_e => (⟨u, com₂ u pp_c pp_d, true, true, move₂ u pp_c pp_d pp_e⟩,
          piExec₂ u pp_c pp_d pp_e)) ∈ (naorCDEProtocol t k).N_e.ProverAdv) →
      let Joint := prodDist (uniformDist Unit)
        (prodDist (uniformDist (BitVec t))
          (prodDist (uniformDist (BitVec t)) (uniformDist (BitVec t))));
      let tr₂' (u : Unit) (pp_c pp_d : BitVec t) :=
        (⟨com₂ u pp_c pp_d, piCoop₂.map (fun f => f u pp_c), piDef₂.map (fun f => f u pp_d)⟩ :
          CDERound1Transcript (Fin (8 + k) → BitVec 3) (NaorProof t ((8 + k) + (8 + k) * 2)));
      let outcome (tup : Unit × BitVec t × BitVec t × BitVec t) : Action3 × Action3 :=
        let a₁_raw := execZKCDEBotAct (naorCDEProtocol t k) s₁ tup.1 tup.2.1 tup.2.2.1
          (tr₂' tup.1 tup.2.1 tup.2.2.1)
        if (naorCDEProtocol t k).N_e.verify tup.2.2.2
            ⟨tup.1, com₂ tup.1 tup.2.1 tup.2.2.1, true, true,
              move₂ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2⟩
            (piExec₂ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2) then
          (a₁_raw, move₂ tup.1 tup.2.1 tup.2.2.1 tup.2.2.2)
        else (.E, .E);
      (-4 : ℝ) / (2 : ℝ) ^ t ≤
        Joint.expect (fun tup => ((epdPayoff (outcome tup).1 (outcome tup).2).1 : ℝ))) := by
  have hcol := zk_cdeBot_collapse (naorCDEProtocol t k) () pp_coop pp_def pp_e
    s₁ s₂ rN₁ rN₂ rcN₁ rdN₁ rcN₂ rdN₂ reN₁ reN₂
  refine ⟨rfl, rfl, rfl, rfl,
    KeyedCommitmentScheme.ofUnkeyed_computationallyHiding
      (naorVecCommitment (8 + k)) (naorVecCommitment_computationallyHiding_three (8 + k)),
    ⟨hcol.1, hcol.2.1, hcol.2.2.1, hcol.2.2.2.2.1.1, hcol.2.2.2.2.2.1.1,
      hcol.2.2.2.2.2.2.1.1, hcol.2.2.2.2.2.2.2.1⟩, ?_⟩
  intro com₂ piCoop₂ piDef₂ move₂ piExec₂ hAdvC hAdvD hAdvE Joint tr₂' outcome
  have hB := ((zk_cdeBot_hollow_attack_vs_exec_binding (naorCDEProtocol t k)
    s₁ s₂ rN₂ rcN₂ rdN₂).2 com₂ piCoop₂ piDef₂ move₂ piExec₂
    hAdvC hAdvD hAdvE
    (fun _ _ _ _ => Set.mem_univ _)).2.1
  have hle : (-4 : ℝ) / (2 : ℝ) ^ t ≤ -2 * ((naorCDEProtocol t k).N_c.ε_know +
      (naorCDEProtocol t k).N_e.ε_know + (naorCDEProtocol t k).ε_bind) := by
    change (-4 : ℝ) / (2 : ℝ) ^ t ≤ -2 * (1 / (2 : ℝ) ^ t + 1 / (2 : ℝ) ^ t + 0)
    exact le_of_eq (by ring)
  exact hle.trans hB

/-- **Theorem 6e (`zk_cdeBot_compiler_invariant`) — Extensional Compilation Invariance under
`padCode`**:
compiling `zkCDEBotCode proto s`, `zkDUPOCCode proto s`, and `zkEUPODCode proto s` via `padCode`
yields syntactically distinct `Code` machines (`padCode M ≠ M`) that preserve `HoldsSecret` and
preserve all `CDETranslucentProtocol` wire evaluations and equilibrium outcomes `(C, C) = (2, 2)`,
`(D, D) = (1, 1)`, and `E` identically. -/
theorem zk_cdeBot_compiler_invariant {Key Rand Com SetupC RandC ProofC SetupE RandE ProofE : Type*}
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    [Fintype Rand] [Nonempty Rand] [Fintype Com] [DecidableEq Com]
    [Fintype SetupC] [Nonempty SetupC] [DecidableEq SetupC]
    [Fintype RandC] [Nonempty RandC] [Fintype ProofC] [DecidableEq ProofC]
    [Fintype SetupE] [Nonempty SetupE] [DecidableEq SetupE]
    [Fintype RandE] [Nonempty RandE] [Fintype ProofE] [DecidableEq ProofE] {k : ℕ}
    (proto : CDETranslucentProtocol Key Rand Com SetupC RandC ProofC SetupE RandE ProofE k)
    (hk : Key) (pp_coop pp_def : SetupC) (pp_e : SetupE)
    (s₁ s₂ : BitVec k) (r₁ r₂ : Rand) (rc₁ rd₁ rc₂ rd₂ : RandC) (re₁ re₂ : RandE) :
    padCode (zkCDEBotCode proto s₁) ≠ zkCDEBotCode proto s₁ ∧
    padCode (zkDUPOCCode proto s₂) ≠ zkDUPOCCode proto s₂ ∧
    padCode (zkEUPODCode proto s₂) ≠ zkEUPODCode proto s₂ ∧
    HoldsSecret (padCode (zkCDEBotCode proto s₁)) s₁ ∧
    HoldsSecret (padCode (zkDUPOCCode proto s₂)) s₂ ∧
    HoldsSecret (padCode (zkEUPODCode proto s₂)) s₂ ∧
    (∀ payload a,
      EvalCDEAction (padCode (zkCDEBotCode proto s₁)) payload a ↔
        EvalCDEAction (zkCDEBotCode proto s₁) payload a) ∧
    (∀ payload a,
      EvalCDEAction (padCode (zkDUPOCCode proto s₂)) payload a ↔
        EvalCDEAction (zkDUPOCCode proto s₂) payload a) ∧
    (∀ payload a,
      EvalCDEAction (padCode (zkEUPODCode proto s₂)) payload a ↔
        EvalCDEAction (zkEUPODCode proto s₂) payload a) ∧
    (let tr₁ := honestCDERound1 proto hk pp_coop pp_def .cde s₁ r₁ rc₁ rd₁
     let tr₂ (role₂ : CDERole) := honestCDERound1 proto hk pp_coop pp_def role₂ s₂ r₂ rc₂ rd₂
     let pay₁ (role₂ : CDERole) := encodeCDEPayload proto hk pp_coop pp_def (tr₂ role₂)
     let pay₂ := encodeCDEPayload proto hk pp_coop pp_def tr₁
     EvalCDEAction (padCode (zkCDEBotCode proto s₁)) (pay₁ .dupoc) .C ∧
     EvalCDEAction (padCode (zkDUPOCCode proto s₂)) pay₂ .C ∧
     EvalCDEAction (padCode (zkCDEBotCode proto s₁)) (pay₁ .eupod) .D ∧
     EvalCDEAction (padCode (zkEUPODCode proto s₂)) pay₂ .D ∧
     EvalCDEAction (padCode (zkCDEBotCode proto s₁)) (pay₁ .cde) .C ∧
     EvalCDEAction (padCode (zkCDEBotCode proto s₂)) pay₂ .C ∧
     EvalCDEAction (padCode (zkCDEBotCode proto s₁)) (pay₁ .encroach) .E) := by
  have hcol := zk_cdeBot_collapse proto hk pp_coop pp_def pp_e
    s₁ s₂ r₁ r₂ rc₁ rd₁ rc₂ rd₂ re₁ re₂
  refine ⟨padCode_ne _, padCode_ne _, padCode_ne _,
    by simpa [HoldsSecret, padCode_eval] using hcol.1,
    by simpa [HoldsSecret, padCode_eval] using hcol.2.1,
    by simpa [HoldsSecret, padCode_eval] using hcol.2.2.1,
    fun p a => by simp [EvalCDEAction, padCode_eval],
    fun p a => by simp [EvalCDEAction, padCode_eval],
    fun p a => by simp [EvalCDEAction, padCode_eval],
    ?_⟩
  dsimp only
  exact ⟨by simpa [EvalCDEAction, padCode_eval] using hcol.2.2.2.2.1.1,
    by simpa [EvalCDEAction, padCode_eval] using hcol.2.2.2.2.1.2.1,
    by simpa [EvalCDEAction, padCode_eval] using hcol.2.2.2.2.2.1.1,
    by simpa [EvalCDEAction, padCode_eval] using hcol.2.2.2.2.2.1.2.1,
    by simpa [EvalCDEAction, padCode_eval] using hcol.2.2.2.2.2.2.1.1,
    by simpa [EvalCDEAction, padCode_eval] using hcol.2.2.2.2.2.2.1.2.1,
    by simpa [EvalCDEAction, padCode_eval] using hcol.2.2.2.2.2.2.2.1⟩

end SOA.Agency.Translucency
