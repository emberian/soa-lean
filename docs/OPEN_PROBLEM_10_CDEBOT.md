# Unconditional Resolution of Critch–Dennis–Russell Open Problem 10 (`CDEBot`) in First-Order Peano Arithmetic

*Machine-checked in Lean 4 (`v4.36.0`) over `FormalizedFormalLogic/Foundation` — `0 sorry`, `0` custom axioms, `100%` computable agents*

---

## Executive Summary & Headline Lean 4 Certificate

**Open Problem 10** of Critch, Dennis, and Russell (*Cooperative and Uncooperative Institution Designs: Surprises and Problems in Open-Source Game Theory*, `arXiv:2208.07006`, §6.2, pp. 25–26) asks for a resource-bounded proof-search agent **`CDEBot`** in the 3-action Extended Prisoner's Dilemma with Encroachment ($\mathcal{A} = \{C, D, E\}$) that achieves **mutual cooperation $(C, C)$ with `DUPOC(k)`** and **mutual defection $(D, D)$ with `EUPOD(k)`** for all sufficiently large proof-length budgets $k$.

This repository provides a **complete, unconditional, kernel-checked Lean 4 resolution** of Open Problem 10 directly over **standard first-order Peano Arithmetic** (`FFL.FirstOrder.Arithmetic.𝗣𝗔` from [`FormalizedFormalLogic/Foundation`](https://github.com/FormalizedFormalLogic/Foundation) `v4.36.0`), with **`0 sorry`**, **`0` custom axioms** (depending solely on Lean's standard `[propext, Classical.choice, Quot.sound]`), and **`100%` computable decision procedures** (`Prog3`, `runProg3`, `proofSearchPA`, `proofSearchISigma1`)—and lifts the entire theorem suite via a self-verifying Kleene `Nat.Partrec.Code.fixed_point₂` compiler (`prog3ToCode` in [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean)) to **arbitrary Turing-complete partial recursive programs** (`Nat.Partrec.Code`).

Critch, Dennis, and Russell state `CDEBot` informally by targeting the *joint outcomes* $(C, C)$ and $(D, D)$ (§6.2, p. 25), whereas their benchmark opponents `DUPOC(k)` and `EUPOD(k)` search for proofs about the *opponent's action* alone. We formalize and unconditionally verify **both** designs in [`SOA/Agency/OpenSource/OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean) (alongside single-search self-play benchmarks `dupocPA_self_outcome`, `eupodPA_self_outcome`, and `cupodPA_self_outcome` formalizing Critch–Dennis–Russell Theorems 3.4 & 3.7):

```lean
-- From SOA/Agency/OpenSource/OpenProblem10.lean

/-- For all large `k`, the outcome-targeting stratified `CDEBot` reaches `(C, C)` with `DUPOC(k)`,
`(D, D)` with `EUPOD(k)`, and `(C, C)` with itself, and is unexploitable against every `Prog3`. -/
theorem outcomeCDEPA_open_problem_10 :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      outcomePA (outcomeCDEPA k) (dupocPA k) = (.C, .C) ∧
      outcomePA (outcomeCDEPA k) (eupodPA k) = (.D, .D) ∧
      outcomePA (outcomeCDEPA k) (outcomeCDEPA k) = (.C, .C) ∧
      (∀ opp : Prog3,
        (runProg3 (outcomeCDEPA k) opp = .C → runProg3 opp (outcomeCDEPA k) = .C) ∧
        (runProg3 (outcomeCDEPA k) opp = .D → runProg3 opp (outcomeCDEPA k) = .D) ∧
        0 ≤ (epdPayoff (runProg3 (outcomeCDEPA k) opp)
          (runProg3 opp (outcomeCDEPA k))).1)

/-- For all large `k`, the opponent-move-targeting stratified `CDEBot` reaches `(C, C)` with
`DUPOC(k)`, `(D, D)` with `EUPOD(k)`, and `(C, C)` with itself, and is unexploitable against every
`Prog3`. -/
theorem stratifiedCDEPA_open_problem_10 :
    ∃ k_hat : ℕ, ∀ k ≥ k_hat,
      outcomePA (stratifiedCDEPA k) (dupocPA k) = (.C, .C) ∧
      outcomePA (stratifiedCDEPA k) (eupodPA k) = (.D, .D) ∧
      outcomePA (stratifiedCDEPA k) (stratifiedCDEPA k) = (.C, .C) ∧
      (∀ opp : Prog3,
        (runProg3 (stratifiedCDEPA k) opp = .C → runProg3 opp (stratifiedCDEPA k) = .C) ∧
        (runProg3 (stratifiedCDEPA k) opp = .D → runProg3 opp (stratifiedCDEPA k) = .D) ∧
        0 ≤ (epdPayoff (runProg3 (stratifiedCDEPA k) opp)
          (runProg3 opp (stratifiedCDEPA k))).1)
```

Every program above is a finite syntax tree of `Prog3`, and its action against any opponent `q : Prog3` reduces **by `rfl`** ([`CDEBotPA.lean`](../SOA/Agency/OpenSource/CDEBotPA.lean)) to explicit bounded proof searches:

```lean
theorem runProg3_dupocPA (k : ℕ) (q : Prog3) :
    runProg3 (dupocPA k) q =
      if proofSearchPA k (playsSent q (dupocPA k) .C) = true then .C else .D := rfl

theorem runProg3_eupodPA (k : ℕ) (q : Prog3) :
    runProg3 (eupodPA k) q =
      if proofSearchPA k (playsSent q (eupodPA k) .D) = true then .D else .E := rfl

theorem runProg3_outcomeCDEPA (k : ℕ) (q : Prog3) :
    runProg3 (outcomeCDEPA k) q =
      if proofSearchISigma1 k
          (playsSent (outcomeCDEPA k) q .C ⋏ playsSent q (outcomeCDEPA k) .C) = true then .C
      else if proofSearchPA k
          (playsSent (outcomeCDEPA k) q .D ⋏ playsSent q (outcomeCDEPA k) .D) = true then .D
      else .E := rfl

theorem runProg3_stratifiedCDEPA (k : ℕ) (q : Prog3) :
    runProg3 (stratifiedCDEPA k) q =
      if proofSearchISigma1 k (playsSent q (stratifiedCDEPA k) .C) = true then .C
      else if proofSearchPA k (playsSent q (stratifiedCDEPA k) .D) = true then .D else .E := rfl
```

Beyond this headline unconditional resolution over `𝗣𝗔`, our development delivers a **complete five-part mathematical and mechanized synthesis** of Open Problem 10 across modal logic, bounded arithmetic, partial-recursive computability, and computable zero-knowledge cryptography:

1. **Single-Modal Impossibility & Equal-Budget Consistency Wall (§2):** In unbounded single-modal Gödel–Löb logic $\mathsf{GL}$, *no* purely modal `D`-guard agent can coordinate on $(C, C)$ with `DUPOC` and $(D, D)$ with `EUPOD` (`gl_orthonormal_obstruction`, `gl_single_modal_cdeBot_impossibility_of_modD`, `gl_naive_cdeBot_stalls_vs_eupod` in [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean); `pa_single_modal_cdeBot_impossibility` in [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean)). Quantitatively at equal budget $k$, if `naiveCDEPA k` uses `proofSearchPA` at budget $k$ in both branches, achieving $(D, D)$ with `eupodPA k` forces `𝗣𝗔` to prove its own length-$k$ consistency in length $k + \mathrm{poly}(\log_2 k)$ (`naiveCDEPA_reduces_to_conPA`, `naiveCDEPA_stalls_without_short_conPA` in [`OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean); `SizedSystem.naive_con`, `naive_cdeBot_stalls_if_no_short_con`, `concreteDAG_naive_cdeBot_stalls` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)).
2. **Unconditional Resolution Over `𝗣𝗔` via Reflexive Subtheory Filtering & Bimodal Carlson–Smoryński Logic $\mathsf{CS}_2$ (§3.1):** Restricting Branch 1 to rank-bounded `𝗜𝚺₁ ⊊ 𝗣𝗔` (`checkISigma1DAG`, an exact $1\times$ syntactic sub-filter inside `checkPADAG`) while keeping Branch 2, `DUPOC(k)`, and `EUPOD(k)` in full `𝗣𝗔` resolves Open Problem 10 **unconditionally** (`outcomeCDEPA_open_problem_10`, `stratifiedCDEPA_open_problem_10`), generalizes to an arbitrary $(m+1)$-action `SizedLadder` (`m_action_stratified_ladder`, `concreteTieredLadder` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)), and is explained conceptually by bimodal Carlson–Smoryński provability logic $\mathsf{CS}_2$ (`cs2_stratified_cdeBot_escape`, `canonical_stratified_fixedPoints_nontrivial` in [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean)) realized soundly over `𝗜𝚺₁ ⊊ 𝗣𝗔` (`cs2_arithmetically_sound_pa_of_atoms`, `cs2_realize_goedel_atoms`, `pa_canonical_stratified_cdeBot_nontrivial`, `goedelISigma1_incompleteness` in [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean)).
3. **Single-Checker Resolution via Subpolynomial Budget Staggering & Witness-Comparison Proof Races (§3.2):** If one forbids subtheory filtering and demands that `CDEBot(k)`, `DUPOC(k)`, and `EUPOD(k)` invoke *only* `proofSearchPA`, setting Branch 1 to an explicit primitive-recursive polylogarithmic monomial schedule $b_1(k) = (\lfloor \log_2 k \rfloor + 1)^D \ll k$ and Branch 2 to $k$ resolves Open Problem 10 from the single 1-line classical hypothesis `PudlakConPA` (Pudlák 1986, Theorem 5.5) (`staggeredOutcomeCDEPA_open_problem_10` and `staggeredCDEPA_open_problem_10` in [`OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean), unconditionally inhabited with simultaneous sharp separation from `NaiveCDEBot` by `PudlakSizedSystem.staggered_outcome_cde`, `PudlakSizedSystem.staggered_cde`, `concretePudlakSystem`, and `concretePudlak_naive_stalls_concrete` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)). We also formalize Guaspari–Solovay witness-comparison proof races (`proofRacePA`, `proofRaceByLenPA`, `models_boxPrecedesWeakPA_iff`, `raceByLenCDEAction_doubly_unexploitable_and_hinge`, and simultaneous-search `FairBot` cooperation `pa_simultaneous_fairbot_symmetry_coop` in [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean)).
4. **Turing-Complete `Nat.Partrec.Code` Compilation & Compiler Fragility (§3.3):** In [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean), we prove `primrec₂_runProg3 : Primrec₂ runProg3`, construct an anti-forgery Kleene `Code.fixed_point₂` compiler `prog3ToCode : Prog3 → Nat.Partrec.Code` (`extractProg3_eq_some_iff`), lift all four parts of Open Problem 10 (`outcomeCDECode_open_problem_10`, `stratifiedCDECode_open_problem_10`, `staggeredOutcomeCDECode_open_problem_10`, `staggeredCDECode_open_problem_10`) to `Nat.Partrec.Code` with universal unexploitability against *every* halting or diverging `opp : Code`, and prove that even the trivial identity wrapper `padCode c := Code.comp Code.id c` shatters glass-box open-source cooperation (`padCode_compiler_fragility`, `padCode_asymptotic_fragility`).
5. **Computable Selective Zero-Knowledge / Proof-Carrying Collapse (§3.4):** In [`ZKProgramEquilibrium.lean`](../SOA/Agency/Translucency/ZKProgramEquilibrium.lean)—built with **zero `Classical.decide` oracles** on computable Naor commitments (`naorVecCommitment`), random-oracle birthday bounds (`roSaltedCommitment_compressing_and_computationallyBinding`), 3-move cut-and-choose NIZKs (`naorCutAndChooseNIZK`), `2 * ε_know + ε_bind` execution-binding extraction (`two_round_extraction_binding_bound`), and primitive-recursive `natNaorVerifyCDE` (`primrec_natNaorVerifyCDE`) inside `zkCDEBotCode`—negative-branch unprovability searches collapse to a single primitive-recursive wire check (`naorCDEProtocol`, `zk_cdeBot_collapse`, `zk_cdeBot_concrete_models_witness`), restoring exact compiler invariance (`zk_cdeBot_compiler_invariant`) while protecting private secrets (`zk_cdeBot_secret_safety`).

Section 4 provides a **5-minute kernel audit guide** mapping every informal game-theoretic and metamathematical concept to its exact Lean 4 definition and adequacy theorem, with every design choice stated in plain sight.

---

## 1. Exact Problem Statement & Prior Work

### 1.1 The Extended Prisoner's Dilemma with Encroachment

In `arXiv:2208.07006` (§6.2, pp. 25–26), Critch, Dennis, and Russell extend the one-shot Prisoner's Dilemma to a symmetric 3-action normal-form game with action set $\mathcal{A} = \{C, D, E\}$ (*Cooperate*, *Defect*, *Encroach*) and integer payoffs (`Action3` and `epdPayoff` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)):

| $a_1 \backslash a_2$ | $C$ | $D$ | $E$ |
|---|---|---|---|
| **$C$** | $(2, 2)$ | $(0, 3)$ | $(-2, 4)$ |
| **$D$** | $(3, 0)$ | $(1, 1)$ | $(-1, 2)$ |
| **$E$** | $(4, -2)$ | $(2, -1)$ | $(0, 0)$ |

Action $E$ strictly dominates $D$, and $D$ strictly dominates $C$ against every opponent move (`epd_strictly_dominates`), making mutual encroachment $(E, E)$ with payoff $(0, 0)$ the unique pure Nash equilibrium of the base game (`epd_unique_pure_nash`), strictly Pareto-dominated by $(D, D) = (1, 1)$ and $(C, C) = (2, 2)$ (`epd_pareto_diagonal`).

Fix a sound, recursively axiomatized base theory $S$ extending Peano Arithmetic ($\mathrm{PA}$) equipped with $O(\log k)$-length binary numerals and line abbreviations as in Critch (`arXiv:1602.04184` / *J. Symb. Log.* 84(4), 2019), where $\Box^S_k \varphi$ denotes the bounded $\Sigma_1$ existence of an $S$-proof of $\varphi$ of length $\le k$. At proof-length budget $k \in \mathbb{N}$, three single-search benchmark open-source agents inspect their opponent's source code $\text{opp}$:

- **`DUPOC(k)`** (*Defect Unless Proof of Cooperation*): plays $C$ if $\Box^S_k(\text{opp}(\ulcorner \mathrm{DUPOC}_k \urcorner) = C)$, else $D$ (`dupocPA_self_outcome`: reaches $(C, C)$ in self-play for all large $k$, Theorem 3.7).
- **`CUPOD(k)`** (*Cooperate Unless Proof of Defection*): plays $D$ if $\Box^S_k(\text{opp}(\ulcorner \mathrm{CUPOD}_k \urcorner) = D)$, else $C$ (`cupodPA_self_outcome`: never encroaches and never defects unless its opponent defects, yet self-play collapses to $(D, D)$ for all large $k$, Theorem 3.4; `concreteDAG_dupoc_cupod_phase_transition` in [`BoundedLob.lean`](../SOA/Logic/BoundedLob.lean)).
- **`EUPOD(k)`** (*Encroach Unless Proof of Defection*): plays $D$ if $\Box^S_k(\text{opp}(\ulcorner \mathrm{EUPOD}_k \urcorner) = D)$, else $E$ (`eupodPA_self_outcome`: reaches $(D, D)$ in self-play for all large $k$).

Critch, Dennis, and Russell then pose their final open problem:

> **Open Problem 10 (Critch–Dennis–Russell 2022, §6.2, p. 26).** *Implement a version of `CDEBot` using bounded proof searches, ensuring that it achieves $(C, C)$ with `DUPOC(k)`, and $(D, D)$ with `EUPOD(k)` [for all sufficiently large $k$].*
>
> *Why this problem is challenging (p. 26):* "`CDEBot`'s proof search for $(D, D)$ needs to be somehow predicated on the failure of the proof search for $(C, C)$ by one or both of the agents, and it's not immediately clear how PBLT [Parametric Bounded Löb's Theorem] can be applied in that setting."

### 1.2 Prior Work: From Unbounded Modal Agents to the Bounded-Consistency & First-Action Obstructions

1. **Unbounded Modal Combat & Payorian Substitution (Bárász et al. 2014, `arXiv:1401.5577`; LaVictoire et al. 2014; Payor 2014):** Introduced `FairBot` ($P \leftrightarrow \Box Q$) and `PrudentBot` over unbounded $\mathrm{PA}$ provability, deciding outcomes via finite Kripke models of Gödel–Löb provability logic ($\mathsf{GL}$). In [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean), we also formalize Payor's substitution lemma (`gl_box_lob_iff_box`, `gl_box_two_lob_iff_box`), `.ax_L`-free Payorian cooperation (`gl_payor_self_cooperation`, `gl_payor_mutual_cooperation`, `payor_kripke_depth_two`), and `barasz_vs_payor_non_lobian_separation` showing Payorian `FairBot`s cooperate even in consistent non-Löbian Kripke models where Bárász `FairBot`s defect. Because $\mathrm{PA}$ cannot prove its own consistency $\neg\Box\bot$, `PrudentBot` had to escalate *upward* to the stronger oracle theory $\mathrm{PA}+1 := \mathrm{PA} + \mathrm{Con}(\mathrm{PA})$ to certify that an opponent's proof search against `DefectBot` fails (`gl_pa_plus_con_escapes_orthonormal`).
2. **Parametric Bounded Löb (Critch 2016/2019, `arXiv:1602.04184`; Critch–Dennis–Russell 2022, `arXiv:2208.07006`):** Replaced uncomputable $\mathrm{PA}$-searches with finite bounded proof searches $\Box^S_k \varphi$. When numerals are written in binary ($|\underline{k}| = O(\log k)$) and proof-checking expansion $E(\ell)$ is polynomial, Critch's Parametric Bounded Löb Theorem (`SizedSystem.lob_atTop` in [`BoundedLob.lean`](../SOA/Logic/BoundedLob.lean)) proves that self-referential cooperation proofs have **polylogarithmic length** $\mathrm{poly}(\log k) \ll k$.
3. **First Lean 4 Mechanization of 2-Action Bounded OSGT (Duclaux, Formenti, Cobben, Zhang, Schölkopf, & Jin, Nov 2026, `arXiv:2611.33193`):** Mechanized 2-action Prisoner's Dilemma OSGT in Lean 4 on top of `FormalizedFormalLogic/Foundation` (159,000 LoC, of which 96,000 LoC went to proving degree-16 sequent inner necessitation `boundedInnerNec_sixteen`). Duclaux et al. settled Open Problem 3 (`DupocBot(k)` vs. `CupodBot(k)` = `(D, C)` via action-swapping transposition), settled Open Problem 6 (`DUPOC(k)` vs. `DIMCID(k)` = `(D, D)`), implemented bounded `PrudentBot(k)` (Open Problem 9), and showed that matchups depending on a fixed opponent's failed length-$k$ search reduce to the open **bounded consistency problem** ($\mathrm{PA} \vdash_{k + O(\log^2 k)} \mathrm{Con}_{\mathrm{PA}}(k - O(\log k))$). They worked strictly in 2-action games and left **Open Problem 10 (`CDEBot`) untouched**.
4. **The Single-Modal "First-Action" Obstruction (`transhumanist_atom_understander` & `orthonormal`, Dec 2, 2026):** In *"The problem with modal agents is the first action"*, `transhumanist_atom_understander` and `orthonormal` isolated why naive unbounded `if □(...) then ... else ...` chains fail on 3-action coordination against `DUPOC` and `EUPOD`. In a single unbounded modal system $\mathsf{GL}$, any purely modal template `actC`, `actD` has a deterministic boolean truth value at the inconsistent point (`evalAtInconsistent` in [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean), `gl_modalized_first_action`). Writing $P :\equiv (X(\mathrm{DUPOC}) = C)$ and $Q :\equiv (X(\mathrm{EUPOD}) = C)$, $\mathsf{GL}$ derives (`gl_orthonormal_obstruction`):
   $$\vdash_{\mathsf{GL}} \big(\Box(\Box\bot \to (P \leftrightarrow Q)) \land \neg\Box\bot\big) \;\longrightarrow\; \neg(\Box P \land \Box\neg Q).$$
   Generalizing across *arbitrary* purely modal `D`-guards (`IsPurelyModal actD = true`), `gl_single_modal_cdeBot_impossibility_of_modD` in [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean) (and its arithmetic realization `pa_single_modal_cdeBot_impossibility` over `dagBoxPA` in [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean)) proves that no single-modal `CDEBot` can simultaneously coordinate with `DUPOC` and `EUPOD` in any consistent $\mathsf{GL}$ theory—while `gl_naive_cdeBot_stalls_vs_eupod` proves that `NaiveCDEBot` vs. `EUPOD` unconditionally stalls to $(E, E)$ in $\mathbb{N}$.

---

## 2. Part I: Single-Modal Impossibility & Why Equal-Budget `NaiveCDEBot(k)` Hits the Bounded-Consistency Wall

Consider the naive single-theory, equal-budget agent (`naiveCDEPA k` in [`Prog3Arith.lean`](../SOA/Agency/OpenSource/Prog3Arith.lean)) that uses full `𝗣𝗔` at budget $k$ in both guards:
$$\mathrm{NaiveCDE}_k(\text{opp}) = \begin{cases} C & \text{if } \Box^{\mathrm{PA}}_k\big(\text{opp}(\ulcorner \mathrm{NaiveCDE}_k \urcorner) = C\big), \\ D & \text{else if } \Box^{\mathrm{PA}}_k\big(\text{opp}(\ulcorner \mathrm{NaiveCDE}_k \urcorner) = D\big), \\ E & \text{otherwise.} \end{cases}$$

**Theorem 1 (Equal-Budget Consistency Hinge — `naiveCDEPA_reduces_to_conPA` & `naiveCDEPA_stalls_without_short_conPA` in [`OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean); `SizedSystem.naive_con` & `naive_cdeBot_stalls_if_no_short_con` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)).**
*There exists a polylogarithmically bounded function $g(k) = \mathrm{poly}(\log_2 k)$ such that for every $k \in \mathbb{N}$: (i) if $\mathrm{outcomePA}(\mathrm{naiveCDEPA}\;k,\; \mathrm{eupodPA}\;k) = (D, D)$, then `𝗣𝗔` proves its own length-$k$ consistency within length $k + g(k)$; and (ii) whenever `proofSearchPA (k + g k) (∼ boxPA k ⊥) = false`, `naiveCDEPA k` and `eupodPA k` stall to mutual encroachment $(E, E)$:*

```lean
theorem naiveCDEPA_reduces_to_conPA :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ k : ℕ,
      outcomePA (naiveCDEPA k) (eupodPA k) = (.D, .D) →
      proofSearchPA (k + g k) (∼ boxPA k ⊥) = true

theorem naiveCDEPA_stalls_without_short_conPA :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ k : ℕ,
      proofSearchPA (k + g k) (∼ boxPA k ⊥) = false →
      outcomePA (naiveCDEPA k) (eupodPA k) = (.E, .E)
```

*(More generally, in any abstract `SizedSystem S` where deriving an arbitrary sentence from $\bot$ under $\Box^S$ costs polylogarithmic slack $s(k)$, `SizedSystem.naive_con` proves `S.ThmAt k (D k) → S.ThmAt (k + g k) (S.neg (S.box (k - s k) S.fls))`.)*

*Proof.* If `eupodPA k` outputs $D$ against `naiveCDEPA k`, its `proofSearchPA k` guard must have found a `𝗣𝗔`-proof of length $\le k$ that `naiveCDEPA k` plays $D$ against `eupodPA k`. Inside `𝗜𝚺₁` (hence `𝗣𝗔`), `efqForm` (`short_efq` in [`CDEBotPA.lean`](../SOA/Agency/OpenSource/CDEBotPA.lean)) proves in $\mathrm{poly}(\log_2 k)$ steps that if `naiveCDEPA k` plays $D \neq C$, its Branch-1 search at budget $k$ must have failed, and since any length-$k$ proof of $\bot$ is also a length-$k$ proof of `Plays(...)` (`isigma1_box_efq`), `Plays(naiveCDEPA k, eupodPA k, D)` implies `∼ boxPA k ⊥` in length $g_0(k) = \mathrm{poly}(\log_2 k)$. One Modus Ponens step (`proofSearchPA_mp`, overhead $+1$) yields a `𝗣𝗔`-proof of `∼ boxPA k ⊥` of length $\le k + g_0(k) + 1$. Contraposing via standard-model soundness (`proofSearchPA_sound_nat`) forces both agents into `.E` whenever no such short consistency proof exists. $\square$

By Friedman (1979) and Pudlák (1986, Theorem 3.1; 2017, Theorem 3.1), any `𝗣𝗔`-proof of $\mathrm{Con}_{\mathrm{PA}}(\underline{m})$ requires length $\ge m^\varepsilon$, and whether linear-length proofs $\le m + \mathrm{poly}(\log m)$ exist is a longstanding open problem in proof complexity. In [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean) (`concreteDAG_naive_cdeBot_stalls`, `concreteDAG_naive_stalls_concrete`, and `concretePudlak_naive_stalls_concrete`), we exhibit concrete sound, consistent `SizedSystem`s (`concreteDAGSystem` and `concretePudlakSystem`) where `NaiveCDEBot(k)` and `EUPOD(k)` **unconditionally stall to $(E, E)$** for all large $k$.

---

## 3. Why Open Problem 10 Escapes the Consistency Wall — Four Positive Resolutions

Compare **Open Problem 9** (`PrudentBot(k)` vs. `CupodTrollBot(k)` / `DefectBot`) with **Open Problem 10** (`CDEBot(k)` vs. `DUPOC(k)` and `EUPOD(k)`):

- When `DUPOC(k)` or `PrudentBot(k)` faces an opponent $Y$ whose cooperation comes from $Y$'s `else` branch, the failed length-$k$ `𝗣𝗔`-search lives **inside the fixed opponent $Y$**, which we are not allowed to modify.
- In **Open Problem 10**, `DUPOC(k)` and `EUPOD(k)` remain **100% unmodified** full-budget `𝗣𝗔` searchers. The failed Branch-1 `(C, C)` search whose failure must be certified when facing `EUPOD(k)` lives **inside `CDEBot(k)` itself** — *we* design `CDEBot(k)`'s Branch-1 guard!

By Parametric Bounded Löb, self-referential cooperation between `CDEBot(k)` and `DUPOC(k)` requires **only $\Sigma_1$-induction (`𝗜𝚺₁`)** and produces proofs of **polylogarithmic length $\mathrm{poly}(\log_2 k) \ll k$**. Weakening Branch 1 either **proof-theoretically** (`𝗜𝚺₁ ⊊ 𝗣𝗔`, §3.1) or **quantitatively in budget** ($b_1(k) = (\lfloor \log_2 k \rfloor + 1)^D \ll k$, §3.2) breaks the symmetry of the single-modal first-action obstruction: Branch 1's "first action" now triggers only under $\Box^{I\Sigma_1}_k \bot$ (which `𝗣𝗔` refutes unconditionally in $O(\log k)$ steps!) or under $\Box^{\mathrm{PA}}_{b_1(k)} \bot$ (which Pudlák's theorem refutes in $O(b_1(k)^d) = \mathrm{poly}(\log k) \ll k$ steps!).

---

### 3.1 Part II: Unconditional Resolution Over `𝗣𝗔` via Reflexive Subtheory Filtering & Bimodal $\mathsf{CS}_2$ (`outcomeCDEPA`, `stratifiedCDEPA`)

Whereas Bárász et al.'s (2014) unbounded `PrudentBot` had to step *upward* to $\mathrm{PA} + \mathrm{Con}(\mathrm{PA})$ (impossible against standard $\mathrm{PA}$-searching `DUPOC(k)` and `EUPOD(k)`), **`outcomeCDEPA k` and `stratifiedCDEPA k` step *downward* to rank-bounded `𝗜𝚺₁ ⊊ 𝗣𝗔` in Branch 1**:

```lean
def outcomeCDEPA (k : ℕ) : Prog3 :=
  .searchISigma1 k (.and (.plays .self .opp .C) (.plays .opp .self .C)) (.const .C)
    (.searchPA k (.and (.plays .self .opp .D) (.plays .opp .self .D)) (.const .D) (.const .E))

def stratifiedCDEPA (k : ℕ) : Prog3 :=
  .searchISigma1 k (.plays .opp .self .C) (.const .C) (eupodPA k)
```

Here `proofSearchISigma1 k` searches the exact same finite pool `enumPADAG k` of Hilbert-DAG proofs of length $\le k$, applying `checkISigma1DAG` (which checks `checkPADAG` plus two purely syntactic local flags: boolean-prenex rank `sr, pr ≤ 10` on every formula node and `sr ≤ 1` on induction steps).

Let us trace why `outcomeCDEPA_open_problem_10` (and identically `stratifiedCDEPA_open_problem_10`) holds **unconditionally** for all $k \ge \hat{k}$:

1. **Mutual Cooperation `(C, C)` Against Unmodified `dupocPA k` (and Self-Play):**
   - **Zero `𝗣𝗔`-soundness needed inside `𝗜𝚺₁`:** `dupocPA k` is a concrete program whose `then` branch outputs `C` whenever the bounded $\Sigma_1$ sentence `boxPA k (Plays(outcomeCDEPA k, dupocPA k, C))` holds. Because `Plays` is an execution-table formula valid across all models of `𝗜𝚺₁`, `𝗜𝚺₁` proves in $\mathrm{poly}(\log k)$ steps (`short_spec`) that
     $$\mathrm{boxPA}_k\big(\mathrm{Plays}(\mathrm{outcomeCDEPA}_k, \mathrm{dupocPA}_k, C)\big) \;\longrightarrow\; \mathrm{Plays}(\mathrm{dupocPA}_k, \mathrm{outcomeCDEPA}_k, C).$$
   - **Exact $1\times$ Subtheory Embedding (`checkISigma1DAG_implies_checkPADAG`, `isigma1_box_embed`):** Every `checkISigma1DAG`-accepted proof is *literally* a `checkPADAG`-accepted `𝗣𝗔`-proof of the exact same length `dagProofLen P`. Arithmetizing this 1-bit flag relaxation inside `𝗜𝚺₁` (`isigma1_box_embed` in [`BoxBasics.lean`](../SOA/Logic/ArithPA/BoxBasics.lean)) gives `𝗜𝚺₁`-proofs of length $O(\log k + |\varphi|)$ of $\mathrm{boxISigma1}_k(\varphi) \to \mathrm{boxPA}_k(\varphi)$.
   - **Joint Parametric Bounded Löb in `𝗜𝚺₁` (`SizedPair.outcome_cde`, `SizedPair.stratified_cde`):** Writing $X_k :\equiv \mathrm{Plays}(\mathrm{outcomeCDEPA}_k, \mathrm{dupocPA}_k, C) \land \mathrm{Plays}(\mathrm{dupocPA}_k, \mathrm{outcomeCDEPA}_k, C)$ and reserving polylogarithmic slack $\pi(k)$ for conjunction elimination, `𝗜𝚺₁` proves in $\mathrm{poly}(\log k)$ length that $\mathrm{boxISigma1}_{k - \pi(k)}(X_k) \to X_k$. By Parametric Bounded Löb for `𝗜𝚺₁` (`isigma1_parametric_bounded_lob` in [`BoundedPA.lean`](../SOA/Logic/ArithPA/BoundedPA.lean), fueled by `innerNecHyp`), for all sufficiently large $k$, `𝗜𝚺₁` proves $X_k$ in length $\mathrm{poly}(\log k) \le k - \pi(k) \le k$. Thus `outcomeCDEPA k`'s `proofSearchISigma1 k` succeeds (returning `C`), and by $1\times$ embedding + conjunction elimination, `dupocPA k`'s `proofSearchPA k` also succeeds within budget $k$ (returning `C`). Self-play `(C, C)` follows from `SizedSystem.lob_self` in `𝗜𝚺₁`.

2. **Mutual Defection `(D, D)` Against Unmodified `eupodPA k`:**
   - **Refuting `C` in `𝗜𝚺₁` (`short_const`):** Because `eupodPA k`'s constant leaves are `.D` and `.E` (neither is `.C`), `𝗜𝚺₁` proves `∼ XC_k` in $\mathrm{poly}(\log k)$ steps (`playsV_search_const` in [`Prog3Arith.lean`](../SOA/Agency/OpenSource/Prog3Arith.lean)).
   - **$O(\log k)$-Length Bounded Consistency of Rank-10 `𝗜𝚺₁` Inside `𝗣𝗔` (`ConISigma1.lean`):** In [`SOA/Logic/ArithPA/ConISigma1.lean`](../SOA/Logic/ArithPA/ConISigma1.lean), we construct a stratified partial truth predicate (`Delta0Sat`, `SigSat s`, `PiSat s` for $s \le 10$, bundled into a $\Sigma_{10}$-definable `SatV` over `Foundation`'s hereditarily finite sequences `HFS.Seq`) directly on Gödel-$\beta$-encoded DAGs in any model $V \models \mathrm{PA}$, proving via $\Sigma_{10}$-induction on proof steps (`stepRecOkV_sound`) that no `checkISigma1DAG` proof ever derives $\bot$:
     $$\mathrm{PA} \vdash \forall m,\; \neg\,\mathrm{boxISigma1}(m, \ulcorner \bot \urcorner) \qquad (\text{\texttt{pa\_proves\_forall\_not\_boxISigma1\_bot}}).$$
     Instantiating $\forall m$ at the binary numeral `bnum m` via `checkDAGCore_all_elim_bnum_sharp` ([`DAGComplete.lean`](../SOA/Logic/ArithPA/DAGComplete.lean)) yields a valid `checkPADAG` proof of `∼ boxISigma1 m ⊥` in **`O(\log m)` DAG records** (`pa_proves_con_isigma1DAG` in [`BoxBasics.lean`](../SOA/Logic/ArithPA/BoxBasics.lean))!
   - **Joint Parametric Bounded Löb in `𝗣𝗔`:** Combining `𝗜𝚺₁ ⊢_{poly(log k)} ∼ XC_k` with `𝗣𝗔 ⊢_{O(log k)} ∼ boxISigma1 (g(k) + k + 1) ⊥` inside `𝗣𝗔` yields a **$\mathrm{poly}(\log k)$-length `𝗣𝗔`-proof** that Branch 1 fails (`∼ boxISigma1 k XC_k`). Branch 2 of `outcomeCDEPA k` and `eupodPA k` then form a positive mutual Löb pair over `𝗣𝗔` for $XD_k$, yielding `(D, D)` via `pa_parametric_bounded_lob` with **zero unproved hypotheses**.

3. **Unbounded Bimodal Provability Logic Foundation ($\mathsf{CS}_2$ in [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean) & [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean)):**
   Why does `𝗜𝚺₁ ⊊ 𝗣𝗔` escape the modal impossibility even **without** resource bounds? In [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean), we formalize Carlson–Smoryński bimodal provability logic $\mathsf{CS}_2$ (`BiModalForm`, `CS2Derivable`) for a pair of Löb modalities $(\Box_0, \Box_1)$ linked by subtheory inclusion $\Box_0 \varphi \to \Box_1 \varphi$, $\Sigma_1$-completeness $\Box_0 \varphi \to \Box_0 \Box_1 \varphi$, and reflection $\Box_1 \neg\Box_0 \bot$. Proving constructive bimodal de Jongh–Sambin fixed points (`cs2_modal_fixed_point0`, `cs2_modal_fixed_point1`) and finite 3-world Kripke soundness (`threeWorldCS2Frame`), `cs2_stratified_cdeBot_escape` derives `(C, C)` vs. `DUPOC`, `(D, D)` vs. `EUPOD`, and `(C, C)` in self-play purely inside $\mathsf{CS}_2$, while `canonical_stratified_fixedPoints_nontrivial` proves no fixed-point formula collapses to $\top$ or $\bot$. In [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean), we define unbounded provability predicates `dagBoxISigma1` and `dagBoxPA` of uniform boolean-prenex rank $\le 2$ at *arbitrary* modal nesting (`bpRank_dagBoxPA`, `bpRank_dagBoxISigma1`), prove explicit Gödel First & Second Incompleteness separating `𝗜𝚺₁ ⊊ 𝗣𝗔` (`goedelISigma1_incompleteness`, `goedelPA_incompleteness`, `pa_not_provable_con_pa`), prove `isigma1_proves_dagBoxPA_con_isigma1`, and establish arithmetic soundness of both $\mathsf{GL}$ (`gl_arithmetically_sound_pa`) and $\mathsf{CS}_2$ (`cs2_arithmetically_sound_pa_of_atoms`, `cs2_realize_goedel_atoms`, `pa_canonical_stratified_cdeBot_nontrivial`).

4. **Generalization: The $(m + 1)$-Action Reflexive Ladder (`SizedLadder` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)):**
   Replacing $\{C, D, E\}$ with an $(m + 1)$-tier action ladder $\{0, 1, \dots, m\}$ along any `SizedLadder` $S_0 \subset S_1 \subset \dots \subset S_{m-1}$ (`m_action_stratified_ladder`, concretely inhabited by `concreteTieredLadder` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)) yields a `LadderBot` that achieves $(j, j)$ against every tier-$j$ `TierDUPOC_j(k)` simultaneously for all $k \ge \hat{k}$.

---

### 3.2 Part III: Single-Checker Resolution via Subpolynomial Budget Staggering & Witness-Comparison Proof Races

What if an even stricter reading of Open Problem 10 demands that `CDEBot(k)`, `DUPOC(k)`, and `EUPOD(k)` invoke **only the single proof checker `proofSearchPA`** (forbidding any subtheory filter such as `checkISigma1DAG`)?

**A. Bounded Single-Checker Resolution via Pudlák Staggering (`staggeredOutcomeCDEPA`, `staggeredCDEPA`):**
Pudlák's Upper Bound Theorem (*Logic Colloquium '84*, North-Holland 1986, **Theorem 5.5**, pp. 190–192, via Ferrante–Rackoff linear-size partial satisfaction predicates) states that in first-order $\mathrm{PA}$ with binary numerals, there exist constants $c, d \ge 1$ such that $\mathrm{PA}$ proves bounded consistency $\neg\Box^{\mathrm{PA}}_m \bot$ in polynomial proof length $\le c(m + 1)^d$. Even though $O(k^d)$ is too long to fit inside budget $k$ when $m \approx k$, setting Branch 1's `proofSearchPA` budget to a **primitive-recursive polylogarithmic monomial** (`staggeredPolyBudget D k = (Nat.log2 k + 1) ^ D` via `SizedSystem.lob_subpoly` in [`BoundedLob.lean`](../SOA/Logic/BoundedLob.lean)) threads the needle:
1. **Vs. `dupocPA k`:** PBLT cooperation proofs have length $O((\log_2 k)^{D-1}) \le b_1(k) \le k$, so both `proofSearchPA (b1 k)` and `proofSearchPA k` succeed, yielding $(C, C)$.
2. **Vs. `eupodPA k`:** Refuting Branch 1 requires `𝗣𝗔` to prove bounded consistency only up to $m(k) = b_1(k) + \mathrm{poly}(\log_2 k) = \mathrm{poly}(\log_2 k)$, which Pudlák's polynomial bound proves in length $c(m(k) + 1)^d = \mathrm{poly}(\log_2 k) \ll k$, discharging Branch 1 inside `𝗣𝗔` and yielding $(D, D)$!

```lean
-- From SOA/Agency/OpenSource/OpenProblem10.lean
theorem staggeredOutcomeCDEPA_open_problem_10 (hPudlak : PudlakConPA) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        outcomePA (staggeredOutcomeCDEPA b1 k) (dupocPA k) = (.C, .C) ∧
        outcomePA (staggeredOutcomeCDEPA b1 k) (eupodPA k) = (.D, .D) ∧
        outcomePA (staggeredOutcomeCDEPA b1 k) (staggeredOutcomeCDEPA b1 k) = (.C, .C) ∧
        (∀ opp : Prog3,
          (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .C →
            runProg3 opp (staggeredOutcomeCDEPA b1 k) = .C) ∧
          (runProg3 (staggeredOutcomeCDEPA b1 k) opp = .D →
            runProg3 opp (staggeredOutcomeCDEPA b1 k) = .D) ∧
          0 ≤ (epdPayoff (runProg3 (staggeredOutcomeCDEPA b1 k) opp)
            (runProg3 opp (staggeredOutcomeCDEPA b1 k))).1)
```

In [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean) (`PudlakSizedSystem.staggered_outcome_cde`, `PudlakSizedSystem.staggered_cde`, `concretePudlakSystem`, and `concretePudlak_naive_stalls_concrete`), we construct an unconditional, sound, strictly consistent single-checker system (`d_con = 2`) where **both** `StaggeredCDEBot(k)` solves Open Problem 10 unconditionally **and** equal-budget `NaiveCDEBot(k)` stalls to $(E, E)$ for all large $k$.

**B. Guaspari–Solovay Witness-Comparison Proof Races (`ModalRealization.lean`):**
What if a single-theory agent races its `(C, C)` and `(D, D)` `proofSearchPA` queries in parallel (Rosser / Guaspari–Solovay witness comparison $\Box \varphi \prec \Box \psi$)? In [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean), we formalize both index-ordered (`proofRacePA`) and length-stratified (`proofRaceByLenPA`, arithmetized by `boxPrecedesWeakPA` with standard-model adequacy `models_boxPrecedesWeakPA_iff`) proof races over `enumPADAG k`. Because `checkPADAG` includes zero-overhead *ex falso* (`checkPADAG_both_iff_bot`), witnessing that $\tau$ is proved at length $a \le k$ while $\sigma$ has no proof of length $< a$ implies inside `𝗜𝚺₁` that **no proof of $\bot$ exists below length $a$** (`isigma1_boxPrecedesWeakPA_no_earlier_bot`)—giving double unexploitability (`raceCDEAction_doubly_unexploitable`, `raceByLenCDEAction_doubly_unexploitable_and_hinge`) and enabling symmetric unbounded simultaneous-search `FairBot` cooperation (`pa_simultaneous_fairbot_symmetry_coop`) via Rosser anti-symmetry without $\mathrm{Con}(\mathrm{PA})$!

---

### 3.3 Part IV: Turing-Complete `Nat.Partrec.Code` Compilation & Syntactic Compiler Fragility (`PartrecBridge.lean`)

Critch–Dennis–Russell (2022) pose Open Problem 10 for Turing machines taking opponent Gödel numbers, whereas `Prog3` (like `Prog` in Duclaux et al. 2026) is a domain-specific AST. In [`SOA/Agency/OpenSource/PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean), we close this representational gap completely:

1. **Primitive Recursiveness of the Full `PADAGProof` & `Prog3` Stack (`primrec₂_runProg3`, `primrec₂_outcomePA`):** Every record packer/unpacker, bounded DAG enumerator `enumPADAG`, checker `checkPADAG`/`checkISigma1DAG`, and evaluator `runProg3 : Prog3 → Prog3 → Action3` is proved genuinely `Primrec` in Mathlib's `Nat.Partrec.Code` model.
2. **Anti-Forgery Self-Referential Compiler (`prog3ToCode : Prog3 → Nat.Partrec.Code`):** Built via Kleene's `Nat.Partrec.Code.fixed_point₂`, `prog3ToCode p` embeds its own `universalRunner` code and checks whether `oppCode : Nat.Partrec.Code` equals `universalRunner.curry (encodeProg3 q)` (`extractProg3_eq_some_iff : extractProg3 oppCode = some q ↔ oppCode = prog3ToCode q`). Against compiled `Prog3` programs it executes `runProg3 p q` directly; against *arbitrary* (possibly unrecognised or non-halting!) `opp : Code` it falls back safely to `p.elseLeaf`, guaranteeing total halting (`eval_prog3ToCode_dom`).
3. **All Four Parts of Open Problem 10 on `Nat.Partrec.Code`:** Lifts Part 0 (`dupocCode_self_outcome`, `eupodCode_self_outcome`, `cupodCode_self_outcome`), Part I (`naiveCDECode_reduces_to_conPA`, `naiveCDECode_stalls_without_short_conPA`), Part II (`outcomeCDECode_open_problem_10`, `stratifiedCDECode_open_problem_10`), and Part III (`staggeredOutcomeCDECode_open_problem_10`, `staggeredCDECode_open_problem_10`, including `Primrec (staggeredOutcomeCDECode b1)`) to `Nat.Partrec.Code`, where unexploitability holds universally against **every** `opp : Nat.Partrec.Code` (halting or diverging!).
4. **Syntactic Compiler Fragility (`padCode_compiler_fragility`, `padCode_asymptotic_fragility`):** Wrapping a compiled agent in the benign extensionally identical identity composition `padCode c := Code.comp Code.id c` (`(padCode c).eval = c.eval`) causes syntactic AST extraction to miss (`extractProg3 (padCode c) = none`), collapsing `(padCode (outcomeCDECode k), padCode (dupocCode k))` from $(C, C)$ to $(E, D)$ and exposing `padCode (outcomeCDECode k)` to the negative sucker payoff $(C, E) = (-2, 4)$ against unpadded `outcomeCDECode k` for all large $k$!

---

### 3.4 Part V: Computable Selective Zero-Knowledge / Proof-Carrying Collapse (`ZKProgramEquilibrium.lean`)

To overcome compiler fragility, secret leakage, and negative-branch consistency floors simultaneously, [`SOA/Agency/Translucency/ZKProgramEquilibrium.lean`](../SOA/Agency/Translucency/ZKProgramEquilibrium.lean) replaces raw source-code disclosure with **computable proof-carrying commitments** on `Nat.Partrec.Code`—with **zero `Classical.decide` oracles**:

- **Concrete Computable Cryptography:** Builds perfect-binding 3-bit XOR parity commitments (`naorParityCommitment`, `naorVecCommitment` with statistical hiding boostable via XOR shares), adaptive random-oracle query-tree birthday bounds `((Q + 2) * (Q + 1) / 2) / 2^cLen` on compressing salted commitments (`ROQueryTree`, `roQueryTree_coll_bound`, `roSaltedCommitment_compressing_and_computationallyBinding`), and a challenge-adaptive 3-move cut-and-choose $\Sigma$-protocol / Fiat–Shamir NIZK (`naorCutAndChooseNIZK`) with constructive witness extraction (`naorStraightExtract`, knowledge error $\varepsilon_{\mathrm{know}} = 2^{-t}$) and zero-knowledge simulation ($\varepsilon_{\mathrm{zk}} = 0$).
- **Defeating Bait-and-Switch (`two_round_explicit_extractor_binding_bound`, `two_round_extraction_binding_bound`, `roSalted_naor_two_round_binding_bound`):** Proves the general security reduction bounding bait-and-switch deviation (`HollowDefectBot`) by $\varepsilon_{\mathrm{know},c} + \varepsilon_{\mathrm{know},e} + \varepsilon_{\mathrm{bind}}$ (`crypto_epds_exec_binding_defeats_hollow_attack`, `zk_cdeBot_hollow_attack_vs_exec_binding`), and instantiates it end-to-end on strictly compressing random-oracle salted commitments (`cLen < m`, `ROQueryBindAdv ≠ Set.univ`) via `0`-query straight-line witness extraction (`ROQueryTree.map`), obtaining concrete forgery bound $2^{-t_c} + 2^{-t_e} + \frac{(Q+2)(Q+1)/2}{2^{\mathrm{cLen}}}$.
- **Primitive-Recursive Receipt Verification Inside `Nat.Partrec.Code` (`natNaorVerifyCDE`, `naorCDEProtocol`):** `zkCDEBotCode`, `zkDUPOCCode`, and `zkEUPODCode` execute a `100%` primitive-recursive verifier `natNaorVerifyCDE` (`primrec_natNaorVerifyCDE`, proved by `primrec_tac`) directly over natural-number-encoded Naor commitments and $t$-round proofs. Checking whether an opponent omitted a $(C, C)$ receipt on the wire is an immediate $\Delta_0$ boolean check rather than a $\Pi_1^0$ unprovability search: `zk_cdeBot_collapse` and `zk_cdeBot_concrete_models_witness` achieve $(C, C)$ with `zkDUPOCCode`, $(D, D)$ with `zkEUPODCode`, and $(C, C)$ in self-play at every $k$, while restoring **exact `padCode` compiler invariance** (`zk_cdeBot_compiler_invariant`) and bounding secret leakage (`zk_cdeBot_secret_safety`).

---

## 4. "What You Must Trust" — 5-Minute Kernel Audit Guide

A reader should **not** have to read ~75,000 lines of modal, arithmetic, and cryptographic proof engineering to verify that `outcomeCDEPA_open_problem_10` and `outcomeCDECode_open_problem_10` mean what they claim. Every theorem is checked by the Lean 4 kernel with `0 sorry` and `0` custom axioms; auditing the *statement* requires checking only the **definitions** in the table below and their adequacy bridges.

### 4.1 Concept-to-Lean Audit Table

| Informal Concept in Open Problem 10 | Lean 4 Identifier & File | Adequacy / Linking Theorem (Kernel-Checked) |
|---|---|---|
| Actions $\{C, D, E\}$ & payoffs | `Action3`, `epdPayoff` ([`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean)) | `epd_strictly_dominates`, `epd_unique_pure_nash`, `epd_pareto_diagonal` |
| Modal $\mathsf{GL}$ impossibility & bimodal $\mathsf{CS}_2$ escape | `ModalForm`, `BiModalForm`, `CS2Derivable` ([`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean)) | `gl_single_modal_cdeBot_impossibility_of_modD`, `cs2_stratified_cdeBot_escape`, `cs2_arithmetically_sound_pa_of_atoms` ([`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean)) |
| First-order $\mathrm{PA}$ & $I\Sigma_1$ over $\mathcal{L}_{\mathrm{OR}} = \{0,1,+,\cdot,=,<\}$ | `𝗣𝗔`, `𝗜𝚺₁`, `ArithmeticSentence` (`FormalizedFormalLogic/Foundation`) | Standard model `ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔`; `goedelISigma1_incompleteness` (`𝗜𝚺₁ ⊊ 𝗣𝗔`) |
| Hilbert-DAG proof & proof length $\le k$ | `PADAGProof`, `dagProofLen` ([`DAGProof.lean`](../SOA/Logic/ArithPA/DAGProof.lean)) | `lengths_le_dagProofLen`, `mem_enumPADAG_of_check` (finite search space) |
| Computable $\mathrm{PA}$ & $I\Sigma_1$ proof checkers & bounded searches | `checkPADAG`, `checkISigma1DAG`, `proofSearchPA`, `proofSearchISigma1` ([`DAGProof.lean`](../SOA/Logic/ArithPA/DAGProof.lean)) | `proofSearchPA_iff_provable : (∃ k, proofSearchPA k σ = true) ↔ (𝗣𝗔 ⊢ σ)`, `proofSearchPA_sound_nat`, `checkISigma1DAG_implies_checkPADAG` ([`DAGComplete.lean`](../SOA/Logic/ArithPA/DAGComplete.lean)) |
| Arithmetized bounded provability $\Box^{\mathrm{PA}}_k \sigma$, $\Box^{I\Sigma_1}_k \sigma$ | `boxPA k σ`, `boxISigma1 k σ` ([`InternalDAG.lean`](../SOA/Logic/ArithPA/InternalDAG.lean)) | `models_boxPA_iff : ℕ↓[ℒₒᵣ] ⊧ boxPA k σ ↔ proofSearchPA k σ = true`, `models_boxISigma1_iff` |
| Computable open-source AST & match outcome | `Prog3`, `HypTemplate`, `runProg3`, `outcomePA` ([`Prog3Arith.lean`](../SOA/Agency/OpenSource/Prog3Arith.lean)) | `primrec₂_runProg3` ([`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean)); `runProg3_dupocPA`, `runProg3_eupodPA`, `runProg3_outcomeCDEPA`, `runProg3_stratifiedCDEPA` hold by `rfl` |
| Arithmetized execution `"p plays a against q"` | `playsSent p q a` ([`Prog3Arith.lean`](../SOA/Agency/OpenSource/Prog3Arith.lean)) | `models_playsSent_iff : ℕ↓[ℒₒᵣ] ⊧ playsSent p q a ↔ runProg3 p q = a` |
| Turing-complete `Nat.Partrec.Code` agents | `prog3ToCode`, `codeOutcome`, `outcomeCDECode` ([`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean)) | `extractProg3_eq_some_iff`, `eval_prog3ToCode`, `outcomeCDECode_open_problem_10` |
| Headline unconditional Open Problem 10 theorems | `outcomeCDEPA_open_problem_10`, `stratifiedCDEPA_open_problem_10` ([`OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean)) | `#print axioms` → `[propext, Classical.choice, Quot.sound]` |

### 4.2 Plain-English Audit of Every Design Choice (Zero Hidden Fine Print)

1. **Base Theories (`𝗣𝗔` and `𝗜𝚺₁`):**
   We do not invent a custom arithmetic or toy logic for the headline theorems. `𝗣𝗔` and `𝗜𝚺₁` are imported verbatim from Saitou & Noguchi's [`FormalizedFormalLogic/Foundation`](https://github.com/FormalizedFormalLogic/Foundation) (`v4.36.0`, `arXiv:2609.13780`) over the standard first-order language of ordered rings `ℒₒᵣ = {0, 1, +, ·, =, <}`, with no added action constants or extra axioms (`paMinusAxioms` enumerates the exact 26 axioms of `𝗣𝗔⁻`, proved equivalent by `mem_paMinusAxioms_iff`).

2. **Hilbert-DAG Proofs & `dagProofLen` (`PADAGProof` in [`DAGProof.lean`](../SOA/Logic/ArithPA/DAGProof.lean)):**
   Why did Duclaux et al. (`arXiv:2611.33193`) need 96,000 lines of Lean solely to bound inner necessitation (`boundedInnerNec_sixteen`)? Because they measured proof length by summing symbol counts over every sequent of a **tree** derivation without abbreviations, duplicating shared subformulas across branches. Following Critch (2019, §2.2; 2022, Appendix B(b)–(c)), `PADAGProof` represents a first-order Hilbert proof as five flat, strictly backward-referencing arrays — `terms` (`TermRec`), `forms` (`FormRec`, in Tait negation-normal form with dual pointers), `rws` (`RwRec`, local substitution/shift witnesses), `steps` (`StepRec`, Hilbert axioms, `𝗣𝗔⁻`, induction, Modus Ponens, generalization), and `parse` (`ParseRec`, linking base-32 Polish token strings to DAG nodes) — with computable length
   $$\mathrm{dagProofLen}(P) = \sum_{t \in P.\mathrm{terms}} \mathrm{cost}(t) + |P.\mathrm{forms}| + |P.\mathrm{rws}| + |P.\mathrm{steps}| + |P.\mathrm{parse}|,$$
   where $\mathrm{cost}(t)$ charges $1 + \mathrm{varIdx}$ on variable leaves and $1$ on constants/`+`/`·` (so `{P | dagProofLen P ≤ k}` is strictly finite and exhaustively enumerated by `enumPADAG k`). Binary numerals `bnum k` take $O(\log_2 k)$ records, shared subformulas pay $O(1)$ per reuse, Modus Ponens concatenates two DAG proofs with exact $+1$ step cost (`dag_mp`: $a + b + 1$), and `proofSearchPA_iff_provable` proves exact equivalence between $\exists k,\, \mathrm{proofSearchPA}\;k\;\sigma = \mathsf{true}$ and `Foundation` provability `𝗣𝗔 ⊢ σ` (via cut-free `LK.Derivation.Canonical.hauptsatz` in [`DAGComplete.lean`](../SOA/Logic/ArithPA/DAGComplete.lean)). As a result, our entire `PolySigma1/` inner-necessitation compiler takes **~9,100 LoC** (>10× smaller than 96,000 LoC).

   Two explicit, intentional design choices in `checkDAGCore` ([`DAGProof.lean`](../SOA/Logic/ArithPA/DAGProof.lean)) deserve highlighting for logicians:
   - **(i) Rank-bounded `checkISigma1DAG` (`ISIGMA1_RANK_BOUND = 10`):** `checkISigma1DAG P σ` is defined as `checkDAGCore true P σ`, which enforces `f.sr ≤ 10 ∧ f.pr ≤ 10` (boolean-prenex quantifier alternation rank $\le 10$, where $\Delta_0$ formulas have rank $0$) on every formula node in `P.forms` and `fphi.sr ≤ 1` ($\Sigma_1$-induction) on induction steps (`rule = 8`). Because every `𝗣𝗔⁻` axiom has rank $\le 3$, every $\Sigma_1$-induction axiom has rank $\le 4$, and every `playsSent` and `boxOf` sentence has rank $\le 8$, cut-free `LK` completeness (`isigma1_complete_dag`) holds for all sentences of rank $\le 8$ without ever exceeding rank $10$. Simultaneously, every `checkISigma1DAG`-valid proof is **literally** a `checkPADAG`-valid `𝗣𝗔` proof of the exact same length (`checkISigma1DAG_implies_checkPADAG`), *and* rank $\le 10$ lets `𝗣𝗔` prove universal bounded consistency of `checkISigma1DAG` via a single $\Sigma_{10}$ partial truth predicate (`ConISigma1.lean`).
   - **(ii) Zero-overhead *ex falso* (`sf.tag == 1`):** In `checkDAGCore`, a valid proof whose final step derives `⊥` (`sf.tag == 1`) is accepted for any target sentence `σ` (`checkDAGCore_efq`) without requiring `σ`'s tokens to be parsed into `P.parse`. Since `𝗣𝗔` is classically sound (`⊥ → σ` is provable in `𝗣𝗔` and valid in `ℕ`), `proofSearchPA_iff_provable` and `proofSearchPA_sound_nat` hold identically; the only effect on proof lengths is that *ex falso* step overhead is $0$ rather than $O(|\sigma|)$ (which is why `naiveCDEPA_reduces_to_conPA` yields `∼ boxPA k ⊥` directly at $k$, while `SizedSystem.naive_con` in [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean) also proves the general $k - s(k)$ version with $O(|\sigma|)$ EFQ overhead).

3. **Open-Source Program Models (`Prog3` in [`Prog3Arith.lean`](../SOA/Agency/OpenSource/Prog3Arith.lean) and `Nat.Partrec.Code` in [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean)):**
   `Prog3` is a total, `100%` computable (`def`), `Primcodable` open-source AST with constructors `.const a`, `.eqOpp target th el`, `.searchPA k hyp th el`, and `.searchISigma1 k hyp th el`. Furthermore, [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean) compiles `Prog3` into Mathlib's Turing-complete `Nat.Partrec.Code` (`prog3ToCode`), proving universal unexploitability (`∀ opp : Nat.Partrec.Code`) against **all** partial recursive machines—including arbitrary halting opponents outside the `Prog3` image and diverging machines (`¬ (opp.eval ...).Dom`)!
   - **Existential threshold `∃ k_hat`:** Following Critch (2019, Theorem 3) and Duclaux et al. (2026, `.eventual`), `outcomeCDEPA_open_problem_10` and `stratifiedCDEPA_open_problem_10` prove $\exists \hat{k} \in \mathbb{N},\, \forall k \ge \hat{k}$ via `Filter.atTop` and `PolyBdd Nat.log2` (`SizedSystem.lob_atTop` and `SizedSystem.lob_subpoly` in [`BoundedLob.lean`](../SOA/Logic/BoundedLob.lean)) rather than optimizing concrete numerical constants.

### 4.3 Architecture of the Modal, First-Order `𝗣𝗔`, Open-Source & ZK Stack (~75k LoC)

| Module(s) | Approximate Size | Role in the Proof |
|---|---|---|
| [`SOA/Logic/ProvabilityLogic.lean`](../SOA/Logic/ProvabilityLogic.lean) | ~1.8k LoC | Modal $\mathsf{GL}$ Hilbert calculus, finite Kripke soundness/completeness, decidability (`decideGL`), constructive de Jongh–Sambin fixed points, `FairBot` equivalences |
| [`SOA/Logic/ModalAgents.lean`](../SOA/Logic/ModalAgents.lean) | ~2.5k LoC | Payorian `.ax_L`-free cooperation & non-Löbian separation, single-modal first-action obstruction (`gl_single_modal_cdeBot_impossibility_of_modD`), bimodal $\mathsf{CS}_2$ (`cs2_stratified_cdeBot_escape`, `canonical_stratified_fixedPoints_nontrivial`) |
| [`SOA/Logic/BoundedLob.lean`](../SOA/Logic/BoundedLob.lean) | ~2.2k LoC | Unified `SizedLang` / `SizedSystem` (`lob`, `lob_atTop`, `lob_self`, `mutual_lob`, `joint_lob`, `lob_subpoly`, `staggeredPolyBudget`), $G$-fair cooperation, `DUPOC`/`CUPOD` self-play, `Primrec`-verified `concreteDAGSystem` |
| [`SOA/Agency/OpenSource/CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean) | ~1.2k LoC | `Action3`, `epdPayoff`, abstract & concrete 4-part `CDEBot` theory (`SizedSystem.naive_con`, `SizedPair.stratified_cde`, `SizedPair.outcome_cde`, `SizedLadder` / `m_action_stratified_ladder`, `PudlakSizedSystem`, `concretePudlakSystem`) |
| [`SOA/Logic/ArithPA/SyntaxCode.lean`](../SOA/Logic/ArithPA/SyntaxCode.lean), [`BetaCRT.lean`](../SOA/Logic/ArithPA/BetaCRT.lean) | ~1.8k LoC | $O(\log_2 n)$ binary numerals `bnum`, prefix-free base-32 Polish coding `sentCode`, boolean-prenex rank `bpRank`, small-bit-length Gödel-$\beta$ CRT in every model $V \models I\Sigma_1$ |
| [`SOA/Logic/ArithPA/DAGProof.lean`](../SOA/Logic/ArithPA/DAGProof.lean) | ~6.3k LoC | Computable `PADAGProof`, `dagProofLen`, `checkPADAG`, `checkISigma1DAG`, `enumPADAG`, `proofSearchPA`, `proofSearchISigma1`, $1\times$ embedding, soundness, $+1$ Modus Ponens |
| [`SOA/Logic/ArithPA/InternalDAG.lean`](../SOA/Logic/ArithPA/InternalDAG.lean) | ~10.9k LoC | `SmallD0` bounded AST, flat Gödel-$\beta$ DAG verifier `validDAGBody`, `boxPA` / `boxISigma1`, standard-model adequacy `models_boxPA_iff`, polynomial witness re-packing |
| [`SOA/Logic/ArithPA/ConISigma1.lean`](../SOA/Logic/ArithPA/ConISigma1.lean) | ~4.3k LoC | Stratified partial satisfaction (`Delta0Sat`, `SigSat`, `PiSat`, `SatV`) over `HFS.Seq`, proving `𝗣𝗔 ⊢ ∀ m, ∼ boxISigma1 m ⊥` (`pa_proves_forall_not_boxISigma1_bot`) |
| [`SOA/Logic/ArithPA/DAGComplete.lean`](../SOA/Logic/ArithPA/DAGComplete.lean) | ~13.9k LoC | Monotonic `DAGBuilder`, quadratic Hilbert combinators, $O(\log_2 n)$ universal instantiation `checkDAGCore_all_elim_bnum_sharp`, cut-free `LK` completeness `pa_complete_dag` & `isigma1_complete_dag` |
| [`SOA/Logic/ArithPA/BoxBasics.lean`](../SOA/Logic/ArithPA/BoxBasics.lean), [`NumeralCode.lean`](../SOA/Logic/ArithPA/NumeralCode.lean) | ~1.4k LoC | `isigma1_inst_of_models`, `pa_proves_con_isigma1DAG` ($O(\log k)$ length!), `isigma1_bnumCode`, and internalized box laws (`isigma1_box_embed`, `isigma1_box_efq`, `isigma1_box_mono`, `isigma1_box_dist`) |
| [`SOA/Logic/ArithPA/ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean) | ~3.2k LoC | Unbounded rank-$\le 2$ `dagBoxPA`/`dagBoxISigma1`, explicit Gödel G1/G2 (`goedelISigma1_incompleteness` proving `𝗜𝚺₁ ⊊ 𝗣𝗔`), `GL` & `CS₂` arithmetic soundness, Guaspari–Solovay proof races (`proofRacePA`, `proofRaceByLenPA`, `pa_simultaneous_fairbot_symmetry_coop`) |
| [`SOA/Logic/ArithPA/PolySigma1.lean`](../SOA/Logic/ArithPA/PolySigma1.lean) + `PolySigma1/*` (20 modules) | ~9.1k LoC | Polynomial bounded inner necessitation (`boxCoreV_inner_nec` / `innerNecHyp`) across all models $V \models I\Sigma_1$ via Gödel-$\beta$ numeral banks, skeleton instantiation, and `SmallD0` loop compilation |
| [`SOA/Logic/ArithPA/BoundedPA.lean`](../SOA/Logic/ArithPA/BoundedPA.lean) | ~1.0k LoC | Arithmetized parametric diagonalization (`search_diag`), instantiating `boxSystem` and `boxPair` (`𝗜𝚺₁ ⊂ 𝗣𝗔`) as a `SizedPair`, `pa_parametric_bounded_lob`, `isigma1_parametric_bounded_lob` |
| [`SOA/Agency/OpenSource/Prog3Arith.lean`](../SOA/Agency/OpenSource/Prog3Arith.lean) | ~2.8k LoC | Bit-interleaving `bPair` in `𝗜𝚺₁`, computable `Prog3` / `HypTemplate` / `runProg3`, execution-table formula `playsSent`, adequacy `models_playsSent_iff`, rank-$\le 6$ branch specs |
| [`SOA/Agency/OpenSource/CDEBotPA.lean`](../SOA/Agency/OpenSource/CDEBotPA.lean), [`OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean) | ~2.2k LoC | `dupocPA`, `cupodPA`, `eupodPA`, `naiveCDEPA`, `stratifiedCDEPA`, `outcomeCDEPA`, `staggeredCDEPA`, `staggeredOutcomeCDEPA`, `naiveCDEPA_reduces_to_conPA`, `outcomeCDEPA_open_problem_10`, `stratifiedCDEPA_open_problem_10`, `staggeredOutcomeCDEPA_open_problem_10` |
| [`SOA/Agency/OpenSource/PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean) | ~3.2k LoC | `primrec₂_runProg3`, Kleene compiler `prog3ToCode` (`extractProg3_eq_some_iff`), all 4 parts of Open Problem 10 on `Nat.Partrec.Code` (`outcomeCDECode_open_problem_10`), `padCode_compiler_fragility` & `padCode_asymptotic_fragility` |
| [`SOA/Agency/Compaction/ArithmeticHippocampus.lean`](../SOA/Agency/Compaction/ArithmeticHippocampus.lean) | ~1.3k LoC | Computable Polish parser `parseSentFromCode`, `paProstheticAgent` (`checkPADAG` certificate verifier), `pa_prosthetic_hippocampus_theorem`, and `PASentenceBatch` compaction-vs-prosthetic separation (`pa_batch_separation_distinct_equations`) |
| [`SOA/Agency/Translucency/ZKProgramEquilibrium.lean`](../SOA/Agency/Translucency/ZKProgramEquilibrium.lean) | ~6.7k LoC | Oracle-free computable `naorVecCommitment`, `ROQueryTree` birthday bound, `naorCutAndChooseNIZK`, `roSalted_naor_two_round_binding_bound` & `two_round_extraction_binding_bound`, `primrec_natNaorVerifyCDE`, `naorCDEProtocol`, `zk_cdeBot_collapse`, `zk_cdeBot_compiler_invariant`, `zk_cdeBot_secret_safety` |

---

## References

- **M. Bárász, P. Christiano, B. Fallenstein, M. Herreshoff, P. LaVictoire, & E. Yudkowsky** (2014). *Robust Cooperation in the Prisoner's Dilemma: Program Equilibrium via Provability Logic*. `arXiv:1401.5577`.
- **T. Carlson** (1986). *Modal logics with several operators and provability interpretations*. *Israel Journal of Mathematics* 54(1), 14–24.
- **A. Critch** (2019). *A Parametric, Resource-Bounded Generalization of Löb's Theorem, and a Robust Cooperation Criterion for Open-Source Game Theory*. *Journal of Symbolic Logic* 84(4), 1368–1381 (`arXiv:1602.04184`).
- **A. Critch, M. Dennis, & S. Russell** (2022). *Cooperative and Uncooperative Institution Designs: Surprises and Problems in Open-Source Game Theory*. `arXiv:2208.07006`.
- **C. Duclaux, R. Formenti, P. Cobben, T. J. Zhang, B. Schölkopf, & Z. Jin** (2026). *Formalization, Transparency, and Collusion in Open-Source Game Theory*. `arXiv:2611.33193`.
- **H. Friedman** (1979). *On the consistency, completeness and correctness problems*. Unpublished manuscript, Ohio State University.
- **D. Guaspari & R. M. Solovay** (1979). *Rosser sentences*. *Annals of Mathematical Logic* 16(1), 81–99.
- **M. Naor** (1991). *Bit commitment using pseudorandomness*. *Journal of Cryptology* 4(2), 151–158.
- **P. Pudlák** (1986). *On the lengths of proofs of finitistic consistency statements in first order theories*. In *Logic Colloquium '84*, Studies in Logic and the Foundations of Mathematics, Vol. 120, pp. 165–196, North-Holland.
- **P. Pudlák** (2017). *Incompleteness in the finite domain*. *Bulletin of Symbolic Logic* 23(4), 405–441.
- **S. Saitou & M. Noguchi** (2026). *Mechanizing Gödel's Incompleteness Theorems and Provability Logic in Lean 4* (`FormalizedFormalLogic/Foundation`). `arXiv:2609.13780`.
- **C. Smoryński** (1985). *Self-Reference and Modal Logic*. Universitext, Springer-Verlag.
- **`transhumanist_atom_understander` & `orthonormal`** (2026). *The problem with modal agents is the first action*. LessWrong, December 2, 2026.
