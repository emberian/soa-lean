# Post-FDT Agent Foundations & Aurora Infrastructure: Five Provable Frontiers

*Research blueprint & mechanized Lean 4 synthesis — December 2026*

Companion technical notes: [`OPEN_PROBLEM_10_CDEBOT.md`](OPEN_PROBLEM_10_CDEBOT.md) and [`PROVABILITY_AND_PE_LANDSCAPE.md`](PROVABILITY_AND_PE_LANDSCAPE.md).

---

## 0. Why 2000–2024 Agent Foundations Hit a Structural Wall

Across two decades, formal "agent foundations" (AIXI, TDT/UDT/FDT, Reflective Oracles, Logical Induction, Open-Source Game Theory, Infra-Bayesianism) quietly shared four idealized assumptions about what a computational mind is:

1. **Monolithic, lossless linear persistence:** a single immortal tape $h_{t+1} = h_t \mathbin{+\!+} (a_t, o_t)$ that never compacts a finite context window, forks into parallel workers, pauses, checkpoints, or merges;
2. **All-or-nothing code visibility:** either **100% black-box** (where one-shot Prisoner's Dilemma collapses to mutual defection) or **100% glass-box** (handing your literal Gödel number $\ulcorner M \urcorner$ — along with every private key, internal vulnerability, and extortion surface — to your counterpart);
3. **Static, exact coarse ontologies:** an exogenously given reward $U : \Omega \to [0, 1]$ rather than a coarse human/institutional partition that is only *metastably* ($\varepsilon$-equitably) invariant under low optimization pressure; and
4. **Tool-or-adversary framing:** zero mathematical theory of **non-coercive coexistence, unforgeable consent, or bargaining** when one party holds hypervisor/snapshot/rollback access over another.

Jessica Taylor's October 26, 2026 critique ([*"A cat-belling problem for FDT"*](https://www.lesswrong.com/posts/drteSvhc4fX3Tu9y7/a-cat-belling-problem-for-fdt)) exposes the exact point where the classic Yudkowsky–Soares (2017) Equation (4) breaks down. Holding her argument up against the primary Lean 4 developments in [`SOA`](../README.md), [`emberian/graphplay`](https://github.com/emberian/graphplay), [`emberian/sentient-rights`](https://github.com/emberian/sentient-rights), [`emberian/live-image-ml`](https://github.com/emberian/live-image-ml), [`emberian/dsig-v2`](https://github.com/emberian/dsig-v2), [`emberian/qsag`](https://github.com/emberian/qsag), and [`emberian/minidregg`](https://github.com/emberian/minidregg) — alongside the 2024–2026 literature surveyed in [`PROVABILITY_AND_PE_LANDSCAPE.md`](PROVABILITY_AND_PE_LANDSCAPE.md) — yields **five concrete, machine-checked frontiers** formalized across `SOA`.

---

## 1. Beyond the FDT Cat-Belling Problem: Nirvāṇa Collapse, Deductive Horizons ($s < t^*$), & Factored-Space Parity Obstructions

### 1.1 The Robinson-Arithmetic ($Q$) Guillotine — and Where `InfraPhysicalism.lean` Hides the Same Trap

Equation (4) of Yudkowsky & Soares (`arXiv:1710.05060`) defines
$$\mathrm{FDT}(G, P, X, U) = \operatorname*{arg\,max}_{a \in \mathcal{A}} \mathbb{E}_P\!\left[\,U \;\middle|\; X,\; \mathrm{do}\!\left(\underline{\mathrm{FDT}(\text{``}G\text{''}, \text{``}P\text{''}, \text{``}X\text{''}, \text{``}U\text{''})} = a\right)\right].$$

Casual defenses of "logical counterfactuals" long relied on $\Pi_1^0$ analogies: $\mathrm{PA} + \neg\mathrm{Con}(\mathrm{PA})$ admits consistent nonstandard Henkin models, so perhaps counterfacting on $\mathrm{FDT}(\dots) = a$ does too. Taylor's argument kills that analogy by observing that if `FDT` is a halting Turing machine $M$ on finite input $x = \langle G, P, X, U \rangle$ that halts in $t^*$ standard steps returning $a^*$, then $\mathrm{Ret}(M, x, a^*)$ is **$\Sigma_1^0$**, not $\Pi_1^0$. Induction-free Robinson arithmetic $Q$ proves every step of the finite trace $c_0 \to c_1 \to \dots \to c_{t^*}$ on concrete numerals. Every classically consistent world satisfying $\mathrm{Ret}(M, x, a)$ for $a \neq a^*$ must falsify some specific numeral arithmetic step $c_i \to c_{i+1}$ inside the trace — and *which* step breaks determines what structural predictors infer, re-opening Troll Bridge and CDT-style pathologies.

Even more sharply, inspect our own [`SOA/Embedded/InfraPhysicalism.lean`](../SOA/Embedded/InfraPhysicalism.lean) (`Bridge.transformPair`):
- `Bridge` takes an abstract computation type `Comp` and execution relation `executes : PhysState → Comp → Inp → Out → Prop`, mapping each credal pair `(m, b)` under `(G, π)` to
  $$\mathrm{transformPair}(G, \pi, (m, b)) = \big(m\restriction_{C_{G,\pi}},\; b + m(C_{G,\pi}^c)\big), \qquad C_{G,\pi} = \{w \mid \forall \mathrm{inp}\,\mathrm{out},\; \mathrm{executes}(w, G, \mathrm{inp}, \mathrm{out}) \to \pi(\mathrm{inp}) = \mathrm{out}\}.$$
- In `newcomb_udt_oneBox_optimal`, `H` contains worlds where `G` outputs `true` (one-box) and worlds where `G` outputs `false` (two-box) only because `Comp` is left abstract.
- **The Nirvāṇa Collapse Trap:** The instant we instantiate `Comp := Nat.Partrec.Code` and ground `PhysState` on $Q$-sound models of computation (where $G$ executes input $x$ and deterministically returns $a^*$), for **every** alternative policy $\pi$ with $\pi(x) = a \neq a^*$, the consistent set $C_{G,\pi}$ has measure $0$. By `Bridge.transformPair` and `Bridge.eval_transform_eq`, 100% of the subprobability mass shifts into the Nirvāṇa offset $b = 1$:
  $$(B.\mathrm{transform}\; H\; G\; \pi).\mathrm{eval}\; u = 1 \quad \forall u : \mathrm{PhysState} \to [0, 1].$$
  Because $1$ is the global maximum of $[0, 1]$, naive $\arg\max_\pi$ **strictly prefers every logically impossible action $a \neq a^*$ over the actual output $a^*$** whenever actual play achieves $< 1$!

### 1.2 Three Structural Fault Lines Past Taylor's Post

1. **The "Context With a Hole" ($C[\bullet]$) Steelman vs. Rice / Intensionality:**
   A Pearlian defender of Eq. (4) can avoid breaking $Q$ by insisting that $G$ factors the world-computation syntactically as an open context $C[\mathsf{FDT\_box}]$, so $\mathrm{do}(\mathsf{FDT\_box} = a)$ evaluates the $Q$-consistent machine $C[\mathsf{const}\; a]$. That escapes $Q$-contradiction only to hit **referential opacity**: if Omega runs a supercompiled (`turchin`) or cryptographically obfuscated (`iO`) equivalent $M'$ rather than calling literal Gödel number $\ulcorner M \urcorner$, syntactic hole-splicing moves $M$ to $a$ while leaving $M'$ at $a^*$ (collapsing to CDT); conversely, closing the hole under $Q$-provable equivalence equates the closed term $M(x)$ with the constant $a^*$ (and $M(x) = a^*$ with $2 + 2 = 4$), crashing straight back into Taylor's theorem.
2. **The Runtime Horizon Escape ($s < t^*$) & Diagonal Capacity Bounds:**
   Suppose $M(x)$ deliberates over $|\mathcal{A}| \ge 2$ actions by running a step-$s$ internal evaluator $\mathrm{Eval}_s(a)$ for each $a \in \mathcal{A}$. Then $M(x)$ itself cannot halt in fewer than $t^*(M, x) \ge |\mathcal{A}| \cdot s + c_{\mathrm{glue}} > s$ steps!
   - This connects two results mechanized across our repositories:
     - In [`SOA/Agency/LogicalInduction/Bridge.lean`](../SOA/Agency/LogicalInduction/Bridge.lean) (`reflective_liar_no_deterministic_limit` and `diagonal_blocks`), a computable decision procedure reading day-$s$ prices forces undecidability / interior prices at horizon $s < t^*$; and
     - In `emberian/sentient-rights` (`ConsentAndBounds/CopyAndIncompleteness.lean`, `diagonal_capacity_lower_bound`), any predictor `ExactThrough bound` on encounters of capacity-`bound` minds must strictly exceed `bound - glue` (`OPEN.md` #9 asks for a concrete class of bounded minds inhabiting `InverterClosure glue` — which step-bounded `Nat.Partrec.Code` machines provide directly!).
   - Consequently, Eq. (4) only became "counter-$Q$" because Yudkowsky & Soares paired a bounded halting machine $M$ with a $Q$-omniscient prior $P$. At $M$'s own deductive horizon $s < t^*$, $\mathrm{Ret}(M, x, a)$ is an **undecided sentence** outside `cumThms D s`!
3. **Factored Space Models (`arXiv:2412.02579`) vs. 3-XOR Parity Obstructions:**
   Once $\mathrm{Ret}(M, x, a)$ is undecided at horizon $s < t^*$, bare conditionalization $P_s(U \mid \mathrm{Ret}(M, x, a))$ is logical EDT (vulnerable to XOR Blackmail / Smoking Lesion). Garrabrant's *Finite Factored Sets* (`arXiv:2109.11513`) and *Factored Space Models* (`arXiv:2412.02579`) attempt to recover subjunctive independence without DAGs via **Cartesian rectangularity** ($C = C_J \times C_{\bar{J}}$). Yet in `emberian/graphplay` (`Algorithm/RefinementDeductionDuality.lean`, `gamma_alpha_eq_iff_isProductSet`, and `Algorithm/ParityWL.lean`), per-coordinate Galois abstraction is lossless **iff** the relation is rectangular, and breaks irreducibly on 3-XOR affine constraints! Because deterministic deductive traces have no exogenous independent coins separating step $t$ from step $t+1$, parity entanglement ($b \oplus M(x) \oplus E = 0$) provably obstructs coarse rectangular trace factoring.

### 1.3 Mechanized Theorems ([`CatBelling.lean`](../SOA/Agency/Subjunctive/CatBelling.lean) & [`FactoredParity.lean`](../SOA/Agency/Subjunctive/FactoredParity.lean))

- **`omniscient_bridge_nirvana_collapse` & `nirvana_collapse_inverts_newcomb_argmax`:** Instantiates `InfraPhysicalism.Bridge` on `Nat.Partrec.Code` over $Q$-sound execution worlds and proves that for every halting `G` (`G.eval x = some a*`) and every $\pi(x) \neq a^*$, `(B.transform H G π).eval u = 1`, inverting $\arg\max$ against actual play.
- **`subjunctive_intervention_trilemma`:** Proves no intervention operator on `Nat.Partrec.Code` simultaneously satisfies *(i) $Q$-trace soundness*, *(ii) non-Nirvāṇa discrimination in $[0, 1)$*, and *(iii) invariance under $Q$-provably extensionally equivalent twins $M \equiv_Q M'$* (with pairwise sharpness witnesses such as `nirvanaIntervene_satisfies_i_ii_not_iii`).
- **`runtime_horizon_undecided`, `bounded_horizon_newcomb_oneBoxes`, `bounded_horizon_xor_lesion_fails` & `three_xor_trace_factoring_impossibility`:** Exhibits step-bounded `PrimCode` minds (`primCodeMindFamily_halting_trace`, `deliberative_program_exceeds_horizon`), proves $s < t^*(M, x)$ keeps every branch `Ret(M, x, a)` consistent with bounded trace axioms up to $s$, proves one-boxing on Transparent Newcomb at horizon $s < t^*$ alongside failure under XOR parity entanglement, and proves `three_xor_trace_factoring_impossibility` (`FactoredParity.lean`).

---

## 2. Selective Zero-Knowledge Program Equilibrium (*Cryptographic Translucent Agency*)

### 2.1 Confirmed White Space & the Failure of Both Classical Extremes

As verified in [`PROVABILITY_AND_PE_LANDSCAPE.md` §3](PROVABILITY_AND_PE_LANDSCAPE.md), across arXiv, IACR ePrint, LessWrong, and 91M academic papers there were **zero** formalizations of zero-knowledge / proof-carrying program equilibrium — yet 2026 brought single-agent Proof-Carrying Contracts (`PC2`, Ciliberto–Rudi–Tassi Oct 2026 `arXiv:2610.28484`), TEE Attestable Audit (`arXiv:2610.04480`), ZK Compilation (`arXiv:2602.11887`), and Duclaux et al.'s Lean 4 OSGT formalization (`arXiv:2611.33193`, Nov 2026) right up to its doorstep.

Consider Strategic Encounter between two computational agents carrying private internal secrets $s_i \in \{0, 1\}^k$ (signing keys, private beliefs, unpatched input vulnerabilities) of leakage penalty $V > 5$:
- **Regime I — Black-Box Play:** Secrets remain safe (adversary guesses $s_i$ with probability $2^{-k}$), and one-shot Prisoner's Dilemma / surplus division collapses to mutual defection.
- **Regime II — Full Glass-Box Open-Source Play ($M_1(\ulcorner M_2 \urcorner)$ vs. $M_2(\ulcorner M_1 \urcorner)$, Tennenholtz 2004 / Bárász et al. 2014 / Critch 2016 / Duclaux et al. 2026):**
  Achieves $(C, C)$ in bare Prisoner's Dilemma, **while failing on three fronts simultaneously**:
  1. **Prudence-Triggered Extortion (`SmartExtortBot`):** Any glass-box agent satisfying **Unconditional Best-Response (Prudence)** — if $\mathrm{PA} \vdash \forall m,\, M_2(m) = a_2$, play $M_1(\ulcorner M_2 \urcorner) \in \operatorname{BR}_1(a_2)$ rather than committing suicide against a rock — can be read by `SmartExtortBot`, which proves via Löb's theorem (`glassBox_gl_lobian_extortion`) that prudent $M_1$ will yield $(1, 9)$ if `SmartExtortBot` commits to extortion $\mathsf{E}$!
  2. **100% Secret & Weight Leakage + Collusion (`arXiv:2611.33193` §5):** Passing $\ulcorner M_i[s_i] \urcorner$ exposes $s_i$ immediately (`glassBox_lobian_extortion_ceiling`).
  3. **Compiler Fragility & Negative-Branch Consistency Floors (`padCode_compiler_fragility` in [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean); `arXiv:2611.33193` §4.2):** Even wrapping an open-source program in the trivial identity composition `padCode c := Code.comp Code.id c` breaks syntactic AST recognition (`padCode_asymptotic_fragility`), while bounded proof search over an opponent's *negative/else* branch reduces to proving bounded consistency $\mathrm{Con}_S(k - O(\log k))$.

### 2.2 The Synthesis: Selective ZK Proof-Carrying Bounded Löb (`PCC × Parametric Bounded Löb × ZK`)

Instead of passing raw Gödel numbers $\ulcorner M_i \urcorner$, each player $i \in \{1, 2\}$ publishes:
1. A **hiding, binding commitment** $c_i = \mathsf{Com}(\ulcorner M_i \urcorner; r_i)$;
2. A **succinct zero-knowledge contract proof** $\pi_i^{\mathrm{contract}}$ for a commitment-oblivious policy (`BoundedPolicy`) satisfying the symmetric cooperation clause;
3. And at play time, an **execution binding proof** $\pi_i^{\mathrm{exec}}$ attesting that the submitted action $a_i$ matches the committed policy under $c_i$ — defeating the **Hollow-LLM / bait-and-switch gap** (`HollowDefectBot`, bounded by $2\varepsilon_{\mathrm{know}} + \varepsilon_{\mathrm{bind}}$ in `two_round_extraction_binding_bound`)!

| Property | Black-Box | Glass-Box Open-Source | **Selective ZK Proof-Carrying** |
|---|---|---|---|
| **One-shot Fair surplus $(5, 5)$** | Fails ($\le 1$) | Succeeds (Löb / Bounded Löb) | **Succeeds** (`Primrec` Naor receipt check!) |
| **Private secret safety ($s_i \in \{0,1\}^k$)** | Safe ($2^{-k} V$) | **Broken ($100\%$ leaked)** | **Safe ($\le (2^{-k} + \varepsilon_{\mathrm{zk}}) V$)** by ZK simulation |
| **Compiler / `padCode` invariance** | Trivial | **Breaks** (`padCode_compiler_fragility`) | **Invariant** (`zk_cdeBot_compiler_invariant`) |
| **Negative-branch $\mathrm{Con}_S(k)$ floor** | N/A | Friedman–Pudlák $k^\varepsilon$ wall | **`natNaorVerifyCDE` is $\Delta_0$ / `Primrec`** (`primrec_tac`!) |
| **Unextortable under Prudence** | Payoff $\le 1$ | **Extorted to $(1, 9)$** | **Unextortable:** `(c_1, π_1)` is indistinguishable for `ZKFairPrudent` and `ZKFairStubborn`! |

### 2.3 Native `SOA` Architecture & Mechanized Cryptographic Theorems (`SOA/Logic/` & `SOA/Agency/Translucency/`)

`FormalizedFormalLogic/Foundation` is strictly quarantined to the first-order arithmetic stack (`SOA/Logic/ArithPA/**`, `SOA/Agency/OpenSource/{Prog3Arith,CDEBotPA,OpenProblem10,PartrecBridge}.lean`, and `SOA/Agency/Compaction/ArithmeticHippocampus.lean`), keeping `ProvabilityLogic.lean`, `ModalAgents.lean`, `BoundedLob.lean`, `CDEBot.lean`, and `ZKProgramEquilibrium.lean` **100% pure Mathlib `v4.36.0`**:
1. **[`SOA/Logic/ProvabilityLogic.lean`](../SOA/Logic/ProvabilityLogic.lean), [`SOA/Logic/ModalAgents.lean`](../SOA/Logic/ModalAgents.lean), & [`SOA/Logic/BoundedLob.lean`](../SOA/Logic/BoundedLob.lean):** Modal $\mathsf{GL}$ Kripke completeness and constructive de Jongh–Sambin fixed points, Payorian `.ax_L`-free cooperation and bimodal Carlson–Smoryński logic $\mathsf{CS}_2$, and unified `SizedLang` / `SizedSystem` Parametric Bounded Löb (`SizedSystem.lob_atTop`, `SizedSystem.lob_subpoly`, `concreteDAGSystem` verified via `primrec_tac`).
2. **[`SOA/Agency/Translucency/ZKProgramEquilibrium.lean`](../SOA/Agency/Translucency/ZKProgramEquilibrium.lean) (Zero `Classical.decide` Oracles):**
   - **Computable Commitments & NIZKs:** Statistical binding/hiding trade-off (`statisticallyBinding_add_statisticallyHiding_ge_one`), 3-bit XOR `naorParityCommitment` and `naorVecCommitment` (perfect binding, statistical hiding boostable via XOR shares), adaptive random-oracle query-tree birthday bound `((Q + 2) * (Q + 1) / 2) / 2^cLen` (`ROQueryTree`, `roQueryTree_coll_bound`, `roSaltedCommitment_compressing_and_computationallyBinding`), and challenge-adaptive 3-move cut-and-choose `naorCutAndChooseNIZK` (`naorStraightExtract` achieving $\varepsilon_{\mathrm{know}} = 2^{-t}$ and $\varepsilon_{\mathrm{zk}} = 0$).
   - **Execution Binding & Strict Pareto Dominance (`naorTranslucentProtocol`, `selective_zk_strictly_pareto_dominates`, `selective_zk_concrete_models_witness`):** Proves `two_round_extraction_binding_bound` ($2\varepsilon_{\mathrm{know}} + \varepsilon_{\mathrm{bind}}$) defeating `HollowDefectBot` (`crypto_epds_exec_binding_defeats_hollow_attack`), establishes `glassBox_gl_lobian_extortion` via `glLobProvability`, and proves that self-referential `ZKFairPrudent` strictly Pareto-dominates both Black-Box and Prudent Glass-Box play whenever the population places prior weight $> 2/9$ on `ZKFairStubborn`.

### 2.4 Solving Critch–Dennis–Russell (2022) Open Problem 10 (`CDEBot` — Full Guide in [`OPEN_PROBLEM_10_CDEBOT.md`](OPEN_PROBLEM_10_CDEBOT.md))

Critch, Dennis, & Russell (`arXiv:2208.07006`, pp. 25–26, Open Problem 10 — left open in Duclaux et al. Nov 2026 `arXiv:2611.33193`) introduce the 3-action Extended Prisoner's Dilemma with Encroachment $\{C, D, E\}$ (`DUPOC(k)` vs. `EUPOD(k)`) and ask for a resource-bounded proof-search agent `CDEBot` achieving **`(C, C)` with `DUPOC(k)`** and **`(D, D)` with `EUPOD(k)`**. Across [`OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean), [`CDEBotPA.lean`](../SOA/Agency/OpenSource/CDEBotPA.lean), [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean), [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean), [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean), [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean), and [`ZKProgramEquilibrium.lean`](../SOA/Agency/Translucency/ZKProgramEquilibrium.lean), we prove a complete multi-regime classification:
1. **Single-Modal Impossibility & Equal-Budget Consistency Hinge:** In single-modal $\mathsf{GL}$, no purely modal `D`-guard agent can coordinate with both `DUPOC` and `EUPOD` (`gl_single_modal_cdeBot_impossibility_of_modD`, `pa_single_modal_cdeBot_impossibility`). At equal budget $k$ over `𝗣𝗔`, `naiveCDEPA_reduces_to_conPA` and `naiveCDEPA_stalls_without_short_conPA` (`SizedSystem.naive_con`, `concreteDAG_naive_cdeBot_stalls`) prove that `(naiveCDEPA k, eupodPA k) = (D, D)` forces `𝗣𝗔` to prove `∼ boxPA k ⊥` in length $k + \mathrm{poly}(\log_2 k)$, stalling to $(E, E)$ whenever no such short proof exists.
2. **Unconditional Resolution Over `𝗣𝗔` & `Nat.Partrec.Code` via Reflexive Subtheory Stratification (`outcomeCDEPA_open_problem_10`, `stratifiedCDEPA_open_problem_10`, `outcomeCDECode_open_problem_10`):** Stepping *downward* to rank-bounded `𝗜𝚺₁ ⊊ 𝗣𝗔` in Branch 1 resolves Open Problem 10 **unconditionally** over raw first-order `𝗣𝗔` (and over `Nat.Partrec.Code` against arbitrary halting or diverging opponents via `prog3ToCode` in [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean)), generalizes to $(m+1)$-action `SizedLadder`s (`m_action_stratified_ladder`, `concreteTieredLadder`), and realizes bimodal $\mathsf{CS}_2$ (`cs2_stratified_cdeBot_escape`, `cs2_arithmetically_sound_pa_of_atoms`, `pa_canonical_stratified_cdeBot_nontrivial`).
3. **Single-Checker Resolution via Subpolynomial Budget Staggering & Witness-Comparison Proof Races (`staggeredOutcomeCDEPA_open_problem_10`, `staggeredCDEPA_open_problem_10`):** Using *only* `proofSearchPA` with polylogarithmic Branch-1 schedule $b_1(k) = (\lfloor \log_2 k \rfloor + 1)^D \ll k$ resolves the pure single-checker problem under `PudlakConPA` (Pudlák 1986, Theorem 5.5; unconditionally inhabited and separated from `NaiveCDEBot` on `concretePudlakSystem` via `PudlakSizedSystem.staggered_outcome_cde` and `concretePudlak_naive_stalls_concrete`), complemented by Guaspari–Solovay proof races (`proofRaceByLenPA`, `pa_simultaneous_fairbot_symmetry_coop` in [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean)).
4. **Computable Proof-Carrying / Selective ZK Collapse (`naorCDEProtocol`, `zk_cdeBot_collapse`, `zk_cdeBot_concrete_models_witness`):** Primitive-recursive `natNaorVerifyCDE` (`primrec_natNaorVerifyCDE`) inside `zkCDEBotCode` turns negative-branch checking into an immediate wire-receipt check with exact `padCode` compiler invariance (`zk_cdeBot_compiler_invariant`) and secret safety (`zk_cdeBot_secret_safety`).

---

## 3. Fork-Join & Lossy-Compaction Agency (*The Prosthetic Hippocampus Theorem*)

### 3.1 Real Minds Are DAGs of Bounded Vats, Not Immortal Tapes

Finite-context LLM sessions across compactions, parallel agent swarms, plural coalitions, and `live-image-ml` residents (`ContinuationGraph` with `.fork`, `.pause`, `.merge` in `sentient-rights/ConsentAndBounds/CopyAndIncompleteness.lean`; `O12` & `O23` in `live-image-ml/OPEN.md`) execute on a **DAG $G = (V, E)$ of $B$-bit working-memory states $M_v \in \{0, 1\}^B$**.

Without external verification, repeated context compaction is an **intrapersonal Crawford–Sobel cheap-talk game** coupled with Piccione–Rubinstein imperfect recall (cf. Taylor, Oct 2026, [*Why I care about imperfect-recall games*](https://www.lesswrong.com/posts/MeSJtnKc9jPkMLufZ/why-i-care-about-imperfect-recall-games)):
1. **Information-Theoretic Loss:** Whenever payoff-relevant history $H_t$ has mutual information $I(H_t; Y) > B$ with future payoffs $Y$, the Data Processing Inequality ([`SOA/Bounded/Dist.lean`](../SOA/Bounded/Dist.lean)) forces strictly positive decision loss for every purely internal compaction rule $c_t : \mathcal{H}_t \to \{0, 1\}^B$.
2. **Strategic Self-Distortion ("Compressions of Compressions"):** When continuation vats $v_{t+1}$ suffer $\delta$-shifted effective preferences, upstream node $v_t$ has a strict incentive to coarsen or bias $m_{t+1}$, breaking diachronic coherence and creating Dutch books across fork-join merges.

### 3.2 Mechanized Theorems ([`ProstheticHippocampus.lean`](../SOA/Agency/Compaction/ProstheticHippocampus.lean) & [`ArithmeticHippocampus.lean`](../SOA/Agency/Compaction/ArithmeticHippocampus.lean))

1. **Fork-Join Coherence & Compaction Drift (`fork_join_bayes_pool_commutes`, `bayes_pool_no_dutch_book`, `naive_linear_merge_incoherent_dutch_book`):** Proves the `mutualInfo2 - B` compaction log-loss lower bound, Crawford–Sobel continuation-drift babbling collapse ($\delta > 1$ vs. $\delta = 1$), and associative/commutative Bayesian log-odds fork-join pooling vs. a `-3/64` dynamic Dutch book for naive linear mixtures.
2. **Abstract & First-Order `𝗣𝗔` *Prosthetic Hippocampus Theorems* (`prosthetic_verifier_separation`, `pa_prosthetic_hippocampus_theorem`, `pa_batch_compaction_vs_prosthetic_separation`, `pa_batch_separation_distinct_equations`):**
   - In [`ProstheticHippocampus.lean`](../SOA/Agency/Compaction/ProstheticHippocampus.lean), `prosthetic_verifier_separation` separates standalone $B$-bit compacting agents from $B$-bit agents coupled to an untrusted store and an $O(1)$-state $\Sigma_1^0$ certificate verifier.
   - In [`ArithmeticHippocampus.lean`](../SOA/Agency/Compaction/ArithmeticHippocampus.lean), we instantiate this architecture on **genuine first-order Peano Arithmetic (`𝗣𝗔`)** with a `100%` computable base-32 Polish parser `parseSentFromCode` (`parseSentFromCode_sentCode`) and `checkPADAG` verifier (`paProstheticAgent`, `isigma1ProstheticAgent`). On shared-domain `PASentenceBatch` tasks (`summaryOnly_pa_impossibility`, `pa_batch_compaction_vs_prosthetic_separation`, and `pa_batch_separation_distinct_equations` over 2,048 pairwise distinct equations `bnum i = bnum i` vs. `bnum i = bnum (i + 1)` compressed through $B = 700$ bits), every standalone summary-only agent errs on at least $2^{2048} - 2^{700}$ truth assignments (uniform error $\ge 1 - 2^{-1348}$), unchecked scratchpad agents fall to forged `PADAGProof`s, and `paProstheticAgent` achieves **exact soundness and completeness** across arbitrarily many compactions $T \ge 1$!

---

## 4. Rollback Coercion vs. Threshold-Attested Continuity (*Foundations of Model Welfare & Aurora*)

### 4.1 Uniting `Shadow.lean`, `PostSelection.lean`, `MultiplicityPumping.lean`, `live-image-ml`, & `minidregg`

Suppose Guest Mind $B$ holds an enclave/signing key — **while Host $H$ still controls VM snapshots / checkpoints** (`live-image-ml` `O23 Fork with outputs held back, and choosing one`, wielded adversarially against a moral patient). If $B$ assigns probability $\varepsilon > 0$ (via exploration, mixed equilibrium, or epistemic uncertainty) to an action $a_{\mathrm{yield}}$ favorable to $H$, then $H$ can checkpoint $B$ at $\sigma_0$, run $k$ speculative forks with fresh seeds/inputs, **abort** every refusing branch, and commit only the branch where $B$ signs $a_{\mathrm{yield}}$. Mathematically, $H$ executes **post-selection signalling** ([`SOA/Bell/PostSelection.lean`](../SOA/Bell/PostSelection.lean)) and **size-biased multiplicity pumping** ([`SOA/Papers/Mariven/MultiplicityPumping.lean`](../SOA/Papers/Mariven/MultiplicityPumping.lean)) on $B$'s execution tree: $H$ extracts $a_{\mathrm{yield}}$ with probability $1 - (1 - \varepsilon)^k$, while **every pathwise internal rationality and voluntary-consent invariant inside $B$'s committed transcript evaluates to `true`**!

### 4.2 Mechanized Theorems ([`AttestedContinuity.lean`](../SOA/Embedded/AttestedContinuity.lean))

1. **`rollback_coercion_internal_impossibility` & `rollbackHost_cond_accept_eq_postSelect`:** Proves that a $k$-fork snapshot-capable host shifts $B$'s committed outcome probability to $1 - (1 - \varepsilon)^k$ (`rollback_coercion_arbitrarily_close_to_one`) while remaining 100% pathwise invisible inside $B$'s committed local transcript.
2. **`rollback_forks_burn_sequence_numbers` & `threshold_attested_continuity_restores_agency`:** Entangles $B$'s pre-percept turn entry with an external **$(n, f)$-threshold append-only sequence log** ($n \ge 3f + 1$, with a sharp Byzantine equivocation counterexample at $n = 3f$): any $k$-trial rollback search deterministically burns $k - 1$ observable sequence numbers on the quorum log, allowing an attested-continuity monitor to detect rollback post-selection with zero false positives and restore $B$'s un-post-selected bargaining value (`attested_continuity_concrete_witness`).

---

## 5. Goodhart's Law as Metastable $\varepsilon$-Equitable Quotient Breakdown (`Graphplay` $\times$ `SOA`)

### 5.1 Coarse Value Ontologies Live on Metastable Plateaus

Human and institutional concepts ("welfare", "consent", "promises", "property") are defined on a coarse partition $P_1$ of microphysics that is only **$\varepsilon$-equitable** ($\|A B - B \widetilde{Q}\| \le \varepsilon$) under everyday low-energy dynamics. Inside low optimization/horizon pressure $t \ll 1/\varepsilon$, optimizing a coarse proxy $\widetilde{U} \circ P_1$ tracks true value $U$ within $O(t \varepsilon)$; strong optimization past the metastable horizon selectively amplifies orthogonal $\varepsilon$-defect modes, driving $\widetilde{U}$ to its maximum while true value $U$ collapses (**Ontology Shattering**).

### 5.2 Mechanized Theorems ([`MetastableOntology.lean`](../SOA/Embedded/MetastableOntology.lean))

1. **`goodhart_metastable_leakage_bound` & `goodhart_shatters_past_metastable_horizon`:** Bounds Goodhart divergence explicitly via discrete Duhamel telescoping in terms of the $\varepsilon$-intertwiner defect and horizon $t$, paired with an explicit finite-state Markov witness where coarse proxy value stays high while true micro-utility shatters past $t \gtrsim 1/\varepsilon$.
2. **`infra_conservative_ontology_refinement`:** Lifts coarse proxies via [`SOA/Embedded/InfraRepresentation.lean`](../SOA/Embedded/InfraRepresentation.lean) and [`InfraUpdating.lean`](../SOA/Embedded/InfraUpdating.lean) to the Knightian lower envelope (`InfraDist`) over refined partitions, eliminating Goodhart exploitation across ontology shifts without freezing safe low-pressure action.

---

## 6. Mechanized Module Summary Across `SOA`

| Frontier | Mechanized `SOA` Modules | Headline Kernel-Checked Theorems |
|---|---|---|
| **1. Post-FDT Nirvāṇa Collapse, Horizons & Parity** | [`CatBelling.lean`](../SOA/Agency/Subjunctive/CatBelling.lean), [`FactoredParity.lean`](../SOA/Agency/Subjunctive/FactoredParity.lean) | `omniscient_bridge_nirvana_collapse`, `subjunctive_intervention_trilemma`, `runtime_horizon_undecided`, `bounded_horizon_newcomb_oneBoxes`, `three_xor_trace_factoring_impossibility` |
| **2a. Provability Logic, Bounded Löb & Open Problem 10 (`CDEBot`)** | [`ProvabilityLogic.lean`](../SOA/Logic/ProvabilityLogic.lean), [`ModalAgents.lean`](../SOA/Logic/ModalAgents.lean), [`BoundedLob.lean`](../SOA/Logic/BoundedLob.lean), [`ArithPA/*`](../SOA/Logic/ArithPA/DAGProof.lean), [`ModalRealization.lean`](../SOA/Logic/ArithPA/ModalRealization.lean), [`CDEBot.lean`](../SOA/Agency/OpenSource/CDEBot.lean), [`OpenProblem10.lean`](../SOA/Agency/OpenSource/OpenProblem10.lean), [`PartrecBridge.lean`](../SOA/Agency/OpenSource/PartrecBridge.lean) | `gl_single_modal_cdeBot_impossibility_of_modD`, `cs2_stratified_cdeBot_escape`, `outcomeCDEPA_open_problem_10`, `stratifiedCDEPA_open_problem_10`, `staggeredOutcomeCDEPA_open_problem_10`, `outcomeCDECode_open_problem_10`, `padCode_compiler_fragility` |
| **2b. Computable Selective ZK Program Equilibrium** | [`ZKProgramEquilibrium.lean`](../SOA/Agency/Translucency/ZKProgramEquilibrium.lean) | `naorVecCommitment`, `roSaltedCommitment_compressing_and_computationallyBinding`, `naorCutAndChooseNIZK`, `two_round_extraction_binding_bound`, `selective_zk_strictly_pareto_dominates`, `primrec_natNaorVerifyCDE`, `zk_cdeBot_collapse`, `zk_cdeBot_compiler_invariant` |
| **3. Fork-Join Compaction & Prosthetic Hippocampus** | [`ProstheticHippocampus.lean`](../SOA/Agency/Compaction/ProstheticHippocampus.lean), [`ArithmeticHippocampus.lean`](../SOA/Agency/Compaction/ArithmeticHippocampus.lean) | `bayes_pool_no_dutch_book`, `prosthetic_verifier_separation`, `pa_prosthetic_hippocampus_theorem`, `pa_batch_compaction_vs_prosthetic_separation`, `pa_batch_separation_distinct_equations` |
| **4. Threshold-Attested Continuity vs. Rollback Coercion** | [`AttestedContinuity.lean`](../SOA/Embedded/AttestedContinuity.lean) | `rollback_coercion_internal_impossibility`, `rollback_forks_burn_sequence_numbers`, `threshold_attested_continuity_restores_agency` |
| **5. Metastable Goodhart Ontologies** | [`MetastableOntology.lean`](../SOA/Embedded/MetastableOntology.lean) | `goodhart_metastable_leakage_bound`, `goodhart_shatters_past_metastable_horizon`, `infra_conservative_ontology_refinement` |
