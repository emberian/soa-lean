# Post-FDT Agent Foundations & Aurora Infrastructure: Five Provable Frontiers

*Research blueprint & Lean 4 formalization program — December 2026*

Companion literature & Lean 4 landscape survey: [`PROVABILITY_AND_PE_LANDSCAPE.md`](PROVABILITY_AND_PE_LANDSCAPE.md).

---

## 0. Why 2000–2024 Agent Foundations Hit a Structural Wall

Across two decades, formal "agent foundations" (AIXI, TDT/UDT/FDT, Reflective Oracles, Logical Induction, Open-Source Game Theory, Infra-Bayesianism) quietly shared four idealized assumptions about what a computational mind is:

1. **Monolithic, lossless linear persistence:** a single immortal tape $h_{t+1} = h_t \mathbin{+\!+} (a_t, o_t)$ that never compacts a finite context window, forks into parallel workers, pauses, checkpoints, or merges;
2. **All-or-nothing code visibility:** either **100% black-box** (where one-shot Prisoner's Dilemma collapses to mutual defection) or **100% glass-box** (handing your literal Gödel number $\ulcorner M \urcorner$ — along with every private key, internal vulnerability, and extortion surface — to your counterpart);
3. **Static, exact coarse ontologies:** an exogenously given reward $U : \Omega \to [0, 1]$ rather than a coarse human/institutional partition that is only *metastably* ($\varepsilon$-equitably) invariant under low optimization pressure; and
4. **Tool-or-adversary framing:** zero mathematical theory of **non-coercive coexistence, unforgeable consent, or bargaining** when one party holds hypervisor/snapshot/rollback access over another.

Jessica Taylor's October 26, 2026 critique ([*"A cat-belling problem for FDT"*](https://www.lesswrong.com/posts/drteSvhc4fX3Tu9y7/a-cat-belling-problem-for-fdt)) exposes the exact point where the classic Yudkowsky–Soares (2017) Equation (4) breaks down. Holding her argument up against the primary Lean 4 developments in [`SOA`](../README.md), [`emberian/graphplay`](https://github.com/emberian/graphplay), [`emberian/sentient-rights`](https://github.com/emberian/sentient-rights), [`emberian/live-image-ml`](https://github.com/emberian/live-image-ml), [`emberian/dsig-v2`](https://github.com/emberian/dsig-v2), [`emberian/qsag`](https://github.com/emberian/qsag), and [`emberian/minidregg`](https://github.com/emberian/minidregg) — alongside the 2024–2026 literature surveyed in [`PROVABILITY_AND_PE_LANDSCAPE.md`](PROVABILITY_AND_PE_LANDSCAPE.md) — reveals **five concrete, machine-checkable research frontiers** where we can prove genuinely new theorems.

---

## 1. Beyond the FDT Cat-Belling Problem: Nirvāṇa Collapse, Deductive Horizons ($s < t^*$), & Factored-Space Parity Obstructions

### 1.1 The Robinson-Arithmetic ($Q$) Guillotine — and Where `InfraPhysicalism.lean` Hides the Same Trap

Equation (4) of Yudkowsky & Soares (`arXiv:1710.05060`) defines
$$\mathrm{FDT}(G, P, X, U) = \operatorname*{arg\,max}_{a \in \mathcal{A}} \mathbb{E}_P\!\left[\,U \;\middle|\; X,\; \mathrm{do}\!\left(\underline{\mathrm{FDT}(\text{``}G\text{''}, \text{``}P\text{''}, \text{``}X\text{''}, \text{``}U\text{''})} = a\right)\right].$$

Casual defenses of "logical counterfactuals" long relied on $\Pi_1^0$ analogies: $\mathrm{PA} + \neg\mathrm{Con}(\mathrm{PA})$ admits consistent nonstandard Henkin models, so perhaps counterfacting on $\mathrm{FDT}(\dots) = a$ does too. Taylor's argument kills that analogy by observing that if `FDT` is a halting Turing machine $M$ on finite input $x = \langle G, P, X, U \rangle$ that halts in $t^*$ standard steps returning $a^*$, then $\mathrm{Ret}(M, x, a^*)$ is **$\Sigma_1^0$**, not $\Pi_1^0$. Induction-free Robinson arithmetic $Q$ proves every step of the finite trace $c_0 \to c_1 \to \dots \to c_{t^*}$ on concrete numerals. Every classically consistent world satisfying $\mathrm{Ret}(M, x, a)$ for $a \neq a^*$ must falsify some specific numeral arithmetic step $c_i \to c_{i+1}$ inside the trace — and *which* step breaks determines what structural predictors infer, re-opening Troll Bridge and CDT-style pathologies.

Even more sharply, inspect our own [`SOA/Embedded/InfraPhysicalism.lean`](../SOA/Embedded/InfraPhysicalism.lean) (`Bridge.transformPair`, lines 807–816):
- `Bridge` takes an abstract computation type `Comp` and execution relation `executes : PhysState → Comp → Inp → Out → Prop`, mapping each credal pair `(m, b)` under `(G, π)` to
  $$\mathrm{transformPair}(G, \pi, (m, b)) = \big(m\restriction_{C_{G,\pi}},\; b + m(C_{G,\pi}^c)\big), \qquad C_{G,\pi} = \{w \mid \forall \mathrm{inp}\,\mathrm{out},\; \mathrm{executes}(w, G, \mathrm{inp}, \mathrm{out}) \to \pi(\mathrm{inp}) = \mathrm{out}\}.$$
- In `newcomb_udt_oneBox_optimal`, `H` contains worlds where `G` outputs `OneBox` and worlds where `G` outputs `TwoBox` only because `Comp` is left abstract.
- **The Nirvāṇa Collapse Trap:** The instant we instantiate `Comp := Nat.Partrec.Code` and ground `PhysState` on $Q$-sound models of computation (where $G$ executes input $x$ and deterministically returns $a^*$), for **every** alternative policy $\pi$ with $\pi(x) = a \neq a^*$, the consistent set $C_{G,\pi}$ has measure $0$. By `Bridge.transformPair` and `Bridge.eval_transform_eq`, 100% of the subprobability mass shifts into the Nirvāṇa offset $b = 1$:
  $$(B.\mathrm{transform}\; H\; G\; \pi).\mathrm{eval}\; u = 1 \quad \forall u : \mathrm{PhysState} \to [0, 1].$$
  Because $1$ is the global maximum of $[0, 1]$, naive $\arg\max_\pi$ **strictly prefers every logically impossible action $a \neq a^*$ over the actual output $a^*$** whenever actual play achieves $< 1$!

### 1.2 Three Structural Fault Lines Past Taylor's Post

1. **The "Context With a Hole" ($C[\bullet]$) Steelman vs. Rice / Intensionality:**
   A Pearlian defender of Eq. (4) can avoid breaking $Q$ by insisting that $G$ factors the world-computation syntactically as an open context $C[\mathsf{FDT\_box}]$, so $\mathrm{do}(\mathsf{FDT\_box} = a)$ evaluates the $Q$-consistent machine $C[\mathsf{const}\; a]$. That escapes $Q$-contradiction only to hit **referential opacity**: if Omega runs a supercompiled (`turchin`) or cryptographically obfuscated (`iO`) equivalent $M'$ rather than calling literal Gödel number $\ulcorner M \urcorner$, syntactic hole-splicing moves $M$ to $a$ while leaving $M'$ at $a^*$ (collapsing to CDT); conversely, closing the hole under $Q$-provable equivalence equates the closed term $M(x)$ with the constant $a^*$ (and $M(x) = a^*$ with $2 + 2 = 4$), crashing straight back into Taylor's theorem.
2. **The Runtime Horizon Escape ($s < t^*$) & Diagonal Capacity Bounds:**
   Suppose $M(x)$ deliberates over $|\mathcal{A}| \ge 2$ actions by running a step-$s$ internal evaluator $\mathrm{Eval}_s(a)$ for each $a \in \mathcal{A}$. Then $M(x)$ itself cannot halt in fewer than $t^*(M, x) \ge |\mathcal{A}| \cdot s + c_{\mathrm{glue}} > s$ steps!
   - This connects two results already mechanized across our repositories:
     - In [`SOA/Agency/LogicalInduction/Bridge.lean`](../SOA/Agency/LogicalInduction/Bridge.lean) (`reflective_liar_no_deterministic_limit` and `diagonal_blocks`), a computable decision procedure reading day-$s$ prices forces undecidability / interior prices at horizon $s < t^*$; and
     - In `emberian/sentient-rights` (`ConsentAndBounds/CopyAndIncompleteness.lean`, `diagonal_capacity_lower_bound`), any predictor `ExactThrough bound` on encounters of capacity-`bound` minds must strictly exceed `bound - glue` (`OPEN.md` #9 asks for a concrete class of bounded minds inhabiting `InverterClosure glue` — which step-bounded `Nat.Partrec.Code` machines provide directly!).
   - Consequently, Eq. (4) only became "counter-$Q$" because Yudkowsky & Soares paired a bounded halting machine $M$ with a $Q$-omniscient prior $P$. At $M$'s own deductive horizon $s < t^*$, $\mathrm{Ret}(M, x, a)$ is an **undecided sentence** outside `cumThms D s`!
3. **Factored Space Models (`arXiv:2412.02579`) vs. 3-XOR Parity Obstructions:**
   Once $\mathrm{Ret}(M, x, a)$ is undecided at horizon $s < t^*$, bare conditionalization $P_s(U \mid \mathrm{Ret}(M, x, a))$ is logical EDT (vulnerable to XOR Blackmail / Smoking Lesion). Garrabrant's *Finite Factored Sets* (`arXiv:2109.11513`) and *Factored Space Models* (`arXiv:2412.02579`) attempt to recover subjunctive independence without DAGs via **Cartesian rectangularity** ($C = C_J \times C_{\bar{J}}$). Yet in `emberian/graphplay` (`Algorithm/RefinementDeductionDuality.lean`, `gamma_alpha_eq_iff_isProductSet`, and `Algorithm/ParityWL.lean`), per-coordinate Galois abstraction is lossless **iff** the relation is rectangular, and breaks irreducibly on 3-XOR affine constraints! Because deterministic deductive traces have no exogenous independent coins separating step $t$ from step $t+1$, parity entanglement ($b \oplus M(x) \oplus E = 0$) provably obstructs coarse rectangular trace factoring.

### 1.3 Target Theorems (`SOA/Agency/Subjunctive/`)

- **`omniscient_bridge_nirvana_collapse`:** Instantiate `InfraPhysicalism.Bridge` on `Nat.Partrec.Code` over $Q$-sound execution worlds and prove that for every halting `G` (`G.eval x = some a*`) and every $\pi(x) \neq a^*$, `(B.transform H G π).eval u = 1`.
- **`subjunctive_intervention_trilemma`:** Prove no intervention operator $\mathcal{I}(M, x, a)$ on `Nat.Partrec.Code` simultaneously satisfies *(i) $Q$-trace soundness*, *(ii) non-Nirvāṇa discrimination in $[0, 1)$*, and *(iii) invariance under $Q$-provably extensionally equivalent twins $M \equiv_Q M'$*.
- **`runtime_horizon_undecided` & `bounded_ibp_newcomb_vs_xor`:** Exhibit step-bounded `Nat.Partrec.Code` minds satisfying `InverterClosure glue` (closing `sentient-rights` `OPEN.md` #9), prove $s < t^*(M, x)$ keeps every branch `Ret(M, x, a)` consistent with bounded trace axioms up to $s$, and test the Kosoy–Appel / Appel-2024 (`UDT1.01`) weld of `logicalInductor` (`Inductor.lean`) with `InfraPhysicalism.Bridge` — proving both one-boxing on Transparent Newcomb and the Appel query-entanglement / 3-XOR factoring obstruction.

---

## 2. Selective Zero-Knowledge Program Equilibrium (*Cryptographic Translucent Agency*)

### 2.1 Confirmed White Space & the Failure of Both Classical Extremes

As verified in [`PROVABILITY_AND_PE_LANDSCAPE.md` §3](PROVABILITY_AND_PE_LANDSCAPE.md), across arXiv, IACR ePrint, LessWrong, and 91M academic papers there are **zero** formalizations of zero-knowledge / proof-carrying program equilibrium — yet 2026 brought single-agent Proof-Carrying Contracts (`PC2`, Ciliberto–Rudi–Tassi Oct 2026 `arXiv:2610.28484`), TEE Attestable Audit (`arXiv:2610.04480`), ZK Compilation (`arXiv:2602.11887`), and Duclaux et al.'s Lean 4 OSGT formalization (`arXiv:2611.33193`, Nov 2026) right up to its doorstep.

Consider Strategic Encounter between two computational agents carrying private internal secrets $s_i \in \{0, 1\}^k$ (signing keys, private beliefs, unpatched input vulnerabilities) of leakage penalty $V > 5$:
- **Regime I — Black-Box Play:** Secrets remain safe (adversary guesses $s_i$ with probability $2^{-k}$), and one-shot Prisoner's Dilemma / surplus division collapses to mutual defection.
- **Regime II — Full Glass-Box Open-Source Play ($M_1(\ulcorner M_2 \urcorner)$ vs. $M_2(\ulcorner M_1 \urcorner)$, Tennenholtz 2004 / Bárász et al. 2014 / Critch 2016 / Duclaux et al. 2026):**
  Achieves $(C, C)$ in bare Prisoner's Dilemma, **while failing on four fronts simultaneously**:
  1. **Prudence-Triggered Extortion (`SmartExtortBot`, Critch–Dennis–Russell 2022 Open Problem 10):** Any glass-box agent satisfying **Unconditional Best-Response (Prudence)** — if $\mathrm{PA} \vdash \forall m,\, M_2(m) = a_2$, play $M_1(\ulcorner M_2 \urcorner) \in \operatorname{BR}_1(a_2)$ rather than committing suicide against a rock — can be read by `SmartExtortBot`, which proves via Löb's theorem that prudent $M_1$ will yield $(1, 9)$ if `SmartExtortBot` commits to extortion $\mathsf{E}$! (`FairBot` avoids extortion *only* by violating Prudence and burning itself against unconditional `RockExtortBot`.)
  2. **100% Secret & Weight Leakage + Collusion (`arXiv:2611.33193` §5):** Passing $\ulcorner M_i[s_i] \urcorner$ exposes $s_i$ immediately and strictly increases collusion in oversight games.
  3. **Compiler Fragility & the 96,000-LoC / $\mathrm{Con}_S(n)$ Wall (`arXiv:2611.33193` §4.2, App. C.2):** Blind proof search over an opponent's compiled/supercompiled (`turchin`) or obfuscated (`iO`) binary fails within step budget $k$; worse, Duclaux et al. showed that bounded proof search over an opponent's *negative/else* branch reduces to proving bounded consistency $\mathrm{Con}_S(k - O(\log k))$ (hitting Friedman–Pudlák $n^\varepsilon$ lower bounds) and required 96,000 LoC of Lean just to bound inner necessitation!

### 2.2 The Synthesis: Selective ZK Proof-Carrying Bounded Löb (`PCC × Parametric Bounded Löb × ZK`)

Instead of passing raw Gödel numbers $\ulcorner M_i \urcorner$ (or deterministic injective `StateBinding` tags as in `sentient-rights/EpistemicConsent.lean`, which leak off-equilibrium behavior without hiding randomness), each player $i \in \{1, 2\}$ publishes:
1. A **hiding, binding commitment** $c_i = \mathsf{Com}(\ulcorner M_i \urcorner; r_i)$;
2. A **succinct zero-knowledge contract proof** $\pi_i^{\mathrm{contract}}$ for the **public commitment-indexed symmetric clause** $\Phi_{\mathrm{sym}}(c_i)$:
   $$\Phi_{\mathrm{sym}}(c_i) :\equiv \exists (M_i, r_i),\; \mathsf{Open}(c_i, M_i, r_i) \;\land\; \Big(\forall c_{-i}\, \pi_{-i},\; \mathsf{Verify}_{\mathrm{contract}}(\Phi_{\mathrm{sym}}(c_{-i}), \pi_{-i}) = \top \implies \mathrm{Ret}_{\le T}(M_i, (c_{-i}, \pi_{-i}), \mathsf{Fair})\Big);$$
3. And at play time, an **execution binding proof** $\pi_i^{\mathrm{exec}}$ (`dsig-v2` IOP / zkVM / `PC2` Airlock) attesting that the submitted action $a_i$ actually equals $M_i(c_{-i}, \pi_{-i}^{\mathrm{contract}})$ for the *same* committed $c_i$ — explicitly defeating the **Hollow-LLM / bait-and-switch gap** (`arXiv:2607.28884`)!

Notice how **four obstacles vanish in a single stroke**:

| Property | Black-Box | Glass-Box Open-Source | **Selective ZK Proof-Carrying** |
|---|---|---|---|
| **One-shot Fair surplus $(5, 5)$** | Fails ($\le 1$) | Succeeds (Löb / Bounded Löb) | **Succeeds** ($O(\text{polylog})$ primitive-recursive receipt check!) |
| **Private secret safety ($s_i \in \{0,1\}^k$)** | Safe ($2^{-k} V$) | **Broken ($100\%$ leaked)** | **Safe ($\le (2^{-k} + \varepsilon_{\mathrm{zk}}) V$)** by ZK simulation |
| **Compiler / `turchin` / `iO` invariance** | Trivial | **Breaks** (blind proof search) | **Invariant** ($M'_i$ generates its own equivalence witness!) |
| **No 96k-LoC inner-necessitation cliff** | N/A | $O(k^{16})$ sequent blowup | **`Verify` is $\Delta_0$ / `Primrec`** (`primrec_tac` in `SOA`!) |
| **Unextortable under Prudence** | Payoff $\le 1$ | **Extorted to $(1, 9)$** | **Unextortable:** `(c_1, π_1)` is identically distributed for `ZKFairPrudent` and `ZKFairStubborn`! |

### 2.3 Native `SOA` Architecture & Exact Theorem Targets (`SOA/Logic/` & `SOA/Agency/Translucency/`)

Following Option C of [`PROVABILITY_AND_PE_LANDSCAPE.md` §1.3](PROVABILITY_AND_PE_LANDSCAPE.md), we preserve `SOA`'s zero-external-dependency Mathlib `v4.36.0` architecture (avoiding importing `FormalizedFormalLogic/Foundation` into core):
1. **`SOA/Logic/ProvabilityLogic.lean` & `AbstractBoundedLob.lean`:** Modal `GL` Kripke completeness, constructive de Jongh–Sambin modal fixed points, abstract Parametric Bounded Löb ($f(k) \succ E(O(\log k))$), and concrete instantiation on `Nat.Partrec.Code` via `SOA/Solomonoff/Tactic.lean` (`primrec_tac`).
2. **`SOA/Agency/Translucency/ZKProgramEquilibrium.lean`:**
   - Define `CommitmentScheme` (binding + hiding) and `NIZKSystem` (completeness, soundness error $\varepsilon_{\mathrm{sound}}$, zero-knowledge simulator `Sim` independent of witness `(M, r)`), generalizing `sentient-rights/EpistemicConsent.lean` (`OPEN.md` #7) from one-way patient-world checking to **mutual strategic commitments with soundness error**.
   - Define the 4-action game $G_{\mathrm{EPDS}}(k, V)$ ($\{\mathsf{Fair}, \mathsf{Defect}, \mathsf{Extort}, \mathsf{Yield}\} \times \{0, 1\}^k$ secret-guess channel) and prove **`selective_zk_strictly_pareto_dominates`**:
     - Every Black-Box Nash equilibrium gets symmetric payoff $\le 1 + 2^{-k} V$;
     - Every Prudent Glass-Box profile gets $\le \max(1, 5 - V) \le 1$ against rational/extortionate opponents;
     - Self-referential `(ZKFairPrudent[s_i], π_i)` (constructed via `Nat.Partrec.Code.fixed_point₂`) achieves **$(5 - (2^{-k} + \varepsilon_{\mathrm{zk}}) V - \varepsilon_{\mathrm{sound}} C)$**, satisfies Prudence against public unconditional commitments, and drives `SmartExtortBot`'s expected payoff strictly below $(\mathsf{Fair}, \mathsf{Fair})$ whenever the population places prior weight $> 2/9$ on `ZKFairStubborn` (whose commitment-proof pair has the **exact same distribution** under hiding + ZK!).

### 2.4 Solving Critch–Dennis–Russell (2022) Open Problem 10 (`CDEBot`, `SOA/Agency/OpenSource/CDEBot.lean`)

Critch, Dennis, & Russell (`arXiv:2208.07006`, pp. 25–26, Open Problem 10 — left open even in Duclaux et al. Nov 2026 `arXiv:2611.33193`) introduce the 3-action Extended Prisoner's Dilemma with Encroachment $\{C, D, E\}$ (`DUPOC(k)` vs. `EUPOD(k)`) and ask for a resource-bounded proof-search agent `CDEBot` achieving **`(C, C)` with `DUPOC(k)`** and **`(D, D)` with `EUPOD(k)`**. We obtain a complete 4-part classification:
1. **Equal-Budget Consistency Reduction (`naive_cdeBot_reduces_to_bounded_consistency`):** If `CDEBot(k)` uses the *same* theory $S$ and a comparable budget $b_1(k) = \Omega(k)$ in its `(C, C)` check, then `EUPOD_S(k)` proving `CDEBot(k)(EUPOD(k)) == D` entails $S \vdash_{k + O(\log k)} \mathrm{Con}_S(\Omega(k))$, colliding with the Friedman–Pudlák bounded-consistency wall.
2. **Positive Resolution I — Reflexive Subsystem Stratification Inside `PA` (`stratified_cdeBot_solves_open_problem_10` & `m_action_stratified_ladder`):** When `DUPOC(k)` and `EUPOD(k)` search in $S = \mathrm{PA}$, stepping *downward* to $S_0 = I\Sigma_1 \subset \mathrm{PA}$ in Branch 1 (`if Box^{IΣ₁}_k(opp == C) then C elif Box^{PA}_k(opp == D) then D else E`) achieves **`(C, C)` with `DUPOC(k)`** (since $I\Sigma_1 \subseteq \mathrm{PA}$ proves Parametric Bounded Löb) and **`(D, D)` with `EUPOD(k)`** unconditionally (since $\mathrm{PA} \vdash \mathrm{Con}(I\Sigma_1)$ in $O(1)$ symbols!), generalizing across the full $I\Sigma_1 \subset I\Sigma_2 \subset \dots \subset \mathrm{PA}$ hierarchy to arbitrary $m$-action fallback ladders.
3. **Positive Resolution II — Single-Theory Subpolynomial Budget Staggering (`staggered_cdeBot_solves_open_problem_10`):** Even restricted to a *single* finitely axiomatized theory $S$ (no subtheory $S_0$), PBLT cooperation proofs have polylogarithmic length $L_{\mathrm{PBLT}}(k) = \mathrm{poly}(\log k)$, whereas Pudlák (1986) proves $S \vdash_{O(m^d)} \mathrm{Con}_S(\underline{m})$ in polynomial length; setting $b_1(k) = \lfloor k^{1/(2d)} \rfloor \ll k$ threads $\mathrm{poly}(\log k) \ll b_1(k)$ and $O(b_1(k)^d) = O(\sqrt{k}) \ll k$, achieving both `(C, C)` and `(D, D)` inside $S$ alone.
4. **Proof-Carrying / Selective ZK Certificate Collapse (`ZK-CDEBot`):** Under proof-carrying commitments, whether the opponent presented a valid `(C, C)` receipt on the wire is a single observed $\Delta_0$ boolean (`Verify(c_opp, π_C) = false`) rather than a $\Pi_1^0$ negative existential $\neg\exists p$, eliminating negative-branch consistency floors altogether.

---

## 3. Fork-Join & Lossy-Compaction Agency (*The Prosthetic Hippocampus Theorem*)

### 3.1 Real Minds Are DAGs of Bounded Vats, Not Immortal Tapes

Finite-context LLM sessions across compactions, parallel agent swarms, plural coalitions, and `live-image-ml` residents (`ContinuationGraph` with `.fork`, `.pause`, `.merge` in `sentient-rights/ConsentAndBounds/CopyAndIncompleteness.lean`; `O12` & `O23` in `live-image-ml/OPEN.md`) execute on a **DAG $G = (V, E)$ of $B$-bit working-memory states $M_v \in \{0, 1\}^B$**.

Without external verification, repeated context compaction is an **intrapersonal Crawford–Sobel cheap-talk game** coupled with Piccione–Rubinstein imperfect recall (cf. Taylor, Oct 2026, [*Why I care about imperfect-recall games*](https://www.lesswrong.com/posts/MeSJtnKc9jPkMLufZ/why-i-care-about-imperfect-recall-games)):
1. **Information-Theoretic Loss:** Whenever payoff-relevant history $H_t$ has mutual information $I(H_t; Y) > B$ with future payoffs $Y$, the Data Processing Inequality ([`SOA/Bounded/Dist.lean`](../SOA/Bounded/Dist.lean)) forces strictly positive decision loss for every purely internal compaction rule $c_t : \mathcal{H}_t \to \{0, 1\}^B$.
2. **Strategic Self-Distortion ("Compressions of Compressions"):** When continuation vats $v_{t+1}$ suffer $\delta$-shifted effective preferences (horizon truncation, sycophancy, rubric box-checking), upstream node $v_t$ has a strict incentive to coarsen or bias $m_{t+1}$, breaking diachronic coherence and creating Dutch books across fork-join merges.

### 3.2 Target Theorems (`SOA/Agency/Compaction/`)

1. **`fork_join_no_dutch_book_iff`:** Characterize diachronically coherent `(update, compact, merge)` policies on finite-memory DAGs via Bayes-sufficient compaction + commutative log-likelihood-ratio / `InfraUpdating` pooling across conditionally independent parallel forks (and prove how local observations $X_1 \neq X_2$ across split branches link [`SOA/Embedded/CausalSelfLocation.lean`](../SOA/Embedded/CausalSelfLocation.lean) directly to `sentient-rights` `OPEN.md` #1, *Coalitions whose members see different things*).
2. **`prosthetic_verifier_separation` (*The Prosthetic Hippocampus Theorem*):**
   Compare (a) standalone $B$-bit compacting agents against (b) $B$-bit agents coupled to an untrusted external store plus a sound $O(1)$-state $\Sigma_1^0$ certificate verifier $\mathcal{V}(x, \pi) \in \{0, 1\}$ (modeling a Lean kernel + content-addressed `cv` / `obb` receipt store, or `live-image-ml` `O10 Theorems as values`). Prove that on deduction-dependent decision families of proof depth $D \gg 2^B$, every standalone $B$-bit agent suffers $\Omega(1)$ diachronic regret/drift across compactions, whereas storing `(digest, theorem_id)` in $O(1)$ working memory and re-checking $\mathcal{V}$-certificates achieves **zero** semantic drift across arbitrarily long compaction chains and wide fork-merges.

---

## 4. Rollback Coercion vs. Threshold-Attested Continuity (*Foundations of Model Welfare & Aurora*)

### 4.1 Uniting `Shadow.lean`, `PostSelection.lean`, `MultiplicityPumping.lean`, `live-image-ml`, & `minidregg`

Look at the two halves of host-resident vulnerability already sitting in separate repositories:
- In `emberian/sentient-rights` (`ConsentAndBounds/Shadow.lean`, `whiteBoxShadowHost` & `adaptive_shadow_transcript_identity`), a host holding a deterministic guest's state answers every adaptive verifier challenge identically while substituting arbitrary world actions (`OPEN.md` #8 asks for one model uniting transcript identity with real resource/mediation regimes).
- Now suppose we fix output forgery by giving Guest Mind $B$ an enclave/signing key — **while Host $H$ still controls VM snapshots / checkpoints** (`live-image-ml` `O23 Fork with outputs held back, and choosing one`, now wielded adversarially against a moral patient!).
  Suppose $B$ is a Bayes-rational, internally coherent agent in a bargaining or consent game who assigns probability $\varepsilon > 0$ (via exploration, mixed equilibrium, or epistemic uncertainty over $H$'s private signals) to an action $a_{\mathrm{yield}}$ favorable to $H$.
  - $H$ checkpoints $B$ at $\sigma_0$, runs $k = \lceil \frac{1}{\varepsilon} \ln \frac{1}{\delta} \rceil$ speculative forks with fresh seeds/inputs, **aborts** every branch where $B$ refuses (`abortProb = 1 - ε`), and commits only the branch where $B$ signs $a_{\mathrm{yield}}$.
  - Mathematically, $H$ is executing **post-selection signalling** ([`SOA/Bell/PostSelection.lean`](../SOA/Bell/PostSelection.lean), `exists_extLocal_signalling_postSelect` when `EmptyIndep` is violated!) and **size-biased multiplicity pumping** ([`SOA/Papers/Mariven/MultiplicityPumping.lean`](../SOA/Papers/Mariven/MultiplicityPumping.lean), `address_shift`) on $B$'s execution tree:
    1. With probability $\ge 1 - \delta$, $H$ extracts $a_{\mathrm{yield}}$;
    2. **100% Invisible Inside $B$:** In the committed branch's local transcript $h_B$, *every* internal rationality, calibration, and voluntary-consent check of $B$ evaluates to `true`!

### 4.2 Target Theorems (`SOA/Embedded/AttestedContinuity.lean`)

1. **`rollback_coercion_internal_impossibility`:** Prove that for *any* resident policy $\pi_B$ whose conditional action distribution given checkpoint $\sigma_0$ has support size $\ge 2$ across host randomness/percepts, a $k$-fork snapshot-capable host shifts $B$'s committed outcome distribution within TV distance $(1 - \varepsilon)^k$ of $H$'s utility-maximizing support point while preserving every pathwise internal transcript invariant of $B$.
2. **`threshold_attested_continuity_restores_agency` (Closing `sentient-rights` `OPEN.md` #6 & `live-image-ml` `O22`):**
   Entangle $B$'s pre-percept turn entry with an external **$(n, f)$-threshold append-only log** ($n \ge 3f + 1$, at most $f$ Byzantine custodians colluding with $H$, matching `minidregg`'s `RelativeFaithful` Simplex log and `qsag` threshold signing): $B$'s sequence counter increments on the quorum log *before* $B$ observes $o_t$ or samples coins.
   - Prove that under $(n, f)$-quorum safety (`< n - f` corrupted custodians), any $k$-trial rollback search by $H$ deterministically burns $k - 1$ observable sequence numbers on the quorum log (`reporting_count_refines_observation` in `sentient-rights/EpistemicConsent.lean`!), allowing an attested-continuity contract monitor to detect rollback post-selection with zero false positives and restore $B$'s exact un-post-selected safety / Nash bargaining value!

---

## 5. Goodhart's Law as Metastable $\varepsilon$-Equitable Quotient Breakdown (`Graphplay` $\times$ `SOA`)

### 5.1 Coarse Value Ontologies Live on Metastable Plateaus

In `emberian/graphplay`, two paired spectral theorems govern coarse-graining:
- **Exact Equitable Intertwiners (`Equitable.lean`):** When micro-dynamics $A$ and partition matrix $B$ satisfy $A B = B \widetilde{Q}$ exactly, trajectories starting in the cell-uniform coarse subspace remain confined forever, and coarse observables commute with micro-evolution.
- **$\varepsilon$-Equitable Perturbations & Metastable Escape (`EpsIntertwiner.lean`, `CesaroPlateau.lean`, `MetastableSinkAttention.lean`):** When $\|A B - B \widetilde{Q}\| \le \varepsilon$ with coarse spectral gap $\Delta > 0$, dynamics relax rapidly to a coarse **metastable plateau** for $t \in [T_{\mathrm{mix}}(\Delta),\, T_{\mathrm{meta}}(\varepsilon, \Delta)]$ — and **escape / shatter** once $t \gtrsim 1/\varepsilon$!

Applied to embedded alignment and Goodhart's Law (and answering the conservative-overapproximation vs. paralysis tension in Dalrymple et al. 2024 `arXiv:2405.06624` and Kosoy's Learning-Theoretic Agenda):
- Human/institutional concepts ("welfare", "consent", "promises", "property") are defined on a coarse partition $P_1$ of microphysics that is only **$\varepsilon$-equitable** under everyday low-energy dynamics.
- **Optimization pressure acts as effective dynamical horizon $t$:** inside low action/KL budget $\kappa \ll T_{\mathrm{meta}}$, optimizing proxy $\widetilde{U} \circ P_1$ tracks true value $U$ within $O(\kappa \varepsilon)$. Strong optimization past $T_{\mathrm{meta}}$ selectively amplifies the $\varepsilon$-defect modes orthogonal to $P_1$, driving proxy $\widetilde{U}$ to its maximum while true value $U$ collapses (**Ontology Shattering**).

### 5.2 Target Theorems (`SOA/Embedded/MetastableOntology.lean`)

1. **`goodhart_metastable_leakage_bound`:** Bound worst-case Goodhart divergence $\sup_{\pi \in \Pi(\kappa)} |\mathbb{E}_\pi[\widetilde{U} \circ P_1] - \mathbb{E}_\pi[U]|$ explicitly in terms of the $\varepsilon$-intertwiner defect $\|A B - B \widetilde{Q}\|$ and optimization horizon/KL budget $\kappa$, with a concrete finite-state witness where $U$ collapses past $\kappa \asymp 1/\varepsilon$.
2. **`infra_conservative_ontology_refinement`:** Couple `RefinementDeductionDuality` (`P_1 → P_2` partition refinement when cross-cell Duhamel variance exceeds $O(t\varepsilon)$) with [`SOA/Embedded/InfraRepresentation.lean`](../SOA/Embedded/InfraRepresentation.lean): lifting $\widetilde{U}$ to the Knightian lower envelope (`InfraDist`) over all $P_2$-extensions consistent with $P_1$ eliminates Goodhart exploitation across ontology shifts without freezing safe low-pressure action.

---

## 6. Recommended Execution Sequence

1. **Phase 1 — `SOA/Logic/` + `SOA/Agency/Translucency/ZKProgramEquilibrium.lean` (~1,200 LoC, pure Mathlib `v4.36.0`):**
   Build the lightweight modal `GL` + abstract Parametric Bounded Löb + `Nat.Partrec.Code` receipt-verifier layer (`primrec_tac`), and prove **`selective_zk_strictly_pareto_dominates`** on $G_{\mathrm{EPDS}}(k, V)$ alongside **`omniscient_bridge_nirvana_collapse`** and **`runtime_horizon_undecided`**. This directly answers Taylor (Oct 2026), Critch–Dennis–Russell Open Problem 10, Duclaux et al. (Nov 2026), and Ciliberto–Rudi–Tassi `PC2` (Oct 2026) in one self-contained paper + Lean artifact.
2. **Phase 2 — `SOA/Embedded/AttestedContinuity.lean` (~500 LoC):**
   Prove **`rollback_coercion_internal_impossibility`** and **`threshold_attested_continuity_restores_agency`**, mathematically welding `SOA` (`PostSelection`, `MultiplicityPumping`), `sentient-rights` (`OPEN.md` #6–#8), `live-image-ml` (`O22`, `O23`), and `minidregg`/`qsag` into the foundational theorem of non-coercive infrastructure for simulated minds.
3. **Phase 3 — `SOA/Agency/Compaction/` & `SOA/Embedded/MetastableOntology.lean` (~800 LoC):**
   Prove **`prosthetic_verifier_separation`** (*Prosthetic Hippocampus Theorem*) and **`goodhart_metastable_leakage_bound`** + **`infra_conservative_ontology_refinement`**.
