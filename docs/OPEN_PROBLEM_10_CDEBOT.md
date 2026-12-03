# Solving Critch–Dennis–Russell Open Problem 10 (`CDEBot`) Without Unproved Consistency Hypotheses

*Technical note — December 2026*

---

## 1. Exact Problem Statement (Critch, Dennis, & Russell 2022)

In *Cooperative and Uncooperative Institution Designs: Surprises and Problems in Open-Source Game Theory* (`arXiv:2208.07006`, §6.2, pp. 25–26), Critch, Dennis, and Russell extend the Prisoner's Dilemma to a symmetric $3$-action normal-form game with actions $\mathcal{A} = \{C, D, E\}$ (*Cooperate*, *Defect*, *Encroach*) and payoffs $u_1(a_1, a_2) = \mathrm{take}(a_1) - 2\,\mathrm{take}(a_2) + 2$ ($\mathrm{take}(C)=0, \mathrm{take}(D)=1, \mathrm{take}(E)=2$):

| $a_1 \backslash a_2$ | $C$ | $D$ | $E$ |
|---|---|---|---|
| **$C$** | $(2, 2)$ | $(0, 3)$ | $(-2, 4)$ |
| **$D$** | $(3, 0)$ | $(1, 1)$ | $(-1, 2)$ |
| **$E$** | $(4, -2)$ | $(2, -1)$ | $(0, 0)$ |

Fix a sound, recursively axiomatized base theory $S$ extending Peano Arithmetic ($\mathrm{PA}$) equipped with binary numerals and line abbreviations as in Critch (`arXiv:1602.04184` / *JSL* 2019), where $\Box^S_k \varphi$ denotes the $\Delta_0$ existence of an $S$-proof of $\varphi$ of character length $\le k$. Two benchmark open-source agents are fixed at proof-length budget $k$:

- **`DUPOC(k)`** (*Defect Unless Proof of Cooperation*):
  $$\mathrm{DUPOC}_k(\text{opp}) = \begin{cases} C & \text{if } \Box^S_k\big(\text{opp}(\ulcorner \mathrm{DUPOC}_k \urcorner) = C\big), \\ D & \text{otherwise.} \end{cases}$$
- **`EUPOD(k)`** (*Encroach Unless Proof of Defection*):
  $$\mathrm{EUPOD}_k(\text{opp}) = \begin{cases} D & \text{if } \Box^S_k\big(\text{opp}(\ulcorner \mathrm{EUPOD}_k \urcorner) = D\big), \\ E & \text{otherwise.} \end{cases}$$

> **Open Problem 10 (Critch–Dennis–Russell 2022, p. 26).** *Implement a version of `CDEBot` using bounded proof searches, ensuring that it achieves $(C, C)$ with `DUPOC(k)`, and $(D, D)$ with `EUPOD(k)` [for all sufficiently large $k$].*
>
> *Authors' note on difficulty:* "`CDEBot`'s proof search for $(D, D)$ needs to be somehow predicated on the failure of the proof search for $(C, C)$ by one or both of the agents, and it's not immediately clear how PBLT [Parametric Bounded Löb's Theorem] can be applied in that setting."

Duclaux, Formenti, Cobben, Zhang, Schölkopf, and Jin (`arXiv:2611.33193`, Nov 2026) mechanized resource-bounded Open-Source Game Theory in Lean 4 (resolving Open Problems 3, 6, and 9, and reducing Open Problem 5 to bounded consistency), leaving **Open Problem 10 untouched**.

This note gives a **complete four-part resolution** of Open Problem 10 — separating what fails, two independent **unconditional positive solutions** against *unmodified* `DUPOC(k)` and `EUPOD(k)` (one via reflexive subtheory stratification $I\Sigma_1 \subset \mathrm{PA}$, one inside a *single* theory $S = \mathrm{PA}$ via subpolynomial budget staggering and Pudlák's 1986 polynomial upper bound on finitistic consistency), and a fourth cryptographic collapse under proof-carrying commitments.

---

## 2. Why Naive Equal-Budget `CDEBot(k)` Hits the Bounded Consistency Wall

Consider the naive implementation that uses the **same** theory $S$ and **same** linear budget $k$ in both guards:
$$\mathrm{NaiveCDE}_k(\text{opp}) = \begin{cases} C & \text{if } \Box^S_k\big(\text{opp}(\ulcorner \mathrm{NaiveCDE}_k \urcorner) = C\big), \\ D & \text{else if } \Box^S_k\big(\text{opp}(\ulcorner \mathrm{NaiveCDE}_k \urcorner) = D\big), \\ E & \text{otherwise.} \end{cases}$$

**Proposition 1 (Equal-Budget Reduction to Bounded Consistency).**
*Suppose $S$ is $\Sigma_1$-sound and $\mathrm{outcome}(\mathrm{NaiveCDE}_k, \mathrm{EUPOD}_k) = (D, D)$. Then:*
$$S \vdash_{k + O(\log k)} \mathrm{Con}_S\!\big(k - O(\log k)\big).$$

*Proof.* Because $\mathrm{EUPOD}_k(\mathrm{NaiveCDE}_k)$ returns $D$ (and not $E$), its guard $\Box^S_k(\mathrm{NaiveCDE}_k(\ulcorner \mathrm{EUPOD}_k \urcorner) = D)$ must hold in $\mathbb{N}$. By $\Sigma_1$-soundness of $S$ and the definition of $\mathrm{NaiveCDE}_k$ (since $C \neq D$), any $S$-proof of $\mathrm{NaiveCDE}_k(\ulcorner \mathrm{EUPOD}_k \urcorner) = D$ of length $\le k$ yields, in $O(1)$ modus-ponens steps, an $S$-proof of length $\le k + O(1)$ of the negated first guard:
$$\neg \Box^S_k\big(\mathrm{EUPOD}_k(\ulcorner \mathrm{NaiveCDE}_k \urcorner) = C\big).$$
Meanwhile, by a two-branch case split on $\mathrm{EUPOD}_k$'s boolean `if` condition, $S$ proves in $O(\log k)$ symbols that $\mathrm{EUPOD}_k(\ulcorner \mathrm{NaiveCDE}_k \urcorner) \in \{D, E\}$, hence $\neg(\mathrm{EUPOD}_k(\ulcorner \mathrm{NaiveCDE}_k \urcorner) = C)$. If $S$ had a proof of $\bot$ (`0 = 1`) of length $\le k - c \log k$, ex falso quodlibet would convert it in $O(\log k)$ symbols into a proof of $\mathrm{EUPOD}_k(\ulcorner \mathrm{NaiveCDE}_k \urcorner) = C$ of length $\le k$. Contrapositively inside $S$, $S \vdash_{k + O(\log k)} \mathrm{Con}_S(k - c \log k)$. $\square$

By Friedman (1979) and Pudlák (1986, Theorem 3.1), every $S$-proof of $\mathrm{Con}_S(\underline{n})$ has length $\ge n^\varepsilon$, and whether $\mathrm{Con}_{\mathrm{PA}}(\underline{n})$ admits proofs of *linear* length $\le n + O(\log n)$ is a major open problem in proof complexity (Duclaux et al. 2026, §4.2).

---

## 3. Why Open Problem 10 Is Strictly Easier Than Equal-Budget `PrudentBot` — and Two Unconditional Pure Proof-Search Solutions

Observe a crucial structural asymmetry between **Open Problem 9** (`PrudentBot(k)` vs. `DUPOC(k)`) and **Open Problem 10** (`CDEBot(k)` vs. `DUPOC(k)` and `EUPOD(k)`):
- In Open Problem 9, the negative proof search whose failure must be certified (`DUPOC(k)`'s search on `DefectBot`) lives **inside the fixed opponent `DUPOC(k)`** at full budget $k$.
- In Open Problem 10, the Branch-1 `(C, C)` search whose failure must be certified against `EUPOD(k)` lives **inside `CDEBot(k)` itself** — *we* choose how `CDEBot(k)` conducts its Branch-1 search, while `DUPOC(k)` and `EUPOD(k)` remain **100% unmodified**!

And how much power or length does Branch 1 of `CDEBot(k)` actually need to achieve `(C, C)` with `DUPOC(k)`?
By Critch's Parametric Bounded Löb Theorem (`arXiv:1602.04184`, Theorems 3–4), when numerals are written in binary ($|\underline{k}| = \Theta(\log k)$) and proof-checking expansion is polynomial ($E(\ell) = O(\ell^q)$), the self-referential cooperation proof between `CDEBot(k)` and `DUPOC(k)` uses **only $\Sigma_1$-completeness (`IΣ₁`)** and has **polylogarithmic length**
$$L_{\mathrm{PBLT}}(k) = O\!\big((\log k)^r\big) \;\ll\; k!$$

Shrinking Branch 1 either **proof-theoretically** (Solution I) or **quantitatively in length** (Solution II) unlocks unconditional proofs of $(D, D)$ against `EUPOD(k)` without breaking $(C, C)$ against `DUPOC(k)`.

---

### Solution I: Reflexive Downward Stratification Inside $\mathrm{PA}$ (`StratifiedCDEBot`)

Critch–Dennis–Russell (§2.1) and Duclaux et al. (§3.1) set $S = \mathrm{PA}$. Whereas Bárász et al.'s (2014) unbounded `PrudentBot` escalated *upward* to $\mathrm{PA} + \mathrm{Con}(\mathrm{PA})$ (which is unavailable inside $\mathrm{PA}$-searching opponents), **`StratifiedCDEBot(k)` steps *downward* to the finitely axiomatizable subtheory $S_0 = I\Sigma_1 \subset \mathrm{PA}$ in Branch 1**:

$$\mathrm{StratifiedCDE}_k(\text{opp}) = \begin{cases} C & \text{if } \Box^{I\Sigma_1}_k\big(\text{opp}(\ulcorner \mathrm{StratifiedCDE}_k \urcorner) = C\big), \\ D & \text{else if } \Box^{\mathrm{PA}}_k\big(\text{opp}(\ulcorner \mathrm{StratifiedCDE}_k \urcorner) = D\big), \\ E & \text{otherwise.} \end{cases}$$

**Theorem 2 (Unconditional Resolution of Open Problem 10 via $I\Sigma_1 \subset \mathrm{PA}$).**
*Assuming $\Sigma_1$-soundness of $\mathrm{PA}$, there exists an explicit $\hat{k} \in \mathbb{N}$ such that for all $k \ge \hat{k}$:*
1. $\mathrm{outcome}(\mathrm{StratifiedCDE}_k, \mathrm{DUPOC}_k) = (C, C)$;
2. $\mathrm{outcome}(\mathrm{StratifiedCDE}_k, \mathrm{EUPOD}_k) = (D, D)$;
3. $\mathrm{outcome}(\mathrm{StratifiedCDE}_k, \mathrm{StratifiedCDE}_k) = (C, C)$; and
4. **Unexploitability:** Against *every* halting opponent $X$, $\mathrm{StratifiedCDE}_k$ guarantees at least the minimax payoff $0$ (playing $C$ only when $X$ plays $C$, and $D$ only when $X$ plays $D$).

*Proof.*
1. **Vs. `DUPOC_PA(k)`:** Every $I\Sigma_1$-proof of length $\ell$ embeds linearly into a $\mathrm{PA}$-proof of length $\le c_0 \ell + c_1$: $I\Sigma_1 \vdash_{O(\log \ell)} \Box^{I\Sigma_1}_\ell \psi \to \Box^{\mathrm{PA}}_{c_0 \ell + c_1} \psi$. Moreover, checking whether a finite string $d$ is a valid $\mathrm{PA}$-proof is primitive recursive ($\Delta_1$ in $I\Sigma_1$), so $I\Sigma_1$ proves formalized $\Sigma_1$-completeness for $\mathrm{DUPOC}_k$'s guard (requiring **no** soundness assumption on $\mathrm{PA}$ inside $I\Sigma_1$!). Let
   $$\Phi_{CC}(k) :\equiv \big(\mathrm{StratifiedCDE}_k(\ulcorner \mathrm{DUPOC}_k \urcorner) = C \;\land\; \mathrm{DUPOC}_k(\ulcorner \mathrm{StratifiedCDE}_k \urcorner) = C\big).$$
   For $f(k) = \lfloor (k - c_1) / (2 c_0) \rfloor$, assuming $\Box^{I\Sigma_1}_{f(k)} \Phi_{CC}(k)$ inside $I\Sigma_1$ immediately gives $\Box^{I\Sigma_1}_k(\mathrm{DUPOC}_k(\dots) = C)$ (triggering Branch 1 of $\mathrm{StratifiedCDE}_k$ to output $C$) and $\Box^{\mathrm{PA}}_k(\mathrm{StratifiedCDE}_k(\dots) = C)$ (triggering $\mathrm{DUPOC}_k$ to output $C$). Hence $I\Sigma_1 \vdash_{O(\log k)} \Box^{I\Sigma_1}_{f(k)} \Phi_{CC}(k) \to \Phi_{CC}(k)$. By Critch's Parametric Bounded Löb Theorem inside $I\Sigma_1$, for all large $k$, $I\Sigma_1 \vdash_{\mathrm{poly}(\log k)} \Phi_{CC}(k)$, which is true in $\mathbb{N}$.
2. **Vs. `EUPOD_PA(k)`:** It is a classical theorem of Peano Arithmetic (provable via a $\Sigma_1$-truth definition and $\Sigma_2$-induction; already mechanized in Lean 4 in `FormalizedFormalLogic/Foundation`) that **$\mathrm{PA} \vdash \forall d,\, \neg \mathrm{Proof}_{I\Sigma_1}(d, \ulcorner 0 = 1 \urcorner)$** — a single universal theorem of **$O(1)$ proof length** independent of $k$! Simultaneously, $I\Sigma_1 \vdash_{O(\log k)} \mathrm{EUPOD}_k(\ulcorner \mathrm{StratifiedCDE}_k \urcorner) \neq C$ (by boolean case split on $\mathrm{EUPOD}_k$'s two return values $D, E$). Combining the two inside $\mathrm{PA}$ yields
   $$\mathrm{PA} \vdash_{O(\log k)} \neg \Box^{I\Sigma_1}_k\big(\mathrm{EUPOD}_k(\ulcorner \mathrm{StratifiedCDE}_k \urcorner) = C\big)$$
   **in $O(\log k)$ symbols, with zero consistency hinge!** Consequently, under $\Box^{\mathrm{PA}}_{f(k)} \Phi_{DD}(k)$ inside $\mathrm{PA}$, Branch 1 of $\mathrm{StratifiedCDE}_k$ is already refuted, Branch 2 succeeds, and $\mathrm{EUPOD}_k$'s guard succeeds; Parametric Bounded Löb inside $\mathrm{PA}$ yields $\mathrm{PA} \vdash_{\mathrm{poly}(\log k)} \Phi_{DD}(k)$ for all large $k$.
3. Self-play follows identically inside $I\Sigma_1$, and unexploitability follows immediately from $\Sigma_1$-soundness of $I\Sigma_1$ and $\mathrm{PA}$. $\square$

**Generalization ($m$-Action Ladder Theorem).** Because $\mathrm{PA} = \bigcup_{r \ge 1} I\Sigma_r$ is reflexively stratified ($\mathrm{PA} \vdash \mathrm{Con}(I\Sigma_r)$ for every standard $r \ge 1$, while $I\Sigma_1$ already suffices for PBLT), replacing $\{C, D, E\}$ with an $m$-tier public-goods ladder $A_1 \succ A_2 \succ \dots \succ A_m$ and checking $\Box^{I\Sigma_j}_k$ at tier $j$ ($1 \le j \le m - 2$) and $\Box^{\mathrm{PA}}_k$ at tier $m - 1$ achieves $(A_j, A_j)$ with every tier-$j$ `DUPOC` opponent inside standard $\mathrm{PA}$.

---

### Solution II: Single-Theory Subpolynomial Budget Staggering (`StaggeredCDEBot`)

What if an even stricter reading of Open Problem 10 insists that `DUPOC(k)`, `EUPOD(k)`, and `CDEBot(k)` must all invoke **the exact same single proof-checker $\Box^S$** (forbidding any subtheory $S_0 \subset S$, e.g. when $S = I\Sigma_1$ is finitely axiomatized, or $S = \mathrm{PA}$ is treated monolithically)?

Here **Pudlák's Upper Bound Theorem** (*On the length of proofs of finitistic consistency statements in first order theories*, Logic Colloquium '84, North-Holland 1986, **Theorem 5.4** for finitely axiomatized sequential theories such as $I\Delta_0 + \mathrm{Exp}, I\Sigma_1, \mathrm{GB}$, and **Theorem 5.5**, pp. 190–192, extending the bound explicitly to **$\mathrm{PA}$ and $\mathrm{ZF}$** via Ferrante–Rackoff linear-size partial satisfaction predicates $\mathrm{Sat}_n$) supplies the exact quantitative lever:

> **Fact (Pudlák 1986, Theorems 5.4 & 5.5).** *For $S \in \{I\Delta_0 + \mathrm{Exp},\, I\Sigma_1,\, \mathrm{PA},\, \mathrm{GB},\, \mathrm{ZF}\}$ under binary numeral coding, there exist constants $c_{\mathrm{con}}, d \ge 1$ such that for every $m \in \mathbb{N}$,*
> $$S \vdash_{c_{\mathrm{con}} \cdot m^d} \mathrm{Con}_S(\underline{m}).$$

Now define **`StaggeredCDEBot(k)`** using **only $\Box^S$**, with a **polylogarithmic** Branch-1 budget $b_1(k) := C_1 (\lfloor \log_2 k \rfloor + 1)^{r + 1}$ (where $O((\log k)^r)$ bounds the PBLT proof length in $S$) and full Branch-2 budget $k$:
$$\mathrm{StaggeredCDE}_k(\text{opp}) = \begin{cases} C & \text{if } \Box^S_{b_1(k)}\big(\text{opp}(\ulcorner \mathrm{StaggeredCDE}_k \urcorner) = C\big), \\ D & \text{else if } \Box^S_k\big(\text{opp}(\ulcorner \mathrm{StaggeredCDE}_k \urcorner) = D\big), \\ E & \text{otherwise.} \end{cases}$$

**Theorem 3 (Single-Theory Resolution of Open Problem 10).**
*For any $\Sigma_1$-sound theory $S$ satisfying Critch's bounded derivability axioms (with polylogarithmic PBLT proof-length exponent $r$) and Pudlák's polynomial finitistic consistency upper bound $O(m^d)$ — in particular for $S = \mathrm{PA}$ and $S = I\Sigma_1$ — there exists $\hat{k} \in \mathbb{N}$ such that for all $k \ge \hat{k}$:*
$$\mathrm{outcome}(\mathrm{StaggeredCDE}_k, \mathrm{DUPOC}_k) = (C, C) \quad\text{and}\quad \mathrm{outcome}(\mathrm{StaggeredCDE}_k, \mathrm{EUPOD}_k) = (D, D).$$

*Proof.*
1. **Vs. `DUPOC_S(k)`:** Since $\log_2(b_1(k)) = O(\log \log k) \le O(\log k)$, the PBLT implication $\Box^S_{f(k)} \Phi_{CC}(k) \to \Phi_{CC}(k)$ (with $f(k) := \lfloor b_1(k) / 2 \rfloor \le k$) has proof length $O(\log k)$ in $S$. By Parametric Bounded Löb, the resulting proof of $\Phi_{CC}(k)$ has length $O((\log k)^r) \ll C_1 (\log_2 k + 1)^{r+1} = b_1(k) \le k$ for all large $k$, so both $\Box^S_{b_1(k)}$ and $\Box^S_k$ succeed and return $(C, C)$.
2. **Vs. `EUPOD_S(k)`:** By Pudlák's bound at $m = b_1(k) + c_0 \log_2 k$, $S$ proves $\mathrm{Con}_S(\underline{b_1(k) + c_0 \log_2 k})$ — and hence $\neg \Box^S_{b_1(k)}(\mathrm{EUPOD}_k(\ulcorner \mathrm{StaggeredCDE}_k \urcorner) = C)$ — in proof length
   $$O\!\big(b_1(k)^d\big) = O\!\big((\log k)^{(r+1)d}\big) \;\ll\; k!$$
   Splicing this polylogarithmic refutation of Branch 1 into the $\Phi_{DD}(k)$ Löb implication gives an $S$-proof of $\Box^S_{k/2} \Phi_{DD}(k) \to \Phi_{DD}(k)$ of length $O((\log k)^{(r+1)d})$; by Parametric Bounded Löb, $S$ proves $\Phi_{DD}(k)$ in length $O((\log k)^{(r+1)d q}) \ll k$ for all large $k$, yielding $(D, D)$. $\square$

*(Remark on asymmetric budgets $(m, k)$:* In Theorem 2, `StratifiedCDE_m` vs. `EUPOD_k` requires only $k \ge \mathrm{poly}(\log m + \log k)$, matching Critch's Theorem 4 across exponentially mismatched budgets. In Theorem 3, `StaggeredCDE_m` vs. `EUPOD_k` holds whenever $(\log m)^{(r+1)dq} \ll k$, covering $m = k$, $m = \mathrm{poly}(k)$, and $m \le 2^{k^\varepsilon}$, while failing only if $m$ is tower-exponentially larger than $k$ so that writing $\underline{m}$ already exhausts $k$.)*

---

### Solution III: Proof-Carrying / Selective ZK Certificate Collapse (`ZK-CDEBot`)

If we move from raw source-code inspection to **proof-carrying commitments** ([`POST_FDT_AND_AURORA.md` §2](POST_FDT_AND_AURORA.md)), each player $i$ publishes $(c_i, \pi_i^{(C)}, \pi_i^{(D)})$ where $\pi_i^{(C)}$ is an optional receipt for the $(C, C)$ clause and $\pi_i^{(D)}$ is a receipt for the $(D, D)$-fallback clause. Against `ZK-EUPOD` (which publishes $(c_2, \mathsf{none}, \pi_2^{(D)})$), **"did Player 2 attach a valid $(C, C)$ receipt?"** is a direct primitive-recursive boolean check `Verify(c_2, msg_2.cert_C) = false` on the received message, **not** a $\Pi_1^0$ negative existential $\neg\exists p$ over all proofs in $S$. Thus negative-branch consistency obligations vanish identically even without subtheory stratification or Pudlák's $O(m^d)$ construction.

---

## 4. Honest Mechanization Scope ("No Horseshits" Accounting)

To keep the boundary between what is mechanized in Lean 4 right now and what is cited from first-order proof theory completely transparent:

1. **What `SOA` Mechanizes Unconditionally (`0 sorry`, pure Mathlib `v4.36.0`):**
   - **`SOA/Logic/ProvabilityLogic.lean`:** Full Hilbert + finite Kripke soundness/completeness and decidability of $\mathsf{GL}$, derivation of $\Box p \to \Box\Box p$ from Löb's axiom, constructive de Jongh–Sambin modal fixed-point existence & uniqueness, and $\mathsf{GL}$-equivalence of Bárász/Slepnev/Payor `FairBot` formulations.
   - **`SOA/Logic/BoundedLob.lean`:** Explicit `Nat.log2` polylog-vs-linear threshold bounds, abstract `BoundedSystem`, **Critch's Parametric Bounded Löb Theorem** (`parametric_bounded_lob`), a **concrete consistent `Primrec`-verified DAG proof system** (`ConcreteDAGSystem`, proved via `SOA.Solomonoff.Tactic.primrec_tac`), Critch's asymmetric $G$-fair cooperation theorem (`gfair_bounded_cooperation`), and `CUPOD(k)` self-defection (`cupod_self_defects`).
   - **`SOA/Agency/OpenSource/CDEBot.lean` & `SOA/Agency/Translucency/ZKProgramEquilibrium.lean`:**
     - Proposition 1 (`naive_cdeBot_reduces_to_bounded_consistency`);
     - Theorem 2 (`stratified_cdeBot_solves_open_problem_10` and the $m$-action stratified ladder) over any stratified pair `S₀ ⊆ S` with a **concrete consistent inhabited model** proving joint satisfiability of all axioms;
     - Theorem 3 (`staggered_cdeBot_solves_open_problem_10`) over any single `BoundedSystem` equipped with polynomial bounded-consistency proofs $O(m^d)$ (plus concrete inhabitation); and
     - Solution III (`zk_cdeBot_collapse`) on `Nat.Partrec.Code` via `Code.fixed_point₂`.
2. **What Would Still Be Needed to Push Theorems 2–3 All the Way Down to Raw First-Order `PA` Syntax:**
   - Our `ConcreteDAGSystem` in `BoundedLob.lean` is a genuine, consistent, `Primrec`-checked modal/propositional DAG calculus rather than full first-order Peano Arithmetic `PA`.
   - Instantiating Theorem 2 on literal first-order `PA` syntax in Lean 4 requires coupling `FormalizedFormalLogic/Foundation` (`v4.36.0`, which *already* formalizes $I\Sigma_1$, $\mathrm{PA}$, and $\mathrm{PA} \vdash \mathrm{Con}(I\Sigma_1)$!) with a DAG/abbreviation proof-length measure so `boundedInnerNec` avoids Duclaux et al.'s 96,000-LoC tree-sequent blowup.
   - Instantiating Theorem 3 on literal first-order `PA` syntax without `I\Sigma_1 \subset \mathrm{PA}` additionally requires formalizing Pudlák's (1986) Ferrante–Rackoff linear-length satisfaction formulas $\mathrm{Sat}_n$ (Theorem 5.5), which has never yet been mechanized in any proof assistant.
