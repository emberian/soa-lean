import SOA.Logic.BoundedLob

set_option autoImplicit false

/-!
# Complete 4-Part Solution of Critch–Dennis–Russell (2022) Open Problem 10 (`CDEBot`)

Formalizes the 3-action Extended Prisoner's Dilemma with Encroachment (`C`, `D`, `E`) and
delivers a complete 4-part analysis and resolution of **Critch–Dennis–Russell (2022) Open
Problem 10** (*"Implement a version of `CDEBot` using bounded proof searches, ensuring that
it achieves `(C, C)` with `DUPOC(k)` and `(D, D)` with `EUPOD(k)`"*):

0. **Game-Theoretic Foundations (`Action3`, `epdPayoff`, Double Unexploitability):**
   * Payoff matrix `(C,C)=(2,2)`, `(D,D)=(1,1)`, `(E,E)=(0,0)`, `(D,C)=(3,0)`, `(E,C)=(4,-2)`,
     `(E,D)=(2,-1)` (and symmetric transposes).
   * Proves strict dominance `C < D < E`, unique pure Nash equilibrium `(E, E)`, Pareto ranking
     `(E,E) < (D,D) < (C,C)`, and **double unexploitability** (`cde_doubly_unexploitable`):
     no sound `CDEBot` ever receives `(C, D)`, `(C, E)`, or `(D, E)`.

1. **Part I — Why Naive Equal-Budget Single-Theory `CDEBot(k)` Stalls
   (`naive_cdeBot_reduces_to_bounded_consistency`, `naive_cdeBot_stalls_if_no_short_con`):**
   * Proves that if `EUPOD_S(k)` outputs `D` against `NaiveCDEBot(k)` via a length-`≤ k` proof
     in `S`, then `S` proves its own bounded consistency `¬ □_{k - c_slack} ⊥` in length
     `k + O(log₂ k)` — isolating the exact Friedman–Pudlák consistency hinge!
   * Concludes unconditional stalling to `(E, E)` whenever `S` lacks such short consistency
     proofs, instantiated concretely on `concreteDAGSystem` (`concreteDAG_naive_cdeBot_stalls`).

2. **Part II — Positive Solution 1 via Reflexive Subsystem Stratification
   (`stratified_cdeBot_solves_open_problem_10`, `m_action_stratified_ladder`, `tieredLadder`):**
   * Given `S₀ ⊆ S` (modeling `IΣ₁ ⊂ PA`) where `S₀`-proofs embed linearly into `S` and `S`
     proves `S₀`'s bounded consistency `¬ □₀_m ⊥` in `O(log₂ m)` length, constructs
     `StratifiedCDEBot(k)` (`if □₀_k (opp = C) then C else if □_k (opp = D) then D else E`)
     and proves unconditionally that for all `k ≥ k_hat`:
     1. `outcome(StratifiedCDEBot(k), DUPOC_S(k)) = (C, C)`, AND
     2. `outcome(StratifiedCDEBot(k), EUPOD_S(k)) = (D, D)`.
   * **Generalization (`m_action_stratified_ladder`):** given any finite reflexive chain
     `S₀ ⊂ S₁ ⊂ ... ⊂ S_{m-1}` on `Fin m`, constructs `LadderBot` on `Fin (m + 1)` achieving
     `(j, j)` against every tier-`j` `TierDUPOC_j(k)` for all `k ≥ k_hat`.
   * **Concrete consistent model (`tieredLadder`):** proves non-vacuity via a sound, strictly
     consistent infinite chain of length-indexed proof systems `tieredSystem t`.

3. **Part III — Positive Solution 2 Inside a *Single* Theory `S` via Subpolynomial Budget
   Staggering (`staggered_cdeBot_solves_open_problem_10`, `pudlakSystem`):**
   * Inside a **single** `BoundedSystem S` equipped with Pudlák-type polynomial consistency
     proofs `∀ m, ⊢_S[c * (m + 1)^d + c₀] (¬ □_m ⊥)` (`d ≥ 1`), sets Branch-1's budget to the
     subpolynomial (polylogarithmic) schedule `b₁(k) := (log₂ k + 1)^(max 1 e_d + 1)` and
     Branch-2's budget to `k`.
   * Because Parametric Bounded Löb yields cooperation proofs of length `O((log₂ k)^e_d) ≪ b₁(k)`
     while Pudlák proves Branch-1 failure in length `O(b₁(k)^d) = O((log₂ k)^((e_d+1)d)) ≪ k`,
     proves unconditionally inside the **single theory `S` alone** that for all `k ≥ k_hat`:
     1. `outcome(StaggeredCDEBot(k), DUPOC_S(k)) = (C, C)`, AND
     2. `outcome(StaggeredCDEBot(k), EUPOD_S(k)) = (D, D)`.
   * **Concrete consistent single-theory model with simultaneous sharp separation
     (`pudlak_sharp_separation`):** constructs a single consistent `PudlakBoundedSystem` (`d = 2`)
     proving BOTH a sharp quadratic bounded-consistency lower bound (`NaiveCDEBot` unconditionally
     stalls to `(E, E)`) AND full Open Problem 10 resolution for `StaggeredCDEBot`!

## References

* A. Critch, M. Dennis, S. Russell, *Cooperative and Uncooperative Institution Designs:
  Surprises and Problems in Open-Source Game Theory*, arXiv:2208.07006 (2022), pp. 25–26.
* P. Pudlák, *On the lengths of proofs of finitistic consistency statements in first order
  theories*, Logic Colloquium '84, North-Holland (1986), 165–196.
-/

namespace SOA.Agency.OpenSource.CDEBot

open SOA.Logic.BoundedLob

/-! ### 0. Extended Prisoner's Dilemma with Encroachment (`Action3`) -/

/-- Three-action Extended Prisoner's Dilemma with Encroachment: Cooperate (`C`), Defect (`D`),
and Encroach (`E`). -/
inductive Action3 : Type
  | C
  | D
  | E
  deriving DecidableEq, Repr, Inhabited

/-- Payoff matrix of Critch–Dennis–Russell (2022, p. 26):
`(C,C)=(2,2)`, `(C,D)=(0,3)`, `(C,E)=(-2,4)`, `(D,C)=(3,0)`, `(D,D)=(1,1)`, `(D,E)=(-1,2)`,
`(E,C)=(4,-2)`, `(E,D)=(2,-1)`, `(E,E)=(0,0)`. -/
def epdPayoff : Action3 → Action3 → ℤ × ℤ
  | .C, .C => (2, 2)
  | .C, .D => (0, 3)
  | .C, .E => (-2, 4)
  | .D, .C => (3, 0)
  | .D, .D => (1, 1)
  | .D, .E => (-1, 2)
  | .E, .C => (4, -2)
  | .E, .D => (2, -1)
  | .E, .E => (0, 0)

theorem epd_symm (a b : Action3) : (epdPayoff a b).2 = (epdPayoff b a).1 := by
  cases a <;> cases b <;> rfl

/-- Strict dominance order `C < D < E` for Player 1 against every opponent action. -/
theorem epd_strictly_dominates (b : Action3) :
    (epdPayoff .C b).1 < (epdPayoff .D b).1 ∧ (epdPayoff .D b).1 < (epdPayoff .E b).1 := by
  cases b <;> decide

/-- `(E, E)` is the unique pure Nash equilibrium of the one-shot Extended Prisoner's Dilemma. -/
theorem epd_unique_pure_nash (a b : Action3) :
    ((∀ a', (epdPayoff a' b).1 ≤ (epdPayoff a b).1) ∧
     (∀ b', (epdPayoff a b').2 ≤ (epdPayoff a b).2)) ↔ (a = .E ∧ b = .E) := by
  constructor
  · rintro ⟨h1, h2⟩
    have ha : a = .E := by
      cases a <;> cases b <;> first | rfl | (have := h1 .E; simp [epdPayoff] at this)
    have hb : b = .E := by
      subst ha; cases b <;> first | rfl | (have := h2 .E; simp [epdPayoff] at this)
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun a' => by cases a' <;> decide, fun b' => by cases b' <;> decide⟩

/-- Diagonal Pareto ranking: `(E, E) < (D, D) < (C, C)`. -/
theorem epd_pareto_diagonal :
    (epdPayoff .E .E).1 < (epdPayoff .D .D).1 ∧ (epdPayoff .D .D).1 < (epdPayoff .C .C).1 := by
  decide

/-! #### Executable Semantics of `DUPOC(k)`, `EUPOD(k)`, and `CDEBot(k)` -/

/-- `DUPOC_S(k)` in `Action3`: outputs `C` iff `S` proves `opp == C` in length `≤ k`, else `D`. -/
noncomputable def dupoc3Action {L : PropLang} (S : BoundedSystem L)
    (oppC : ℕ → L.Sent) (k : ℕ) : Action3 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppC k) then .C else .D

/-- `EUPOD_S(k)` in `Action3`: outputs `D` iff `S` proves `opp == D` in length `≤ k`, else `E`. -/
noncomputable def eupod3Action {L : PropLang} (S : BoundedSystem L)
    (oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppD k) then .D else .E

/-- General two-branch `CDEBot`: checks `S₁ ⊢[b₁ k] (opp = C)` first (returning `C`), then
`S₂ ⊢[b₂ k] (opp = D)` (returning `D`), else defaults to `E`. -/
noncomputable def cdeAction {L : PropLang} (S₁ S₂ : BoundedSystem L) (b₁ b₂ : ℕ → ℕ)
    (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  letI := Classical.propDecidable
  if S₁.ThmAt (b₁ k) (oppC k) then .C
  else if S₂.ThmAt (b₂ k) (oppD k) then .D
  else .E

/-- Naive equal-budget single-theory `CDEBot(k)`. -/
noncomputable abbrev naiveCDEBotAction {L : PropLang} (S : BoundedSystem L)
    (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  cdeAction S S id id oppC oppD k

/-- Stratified two-theory `CDEBot(k)` (`S₀` on Branch 1, `S` on Branch 2). -/
noncomputable abbrev stratifiedCDEBotAction {L : PropLang} (S₀ S : BoundedSystem L)
    (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  cdeAction S₀ S id id oppC oppD k

/-- Budget-staggered single-theory `CDEBot(k)` (`b₁ k` on Branch 1, `k` on Branch 2). -/
noncomputable abbrev staggeredCDEBotAction {L : PropLang} (S : BoundedSystem L)
    (b₁ : ℕ → ℕ) (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  cdeAction S S b₁ id oppC oppD k

theorem eupod3_ne_C {L : PropLang} (S : BoundedSystem L) (oppD : ℕ → L.Sent) (k : ℕ) :
    eupod3Action S oppD k ≠ .C := by
  simp only [eupod3Action]; split_ifs <;> decide

/-- **Double Unexploitability of any Sound `CDEBot`:** never receives `(C, D)`, `(C, E)`,
or `(D, E)` against any opponent. -/
theorem cde_doubly_unexploitable {L : PropLang} {S₁ S₂ : BoundedSystem L}
    (I₁ : SoundInterp S₁) (I₂ : SoundInterp S₂)
    (b₁ b₂ : ℕ → ℕ) (oppAct : ℕ → Action3) (oppC oppD : ℕ → L.Sent)
    (hrepC : ∀ k, I₁.holds (oppC k) ↔ oppAct k = .C)
    (hrepD : ∀ k, I₂.holds (oppD k) ↔ oppAct k = .D) (k : ℕ) :
    (cdeAction S₁ S₂ b₁ b₂ oppC oppD k = .C → oppAct k = .C) ∧
    (cdeAction S₁ S₂ b₁ b₂ oppC oppD k = .D → oppAct k = .D) := by
  constructor
  · intro hC
    simp only [cdeAction] at hC
    split_ifs at hC with h1 h2
    exact (hrepC k).mp (I₁.sound h1)
  · intro hD
    simp only [cdeAction] at hD
    split_ifs at hD with h1 h2
    exact (hrepD k).mp (I₂.sound h2)

/-! ### Part I: Why Naive Equal-Budget Single-Theory `CDEBot(k)` Stalls -/

/-- Exact constant proof-length slack `S.c_efq + S.c_mp` in the reduction from
`EUPOD_S(k)(NaiveCDEBot(k)) = D` to bounded consistency of `S`. -/
def conReductionSlack {L : PropLang} (S : BoundedSystem L) : ℕ :=
  S.c_efq + S.c_mp

/-- Explicit additive overhead in `naive_cdeBot_reduces_to_bounded_consistency`. -/
def conReductionConst {L : PropLang} (S : BoundedSystem L) (c_cde : ℕ) : ℕ :=
  c_cde + S.E S.c_efq + S.c_dist + Nat.log2 S.c_efq + 2 * S.c_mp + S.c_comp

/-- **Part I — Consistency Hinge Reduction (`naive_cdeBot_reduces_to_bounded_consistency`):**
Suppose `S` proves `NaiveCDEBot(k)`'s branch-exclusion property
`cdeD k ⟶ ¬ Box_S k (eupodC k)` in length `c_cde + d_cde * log₂ k` (whenever `NaiveCDEBot(k)`
outputs `D`, its Branch-1 search for a length-`≤ k` proof of `eupodC k` failed).
Then for any `k ≥ conReductionSlack S`, if `EUPOD_S(k)` outputs `D` against `NaiveCDEBot(k)`,
`S` proves its own bounded consistency `¬ Box_S (k - c_slack) ⊥` within proof length
`k + conReductionConst S c_cde + (d_cde + 1) * log₂ k`! -/
theorem naive_cdeBot_reduces_to_bounded_consistency {L : PropLang} (S : BoundedSystem L)
    {c_cde d_cde : ℕ} (cdeD eupodC : ℕ → L.Sent)
    (h_excl : ∀ k, S.ThmAt (c_cde + d_cde * Nat.log2 k)
      (L.imp (cdeD k) (L.neg (S.Box k (eupodC k)))))
    (k : ℕ) (hk : conReductionSlack S ≤ k)
    (hD : eupod3Action S cdeD k = .D) :
    S.ThmAt (k + conReductionConst S c_cde + (d_cde + 1) * Nat.log2 k)
      (L.neg (S.Box (k - conReductionSlack S) L.bot)) := by
  have hfound : S.ThmAt k (cdeD k) := by
    simp only [eupod3Action] at hD
    split_ifs at hD with h
    exact h
  have hneg_box : S.ThmAt (c_cde + d_cde * Nat.log2 k + k + S.c_mp)
      (L.neg (S.Box k (eupodC k))) := S.mp (h_excl k) hfound
  let m := k - conReductionSlack S
  have hefq := S.box_map (b := m) (S.thm_efq (eupodC k))
  have hm_eq : S.c_efq + m + S.c_mp = k := by
    simp only [m, conReductionSlack] at hk ⊢; omega
  rw [hm_eq] at hefq
  have hcon := S.thm_comp hefq hneg_box
  refine S.thm_mono ?_ hcon
  have hlogm : Nat.log2 m ≤ Nat.log2 k := log2_mono (by simp only [m]; omega)
  have hmul : (d_cde + 1) * Nat.log2 k = d_cde * Nat.log2 k + Nat.log2 k := by ring
  simp only [conReductionConst]
  omega

/-- **Part I — Unconditional Stall Corollary (`naive_cdeBot_stalls_if_no_short_con`):**
Under any sound interpretation `I` of `S`, if `S` cannot prove its own bounded consistency
`¬ Box_S (k - c_slack) ⊥` within `k + O(log₂ k)` length, then `NaiveCDEBot(k)` and `EUPOD_S(k)`
both stall to mutual encroachment `(E, E)`. -/
theorem naive_cdeBot_stalls_if_no_short_con {L : PropLang} (S : BoundedSystem L)
    (I : SoundInterp S) {c_cde d_cde : ℕ} (cdeD eupodC eupodD : ℕ → L.Sent)
    (hrepC : ∀ k, I.holds (eupodC k) ↔ eupod3Action S cdeD k = .C)
    (hrepD : ∀ k, I.holds (eupodD k) ↔ eupod3Action S cdeD k = .D)
    (h_excl : ∀ k, S.ThmAt (c_cde + d_cde * Nat.log2 k)
      (L.imp (cdeD k) (L.neg (S.Box k (eupodC k)))))
    (k : ℕ) (hk : conReductionSlack S ≤ k)
    (hno_con : ¬ S.ThmAt (k + conReductionConst S c_cde + (d_cde + 1) * Nat.log2 k)
      (L.neg (S.Box (k - conReductionSlack S) L.bot))) :
    naiveCDEBotAction S eupodC eupodD k = .E ∧ eupod3Action S cdeD k = .E := by
  have heu_ne_D : eupod3Action S cdeD k ≠ .D := fun hD =>
    hno_con (naive_cdeBot_reduces_to_bounded_consistency S cdeD eupodC h_excl k hk hD)
  have heu_E : eupod3Action S cdeD k = .E := by
    simp only [eupod3Action] at heu_ne_D ⊢
    split_ifs with h
    · exact False.elim (heu_ne_D (by simp [h]))
    · rfl
  have hnoC : ¬ S.ThmAt k (eupodC k) := fun hC =>
    eupod3_ne_C S cdeD k ((hrepC k).mp (I.sound hC))
  have hnoD : ¬ S.ThmAt k (eupodD k) := fun hD =>
    heu_ne_D ((hrepD k).mp (I.sound hD))
  exact ⟨by simp [naiveCDEBotAction, cdeAction, hnoC, hnoD], heu_E⟩

/-- **Concrete Part I Witness on `concreteDAGSystem`:**
Because `concreteDAGSystem` proves no bounded consistency statement (`concreteDAGSystem_no_bounded_con`),
any `NaiveCDEBot(k)` in `concreteDAGSystem` stalls unconditionally to `(E, E)` against
`EUPOD(k)` for every `k ≥ conReductionSlack concreteDAGSystem`. -/
theorem concreteDAG_naive_cdeBot_stalls
    {c_cde d_cde : ℕ} (cdeD eupodC eupodD : ℕ → DAGSent) (val : ℕ → Prop)
    (hrepC : ∀ k, (dagSoundInterp val).holds (eupodC k) ↔
      eupod3Action concreteDAGSystem cdeD k = .C)
    (hrepD : ∀ k, (dagSoundInterp val).holds (eupodD k) ↔
      eupod3Action concreteDAGSystem cdeD k = .D)
    (h_excl : ∀ k, concreteDAGSystem.ThmAt (c_cde + d_cde * Nat.log2 k)
      (dagLang.imp (cdeD k) (dagLang.neg (concreteDAGSystem.Box k (eupodC k)))))
    (k : ℕ) (hk : conReductionSlack concreteDAGSystem ≤ k) :
    naiveCDEBotAction concreteDAGSystem eupodC eupodD k = .E ∧
      eupod3Action concreteDAGSystem cdeD k = .E :=
  naive_cdeBot_stalls_if_no_short_con concreteDAGSystem (dagSoundInterp val)
    cdeD eupodC eupodD hrepC hrepD h_excl k hk
    (concreteDAGSystem_no_bounded_con _ _)

/-! ### Part II: Positive Solution 1 via Reflexive Subsystem Stratification (`S₀ ⊂ S`) -/

/-- A reflexive stratified pair of bounded proof systems `S₀ ⊆ S` over a shared sentence
language `L` (modeling `IΣ₁ ⊂ PA`):
* every `S₀`-proof embeds linearly into `S` (both externally and internally via `embed_box`),
* `S` proves `S₀`'s bounded consistency `¬ □₀_m ⊥` in `O(log₂ m)` length. -/
structure StratifiedPair (L : PropLang) where
  S₀ : BoundedSystem L
  S : BoundedSystem L
  c_emb : ℕ
  c_emb₀ : ℕ
  c_eb : ℕ
  d_eb : ℕ
  c_con : ℕ
  d_con : ℕ
  hc_emb : 1 ≤ c_emb
  embed_thm : ∀ {m φ}, S₀.ThmAt m φ → S.ThmAt (c_emb * m + c_emb₀) φ
  embed_box : ∀ {m m'} φ, c_emb * m + c_emb₀ ≤ m' →
    S₀.ThmAt (c_eb + d_eb * (Nat.log2 m + Nat.log2 m')) (L.imp (S₀.Box m φ) (S.Box m' φ))
  con_sub : ∀ m, S.ThmAt (c_con + d_con * Nat.log2 m) (L.neg (S₀.Box m L.bot))

/-- Helper: inside a stratified pair `P`, if `S₀` refutes `φ` in length `L_e` and `E₀` is
polynomially bounded, then `S` proves `¬ Box₀ k φ` in polylogarithmic length `O((log₂ k + 1)^deg)`. -/
theorem StratifiedPair.prove_not_box0 {L : PropLang} (P : StratifiedPair L)
    {e_c₀ e_d₀ c_e d_e : ℕ}
    (hE₀ : ∀ a, P.S₀.E a ≤ e_c₀ * (a + 1) ^ e_d₀)
    (φ : ℕ → L.Sent)
    (href : ∀ k, P.S₀.ThmAt (c_e + d_e * Nat.log2 k) (L.neg (φ k))) :
    let deg := max 1 e_d₀
    let K_e := c_e + d_e + 1
    let C_nb :=
      P.c_emb * (P.S₀.c_dist + K_e + e_c₀ * K_e ^ e_d₀ + P.S₀.c_mp + 1) +
      P.c_emb₀ + P.c_con + P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2) + P.S.c_comp + 2
    ∀ k, P.S.ThmAt (C_nb * (Nat.log2 k + 1) ^ deg) (L.neg (P.S₀.Box k (φ k))) := by
  intro deg K_e C_nb k
  let L_e := c_e + d_e * Nat.log2 k
  have hmap := P.S₀.box_map (b := k) (href k)
  have hemb := P.embed_thm hmap
  have hcon := P.con_sub (L_e + k + P.S₀.c_mp)
  have hres := P.S.thm_comp hemb hcon
  refine P.S.thm_mono ?_ hres
  set n := Nat.log2 k + 1
  have hn_pos : 1 ≤ n := by omega
  have hpow1 : 1 ≤ n ^ deg := Nat.one_le_pow _ _ hn_pos
  have hn_le_pow : n ≤ n ^ deg := Nat.le_self_pow (by omega) n
  have hLe_le : L_e + 1 ≤ K_e * n := by
    have h1 : d_e * Nat.log2 k ≤ d_e * n := Nat.mul_le_mul_left d_e (by omega)
    have h2 : c_e + 1 ≤ (c_e + 1) * n := Nat.le_mul_of_pos_right _ hn_pos
    calc L_e + 1 = (c_e + 1) + d_e * Nat.log2 k := by simp only [L_e]; ring
      _ ≤ (c_e + 1) * n + d_e * n := by omega
      _ = K_e * n := by simp only [K_e]; ring
  have hlogLe : Nat.log2 L_e ≤ K_e * n := (log2_le_self L_e).trans (by omega)
  have hELe : P.S₀.E L_e ≤ (e_c₀ * K_e ^ e_d₀) * n ^ deg := by
    have h1 := hE₀ L_e
    have h2 : (L_e + 1) ^ e_d₀ ≤ (K_e * n) ^ e_d₀ := Nat.pow_le_pow_left hLe_le e_d₀
    have h3 : n ^ e_d₀ ≤ n ^ deg := Nat.pow_le_pow_right hn_pos (le_max_right 1 e_d₀)
    calc P.S₀.E L_e ≤ e_c₀ * (L_e + 1) ^ e_d₀ := h1
      _ ≤ e_c₀ * (K_e * n) ^ e_d₀ := Nat.mul_le_mul_left _ h2
      _ = (e_c₀ * K_e ^ e_d₀) * n ^ e_d₀ := by rw [Nat.mul_pow]; ring
      _ ≤ (e_c₀ * K_e ^ e_d₀) * n ^ deg := Nat.mul_le_mul_left _ h3
  have hlog_sum : Nat.log2 (L_e + k + P.S₀.c_mp) ≤
      (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2) * n := by
    have h1 : L_e + k + P.S₀.c_mp ≤ (K_e + P.S₀.c_mp + 1) * (k + 1) := by
      have hle_k : L_e ≤ K_e * (k + 1) := by
        have : n ≤ k + 1 := by have := log2_le_self k; omega
        have := Nat.mul_le_mul_left K_e this
        omega
      have hcmp_k : P.S₀.c_mp ≤ P.S₀.c_mp * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hk1 : k ≤ 1 * (k + 1) := by omega
      calc L_e + k + P.S₀.c_mp
          ≤ K_e * (k + 1) + 1 * (k + 1) + P.S₀.c_mp * (k + 1) := by omega
        _ = (K_e + P.S₀.c_mp + 1) * (k + 1) := by ring
    have h2 := (log2_mono h1).trans (log2_mul_le (K_e + P.S₀.c_mp + 1) (k + 1))
    have hlog_k1 : Nat.log2 (k + 1) ≤ n := by
      have := log2_add_le k 1; simp at this; omega
    have h3 : Nat.log2 (K_e + P.S₀.c_mp + 1) + 1 ≤
        (Nat.log2 (K_e + P.S₀.c_mp + 1) + 1) * n := Nat.le_mul_of_pos_right _ hn_pos
    calc Nat.log2 (L_e + k + P.S₀.c_mp)
        ≤ (Nat.log2 (K_e + P.S₀.c_mp + 1) + 1) * n + n := by omega
      _ = (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2) * n := by ring
  have hA : P.S₀.c_dist + Nat.log2 L_e + Nat.log2 k + P.S₀.E L_e + P.S₀.c_mp ≤
      (P.S₀.c_dist + K_e + e_c₀ * K_e ^ e_d₀ + P.S₀.c_mp + 1) * n ^ deg := by
    have h1 : P.S₀.c_dist + P.S₀.c_mp ≤ (P.S₀.c_dist + P.S₀.c_mp) * n ^ deg :=
      Nat.le_mul_of_pos_right _ hpow1
    have h2 : K_e * n ≤ K_e * n ^ deg := Nat.mul_le_mul_left K_e hn_le_pow
    have h3 : Nat.log2 k ≤ 1 * n ^ deg := by omega
    calc P.S₀.c_dist + Nat.log2 L_e + Nat.log2 k + P.S₀.E L_e + P.S₀.c_mp
        ≤ (P.S₀.c_dist + P.S₀.c_mp) * n ^ deg + K_e * n ^ deg + 1 * n ^ deg +
          (e_c₀ * K_e ^ e_d₀) * n ^ deg := by omega
      _ = (P.S₀.c_dist + K_e + e_c₀ * K_e ^ e_d₀ + P.S₀.c_mp + 1) * n ^ deg := by ring
  have hB : P.c_emb * (P.S₀.c_dist + Nat.log2 L_e + Nat.log2 k + P.S₀.E L_e + P.S₀.c_mp) ≤
      (P.c_emb * (P.S₀.c_dist + K_e + e_c₀ * K_e ^ e_d₀ + P.S₀.c_mp + 1)) * n ^ deg := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left P.c_emb hA
  have hC : P.d_con * Nat.log2 (L_e + k + P.S₀.c_mp) ≤
      (P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2)) * n ^ deg := by
    have h1 := Nat.mul_le_mul_left P.d_con hlog_sum
    have h2 : (P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2)) * n ≤
        (P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2)) * n ^ deg :=
      Nat.mul_le_mul_left _ hn_le_pow
    calc P.d_con * Nat.log2 (L_e + k + P.S₀.c_mp)
        ≤ (P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2)) * n := by
          simpa [Nat.mul_assoc] using h1
      _ ≤ (P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2)) * n ^ deg := h2
  have hD : P.c_emb₀ + P.c_con + P.S.c_comp + 2 ≤
      (P.c_emb₀ + P.c_con + P.S.c_comp + 2) * n ^ deg :=
    Nat.le_mul_of_pos_right _ hpow1
  have hCnb : C_nb * n ^ deg =
      (P.c_emb * (P.S₀.c_dist + K_e + e_c₀ * K_e ^ e_d₀ + P.S₀.c_mp + 1)) * n ^ deg +
      (P.c_emb₀ + P.c_con + P.S.c_comp + 2) * n ^ deg +
      (P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2)) * n ^ deg := by
    simp only [C_nb]; ring
  dsimp only [L_e] at hB hC ⊢
  omega

/-- **Part II — Positive Solution 1 via Reflexive Subsystem Stratification
(`stratified_cdeBot_solves_open_problem_10`):**
In any stratified pair `S₀ ⊆ S` (modeling `IΣ₁ ⊂ PA`) with polynomial expansions and sound
interpretations `I₀, I`, `StratifiedCDEBot(k)` unconditionally achieves:
1. **`(C, C)` against `DUPOC_S(k)`**, AND
2. **`(D, D)` against `EUPOD_S(k)`**,
for all `k ≥ k_hat` (with explicit computable `k_hat`). -/
theorem stratified_cdeBot_solves_open_problem_10 {L : PropLang} (P : StratifiedPair L)
    (I₀ : SoundInterp P.S₀) (I : SoundInterp P.S)
    {e_c₀ e_d₀ e_c e_d : ℕ}
    (hE₀ : ∀ a, P.S₀.E a ≤ e_c₀ * (a + 1) ^ e_d₀)
    (hE : ∀ a, P.S.E a ≤ e_c * (a + 1) ^ e_d)
    -- Matchup 1: `StratifiedCDEBot(k)` vs `DUPOC_S(k)`
    {c1 d1 c2 d2 : ℕ}
    (cdeC₁ dupocC₁ dupocD₁ : ℕ → L.Sent)
    (hrep_cdeC₁ : ∀ k, I₀.holds (cdeC₁ k) ↔
      stratifiedCDEBotAction P.S₀ P.S dupocC₁ dupocD₁ k = .C)
    (hrep_dupC₁ : ∀ k, I₀.holds (dupocC₁ k) ↔ dupoc3Action P.S cdeC₁ k = .C)
    (hspec_cde₁ : ∀ k, P.S₀.ThmAt (c1 + d1 * Nat.log2 k)
      (L.imp (P.S₀.Box k (dupocC₁ k)) (cdeC₁ k)))
    (hspec_dup₁ : ∀ k, P.S₀.ThmAt (c2 + d2 * Nat.log2 k)
      (L.imp (P.S.Box k (cdeC₁ k)) (dupocC₁ k)))
    -- Matchup 2: `StratifiedCDEBot(k)` vs `EUPOD_S(k)`
    {c_e d_e c_b2 d_b2 c_eu d_eu : ℕ}
    (cdeD₂ eupodC₂ eupodD₂ : ℕ → L.Sent)
    (hrep_cdeD₂ : ∀ k, I.holds (cdeD₂ k) ↔
      stratifiedCDEBotAction P.S₀ P.S eupodC₂ eupodD₂ k = .D)
    (hrep_eupD₂ : ∀ k, I.holds (eupodD₂ k) ↔ eupod3Action P.S cdeD₂ k = .D)
    (hspec_eup_notC : ∀ k, P.S₀.ThmAt (c_e + d_e * Nat.log2 k) (L.neg (eupodC₂ k)))
    (hspec_cde₂ : ∀ k, P.S.ThmAt (c_b2 + d_b2 * Nat.log2 k)
      (L.imp (L.neg (P.S₀.Box k (eupodC₂ k))) (L.imp (P.S.Box k (eupodD₂ k)) (cdeD₂ k))))
    (hspec_eup₂ : ∀ k, P.S.ThmAt (c_eu + d_eu * Nat.log2 k)
      (L.imp (P.S.Box k (cdeD₂ k)) (eupodD₂ k))) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      (stratifiedCDEBotAction P.S₀ P.S dupocC₁ dupocD₁ k = .C ∧
        dupoc3Action P.S cdeC₁ k = .C) ∧
      (stratifiedCDEBotAction P.S₀ P.S eupodC₂ eupodD₂ k = .D ∧
        eupod3Action P.S cdeD₂ k = .D) := by
  -- Matchup 1: Parametric Bounded Löb inside `S₀` with linear schedule `f₀ k = k / c_emb - sub₀`
  have hM1 : ∃ k_hat₁ : ℕ, ∀ k, k_hat₁ ≤ k →
      stratifiedCDEBotAction P.S₀ P.S dupocC₁ dupocD₁ k = .C ∧
      dupoc3Action P.S cdeC₁ k = .C := by
    let c_proj₀ := max P.S₀.c_conj_left P.S₀.c_conj_right + P.S₀.c_mp
    let sub₀ := c_proj₀ + P.c_emb₀ + 1
    let f₀ : ℕ → ℕ := fun k => k / P.c_emb - sub₀
    let p₁ : ℕ → L.Sent := fun k => L.conj (cdeC₁ k) (dupocC₁ k)
    let c_step₁ :=
      c1 + c2 +
      2 * P.S₀.c_dist + Nat.log2 P.S₀.c_conj_right + Nat.log2 P.S₀.c_conj_left +
      P.S₀.E P.S₀.c_conj_right + P.S₀.E P.S₀.c_conj_left + 2 * P.S₀.c_mp +
      P.S₀.c_mono + P.c_eb + 2 * Nat.log2 (c_proj₀ + 1) +
      4 * P.S₀.c_comp + P.S₀.c_conj_under + 6 + P.d_eb * (Nat.log2 (c_proj₀ + 1) + 1)
    let d_step₁ := d1 + d2 + 2 * P.d_eb + 6
    let k₀₁ := P.c_emb * (sub₀ + 1)
    have hp₁ : ∀ k, k₀₁ ≤ k →
        P.S₀.ThmAt (c_step₁ + d_step₁ * (Nat.log2 k + 1) ^ 1)
          (L.imp (P.S₀.Box (f₀ k) (p₁ k)) (p₁ k)) := by
      intro k hk
      have hdiv_ge : sub₀ + 1 ≤ k / P.c_emb :=
        (Nat.le_div_iff_mul_le (by have := P.hc_emb; omega)).mpr
          (by simpa [Nat.mul_comm] using hk)
      have hf₀_le : f₀ k ≤ k := by
        have : k / P.c_emb ≤ k := Nat.div_le_self k P.c_emb
        simp only [f₀]; omega
      have hle_R : P.S₀.c_conj_right + f₀ k + P.S₀.c_mp ≤ k := by
        have : k / P.c_emb ≤ k := Nat.div_le_self k P.c_emb
        simp only [f₀, sub₀, c_proj₀]; omega
      have hle_emb : P.c_emb * (P.S₀.c_conj_left + f₀ k + P.S₀.c_mp) + P.c_emb₀ ≤ k := by
        have h1 : P.S₀.c_conj_left + f₀ k + P.S₀.c_mp + P.c_emb₀ ≤ k / P.c_emb := by
          simp only [f₀, sub₀, c_proj₀]; omega
        have h2 : P.c_emb * (P.S₀.c_conj_left + f₀ k + P.S₀.c_mp) + P.c_emb₀ ≤
            P.c_emb * (k / P.c_emb) := by
          have hc := P.hc_emb
          have h3 : P.c_emb * (P.S₀.c_conj_left + f₀ k + P.S₀.c_mp + P.c_emb₀) ≤
              P.c_emb * (k / P.c_emb) := Nat.mul_le_mul_left P.c_emb h1
          have h4 : P.c_emb₀ ≤ P.c_emb * P.c_emb₀ := Nat.le_mul_of_pos_left _ (by omega)
          rw [Nat.mul_add] at h3; omega
        exact h2.trans (Nat.mul_div_le k P.c_emb)
      have hprojR := P.S₀.box_map (b := f₀ k) (P.S₀.thm_conj_right_ax (cdeC₁ k) (dupocC₁ k))
      have hprojL := P.S₀.box_map (b := f₀ k) (P.S₀.thm_conj_left_ax (cdeC₁ k) (dupocC₁ k))
      have hA := P.S₀.thm_comp (P.S₀.thm_comp hprojR (P.S₀.box_mono (dupocC₁ k) hle_R)) (hspec_cde₁ k)
      have hB := P.S₀.thm_comp (P.S₀.thm_comp hprojL (P.embed_box (cdeC₁ k) hle_emb)) (hspec_dup₁ k)
      have hcomb := P.S₀.thm_conj_under hA hB
      refine P.S₀.thm_mono ?_ hcomb
      have hlf : Nat.log2 (f₀ k) ≤ Nat.log2 k := log2_mono hf₀_le
      have hl_r : Nat.log2 (P.S₀.c_conj_right + f₀ k + P.S₀.c_mp) ≤
          Nat.log2 (c_proj₀ + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (P.S₀.c_conj_right + f₀ k + P.S₀.c_mp)
            ≤ Nat.log2 (c_proj₀ + k) := log2_mono (by simp only [c_proj₀]; omega)
          _ ≤ Nat.log2 c_proj₀ + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj₀ + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj₀ ≤ Nat.log2 (c_proj₀ + 1) := log2_mono (Nat.le_succ c_proj₀)
              omega
      have hl_l : Nat.log2 (P.S₀.c_conj_left + f₀ k + P.S₀.c_mp) ≤
          Nat.log2 (c_proj₀ + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (P.S₀.c_conj_left + f₀ k + P.S₀.c_mp)
            ≤ Nat.log2 (c_proj₀ + k) := log2_mono (by simp only [c_proj₀]; omega)
          _ ≤ Nat.log2 c_proj₀ + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj₀ + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj₀ ≤ Nat.log2 (c_proj₀ + 1) := log2_mono (Nat.le_succ c_proj₀)
              omega
      have hdeb : P.d_eb * (Nat.log2 (P.S₀.c_conj_left + f₀ k + P.S₀.c_mp) + Nat.log2 k) ≤
          P.d_eb * (Nat.log2 (c_proj₀ + 1) + 1) + 2 * P.d_eb * Nat.log2 k := by
        calc P.d_eb * (Nat.log2 (P.S₀.c_conj_left + f₀ k + P.S₀.c_mp) + Nat.log2 k)
            ≤ P.d_eb * (Nat.log2 (c_proj₀ + 1) + 1 + 2 * Nat.log2 k) :=
              Nat.mul_le_mul_left P.d_eb (by omega)
          _ = P.d_eb * (Nat.log2 (c_proj₀ + 1) + 1) + 2 * P.d_eb * Nat.log2 k := by ring
      have hexp : d_step₁ * (Nat.log2 k + 1) ^ 1 =
          (d1 + d2 + 2 * P.d_eb + 6) * Nat.log2 k + (d1 + d2 + 2 * P.d_eb + 6) := by
        simp only [d_step₁]; ring
      have hsplit : (d1 + d2 + 2 * P.d_eb + 6) * Nat.log2 k =
          d1 * Nat.log2 k + d2 * Nat.log2 k + 2 * P.d_eb * Nat.log2 k + 6 * Nat.log2 k := by ring
      simp only [c_step₁]
      omega
    have hres := parametric_bounded_lob_linear' P.S₀ (e_c := e_c₀) (e_d := e_d₀)
      (c_p := c_step₁) (d_p := d_step₁) (r_p := 1) (s := P.c_emb) (sub := sub₀)
      (k₀ := k₀₁) P.hc_emb hE₀ p₁ f₀ hp₁
      (fun k _ => by have := Nat.div_le_self k P.c_emb; simp only [f₀]; omega)
      (fun k _ => le_rfl)
    dsimp only at hres
    exact ⟨_, fun k hk =>
      let hholds := I₀.holds_conj.mp (I₀.sound (hres k hk).1)
      ⟨(hrep_cdeC₁ k).mp hholds.1, (hrep_dupC₁ k).mp hholds.2⟩⟩
  -- Matchup 2: `S` proves `¬ Box₀ k (eupodC₂ k)` in polylog length, unlocking Branch 2 + PBLT in `S`
  have hM2 : ∃ k_hat₂ : ℕ, ∀ k, k_hat₂ ≤ k →
      stratifiedCDEBotAction P.S₀ P.S eupodC₂ eupodD₂ k = .D ∧
      eupod3Action P.S cdeD₂ k = .D := by
    let deg₀ := max 1 e_d₀
    let hnb := P.prove_not_box0 hE₀ eupodC₂ hspec_eup_notC
    set K_e := c_e + d_e + 1
    set C_nb :=
      P.c_emb * (P.S₀.c_dist + K_e + e_c₀ * K_e ^ e_d₀ + P.S₀.c_mp + 1) +
      P.c_emb₀ + P.c_con + P.d_con * (Nat.log2 (K_e + P.S₀.c_mp + 1) + 2) + P.S.c_comp + 2
    have hbranch2 : ∀ k, P.S.ThmAt
        ((c_b2 + P.S.c_mp) + (C_nb + d_b2) * (Nat.log2 k + 1) ^ deg₀)
        (L.imp (P.S.Box k (eupodD₂ k)) (cdeD₂ k)) := by
      intro k
      have hnb_k : P.S.ThmAt (C_nb * (Nat.log2 k + 1) ^ deg₀)
          (L.neg (P.S₀.Box k (eupodC₂ k))) := hnb k
      have hm := P.S.mp (hspec_cde₂ k) hnb_k
      refine P.S.thm_mono ?_ hm
      have h1 : Nat.log2 k ≤ (Nat.log2 k + 1) ^ deg₀ :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_self_pow (by omega : deg₀ ≠ 0) (Nat.log2 k + 1)))
      have h2 : d_b2 * Nat.log2 k ≤ d_b2 * (Nat.log2 k + 1) ^ deg₀ :=
        Nat.mul_le_mul_left d_b2 h1
      have h3 : (C_nb + d_b2) * (Nat.log2 k + 1) ^ deg₀ =
          C_nb * (Nat.log2 k + 1) ^ deg₀ + d_b2 * (Nat.log2 k + 1) ^ deg₀ := by ring
      omega
    let c_proj := max P.S.c_conj_left P.S.c_conj_right + P.S.c_mp
    let c_step₂ :=
      (c_b2 + P.S.c_mp) + c_eu +
      2 * P.S.c_dist + Nat.log2 P.S.c_conj_right + Nat.log2 P.S.c_conj_left +
      P.S.E P.S.c_conj_right + P.S.E P.S.c_conj_left + 2 * P.S.c_mp +
      2 * P.S.c_mono + 2 * Nat.log2 (c_proj + 1) +
      4 * P.S.c_comp + P.S.c_conj_under + 6
    let d_step₂ := C_nb + d_b2 + d_eu + 6
    let p₂ : ℕ → L.Sent := fun k => L.conj (cdeD₂ k) (eupodD₂ k)
    let f₂ : ℕ → ℕ := fun k => k - c_proj
    have hp₂ : ∀ k, c_proj ≤ k →
        P.S.ThmAt (c_step₂ + d_step₂ * (Nat.log2 k + 1) ^ deg₀)
          (L.imp (P.S.Box (f₂ k) (p₂ k)) (p₂ k)) := by
      intro k hk
      have hstep := mutual_lob_step P.S (f := f₂ k) (hbranch2 k) (hspec_eup₂ k)
        (by simp only [c_proj, f₂]; omega) (by simp only [c_proj, f₂]; omega)
      refine P.S.thm_mono ?_ hstep
      have hlf : Nat.log2 (f₂ k) ≤ Nat.log2 k := log2_mono (by simp only [f₂]; omega)
      have hl_r : Nat.log2 (P.S.c_conj_right + f₂ k + P.S.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (P.S.c_conj_right + f₂ k + P.S.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f₂]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hl_l : Nat.log2 (P.S.c_conj_left + f₂ k + P.S.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (P.S.c_conj_left + f₂ k + P.S.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f₂]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hlog_pow : Nat.log2 k ≤ (Nat.log2 k + 1) ^ deg₀ :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_self_pow (by omega : deg₀ ≠ 0) (Nat.log2 k + 1)))
      have hdeu : d_eu * Nat.log2 k ≤ d_eu * (Nat.log2 k + 1) ^ deg₀ :=
        Nat.mul_le_mul_left d_eu hlog_pow
      have hsplit : d_step₂ * (Nat.log2 k + 1) ^ deg₀ =
          (C_nb + d_b2) * (Nat.log2 k + 1) ^ deg₀ + d_eu * (Nat.log2 k + 1) ^ deg₀ +
          6 * (Nat.log2 k + 1) ^ deg₀ := by simp only [d_step₂]; ring
      simp only [c_step₂]
      omega
    have hres := parametric_bounded_lob_linear' P.S (e_c := e_c) (e_d := e_d)
      (c_p := c_step₂) (d_p := d_step₂) (r_p := deg₀) (s := 1) (sub := c_proj)
      (k₀ := c_proj) le_rfl hE p₂ f₂ hp₂
      (fun k _ => by simp only [f₂]; omega)
      (fun k _ => by simp only [f₂, Nat.div_one]; exact le_rfl)
    dsimp only at hres
    exact ⟨_, fun k hk =>
      let hholds := I.holds_conj.mp (I.sound (hres k hk).1)
      ⟨(hrep_cdeD₂ k).mp hholds.1, (hrep_eupD₂ k).mp hholds.2⟩⟩
  obtain ⟨k1, hk1⟩ := hM1
  obtain ⟨k2, hk2⟩ := hM2
  exact ⟨max k1 k2, fun k hk => ⟨hk1 k ((le_max_left _ _).trans hk),
    hk2 k ((le_max_right _ _).trans hk)⟩⟩

/-! #### Part IIb: `$m$-Action Stratified Ladder Generalization` (`m_action_stratified_ladder`) -/

/-- A finite reflexive ladder of `m` bounded proof systems `T 0 ⊂ T 1 ⊂ ... ⊂ T (m - 1)` over a
shared language `L` (modeling `IΣ₁ ⊂ IΣ₂ ⊂ ... ⊂ PA` for `m + 1` actions `Fin (m + 1)`). -/
structure StratifiedLadder (L : PropLang) (m : ℕ) where
  T : Fin m → BoundedSystem L
  c_emb : ℕ
  c_emb₀ : ℕ
  c_eb : ℕ
  d_eb : ℕ
  c_con : ℕ
  d_con : ℕ
  hc_emb : 1 ≤ c_emb
  embed_thm : ∀ {i j : Fin m}, i ≤ j → ∀ {b φ},
    (T i).ThmAt b φ → (T j).ThmAt (c_emb * b + c_emb₀) φ
  embed_box : ∀ {i j : Fin m}, i ≤ j → ∀ {b b'} φ, c_emb * b + c_emb₀ ≤ b' →
    (T i).ThmAt (c_eb + d_eb * (Nat.log2 b + Nat.log2 b'))
      (L.imp ((T i).Box b φ) ((T j).Box b' φ))
  con_sub : ∀ {i j : Fin m}, i < j → ∀ b,
    (T j).ThmAt (c_con + d_con * Nat.log2 b) (L.neg ((T i).Box b L.bot))

/-- Extract the `StratifiedPair` connecting any two strictly ordered tiers `i < j` of a ladder. -/
def StratifiedLadder.pair {L : PropLang} {m : ℕ} (Lad : StratifiedLadder L m)
    {i j : Fin m} (hij : i < j) : StratifiedPair L where
  S₀ := Lad.T i
  S := Lad.T j
  c_emb := Lad.c_emb
  c_emb₀ := Lad.c_emb₀
  c_eb := Lad.c_eb
  d_eb := Lad.d_eb
  c_con := Lad.c_con
  d_con := Lad.d_con
  hc_emb := Lad.hc_emb
  embed_thm := Lad.embed_thm (le_of_lt hij)
  embed_box := Lad.embed_box (le_of_lt hij)
  con_sub := Lad.con_sub hij

/-- Executable `LadderBot(k)` on `Fin (m + 1)`: scans tiers `0, 1, ..., m - 1` in order,
returning the first tier `i` for which `T i` proves `opp = i` in length `≤ k`, else defaulting
to the worst action `Fin.last m`. -/
noncomputable def ladderBotAction {L : PropLang} {m : ℕ} (Lad : StratifiedLadder L m)
    (oppAt : Fin m → ℕ → L.Sent) (k : ℕ) : Fin (m + 1) :=
  letI := Classical.propDecidable
  match (List.finRange m).find? (fun i => decide ((Lad.T i).ThmAt k (oppAt i k))) with
  | some i => i.castSucc
  | none => Fin.last m

/-- Executable tier-`j` opponent `TierDUPOC_j(k)` using the top theory `T (m - 1)` (when
`m > 0`): plays `j.castSucc` iff `T top` proves `opp = j` in length `≤ k`, else plays `j.succ`. -/
noncomputable def tierDupocAction {L : PropLang} {m : ℕ} (S_top : BoundedSystem L)
    (j : Fin m) (oppAtJ : ℕ → L.Sent) (k : ℕ) : Fin (m + 1) :=
  letI := Classical.propDecidable
  if S_top.ThmAt k (oppAtJ k) then j.castSucc else j.succ

/-- Helper: fold a list of `r` proven antecedents `⊢[a] αᵢ` into a nested implication
`α₁ ⟶ ... ⟶ αᵣ ⟶ β`. -/
private theorem apply_list_imp {L : PropLang} (S : BoundedSystem L)
    {a b : ℕ} {β : L.Sent} :
    ∀ (xs : List L.Sent),
      (∀ x ∈ xs, S.ThmAt a x) →
      S.ThmAt b (xs.foldr L.imp β) →
      S.ThmAt (b + xs.length * (a + S.c_mp)) β
  | [], _, hb => by simpa using hb
  | x :: xs, hx, hb => by
    have h1 : S.ThmAt (b + a + S.c_mp) (xs.foldr L.imp β) :=
      S.mp hb (hx x (List.mem_cons_self ..))
    have h2 := apply_list_imp S xs (fun y hy => hx y (List.mem_cons_of_mem x hy)) h1
    refine S.thm_mono ?_ h2
    simp only [List.length_cons]
    have : (xs.length + 1) * (a + S.c_mp) = xs.length * (a + S.c_mp) + (a + S.c_mp) := by ring
    omega

/-- **Part IIb — `$m$-Action Stratified Ladder Generalization` (`m_action_stratified_ladder`):**
Given a reflexive ladder `T 0 ⊂ T 1 ⊂ ... ⊂ T (m - 1)` (`m ≥ 1`) where each tier has polynomial
expansion `Eᵢ a ≤ e_c * (a + 1)^e_d` and sound interpretation `Iᵢ`, there exists a single
uniform threshold `k_hat` such that for EVERY target tier `j : Fin m` and EVERY `k ≥ k_hat`,
`LadderBot(k)` and `TierDUPOC_j(k)` achieve the exact mutual tier-`j` outcome `(j, j)`! -/
theorem m_action_stratified_ladder {L : PropLang} {m : ℕ} (hm : 0 < m)
    (Lad : StratifiedLadder L m)
    (I : ∀ i : Fin m, SoundInterp (Lad.T i))
    {e_c e_d : ℕ} (hE : ∀ i : Fin m, ∀ a, (Lad.T i).E a ≤ e_c * (a + 1) ^ e_d)
    -- For each target tier `j : Fin m`, the matchup sentences between `LadderBot` and `TierDUPOC_j`
    (ladAt : Fin m → ℕ → L.Sent)
    (oppAt : Fin m → Fin m → ℕ → L.Sent)
    (hrep_lad : ∀ j : Fin m, ∀ k, (I j).holds (ladAt j k) ↔
      ladderBotAction Lad (oppAt j) k = j.castSucc)
    (hrep_opp : ∀ j : Fin m, ∀ k, (I j).holds (oppAt j j k) ↔
      tierDupocAction (Lad.T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) j (ladAt j) k = j.castSucc)
    -- Specifications (all uniform `O(log₂ k)`):
    {c_e d_e c_l d_l c_t d_t : ℕ}
    (hspec_opp_not_lt : ∀ (j i : Fin m), i < j → ∀ k,
      (Lad.T i).ThmAt (c_e + d_e * Nat.log2 k) (L.neg (oppAt j i k)))
    (hspec_lad_branch : ∀ (j : Fin m) (k : ℕ),
      let prevFails : List L.Sent :=
        ((List.finRange m).filter (fun i => decide (i < j))).map
          (fun i => L.neg ((Lad.T i).Box k (oppAt j i k)))
      (Lad.T j).ThmAt (c_l + d_l * Nat.log2 k)
        (prevFails.foldr L.imp (L.imp ((Lad.T j).Box k (oppAt j j k)) (ladAt j k))))
    (hspec_tier : ∀ (j : Fin m) (k : ℕ),
      (Lad.T j).ThmAt (c_t + d_t * Nat.log2 k)
        (L.imp ((Lad.T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).Box k (ladAt j k)) (oppAt j j k))) :
    ∃ k_hat : ℕ, ∀ (j : Fin m) (k : ℕ), k_hat ≤ k →
      ladderBotAction Lad (oppAt j) k = j.castSucc ∧
      tierDupocAction (Lad.T ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) j (ladAt j) k = j.castSucc := by
  let topIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have htier_exists : ∀ j : Fin m, ∃ k_j : ℕ, ∀ k, k_j ≤ k →
      ladderBotAction Lad (oppAt j) k = j.castSucc ∧
      tierDupocAction (Lad.T topIdx) j (ladAt j) k = j.castSucc := by
    intro j
    let Sj := Lad.T j
    let deg := max 1 e_d
    let K_e := c_e + d_e + 1
    let prevIdx := (List.finRange m).filter (fun i => decide (i < j))
    let prevFails : ℕ → List L.Sent := fun k =>
      prevIdx.map fun i => L.neg ((Lad.T i).Box k (oppAt j i k))
    -- Compute uniform polylog cost bound across all earlier tiers `i < j`
    let C_nb_of (i : Fin m) : ℕ :=
      Lad.c_emb * ((Lad.T i).c_dist + K_e + e_c * K_e ^ e_d + (Lad.T i).c_mp + 1) +
      Lad.c_emb₀ + Lad.c_con + Lad.d_con * (Nat.log2 (K_e + (Lad.T i).c_mp + 1) + 2) +
      Sj.c_comp + 2
    let C_nb_max : ℕ := (List.finRange m).foldr (fun i acc => max (C_nb_of i) acc) 0
    have hC_nb_le : ∀ i : Fin m, C_nb_of i ≤ C_nb_max := by
      intro i
      have hmem : i ∈ List.finRange m := List.mem_finRange i
      have hfold : ∀ (l : List (Fin m)), i ∈ l →
          C_nb_of i ≤ l.foldr (fun x acc => max (C_nb_of x) acc) 0 := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons x xs ih =>
          simp only [List.mem_cons] at hl
          simp only [List.foldr_cons]
          rcases hl with rfl | hxs
          · exact le_max_left _ _
          · exact (ih hxs).trans (le_max_right _ _)
      exact hfold _ hmem
    -- Discharge all prior branch failures `i < j` inside `Sj` in polylog length
    have hbranch_j : ∀ k, Sj.ThmAt
        (c_l + m * Sj.c_mp + (d_l + m * C_nb_max) * (Nat.log2 k + 1) ^ deg)
        (L.imp (Sj.Box k (oppAt j j k)) (ladAt j k)) := by
      intro k
      have hall : ∀ x ∈ prevFails k, Sj.ThmAt (C_nb_max * (Nat.log2 k + 1) ^ deg) x := by
        intro x hx
        simp only [prevFails, prevIdx, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq] at hx
        rcases hx with ⟨i, hij, rfl⟩
        have hnb := (Lad.pair hij).prove_not_box0 (hE i) (oppAt j i) (hspec_opp_not_lt j i hij) k
        exact Sj.thm_mono (Nat.mul_le_mul_right _ (hC_nb_le i)) hnb
      have happ := apply_list_imp Sj (prevFails k) hall (hspec_lad_branch j k)
      refine Sj.thm_mono ?_ happ
      have hlen_le : (prevFails k).length ≤ m := by
        calc (prevFails k).length = prevIdx.length := List.length_map ..
          _ ≤ (List.finRange m).length := List.length_filter_le ..
          _ = m := List.length_finRange
      have hlog_pow : Nat.log2 k ≤ (Nat.log2 k + 1) ^ deg :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_self_pow (by omega : deg ≠ 0) (Nat.log2 k + 1)))
      have hdl : d_l * Nat.log2 k ≤ d_l * (Nat.log2 k + 1) ^ deg :=
        Nat.mul_le_mul_left d_l hlog_pow
      have hmul_len : (prevFails k).length * (C_nb_max * (Nat.log2 k + 1) ^ deg + Sj.c_mp) ≤
          m * (C_nb_max * (Nat.log2 k + 1) ^ deg + Sj.c_mp) :=
        Nat.mul_le_mul_right _ hlen_le
      have hexp1 : m * (C_nb_max * (Nat.log2 k + 1) ^ deg + Sj.c_mp) =
          (m * C_nb_max) * (Nat.log2 k + 1) ^ deg + m * Sj.c_mp := by ring
      have hexp2 : (d_l + m * C_nb_max) * (Nat.log2 k + 1) ^ deg =
          d_l * (Nat.log2 k + 1) ^ deg + (m * C_nb_max) * (Nat.log2 k + 1) ^ deg := by ring
      omega
    -- Now run Parametric Bounded Löb inside `Sj` using `embed_box` from `j` to `topIdx`!
    have hj_le_top : j ≤ topIdx := Nat.le_sub_one_of_lt j.2
    let c_proj := max Sj.c_conj_left Sj.c_conj_right + Sj.c_mp
    let sub := c_proj + Lad.c_emb₀ + 1
    let f : ℕ → ℕ := fun k => k / Lad.c_emb - sub
    let p : ℕ → L.Sent := fun k => L.conj (ladAt j k) (oppAt j j k)
    let c_step :=
      (c_l + m * Sj.c_mp) + c_t +
      2 * Sj.c_dist + Nat.log2 Sj.c_conj_right + Nat.log2 Sj.c_conj_left +
      Sj.E Sj.c_conj_right + Sj.E Sj.c_conj_left + 2 * Sj.c_mp +
      Sj.c_mono + Lad.c_eb + 2 * Nat.log2 (c_proj + 1) +
      4 * Sj.c_comp + Sj.c_conj_under + 6 + Lad.d_eb * (Nat.log2 (c_proj + 1) + 1)
    let d_step := (d_l + m * C_nb_max) + d_t + 2 * Lad.d_eb + 6
    let k₀ := Lad.c_emb * (sub + 1)
    have hp : ∀ k, k₀ ≤ k →
        Sj.ThmAt (c_step + d_step * (Nat.log2 k + 1) ^ deg)
          (L.imp (Sj.Box (f k) (p k)) (p k)) := by
      intro k hk
      have hdiv_ge : sub + 1 ≤ k / Lad.c_emb :=
        (Nat.le_div_iff_mul_le (by have := Lad.hc_emb; omega)).mpr
          (by simpa [Nat.mul_comm] using hk)
      have hf_le : f k ≤ k := by
        have := Nat.div_le_self k Lad.c_emb; simp only [f]; omega
      have hle_R : Sj.c_conj_right + f k + Sj.c_mp ≤ k := by
        have := Nat.div_le_self k Lad.c_emb; simp only [f, sub, c_proj]; omega
      have hle_emb : Lad.c_emb * (Sj.c_conj_left + f k + Sj.c_mp) + Lad.c_emb₀ ≤ k := by
        have h1 : Sj.c_conj_left + f k + Sj.c_mp + Lad.c_emb₀ ≤ k / Lad.c_emb := by
          simp only [f, sub, c_proj]; omega
        have h2 : Lad.c_emb * (Sj.c_conj_left + f k + Sj.c_mp) + Lad.c_emb₀ ≤
            Lad.c_emb * (k / Lad.c_emb) := by
          have hc := Lad.hc_emb
          have h3 := Nat.mul_le_mul_left Lad.c_emb h1
          have h4 : Lad.c_emb₀ ≤ Lad.c_emb * Lad.c_emb₀ := Nat.le_mul_of_pos_left _ (by omega)
          rw [Nat.mul_add] at h3; omega
        exact h2.trans (Nat.mul_div_le k Lad.c_emb)
      have hprojR := Sj.box_map (b := f k) (Sj.thm_conj_right_ax (ladAt j k) (oppAt j j k))
      have hprojL := Sj.box_map (b := f k) (Sj.thm_conj_left_ax (ladAt j k) (oppAt j j k))
      have hA := Sj.thm_comp (Sj.thm_comp hprojR (Sj.box_mono (oppAt j j k) hle_R)) (hbranch_j k)
      have hB := Sj.thm_comp (Sj.thm_comp hprojL (Lad.embed_box hj_le_top (ladAt j k) hle_emb))
        (hspec_tier j k)
      have hcomb := Sj.thm_conj_under hA hB
      refine Sj.thm_mono ?_ hcomb
      have hlf : Nat.log2 (f k) ≤ Nat.log2 k := log2_mono hf_le
      have hl_r : Nat.log2 (Sj.c_conj_right + f k + Sj.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (Sj.c_conj_right + f k + Sj.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hl_l : Nat.log2 (Sj.c_conj_left + f k + Sj.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (Sj.c_conj_left + f k + Sj.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hlog_pow : Nat.log2 k ≤ (Nat.log2 k + 1) ^ deg :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_self_pow (by omega : deg ≠ 0) (Nat.log2 k + 1)))
      have hdeb : Lad.d_eb * (Nat.log2 (Sj.c_conj_left + f k + Sj.c_mp) + Nat.log2 k) ≤
          Lad.d_eb * (Nat.log2 (c_proj + 1) + 1) + 2 * Lad.d_eb * (Nat.log2 k + 1) ^ deg := by
        calc Lad.d_eb * (Nat.log2 (Sj.c_conj_left + f k + Sj.c_mp) + Nat.log2 k)
            ≤ Lad.d_eb * (Nat.log2 (c_proj + 1) + 1 + 2 * (Nat.log2 k + 1) ^ deg) :=
              Nat.mul_le_mul_left Lad.d_eb (by omega)
          _ = Lad.d_eb * (Nat.log2 (c_proj + 1) + 1) + 2 * Lad.d_eb * (Nat.log2 k + 1) ^ deg := by
              ring
      have hdt : d_t * Nat.log2 k ≤ d_t * (Nat.log2 k + 1) ^ deg :=
        Nat.mul_le_mul_left d_t hlog_pow
      have hsplit : d_step * (Nat.log2 k + 1) ^ deg =
          (d_l + m * C_nb_max) * (Nat.log2 k + 1) ^ deg +
          d_t * (Nat.log2 k + 1) ^ deg +
          2 * Lad.d_eb * (Nat.log2 k + 1) ^ deg +
          6 * (Nat.log2 k + 1) ^ deg := by simp only [d_step]; ring
      simp only [c_step]
      omega
    have hres := parametric_bounded_lob_linear' Sj (e_c := e_c) (e_d := e_d)
      (c_p := c_step) (d_p := d_step) (r_p := deg) (s := Lad.c_emb) (sub := sub)
      (k₀ := k₀) Lad.hc_emb (hE j) p f hp
      (fun k _ => by have := Nat.div_le_self k Lad.c_emb; simp only [f]; omega)
      (fun k _ => le_rfl)
    dsimp only at hres
    exact ⟨_, fun k hk =>
      let hholds := (I j).holds_conj.mp ((I j).sound (hres k hk).1)
      ⟨(hrep_lad j k).mp hholds.1, (hrep_opp j k).mp hholds.2⟩⟩
  -- Take the finite maximum of thresholds across all `j : Fin m`
  choose k_of hk_of using htier_exists
  let k_hat : ℕ := (List.finRange m).foldr (fun j acc => max (k_of j) acc) 0
  have hle_hat : ∀ j : Fin m, k_of j ≤ k_hat := by
    intro j
    have hfold : ∀ (l : List (Fin m)), j ∈ l →
        k_of j ≤ l.foldr (fun x acc => max (k_of x) acc) 0 := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons x xs ih =>
        simp only [List.mem_cons] at hl
        simp only [List.foldr_cons]
        rcases hl with rfl | hxs
        · exact le_max_left _ _
        · exact (ih hxs).trans (le_max_right _ _)
    exact hfold _ (List.mem_finRange j)
  exact ⟨k_hat, fun j k hk => hk_of j k ((hle_hat j).trans hk)⟩

/-! #### Concrete Consistent Model for Part II (`StratifiedPair` and `StratifiedLadder m`) -/

/-- Tiered sentence language with tier-indexed bounded provability `box t k φ` and
tier-indexed Löb fixed points `lobFix t b φ`. -/
inductive TieredSent : Type
  | atom (n : ℕ)
  | bot
  | imp (p q : TieredSent)
  | box (t k : ℕ) (p : TieredSent)
  | lobFix (t b : ℕ) (p : TieredSent)
  deriving DecidableEq, Inhabited

def tieredLang : PropLang where
  Sent := TieredSent
  bot := .bot
  imp := .imp

/-- Concrete length-indexed derivability `TieredDer t k φ` at tier `t` within length `k`:
each tier `t` includes all axioms/rules of lower tiers `i ≤ t`, linear embedding `embedBox`,
and consistency axioms `¬ Box i m ⊥` for strictly lower tiers `i < t`! -/
inductive TieredDer : ℕ → ℕ → TieredSent → Prop where
  | mono {t a b φ} : a ≤ b → TieredDer t a φ → TieredDer t b φ
  | axK (t : ℕ) (p q : TieredSent) : TieredDer t 1 (.imp p (.imp q p))
  | axS (t : ℕ) (p q r : TieredSent) :
      TieredDer t 1 (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | axDNE (t : ℕ) (p : TieredSent) :
      TieredDer t 1 (.imp (tieredLang.neg (tieredLang.neg p)) p)
  | mp {t a b φ ψ} :
      TieredDer t a (.imp φ ψ) → TieredDer t b φ → TieredDer t (a + b + 1) ψ
  | boxMono {t a b} (p : TieredSent) : a ≤ b →
      TieredDer t (1 + Nat.log2 a + Nat.log2 b) (.imp (.box t a p) (.box t b p))
  | boxDist (t a b : ℕ) (p q : TieredSent) :
      TieredDer t (1 + Nat.log2 a + Nat.log2 b)
        (.imp (.box t a (.imp p q)) (.imp (.box t b p) (.box t (a + b + 1) q)))
  | extNec {t a φ} : TieredDer t a φ → TieredDer t (2 * a + 2) (.box t a φ)
  | innerNec (t a : ℕ) (p : TieredSent) :
      TieredDer t (1 + Nat.log2 a) (.imp (.box t a p) (.box t (2 * a + 2) (.box t a p)))
  | diagFwd (t b : ℕ) (p : TieredSent) :
      TieredDer t (1 + Nat.log2 b) (.imp (.lobFix t b p) (.imp (.box t b (.lobFix t b p)) p))
  | diagBwd (t b : ℕ) (p : TieredSent) :
      TieredDer t (1 + Nat.log2 b) (.imp (.imp (.box t b (.lobFix t b p)) p) (.lobFix t b p))
  | embedLift {i j a φ} : i ≤ j → TieredDer i a φ → TieredDer j a φ
  | embedBox {i j a b} (p : TieredSent) : i ≤ j → a ≤ b →
      TieredDer i (1 + (Nat.log2 a + Nat.log2 b)) (.imp (.box i a p) (.box j b p))
  | conLower {i t a} : i < t → TieredDer t (1 + Nat.log2 a) (tieredLang.neg (.box i a .bot))

/-- Sound truth interpretation of `TieredSent`. -/
def tieredEval : TieredSent → Prop
  | .atom _ => True
  | .bot => False
  | .imp p q => tieredEval p → tieredEval q
  | .box t k p => TieredDer t k p
  | .lobFix t b p => TieredDer t b (.lobFix t b p) → tieredEval p

/-- **Soundness of the infinite reflexive tower `TieredDer`:** proved by strong induction on
tier `t` (so `conLower` at tier `i < t` uses consistency already proved at tier `i`!). -/
theorem tieredDer_sound : ∀ t, ∀ {k φ}, TieredDer t k φ → tieredEval φ := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ {k φ}, TieredDer t k φ → tieredEval φ) t fun t ih => ?_
  have haux : ∀ {s k φ}, TieredDer s k φ → s ≤ t → tieredEval φ := by
    intro s k φ h
    induction h with
    | mono _ _ ihp => intro hs; exact ihp hs
    | axK _ _ _ => intro _ ha _; exact ha
    | axS _ _ _ _ => intro _ h1 h2 h3; exact h1 h3 (h2 h3)
    | axDNE _ _ => intro _ hnn; exact Classical.byContradiction fun hp => hnn hp
    | mp _ _ ih1 ih2 => intro hs; exact ih1 hs (ih2 hs)
    | boxMono _ hab => intro _ h; exact .mono hab h
    | boxDist _ _ _ _ _ => intro _ h1 h2; exact .mp h1 h2
    | extNec h => intro _; exact h
    | innerNec _ _ _ => intro _ h; exact .extNec h
    | diagFwd _ _ _ => intro _; exact id
    | diagBwd _ _ _ => intro _; exact id
    | embedLift hij _ ih1 => intro hs; exact ih1 (hij.trans hs)
    | embedBox _ hij hab => intro _ h; exact .mono hab (.embedLift hij h)
    | conLower hit => intro hs hbot; exact ih _ (lt_of_lt_of_le hit hs) (show TieredDer _ _ .bot from hbot)
  exact fun {_ _} h => haux h le_rfl

/-- Concrete `BoundedSystem` at tier `t` of the reflexive tower. -/
def tieredSystem (t : ℕ) : BoundedSystem tieredLang where
  ThmAt := TieredDer t
  Box := TieredSent.box t
  E := fun a => 2 * a + 2
  c_ax := 1
  c_mp := 1
  c_mono := 1
  c_dist := 1
  c_nec := 1
  c_diag := 1
  d_diag := 1
  E_mono := fun _ _ h => by dsimp only; omega
  thm_mono := fun hab h => .mono hab h
  ax_k := .axK t
  ax_s := .axS t
  ax_dne := .axDNE t
  mp := .mp
  box_mono := fun φ hab => .boxMono φ hab
  box_dist := .boxDist t
  ext_nec := .extNec
  inner_nec := .innerNec t
  param_diag := fun b p =>
    ⟨fun k => .lobFix t (b k) (p k),
     fun k => .mono (by omega) (.diagFwd t (b k) (p k)),
     fun k => .mono (by omega) (.diagBwd t (b k) (p k))⟩

/-- Sound interpretation at every tier `t` of the reflexive tower. -/
def tieredSoundInterp (t : ℕ) : SoundInterp (tieredSystem t) where
  holds := tieredEval
  holds_bot := fun h => h
  holds_imp := Iff.rfl
  holds_box := Iff.rfl
  sound := tieredDer_sound t

/-- Strict consistency of every tier `t` of `tieredSystem`. -/
theorem tieredSystem_consistent (t k : ℕ) : ¬ (tieredSystem t).ThmAt k .bot :=
  (tieredSoundInterp t).consistent k

/-- **Concrete Non-Vacuity Witness for `StratifiedLadder m` (for EVERY `m : ℕ`) and
`StratifiedPair` (`m = 2`):** all tiers `0 < 1 < ... < m - 1` are simultaneously consistent! -/
def concreteTieredLadder (m : ℕ) : StratifiedLadder tieredLang m where
  T := fun i => tieredSystem i.val
  c_emb := 1
  c_emb₀ := 0
  c_eb := 1
  d_eb := 1
  c_con := 1
  d_con := 1
  hc_emb := le_rfl
  embed_thm := fun {i j} hij {b φ} h => by
    change TieredDer j.val (1 * b + 0) φ
    simpa using TieredDer.embedLift hij h
  embed_box := fun {i j} hij {b b'} φ hbb' => by
    change TieredDer i.val (1 + 1 * (Nat.log2 b + Nat.log2 b'))
      ((TieredSent.box i.val b φ).imp (TieredSent.box j.val b' φ))
    simpa [one_mul] using TieredDer.embedBox φ hij (by omega : b ≤ b')
  con_sub := fun {i j} hij b => by
    change TieredDer j.val (1 + 1 * Nat.log2 b) (tieredLang.neg (.box i.val b .bot))
    simpa [one_mul] using TieredDer.conLower hij (a := b)

/-- Concrete consistent `StratifiedPair` (`tieredSystem 0 ⊂ tieredSystem 1`). -/
def concreteStratifiedPair : StratifiedPair tieredLang :=
  (concreteTieredLadder 2).pair (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)

/-! ### Part III: Positive Solution 2 Inside a *Single* Theory `S` via Subpolynomial Budget Staggering -/

/-- A single `BoundedSystem S` equipped with polynomial expansion `E a ≤ e_c * (a + 1)^e_d`
and Pudlák-type polynomial-length proofs of bounded consistency:
`∀ m, ⊢_S[c_con * (m + 1)^d_con + c_con₀] (¬ □_m ⊥)` (`d_con ≥ 1`). -/
structure PudlakBoundedSystem (L : PropLang) extends BoundedSystem L where
  e_c : ℕ
  e_d : ℕ
  hE : ∀ a, E a ≤ e_c * (a + 1) ^ e_d
  c_con : ℕ
  c_con₀ : ℕ
  d_con : ℕ
  hd_con : 1 ≤ d_con
  pudlak_con : ∀ m, ThmAt (c_con * (m + 1) ^ d_con + c_con₀) (L.neg (Box m L.bot))

/-- Subpolynomial (polylogarithmic) Branch-1 budget schedule for `StaggeredCDEBot(k)`:
strictly exceeds Parametric Bounded Löb's `O((log₂ k)^e_d)` cooperation proof length, yet
remains subpolynomial (`o(k^ε)` for every `ε > 0`) so Pudlák consistency proofs for `b₁(k)`
still have polylogarithmic length `O((log₂ k)^((e_d + 1) * d_con)) ≪ k`! -/
def staggeredBudget (e_d k : ℕ) : ℕ :=
  (Nat.log2 k + 1) ^ (max 1 e_d + 1)

/-- **Part III — Positive Solution 2 Inside a *Single* Theory `S` via Subpolynomial Budget
Staggering (`staggered_cdeBot_solves_open_problem_10`):**
Using ONLY the single theory `P.toBoundedSystem` (NO subsystem `S₀`!), `StaggeredCDEBot(k)`
with Branch-1 budget `b₁ k := staggeredBudget P.e_d k` and Branch-2 budget `k` achieves:
1. **`(C, C)` against `DUPOC_S(k)`**, AND
2. **`(D, D)` against `EUPOD_S(k)`**,
for all `k ≥ k_hat` (with explicit computable `k_hat`). -/
theorem staggered_cdeBot_solves_open_problem_10 {L : PropLang} (P : PudlakBoundedSystem L)
    (I : SoundInterp P.toBoundedSystem)
    -- Matchup 1: `StaggeredCDEBot(k)` vs `DUPOC_S(k)`
    {c1 d1 c2 d2 : ℕ}
    (cdeC₁ dupocC₁ dupocD₁ : ℕ → L.Sent)
    (hrep_cdeC₁ : ∀ k, I.holds (cdeC₁ k) ↔
      staggeredCDEBotAction P.toBoundedSystem (staggeredBudget P.e_d) dupocC₁ dupocD₁ k = .C)
    (hrep_dupC₁ : ∀ k, I.holds (dupocC₁ k) ↔ dupoc3Action P.toBoundedSystem cdeC₁ k = .C)
    (hspec_cde₁ : ∀ k, P.ThmAt (c1 + d1 * Nat.log2 k)
      (L.imp (P.Box (staggeredBudget P.e_d k) (dupocC₁ k)) (cdeC₁ k)))
    (hspec_dup₁ : ∀ k, P.ThmAt (c2 + d2 * Nat.log2 k)
      (L.imp (P.Box k (cdeC₁ k)) (dupocC₁ k)))
    -- Matchup 2: `StaggeredCDEBot(k)` vs `EUPOD_S(k)`
    {c_e d_e c_b2 d_b2 c_eu d_eu : ℕ}
    (cdeD₂ eupodC₂ eupodD₂ : ℕ → L.Sent)
    (hrep_cdeD₂ : ∀ k, I.holds (cdeD₂ k) ↔
      staggeredCDEBotAction P.toBoundedSystem (staggeredBudget P.e_d) eupodC₂ eupodD₂ k = .D)
    (hrep_eupD₂ : ∀ k, I.holds (eupodD₂ k) ↔ eupod3Action P.toBoundedSystem cdeD₂ k = .D)
    (hspec_eup_notC : ∀ k, P.ThmAt (c_e + d_e * Nat.log2 k) (L.neg (eupodC₂ k)))
    (hspec_cde₂ : ∀ k, P.ThmAt (c_b2 + d_b2 * Nat.log2 k)
      (L.imp (L.neg (P.Box (staggeredBudget P.e_d k) (eupodC₂ k)))
        (L.imp (P.Box k (eupodD₂ k)) (cdeD₂ k))))
    (hspec_eup₂ : ∀ k, P.ThmAt (c_eu + d_eu * Nat.log2 k)
      (L.imp (P.Box k (cdeD₂ k)) (eupodD₂ k))) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      (staggeredCDEBotAction P.toBoundedSystem (staggeredBudget P.e_d) dupocC₁ dupocD₁ k = .C ∧
        dupoc3Action P.toBoundedSystem cdeC₁ k = .C) ∧
      (staggeredCDEBotAction P.toBoundedSystem (staggeredBudget P.e_d) eupodC₂ eupodD₂ k = .D ∧
        eupod3Action P.toBoundedSystem cdeD₂ k = .D) := by
  let S := P.toBoundedSystem
  let b₁ : ℕ → ℕ := staggeredBudget P.e_d
  let ed := max 1 P.e_d
  -- Matchup 1: PBLT at subpolynomial budget `f₁ k := b₁ k - c_proj`!
  have hM1 : ∃ k_hat₁ : ℕ, ∀ k, k_hat₁ ≤ k →
      staggeredCDEBotAction S b₁ dupocC₁ dupocD₁ k = .C ∧
      dupoc3Action S cdeC₁ k = .C := by
    let c_proj := max S.c_conj_left S.c_conj_right + S.c_mp
    let f₁ : ℕ → ℕ := fun k => b₁ k - c_proj
    let p₁ : ℕ → L.Sent := fun k => L.conj (cdeC₁ k) (dupocC₁ k)
    let c_step₁ :=
      c1 + c2 +
      2 * S.c_dist + Nat.log2 S.c_conj_right + Nat.log2 S.c_conj_left +
      S.E S.c_conj_right + S.E S.c_conj_left + 2 * S.c_mp +
      2 * S.c_mono + 2 * Nat.log2 (c_proj + 1) +
      4 * S.c_comp + S.c_conj_under + 6
    let d_step₁ := d1 + d2 + 6
    let C_tgt := S.pbltTargetPolyCoeff P.e_c P.e_d c_step₁ d_step₁ 0 (ed + 1)
    let k₀₁ := max (polyLogThreshold 1 (ed + 1)) (2 ^ (C_tgt + c_proj + 1))
    have hb₁_le_k : ∀ k, k₀₁ ≤ k → b₁ k ≤ k := fun k hk => by
      have h1 := polyLog_le_linear 1 (ed + 1) k ((le_max_left _ _).trans hk)
      simpa [b₁, staggeredBudget, ed] using h1
    have hp₁ : ∀ k, k₀₁ ≤ k →
        S.ThmAt (c_step₁ + d_step₁ * (Nat.log2 k + 1) ^ 1)
          (L.imp (S.Box (f₁ k) (p₁ k)) (p₁ k)) := by
      intro k hk
      have hbk_le := hb₁_le_k k hk
      have hbc : c_proj ≤ b₁ k := by
        have hk_pow : 2 ^ (C_tgt + c_proj + 1) ≤ k := (le_max_right _ _).trans hk
        have hk_ne : k ≠ 0 := by have : 1 ≤ 2 ^ (C_tgt + c_proj + 1) := Nat.one_le_two_pow; omega
        have hlog : C_tgt + c_proj + 1 ≤ Nat.log2 k := (Nat.le_log2 hk_ne).mpr hk_pow
        have hpow : Nat.log2 k + 1 ≤ b₁ k := Nat.le_self_pow (by omega) (Nat.log2 k + 1)
        omega
      have hstep := mutual_lob_step S (f := f₁ k) (hspec_cde₁ k) (hspec_dup₁ k)
        (by simp only [c_proj, f₁, b₁] at hbc ⊢; omega)
        (by simp only [c_proj, f₁, b₁] at hbc hbk_le ⊢; omega)
      refine S.thm_mono ?_ hstep
      have hlb₁ : Nat.log2 (staggeredBudget P.e_d k) ≤ Nat.log2 k := log2_mono hbk_le
      have hlf : Nat.log2 (f₁ k) ≤ Nat.log2 k := log2_mono ((Nat.sub_le _ _).trans hbk_le)
      have hl_r : Nat.log2 (S.c_conj_right + f₁ k + S.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (S.c_conj_right + f₁ k + S.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f₁]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hl_l : Nat.log2 (S.c_conj_left + f₁ k + S.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (S.c_conj_left + f₁ k + S.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f₁]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hexp : d_step₁ * (Nat.log2 k + 1) ^ 1 =
          (d1 + d2 + 6) * Nat.log2 k + (d1 + d2 + 6) := by simp only [d_step₁]; ring
      have hsplit : (d1 + d2 + 6) * Nat.log2 k =
          d1 * Nat.log2 k + d2 * Nat.log2 k + 6 * Nat.log2 k := by ring
      simp only [c_step₁]
      omega
    have hres := S.parametric_bounded_lob (e_c := P.e_c) (e_d := P.e_d)
      (c_p := c_step₁) (d_p := d_step₁) (c_f := 0) (d_f := ed + 1) (r_p := 1) (k₀ := k₀₁)
      P.hE p₁ f₁ hp₁
      (fun k hk => by
        have h1 : Nat.log2 (f₁ k) ≤ Nat.log2 k :=
          log2_mono ((Nat.sub_le _ _).trans (hb₁_le_k k hk))
        have h2 : Nat.log2 k ≤ (ed + 1) * (Nat.log2 k + 1) := by
          have : 1 ≤ ed + 1 := by omega
          have := Nat.le_mul_of_pos_left (Nat.log2 k + 1) this
          omega
        simpa using h1.trans h2)
      (fun k hk => by
        have hk_pow : 2 ^ (C_tgt + c_proj + 1) ≤ k := (le_max_right _ _).trans hk
        have hk_ne : k ≠ 0 := by have : 1 ≤ 2 ^ (C_tgt + c_proj + 1) := Nat.one_le_two_pow; omega
        have hlog : C_tgt + c_proj + 1 ≤ Nat.log2 k := (Nat.le_log2 hk_ne).mpr hk_pow
        have htg := S.lobBoxTarget_pbltDiagBudget_le (c_p := c_step₁) (d_p := d_step₁)
          (c_f := 0) (d_f := ed + 1) (r_p := 1) P.hE k
        have hpow_eq : (Nat.log2 k + 1) ^ (ed + 1) =
            (Nat.log2 k + 1) * (Nat.log2 k + 1) ^ ed := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hpow1 : 1 ≤ (Nat.log2 k + 1) ^ ed := Nat.one_le_pow _ _ (by omega)
        have hdom : C_tgt * (Nat.log2 k + 1) ^ ed + c_proj ≤ b₁ k := by
          have h1 : c_proj ≤ c_proj * (Nat.log2 k + 1) ^ ed := Nat.le_mul_of_pos_right _ hpow1
          have h2 : (C_tgt + c_proj) * (Nat.log2 k + 1) ^ ed ≤
              (Nat.log2 k + 1) * (Nat.log2 k + 1) ^ ed :=
            Nat.mul_le_mul_right _ (by omega)
          calc C_tgt * (Nat.log2 k + 1) ^ ed + c_proj
              ≤ C_tgt * (Nat.log2 k + 1) ^ ed + c_proj * (Nat.log2 k + 1) ^ ed := by omega
            _ = (C_tgt + c_proj) * (Nat.log2 k + 1) ^ ed := by ring
            _ ≤ (Nat.log2 k + 1) * (Nat.log2 k + 1) ^ ed := h2
            _ = b₁ k := hpow_eq.symm
        simp only [f₁, C_tgt, ed] at hdom htg ⊢
        have : max 1 1 * max 1 P.e_d = max 1 P.e_d := by simp
        rw [this] at htg
        omega)
    dsimp only at hres
    exact ⟨_, fun k hk =>
      let hholds := I.holds_conj.mp (I.sound (hres k hk).1)
      ⟨(hrep_cdeC₁ k).mp hholds.1, (hrep_dupC₁ k).mp hholds.2⟩⟩
  -- Matchup 2: Pudlák proves `¬ Box_S (b₁ k) (eupodC₂ k)` in polylog length `O((log₂ k)^R)`!
  have hM2 : ∃ k_hat₂ : ℕ, ∀ k, k_hat₂ ≤ k →
      staggeredCDEBotAction S b₁ eupodC₂ eupodD₂ k = .D ∧
      eupod3Action S cdeD₂ k = .D := by
    let R := (ed + 1) * P.d_con
    have hR_ge_ed : ed ≤ R := by
      have : ed ≤ ed + 1 := Nat.le_succ _
      exact this.trans (Nat.le_mul_of_pos_right _ P.hd_con)
    have hR_pos : 1 ≤ R := by have := P.hd_con; omega
    let K_e := c_e + d_e + 1
    let K_M := K_e + S.c_mp + 2
    let C_nb :=
      S.c_dist + K_e + (ed + 1) + P.e_c * K_e ^ P.e_d + S.c_mp +
      P.c_con * K_M ^ P.d_con + P.c_con₀ + S.c_comp + 2
    have hnb : ∀ k, S.ThmAt (C_nb * (Nat.log2 k + 1) ^ R)
        (L.neg (S.Box (b₁ k) (eupodC₂ k))) := by
      intro k
      let L_e := c_e + d_e * Nat.log2 k
      have hmap := S.box_map (b := b₁ k) (hspec_eup_notC k)
      have hcon := P.pudlak_con (L_e + b₁ k + S.c_mp)
      have hres := S.thm_comp hmap hcon
      refine S.thm_mono ?_ hres
      set n := Nat.log2 k + 1
      have hn_pos : 1 ≤ n := by omega
      have hpowR : 1 ≤ n ^ R := Nat.one_le_pow _ _ hn_pos
      have hn_le_R : n ≤ n ^ R := Nat.le_self_pow (by omega) n
      have hLe_le : L_e + 1 ≤ K_e * n := by
        have h1 : d_e * Nat.log2 k ≤ d_e * n := Nat.mul_le_mul_left d_e (by omega)
        have h2 : c_e + 1 ≤ (c_e + 1) * n := Nat.le_mul_of_pos_right _ hn_pos
        calc L_e + 1 = (c_e + 1) + d_e * Nat.log2 k := by simp only [L_e]; ring
          _ ≤ (c_e + 1) * n + d_e * n := by omega
          _ = K_e * n := by simp only [K_e]; ring
      have hlogLe : Nat.log2 L_e ≤ K_e * n := (log2_le_self L_e).trans (by omega)
      have hlogb₁ : Nat.log2 (b₁ k) ≤ (ed + 1) * n := by
        calc Nat.log2 (b₁ k) = Nat.log2 (n ^ (ed + 1)) := rfl
          _ ≤ (ed + 1) * (Nat.log2 n + 1) := log2_pow_le n (ed + 1)
          _ ≤ (ed + 1) * n := by
              apply Nat.mul_le_mul_left
              have : Nat.log2 n < n := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
              omega
      have hELe : S.E L_e ≤ (P.e_c * K_e ^ P.e_d) * n ^ R := by
        have h1 := P.hE L_e
        have h2 : (L_e + 1) ^ P.e_d ≤ (K_e * n) ^ P.e_d := Nat.pow_le_pow_left hLe_le P.e_d
        have h3 : n ^ P.e_d ≤ n ^ R :=
          Nat.pow_le_pow_right hn_pos ((le_max_right 1 P.e_d).trans hR_ge_ed)
        calc S.E L_e ≤ P.e_c * (L_e + 1) ^ P.e_d := h1
          _ ≤ P.e_c * (K_e * n) ^ P.e_d := Nat.mul_le_mul_left _ h2
          _ = (P.e_c * K_e ^ P.e_d) * n ^ P.e_d := by rw [Nat.mul_pow]; ring
          _ ≤ (P.e_c * K_e ^ P.e_d) * n ^ R := Nat.mul_le_mul_left _ h3
      have hM_le : L_e + b₁ k + S.c_mp + 1 ≤ K_M * n ^ (ed + 1) := by
        have hpow_ed1 : 1 ≤ n ^ (ed + 1) := Nat.one_le_pow _ _ hn_pos
        have hn_le_ed1 : n ≤ n ^ (ed + 1) := Nat.le_self_pow (by omega) n
        have h1 : L_e + 1 ≤ K_e * n ^ (ed + 1) := hLe_le.trans (Nat.mul_le_mul_left K_e hn_le_ed1)
        have h2 : S.c_mp ≤ S.c_mp * n ^ (ed + 1) := Nat.le_mul_of_pos_right _ hpow_ed1
        have h3 : b₁ k = 1 * n ^ (ed + 1) := by simp [b₁, staggeredBudget, ed, n]
        calc L_e + b₁ k + S.c_mp + 1
            = (L_e + 1) + b₁ k + S.c_mp := by ring
          _ ≤ K_e * n ^ (ed + 1) + 1 * n ^ (ed + 1) + S.c_mp * n ^ (ed + 1) := by omega
          _ ≤ (K_e + S.c_mp + 2) * n ^ (ed + 1) := by
              have : (K_e + S.c_mp + 2) * n ^ (ed + 1) =
                  K_e * n ^ (ed + 1) + 1 * n ^ (ed + 1) + S.c_mp * n ^ (ed + 1) +
                  n ^ (ed + 1) := by ring
              omega
      have hcon_le : P.c_con * (L_e + b₁ k + S.c_mp + 1) ^ P.d_con ≤
          (P.c_con * K_M ^ P.d_con) * n ^ R := by
        calc P.c_con * (L_e + b₁ k + S.c_mp + 1) ^ P.d_con
            ≤ P.c_con * (K_M * n ^ (ed + 1)) ^ P.d_con :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_le P.d_con)
          _ = (P.c_con * K_M ^ P.d_con) * (n ^ (ed + 1)) ^ P.d_con := by rw [Nat.mul_pow]; ring
          _ = (P.c_con * K_M ^ P.d_con) * n ^ R := by rw [← Nat.pow_mul]
      have hconst_le : S.c_dist + S.c_mp + P.c_con₀ + S.c_comp + 2 ≤
          (S.c_dist + S.c_mp + P.c_con₀ + S.c_comp + 2) * n ^ R :=
        Nat.le_mul_of_pos_right _ hpowR
      have hKe_le : K_e * n ≤ K_e * n ^ R := Nat.mul_le_mul_left K_e hn_le_R
      have hed1_le : (ed + 1) * n ≤ (ed + 1) * n ^ R := Nat.mul_le_mul_left (ed + 1) hn_le_R
      have hCnb : C_nb * n ^ R =
          (S.c_dist + S.c_mp + P.c_con₀ + S.c_comp + 2) * n ^ R +
          K_e * n ^ R + (ed + 1) * n ^ R +
          (P.e_c * K_e ^ P.e_d) * n ^ R + (P.c_con * K_M ^ P.d_con) * n ^ R := by
        simp only [C_nb]; ring
      dsimp only [L_e] at hlogLe hELe hcon_le ⊢
      omega
    have hbranch2 : ∀ k, S.ThmAt
        ((c_b2 + S.c_mp) + (C_nb + d_b2) * (Nat.log2 k + 1) ^ R)
        (L.imp (S.Box k (eupodD₂ k)) (cdeD₂ k)) := by
      intro k
      have hm := S.mp (hspec_cde₂ k) (hnb k)
      refine S.thm_mono ?_ hm
      have hlog_pow : Nat.log2 k ≤ (Nat.log2 k + 1) ^ R :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_self_pow (by omega : R ≠ 0) (Nat.log2 k + 1)))
      have h1 : d_b2 * Nat.log2 k ≤ d_b2 * (Nat.log2 k + 1) ^ R :=
        Nat.mul_le_mul_left d_b2 hlog_pow
      have h2 : (C_nb + d_b2) * (Nat.log2 k + 1) ^ R =
          C_nb * (Nat.log2 k + 1) ^ R + d_b2 * (Nat.log2 k + 1) ^ R := by ring
      omega
    let c_proj := max S.c_conj_left S.c_conj_right + S.c_mp
    let c_step₂ :=
      (c_b2 + S.c_mp) + c_eu +
      2 * S.c_dist + Nat.log2 S.c_conj_right + Nat.log2 S.c_conj_left +
      S.E S.c_conj_right + S.E S.c_conj_left + 2 * S.c_mp +
      2 * S.c_mono + 2 * Nat.log2 (c_proj + 1) +
      4 * S.c_comp + S.c_conj_under + 6
    let d_step₂ := C_nb + d_b2 + d_eu + 6
    let p₂ : ℕ → L.Sent := fun k => L.conj (cdeD₂ k) (eupodD₂ k)
    let f₂ : ℕ → ℕ := fun k => k - c_proj
    have hp₂ : ∀ k, c_proj ≤ k →
        S.ThmAt (c_step₂ + d_step₂ * (Nat.log2 k + 1) ^ R)
          (L.imp (S.Box (f₂ k) (p₂ k)) (p₂ k)) := by
      intro k hk
      have hstep := mutual_lob_step S (f := f₂ k) (hbranch2 k) (hspec_eup₂ k)
        (by simp only [c_proj, f₂]; omega) (by simp only [c_proj, f₂]; omega)
      refine S.thm_mono ?_ hstep
      have hlf : Nat.log2 (f₂ k) ≤ Nat.log2 k := log2_mono (by simp only [f₂]; omega)
      have hl_r : Nat.log2 (S.c_conj_right + f₂ k + S.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (S.c_conj_right + f₂ k + S.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f₂]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hl_l : Nat.log2 (S.c_conj_left + f₂ k + S.c_mp) ≤
          Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
        calc Nat.log2 (S.c_conj_left + f₂ k + S.c_mp)
            ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f₂]; omega)
          _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
          _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
              have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
              omega
      have hlog_pow : Nat.log2 k ≤ (Nat.log2 k + 1) ^ R :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_self_pow (by omega : R ≠ 0) (Nat.log2 k + 1)))
      have hdeu : d_eu * Nat.log2 k ≤ d_eu * (Nat.log2 k + 1) ^ R :=
        Nat.mul_le_mul_left d_eu hlog_pow
      have hsplit : d_step₂ * (Nat.log2 k + 1) ^ R =
          (C_nb + d_b2) * (Nat.log2 k + 1) ^ R + d_eu * (Nat.log2 k + 1) ^ R +
          6 * (Nat.log2 k + 1) ^ R := by simp only [d_step₂]; ring
      simp only [c_step₂]
      omega
    have hres := parametric_bounded_lob_linear' S (e_c := P.e_c) (e_d := P.e_d)
      (c_p := c_step₂) (d_p := d_step₂) (r_p := R) (s := 1) (sub := c_proj)
      (k₀ := c_proj) le_rfl P.hE p₂ f₂ hp₂
      (fun k _ => by simp only [f₂]; omega)
      (fun k _ => by simp only [f₂, Nat.div_one]; exact le_rfl)
    dsimp only at hres
    exact ⟨_, fun k hk =>
      let hholds := I.holds_conj.mp (I.sound (hres k hk).1)
      ⟨(hrep_cdeD₂ k).mp hholds.1, (hrep_eupD₂ k).mp hholds.2⟩⟩
  obtain ⟨k1, hk1⟩ := hM1
  obtain ⟨k2, hk2⟩ := hM2
  exact ⟨max k1 k2, fun k hk => ⟨hk1 k ((le_max_left _ _).trans hk),
    hk2 k ((le_max_right _ _).trans hk)⟩⟩

/-! #### Concrete Consistent Single-Theory Model for Part III with Simultaneous Sharp Separation -/

/-- Concrete single-theory length-indexed derivation relation `PudlakDer k φ` on `DAGSent`,
combining bounded provability axioms with quadratic-cost bounded consistency axioms
`¬ Box m ⊥` of exact length `(m + 1)^2 + 1`. -/
inductive PudlakDer : ℕ → DAGSent → Prop where
  | mono {a b φ} : a ≤ b → PudlakDer a φ → PudlakDer b φ
  | axK (p q : DAGSent) : PudlakDer 1 (.imp p (.imp q p))
  | axS (p q r : DAGSent) :
      PudlakDer 1 (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | axDNE (p : DAGSent) : PudlakDer 1 (.imp (dagLang.neg (dagLang.neg p)) p)
  | mp {a b φ ψ} : PudlakDer a (.imp φ ψ) → PudlakDer b φ → PudlakDer (a + b + 1) ψ
  | boxMono {a b} (p : DAGSent) : a ≤ b →
      PudlakDer (1 + Nat.log2 a + Nat.log2 b) (.imp (.box a p) (.box b p))
  | boxDist (a b : ℕ) (p q : DAGSent) :
      PudlakDer (1 + Nat.log2 a + Nat.log2 b)
        (.imp (.box a (.imp p q)) (.imp (.box b p) (.box (a + b + 1) q)))
  | extNec {a φ} : PudlakDer a φ → PudlakDer (2 * a + 2) (.box a φ)
  | innerNec (a : ℕ) (p : DAGSent) :
      PudlakDer (1 + Nat.log2 a) (.imp (.box a p) (.box (2 * a + 2) (.box a p)))
  | diagFwd (b : ℕ) (p : DAGSent) :
      PudlakDer (1 + Nat.log2 b) (.imp (.lobFix b p) (.imp (.box b (.lobFix b p)) p))
  | diagBwd (b : ℕ) (p : DAGSent) :
      PudlakDer (1 + Nat.log2 b) (.imp (.imp (.box b (.lobFix b p)) p) (.lobFix b p))
  | axCon (m : ℕ) : PudlakDer ((m + 1) ^ 2 + 1) (dagLang.neg (.box m .bot))

/-- Sound truth interpretation of `DAGSent` for `PudlakDer`. -/
def pudlakEval : DAGSent → Prop
  | .atom _ => True
  | .bot => False
  | .imp p q => pudlakEval p → pudlakEval q
  | .box k p => PudlakDer k p
  | .lobFix b p => PudlakDer b (.lobFix b p) → pudlakEval p
  | .henkinFix b => PudlakDer b (.henkinFix b)

/-- **Soundness of `PudlakDer`:** proved by strong induction on proof length `k`, using the
fact that `axCon m` has length `(m + 1)^2 + 1 > m`, so `¬ PudlakDer m .bot` is already
available from the induction hypothesis! -/
theorem pudlakDer_sound : ∀ k, ∀ {φ}, PudlakDer k φ → pudlakEval φ := by
  intro k
  refine Nat.strongRecOn (motive := fun k => ∀ {φ}, PudlakDer k φ → pudlakEval φ) k fun k ih => ?_
  have haux : ∀ {n φ}, PudlakDer n φ → n ≤ k → pudlakEval φ := by
    intro n φ h
    induction h with
    | mono hab _ ih1 => intro hn; exact ih1 (hab.trans hn)
    | axK _ _ => intro _ ha _; exact ha
    | axS _ _ _ => intro _ h1 h2 h3; exact h1 h3 (h2 h3)
    | axDNE _ => intro _ hnn; exact Classical.byContradiction fun hp => hnn hp
    | mp _ _ ih1 ih2 => intro hn; exact ih1 (by omega) (ih2 (by omega))
    | boxMono _ hab => intro _ h; exact .mono hab h
    | boxDist _ _ _ _ => intro _ h1 h2; exact .mp h1 h2
    | extNec h => intro _; exact h
    | innerNec _ _ => intro _ h; exact .extNec h
    | diagFwd _ _ => intro _; exact id
    | diagBwd _ _ => intro _; exact id
    | axCon m =>
      intro hn hbot
      have hlt : m < k := by
        have hsq : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) (m + 1)
        omega
      exact ih m hlt (show PudlakDer m .bot from hbot)
  exact fun {_} h => haux h le_rfl

/-- Cutoff non-standard model forcing `Box m φ` to `True` for all `m ≥ M`. Every proof of
length `≤ (M + 1)^2` in `PudlakDer` is valid under `pudlakEvalCutoff M`, while
`¬ Box M ⊥` evaluates to `False`! -/
private def pudlakEvalCutoff (M : ℕ) : DAGSent → Prop
  | .atom _ => True
  | .bot => False
  | .imp p q => pudlakEvalCutoff M p → pudlakEvalCutoff M q
  | .box m p => if m < M then PudlakDer m p else True
  | .lobFix b p => (if b < M then PudlakDer b (.lobFix b p) else True) → pudlakEvalCutoff M p
  | .henkinFix b => if b < M then PudlakDer b (.henkinFix b) else True

/-- **Sharp Quadratic Bounded-Consistency Lower Bound (`pudlakDer_no_short_con`):**
For every `M : ℕ`, `PudlakDer` has NO proof of `¬ Box M ⊥` of length `≤ (M + 1)^2`
(matching the `(M + 1)^2 + 1` upper bound to within `+1`!). -/
theorem pudlakDer_no_short_con (M : ℕ) :
    ¬ PudlakDer ((M + 1) ^ 2) (dagLang.neg (.box M .bot)) := by
  have hvalid : ∀ {n φ}, PudlakDer n φ → n ≤ (M + 1) ^ 2 → pudlakEvalCutoff M φ := by
    intro n φ h
    induction h with
    | mono hab _ ih => intro hn; exact ih (hab.trans hn)
    | axK _ _ => intro _ ha _; exact ha
    | axS _ _ _ => intro _ h1 h2 h3; exact h1 h3 (h2 h3)
    | axDNE _ => intro _ hnn; exact Classical.byContradiction fun hp => hnn hp
    | mp _ _ ih1 ih2 => intro hn; exact ih1 (by omega) (ih2 (by omega))
    | @boxMono a b _ hab =>
      intro _ h
      simp only [pudlakEvalCutoff] at h ⊢
      by_cases hb : b < M
      · have ha : a < M := lt_of_le_of_lt hab hb
        simp only [ha, hb, ↓reduceIte] at h ⊢
        exact .mono hab h
      · simp only [hb, ↓reduceIte]
    | boxDist a b _ _ =>
      intro _ h1 h2
      simp only [pudlakEvalCutoff] at h1 h2 ⊢
      by_cases hab : a + b + 1 < M
      · have ha : a < M := by omega
        have hb : b < M := by omega
        simp only [ha, hb, hab, ↓reduceIte] at h1 h2 ⊢
        exact .mp h1 h2
      · simp only [hab, ↓reduceIte]
    | @extNec a _ h =>
      intro _
      simp only [pudlakEvalCutoff]
      by_cases ha : a < M
      · simp only [ha, ↓reduceIte]
        exact h
      · simp only [ha, ↓reduceIte]
    | innerNec a _ =>
      intro _ h
      simp only [pudlakEvalCutoff] at h ⊢
      by_cases h2a : 2 * a + 2 < M
      · have ha : a < M := by omega
        simp only [ha, h2a, ↓reduceIte] at h ⊢
        exact .extNec h
      · simp only [h2a, ↓reduceIte]
    | diagFwd _ _ => intro _; exact id
    | diagBwd _ _ => intro _; exact id
    | axCon m =>
      intro hn
      have hm_lt : m < M := by
        by_contra hge
        push Not at hge
        have : (M + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      simp only [dagLang, PropLang.neg, pudlakEvalCutoff, hm_lt, ↓reduceIte]
      intro hbot
      exact pudlakDer_sound m hbot
  intro hcon
  have h := hvalid hcon le_rfl
  simp only [dagLang, PropLang.neg, pudlakEvalCutoff, lt_irrefl, ↓reduceIte] at h
  exact h trivial

/-- Concrete consistent single-theory `PudlakBoundedSystem` (`e_d = 1`, `d_con = 2`). -/
def concretePudlakSystem : PudlakBoundedSystem dagLang where
  ThmAt := PudlakDer
  Box := DAGSent.box
  E := fun a => 2 * a + 2
  c_ax := 1
  c_mp := 1
  c_mono := 1
  c_dist := 1
  c_nec := 1
  c_diag := 1
  d_diag := 1
  E_mono := fun _ _ h => by dsimp only; omega
  thm_mono := fun hab h => .mono hab h
  ax_k := .axK
  ax_s := .axS
  ax_dne := .axDNE
  mp := .mp
  box_mono := fun φ hab => .boxMono φ hab
  box_dist := .boxDist
  ext_nec := .extNec
  inner_nec := .innerNec
  param_diag := fun b p =>
    ⟨fun k => .lobFix (b k) (p k),
     fun k => .mono (by omega) (.diagFwd (b k) (p k)),
     fun k => .mono (by omega) (.diagBwd (b k) (p k))⟩
  e_c := 2
  e_d := 1
  hE := fun a => by simp only [pow_one]; omega
  c_con := 1
  c_con₀ := 1
  d_con := 2
  hd_con := by decide
  pudlak_con := fun m => by
    change PudlakDer (1 * (m + 1) ^ 2 + 1) (dagLang.neg (.box m .bot))
    simpa [one_mul] using PudlakDer.axCon m

/-- Sound interpretation of `concretePudlakSystem`. -/
def concretePudlakSoundInterp : SoundInterp concretePudlakSystem.toBoundedSystem where
  holds := pudlakEval
  holds_bot := fun h => h
  holds_imp := Iff.rfl
  holds_box := Iff.rfl
  sound := fun {k _} h => pudlakDer_sound k h

theorem concretePudlakSystem_consistent : ∀ k, ¬ concretePudlakSystem.ThmAt k .bot :=
  concretePudlakSoundInterp.consistent

/-- **Simultaneous Single-Theory Sharp Separation (`concretePudlak_naive_stalls_large_k`):**
Inside the exact same single consistent theory `concretePudlakSystem` where
`staggered_cdeBot_solves_open_problem_10` succeeds unconditionally, `NaiveCDEBot(k)`
unconditionally stalls to `(E, E)` against `EUPOD(k)` for all sufficiently large `k`
(because `(k - c_slack + 1)^2` strictly exceeds `k + O(log₂ k)`!). -/
theorem concretePudlak_naive_stalls_large_k
    {c_cde d_cde : ℕ} (cdeD eupodC eupodD : ℕ → DAGSent)
    (hrepC : ∀ k, concretePudlakSoundInterp.holds (eupodC k) ↔
      eupod3Action concretePudlakSystem.toBoundedSystem cdeD k = .C)
    (hrepD : ∀ k, concretePudlakSoundInterp.holds (eupodD k) ↔
      eupod3Action concretePudlakSystem.toBoundedSystem cdeD k = .D)
    (h_excl : ∀ k, concretePudlakSystem.ThmAt (c_cde + d_cde * Nat.log2 k)
      (dagLang.imp (cdeD k) (dagLang.neg (concretePudlakSystem.Box k (eupodC k))))) :
    ∃ k_stall : ℕ, ∀ k, k_stall ≤ k →
      naiveCDEBotAction concretePudlakSystem.toBoundedSystem eupodC eupodD k = .E ∧
      eupod3Action concretePudlakSystem.toBoundedSystem cdeD k = .E := by
  let S := concretePudlakSystem.toBoundedSystem
  let s := conReductionSlack S
  let C₀ := conReductionConst S c_cde
  let k_stall := max (2 * s + 4) (4 * (C₀ + d_cde + 3) + 2 * s)
  refine ⟨k_stall, fun k hk => ?_⟩
  have hks : s ≤ k := by omega
  refine naive_cdeBot_stalls_if_no_short_con S concretePudlakSoundInterp
    cdeD eupodC eupodD hrepC hrepD h_excl k hks ?_
  intro hthm
  have hle : k + C₀ + (d_cde + 1) * Nat.log2 k ≤ (k - s + 1) ^ 2 := by
    have hlog : Nat.log2 k ≤ k := log2_le_self k
    have h1 : k - s + 1 ≥ k / 2 + 1 := by omega
    have h2 : k - s + 1 ≥ 2 * (C₀ + d_cde + 3) := by omega
    have hsq : (k - s + 1) ^ 2 = (k - s + 1) * (k - s + 1) := by ring
    have hmul : (2 * (C₀ + d_cde + 3)) * (k / 2 + 1) ≤ (k - s + 1) * (k - s + 1) :=
      Nat.mul_le_mul h2 h1
    have h3 : (d_cde + 1) * Nat.log2 k ≤ (d_cde + 1) * k := Nat.mul_le_mul_left _ hlog
    have h4 : k + C₀ + (d_cde + 1) * k ≤ (2 * (C₀ + d_cde + 3)) * (k / 2 + 1) := by
      have hk1 : 1 ≤ k := by omega
      have hC0k : C₀ ≤ C₀ * k := Nat.le_mul_of_pos_right C₀ hk1
      have hk2 : k ≤ 2 * (k / 2 + 1) := by omega
      have hmul2 : (C₀ + d_cde + 3) * k ≤ (C₀ + d_cde + 3) * (2 * (k / 2 + 1)) :=
        Nat.mul_le_mul_left _ hk2
      have hlin : k + C₀ + (d_cde + 1) * k ≤ (C₀ + d_cde + 3) * k := by
        have : (C₀ + d_cde + 3) * k = C₀ * k + (d_cde + 1) * k + 2 * k := by ring
        omega
      have hrhs : (C₀ + d_cde + 3) * (2 * (k / 2 + 1)) =
          (2 * (C₀ + d_cde + 3)) * (k / 2 + 1) := by ring
      omega
    omega
  exact pudlakDer_no_short_con (k - s) (PudlakDer.mono hle hthm)

/-- **Zero-Hypothesis Concrete Part I Stall Witness in `concreteDAGSystem`:**
With explicit closed-form sentences `eupodC k := ⊥`, `cdeD k := (¬ □_k ⊥) ⋀ atom 0`, and
`eupodD k := □_k (cdeD k)`, `NaiveCDEBot(k)` vs `EUPOD(k)` stalls to `(E, E)` for every
`k ≥ conReductionSlack concreteDAGSystem`. -/
theorem concreteDAG_naive_stalls_concrete :
    let S := concreteDAGSystem
    let eupodC : ℕ → DAGSent := fun _ => .bot
    let cdeD : ℕ → DAGSent := fun k => dagLang.conj (dagLang.neg (S.Box k .bot)) (.atom 0)
    let eupodD : ℕ → DAGSent := fun k => S.Box k (cdeD k)
    ∀ k, conReductionSlack S ≤ k →
      naiveCDEBotAction S eupodC eupodD k = .E ∧ eupod3Action S cdeD k = .E := by
  intro S eupodC cdeD eupodD k hk
  refine concreteDAG_naive_cdeBot_stalls (c_cde := S.c_conj_left) (d_cde := 0)
    cdeD eupodC eupodD (fun _ => True) ?_ ?_ ?_ k hk
  · intro j
    simp only [dagSoundInterp, dagEval, eupodC, false_iff]
    exact eupod3_ne_C S cdeD j
  · intro j
    by_cases h : dagThmAt j (cdeD j) <;>
      simp [dagSoundInterp, dagEval, eupodD, eupod3Action, S, concreteDAGSystem, h]
  · intro j
    simpa only [zero_mul, add_zero] using S.thm_conj_left_ax (dagLang.neg (S.Box j .bot)) (.atom 0)

/-- **Zero-Hypothesis Concrete Single-Theory Stall Witness in `concretePudlakSystem`:**
Even with quadratic Pudlák consistency proofs `¬ □_m ⊥` at length `(m + 1)^2 + 1`, the exact
same closed-form `NaiveCDEBot(k)` stalls to `(E, E)` against `EUPOD(k)` for all `k ≥ k_stall`
inside the same single theory where `StaggeredCDEBot(k)` succeeds unconditionally. -/
theorem concretePudlak_naive_stalls_concrete :
    let S := concretePudlakSystem.toBoundedSystem
    let eupodC : ℕ → DAGSent := fun _ => .bot
    let cdeD : ℕ → DAGSent := fun k => dagLang.conj (dagLang.neg (S.Box k .bot)) (.atom 0)
    let eupodD : ℕ → DAGSent := fun k => S.Box k (cdeD k)
    ∃ k_stall : ℕ, ∀ k, k_stall ≤ k →
      naiveCDEBotAction S eupodC eupodD k = .E ∧ eupod3Action S cdeD k = .E := by
  intro S eupodC cdeD eupodD
  refine concretePudlak_naive_stalls_large_k (c_cde := S.c_conj_left) (d_cde := 0)
    cdeD eupodC eupodD ?_ ?_ ?_
  · intro k
    simp only [concretePudlakSoundInterp, pudlakEval, eupodC, false_iff]
    exact eupod3_ne_C S cdeD k
  · intro k
    by_cases h : PudlakDer k (cdeD k) <;>
      simp [concretePudlakSoundInterp, pudlakEval, eupodD, eupod3Action, S, concretePudlakSystem, h]
  · intro k
    simpa only [zero_mul, add_zero] using S.thm_conj_left_ax (dagLang.neg (S.Box k .bot)) (.atom 0)

end SOA.Agency.OpenSource.CDEBot
