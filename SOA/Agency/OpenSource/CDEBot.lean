import SOA.Logic.BoundedLob

set_option autoImplicit false

/-!
# Complete 4-Part Solution of Critch–Dennis–Russell (2022) Open Problem 10 (`CDEBot`)

Formalizes the 3-action Extended Prisoner's Dilemma with Encroachment (`C`, `D`, `E`) over
general resource-bounded sized proof systems (`SizedSystem`) and delivers a complete 4-part
analysis and resolution of **Critch–Dennis–Russell (2022) Open Problem 10** (*"Implement a
version of `CDEBot` using bounded proof searches, ensuring that it achieves `(C, C)` with
`DUPOC(k)` and `(D, D)` with `EUPOD(k)`"*):

0. **Game-Theoretic Foundations (`Action3`, `epdPayoff`, Double Unexploitability):**
   * Payoff matrix `(C,C)=(2,2)`, `(D,D)=(1,1)`, `(E,E)=(0,0)`, `(D,C)=(3,0)`, `(E,C)=(4,-2)`,
     `(E,D)=(2,-1)` (and symmetric transposes).
   * Proves strict dominance `C < D < E`, unique pure Nash equilibrium `(E, E)`, Pareto ranking
     `(E,E) < (D,D) < (C,C)`, and **double unexploitability** (`cde_doubly_unexploitable`).

1. **Part I — Equal-Budget Consistency Hinge (`SizedSystem.con_of_found`, `short_box_efq`,
   `naive_con`, `naive_cdeBot_stalls_if_no_short_con`):**
   * Proves that if `EUPOD(k)` outputs `D` against `NaiveCDEBot(k)` via a length-`≤ k` proof
     in `S`, then `S` proves its own bounded consistency `¬ □_{k - s(k)} ⊥` in length
     `k + g(k)` for polylogarithmic `s, g` — isolating the Friedman–Pudlák consistency hinge.
   * Concludes stalling to `(E, E)` whenever `S` lacks such short consistency proofs, instantiated
     concretely on `concreteDAGSystem` (`concreteDAG_naive_cdeBot_stalls`,
     `concreteDAG_naive_stalls_concrete`).

2. **Part II — Positive Solution 1 via Reflexive Subsystem Stratification
   (`SizedPair`, `SizedPair.stratified_cde`, `SizedPair.outcome_cde`, `SizedLadder`,
   `m_action_stratified_ladder`, `tieredSizedPair`, `concreteTieredLadder`):**
   * Given `S₀ ⊆ S` (modeling `IΣ₁ ⊂ PA`) where `S` proves `S₀`'s bounded consistency in
     polylogarithmic length, proves both opponent-move (`stratified_cde`) and joint-outcome
     (`outcome_cde`) Open Problem 10 theorems, generalizes to arbitrary finite reflexive ladders
     `SizedLadder L m` (`m_action_stratified_ladder`), and inhabits the entire infinite tower via
     `tieredSizedSystem`.

3. **Part III — Positive Solution 2 Inside a *Single* Theory `S` via Subpolynomial Budget
   Staggering (`PudlakSizedSystem`, `PudlakSizedSystem.staggered_cde`,
   `PudlakSizedSystem.staggered_outcome_cde`, `concretePudlakSystem`,
   `concretePudlak_naive_stalls`):**
   * Inside a **single** `PudlakSizedSystem` equipped with Pudlák-type polynomial consistency
     proofs `∀ m, ⊢[c * (m + 1)^d] (¬ □_m ⊥)`, constructs a polylogarithmic Branch-1 schedule
     `b1 : ℕ → ℕ` (`PolyBdd Nat.log2 b1`) such that Branch 1 at `b1 k` succeeds against `DUPOC(k)`
     and itself, while `con_poly` refutes Branch 1 in length `poly(b1 k) = poly(log₂ k) ≪ k`
     against `EUPOD(k)`, unlocking Branch 2 at budget `k`.
   * Constructs a single consistent model `concretePudlakSystem` (`d = 2`) where `staggered_cde`
     succeeds while equal-budget `NaiveCDEBot` unconditionally stalls (`concretePudlak_naive_stalls`).

## References

* A. Critch, M. Dennis, S. Russell, *Cooperative and Uncooperative Institution Designs:
  Surprises and Problems in Open-Source Game Theory*, arXiv:2208.07006 (2022), pp. 25–26.
* P. Pudlák, *On the lengths of proofs of finitistic consistency statements in first order
  theories*, Logic Colloquium '84, North-Holland (1986), 165–196.
-/

namespace SOA.Agency.OpenSource.CDEBot

open SOA.Logic.BoundedLob Filter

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
noncomputable def dupoc3Action {L : SizedLang} (S : SizedProp L)
    (oppC : ℕ → L.Sent) (k : ℕ) : Action3 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppC k) then .C else .D

/-- `EUPOD_S(k)` in `Action3`: outputs `D` iff `S` proves `opp == D` in length `≤ k`, else `E`. -/
noncomputable def eupod3Action {L : SizedLang} (S : SizedProp L)
    (oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppD k) then .D else .E

/-- General two-branch `CDEBot`: checks `S₁ ⊢[b₁ k] (opp = C)` first (returning `C`), then
`S₂ ⊢[b₂ k] (opp = D)` (returning `D`), else defaults to `E`. -/
noncomputable def cdeAction {L : SizedLang} (S₁ S₂ : SizedProp L) (b₁ b₂ : ℕ → ℕ)
    (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  letI := Classical.propDecidable
  if S₁.ThmAt (b₁ k) (oppC k) then .C
  else if S₂.ThmAt (b₂ k) (oppD k) then .D
  else .E

/-- Naive equal-budget single-theory `CDEBot(k)`. -/
noncomputable abbrev naiveCDEBotAction {L : SizedLang} (S : SizedProp L)
    (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  cdeAction S S id id oppC oppD k

/-- Stratified two-theory `CDEBot(k)` (`S₀` on Branch 1, `S` on Branch 2). -/
noncomputable abbrev stratifiedCDEBotAction {L : SizedLang} (S₀ S : SizedProp L)
    (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  cdeAction S₀ S id id oppC oppD k

/-- Budget-staggered single-theory `CDEBot(k)` (`b₁ k` on Branch 1, `k` on Branch 2). -/
noncomputable abbrev staggeredCDEBotAction {L : SizedLang} (S : SizedProp L)
    (b₁ : ℕ → ℕ) (oppC oppD : ℕ → L.Sent) (k : ℕ) : Action3 :=
  cdeAction S S b₁ id oppC oppD k

theorem eupod3_ne_C {L : SizedLang} (S : SizedProp L) (oppD : ℕ → L.Sent) (k : ℕ) :
    eupod3Action S oppD k ≠ .C := by
  simp only [eupod3Action]; split_ifs <;> decide

/-- **Double Unexploitability of any Sound `CDEBot`:** never receives `(C, D)`, `(C, E)`,
or `(D, E)` against any opponent. -/
theorem cde_doubly_unexploitable {L : SizedLang} {S₁ S₂ : SizedProp L}
    (I₁ : SoundInterp S₁) (I₂ : SoundInterp S₂)
    (b₁ b₂ : ℕ → ℕ) (oppAct : ℕ → Action3) (oppC oppD : ℕ → L.Sent)
    (hrepC : ∀ k, I₁.Holds (oppC k) ↔ oppAct k = .C)
    (hrepD : ∀ k, I₂.Holds (oppD k) ↔ oppAct k = .D) (k : ℕ) :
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

/-! ### Part I: Equal-Budget Consistency Hinge (`con_of_found`, `naive_con`, Stall Witnesses) -/

section ConsistencyHinge

variable {L : SizedLang} (S : SizedSystem L) {ι : Type} {l : Filter ι} {n : ι → ℕ}

/-- If `D` implies that there is no proof of `C` of length `b`, and a box of `⊥` at budget `m`
yields a box of `C` at budget `b`, then a proof of `D` of length `b` yields a proof of the
consistency statement at budget `m` of length `b` plus a polynomial of the scale. -/
theorem _root_.SOA.Logic.BoundedLob.SizedSystem.con_of_found
    (D C : (famLang L n).Sent) {b m : ι → ℕ} (hb : LogBdd n b) (hm : LogBdd n m)
    (hefq : (S.hilbert l n).Thm
      ((famLang L n).imp (S.box m hm (famLang L n).bot) (S.box b hb C)))
    (hexcl : (S.hilbert l n).Thm ((famLang L n).imp D ((famLang L n).neg (S.box b hb C)))) :
    ∃ g : ι → ℕ, PolyBdd n g ∧ ∀ᶠ i in l, S.ThmAt (b i) (D.1 i) →
      S.ThmAt (b i + g i) (L.neg (S.Box (m i) L.bot)) := by
  obtain ⟨g, hg, e⟩ :=
    (S.hilbert l n).flip ((S.hilbert l n).comp hefq ((S.hilbert l n).flip hexcl))
  exact ⟨fun i => g i + S.c_mp, hg.add (PolyBdd.const _), e.mono fun i hi hD =>
    S.thm_mono (by show g i + b i + S.c_mp ≤ b i + (g i + S.c_mp); omega) (S.mp hi hD)⟩

/-- Ex falso under the box, at a budget smaller by a polylogarithmic slack. -/
theorem _root_.SOA.Logic.BoundedLob.SizedSystem.short_box_efq (C : L.logFam.Sent) :
    ∃ (s : ℕ → ℕ) (hs : LogBdd Nat.log2 fun k => k - s k), PolyBdd Nat.log2 s ∧
      (S.hilbert atTop Nat.log2).Thm (L.logFam.imp
        (S.box _ hs L.logFam.bot) (S.box _ logBdd_id C)) := by
  obtain ⟨g, hg, e⟩ := (S.hilbert atTop Nat.log2).efq C
  have hs : PolyBdd Nat.log2 fun k => g k + S.c_mp := hg.add (PolyBdd.const _)
  have hf : LogBdd Nat.log2 fun k => k - (g k + S.c_mp) := logBdd_id.mono fun _ => Nat.sub_le _ _
  exact ⟨_, hf, hs, (S.hilbert atTop Nat.log2).comp
    (S.short_box_map (φ := L.logFam.bot) (ψ := C) hg e hf)
    (S.short_box_mono _ logBdd_id (hs.eventually_le.mono fun k hk => by
      show g k + (k - (g k + S.c_mp)) + S.c_mp ≤ k
      omega) C)⟩

/-- **The consistency hinge of the equal-budget `CDEBot`.** Let `D k` say that `CDEBot(k)` plays
`D` and `C k` that its opponent plays `C`, and suppose the system proves, in polylogarithmic
length, that `D k` excludes a proof of `C k` of length `k`. Then there are polylogarithmic `s`
and `g` such that, for all large `k`, a proof of `D k` of length `k` yields a proof of length
`k + g k` that the system has no proof of `⊥` of length `k - s k`. -/
theorem _root_.SOA.Logic.BoundedLob.SizedSystem.naive_con (D C : L.logFam.Sent)
    (hexcl : (S.hilbert atTop Nat.log2).Thm
      (L.logFam.imp D (L.logFam.neg (S.box _ logBdd_id C)))) :
    ∃ s g : ℕ → ℕ, PolyBdd Nat.log2 s ∧ PolyBdd Nat.log2 g ∧ ∀ᶠ k in atTop,
      S.ThmAt k (D.1 k) → S.ThmAt (k + g k) (L.neg (S.Box (k - s k) L.bot)) := by
  obtain ⟨s, hs, hsb, hefq⟩ := S.short_box_efq C
  obtain ⟨g, hg, e⟩ := S.con_of_found D C logBdd_id hs hefq hexcl
  exact ⟨s, g, hsb, hg, e⟩

end ConsistencyHinge

export SOA.Logic.BoundedLob.SizedSystem (con_of_found short_box_efq naive_con)

/-- **Part I — Unconditional Stall Corollary (`naive_cdeBot_stalls_if_no_short_con`):**
Under any sound interpretation `I` of `S`, if `S` cannot prove its own bounded consistency
`¬ Box_S (k - s k) ⊥` within `k + g k` length for polylogarithmic `s, g`, then `NaiveCDEBot(k)`
and `EUPOD_S(k)` eventually stall to mutual encroachment `(E, E)`. -/
theorem naive_cdeBot_stalls_if_no_short_con {L : SizedLang} (S : SizedSystem L)
    (I : SoundInterp S.toSizedProp) (cdeD eupodC eupodD : L.logFam.Sent)
    (hrepC : ∀ k, I.Holds (eupodC.1 k) ↔ eupod3Action S.toSizedProp cdeD.1 k = .C)
    (hrepD : ∀ k, I.Holds (eupodD.1 k) ↔ eupod3Action S.toSizedProp cdeD.1 k = .D)
    (hexcl : (S.hilbert atTop Nat.log2).Thm
      (L.logFam.imp cdeD (L.logFam.neg (S.box _ logBdd_id eupodC))))
    (hno_con : ∀ s g : ℕ → ℕ, PolyBdd Nat.log2 s → PolyBdd Nat.log2 g →
      ∀ᶠ k in atTop, ¬ S.ThmAt (k + g k) (L.neg (S.Box (k - s k) L.bot))) :
    ∃ k_stall : ℕ, ∀ k, k_stall ≤ k →
      naiveCDEBotAction S.toSizedProp eupodC.1 eupodD.1 k = .E ∧
      eupod3Action S.toSizedProp cdeD.1 k = .E := by
  obtain ⟨s, g, hs, hg, econ⟩ := S.naive_con cdeD eupodC hexcl
  have estall : ∀ᶠ k in atTop,
      naiveCDEBotAction S.toSizedProp eupodC.1 eupodD.1 k = .E ∧
      eupod3Action S.toSizedProp cdeD.1 k = .E := by
    filter_upwards [econ, hno_con s g hs hg] with k hk_con hk_no
    have heu_ne_D : eupod3Action S.toSizedProp cdeD.1 k ≠ .D := by
      intro hD
      simp only [eupod3Action] at hD
      split_ifs at hD with hfound
      exact hk_no (hk_con hfound)
    have heu_E : eupod3Action S.toSizedProp cdeD.1 k = .E := by
      simp only [eupod3Action] at heu_ne_D ⊢
      split_ifs with h
      · exact False.elim (heu_ne_D (by simp [h]))
      · rfl
    have hnoC : ¬ S.ThmAt k (eupodC.1 k) := fun hC =>
      eupod3_ne_C S.toSizedProp cdeD.1 k ((hrepC k).mp (I.sound hC))
    have hnoD : ¬ S.ThmAt k (eupodD.1 k) := fun hD =>
      heu_ne_D ((hrepD k).mp (I.sound hD))
    exact ⟨by simp [naiveCDEBotAction, cdeAction, hnoC, hnoD], heu_E⟩
  exact eventually_atTop.mp estall

/-- **Concrete Part I Witness on `concreteDAGSystem`:**
Because `concreteDAGSystem` proves no bounded consistency statement
(`concreteDAGSystem_no_bounded_con`), any `NaiveCDEBot(k)` in `concreteDAGSystem` stalls
unconditionally to `(E, E)` against `EUPOD(k)` for all `k ≥ k_stall`. -/
theorem concreteDAG_naive_cdeBot_stalls
    (cdeD eupodC eupodD : dagLang.zeroSized.logFam.Sent) (val : ℕ → Prop)
    (hrepC : ∀ k, (dagSoundInterp val).Holds (eupodC.1 k) ↔
      eupod3Action concreteDAGSystem.toSizedProp cdeD.1 k = .C)
    (hrepD : ∀ k, (dagSoundInterp val).Holds (eupodD.1 k) ↔
      eupod3Action concreteDAGSystem.toSizedProp cdeD.1 k = .D)
    (hexcl : (concreteDAGSystem.hilbert atTop Nat.log2).Thm
      (dagLang.zeroSized.logFam.imp cdeD
        (dagLang.zeroSized.logFam.neg (concreteDAGSystem.box _ logBdd_id eupodC)))) :
    ∃ k_stall : ℕ, ∀ k, k_stall ≤ k →
      naiveCDEBotAction concreteDAGSystem.toSizedProp eupodC.1 eupodD.1 k = .E ∧
      eupod3Action concreteDAGSystem.toSizedProp cdeD.1 k = .E :=
  naive_cdeBot_stalls_if_no_short_con concreteDAGSystem (dagSoundInterp val)
    cdeD eupodC eupodD hrepC hrepD hexcl
    (fun _ _ _ _ => Eventually.of_forall fun _ => concreteDAGSystem_no_bounded_con _ _)

/-- **Zero-Hypothesis Concrete Part I Stall Witness in `concreteDAGSystem`:**
With closed-form sentences `eupodC k := ⊥`, `cdeD k := (¬ □_k ⊥) ⋀ atom 0`, and
`eupodD k := □_k (cdeD k)`, `NaiveCDEBot(k)` vs `EUPOD(k)` stalls to `(E, E)` for all
`k ≥ k_stall`. -/
theorem concreteDAG_naive_stalls_concrete :
    let S := concreteDAGSystem
    let eupodC : ℕ → DAGSent := fun _ => .bot
    let cdeD : ℕ → DAGSent := fun k => dagLang.conj (dagLang.neg (S.Box k .bot)) (.atom 0)
    let eupodD : ℕ → DAGSent := fun k => S.Box k (cdeD k)
    ∃ k_stall : ℕ, ∀ k, k_stall ≤ k →
      naiveCDEBotAction S.toSizedProp eupodC eupodD k = .E ∧
      eupod3Action S.toSizedProp cdeD k = .E := by
  intro S eupodC cdeD eupodD
  let cdeDf := dagLang.zeroFam (n := Nat.log2) cdeD
  let eupodCf := dagLang.zeroFam (n := Nat.log2) eupodC
  let eupodDf := dagLang.zeroFam (n := Nat.log2) eupodD
  refine concreteDAG_naive_cdeBot_stalls cdeDf eupodCf eupodDf (fun _ => True) ?_ ?_ ?_
  · intro k
    simp only [dagSoundInterp, dagEval, eupodCf, PropLang.zeroFam, eupodC, false_iff]
    exact eupod3_ne_C S.toSizedProp cdeD k
  · intro k
    by_cases h : dagThmAt k (cdeD k) <;>
      simp [dagSoundInterp, dagEval, cdeDf, eupodDf, PropLang.zeroFam, eupodD, eupod3Action, S,
        concreteDAGSystem, h]
  · exact (S.hilbert atTop Nat.log2).conj_left
      (dagLang.zeroSized.logFam.neg (S.box _ logBdd_id eupodCf))
      (dagLang.zeroFam fun _ => .atom 0)

/-! ### Part II: Reflexive Subsystem Stratification (`SizedPair` & `SizedLadder`) -/

/-- A pair `S₀ ⊆ S` of sized proof systems over one language: every `S₀` proof is an `S` proof
of the same length, `S₀` proves that its box implies the box of `S`, and `S` proves the bounded
consistency of `S₀` in polylogarithmic length. -/
structure SizedPair (L : SizedLang) where
  S₀ : SizedSystem L
  S : SizedSystem L
  embed_thm : ∀ {m φ}, S₀.ThmAt m φ → S.ThmAt m φ
  embed_box : ∃ c d : ℕ, ∀ m φ,
    S₀.ThmAt (c * (Nat.log2 m + L.size φ + 1) ^ d) (L.imp (S₀.Box m φ) (S.Box m φ))
  con_sub : ∃ c d : ℕ, ∀ m, S.ThmAt (c * (Nat.log2 m + 1) ^ d) (L.neg (S₀.Box m L.bot))

namespace SizedPair

variable {L : SizedLang} (P : SizedPair L)

/-- Polylogarithmic provability in `S₀`, for families indexed by the budget. -/
abbrev H₀ : Hilbert L.logFam := P.S₀.hilbert atTop Nat.log2

/-- Polylogarithmic provability in `S`, for families indexed by the budget. -/
abbrev H : Hilbert L.logFam := P.S.hilbert atTop Nat.log2

theorem embed {φ : L.logFam.Sent} (h : P.H₀.Thm φ) : P.H.Thm φ := by
  obtain ⟨g, hg, e⟩ := h
  exact P.S.thm_of hg (e.mono fun _ hi => P.embed_thm hi)

theorem short_embed_box {b : ℕ → ℕ} (hb : LogBdd Nat.log2 b) (φ : L.logFam.Sent) :
    P.H₀.Thm (L.logFam.imp (P.S₀.box b hb φ) (P.S.box b hb φ)) := by
  obtain ⟨c, d, h⟩ := P.embed_box
  exact P.S₀.thm_of ((PolyBdd.add hb φ.2).poly c d) (Eventually.of_forall fun _ => h _ _)

/-- If `S₀` refutes `C k` in polylogarithmic length, then `S` proves in polylogarithmic length
that `S₀` has no proof of `C k` of length `k`. -/
theorem not_box₀ {C : L.logFam.Sent} (h : P.H₀.Thm (L.logFam.neg C)) :
    P.H.Thm (L.logFam.neg (P.S₀.box _ logBdd_id C)) := by
  obtain ⟨g, hg, e⟩ := h
  have hm : LogBdd Nat.log2 fun k => g k + k + P.S₀.c_mp :=
    (hg.logBdd.add logBdd_id).add (LogBdd.const _)
  obtain ⟨c, d, hc⟩ := P.con_sub
  have hcon : P.H.Thm (L.logFam.neg (P.S₀.box _ hm L.logFam.bot)) :=
    P.S.thm_of (PolyBdd.poly hm c d) (Eventually.of_forall fun _ => hc _)
  exact P.H.comp (P.embed (P.S₀.short_box_map (φ := C) (ψ := L.logFam.bot) hg e logBdd_id)) hcon

/-- **`CDEBot(k)` against `DUPOC(k)`.** -/
theorem cde_vs_dupoc (A B : L.logFam.Sent)
    (hcde : P.H₀.Thm (L.logFam.imp (P.S₀.box _ logBdd_id B) A))
    (hdup : P.H₀.Thm (L.logFam.imp (P.S.box _ logBdd_id A) B)) :
    ∀ᶠ k in atTop, P.S₀.ThmAt k (B.1 k) ∧ P.S.ThmAt k (A.1 k) :=
  (P.S₀.mutual_lob A B hcde (P.H₀.comp (P.short_embed_box logBdd_id A) hdup)).mono
    fun _ hk => ⟨hk.2, P.embed_thm hk.1⟩

/-- **`CDEBot(k)` against `EUPOD(k)`.** -/
theorem cde_vs_eupod (hcon : ∀ k, ¬ P.S₀.ThmAt k L.bot) (C Dc De : L.logFam.Sent)
    (hnotC : P.H₀.Thm (L.logFam.neg C))
    (hcde : P.H.Thm (L.logFam.imp (L.logFam.neg (P.S₀.box _ logBdd_id C))
      (L.logFam.imp (P.S.box _ logBdd_id De) Dc)))
    (heup : P.H.Thm (L.logFam.imp (P.S.box _ logBdd_id Dc) De)) :
    ∀ᶠ k in atTop, ¬ P.S₀.ThmAt k (C.1 k) ∧ P.S.ThmAt k (De.1 k) ∧ P.S.ThmAt k (Dc.1 k) := by
  have hlob := P.S.mutual_lob Dc De (P.H.mp hcde (P.not_box₀ hnotC)) heup
  obtain ⟨g, -, e⟩ := hnotC
  filter_upwards [hlob, e] with k hk hk3
  exact ⟨fun hC => hcon _ (P.S₀.mp hk3 hC), hk.2, hk.1⟩

/-- **The stratified `CDEBot` theorem (`stratified_cde`).** -/
theorem stratified_cde (hcon : ∀ k, ¬ P.S₀.ThmAt k L.bot)
    (A B : L.logFam.Sent)
    (hcde₁ : P.H₀.Thm (L.logFam.imp (P.S₀.box _ logBdd_id B) A))
    (hdup₁ : P.H₀.Thm (L.logFam.imp (P.S.box _ logBdd_id A) B))
    (C Dc De : L.logFam.Sent)
    (hnotC₂ : P.H₀.Thm (L.logFam.neg C))
    (hcde₂ : P.H.Thm (L.logFam.imp (L.logFam.neg (P.S₀.box _ logBdd_id C))
      (L.logFam.imp (P.S.box _ logBdd_id De) Dc)))
    (heup₂ : P.H.Thm (L.logFam.imp (P.S.box _ logBdd_id Dc) De))
    (Cs : L.logFam.Sent)
    (hself₃ : P.H₀.Thm (L.logFam.imp (P.S₀.box _ logBdd_id Cs) Cs)) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      (P.S₀.ThmAt k (B.1 k) ∧ P.S.ThmAt k (A.1 k)) ∧
      (¬ P.S₀.ThmAt k (C.1 k) ∧ P.S.ThmAt k (De.1 k) ∧ P.S.ThmAt k (Dc.1 k)) ∧
      P.S₀.ThmAt k (Cs.1 k) :=
  eventually_atTop.mp ((P.cde_vs_dupoc A B hcde₁ hdup₁).and
    ((P.cde_vs_eupod hcon C Dc De hnotC₂ hcde₂ heup₂).and (P.S₀.lob_self Cs hself₃)))

/-- **The outcome-searching `CDEBot(k)` against `DUPOC(k)`.** -/
theorem outcome_vs_dupoc (A B X : L.logFam.Sent)
    (hXA : P.H₀.Thm (L.logFam.imp X A))
    (hAX : P.H₀.Thm (L.logFam.imp A (L.logFam.imp B X)))
    (hcde : P.H₀.Thm (L.logFam.imp (P.S₀.box _ logBdd_id X) A))
    (hdup : P.H₀.Thm (L.logFam.imp (P.S.box _ logBdd_id A) B)) :
    ∀ᶠ k in atTop, P.S₀.ThmAt k (X.1 k) ∧ P.S.ThmAt k (A.1 k) :=
  (P.S₀.joint_lob A B X hXA hAX hcde (P.H₀.comp (P.short_embed_box logBdd_id A) hdup)).mono
    fun _ hk => ⟨hk.1, P.embed_thm hk.2⟩

/-- **The outcome-searching `CDEBot(k)` against `EUPOD(k)`.** -/
theorem outcome_vs_eupod (hcon : ∀ k, ¬ P.S₀.ThmAt k L.bot) (XC XD Dc De : L.logFam.Sent)
    (hnotC : P.H₀.Thm (L.logFam.neg XC))
    (hXD : P.H.Thm (L.logFam.imp XD Dc))
    (hDX : P.H.Thm (L.logFam.imp Dc (L.logFam.imp De XD)))
    (hcde : P.H.Thm (L.logFam.imp (L.logFam.neg (P.S₀.box _ logBdd_id XC))
      (L.logFam.imp (P.S.box _ logBdd_id XD) Dc)))
    (heup : P.H.Thm (L.logFam.imp (P.S.box _ logBdd_id Dc) De)) :
    ∀ᶠ k in atTop, ¬ P.S₀.ThmAt k (XC.1 k) ∧ P.S.ThmAt k (XD.1 k) ∧ P.S.ThmAt k (Dc.1 k) := by
  have hlob := P.S.joint_lob Dc De XD hXD hDX (P.H.mp hcde (P.not_box₀ hnotC)) heup
  obtain ⟨g, -, e⟩ := hnotC
  filter_upwards [hlob, e] with k hk hk3
  exact ⟨fun hC => hcon _ (P.S₀.mp hk3 hC), hk.1, hk.2⟩

/-- **The outcome-searching `CDEBot` theorem (`outcome_cde`).** -/
theorem outcome_cde (hcon : ∀ k, ¬ P.S₀.ThmAt k L.bot)
    (A B X : L.logFam.Sent)
    (hXA₁ : P.H₀.Thm (L.logFam.imp X A))
    (hAX₁ : P.H₀.Thm (L.logFam.imp A (L.logFam.imp B X)))
    (hcde₁ : P.H₀.Thm (L.logFam.imp (P.S₀.box _ logBdd_id X) A))
    (hdup₁ : P.H₀.Thm (L.logFam.imp (P.S.box _ logBdd_id A) B))
    (XC XD Dc De : L.logFam.Sent)
    (hnotC₂ : P.H₀.Thm (L.logFam.neg XC))
    (hXD₂ : P.H.Thm (L.logFam.imp XD Dc))
    (hDX₂ : P.H.Thm (L.logFam.imp Dc (L.logFam.imp De XD)))
    (hcde₂ : P.H.Thm (L.logFam.imp (L.logFam.neg (P.S₀.box _ logBdd_id XC))
      (L.logFam.imp (P.S.box _ logBdd_id XD) Dc)))
    (heup₂ : P.H.Thm (L.logFam.imp (P.S.box _ logBdd_id Dc) De))
    (Xs : L.logFam.Sent)
    (hself₃ : P.H₀.Thm (L.logFam.imp (P.S₀.box _ logBdd_id Xs) Xs)) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      (P.S₀.ThmAt k (X.1 k) ∧ P.S.ThmAt k (A.1 k)) ∧
      (¬ P.S₀.ThmAt k (XC.1 k) ∧ P.S.ThmAt k (XD.1 k) ∧ P.S.ThmAt k (Dc.1 k)) ∧
      P.S₀.ThmAt k (Xs.1 k) :=
  eventually_atTop.mp ((P.outcome_vs_dupoc A B X hXA₁ hAX₁ hcde₁ hdup₁).and
    ((P.outcome_vs_eupod hcon XC XD Dc De hnotC₂ hXD₂ hDX₂ hcde₂ heup₂).and
      (P.S₀.lob_self Xs hself₃)))

end SizedPair

/-! #### Part IIb: `$m$-Action Stratified Ladder` (`SizedLadder`, `m_action_stratified_ladder`) -/

/-- A reflexive ladder of `m + 1` sized proof systems `tier 0 ⊆ tier 1 ⊆ ... ⊆ tier m` over a
shared language `L` (modeling `IΣ₁ ⊂ IΣ₂ ⊂ ... ⊂ PA` for `m + 2` actions `Fin (m + 2)`). -/
structure SizedLadder (L : SizedLang) (m : ℕ) where
  tier : Fin (m + 1) → SizedSystem L
  embed_thm : ∀ {i j : Fin (m + 1)}, i ≤ j → ∀ {b φ},
    (tier i).ThmAt b φ → (tier j).ThmAt b φ
  embed_box : ∃ c d : ℕ, ∀ (i j : Fin (m + 1)), i ≤ j → ∀ b φ,
    (tier i).ThmAt (c * (Nat.log2 b + L.size φ + 1) ^ d)
      (L.imp ((tier i).Box b φ) ((tier j).Box b φ))
  con_lower : ∃ c d : ℕ, ∀ (i j : Fin (m + 1)), i < j → ∀ b,
    (tier j).ThmAt (c * (Nat.log2 b + 1) ^ d) (L.neg ((tier i).Box b L.bot))

/-- Extract the `SizedPair` connecting any two strictly ordered tiers `i < j` of a `SizedLadder`. -/
def SizedLadder.pair {L : SizedLang} {m : ℕ} (Lad : SizedLadder L m)
    {i j : Fin (m + 1)} (hij : i < j) : SizedPair L where
  S₀ := Lad.tier i
  S := Lad.tier j
  embed_thm := Lad.embed_thm (le_of_lt hij)
  embed_box := by
    obtain ⟨c, d, h⟩ := Lad.embed_box
    exact ⟨c, d, fun b φ => h i j (le_of_lt hij) b φ⟩
  con_sub := by
    obtain ⟨c, d, h⟩ := Lad.con_lower
    exact ⟨c, d, fun b => h i j hij b⟩

theorem SizedLadder.short_embed_box {L : SizedLang} {m : ℕ} (Lad : SizedLadder L m)
    {i j : Fin (m + 1)} (hij : i ≤ j) {b : ℕ → ℕ} (hb : LogBdd Nat.log2 b)
    (φ : L.logFam.Sent) :
    ((Lad.tier i).hilbert atTop Nat.log2).Thm
      (L.logFam.imp ((Lad.tier i).box b hb φ) ((Lad.tier j).box b hb φ)) := by
  obtain ⟨c, d, h⟩ := Lad.embed_box
  exact (Lad.tier i).thm_of ((PolyBdd.add hb φ.2).poly c d)
    (Eventually.of_forall fun k => h i j hij (b k) (φ.1 k))

/-- Executable `LadderBot(k)` on `Fin (m + 2)`: scans tiers `0, 1, ..., m` in order, returning
the first tier `i` for which `Lad.tier i` proves `opp = i` in length `≤ k`, else defaulting to
the worst action `Fin.last (m + 1)`. -/
noncomputable def ladderBotAction {L : SizedLang} {m : ℕ} (Lad : SizedLadder L m)
    (oppAt : Fin (m + 1) → ℕ → L.Sent) (k : ℕ) : Fin (m + 2) :=
  letI := Classical.propDecidable
  match (List.finRange (m + 1)).find?
      (fun i => decide ((Lad.tier i).ThmAt k (oppAt i k))) with
  | some i => i.castSucc
  | none => Fin.last (m + 1)

/-- Executable tier-`j` opponent `TierDUPOC_j(k)` using the top theory `Lad.tier (Fin.last m)`:
plays `j.castSucc` iff the top theory proves `opp = j` in length `≤ k`, else plays `j.succ`. -/
noncomputable def tierDupocAction {L : SizedLang} {m : ℕ} (S_top : SizedProp L)
    (j : Fin (m + 1)) (oppAtJ : ℕ → L.Sent) (k : ℕ) : Fin (m + 2) :=
  letI := Classical.propDecidable
  if S_top.ThmAt k (oppAtJ k) then j.castSucc else j.succ

private theorem finRange_find?_eq_some :
    ∀ {n : ℕ} (p : Fin n → Bool) (j : Fin n),
      (∀ i : Fin n, i < j → p i = false) → p j = true →
      (List.finRange n).find? p = some j
  | 0, _, j => Fin.elim0 j
  | n + 1, p, j =>
    Fin.cases
      (fun _ h0 => by rw [List.finRange_succ]; simp [h0])
      (fun j' ih_lt hj' => by
        have h0 : p 0 = false := ih_lt 0 (Nat.zero_lt_succ j'.val)
        rw [List.finRange_succ, List.find?_cons, h0, List.find?_map]
        rw [finRange_find?_eq_some (p ∘ Fin.succ) j'
          (fun i hi => ih_lt i.succ (Fin.succ_lt_succ_iff.mpr hi)) hj']
        rfl)
      j

/-- **Part IIb — `$m$-Action Stratified Ladder Generalization` (`m_action_stratified_ladder`):**
Given a consistent reflexive ladder `tier 0 ⊂ tier 1 ⊂ ... ⊂ tier m`, there exists a single
uniform threshold `k_hat` such that for EVERY target tier `j : Fin (m + 1)` and EVERY `k ≥ k_hat`,
`LadderBot(k)` and `TierDUPOC_j(k)` achieve the exact mutual tier-`j` outcome
`(j.castSucc, j.castSucc)`. -/
theorem m_action_stratified_ladder {L : SizedLang} {m : ℕ}
    (Lad : SizedLadder L m)
    (hcon : ∀ (i : Fin (m + 1)) (k : ℕ), ¬ (Lad.tier i).ThmAt k L.bot)
    (ladAt : Fin (m + 1) → L.logFam.Sent)
    (oppAt : Fin (m + 1) → Fin (m + 1) → L.logFam.Sent)
    (hspec_opp_not_lt : ∀ (j i : Fin (m + 1)), i < j →
      ((Lad.tier i).hilbert atTop Nat.log2).Thm (L.logFam.neg (oppAt j i)))
    (hspec_lad_branch : ∀ j : Fin (m + 1),
      let prevFails : List L.logFam.Sent :=
        ((List.finRange (m + 1)).filter (fun i => decide (i < j))).map
          (fun i => L.logFam.neg ((Lad.tier i).box _ logBdd_id (oppAt j i)))
      ((Lad.tier j).hilbert atTop Nat.log2).Thm
        (prevFails.foldr L.logFam.imp
          (L.logFam.imp ((Lad.tier j).box _ logBdd_id (oppAt j j)) (ladAt j))))
    (hspec_tier : ∀ j : Fin (m + 1),
      ((Lad.tier j).hilbert atTop Nat.log2).Thm
        (L.logFam.imp ((Lad.tier (Fin.last m)).box _ logBdd_id (ladAt j)) (oppAt j j))) :
    ∃ k_hat : ℕ, ∀ (j : Fin (m + 1)) (k : ℕ), k_hat ≤ k →
      ladderBotAction Lad (fun i => (oppAt j i).1) k = j.castSucc ∧
      tierDupocAction (Lad.tier (Fin.last m)).toSizedProp j (ladAt j).1 k = j.castSucc := by
  have heach : ∀ j : Fin (m + 1), ∀ᶠ k in atTop,
      ladderBotAction Lad (fun i => (oppAt j i).1) k = j.castSucc ∧
      tierDupocAction (Lad.tier (Fin.last m)).toSizedProp j (ladAt j).1 k = j.castSucc := by
    intro j
    let Hj := (Lad.tier j).hilbert atTop Nat.log2
    let prevFails : List L.logFam.Sent :=
      ((List.finRange (m + 1)).filter (fun i => decide (i < j))).map
        (fun i => L.logFam.neg ((Lad.tier i).box _ logBdd_id (oppAt j i)))
    have hall_prev : ∀ φ ∈ prevFails, Hj.Thm φ := by
      intro φ hφ
      simp only [prevFails, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hφ
      rcases hφ with ⟨i, hij, rfl⟩
      exact (Lad.pair hij).not_box₀ (hspec_opp_not_lt j i hij)
    have hbranch_j : Hj.Thm (L.logFam.imp ((Lad.tier j).box _ logBdd_id (oppAt j j)) (ladAt j)) :=
      Hj.foldr_imp prevFails hall_prev (hspec_lad_branch j)
    have htier_j : Hj.Thm (L.logFam.imp ((Lad.tier j).box _ logBdd_id (ladAt j)) (oppAt j j)) :=
      Hj.comp (Lad.short_embed_box (Fin.le_last j) logBdd_id (ladAt j)) (hspec_tier j)
    have hlob := (Lad.tier j).mutual_lob (ladAt j) (oppAt j j) hbranch_j htier_j
    have hno_lt : ∀ᶠ k in atTop, ∀ i : Fin (m + 1), i < j →
        ¬ (Lad.tier i).ThmAt k ((oppAt j i).1 k) := by
      refine eventually_all.mpr fun i => ?_
      by_cases hij : i < j
      · obtain ⟨g, -, e⟩ := hspec_opp_not_lt j i hij
        exact e.mono fun k hk _ hthm => hcon i _ ((Lad.tier i).mp hk hthm)
      · exact Eventually.of_forall fun _ hlt => absurd hlt hij
    filter_upwards [hlob, hno_lt] with k ⟨hlad_k, hopp_k⟩ hlt_k
    have htop_k : (Lad.tier (Fin.last m)).ThmAt k ((ladAt j).1 k) :=
      Lad.embed_thm (Fin.le_last j) hlad_k
    classical
    have hfind := finRange_find?_eq_some
      (fun i => decide ((Lad.tier i).ThmAt k ((oppAt j i).1 k)))
      j
      (fun i hij => decide_eq_false (hlt_k i hij))
      (decide_eq_true hopp_k)
    refine ⟨?_, by simp [tierDupocAction, htop_k]⟩
    simp only [ladderBotAction]
    convert congrArg (fun o : Option (Fin (m + 1)) =>
      match o with | some i => i.castSucc | none => Fin.last (m + 1)) hfind
  obtain ⟨k_hat, hk⟩ := eventually_atTop.mp (eventually_all.mpr heach)
  exact ⟨k_hat, fun j k hkk => hk k hkk j⟩

/-! #### Concrete Consistent Model for Part II (`tieredSizedSystem`, `tieredSizedPair`, `concreteTieredLadder`) -/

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

/-- Concrete length-indexed derivability `TieredDer t k φ` at tier `t` within length `k`. -/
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
tier `t`. -/
theorem tieredDer_sound : ∀ t, ∀ {k φ}, TieredDer t k φ → tieredEval φ := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ {k φ}, TieredDer t k φ → tieredEval φ) t
    fun t ih => ?_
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
    | conLower hit =>
      intro hs hbot; exact ih _ (lt_of_lt_of_le hit hs) (show TieredDer _ _ .bot from hbot)
  exact fun {_ _} h => haux h le_rfl

/-- Tier `t` of the reflexive tower as a `SizedSystem` over `tieredLang.zeroSized`. -/
def tieredSizedSystem (t : ℕ) : SizedSystem tieredLang.zeroSized where
  ThmAt := TieredDer t
  c_mp := 1
  thm_mono := fun hab h => .mono hab h
  ax_k := ⟨1, 0, fun p q => .axK t p q⟩
  ax_s := ⟨1, 0, fun p q r => .axS t p q r⟩
  ax_dne := ⟨1, 0, fun p => .axDNE t p⟩
  mp := .mp
  Box := TieredSent.box t
  E := fun a => 2 * a + 2
  E_le := ⟨2, 1, fun a => by rw [pow_one]; omega⟩
  size_box := ⟨0, 0, fun _ _ => le_rfl⟩
  box_mono := ⟨2, 1, fun a b p hab => .mono
    (by have := log2_mono hab; simp only [PropLang.zeroSized, pow_one]; omega) (.boxMono p hab)⟩
  box_dist := ⟨2, 1, fun a b p q => .mono (by simp only [PropLang.zeroSized, pow_one]; omega)
    (.boxDist t a b p q)⟩
  ext_nec := .extNec
  inner_nec := ⟨2, 1, fun a p => .mono (by simp only [PropLang.zeroSized, pow_one]; omega)
    (.innerNec t a p)⟩
  diag := ⟨2, 1, fun b p => ⟨.lobFix t b p, Nat.zero_le _,
    .mono (by simp only [PropLang.zeroSized, pow_one]; omega) (.diagFwd t b p),
    .mono (by simp only [PropLang.zeroSized, pow_one]; omega) (.diagBwd t b p)⟩⟩

/-- Sound interpretation at every tier `t` of the reflexive tower. -/
def tieredSoundInterp (t : ℕ) : SoundInterp (tieredSizedSystem t).toSizedProp where
  Holds := tieredEval
  sound := fun h => tieredDer_sound t h
  not_bot := fun h => h
  holds_imp := Iff.rfl

/-- Strict consistency of every tier `t` of `tieredSizedSystem`. -/
theorem tieredSystem_consistent (t k : ℕ) : ¬ (tieredSizedSystem t).ThmAt k .bot :=
  (tieredSoundInterp t).consistent k

/-- Concrete consistent `SizedLadder` of arbitrary height `m + 1`. -/
def concreteTieredLadder (m : ℕ) : SizedLadder tieredLang.zeroSized m where
  tier := fun i => tieredSizedSystem i.val
  embed_thm := fun {_ _} hij {_ _} h => TieredDer.embedLift hij h
  embed_box := ⟨2, 1, fun i j hij b p => TieredDer.mono
    (by simp only [PropLang.zeroSized, pow_one]; omega)
    (.embedBox (a := b) (b := b) p hij le_rfl)⟩
  con_lower := ⟨2, 1, fun i j hij b => TieredDer.mono (by rw [pow_one]; omega)
    (.conLower (a := b) hij)⟩

/-- Tiers `0` and `1` of the reflexive tower as a `SizedPair`. -/
def tieredSizedPair : SizedPair tieredLang.zeroSized :=
  (concreteTieredLadder 1).pair (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)

theorem tieredSizedPair_consistent (k : ℕ) :
    ¬ tieredSizedPair.S₀.ThmAt k .bot ∧ ¬ tieredSizedPair.S.ThmAt k .bot :=
  ⟨tieredSystem_consistent 0 k, tieredSystem_consistent 1 k⟩

/-! ### Part III: Single-Theory Subpolynomial Budget Staggering (`PudlakSizedSystem`) -/

/-- A single `SizedSystem` equipped with Pudlák-type polynomial-length proofs of its own bounded
consistency: `∀ m, ⊢[c * (m + 1)^d] (¬ □_m ⊥)`. -/
structure PudlakSizedSystem (L : SizedLang) extends SizedSystem L where
  con_poly : ∃ c d : ℕ, ∀ m, ThmAt (c * (m + 1) ^ d) (L.neg (Box m L.bot))

namespace PudlakSizedSystem

variable {L : SizedLang} (P : PudlakSizedSystem L)

/-- Pull a `(k, b)`-indexed sentence family back along a polylogarithmic Branch-1 schedule `b1`. -/
def pullFam {b1 : ℕ → ℕ} (hb1 : PolyBdd Nat.log2 b1) (F : L.pairFam.Sent) : L.logFam.Sent :=
  ⟨fun k => F.1 (k, b1 k),
    (F.2.comap (fun k => (k, b1 k)) fun _ => le_rfl).comp (PolyBdd.scale.add hb1.logBdd)⟩

theorem pullThm {b1 : ℕ → ℕ} (hb1 : PolyBdd Nat.log2 b1) {F : L.pairFam.Sent}
    (h : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm F) :
    (P.hilbert atTop Nat.log2).Thm (pullFam hb1 F) := by
  obtain ⟨g, hg, e⟩ := h
  exact P.thm_of
    ((hg.comap (fun k => (k, b1 k)) fun _ => le_rfl).comp (PolyBdd.scale.add hb1.logBdd))
    ((eventually_comap.mp e).mono fun k hk => hk (k, b1 k) rfl)

/-- If `P` refutes `C k` in polylogarithmic length and `b1` is polylogarithmically bounded
(`PolyBdd Nat.log2 b1`), then `P` proves `¬ Box (b1 k) (C k)` in polylogarithmic length
(`poly(b1 k) = poly(log₂ k)`). -/
theorem not_box_poly {b1 : ℕ → ℕ} (hb1 : PolyBdd Nat.log2 b1) {C : L.logFam.Sent}
    (h : (P.hilbert atTop Nat.log2).Thm (L.logFam.neg C)) :
    (P.hilbert atTop Nat.log2).Thm (L.logFam.neg (P.box b1 hb1.logBdd C)) := by
  obtain ⟨g, hg, e⟩ := h
  have hm_poly : PolyBdd Nat.log2 fun k => g k + b1 k + P.c_mp :=
    (hg.add hb1).add (PolyBdd.const _)
  obtain ⟨c, d, hc⟩ := P.con_poly
  have hcon : (P.hilbert atTop Nat.log2).Thm
      (L.logFam.neg (P.box _ hm_poly.logBdd L.logFam.bot)) :=
    P.thm_of (hm_poly.poly c d) (Eventually.of_forall fun _ => hc _)
  exact (P.hilbert atTop Nat.log2).comp
    (P.short_box_map (φ := C) (ψ := L.logFam.bot) hg e hb1.logBdd) hcon

/-- **Part III — Single-Theory Subpolynomial Budget Staggering (`staggered_cde`):**
Inside a **single** consistent `PudlakSizedSystem P` (no weaker theory `S₀`!), for any
`(k, b)`-indexed families (`k = x.1`, `b = x.2` the candidate Branch-1 budget), there exists a
polylogarithmic Branch-1 schedule `b1 : ℕ → ℕ` (`PolyBdd Nat.log2 b1`) and `k_hat : ℕ` such that
for all `k ≥ k_hat`:
1. Branch 1 at `b1 k` and `DUPOC(k)` at `k` both find their cooperation proofs,
2. Branch 1 at `b1 k` fails against `EUPOD(k)` while Branch 2 and `EUPOD(k)` at `k` both find
   their defection proofs, and
3. Self-play at `b1 k` finds its cooperation proof. -/
theorem staggered_cde (hcon : ∀ k, ¬ P.ThmAt k L.bot)
    (hk : LogBdd pairLogScale Prod.fst := PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_right _ _)
    (hb : LogBdd pairLogScale Prod.snd := PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_left _ _)
    (A B : L.pairFam.Sent)
    (hcde₁ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.snd hb B) A))
    (hdup₁ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.fst hk A) B))
    (C Dc De : L.pairFam.Sent)
    (hnotC₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm (L.pairFam.neg C))
    (hcde₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (L.pairFam.neg (P.box Prod.snd hb C))
        (L.pairFam.imp (P.box Prod.fst hk De) Dc)))
    (heup₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.fst hk Dc) De))
    (Cs : L.pairFam.Sent)
    (hself₃ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.snd hb Cs) Cs)) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
        (P.ThmAt (b1 k) (B.1 (k, b1 k)) ∧ P.ThmAt k (A.1 (k, b1 k))) ∧
        (¬ P.ThmAt (b1 k) (C.1 (k, b1 k)) ∧ P.ThmAt k (De.1 (k, b1 k)) ∧
          P.ThmAt k (Dc.1 (k, b1 k))) ∧
        P.ThmAt (b1 k) (Cs.1 (k, b1 k)) := by
  let H₂ := P.hilbert (comap Prod.fst atTop) pairLogScale
  let P₁ := L.pairFam.conj A B
  let W := L.pairFam.conj P₁ Cs
  obtain ⟨gA, hgA, eA⟩ := H₂.comp (H₂.conj_left P₁ Cs) (H₂.conj_left A B)
  obtain ⟨gB, hgB, eB⟩ := H₂.comp (H₂.conj_left P₁ Cs) (H₂.conj_right A B)
  obtain ⟨gCs, hgCs, eCs⟩ := H₂.conj_right P₁ Cs
  let π : ℕ × ℕ → ℕ := fun x => gA x + gB x + gCs x + P.c_mp
  have hπ : PolyBdd pairLogScale π := ((hgA.add hgB).add hgCs).add (PolyBdd.const _)
  have hf : LogBdd pairLogScale fun x => x.2 - π x := hb.mono fun _ => Nat.sub_le _ _
  let s : Set (ℕ × ℕ) := {x | x.2 ≤ x.1 ∧ π x ≤ x.2}
  let Hs := P.hilbert (comap Prod.fst atTop ⊓ 𝓟 s) pairLogScale
  have hs_ev : ∀ᶠ x in comap Prod.fst atTop ⊓ 𝓟 s, x ∈ s :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx)
  have toA : Hs.Thm (L.pairFam.imp (P.box _ hf W) A) :=
    Hs.comp (Hs.comp (P.short_box_map (φ := W) (ψ := B) hgB (eB.filter_mono inf_le_left) hf)
      (P.short_box_mono _ hb (hs_ev.mono fun x ⟨_, hπx⟩ => by
        show gB x + (x.2 - π x) + P.c_mp ≤ x.2
        simp only [π] at hπx ⊢; omega) B)) (P.thm_filter_mono inf_le_left hcde₁)
  have toB : Hs.Thm (L.pairFam.imp (P.box _ hf W) B) :=
    Hs.comp (Hs.comp (P.short_box_map (φ := W) (ψ := A) hgA (eA.filter_mono inf_le_left) hf)
      (P.short_box_mono _ hk (hs_ev.mono fun x ⟨hbx, hπx⟩ => by
        show gA x + (x.2 - π x) + P.c_mp ≤ x.1
        simp only [π] at hπx ⊢; omega) A)) (P.thm_filter_mono inf_le_left hdup₁)
  have toCs : Hs.Thm (L.pairFam.imp (P.box _ hf W) Cs) :=
    Hs.comp (Hs.comp (P.short_box_map (φ := W) (ψ := Cs) hgCs (eCs.filter_mono inf_le_left) hf)
      (P.short_box_mono _ hb (hs_ev.mono fun x ⟨_, hπx⟩ => by
        show gCs x + (x.2 - π x) + P.c_mp ≤ x.2
        simp only [π] at hπx ⊢; omega) Cs)) (P.thm_filter_mono inf_le_left hself₃)
  obtain ⟨b1, hD, hb1, eW⟩ := P.lob_subpoly W hπ hf (Hs.conj_under (Hs.conj_under toA toB) toCs)
  -- Matchup 2 at `(k, b1 k)`:
  let C_b1 := pullFam hb1 C
  let Dc_b1 := pullFam hb1 Dc
  let De_b1 := pullFam hb1 De
  have hnotC_b1 : (P.hilbert atTop Nat.log2).Thm (L.logFam.neg C_b1) := P.pullThm hb1 hnotC₂
  have hcde₂_b1 : (P.hilbert atTop Nat.log2).Thm
      (L.logFam.imp (L.logFam.neg (P.box b1 hb1.logBdd C_b1))
        (L.logFam.imp (P.box _ logBdd_id De_b1) Dc_b1)) := P.pullThm hb1 hcde₂
  have heup₂_b1 : (P.hilbert atTop Nat.log2).Thm
      (L.logFam.imp (P.box _ logBdd_id Dc_b1) De_b1) := P.pullThm hb1 heup₂
  have hlob₂ := P.mutual_lob Dc_b1 De_b1
    ((P.hilbert atTop Nat.log2).mp hcde₂_b1 (P.not_box_poly hb1 hnotC_b1)) heup₂_b1
  obtain ⟨g_ref, -, e_ref⟩ := hnotC_b1
  refine ⟨b1, hD, hb1, eventually_atTop.mp ?_⟩
  filter_upwards [eW, eventually_comap.mp eA, eventually_comap.mp eB, eventually_comap.mp eCs,
    hlob₂, e_ref] with k ⟨hbk, hπk, hWk⟩ hkA hkB hkCs ⟨hDc, hDe⟩ href
  have hpA := hkA (k, b1 k) rfl
  have hpB := hkB (k, b1 k) rfl
  have hpCs := hkCs (k, b1 k) rfl
  have hπ_eq : π (k, b1 k) = gA (k, b1 k) + gB (k, b1 k) + gCs (k, b1 k) + P.c_mp := rfl
  exact ⟨⟨P.thm_mono (by omega) (P.mp hpB hWk), P.thm_mono (by omega) (P.mp hpA hWk)⟩,
    ⟨fun hC => hcon _ (P.mp href hC), hDe, hDc⟩,
    P.thm_mono (by omega) (P.mp hpCs hWk)⟩

/-- **Part III for the Outcome-Searching `CDEBot` (`staggered_outcome_cde`):**
Same single-theory subpolynomial budget staggering theorem when Branch 1 searches at `b1 k` for
the joint outcome `(C, C)` (`X` / `Xs`) and Branch 2 searches at `k` for `(D, D)` (`XD`). -/
theorem staggered_outcome_cde (hcon : ∀ k, ¬ P.ThmAt k L.bot)
    (hk : LogBdd pairLogScale Prod.fst := PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_right _ _)
    (hb : LogBdd pairLogScale Prod.snd := PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_left _ _)
    (A B X : L.pairFam.Sent)
    (hXA₁ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm (L.pairFam.imp X A))
    (hAX₁ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp A (L.pairFam.imp B X)))
    (hcde₁ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.snd hb X) A))
    (hdup₁ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.fst hk A) B))
    (XC XD Dc De : L.pairFam.Sent)
    (hnotC₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm (L.pairFam.neg XC))
    (hXD₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm (L.pairFam.imp XD Dc))
    (hDX₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp Dc (L.pairFam.imp De XD)))
    (hcde₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (L.pairFam.neg (P.box Prod.snd hb XC))
        (L.pairFam.imp (P.box Prod.fst hk XD) Dc)))
    (heup₂ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.fst hk Dc) De))
    (Xs : L.pairFam.Sent)
    (hself₃ : (P.hilbert (comap Prod.fst atTop) pairLogScale).Thm
      (L.pairFam.imp (P.box Prod.snd hb Xs) Xs)) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
        (P.ThmAt (b1 k) (X.1 (k, b1 k)) ∧ P.ThmAt k (A.1 (k, b1 k))) ∧
        (¬ P.ThmAt (b1 k) (XC.1 (k, b1 k)) ∧ P.ThmAt k (XD.1 (k, b1 k)) ∧
          P.ThmAt k (Dc.1 (k, b1 k))) ∧
        P.ThmAt (b1 k) (Xs.1 (k, b1 k)) := by
  let H₂ := P.hilbert (comap Prod.fst atTop) pairLogScale
  let W := L.pairFam.conj X Xs
  obtain ⟨gX, hgX, eX⟩ := H₂.conj_left X Xs
  obtain ⟨gA, hgA, eA⟩ := H₂.comp (H₂.conj_left X Xs) hXA₁
  obtain ⟨gXs, hgXs, eXs⟩ := H₂.conj_right X Xs
  let π : ℕ × ℕ → ℕ := fun x => gX x + gA x + gXs x + P.c_mp
  have hπ : PolyBdd pairLogScale π := ((hgX.add hgA).add hgXs).add (PolyBdd.const _)
  have hf : LogBdd pairLogScale fun x => x.2 - π x := hb.mono fun _ => Nat.sub_le _ _
  let s : Set (ℕ × ℕ) := {x | x.2 ≤ x.1 ∧ π x ≤ x.2}
  let Hs := P.hilbert (comap Prod.fst atTop ⊓ 𝓟 s) pairLogScale
  have hs_ev : ∀ᶠ x in comap Prod.fst atTop ⊓ 𝓟 s, x ∈ s :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx)
  have toA : Hs.Thm (L.pairFam.imp (P.box _ hf W) A) :=
    Hs.comp (Hs.comp (P.short_box_map (φ := W) (ψ := X) hgX (eX.filter_mono inf_le_left) hf)
      (P.short_box_mono _ hb (hs_ev.mono fun x ⟨_, hπx⟩ => by
        show gX x + (x.2 - π x) + P.c_mp ≤ x.2
        simp only [π] at hπx ⊢; omega) X)) (P.thm_filter_mono inf_le_left hcde₁)
  have toB : Hs.Thm (L.pairFam.imp (P.box _ hf W) B) :=
    Hs.comp (Hs.comp (P.short_box_map (φ := W) (ψ := A) hgA (eA.filter_mono inf_le_left) hf)
      (P.short_box_mono _ hk (hs_ev.mono fun x ⟨hbx, hπx⟩ => by
        show gA x + (x.2 - π x) + P.c_mp ≤ x.1
        simp only [π] at hπx ⊢; omega) A)) (P.thm_filter_mono inf_le_left hdup₁)
  have toX : Hs.Thm (L.pairFam.imp (P.box _ hf W) X) :=
    Hs.mp_under (Hs.comp toA (P.thm_filter_mono inf_le_left hAX₁)) toB
  have toXs : Hs.Thm (L.pairFam.imp (P.box _ hf W) Xs) :=
    Hs.comp (Hs.comp (P.short_box_map (φ := W) (ψ := Xs) hgXs (eXs.filter_mono inf_le_left) hf)
      (P.short_box_mono _ hb (hs_ev.mono fun x ⟨_, hπx⟩ => by
        show gXs x + (x.2 - π x) + P.c_mp ≤ x.2
        simp only [π] at hπx ⊢; omega) Xs)) (P.thm_filter_mono inf_le_left hself₃)
  obtain ⟨b1, hD, hb1, eW⟩ := P.lob_subpoly W hπ hf (Hs.conj_under toX toXs)
  -- Matchup 2 at `(k, b1 k)`:
  let XC_b1 := pullFam hb1 XC
  let XD_b1 := pullFam hb1 XD
  let Dc_b1 := pullFam hb1 Dc
  let De_b1 := pullFam hb1 De
  have hnotC_b1 : (P.hilbert atTop Nat.log2).Thm (L.logFam.neg XC_b1) := P.pullThm hb1 hnotC₂
  have hXD_b1 : (P.hilbert atTop Nat.log2).Thm (L.logFam.imp XD_b1 Dc_b1) := P.pullThm hb1 hXD₂
  have hDX_b1 : (P.hilbert atTop Nat.log2).Thm
      (L.logFam.imp Dc_b1 (L.logFam.imp De_b1 XD_b1)) := P.pullThm hb1 hDX₂
  have hcde₂_b1 : (P.hilbert atTop Nat.log2).Thm
      (L.logFam.imp (L.logFam.neg (P.box b1 hb1.logBdd XC_b1))
        (L.logFam.imp (P.box _ logBdd_id XD_b1) Dc_b1)) := P.pullThm hb1 hcde₂
  have heup₂_b1 : (P.hilbert atTop Nat.log2).Thm
      (L.logFam.imp (P.box _ logBdd_id Dc_b1) De_b1) := P.pullThm hb1 heup₂
  have hlob₂ := P.joint_lob Dc_b1 De_b1 XD_b1 hXD_b1 hDX_b1
    ((P.hilbert atTop Nat.log2).mp hcde₂_b1 (P.not_box_poly hb1 hnotC_b1)) heup₂_b1
  obtain ⟨g_ref, -, e_ref⟩ := hnotC_b1
  refine ⟨b1, hD, hb1, eventually_atTop.mp ?_⟩
  filter_upwards [eW, eventually_comap.mp eX, eventually_comap.mp eA, eventually_comap.mp eXs,
    hlob₂, e_ref] with k ⟨hbk, hπk, hWk⟩ hkX hkA hkXs ⟨hXD, hDc⟩ href
  have hpX := hkX (k, b1 k) rfl
  have hpA := hkA (k, b1 k) rfl
  have hpXs := hkXs (k, b1 k) rfl
  have hπ_eq : π (k, b1 k) = gX (k, b1 k) + gA (k, b1 k) + gXs (k, b1 k) + P.c_mp := rfl
  exact ⟨⟨P.thm_mono (by omega) (P.mp hpX hWk), P.thm_mono (by omega) (P.mp hpA hWk)⟩,
    ⟨fun hC => hcon _ (P.mp href hC), hXD, hDc⟩,
    P.thm_mono (by omega) (P.mp hpXs hWk)⟩

end PudlakSizedSystem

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

/-- **Soundness of `PudlakDer`:** proved by strong induction on proof length `k`, since
`axCon m` has length `(m + 1)^2 + 1 > m`. -/
theorem pudlakDer_sound : ∀ k, ∀ {φ}, PudlakDer k φ → pudlakEval φ := by
  intro k
  refine Nat.strongRecOn (motive := fun k => ∀ {φ}, PudlakDer k φ → pudlakEval φ) k
    fun k ih => ?_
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

/-- Cutoff non-standard model forcing `Box m φ` to `True` for all `m ≥ M`. -/
private def pudlakEvalCutoff (M : ℕ) : DAGSent → Prop
  | .atom _ => True
  | .bot => False
  | .imp p q => pudlakEvalCutoff M p → pudlakEvalCutoff M q
  | .box m p => if m < M then PudlakDer m p else True
  | .lobFix b p => (if b < M then PudlakDer b (.lobFix b p) else True) → pudlakEvalCutoff M p
  | .henkinFix b => if b < M then PudlakDer b (.henkinFix b) else True

/-- **Sharp Quadratic Bounded-Consistency Lower Bound (`pudlakDer_no_short_con`):**
For every `M : ℕ`, `PudlakDer` has NO proof of `¬ Box M ⊥` of length `≤ (M + 1)^2`
(matching `(M + 1)^2 + 1` to within `+1`). -/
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
      · simp only [ha, ↓reduceIte]; exact h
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

/-- Concrete consistent single-theory `PudlakSizedSystem` over `dagLang.zeroSized` (`d = 2`). -/
def concretePudlakSystem : PudlakSizedSystem dagLang.zeroSized where
  ThmAt := PudlakDer
  c_mp := 1
  thm_mono := fun hab h => .mono hab h
  ax_k := ⟨1, 0, fun p q => .axK p q⟩
  ax_s := ⟨1, 0, fun p q r => .axS p q r⟩
  ax_dne := ⟨1, 0, fun p => .axDNE p⟩
  mp := .mp
  Box := DAGSent.box
  E := fun a => 2 * a + 2
  E_le := ⟨2, 1, fun a => by rw [pow_one]; omega⟩
  size_box := ⟨0, 0, fun _ _ => le_rfl⟩
  box_mono := ⟨2, 1, fun a b p hab => .mono
    (by have := log2_mono hab; simp only [PropLang.zeroSized, pow_one]; omega) (.boxMono p hab)⟩
  box_dist := ⟨2, 1, fun a b p q => .mono (by simp only [PropLang.zeroSized, pow_one]; omega)
    (.boxDist a b p q)⟩
  ext_nec := .extNec
  inner_nec := ⟨2, 1, fun a p => .mono (by simp only [PropLang.zeroSized, pow_one]; omega)
    (.innerNec a p)⟩
  diag := ⟨2, 1, fun b p => ⟨.lobFix b p, Nat.zero_le _,
    .mono (by simp only [PropLang.zeroSized, pow_one]; omega) (.diagFwd b p),
    .mono (by simp only [PropLang.zeroSized, pow_one]; omega) (.diagBwd b p)⟩⟩
  con_poly := ⟨2, 2, fun m => .mono
    (by have : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega) (.axCon m)⟩

/-- Sound interpretation of `concretePudlakSystem`. -/
def concretePudlakSoundInterp : SoundInterp concretePudlakSystem.toSizedProp where
  Holds := pudlakEval
  sound := fun {k _} h => pudlakDer_sound k (show PudlakDer k _ from h)
  not_bot := fun h => h
  holds_imp := Iff.rfl

theorem concretePudlakSystem_consistent : ∀ k, ¬ concretePudlakSystem.ThmAt k .bot :=
  concretePudlakSoundInterp.consistent

/-- **Simultaneous Single-Theory Sharp Separation (`concretePudlak_naive_stalls`):**
Inside the exact same single consistent theory `concretePudlakSystem` where `staggered_cde`
succeeds unconditionally, equal-budget `NaiveCDEBot(k)` stalls to `(E, E)` against `EUPOD(k)` for
all sufficiently large `k` (because `(k - s(k) + 1)^2` eventually dominates `k + g(k)`). -/
theorem concretePudlak_naive_stalls
    (cdeD eupodC eupodD : dagLang.zeroSized.logFam.Sent)
    (hrepC : ∀ k, concretePudlakSoundInterp.Holds (eupodC.1 k) ↔
      eupod3Action concretePudlakSystem.toSizedProp cdeD.1 k = .C)
    (hrepD : ∀ k, concretePudlakSoundInterp.Holds (eupodD.1 k) ↔
      eupod3Action concretePudlakSystem.toSizedProp cdeD.1 k = .D)
    (hexcl : (concretePudlakSystem.hilbert atTop Nat.log2).Thm
      (dagLang.zeroSized.logFam.imp cdeD
        (dagLang.zeroSized.logFam.neg (concretePudlakSystem.box _ logBdd_id eupodC)))) :
    ∃ k_stall : ℕ, ∀ k, k_stall ≤ k →
      naiveCDEBotAction concretePudlakSystem.toSizedProp eupodC.1 eupodD.1 k = .E ∧
      eupod3Action concretePudlakSystem.toSizedProp cdeD.1 k = .E := by
  refine naive_cdeBot_stalls_if_no_short_con concretePudlakSystem.toSizedSystem
    concretePudlakSoundInterp cdeD eupodC eupodD hrepC hrepD hexcl ?_
  intro s g hs hg
  have hdom := ((PolyBdd.const 2).mul (hs.add hg)).eventually_le
  filter_upwards [hdom, eventually_ge_atTop 4] with k hk h4 hthm
  change 2 * (s k + g k) ≤ k at hk
  have hle : k + g k ≤ (k - s k + 1) ^ 2 := by
    have h1 : k / 2 + 1 ≤ k - s k + 1 := by omega
    have h2 : 2 ≤ k / 2 := by omega
    have hmul : (k / 2 + 1) * (k / 2 + 1) ≤ (k - s k + 1) * (k - s k + 1) :=
      Nat.mul_le_mul h1 h1
    have h3 : 2 * (k / 2) ≤ (k / 2) * (k / 2) := Nat.mul_le_mul_right (k / 2) h2
    have hsq : (k - s k + 1) ^ 2 = (k - s k + 1) * (k - s k + 1) := by ring
    have hexp : (k / 2 + 1) * (k / 2 + 1) = (k / 2) * (k / 2) + 2 * (k / 2) + 1 := by ring
    omega
  exact pudlakDer_no_short_con (k - s k) (PudlakDer.mono hle (show PudlakDer _ _ from hthm))

/-- **Zero-Hypothesis Concrete Single-Theory Stall Witness in `concretePudlakSystem`:**
Even with quadratic Pudlák consistency proofs `¬ □_m ⊥` at length `(m + 1)^2 + 1`, the closed-form
`NaiveCDEBot(k)` stalls to `(E, E)` against `EUPOD(k)` for all `k ≥ k_stall` inside the same
single theory where `staggered_cde` succeeds unconditionally. -/
theorem concretePudlak_naive_stalls_concrete :
    let P := concretePudlakSystem
    let eupodC : ℕ → DAGSent := fun _ => .bot
    let cdeD : ℕ → DAGSent := fun k => dagLang.conj (dagLang.neg (P.Box k .bot)) (.atom 0)
    let eupodD : ℕ → DAGSent := fun k => P.Box k (cdeD k)
    ∃ k_stall : ℕ, ∀ k, k_stall ≤ k →
      naiveCDEBotAction P.toSizedProp eupodC eupodD k = .E ∧
      eupod3Action P.toSizedProp cdeD k = .E := by
  intro P eupodC cdeD eupodD
  let cdeDf := dagLang.zeroFam (n := Nat.log2) cdeD
  let eupodCf := dagLang.zeroFam (n := Nat.log2) eupodC
  let eupodDf := dagLang.zeroFam (n := Nat.log2) eupodD
  refine concretePudlak_naive_stalls cdeDf eupodCf eupodDf ?_ ?_ ?_
  · intro k
    simp only [concretePudlakSoundInterp, pudlakEval, eupodCf, PropLang.zeroFam, eupodC, false_iff]
    exact eupod3_ne_C P.toSizedProp cdeD k
  · intro k
    by_cases h : PudlakDer k (cdeD k) <;>
      simp [concretePudlakSoundInterp, pudlakEval, cdeDf, eupodDf, PropLang.zeroFam, eupodD,
        eupod3Action, P, concretePudlakSystem, h]
  · exact (P.hilbert atTop Nat.log2).conj_left
      (dagLang.zeroSized.logFam.neg (P.box _ logBdd_id eupodCf))
      (dagLang.zeroFam fun _ => .atom 0)

end SOA.Agency.OpenSource.CDEBot
