import SOA.Logic.ModalAgents
import SOA.Logic.ArithPA.PolySigma1.InnerNecHyp

set_option autoImplicit false

/-!
# Arithmetical Realization of `GL` & Bimodal `CS₂` in `𝗣𝗔` and Simultaneous Proof-Race (`proofRacePA`)

Bridges abstract provability logic (`SOA.Logic.ProvabilityLogic`, `SOA.Logic.ModalAgents`) directly
to first-order Peano Arithmetic (`FFL.FirstOrder.Arithmetic.𝗣𝗔`), `𝗜𝚺₁`, and our 100% computable
Hilbert-DAG proof enumeration (`PADAGProof`, `enumPADAG`, `checkPADAG`, `proofSearchPA`):

1. **Part I — Unbounded DAG Provability (`dagBoxPA`, `dagBoxISigma1`) & Arithmetical Soundness:**
   * Defines unbounded existential provability predicates `dagBoxPA` (`∃ a, boxPASemi(a, ⌜σ⌝)`) and
     `dagBoxISigma1` (`∃ a, boxISigma1Semi(a, ⌜σ⌝)`) directly over the internalized `PADAGProof`
     verifier, proving exact standard-model adequacy (`ℕ↓[ℒₒᵣ] ⊧ dagBoxPA σ ↔ 𝗣𝗔 ⊢ σ`).
   * Establishes all three Hilbert–Bernays–Löb derivability conditions (`D1`, `D2`, `D3`),
     Carnap/Payor self-referential diagonalization (`unboundedDiagChi`), **Formalized Löb's
     Theorem** (`dagBoxPA_lob`, `dagBoxISigma1_lob`), subtheory inclusion
     (`dagBoxISigma1_imp_dagBoxPA`), `𝗣𝗔`'s proof of `𝗜𝚺₁`'s consistency
     (`pa_proves_dagBoxPA_con_isigma1`, welding `ConISigma1.lean`), and Gödel's Second
     Incompleteness Theorem for `dagBoxPA` (`pa_not_provable_con_pa`).
   * Proves **Arithmetical Soundness of `GL`** (`gl_arithmetically_sound_pa`,
     `gl_arithmetically_sound_nat`, `gl_arithmetically_sound_proofSearchPA`) and derives the
     **Arithmetical First-Action Obstruction** (`pa_first_action_obstruction`,
     `nat_first_action_obstruction`, `pa_single_modal_cdeBot_impossibility`).
   * Proves **Arithmetical Soundness of Bimodal `CS₂`** (`cs2_arithmetically_sound_pa`,
     `cs2_cross_axioms_sound_pa`), realizes the **Stratified `CDEBot` Escape** in `𝗣𝗔` and
     `ℕ↓[ℒₒᵣ]` (`pa_stratified_cdeBot_escape`, `pa_canonical_stratified_cdeBot_nontrivial`), and
     constructs explicit first-order Gödel sentences `goedelISigma1` and `goedelPA` proving
     **Gödel's First Incompleteness Theorem** for `𝗜𝚺₁` (`goedelISigma1_incompleteness`, strict
     `𝗜𝚺₁ ⊊ 𝗣𝗔` separation) and `𝗣𝗔` (`goedelPA_incompleteness`), plus a non-degenerate `CS₂`
     realization on undecidable Gödel atoms (`cs2_realize_goedel_atoms`).

2. **Part II — Guaspari–Solovay / Rosser Simultaneous Proof-Race (`proofRacePA`) on `enumPADAG`:**
   * Defines canonical minimal witness index `firstProofIdx`, bounded strict/weak witness
     comparisons `precedesStrictPA` (`≺_k`) and `precedesWeakPA` (`≼_k`), and the computable
     simultaneous proof race `proofRacePA`.
   * Proves exact Guaspari–Solovay algebra: 3-way disjoint trichotomy (`proofRacePA_trichotomy`),
     prelinearity (`precedes_or_precedes_of_search`), irreflexivity, transitivity, exact tie
     characterization (`checkPADAG_both_iff_bot`: distinct sentences tie on a proof `P` iff `P`
     proves `⊥`, so `precedesWeakPA k σ τ = precedesStrictPA k σ τ` in `ℕ` whenever `σ ≠ τ`),
     standard-model soundness, and **false-rival collapse** (`proofRacePA_of_false_right`,
     `proofRacePA_of_false_left`).
   * Defines the computable 3-action race agent `raceCDEAction`, proves **Unconditional Double
     Unexploitability** with non-negative minimax payoff in the Extended Prisoner's Dilemma
     (`raceCDEAction_doubly_unexploitable`), and proves the **Consistency-Hinge Theorems**
     (`precedesWeakPA_implies_no_earlier_bot`, `precedesStrictPA_implies_no_le_bot`,
     `isigma1_race_hinge_boxPA`, `isigma1_boxPrecedesWeakPA_no_earlier_bot`).
   * Defines the length-stratified computable race `proofRaceByLenPA` (`precedesByLenWeakPA`,
     `precedesByLenStrictPA`, `raceByLenCDEAction`) and proves **exact standard-model adequacy**
     (`models_boxPrecedesWeakPA_iff`, `models_boxPrecedesStrictPA_iff`) closing the list-index vs.
     `dagProofLen` seam (`raceByLenCDEAction_doubly_unexploitable_and_hinge`).
   * Formalizes unbounded `ℒₒᵣ` witness comparison (`dagPrecedesStrictPA`, `dagPrecedesWeakPA`,
     `isigma1_dagPrecedesStrictPA_laws`) and the positive 2-action simultaneous-search `FairBot`
     self-cooperation theorem in both `GL` (`gl_simultaneous_fairbot_rule`) and `𝗣𝗔`
     (`pa_simultaneous_fairbot_symmetry_coop`, `raceCDEAction_vs_cooperate_and_defect`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SOA.Logic.ProvabilityLogic
open SOA.Logic.ModalAgents
open SOA.Agency.OpenSource.CDEBot

/-! ## Part I. Unbounded DAG Provability & Arithmetical Soundness of `GL` and `CS₂` -/

/-! ### 1.1 Unbounded DAG Provability Predicates (`dagBoxPA`, `dagBoxISigma1`) -/

/-- `1`-variable existential DAG provability semisentence `∃ a, boxSemiOf r (a, #0)` for
rank-bounded `𝗜𝚺₁` (`r = true`) or full `𝗣𝗔` (`r = false`). -/
def dagBoxSemi (r : Bool) : ArithmeticSemisentence 1 :=
  ∃¹ (boxSemiOf r)

/-- Unbounded DAG provability sentence `∃ a, boxSemiOf r (a, bnum (sentCode σ))`. -/
def dagBoxOf (r : Bool) (σ : ArithmeticSentence) : ArithmeticSentence :=
  Semiformula.subst (dagBoxSemi r) ![bnum (sentCode σ)]

/-- Unbounded DAG provability predicate for first-order Peano Arithmetic `𝗣𝗔`. -/
abbrev dagBoxPA (σ : ArithmeticSentence) : ArithmeticSentence :=
  dagBoxOf false σ

/-- Unbounded DAG provability predicate for rank-bounded `𝗜𝚺₁`. -/
abbrev dagBoxISigma1 (σ : ArithmeticSentence) : ArithmeticSentence :=
  dagBoxOf true σ

theorem dagBoxOf_eq_exs (r : Bool) (σ : ArithmeticSentence) :
    dagBoxOf r σ = ∃¹ (Semiformula.subst (boxSemiOf r) ![#0, bnumAt 1 (sentCode σ)]) := by
  simp only [dagBoxOf, dagBoxSemi, Semiformula.subst, Rewriting.app_exs]
  congr 1
  have hrew : (Rew.subst ![bnum (sentCode σ)]).q =
      Rew.subst ![#0, bnumAt 1 (sentCode σ)] := by
    ext x
    · cases x using Fin.cases with
      | zero => simp [Rew.q]
      | succ i =>
        fin_cases i
        simp [Rew.q, bnum, bnumAt, rew_bnumAux]
    · exact Empty.elim x
  rw [hrew]

theorem dagBoxPA_eq_exs (σ : ArithmeticSentence) :
    dagBoxPA σ = ∃¹ (Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode σ)]) :=
  dagBoxOf_eq_exs false σ

theorem dagBoxISigma1_eq_exs (σ : ArithmeticSentence) :
    dagBoxISigma1 σ = ∃¹ (Semiformula.subst boxISigma1Semi ![#0, bnumAt 1 (sentCode σ)]) :=
  dagBoxOf_eq_exs true σ

/-! #### Quantifier-Rank Bounds (`LowRank`, `bpRank ≤ 2` Independently of `σ`) -/

theorem bpRanks_boxSemiOf (r : Bool) :
    sigRank (boxSemiOf r) ≤ 1 ∧ piRank (boxSemiOf r) ≤ 2 := by
  cases r
  · exact bpRanks_boxPASemi
  · exact bpRanks_boxISigma1Semi

theorem bpRanks_dagBoxSemi (r : Bool) :
    sigRank (dagBoxSemi r) ≤ 1 ∧ piRank (dagBoxSemi r) ≤ 2 := by
  have hb := bpRanks_boxSemiOf r
  have hs : (bpRanks (boxSemiOf r)).1 ≤ 1 := hb.1
  simp only [dagBoxSemi, sigRank, piRank, bpRanks]
  split_ifs <;> omega

theorem lowRank_dagBoxSemi (r : Bool) : LowRank (dagBoxSemi r) :=
  ⟨(bpRanks_dagBoxSemi r).1.trans (by omega), (bpRanks_dagBoxSemi r).2⟩

theorem bpRanks_dagBoxOf (r : Bool) (σ : ArithmeticSentence) :
    sigRank (dagBoxOf r σ) ≤ 1 ∧ piRank (dagBoxOf r σ) ≤ 2 := by
  have h := bpRanks_dagBoxSemi r
  show (bpRanks (Rew.subst ![bnum (sentCode σ)] ▹ dagBoxSemi r)).1 ≤ 1 ∧
    (bpRanks (Rew.subst ![bnum (sentCode σ)] ▹ dagBoxSemi r)).2 ≤ 2
  rw [bpRanks_rew]
  exact h

theorem bpRank_dagBoxOf (r : Bool) (σ : ArithmeticSentence) :
    bpRank (dagBoxOf r σ) ≤ 2 := by
  have h := bpRanks_dagBoxOf r σ
  simp only [bpRank]
  omega

theorem bpRank_dagBoxPA (σ : ArithmeticSentence) : bpRank (dagBoxPA σ) ≤ 2 :=
  bpRank_dagBoxOf false σ

theorem bpRank_dagBoxISigma1 (σ : ArithmeticSentence) : bpRank (dagBoxISigma1 σ) ≤ 2 :=
  bpRank_dagBoxOf true σ

/-! #### Model Evaluation & Standard-Model Adequacy on `ℕ↓[ℒₒᵣ]` -/

private lemma models_bot_iff {V : Type*} [ORingStructure V] :
    (V↓[ℒₒᵣ] ⊧ (⊥ : ArithmeticSentence)) ↔ False := by
  simp [Semantics.Models, Semiformula.Realize]

private lemma models_imp_iff {V : Type*} [ORingStructure V] (φ ψ : ArithmeticSentence) :
    (V↓[ℒₒᵣ] ⊧ φ 🡒 ψ) ↔ (V↓[ℒₒᵣ] ⊧ φ → V↓[ℒₒᵣ] ⊧ ψ) := by
  simp [Semantics.Models, Semiformula.Realize]

private lemma models_neg_iff {V : Type*} [ORingStructure V] (φ : ArithmeticSentence) :
    (V↓[ℒₒᵣ] ⊧ ∼φ) ↔ ¬ (V↓[ℒₒᵣ] ⊧ φ) := by
  simp [Semantics.Models, Semiformula.Realize]

private lemma models_and_iff {V : Type*} [ORingStructure V] (φ ψ : ArithmeticSentence) :
    (V↓[ℒₒᵣ] ⊧ φ ⋏ ψ) ↔ (V↓[ℒₒᵣ] ⊧ φ ∧ V↓[ℒₒᵣ] ⊧ ψ) := by
  simp [Semantics.Models, Semiformula.Realize]

private lemma models_or_iff {V : Type*} [ORingStructure V] (φ ψ : ArithmeticSentence) :
    (V↓[ℒₒᵣ] ⊧ φ ⋎ ψ) ↔ (V↓[ℒₒᵣ] ⊧ φ ∨ V↓[ℒₒᵣ] ⊧ ψ) := by
  simp [Semantics.Models, Semiformula.Realize]

private lemma evalb_exs_iff {V : Type*} [ORingStructure V] {n : ℕ}
    (e : Fin n → V) (φ : ArithmeticSemisentence (n + 1)) :
    V ⊧/e (∃¹ φ) ↔ ∃ a : V, V ⊧/(a :> e) φ := by
  simp [Semiformula.Evalb]

private lemma evalb_all_iff {V : Type*} [ORingStructure V] {n : ℕ}
    (e : Fin n → V) (φ : ArithmeticSemisentence (n + 1)) :
    V ⊧/e (∀¹ φ) ↔ ∀ a : V, V ⊧/(a :> e) φ := by
  simp [Semiformula.Evalb]

private lemma evalb_and_iff {V : Type*} [ORingStructure V] {n : ℕ}
    (e : Fin n → V) (φ ψ : ArithmeticSemisentence n) :
    V ⊧/e (φ ⋏ ψ) ↔ (V ⊧/e φ ∧ V ⊧/e ψ) := by
  simp [Semiformula.Evalb]

private lemma evalb_or_iff {V : Type*} [ORingStructure V] {n : ℕ}
    (e : Fin n → V) (φ ψ : ArithmeticSemisentence n) :
    V ⊧/e (φ ⋎ ψ) ↔ (V ⊧/e φ ∨ V ⊧/e ψ) := by
  simp [Semiformula.Evalb]

private lemma evalb_neg_iff {V : Type*} [ORingStructure V] {n : ℕ}
    (e : Fin n → V) (φ : ArithmeticSemisentence n) :
    V ⊧/e (∼φ) ↔ ¬ V ⊧/e φ := by
  simp [Semiformula.Evalb]

theorem boxSemiOf_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (r : Bool) (a x : V) :
    V ⊧/![a, x] (boxSemiOf r) ↔ BoxCoreV r a x := by
  cases r
  · exact boxPASemi_eval a x
  · exact boxISigma1Semi_eval a x

theorem dagBoxSemi_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (r : Bool) (x : V) :
    V ⊧/![x] (dagBoxSemi r) ↔ ∃ a : V, BoxCoreV r a x := by
  rw [dagBoxSemi, evalb_exs_iff]
  refine exists_congr fun a => ?_
  have hv : (a :> ![x]) = ![a, x] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  exact boxSemiOf_eval r a x

theorem models_dagBoxOf_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (r : Bool) (σ : ArithmeticSentence) :
    V↓[ℒₒᵣ] ⊧ dagBoxOf r σ ↔ ∃ a : V, BoxCoreV r a ((sentCode σ : ℕ) : V) := by
  change V ⊧/![] (Semiformula.subst (dagBoxSemi r) ![bnum (sentCode σ)]) ↔ _
  simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
  have hv : (Semiterm.val (![] : Fin 0 → V) Empty.elim ∘ ![bnum (sentCode σ)]) =
      ![((sentCode σ : ℕ) : V)] := by
    funext i; fin_cases i
    simp [bnum, bnumAux_val]
  rw [hv]
  exact dagBoxSemi_eval r ((sentCode σ : ℕ) : V)

theorem models_dagBoxPA_iff_exists_boxPA (σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ dagBoxPA σ ↔ ∃ k : ℕ, ℕ↓[ℒₒᵣ] ⊧ boxPA k σ := by
  rw [models_dagBoxOf_iff]
  refine exists_congr fun k => ?_
  rw [models_boxPA_iff]
  simpa [Arithmetic.natCast_nat, searchOf] using boxCoreV_nat_iff false k σ

/-- Exact equivalence between `ℕ↓[ℒₒᵣ] ⊧ dagBoxPA σ` and computable `proofSearchPA`. -/
theorem models_dagBoxPA_iff_search (σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ dagBoxPA σ ↔ ∃ k : ℕ, proofSearchPA k σ = true := by
  rw [models_dagBoxPA_iff_exists_boxPA]
  exact exists_congr fun k => models_boxPA_iff k σ

/-- **Standard-Model Adequacy of `dagBoxPA`:** `ℕ↓[ℒₒᵣ] ⊧ dagBoxPA σ` iff `𝗣𝗔 ⊢ σ`. -/
theorem models_dagBoxPA_iff_provable (σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ dagBoxPA σ ↔ (𝗣𝗔 ⊢ σ) :=
  (models_dagBoxPA_iff_search σ).trans (proofSearchPA_iff_provable σ)

theorem models_dagBoxISigma1_iff_search (σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ dagBoxISigma1 σ ↔ ∃ k : ℕ, proofSearchISigma1 k σ = true := by
  rw [models_dagBoxOf_iff]
  refine exists_congr fun k => ?_
  simpa [Arithmetic.natCast_nat, searchOf] using boxCoreV_nat_iff true k σ

theorem models_dagBoxISigma1_iff_provable {σ : ArithmeticSentence} (hr : bpRank σ ≤ 8) :
    ℕ↓[ℒₒᵣ] ⊧ dagBoxISigma1 σ ↔ (𝗜𝚺₁ ⊢ σ) :=
  (models_dagBoxISigma1_iff_search σ).trans
    ⟨fun ⟨_, hk⟩ => proofSearchISigma1_sound hk, isigma1_complete_dag hr⟩

/-- `𝗣𝗔` is consistent in the standard model `ℕ↓[ℒₒᵣ]`. -/
theorem models_not_dagBoxPA_bot : ℕ↓[ℒₒᵣ] ⊧ ∼ dagBoxPA ⊥ := by
  simp only [Semantics.Models, LogicalConnective.HomClass.map_neg]
  change ¬ (ℕ↓[ℒₒᵣ] ⊧ dagBoxPA ⊥)
  rw [models_dagBoxPA_iff_search]
  rintro ⟨k, hk⟩
  have h := proofSearchPA_sound_nat hk
  simp at h

/-- Rank-bounded `𝗜𝚺₁` is consistent in the standard model `ℕ↓[ℒₒᵣ]`. -/
theorem models_not_dagBoxISigma1_bot : ℕ↓[ℒₒᵣ] ⊧ ∼ dagBoxISigma1 ⊥ := by
  simp only [Semantics.Models, LogicalConnective.HomClass.map_neg]
  change ¬ (ℕ↓[ℒₒᵣ] ⊧ dagBoxISigma1 ⊥)
  rw [models_dagBoxISigma1_iff_search]
  rintro ⟨k, hk⟩
  have h := proofSearchISigma1_sound_nat hk
  simp at h

/-! #### Propositional & Subtheory Helpers in `𝗜𝚺₁` and `𝗣𝗔` -/

private theorem pa_of_isigma1 {σ : ArithmeticSentence} (h : 𝗜𝚺₁ ⊢ σ) : 𝗣𝗔 ⊢ σ :=
  Entailment.WeakerThan.pbl h

private theorem isigma1_mp {φ ψ : ArithmeticSentence}
    (h1 : 𝗜𝚺₁ ⊢ φ 🡒 ψ) (h2 : 𝗜𝚺₁ ⊢ φ) : 𝗜𝚺₁ ⊢ ψ :=
  Arithmetic.complete.{0} 𝗜𝚺₁ ψ fun V _ _ => by
    have m1 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance h1
    have m2 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance h2
    rw [models_imp_iff] at m1
    exact m1 m2

private theorem pa_mp {φ ψ : ArithmeticSentence}
    (h1 : 𝗣𝗔 ⊢ φ 🡒 ψ) (h2 : 𝗣𝗔 ⊢ φ) : 𝗣𝗔 ⊢ ψ :=
  Arithmetic.complete.{0} 𝗣𝗔 ψ fun V _ _ => by
    have m1 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h1
    have m2 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h2
    rw [models_imp_iff] at m1
    exact m1 m2

private theorem isigma1_comp {α β γ : ArithmeticSentence}
    (h1 : 𝗜𝚺₁ ⊢ α 🡒 β) (h2 : 𝗜𝚺₁ ⊢ β 🡒 γ) : 𝗜𝚺₁ ⊢ α 🡒 γ :=
  Arithmetic.complete.{0} 𝗜𝚺₁ (α 🡒 γ) fun V _ _ => by
    have m1 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance h1
    have m2 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance h2
    rw [models_imp_iff] at m1 m2 ⊢
    exact fun ha => m2 (m1 ha)

/-! #### Hilbert–Bernays–Löb Conditions `D1`, `D2`, `D3`, Subtheory Inclusion, & `Con(𝗜𝚺₁)` -/

/-- **HBL `D1` for `dagBoxPA` (Strengthened to `𝗜𝚺₁`):** every theorem of `𝗣𝗔` (of arbitrary
quantifier rank) is `𝗜𝚺₁`-provably `dagBoxPA`-provable. -/
theorem dagBoxPA_nec_isigma1 {σ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ σ) :
    𝗜𝚺₁ ⊢ dagBoxPA σ := by
  obtain ⟨k, hk⟩ := pa_complete_dag h
  obtain ⟨P, _, hchk⟩ := (proofSearchPA_iff_exists k σ).mp hk
  refine Arithmetic.complete.{0} 𝗜𝚺₁ (dagBoxPA σ) fun V _ _ => ?_
  rw [models_dagBoxOf_iff]
  exact ⟨(dagProofLen P : V), lift_std_proof P σ hchk⟩

/-- **HBL `D1` for `dagBoxPA` in `𝗣𝗔`.** -/
theorem dagBoxPA_nec {σ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ σ) : 𝗣𝗔 ⊢ dagBoxPA σ :=
  pa_of_isigma1 (dagBoxPA_nec_isigma1 h)

/-- **HBL `D1` for `dagBoxISigma1`:** every `𝗜𝚺₁`-provable sentence of `bpRank ≤ 8` is
`𝗜𝚺₁`-provably `dagBoxISigma1`-provable. -/
theorem dagBoxISigma1_nec_isigma1 {σ : ArithmeticSentence}
    (hr : bpRank σ ≤ 8) (h : 𝗜𝚺₁ ⊢ σ) : 𝗜𝚺₁ ⊢ dagBoxISigma1 σ := by
  obtain ⟨k, hk⟩ := boxCoreV_of_provable hr h
  refine Arithmetic.complete.{0} 𝗜𝚺₁ (dagBoxISigma1 σ) fun V _ _ => ?_
  rw [models_dagBoxOf_iff]
  exact ⟨(k : V), hk⟩

theorem dagBoxISigma1_nec {σ : ArithmeticSentence}
    (hr : bpRank σ ≤ 8) (h : 𝗜𝚺₁ ⊢ σ) : 𝗣𝗔 ⊢ dagBoxISigma1 σ :=
  pa_of_isigma1 (dagBoxISigma1_nec_isigma1 hr h)

private lemma sentCode_imp_cast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (σ τ : ArithmeticSentence) :
    ((sentCode (σ 🡒 τ) : ℕ) : V) = codeImpV (sentCode σ : V) (sentCode τ : V) := by
  rw [← substBnumVecV_closed (V := V) (σ 🡒 τ), substBnumVecV_imp,
    substBnumVecV_closed, substBnumVecV_closed]

/-- **HBL `D2` (Modal Distribution `K`) for `dagBoxOf r` in `𝗜𝚺₁`:** holds for all sentences
`σ, τ` of arbitrary quantifier rank, for both `r = false` (`𝗣𝗔`) and `r = true` (`𝗜𝚺₁`). -/
theorem dagBoxOf_dist_isigma1 (r : Bool) (σ τ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ dagBoxOf r (σ 🡒 τ) 🡒 dagBoxOf r σ 🡒 dagBoxOf r τ := by
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  rw [models_imp_iff, models_imp_iff, models_dagBoxOf_iff, models_dagBoxOf_iff,
    models_dagBoxOf_iff]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rw [sentCode_imp_cast] at ha
  exact ⟨a + b + 1, boxCoreV_dist ha hb⟩

theorem dagBoxPA_dist (σ τ : ArithmeticSentence) :
    𝗣𝗔 ⊢ dagBoxPA (σ 🡒 τ) 🡒 dagBoxPA σ 🡒 dagBoxPA τ :=
  pa_of_isigma1 (dagBoxOf_dist_isigma1 false σ τ)

theorem dagBoxISigma1_dist (σ τ : ArithmeticSentence) :
    𝗣𝗔 ⊢ dagBoxISigma1 (σ 🡒 τ) 🡒 dagBoxISigma1 σ 🡒 dagBoxISigma1 τ :=
  pa_of_isigma1 (dagBoxOf_dist_isigma1 true σ τ)

private lemma termIs_bnumAux {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {n : ℕ} (e : Fin n → V) : ∀ k : ℕ, TermIs (bnumAux k : ArithTerm n) e (k : V) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      simp [TermIs, bnumAux, chunksOfTerm, evalChunksPairV, TOK_ZERO]
    | 1 =>
      simp [TermIs, bnumAux, chunksOfTerm, evalChunksPairV, TOK_ONE]
    | m + 2 =>
      let q := (m + 2) / 2
      have hq_lt : q < m + 2 := Nat.div_lt_self (by omega) (by decide)
      have hq_pos : (0 : V) < (q : V) := by
        have h1 : 1 ≤ q := by omega
        exact lt_of_lt_of_le one_pos (by exact_mod_cast h1)
      have ihq : TermIs (bnumAux q : ArithTerm n) e (q : V) := ih q hq_lt
      rw [bnumAux]
      by_cases hmod : (m + 2) % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hcast : ((m + 2 : ℕ) : V) = 2 * (q : V) := by
          have hn : m + 2 = 2 * q := by omega
          exact_mod_cast hn
        rw [hcast]
        exact TermIs.dbl ihq hq_pos
      · simp only [hmod, ↓reduceIte]
        have hcast : ((m + 2 : ℕ) : V) = 2 * (q : V) + 1 := by
          have hn : m + 2 = 2 * q + 1 := by omega
          exact_mod_cast hn
        rw [hcast]
        exact TermIs.odd ihq hq_pos

/-- **HBL `D3` (Positive Introspection `4`) for `dagBoxOf r` in `𝗜𝚺₁`:** holds for all sentences
`σ` of arbitrary quantifier rank, for both `r = false` (`𝗣𝗔`) and `r = true` (`𝗜𝚺₁`). -/
theorem dagBoxOf_four_isigma1 (r : Bool) (σ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ dagBoxOf r σ 🡒 dagBoxOf r (dagBoxOf r σ) := by
  obtain ⟨C, d, hnec⟩ := boxCoreV_inner_nec.{0} r
  let exIntroForm : ArithmeticSemisentence 2 :=
    boxSemiOf r 🡒 Semiformula.subst (dagBoxSemi r) ![(#1 : ArithTerm 2)]
  have hex_lr : LowRank exIntroForm :=
    (lowRank_boxSemiOf r).imp ((lowRank_dagBoxSemi r).subst _)
  obtain ⟨c_ex, h_ex⟩ := inst_box exIntroForm
    (hex_lr.1.trans (by omega)) (hex_lr.2.trans (by omega)) (fun V _ _ e => by
      dsimp only [exIntroForm]
      rw [eval_imp]
      intro hbox
      have he2 : ![e 0, e 1] = e := by funext i; fin_cases i <;> rfl
      have hcore : BoxCoreV r (e 0) (e 1) := (boxSemiOf_eval r (e 0) (e 1)).mp (he2.symm ▸ hbox)
      simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
      have hv : (Semiterm.val e Empty.elim ∘ ![(#1 : ArithTerm 2)]) = ![e 1] := by
        funext i; fin_cases i; rfl
      rw [hv]
      exact (dagBoxSemi_eval r (e 1)).mpr ⟨e 0, hcore⟩)
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  rw [models_imp_iff, models_dagBoxOf_iff, models_dagBoxOf_iff]
  rintro ⟨a, ha⟩
  have h1 : BoxCoreV r ((C : V) * (a + 1) ^ d) (codeBoxV r a (sentCode σ : V)) :=
    hnec a (sentCode σ : V) ha
  have hex_a_raw := h_ex (V := V) ![a, (sentCode σ : V)]
  have hex_a : BoxCoreV r ((c_ex : V) * ((∑ i, ‖(![a, (sentCode σ : V)] : Fin 2 → V) i‖) + 1))
      (codeImpV (codeBoxV r a (sentCode σ : V)) (sentCode (dagBoxOf r σ) : V)) := by
    have hsub : substBnumVecV exIntroForm ![a, (sentCode σ : V)] =
        codeImpV (codeBoxV r a (sentCode σ : V)) (sentCode (dagBoxOf r σ) : V) := by
      simp only [exIntroForm, substBnumVecV_imp, ← codeBoxV_eq_substVec]
      congr 1
      have h1' : substBnumVecV (dagBoxSemi r) ![(sentCode σ : V)] =
          (sentCode (dagBoxOf r σ) : V) := by
        rw [← substBnumVecV_closed (V := V) (dagBoxOf r σ), dagBoxOf]
        exact (subst_termIs (dagBoxSemi r)
          (termIs_cons (termIs_bnumAux ![] (sentCode σ)) termIs_nil)).symm
      rw [← h1']
      exact subst_termIs (dagBoxSemi r) (termIs_cons (TermIs.bvar _ 1) termIs_nil)
    rw [← hsub]
    cases r
    · exact boxCoreV_embed hex_a_raw
    · exact hex_a_raw
  exact ⟨_, boxCoreV_dist hex_a h1⟩

theorem dagBoxPA_four (σ : ArithmeticSentence) :
    𝗣𝗔 ⊢ dagBoxPA σ 🡒 dagBoxPA (dagBoxPA σ) :=
  pa_of_isigma1 (dagBoxOf_four_isigma1 false σ)

theorem dagBoxISigma1_four (σ : ArithmeticSentence) :
    𝗣𝗔 ⊢ dagBoxISigma1 σ 🡒 dagBoxISigma1 (dagBoxISigma1 σ) :=
  pa_of_isigma1 (dagBoxOf_four_isigma1 true σ)

-- Seal `dagBoxSemi` and `dagBoxOf` so no tactic or unifier ever evaluates `sentCode (dagBoxPA ⊥)`!
attribute [irreducible] dagBoxSemi dagBoxOf

/-- **Subtheory Inclusion (`dagBoxISigma1 σ 🡒 dagBoxPA σ`) in `𝗜𝚺₁` and `𝗣𝗔`.** -/
theorem dagBoxISigma1_imp_dagBoxPA_isigma1 (σ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ dagBoxISigma1 σ 🡒 dagBoxPA σ := by
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  rw [models_imp_iff, models_dagBoxOf_iff, models_dagBoxOf_iff]
  rintro ⟨a, ha⟩
  exact ⟨a, boxCoreV_embed ha⟩

theorem dagBoxISigma1_imp_dagBoxPA (σ : ArithmeticSentence) :
    𝗣𝗔 ⊢ dagBoxISigma1 σ 🡒 dagBoxPA σ :=
  pa_of_isigma1 (dagBoxISigma1_imp_dagBoxPA_isigma1 σ)

/-- **`𝗣𝗔` Proves the Unbounded Consistency of `𝗜𝚺₁` (`∼ dagBoxISigma1 ⊥`):**
welds `ConISigma1.not_boxCoreV_isigma1_bot` and `pa_proves_forall_not_boxISigma1_bot` directly
to `dagBoxISigma1`. -/
theorem pa_proves_not_dagBoxISigma1_bot : 𝗣𝗔 ⊢ ∼ dagBoxISigma1 ⊥ := by
  refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have hcon := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance
    pa_proves_forall_not_boxISigma1_bot
  simp only [Semantics.Models, Semiformula.eval_all, conISigma1Body,
    LogicalConnective.HomClass.map_neg, Semiformula.subst, Semiformula.eval_substs] at hcon
  rw [models_neg_iff, models_dagBoxOf_iff]
  rintro ⟨a, ha⟩
  have hv : Semiterm.val ![a] Empty.elim ∘ ![#0, bnumAt 1 (sentCode ⊥)] =
      ![a, (sentCode ⊥ : V)] := by
    funext i; fin_cases i
    · simp
    · simp [bnumAt, bnumAux_val]
  have hna : ¬ V ⊧/(Semiterm.val ![a] Empty.elim ∘ ![#0, bnumAt 1 (sentCode ⊥)]) boxISigma1Semi :=
    hcon a
  rw [hv] at hna
  exact hna ((boxISigma1Semi_eval a (sentCode ⊥ : V)).mpr ha)

/-- Exact logical equivalence in `𝗣𝗔` (in fact `𝗜𝚺₁`) between `∼ dagBoxISigma1 ⊥` and
`∀¹ conISigma1Body` from `ConISigma1.lean`. -/
theorem isigma1_not_dagBoxISigma1_bot_iff_conISigma1Body :
    𝗜𝚺₁ ⊢ (∼ dagBoxISigma1 ⊥ 🡒 ∀¹ conISigma1Body) ⋏ (∀¹ conISigma1Body 🡒 ∼ dagBoxISigma1 ⊥) := by
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  have hall : V↓[ℒₒᵣ] ⊧ ∀¹ conISigma1Body ↔ ∀ a : V, ¬ BoxCoreV true a (sentCode ⊥ : V) := by
    change V ⊧/![] (∀¹ conISigma1Body) ↔ _
    rw [evalb_all_iff]
    refine forall_congr' fun a => ?_
    have hv : Semiterm.val ![a] Empty.elim ∘ ![#0, bnumAt 1 (sentCode ⊥)] =
        ![a, (sentCode ⊥ : V)] := by
      funext i; fin_cases i
      · simp
      · simp [bnumAt, bnumAux_val]
    have hneg : V ⊧/![a] conISigma1Body ↔
        ¬ V ⊧/(Semiterm.val ![a] Empty.elim ∘ ![#0, bnumAt 1 (sentCode ⊥)]) boxISigma1Semi := by
      simp [conISigma1Body, Semiformula.Evalb, Semiformula.subst]
    have ha1 : (a :> (![] : Fin 0 → V)) = ![a] := by funext i; fin_cases i; rfl
    rw [ha1, hneg, hv, boxISigma1Semi_eval]
  rw [models_and_iff, models_imp_iff, models_imp_iff, models_neg_iff, models_dagBoxOf_iff, hall]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h ⟨a, ha⟩ => h a ha⟩

theorem pa_proves_dagBoxISigma1_bot_imp_bot : 𝗣𝗔 ⊢ dagBoxISigma1 ⊥ 🡒 ⊥ :=
  Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => by
    have h := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance
      pa_proves_not_dagBoxISigma1_bot
    rw [models_neg_iff] at h
    rw [models_imp_iff, models_bot_iff]
    exact h

/-- **`CS₂` Cross-Consistency Axiom in `𝗜𝚺₁` and `𝗣𝗔` (`□₁(∼□₀⊥)`):**
applying `dagBoxPA_nec_isigma1` to `pa_proves_dagBoxISigma1_bot_imp_bot` yields
`𝗜𝚺₁ ⊢ dagBoxPA (dagBoxISigma1 ⊥ 🡒 ⊥)` and `𝗣𝗔 ⊢ dagBoxPA (dagBoxISigma1 ⊥ 🡒 ⊥)`. -/
theorem isigma1_proves_dagBoxPA_con_isigma1 :
    𝗜𝚺₁ ⊢ dagBoxPA (dagBoxISigma1 ⊥ 🡒 ⊥) :=
  dagBoxPA_nec_isigma1 pa_proves_dagBoxISigma1_bot_imp_bot

theorem pa_proves_dagBoxPA_con_isigma1 :
    𝗣𝗔 ⊢ dagBoxPA (dagBoxISigma1 ⊥ 🡒 ⊥) :=
  pa_of_isigma1 isigma1_proves_dagBoxPA_con_isigma1

theorem pa_proves_dagBoxPA_neg_dagBoxISigma1_bot :
    𝗣𝗔 ⊢ dagBoxPA (∼ dagBoxISigma1 ⊥) :=
  dagBoxPA_nec pa_proves_not_dagBoxISigma1_bot

/-! #### Carnap/Payor Diagonalization & Formalized Löb's Theorem (`dagBoxPA_lob`, `dagBoxISigma1_lob`) -/

/-- Unbounded analogue of `BoundedPA.diagBody`: `ξ_∞(z, c)` asserts that `dagBoxOf r` holds of
the Gödel code `diagCodeV z c` of `(∀ z, z ≠ ȳ ∨ ξ(z)) 🡒 p`. -/
noncomputable def unboundedDiagBody (r : Bool) : ArithmeticSemisentence 2 :=
  ∀¹ (∀¹ (∀¹ (∀¹ (codeAt #4 #2 #3 🡒 adAt #4 #5 #1 🡒 eqAt #0 (diagTerm #2 #3 #1) 🡒
    Semiformula.subst (dagBoxSemi r) ![#0]))))

/-- `1`-variable template `ξ(z) := unboundedDiagBody r (z, bnum c)`. -/
noncomputable def unboundedDiagXi (r : Bool) (c : ℕ) : ArithmeticSemisentence 1 :=
  Semiformula.subst (unboundedDiagBody r) ![#0, bnumAt 1 c]

/-- Gödel token code `⌜ξ⌝` of `unboundedDiagXi r c`. -/
noncomputable def unboundedDiagY (r : Bool) (c : ℕ) : ℕ :=
  encodeTokens (toksOfForm (unboundedDiagXi r c))

/-- Explicit self-referential Payor/Löb sentence `χ := ∀ z, z ≠ ⌜ξ⌝ ∨ ξ(z)` satisfying
`𝗜𝚺₁ ⊢ χ ⟷ dagBoxOf r (χ 🡒 p)`. -/
noncomputable def unboundedDiagChi (r : Bool) (c : ℕ) : ArithmeticSentence :=
  ∀¹ (neqAt #0 (bnumAt 1 (unboundedDiagY r c)) ⋎ unboundedDiagXi r c)

private lemma ranks_unboundedDiagBody (r : Bool) :
    sigRank (unboundedDiagBody r) ≤ 3 ∧ piRank (unboundedDiagBody r) ≤ 2 := by
  have hM : LowRank (codeAt (#4 : ArithTerm 6) #2 #3 🡒 adAt (#4 : ArithTerm 6) #5 #1 🡒
      eqAt (#0 : ArithTerm 6) (diagTerm #2 #3 #1) 🡒 Semiformula.subst (dagBoxSemi r) ![#0]) :=
    (lowRank_codeAt _ _ _).imp ((lowRank_adAt _ _ _).imp
      ((lowRank_eqAt _ _).imp ((lowRank_dagBoxSemi r).subst _)))
  have h1 := bpRanks_all_le (k := 2) (by omega) hM.2
  have h2 := bpRanks_all_le (k := 2) (by omega) h1.2
  have h3 := bpRanks_all_le (k := 2) (by omega) h2.2
  exact bpRanks_all_le (k := 2) (by omega) h3.2

theorem bpRank_unboundedDiagChi_le (r : Bool) (c : ℕ) :
    bpRank (unboundedDiagChi r c) ≤ 3 := by
  have hb := ranks_unboundedDiagBody r
  have hxi : bpRanks (unboundedDiagXi r c) = bpRanks (unboundedDiagBody r) :=
    bpRanks_rew _ _
  have h0 : bpRanks (neqAt (#0 : ArithTerm 1) (bnumAt 1 (unboundedDiagY r c))) = (0, 0) := rfl
  have hall : sigRank (unboundedDiagChi r c) ≤ 3 ∧ piRank (unboundedDiagChi r c) ≤ 2 := by
    refine bpRanks_all_le (k := 2) (by omega) ?_
    simp only [piRank, bpRanks, h0, hxi]
    exact hb.2
  simp only [bpRank]
  omega

private lemma unboundedDiagBody_eval {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (r : Bool) (z c : V) :
    V ⊧/![z, c] (unboundedDiagBody r) ↔ ∃ b : V, BoxCoreV r b (diagCodeV z c) := by
  have key : V ⊧/![z, c] (unboundedDiagBody r) ↔ ∀ py cy v w : V,
      (cy = bnumCodeV z ∧ py = bnumPowV z) →
      v = base32DualV z + base32PowV z * c →
      w = ((14 : ℕ) : V) + ((32 : ℕ) : V) * ((diagK : V) + (diagP : V) * (cy + py * v)) →
      ∃ b : V, BoxCoreV r b w := by
    rw [unboundedDiagBody, evalb_all_iff]
    refine forall_congr' fun py => ?_
    rw [evalb_all_iff]
    refine forall_congr' fun cy => ?_
    rw [evalb_all_iff]
    refine forall_congr' fun v => ?_
    rw [evalb_all_iff]
    refine forall_congr' fun w => ?_
    let e6 : Fin 6 → V := ![w, v, cy, py, z, c]
    have he6 : (w :> v :> cy :> py :> ![z, c]) = e6 := by
      funext i; fin_cases i <;> rfl
    rw [he6, eval_imp, eval_imp, eval_imp,
      eval_codeAt e6 #4 #2 #3, eval_adAt e6 #4 #5 #1,
      SmallD0.eval_eq #0 (diagTerm #2 #3 #1) e6, diagTerm_valb]
    have hd_iff : V ⊧/e6 (Semiformula.subst (dagBoxSemi r) ![#0]) ↔ ∃ b : V, BoxCoreV r b w := by
      simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
      have hv : (Semiterm.val e6 Empty.elim ∘ ![(#0 : ArithTerm 6)]) = ![w] := by
        funext i; fin_cases i; rfl
      rw [hv]
      exact dagBoxSemi_eval r w
    rw [hd_iff]
    rfl
  rw [key]
  constructor
  · intro h
    exact h _ _ _ _ ⟨rfl, rfl⟩ rfl rfl
  · rintro h _ _ _ _ ⟨rfl, rfl⟩ rfl rfl
    exact h

-- Seal `unboundedDiagBody` immediately so `toksOfForm` never unfolds `codeAt` / `adAt` / `dagBoxSemi`!
attribute [irreducible] unboundedDiagBody

private lemma toksOfForm_unboundedDiagChi (r : Bool) (c : ℕ) :
    toksOfForm (unboundedDiagChi r c) =
      diagPre ++ (toksOfTerm (bnum (unboundedDiagY r c)) ++ toksOfForm (unboundedDiagXi r c)) := by
  simp only [unboundedDiagChi, neqAt, SmallD0.toForm, toksOfForm,
    Matrix.cons_val_zero, Matrix.cons_val_one, toksOfTerm, toksOfBvar,
    diagPre, bnum, bnumAt, toksOfTerm_bnumAux, List.cons_append, List.nil_append]

private lemma sentCode_unboundedDiag (r : Bool) (p : ArithmeticSentence) :
    sentCode (unboundedDiagChi r (sentCode p) 🡒 p) =
      14 + 32 * (diagK + diagP * (bnumCodeN (unboundedDiagY r (sentCode p)) +
        bnumPowN (unboundedDiagY r (sentCode p)) *
          adVal (toksOfForm (unboundedDiagXi r (sentCode p))) (sentCode p))) := by
  rw [sentCode_imp, toksOfForm_unboundedDiagChi, adVal_append, adVal_append, adVal_eq diagPre,
    adVal_eq (toksOfTerm _), map_flipTok_toksOfTerm]
  rfl

private lemma diagCodeV_unbounded_natCast {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (r : Bool) (p : ArithmeticSentence) :
    diagCodeV (unboundedDiagY r (sentCode p) : V) (sentCode p : V) =
      (sentCode (unboundedDiagChi r (sentCode p) 🡒 p) : V) := by
  let y : ℕ := unboundedDiagY r (sentCode p)
  let xi := unboundedDiagXi r (sentCode p)
  obtain ⟨_, hcode_search⟩ := isigma1_bnumCode
  have hcode_mod := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance
    (proofSearchISigma1_sound (hcode_search y))
  have hcode_ev := (eval_codeAt (V := V) ![] (bnum y) (bnum (bnumCodeN y)) (bnum (bnumPowN y))).mp
    (by simpa [Semantics.Models, Semiformula.Evalb] using hcode_mod)
  simp only [bnum, bnumAux_val] at hcode_ev
  obtain ⟨cb, cs, had_tokens⟩ := isigma1_appendDual_tokens
  have had_search := had_tokens (toksOfForm xi) (fun t ht => toksOfForm_mem xi ht) (sentCode p)
    (Nat.log2 (encodeTokens (toksOfForm xi)) + Nat.log2 (sentCode p) +
      Nat.log2 (adVal (toksOfForm xi) (sentCode p)))
    (sentCode_pos p) le_rfl
  have had_mod := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance
    (proofSearchISigma1_sound had_search)
  have hy_eq : encodeTokens (toksOfForm xi) = y := rfl
  rw [hy_eq] at had_mod
  have had_ev := (eval_adAt (V := V) ![] (bnum y) (bnum (sentCode p))
    (bnum (adVal (toksOfForm xi) (sentCode p)))).mp
    (by simpa [Semantics.Models, Semiformula.Evalb] using had_mod)
  simp only [bnum, bnumAux_val] at had_ev
  rw [diagCodeV, ← hcode_ev.1, ← hcode_ev.2, ← had_ev, sentCode_unboundedDiag]
  dsimp only [y, xi]
  simp only [Nat.cast_add, Nat.cast_mul]

/-- **Unbounded Carnap/Payor Diagonalization in `𝗜𝚺₁` (`dagBoxOf_payor_diag_isigma1`):**
for *every* `r : Bool` and *every* `σ : ArithmeticSentence` (of arbitrary quantifier rank),
`χ := unboundedDiagChi r (sentCode σ)` has `bpRank χ ≤ 3` and satisfies
`𝗜𝚺₁ ⊢ χ 🡒 dagBoxOf r (χ 🡒 σ)` and `𝗜𝚺₁ ⊢ dagBoxOf r (χ 🡒 σ) 🡒 χ`. -/
theorem dagBoxOf_payor_diag_isigma1 (r : Bool) (σ : ArithmeticSentence) :
    let χ := unboundedDiagChi r (sentCode σ)
    bpRank χ ≤ 3 ∧
    (𝗜𝚺₁ ⊢ χ 🡒 dagBoxOf r (χ 🡒 σ)) ∧
    (𝗜𝚺₁ ⊢ dagBoxOf r (χ 🡒 σ) 🡒 χ) := by
  dsimp only
  have hiff : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      V↓[ℒₒᵣ] ⊧ unboundedDiagChi r (sentCode σ) ↔
        V↓[ℒₒᵣ] ⊧ dagBoxOf r (unboundedDiagChi r (sentCode σ) 🡒 σ) := by
    intro V _ _
    rw [models_dagBoxOf_iff]
    change V ⊧/![] (unboundedDiagChi r (sentCode σ)) ↔ _
    rw [unboundedDiagChi, evalb_all_iff]
    have hneq : ∀ z : V, V ⊧/![z] (neqAt #0 (bnumAt 1 (unboundedDiagY r (sentCode σ)))) ↔
        z ≠ (unboundedDiagY r (sentCode σ) : V) := by
      intro z
      rw [SmallD0.eval_neq #0 (bnumAt 1 (unboundedDiagY r (sentCode σ))) ![z]]
      simp [Semiterm.valb, bnumAt, bnumAux_val]
    have hxi : ∀ z : V, V ⊧/![z] (unboundedDiagXi r (sentCode σ)) ↔
        ∃ b : V, BoxCoreV r b (diagCodeV z (sentCode σ : V)) := by
      intro z
      simp only [unboundedDiagXi, Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
      have hv : (Semiterm.val ![z] Empty.elim ∘ ![#0, bnumAt 1 (sentCode σ)]) =
          ![z, (sentCode σ : V)] := by
        funext i; fin_cases i
        · simp
        · simp [bnumAt, bnumAux_val]
      rw [hv]
      exact unboundedDiagBody_eval r z (sentCode σ : V)
    have hbody : ∀ z : V,
        V ⊧/(z :> (![] : Fin 0 → V))
          (neqAt #0 (bnumAt 1 (unboundedDiagY r (sentCode σ))) ⋎ unboundedDiagXi r (sentCode σ)) ↔
        (z ≠ (unboundedDiagY r (sentCode σ) : V) ∨
          ∃ b : V, BoxCoreV r b (diagCodeV z (sentCode σ : V))) := by
      intro z
      have hz1 : (z :> (![] : Fin 0 → V)) = ![z] := by funext i; fin_cases i; rfl
      rw [hz1, evalb_or_iff, hneq z, hxi z]
    simp only [hbody]
    constructor
    · intro hall
      rcases hall (unboundedDiagY r (sentCode σ) : V) with hn | hx
      · exact absurd rfl hn
      · rwa [diagCodeV_unbounded_natCast r σ] at hx
    · intro hbox z
      by_cases hz : z = (unboundedDiagY r (sentCode σ) : V)
      · right
        subst hz
        rwa [diagCodeV_unbounded_natCast r σ]
      · exact Or.inl hz
  refine ⟨bpRank_unboundedDiagChi_le r (sentCode σ), ?_, ?_⟩
  · refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_imp_iff]
    exact (hiff V).mp
  · refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_imp_iff]
    exact (hiff V).mpr

-- Seal diagonalization definitions so later unifiers never evaluate formula token lists!
attribute [irreducible] unboundedDiagXi unboundedDiagY unboundedDiagChi

/-- Core Payor-absorption step: `𝗜𝚺₁ ⊢ dagBoxOf r (χ 🡒 σ) 🡒 dagBoxOf r σ` holds for ALL `r` and
ALL `σ` (with zero rank assumption on `σ`, because `σ` is quoted inside `dagBoxOf`). -/
private theorem dagBoxOf_absorb_diag_isigma1 (r : Bool) (σ : ArithmeticSentence) :
    let χ := unboundedDiagChi r (sentCode σ)
    𝗜𝚺₁ ⊢ dagBoxOf r (χ 🡒 σ) 🡒 dagBoxOf r σ := by
  dsimp only
  obtain ⟨hrχ, _, hbwd⟩ := dagBoxOf_payor_diag_isigma1 r σ
  have hr_bwd : bpRank (dagBoxOf r (unboundedDiagChi r (sentCode σ) 🡒 σ) 🡒
      unboundedDiagChi r (sentCode σ)) ≤ 8 := by
    rw [bpRank_imp]
    have h1 := bpRank_dagBoxOf r (unboundedDiagChi r (sentCode σ) 🡒 σ)
    omega
  have hnec_bwd : 𝗜𝚺₁ ⊢ dagBoxOf r (dagBoxOf r (unboundedDiagChi r (sentCode σ) 🡒 σ) 🡒
      unboundedDiagChi r (sentCode σ)) := by
    cases r
    · exact dagBoxPA_nec_isigma1 (pa_of_isigma1 hbwd)
    · exact dagBoxISigma1_nec_isigma1 hr_bwd hbwd
  have hdist1 := dagBoxOf_dist_isigma1 r
    (dagBoxOf r (unboundedDiagChi r (sentCode σ) 🡒 σ)) (unboundedDiagChi r (sentCode σ))
  have hstep1 : 𝗜𝚺₁ ⊢ dagBoxOf r (dagBoxOf r (unboundedDiagChi r (sentCode σ) 🡒 σ)) 🡒
      dagBoxOf r (unboundedDiagChi r (sentCode σ)) :=
    isigma1_mp hdist1 hnec_bwd
  have hfour := dagBoxOf_four_isigma1 r (unboundedDiagChi r (sentCode σ) 🡒 σ)
  have hbox_chi : 𝗜𝚺₁ ⊢ dagBoxOf r (unboundedDiagChi r (sentCode σ) 🡒 σ) 🡒
      dagBoxOf r (unboundedDiagChi r (sentCode σ)) :=
    isigma1_comp hfour hstep1
  have hdist2 := dagBoxOf_dist_isigma1 r (unboundedDiagChi r (sentCode σ)) σ
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  have m1 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hbox_chi
  have m2 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hdist2
  rw [models_imp_iff] at m1 ⊢
  rw [models_imp_iff, models_imp_iff] at m2
  exact fun h => m2 h (m1 h)

/-- **Formalized Löb's Theorem for `dagBoxPA` (Strengthened to `𝗜𝚺₁`):**
for *every* arithmetic sentence `σ` of arbitrary quantifier rank,
`𝗜𝚺₁ ⊢ dagBoxPA (dagBoxPA σ 🡒 σ) 🡒 dagBoxPA σ`. -/
theorem dagBoxPA_lob_isigma1 (σ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ dagBoxPA (dagBoxPA σ 🡒 σ) 🡒 dagBoxPA σ := by
  obtain ⟨_, hfwd, _⟩ := dagBoxOf_payor_diag_isigma1 false σ
  have habs := dagBoxOf_absorb_diag_isigma1 false σ
  have hstep : 𝗜𝚺₁ ⊢ (dagBoxPA σ 🡒 σ) 🡒 (unboundedDiagChi false (sentCode σ) 🡒 σ) := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have mf := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfwd
    have ma := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance habs
    rw [models_imp_iff] at mf ma
    rw [models_imp_iff, models_imp_iff, models_imp_iff]
    exact fun hlob hchi => hlob (ma (mf hchi))
  have hnec := dagBoxPA_nec_isigma1 (pa_of_isigma1 hstep)
  have hdist := dagBoxOf_dist_isigma1 false (dagBoxPA σ 🡒 σ)
    (unboundedDiagChi false (sentCode σ) 🡒 σ)
  exact isigma1_comp (isigma1_mp hdist hnec) habs

/-- **Formalized Löb's Theorem for `dagBoxPA` in `𝗣𝗔`.** -/
theorem dagBoxPA_lob (σ : ArithmeticSentence) :
    𝗣𝗔 ⊢ dagBoxPA (dagBoxPA σ 🡒 σ) 🡒 dagBoxPA σ :=
  pa_of_isigma1 (dagBoxPA_lob_isigma1 σ)

/-- **Admissible Löb's Rule for `𝗣𝗔` (`pa_lob_rule`):**
if `𝗣𝗔 ⊢ dagBoxPA σ 🡒 σ`, then `𝗣𝗔 ⊢ σ`. -/
theorem pa_lob_rule {σ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ dagBoxPA σ 🡒 σ) : 𝗣𝗔 ⊢ σ :=
  pa_mp h (pa_mp (dagBoxPA_lob σ) (dagBoxPA_nec h))

/-- **Formalized Löb's Theorem for `dagBoxISigma1` in `𝗜𝚺₁` (and `𝗣𝗔`)** on all sentences of
`bpRank ≤ 8`. -/
theorem dagBoxISigma1_lob_isigma1 {σ : ArithmeticSentence} (hr : bpRank σ ≤ 8) :
    𝗜𝚺₁ ⊢ dagBoxISigma1 (dagBoxISigma1 σ 🡒 σ) 🡒 dagBoxISigma1 σ := by
  obtain ⟨hrχ, hfwd, _⟩ := dagBoxOf_payor_diag_isigma1 true σ
  have habs := dagBoxOf_absorb_diag_isigma1 true σ
  have hstep : 𝗜𝚺₁ ⊢ (dagBoxISigma1 σ 🡒 σ) 🡒 (unboundedDiagChi true (sentCode σ) 🡒 σ) := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have mf := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfwd
    have ma := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance habs
    rw [models_imp_iff] at mf ma
    rw [models_imp_iff, models_imp_iff, models_imp_iff]
    exact fun hlob hchi => hlob (ma (mf hchi))
  have hr_step : bpRank ((dagBoxISigma1 σ 🡒 σ) 🡒
      (unboundedDiagChi true (sentCode σ) 🡒 σ)) ≤ 8 := by
    rw [bpRank_imp, bpRank_imp, bpRank_imp]
    have h1 := bpRank_dagBoxISigma1 σ
    omega
  have hnec := dagBoxISigma1_nec_isigma1 hr_step hstep
  have hdist := dagBoxOf_dist_isigma1 true (dagBoxISigma1 σ 🡒 σ)
    (unboundedDiagChi true (sentCode σ) 🡒 σ)
  exact isigma1_comp (isigma1_mp hdist hnec) habs

theorem dagBoxISigma1_lob {σ : ArithmeticSentence} (hr : bpRank σ ≤ 8) :
    𝗣𝗔 ⊢ dagBoxISigma1 (dagBoxISigma1 σ 🡒 σ) 🡒 dagBoxISigma1 σ :=
  pa_of_isigma1 (dagBoxISigma1_lob_isigma1 hr)

/-- **Gödel's Second Incompleteness Theorem for `𝗣𝗔` via `dagBoxPA` (`pa_not_provable_con_pa`):**
in sharp contrast to `pa_proves_not_dagBoxISigma1_bot` (`𝗣𝗔 ⊢ ∼ dagBoxISigma1 ⊥`), `𝗣𝗔` cannot
prove `∼ dagBoxPA ⊥` (nor `dagBoxPA (∼ dagBoxPA ⊥)`). -/
theorem pa_not_provable_con_pa :
    ¬ (𝗣𝗔 ⊢ ∼ dagBoxPA ⊥) ∧ ¬ (𝗣𝗔 ⊢ dagBoxPA (∼ dagBoxPA ⊥)) := by
  have hnot_box : ¬ (𝗣𝗔 ⊢ dagBoxPA (∼ dagBoxPA ⊥)) := by
    intro hbox
    have hneg_to_imp : 𝗣𝗔 ⊢ ∼ dagBoxPA ⊥ 🡒 (dagBoxPA ⊥ 🡒 ⊥) :=
      Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => by
        rw [models_imp_iff, models_neg_iff, models_imp_iff, models_bot_iff]
        exact id
    have hdist := pa_mp (dagBoxPA_dist (∼ dagBoxPA ⊥) (dagBoxPA ⊥ 🡒 ⊥))
      (dagBoxPA_nec hneg_to_imp)
    have hbox_imp : 𝗣𝗔 ⊢ dagBoxPA (dagBoxPA ⊥ 🡒 ⊥) := pa_mp hdist hbox
    have hbox_bot : 𝗣𝗔 ⊢ dagBoxPA ⊥ := pa_mp (dagBoxPA_lob ⊥) hbox_imp
    have hnat : ℕ↓[ℒₒᵣ] ⊧ dagBoxPA ⊥ :=
      models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hbox_bot
    exact (models_neg_iff (dagBoxPA ⊥)).mp models_not_dagBoxPA_bot hnat
  exact ⟨fun hcon => hnot_box (dagBoxPA_nec hcon), hnot_box⟩

/-! ### 1.2 Arithmetical Realization & Soundness of Unimodal `GL` in `𝗣𝗔` -/

/-- Parametric modal-to-arithmetic translator (`realizeModalWith`): interprets propositional
connectives in `ℒₒᵣ` and `□` via `boxOp`. Keeping `boxOp` parametric ensures kernel typechecking
never unfolds the 69-MB `boxPASemi` syntax tree during propositional/modal reductions. -/
def realizeModalWith {α : Type*} (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) : ModalForm α → ArithmeticSentence
  | .atom a => v a
  | .bot => ⊥
  | .imp p q => realizeModalWith boxOp v p 🡒 realizeModalWith boxOp v q
  | .box p => boxOp (realizeModalWith boxOp v p)

/-- **Arithmetical Realization of `ModalForm α` (`realizeGL`):**
interprets propositional connectives as `ℒₒᵣ` connectives and `□p` as `dagBoxPA (realizeGL v p)`. -/
abbrev realizeGL {α : Type*} (v : α → ArithmeticSentence) (φ : ModalForm α) : ArithmeticSentence :=
  realizeModalWith dagBoxPA v φ

section RealizeGLEval

variable {α : Type*} {V : Type*} [ORingStructure V]

theorem models_realizeModalWith_bot (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) :
    ¬ (V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v .bot) :=
  models_bot_iff.mp

theorem models_realizeModalWith_atom (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (a : α) :
    V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v (.atom a) ↔ V↓[ℒₒᵣ] ⊧ v a := Iff.rfl

theorem models_realizeModalWith_imp (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p q : ModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v (.imp p q) ↔
      (V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v p → V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v q) :=
  models_imp_iff (realizeModalWith boxOp v p) (realizeModalWith boxOp v q)

theorem models_realizeModalWith_neg (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p : ModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v (ModalForm.neg p) ↔
      ¬ (V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v p) := by
  dsimp only [ModalForm.neg, realizeModalWith]
  rw [models_imp_iff, models_bot_iff]

theorem models_realizeModalWith_conj (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p q : ModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v (ModalForm.conj p q) ↔
      (V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v p ∧ V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v q) := by
  dsimp only [ModalForm.conj]
  rw [models_realizeModalWith_neg, models_realizeModalWith_imp, models_realizeModalWith_neg]
  exact ⟨fun h => ⟨Classical.byContradiction fun hp => h fun hp' _ => hp hp',
    Classical.byContradiction fun hq => h fun _ hq' => hq hq'⟩,
    fun ⟨hp, hq⟩ h => h hp hq⟩

theorem models_realizeModalWith_disj (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p q : ModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v (ModalForm.disj p q) ↔
      (V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v p ∨ V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v q) := by
  dsimp only [ModalForm.disj]
  rw [models_realizeModalWith_imp, models_realizeModalWith_neg]
  constructor
  · intro h
    rcases Classical.em (V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v p) with hp | hnp
    · exact Or.inl hp
    · exact Or.inr (h hnp)
  · rintro (hp | hq) hnp
    · exact False.elim (hnp hp)
    · exact hq

theorem models_realizeModalWith_iff (boxOp : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p q : ModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v (ModalForm.iff p q) ↔
      (V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v p ↔ V↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v q) := by
  dsimp only [ModalForm.iff]
  rw [models_realizeModalWith_conj, models_realizeModalWith_imp, models_realizeModalWith_imp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem models_realizeGL_box_nat (v : α → ArithmeticSentence) (p : ModalForm α) :
    ℕ↓[ℒₒᵣ] ⊧ realizeGL v (.box p) ↔ (𝗣𝗔 ⊢ realizeGL v p) :=
  models_dagBoxPA_iff_provable (realizeGL v p)

end RealizeGLEval

/-- Parametric arithmetical soundness of `GL` in `𝗜𝚺₁` for any provability operator `boxOp`
satisfying necessitation, distribution, and Formalized Löb. -/
theorem gl_sound_for_boxOp {α : Type*}
    (boxOp : ArithmeticSentence → ArithmeticSentence)
    (hnec : ∀ {σ : ArithmeticSentence}, (𝗣𝗔 ⊢ σ) → (𝗜𝚺₁ ⊢ boxOp σ))
    (hdist : ∀ σ τ : ArithmeticSentence, 𝗜𝚺₁ ⊢ boxOp (σ 🡒 τ) 🡒 boxOp σ 🡒 boxOp τ)
    (hlob : ∀ σ : ArithmeticSentence, 𝗜𝚺₁ ⊢ boxOp (boxOp σ 🡒 σ) 🡒 boxOp σ)
    (v : α → ArithmeticSentence) {φ : ModalForm α} (h : ⊢_GL φ) :
    𝗜𝚺₁ ⊢ realizeModalWith boxOp v φ := by
  induction h with
  | ax_k_imp p q =>
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_realizeModalWith_imp, models_realizeModalWith_imp]
    exact fun hp _ => hp
  | ax_s_imp p q r =>
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_realizeModalWith_imp, models_realizeModalWith_imp, models_realizeModalWith_imp,
      models_realizeModalWith_imp, models_realizeModalWith_imp, models_realizeModalWith_imp]
    exact fun h1 h2 hp => h1 hp (h2 hp)
  | ax_dne p =>
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_realizeModalWith_imp, models_realizeModalWith_neg, models_realizeModalWith_neg]
    exact fun hnn => Classical.byContradiction hnn
  | ax_K p q =>
    exact hdist (realizeModalWith boxOp v p) (realizeModalWith boxOp v q)
  | ax_L p =>
    exact hlob (realizeModalWith boxOp v p)
  | mp _ _ ih1 ih2 =>
    exact isigma1_mp ih1 ih2
  | nec _ ih =>
    exact hnec (pa_of_isigma1 ih)

/-- **Arithmetical Soundness of `GL` in `𝗜𝚺₁` (`gl_arithmetically_sound_isigma1`):**
every `GL`-theorem translates under *any* valuation `v : α → ArithmeticSentence` (of arbitrary
quantifier rank) to a theorem of `𝗜𝚺₁`! -/
theorem gl_arithmetically_sound_isigma1 {α : Type*} (v : α → ArithmeticSentence)
    {φ : ModalForm α} (h : ⊢_GL φ) : 𝗜𝚺₁ ⊢ realizeGL v φ :=
  gl_sound_for_boxOp dagBoxPA dagBoxPA_nec_isigma1 (dagBoxOf_dist_isigma1 false)
    dagBoxPA_lob_isigma1 v h

/-- **Arithmetical Soundness of `GL` in First-Order `𝗣𝗔` (`gl_arithmetically_sound_pa`).** -/
theorem gl_arithmetically_sound_pa {α : Type*} (v : α → ArithmeticSentence)
    {φ : ModalForm α} (h : ⊢_GL φ) : 𝗣𝗔 ⊢ realizeGL v φ :=
  pa_of_isigma1 (gl_arithmetically_sound_isigma1 v h)

/-- **Standard-Model Soundness of `GL` (`gl_arithmetically_sound_nat`).** -/
theorem gl_arithmetically_sound_nat {α : Type*} (v : α → ArithmeticSentence)
    {φ : ModalForm α} (h : ⊢_GL φ) : ℕ↓[ℒₒᵣ] ⊧ realizeGL v φ :=
  models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance (gl_arithmetically_sound_pa v h)

/-- **Computable Proof-Search Realization of `GL` (`gl_arithmetically_sound_proofSearchPA`):**
every `GL`-theorem has a concrete finite budget `k : ℕ` at which `proofSearchPA k (realizeGL v φ)`
halts with `true`. -/
theorem gl_arithmetically_sound_proofSearchPA {α : Type*} (v : α → ArithmeticSentence)
    {φ : ModalForm α} (h : ⊢_GL φ) :
    ∃ k : ℕ, proofSearchPA k (realizeGL v φ) = true :=
  (proofSearchPA_iff_provable _).mpr (gl_arithmetically_sound_pa v h)

/-! #### Corollaries: Arithmetical First-Action Obstruction in `𝗣𝗔` & `ℕ↓[ℒₒᵣ]` -/

/-- **Object-Level First-Action Obstruction in `𝗣𝗔` (`pa_first_action_obstruction`):**
instantiates `ModalAgents.gl_orthonormal_obstruction` directly on arbitrary `P Q : ArithmeticSentence`. -/
theorem pa_first_action_obstruction (P Q : ArithmeticSentence) :
    let v : Bool → ArithmeticSentence := fun b => bif b then P else Q
    𝗣𝗔 ⊢ realizeGL v
      (ModalForm.imp
        (ModalForm.conj
          (.box (.imp (.box .bot) (ModalForm.iff (.atom true) (.atom false))))
          (ModalForm.neg (.box .bot)))
        (ModalForm.neg (ModalForm.conj (.box (.atom true)) (.box (ModalForm.neg (.atom false)))))) :=
  gl_arithmetically_sound_pa _ (gl_orthonormal_obstruction (.atom true) (.atom false))

private theorem nat_first_action_obstruction_for_boxOp
    (boxOp : ArithmeticSentence → ArithmeticSentence)
    (hmod_box : ∀ σ : ArithmeticSentence, (ℕ↓[ℒₒᵣ] ⊧ boxOp σ) ↔ (𝗣𝗔 ⊢ σ))
    (hsound_nat : ∀ (v : Bool → ArithmeticSentence) {φ : ModalForm Bool},
      (⊢_GL φ) → ℕ↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v φ)
    {P Q : ArithmeticSentence}
    (hagree : 𝗣𝗔 ⊢ boxOp ⊥ 🡒 ((P 🡒 Q) ⋏ (Q 🡒 P))) :
    ¬ ((𝗣𝗔 ⊢ P) ∧ (𝗣𝗔 ⊢ ∼Q)) := by
  rintro ⟨hP, hNQ⟩
  let v : Bool → ArithmeticSentence := fun b => bif b then P else Q
  have hobs := hsound_nat v (gl_orthonormal_obstruction (.atom true) (.atom false))
  rw [models_realizeModalWith_imp, models_realizeModalWith_conj, models_realizeModalWith_neg,
    models_realizeModalWith_neg, models_realizeModalWith_conj] at hobs
  dsimp only [realizeModalWith] at hobs
  rw [hmod_box, hmod_box, hmod_box, hmod_box] at hobs
  have hag_gl : 𝗣𝗔 ⊢ realizeModalWith boxOp v
      (.imp (.box .bot) (ModalForm.iff (.atom true) (.atom false))) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hagree
    rw [models_imp_iff] at hm
    rw [models_realizeModalWith_imp, models_realizeModalWith_iff]
    intro hb
    have hmb := (models_and_iff _ _).mp (hm hb)
    exact ⟨(models_imp_iff _ _).mp hmb.1, (models_imp_iff _ _).mp hmb.2⟩
  have hnbox : ¬ (𝗣𝗔 ⊢ (⊥ : ArithmeticSentence)) := by
    intro hbot
    exact models_bot_iff.mp (models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hbot)
  have hNQ_imp : 𝗣𝗔 ⊢ realizeModalWith boxOp v (ModalForm.neg (.atom false)) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hNQ
    rw [models_neg_iff] at hm
    rw [models_realizeModalWith_neg]
    exact hm
  exact hobs ⟨hag_gl, hnbox⟩ ⟨hP, hNQ_imp⟩

/-- **Standard-Model & `𝗣𝗔`-Provability First-Action Obstruction (`nat_first_action_obstruction`):**
for any arithmetic sentences `P, Q`, if `𝗣𝗔` proves that `P` and `Q` are equivalent under
`dagBoxPA ⊥` (`𝗣𝗔 ⊢ dagBoxPA ⊥ 🡒 ((P 🡒 Q) ⋏ (Q 🡒 P))`), then `𝗣𝗔` **cannot** prove both `P`
and `∼Q`! -/
theorem nat_first_action_obstruction {P Q : ArithmeticSentence}
    (hagree : 𝗣𝗔 ⊢ dagBoxPA ⊥ 🡒 ((P 🡒 Q) ⋏ (Q 🡒 P))) :
    ¬ ((𝗣𝗔 ⊢ P) ∧ (𝗣𝗔 ⊢ ∼Q)) :=
  nat_first_action_obstruction_for_boxOp dagBoxPA models_dagBoxPA_iff_provable
    gl_arithmetically_sound_nat hagree

private theorem pa_single_modal_cdeBot_impossibility_for_boxOp {β : Type*}
    (boxOp : ArithmeticSentence → ArithmeticSentence)
    (hmod_box_bot : (ℕ↓[ℒₒᵣ] ⊧ boxOp ⊥) ↔ (𝗣𝗔 ⊢ (⊥ : ArithmeticSentence)))
    (v : β → ArithmeticSentence)
    {dupocC eupodD : ModalForm β}
    (hnat : ℕ↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v
      (.imp (ModalForm.neg (.box .bot)) (ModalForm.neg (ModalForm.conj dupocC eupodD)))) :
    ¬ (ℕ↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v dupocC ∧
       ℕ↓[ℒₒᵣ] ⊧ realizeModalWith boxOp v eupodD) ∧
    ¬ ((𝗣𝗔 ⊢ realizeModalWith boxOp v dupocC) ∧
       (𝗣𝗔 ⊢ realizeModalWith boxOp v eupodD)) := by
  rw [models_realizeModalWith_imp, models_realizeModalWith_neg, models_realizeModalWith_neg,
    models_realizeModalWith_conj] at hnat
  dsimp only [realizeModalWith] at hnat
  rw [hmod_box_bot] at hnat
  have hnbot : ¬ (𝗣𝗔 ⊢ (⊥ : ArithmeticSentence)) := fun hb =>
    models_bot_iff.mp (models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hb)
  have hnot_models := hnat hnbot
  refine ⟨hnot_models, ?_⟩
  rintro ⟨hp1, hp2⟩
  exact hnot_models
    ⟨models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hp1,
     models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hp2⟩

/-- **Arithmetical Single-Modal `CDEBot` Impossibility (`pa_single_modal_cdeBot_impossibility`):**
realizes `ModalAgents.gl_single_modal_cdeBot_impossibility` directly over `𝗣𝗔` and `ℕ↓[ℒₒᵣ]`:
no purely-modal single-system `GL` template pair `(actC, actD)` with `⊢_GL ∼(actC ⋀ actD)` can
achieve `(DUPOC = C)` and `(EUPOD = D)` under any arithmetic realization `v`! -/
theorem pa_single_modal_cdeBot_impossibility {α β : Type*}
    {actC actD : ModalForm α}
    (hmodC : IsPurelyModal actC = true)
    (hmodD : IsPurelyModal actD = true)
    (hexcl : ⊢_GL ModalForm.neg (ModalForm.conj actC actD))
    (σ₁ σ₂ : α → ModalForm β)
    {c₁ d₂ dupocC eupodD : ModalForm β}
    (hc₁ : ⊢_GL ModalForm.iff c₁ (ModalForm_bind σ₁ actC))
    (hd₂ : ⊢_GL ModalForm.iff d₂ (ModalForm_bind σ₂ actD))
    (hdup : ⊢_GL ModalForm.iff dupocC (.box c₁))
    (heup : ⊢_GL ModalForm.iff eupodD (.box d₂))
    (v : β → ArithmeticSentence) :
    ¬ (ℕ↓[ℒₒᵣ] ⊧ realizeGL v dupocC ∧ ℕ↓[ℒₒᵣ] ⊧ realizeGL v eupodD) ∧
    ¬ ((𝗣𝗔 ⊢ realizeGL v dupocC) ∧ (𝗣𝗔 ⊢ realizeGL v eupodD)) := by
  obtain ⟨hcon_imp, _, _, _⟩ :=
    gl_single_modal_cdeBot_impossibility hmodC hmodD hexcl σ₁ σ₂ hc₁ hd₂ hdup heup
  exact pa_single_modal_cdeBot_impossibility_for_boxOp dagBoxPA (models_dagBoxPA_iff_provable ⊥) v
    (gl_arithmetically_sound_nat v hcon_imp)

/-! ### 1.3 Arithmetical Realization & Soundness of Bimodal `CS₂` in `𝗣𝗔` -/

/-- Parametric bimodal-to-arithmetic translator (`realizeBiModalWith`): maps `□₀` via `box0Op` and
`□₁` via `box1Op`. -/
def realizeBiModalWith {α : Type*}
    (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) : BiModalForm α → ArithmeticSentence
  | .atom a => v a
  | .bot => ⊥
  | .imp p q => realizeBiModalWith box0Op box1Op v p 🡒 realizeBiModalWith box0Op box1Op v q
  | .box0 p => box0Op (realizeBiModalWith box0Op box1Op v p)
  | .box1 p => box1Op (realizeBiModalWith box0Op box1Op v p)

/-- **Arithmetical Realization of `BiModalForm α` (`realizeCS2`):**
maps weak provability `□₀` to `dagBoxISigma1` (`𝗜𝚺₁`) and strong provability `□₁` to
`dagBoxPA` (`𝗣𝗔`). -/
abbrev realizeCS2 {α : Type*} (v : α → ArithmeticSentence)
    (φ : BiModalForm α) : ArithmeticSentence :=
  realizeBiModalWith dagBoxISigma1 dagBoxPA v φ

/-- List of atoms occurring in a bimodal formula `BiModalForm α`. -/
def biAtoms {α : Type*} : BiModalForm α → List α
  | .atom a => [a]
  | .bot => []
  | .imp p q => biAtoms p ++ biAtoms q
  | .box0 p => biAtoms p
  | .box1 p => biAtoms p

section RealizeCS2Eval

variable {α : Type*} {V : Type*} [ORingStructure V]

theorem models_realizeBiModalWith_bot (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) :
    ¬ (V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v .bot) :=
  models_bot_iff.mp

theorem models_realizeBiModalWith_imp (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p q : BiModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v (.imp p q) ↔
      (V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v p →
       V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v q) :=
  models_imp_iff (realizeBiModalWith box0Op box1Op v p) (realizeBiModalWith box0Op box1Op v q)

theorem models_realizeBiModalWith_neg (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p : BiModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v (BiModalForm.neg p) ↔
      ¬ (V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v p) := by
  dsimp only [BiModalForm.neg, realizeBiModalWith]
  rw [models_imp_iff, models_bot_iff]

theorem models_realizeBiModalWith_conj (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p q : BiModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v (BiModalForm.conj p q) ↔
      (V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v p ∧
       V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v q) := by
  dsimp only [BiModalForm.conj]
  rw [models_realizeBiModalWith_neg, models_realizeBiModalWith_imp, models_realizeBiModalWith_neg]
  exact ⟨fun h => ⟨Classical.byContradiction fun hp => h fun hp' _ => hp hp',
    Classical.byContradiction fun hq => h fun _ hq' => hq hq'⟩,
    fun ⟨hp, hq⟩ h => h hp hq⟩

theorem models_realizeBiModalWith_iff (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (v : α → ArithmeticSentence) (p q : BiModalForm α) :
    V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v (BiModalForm.iff p q) ↔
      (V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v p ↔
       V↓[ℒₒᵣ] ⊧ realizeBiModalWith box0Op box1Op v q) := by
  dsimp only [BiModalForm.iff]
  rw [models_realizeBiModalWith_conj, models_realizeBiModalWith_imp, models_realizeBiModalWith_imp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end RealizeCS2Eval

/-- **Unconditional Bimodal Soundness of `CS₂`'s Cross-Axioms in `𝗣𝗔` (`cs2_cross_axioms_sound_pa`):**
for *every* valuation `v : α → ArithmeticSentence` (with zero rank assumptions) and *every*
`p : BiModalForm α`, `𝗣𝗔` (indeed `𝗜𝚺₁`!) proves both:
1. Subtheory inclusion `realizeCS2 v (□₀ p ⟶ □₁ p)`;
2. Formalized subsystem consistency `realizeCS2 v (□₁ (∼ □₀ ⊥))`. -/
theorem cs2_cross_axioms_sound_pa {α : Type*} (v : α → ArithmeticSentence) (p : BiModalForm α) :
    (𝗣𝗔 ⊢ realizeCS2 v (.imp (.box0 p) (.box1 p))) ∧
    (𝗣𝗔 ⊢ realizeCS2 v (.box1 (BiModalForm.neg (.box0 .bot)))) :=
  ⟨dagBoxISigma1_imp_dagBoxPA (realizeCS2 v p), pa_proves_dagBoxPA_con_isigma1⟩

theorem bpRank_realizeBiModalWith_le {α : Type*}
    (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (hb0 : ∀ σ, bpRank (box0Op σ) ≤ 2)
    (hb1 : ∀ σ, bpRank (box1Op σ) ≤ 2)
    {v : α → ArithmeticSentence}
    (hv : ∀ a : α, bpRank (v a) ≤ 8) :
    ∀ φ : BiModalForm α, bpRank (realizeBiModalWith box0Op box1Op v φ) ≤ 8
  | .atom a => hv a
  | .bot => by simp [realizeBiModalWith, bpRank_bot]
  | .imp p q => by
    simp only [realizeBiModalWith, bpRank_imp]
    exact max_le (bpRank_realizeBiModalWith_le box0Op box1Op hb0 hb1 hv p)
      (bpRank_realizeBiModalWith_le box0Op box1Op hb0 hb1 hv q)
  | .box0 p => (hb0 (realizeBiModalWith box0Op box1Op v p)).trans (by omega)
  | .box1 p => (hb1 (realizeBiModalWith box0Op box1Op v p)).trans (by omega)

/-- Every `BiModalForm α` whose atom valuations satisfy `bpRank (v a) ≤ 8` realizes to an
`ArithmeticSentence` of `bpRank ≤ 8` (regardless of modal nesting depth, since `dagBoxISigma1`
and `dagBoxPA` both have constant rank `≤ 2`). -/
theorem bpRank_realizeCS2_le {α : Type*} {v : α → ArithmeticSentence}
    (hv : ∀ a : α, bpRank (v a) ≤ 8) (φ : BiModalForm α) :
    bpRank (realizeCS2 v φ) ≤ 8 :=
  bpRank_realizeBiModalWith_le dagBoxISigma1 dagBoxPA bpRank_dagBoxISigma1 bpRank_dagBoxPA hv φ

/-- Parametric arithmetical soundness of `CS₂` in `𝗜𝚺₁`. -/
theorem cs2_sound_for_boxOps {α : Type*}
    (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (hb0 : ∀ σ, bpRank (box0Op σ) ≤ 2)
    (hb1 : ∀ σ, bpRank (box1Op σ) ≤ 2)
    (hdist0 : ∀ σ τ, 𝗜𝚺₁ ⊢ box0Op (σ 🡒 τ) 🡒 box0Op σ 🡒 box0Op τ)
    (hlob0 : ∀ {σ}, bpRank σ ≤ 8 → 𝗜𝚺₁ ⊢ box0Op (box0Op σ 🡒 σ) 🡒 box0Op σ)
    (hnec0 : ∀ {σ}, bpRank σ ≤ 8 → (𝗜𝚺₁ ⊢ σ) → 𝗜𝚺₁ ⊢ box0Op σ)
    (hdist1 : ∀ σ τ, 𝗜𝚺₁ ⊢ box1Op (σ 🡒 τ) 🡒 box1Op σ 🡒 box1Op τ)
    (hlob1 : ∀ σ, 𝗜𝚺₁ ⊢ box1Op (box1Op σ 🡒 σ) 🡒 box1Op σ)
    (hnec1 : ∀ {σ}, (𝗣𝗔 ⊢ σ) → 𝗜𝚺₁ ⊢ box1Op σ)
    (hsub : ∀ σ, 𝗜𝚺₁ ⊢ box0Op σ 🡒 box1Op σ)
    (hcon0 : 𝗜𝚺₁ ⊢ box1Op (box0Op ⊥ 🡒 ⊥))
    {v : α → ArithmeticSentence} (hv : ∀ a : α, bpRank (v a) ≤ 8)
    {φ : BiModalForm α} (h : ⊢_CS2 φ) :
    𝗜𝚺₁ ⊢ realizeBiModalWith box0Op box1Op v φ := by
  induction h with
  | ax_k_imp p q =>
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_realizeBiModalWith_imp, models_realizeBiModalWith_imp]
    exact fun hp _ => hp
  | ax_s_imp p q r =>
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_realizeBiModalWith_imp, models_realizeBiModalWith_imp, models_realizeBiModalWith_imp,
      models_realizeBiModalWith_imp, models_realizeBiModalWith_imp, models_realizeBiModalWith_imp]
    exact fun h1 h2 hp => h1 hp (h2 hp)
  | ax_dne p =>
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_realizeBiModalWith_imp, models_realizeBiModalWith_neg, models_realizeBiModalWith_neg]
    exact fun hnn => Classical.byContradiction hnn
  | ax_K0 p q =>
    exact hdist0 _ _
  | ax_L0 p =>
    exact hlob0 (bpRank_realizeBiModalWith_le box0Op box1Op hb0 hb1 hv p)
  | ax_K1 p q =>
    exact hdist1 _ _
  | ax_L1 p =>
    exact hlob1 _
  | ax_sub p =>
    exact hsub _
  | ax_con0 =>
    exact hcon0
  | mp _ _ ih1 ih2 =>
    exact isigma1_mp ih1 ih2
  | nec0 _ ih =>
    exact hnec0 (bpRank_realizeBiModalWith_le box0Op box1Op hb0 hb1 hv _) ih
  | nec1 _ ih =>
    exact hnec1 (pa_of_isigma1 ih)

/-- **Arithmetical Soundness of Bimodal `CS₂` in `𝗜𝚺₁` (`cs2_arithmetically_sound_isigma1`).** -/
theorem cs2_arithmetically_sound_isigma1 {α : Type*} {v : α → ArithmeticSentence}
    (hv : ∀ a : α, bpRank (v a) ≤ 8) {φ : BiModalForm α} (h : ⊢_CS2 φ) :
    𝗜𝚺₁ ⊢ realizeCS2 v φ :=
  cs2_sound_for_boxOps dagBoxISigma1 dagBoxPA bpRank_dagBoxISigma1 bpRank_dagBoxPA
    (dagBoxOf_dist_isigma1 true) dagBoxISigma1_lob_isigma1 dagBoxISigma1_nec_isigma1
    (dagBoxOf_dist_isigma1 false) dagBoxPA_lob_isigma1 dagBoxPA_nec_isigma1
    dagBoxISigma1_imp_dagBoxPA_isigma1 isigma1_proves_dagBoxPA_con_isigma1 hv h

/-- **Arithmetical Soundness of Bimodal `CS₂` in First-Order `𝗣𝗔` (`cs2_arithmetically_sound_pa`).** -/
theorem cs2_arithmetically_sound_pa {α : Type*} {v : α → ArithmeticSentence}
    (hv : ∀ a : α, bpRank (v a) ≤ 8) {φ : BiModalForm α} (h : ⊢_CS2 φ) :
    𝗣𝗔 ⊢ realizeCS2 v φ :=
  pa_of_isigma1 (cs2_arithmetically_sound_isigma1 hv h)

private theorem realizeBiModalWith_congr_atoms {α : Type*}
    (box0Op box1Op : ArithmeticSentence → ArithmeticSentence)
    (v v' : α → ArithmeticSentence) (ψ : BiModalForm α)
    (h : ∀ a ∈ biAtoms ψ, v' a = v a) :
    realizeBiModalWith box0Op box1Op v' ψ = realizeBiModalWith box0Op box1Op v ψ := by
  induction ψ with
  | atom a => exact h a (by simp [biAtoms])
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [realizeBiModalWith, ihp fun a ha => h a (by simp [biAtoms, ha]),
      ihq fun a ha => h a (by simp [biAtoms, ha])]
  | box0 p ih => simp only [realizeBiModalWith, ih h]
  | box1 p ih => simp only [realizeBiModalWith, ih h]

/-- Atom-localized `CS₂` soundness: requires `bpRank (v a) ≤ 8` only on atoms actually occurring
in `φ` (so closed/letterless `CS₂` theorems require **zero** assumptions on `v`). -/
theorem cs2_arithmetically_sound_pa_of_atoms {α : Type*} (v : α → ArithmeticSentence)
    {φ : BiModalForm α} (h : ⊢_CS2 φ)
    (hv : ∀ a ∈ biAtoms φ, bpRank (v a) ≤ 8) :
    𝗣𝗔 ⊢ realizeCS2 v φ := by
  let v' : α → ArithmeticSentence := fun a => if bpRank (v a) ≤ 8 then v a else ⊥
  have hv' : ∀ a : α, bpRank (v' a) ≤ 8 := by
    intro a
    dsimp only [v']
    split_ifs with ha
    · exact ha
    · simp [bpRank_bot]
  have heq := realizeBiModalWith_congr_atoms dagBoxISigma1 dagBoxPA v v' φ fun a ha => by
    have ha8 : bpRank (v a) ≤ 8 := hv a ha
    simp only [v', ha8, ↓reduceIte]
  dsimp only [realizeCS2]
  rw [← heq]
  exact cs2_arithmetically_sound_pa hv' h

/-- **Standard-Model Soundness of `CS₂` (`cs2_arithmetically_sound_nat`).** -/
theorem cs2_arithmetically_sound_nat {α : Type*} {v : α → ArithmeticSentence}
    (hv : ∀ a : α, bpRank (v a) ≤ 8) {φ : BiModalForm α} (h : ⊢_CS2 φ) :
    ℕ↓[ℒₒᵣ] ⊧ realizeCS2 v φ :=
  models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance (cs2_arithmetically_sound_pa hv h)

/-- **Computable Proof-Search Realization of `CS₂` (`cs2_arithmetically_sound_proofSearchPA`).** -/
theorem cs2_arithmetically_sound_proofSearchPA {α : Type*} {v : α → ArithmeticSentence}
    (hv : ∀ a : α, bpRank (v a) ≤ 8) {φ : BiModalForm α} (h : ⊢_CS2 φ) :
    ∃ k : ℕ, proofSearchPA k (realizeCS2 v φ) = true :=
  (proofSearchPA_iff_provable _).mpr (cs2_arithmetically_sound_pa hv h)

private theorem pa_stratified_escape_for_boxOps
    (B0 B1 : ArithmeticSentence → ArithmeticSentence)
    (hsound : ∀ {φ : BiModalForm Empty}, (⊢_CS2 φ) → 𝗣𝗔 ⊢ realizeBiModalWith B0 B1 Empty.elim φ)
    (hb1_nec : ∀ {σ}, (𝗣𝗔 ⊢ σ) → 𝗣𝗔 ⊢ B1 σ)
    (hb1_dist : ∀ σ τ, 𝗣𝗔 ⊢ B1 (σ 🡒 τ) 🡒 B1 σ 🡒 B1 τ)
    (hcon0 : 𝗣𝗔 ⊢ ∼ B0 ⊥)
    (hnat_con1 : ℕ↓[ℒₒᵣ] ⊧ ∼ B1 ⊥)
    (hnat_con0 : ℕ↓[ℒₒᵣ] ⊧ ∼ B0 ⊥) :
    ∃ (cdeC₁ cdeD₁ dupocC₁ dupocD₁ cdeC₂ cdeD₂ eupodC₂ eupodD₂ cdeSelfC : ArithmeticSentence),
      (𝗣𝗔 ⊢ (cdeC₁ 🡒 B0 dupocC₁) ⋏ (B0 dupocC₁ 🡒 cdeC₁)) ∧
      (𝗣𝗔 ⊢ (cdeD₁ 🡒 ((B0 dupocC₁ 🡒 ⊥) ⋏ B1 dupocD₁)) ⋏
            (((B0 dupocC₁ 🡒 ⊥) ⋏ B1 dupocD₁) 🡒 cdeD₁)) ∧
      (𝗣𝗔 ⊢ (dupocC₁ 🡒 B1 cdeC₁) ⋏ (B1 cdeC₁ 🡒 dupocC₁)) ∧
      (𝗣𝗔 ⊢ eupodC₂ 🡒 ⊥) ∧
      (𝗣𝗔 ⊢ (cdeC₂ 🡒 B0 eupodC₂) ⋏ (B0 eupodC₂ 🡒 cdeC₂)) ∧
      (𝗣𝗔 ⊢ (cdeD₂ 🡒 ((B0 eupodC₂ 🡒 ⊥) ⋏ B1 eupodD₂)) ⋏
            (((B0 eupodC₂ 🡒 ⊥) ⋏ B1 eupodD₂) 🡒 cdeD₂)) ∧
      (𝗣𝗔 ⊢ (eupodD₂ 🡒 B1 cdeD₂) ⋏ (B1 cdeD₂ 🡒 eupodD₂)) ∧
      (𝗣𝗔 ⊢ (cdeSelfC 🡒 B0 cdeSelfC) ⋏ (B0 cdeSelfC 🡒 cdeSelfC)) ∧
      (𝗣𝗔 ⊢ cdeC₁ ⋏ dupocC₁) ∧
      (𝗣𝗔 ⊢ eupodD₂ ⋏ B1 ((cdeC₂ 🡒 ⊥) ⋏ cdeD₂)) ∧
      (𝗣𝗔 ⊢ ∼ cdeC₂ ⋏ cdeD₂ ⋏ eupodD₂) ∧
      (𝗣𝗔 ⊢ cdeSelfC) ∧
      (ℕ↓[ℒₒᵣ] ⊧ ∼ B1 ⊥ ∧
       ℕ↓[ℒₒᵣ] ⊧ ∼ B0 ⊥ ∧
       ℕ↓[ℒₒᵣ] ⊧ cdeC₁ ⋏ dupocC₁ ∧
       ℕ↓[ℒₒᵣ] ⊧ ∼ cdeC₂ ⋏ cdeD₂ ⋏ eupodD₂ ∧
       ℕ↓[ℒₒᵣ] ⊧ cdeSelfC) := by
  obtain ⟨c1, d1, dc1, dd1, c2, d2, ec2, ed2, cs,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩ :=
    cs2_stratified_cdeBot_escape (α := Empty)
  let R := realizeBiModalWith B0 B1 (Empty.elim : Empty → ArithmeticSentence)
  have liftIff : ∀ {p q : BiModalForm Empty}, (⊢_CS2 BiModalForm.iff p q) →
      (𝗣𝗔 ⊢ (R p 🡒 R q) ⋏ (R q 🡒 R p)) := by
    intro p q hpq
    have hs := hsound hpq
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs
    rw [models_realizeBiModalWith_iff] at hm
    rw [models_and_iff, models_imp_iff, models_imp_iff]
    exact ⟨hm.mp, hm.mpr⟩
  have hp9 : 𝗣𝗔 ⊢ R c1 ⋏ R dc1 := by
    have hs := hsound h9
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs
    rw [models_realizeBiModalWith_conj] at hm
    exact (models_and_iff _ _).mpr hm
  have hp11 : 𝗣𝗔 ⊢ ∼ R c2 ⋏ R d2 ⋏ R ed2 := by
    have hs := hsound h11
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs
    have hc := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hcon0
    rw [models_realizeBiModalWith_imp, models_realizeBiModalWith_neg,
      models_realizeBiModalWith_conj, models_realizeBiModalWith_conj,
      models_realizeBiModalWith_neg] at hm
    dsimp only [R, realizeBiModalWith] at hm
    rw [models_neg_iff] at hc
    have hout := hm hc
    rw [models_and_iff, models_neg_iff, models_and_iff]
    exact hout
  have hp12 : 𝗣𝗔 ⊢ R cs := hsound h12
  refine ⟨R c1, R d1, R dc1, R dd1, R c2, R d2, R ec2, R ed2, R cs,
    liftIff h1, ?_, liftIff h3, hsound h4, liftIff h5, ?_, liftIff h7, liftIff h8,
    hp9, ?_, hp11, hp12,
    ⟨hnat_con1, hnat_con0,
     models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hp9,
     models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hp11,
     models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hp12⟩⟩
  · have hs := hsound h2
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs
    rw [stratifiedActD, models_realizeBiModalWith_iff, models_realizeBiModalWith_conj,
      models_realizeBiModalWith_neg] at hm
    dsimp only [R, realizeBiModalWith] at hm ⊢
    rw [models_and_iff, models_imp_iff, models_imp_iff]
    refine ⟨fun hc => ?_, fun hr => ?_⟩
    · have hpair := hm.mp hc
      exact (models_and_iff _ _).mpr
        ⟨(models_imp_iff _ _).mpr fun hb => False.elim (hpair.1 hb), hpair.2⟩
    · have hpair := (models_and_iff _ _).mp hr
      exact hm.mpr ⟨fun hb => models_bot_iff.mp ((models_imp_iff _ _).mp hpair.1 hb), hpair.2⟩
  · have hs := hsound h6
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs
    rw [stratifiedActD, models_realizeBiModalWith_iff, models_realizeBiModalWith_conj,
      models_realizeBiModalWith_neg] at hm
    dsimp only [R, realizeBiModalWith] at hm ⊢
    rw [models_and_iff, models_imp_iff, models_imp_iff]
    refine ⟨fun hc => ?_, fun hr => ?_⟩
    · have hpair := hm.mp hc
      exact (models_and_iff _ _).mpr
        ⟨(models_imp_iff _ _).mpr fun hb => False.elim (hpair.1 hb), hpair.2⟩
    · have hpair := (models_and_iff _ _).mp hr
      exact hm.mpr ⟨fun hb => models_bot_iff.mp ((models_imp_iff _ _).mp hpair.1 hb), hpair.2⟩
  · have hs := hsound h10
    have heqv : 𝗣𝗔 ⊢ R (BiModalForm.conj (BiModalForm.neg c2) d2) 🡒
        ((R c2 🡒 ⊥) ⋏ R d2) :=
      Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => by
        rw [models_imp_iff, models_realizeBiModalWith_conj, models_realizeBiModalWith_neg,
          models_and_iff, models_imp_iff, models_bot_iff]
        exact id
    have hbox_mono := pa_mp (hb1_dist _ _) (hb1_nec heqv)
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs
    have hbm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hbox_mono
    rw [models_realizeBiModalWith_conj] at hm
    dsimp only [R, realizeBiModalWith] at hm
    rw [models_imp_iff] at hbm
    exact (models_and_iff _ _).mpr ⟨hm.1, hbm hm.2⟩

/-- **Arithmetical Realization of the Stratified `CDEBot` Escape in `𝗣𝗔` & `ℕ↓[ℒₒᵣ]`
(`pa_stratified_cdeBot_escape`):**
transfers `ModalAgents.cs2_stratified_cdeBot_escape` directly into concrete first-order `ℒₒᵣ`
sentences over `dagBoxISigma1` (`□₀`) and `dagBoxPA` (`□₁`), establishing all fixed-point
equations in `𝗣𝗔` and simultaneous truth of `(C, C)` vs `DUPOC`, `(D, D)` vs `EUPOD`, and
`(C, C)` in self-play in `ℕ↓[ℒₒᵣ]`! -/
theorem pa_stratified_cdeBot_escape :
    ∃ (cdeC₁ cdeD₁ dupocC₁ dupocD₁ cdeC₂ cdeD₂ eupodC₂ eupodD₂ cdeSelfC : ArithmeticSentence),
      -- Matchup 1 (`StratifiedCDEBot` vs `DUPOC`) provable fixed points in `𝗣𝗔`
      (𝗣𝗔 ⊢ (cdeC₁ 🡒 dagBoxISigma1 dupocC₁) ⋏ (dagBoxISigma1 dupocC₁ 🡒 cdeC₁)) ∧
      (𝗣𝗔 ⊢ (cdeD₁ 🡒 ((dagBoxISigma1 dupocC₁ 🡒 ⊥) ⋏ dagBoxPA dupocD₁)) ⋏
            (((dagBoxISigma1 dupocC₁ 🡒 ⊥) ⋏ dagBoxPA dupocD₁) 🡒 cdeD₁)) ∧
      (𝗣𝗔 ⊢ (dupocC₁ 🡒 dagBoxPA cdeC₁) ⋏ (dagBoxPA cdeC₁ 🡒 dupocC₁)) ∧
      -- Matchup 2 (`StratifiedCDEBot` vs `EUPOD`) provable fixed points in `𝗣𝗔`
      (𝗣𝗔 ⊢ eupodC₂ 🡒 ⊥) ∧
      (𝗣𝗔 ⊢ (cdeC₂ 🡒 dagBoxISigma1 eupodC₂) ⋏ (dagBoxISigma1 eupodC₂ 🡒 cdeC₂)) ∧
      (𝗣𝗔 ⊢ (cdeD₂ 🡒 ((dagBoxISigma1 eupodC₂ 🡒 ⊥) ⋏ dagBoxPA eupodD₂)) ⋏
            (((dagBoxISigma1 eupodC₂ 🡒 ⊥) ⋏ dagBoxPA eupodD₂) 🡒 cdeD₂)) ∧
      (𝗣𝗔 ⊢ (eupodD₂ 🡒 dagBoxPA cdeD₂) ⋏ (dagBoxPA cdeD₂ 🡒 eupodD₂)) ∧
      -- Matchup 3 (`StratifiedCDEBot` self-play) provable fixed point in `𝗣𝗔`
      (𝗣𝗔 ⊢ (cdeSelfC 🡒 dagBoxISigma1 cdeSelfC) ⋏ (dagBoxISigma1 cdeSelfC 🡒 cdeSelfC)) ∧
      -- `𝗣𝗔`-provable outcomes & true outcomes in `ℕ↓[ℒₒᵣ]`
      (𝗣𝗔 ⊢ cdeC₁ ⋏ dupocC₁) ∧
      (𝗣𝗔 ⊢ eupodD₂ ⋏ dagBoxPA ((cdeC₂ 🡒 ⊥) ⋏ cdeD₂)) ∧
      (𝗣𝗔 ⊢ ∼ cdeC₂ ⋏ cdeD₂ ⋏ eupodD₂) ∧
      (𝗣𝗔 ⊢ cdeSelfC) ∧
      (ℕ↓[ℒₒᵣ] ⊧ ∼ dagBoxPA ⊥ ∧
       ℕ↓[ℒₒᵣ] ⊧ ∼ dagBoxISigma1 ⊥ ∧
       ℕ↓[ℒₒᵣ] ⊧ cdeC₁ ⋏ dupocC₁ ∧
       ℕ↓[ℒₒᵣ] ⊧ ∼ cdeC₂ ⋏ cdeD₂ ⋏ eupodD₂ ∧
       ℕ↓[ℒₒᵣ] ⊧ cdeSelfC) :=
  pa_stratified_escape_for_boxOps dagBoxISigma1 dagBoxPA
    (cs2_arithmetically_sound_pa fun a => Empty.elim a)
    dagBoxPA_nec dagBoxPA_dist pa_proves_not_dagBoxISigma1_bot
    models_not_dagBoxPA_bot models_not_dagBoxISigma1_bot

/-! #### 1.4 Non-Degenerate Fixed-Point Realizations: Sambin Witnesses & Gödel Incompleteness -/

/-- Explicit arithmetic realization in `ℒₒᵣ` of `ModalAgents.canonicalCDEvsDupocC`
(constructed mechanically by `cs2ModalFixedPoint0` on `□₀(□₁ x)`). -/
def paCanonicalCDEvsDupocC : ArithmeticSentence :=
  realizeCS2 (Empty.elim : Empty → ArithmeticSentence) canonicalCDEvsDupocC

/-- Explicit arithmetic realization in `ℒₒᵣ` of `ModalAgents.canonicalCDEvsEupodD`
(constructed mechanically by `cs2ModalFixedPoint1` on `∼□₀⊥ ⋀ □₁(□₁ x)` without `ax_con0`). -/
def paCanonicalCDEvsEupodD : ArithmeticSentence :=
  realizeCS2 (Empty.elim : Empty → ArithmeticSentence) canonicalCDEvsEupodD

/-- Explicit arithmetic realization in `ℒₒᵣ` of `ModalAgents.canonicalEupodD`. -/
def paCanonicalEupodD : ArithmeticSentence :=
  realizeCS2 (Empty.elim : Empty → ArithmeticSentence) canonicalEupodD

/-- Explicit arithmetic realization in `ℒₒᵣ` of `ModalAgents.canonicalCDESelfC`
(constructed mechanically by `cs2ModalFixedPoint0` on `□₀ x`). -/
def paCanonicalCDESelfC : ArithmeticSentence :=
  realizeCS2 (Empty.elim : Empty → ArithmeticSentence) canonicalCDESelfC

private theorem pa_canonical_nontrivial_for_boxOps
    (B0 B1 : ArithmeticSentence → ArithmeticSentence)
    (hsound : ∀ {φ : BiModalForm Empty}, (⊢_CS2 φ) → 𝗣𝗔 ⊢ realizeBiModalWith B0 B1 Empty.elim φ)
    (hcon0 : 𝗣𝗔 ⊢ ∼ B0 ⊥) :
    let R := realizeBiModalWith B0 B1 (Empty.elim : Empty → ArithmeticSentence)
    (𝗣𝗔 ⊢ R canonicalCDEvsDupocC ⋏ B1 (R canonicalCDEvsDupocC)) ∧
    (𝗣𝗔 ⊢ R canonicalCDEvsEupodD ⋏ R canonicalEupodD) ∧
    (𝗣𝗔 ⊢ R canonicalCDESelfC) ∧
    (let U := unstratifiedThreeChain (fun _ (a : Empty) => Empty.elim a)
     genBiForces U (0 : Fin 3) (BiModalForm.neg (.box1 .bot)) ∧
     genBiForces U (0 : Fin 3) (BiModalForm.neg (.box0 .bot)) ∧
     ¬ genBiForces U (0 : Fin 3) (canonicalCDEvsEupodD : BiModalForm Empty) ∧
     ¬ genBiForces U (0 : Fin 3) (canonicalEupodD : BiModalForm Empty)) := by
  dsimp only
  let R := realizeBiModalWith B0 B1 (Empty.elim : Empty → ArithmeticSentence)
  obtain ⟨hm1_c, _, hm1_dup⟩ := cs2_canonical_m1_fixed_points (α := Empty)
  obtain ⟨hm2_noC, hm2_c, hm2_d, hm2_eup⟩ := cs2_canonical_m2_fixed_points (α := Empty)
  have hself := cs2_canonical_self_fixed_point (α := Empty)
  have hm1 := hsound (cs2_stratified_vs_dupoc hm1_c hm1_dup)
  have hp1 : 𝗣𝗔 ⊢ R canonicalCDEvsDupocC ⋏ B1 (R canonicalCDEvsDupocC) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hm1
    rw [models_realizeBiModalWith_conj, models_realizeBiModalWith_conj] at hm
    exact (models_and_iff _ _).mpr hm.1
  obtain ⟨_, _, hout_con⟩ := cs2_stratified_vs_eupod hm2_noC hm2_c hm2_d hm2_eup
  have hs_con := hsound hout_con
  have hp2 : 𝗣𝗔 ⊢ R canonicalCDEvsEupodD ⋏ R canonicalEupodD := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs_con
    have hc := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hcon0
    rw [models_realizeBiModalWith_imp, models_realizeBiModalWith_neg,
      models_realizeBiModalWith_conj, models_realizeBiModalWith_conj,
      models_realizeBiModalWith_neg] at hm
    dsimp only [R, realizeBiModalWith] at hm
    rw [models_neg_iff] at hc
    have hout := hm hc
    exact (models_and_iff _ _).mpr hout.2
  have hp3 : 𝗣𝗔 ⊢ R canonicalCDESelfC := by
    have hs := hsound (cs2_stratified_self_play hself)
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hs
    rw [models_realizeBiModalWith_conj] at hm
    exact hm.1
  obtain ⟨⟨hu1, hu0, _, hncdeD, hneupD⟩, _⟩ :=
    canonical_stratified_fixedPoints_nontrivial (fun _ (a : Empty) => Empty.elim a)
  exact ⟨hp1, hp2, hp3, ⟨hu1, hu0, hncdeD, hneupD⟩⟩

/-- **Named Constructive Sambin Realization & Preimage Non-Triviality
(`pa_canonical_stratified_cdeBot_nontrivial`):**
proves `𝗣𝗔`-provability of the explicit Sambin fixed-point sentences `paCanonicalCDEvsDupocC`,
`paCanonicalCDEvsEupodD`, `paCanonicalEupodD`, and `paCanonicalCDESelfC` alongside the Kripke
separation showing their modal preimages fail on `unstratifiedThreeChain` (hence are neither `⊤`
nor derivable without `ax_con0`). -/
theorem pa_canonical_stratified_cdeBot_nontrivial :
    (𝗣𝗔 ⊢ paCanonicalCDEvsDupocC ⋏ dagBoxPA paCanonicalCDEvsDupocC) ∧
    (𝗣𝗔 ⊢ paCanonicalCDEvsEupodD ⋏ paCanonicalEupodD) ∧
    (𝗣𝗔 ⊢ paCanonicalCDESelfC) ∧
    (let U := unstratifiedThreeChain (fun _ (a : Empty) => Empty.elim a)
     genBiForces U (0 : Fin 3) (BiModalForm.neg (.box1 .bot)) ∧
     genBiForces U (0 : Fin 3) (BiModalForm.neg (.box0 .bot)) ∧
     ¬ genBiForces U (0 : Fin 3) (canonicalCDEvsEupodD : BiModalForm Empty) ∧
     ¬ genBiForces U (0 : Fin 3) (canonicalEupodD : BiModalForm Empty)) :=
  pa_canonical_nontrivial_for_boxOps dagBoxISigma1 dagBoxPA
    (cs2_arithmetically_sound_pa fun a => Empty.elim a)
    pa_proves_not_dagBoxISigma1_bot

/-- **Explicit First-Order Gödel Sentence of `𝗜𝚺₁` (`goedelISigma1`):**
constructed directly in `ℒₒᵣ` via `unboundedDiagChi true (sentCode ⊥) 🡒 ⊥` ("I am not
`dagBoxISigma1`-provable"), with `bpRank goedelISigma1 ≤ 3`. -/
noncomputable def goedelISigma1 : ArithmeticSentence :=
  unboundedDiagChi true (sentCode ⊥) 🡒 ⊥

/-- **Explicit First-Order Gödel Sentence of `𝗣𝗔` (`goedelPA`):**
constructed directly in `ℒₒᵣ` via `unboundedDiagChi false (sentCode ⊥) 🡒 ⊥` ("I am not
`dagBoxPA`-provable"), with `bpRank goedelPA ≤ 3`. -/
noncomputable def goedelPA : ArithmeticSentence :=
  unboundedDiagChi false (sentCode ⊥) 🡒 ⊥

theorem bpRank_goedelISigma1_le : bpRank goedelISigma1 ≤ 3 := by
  rw [goedelISigma1, bpRank_imp, bpRank_bot]
  have h := bpRank_unboundedDiagChi_le true (sentCode ⊥)
  omega

theorem bpRank_goedelPA_le : bpRank goedelPA ≤ 3 := by
  rw [goedelPA, bpRank_imp, bpRank_bot]
  have h := bpRank_unboundedDiagChi_le false (sentCode ⊥)
  omega

/-- **Gödel's First Incompleteness Theorem for `𝗜𝚺₁` & Strict `𝗜𝚺₁ ⊊ 𝗣𝗔` Separation
(`goedelISigma1_incompleteness`):**
`goedelISigma1` is a genuine self-referential `ℒₒᵣ` sentence (`𝗜𝚺₁ ⊢ goedelISigma1 ⟷ ∼ dagBoxISigma1 goedelISigma1`)
that is **strictly undecidable in `𝗜𝚺₁`** (`¬ 𝗜𝚺₁ ⊢ goedelISigma1` and `¬ 𝗜𝚺₁ ⊢ ∼ goedelISigma1`),
**true in `ℕ↓[ℒₒᵣ]`**, and **provable in `𝗣𝗔`** (`𝗣𝗔 ⊢ goedelISigma1` and `𝗣𝗔 ⊢ dagBoxPA goedelISigma1`)! -/
theorem goedelISigma1_incompleteness :
    (𝗜𝚺₁ ⊢ (goedelISigma1 🡒 (dagBoxISigma1 goedelISigma1 🡒 ⊥)) ⋏
           ((dagBoxISigma1 goedelISigma1 🡒 ⊥) 🡒 goedelISigma1)) ∧
    ¬ (𝗜𝚺₁ ⊢ goedelISigma1) ∧
    ¬ (𝗜𝚺₁ ⊢ ∼ goedelISigma1) ∧
    (𝗣𝗔 ⊢ goedelISigma1) ∧
    (𝗣𝗔 ⊢ dagBoxPA goedelISigma1) ∧
    (ℕ↓[ℒₒᵣ] ⊧ goedelISigma1) := by
  obtain ⟨_, hfwd, hbwd⟩ := dagBoxOf_payor_diag_isigma1 true ⊥
  have hfix1 : 𝗜𝚺₁ ⊢ goedelISigma1 🡒 (dagBoxISigma1 goedelISigma1 🡒 ⊥) := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have mb := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hbwd
    rw [models_imp_iff] at mb
    rw [models_imp_iff, models_imp_iff, goedelISigma1, models_imp_iff]
    exact fun hg hbox => hg (mb hbox)
  have hfix2 : 𝗜𝚺₁ ⊢ (dagBoxISigma1 goedelISigma1 🡒 ⊥) 🡒 goedelISigma1 := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have mf := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfwd
    rw [models_imp_iff] at mf
    rw [models_imp_iff, models_imp_iff]
    intro hnb
    rw [goedelISigma1, models_imp_iff]
    exact fun hchi => hnb (mf hchi)
  have hfix : 𝗜𝚺₁ ⊢ (goedelISigma1 🡒 (dagBoxISigma1 goedelISigma1 🡒 ⊥)) ⋏
      ((dagBoxISigma1 goedelISigma1 🡒 ⊥) 🡒 goedelISigma1) := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    exact (models_and_iff _ _).mpr
      ⟨models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfix1,
       models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfix2⟩
  have hr8 : bpRank goedelISigma1 ≤ 8 := bpRank_goedelISigma1_le.trans (by omega)
  have hnot_prov : ¬ (𝗜𝚺₁ ⊢ goedelISigma1) := by
    intro hg
    have hbox := dagBoxISigma1_nec_isigma1 hr8 hg
    have hbot : 𝗜𝚺₁ ⊢ ⊥ := isigma1_mp (isigma1_mp hfix1 hg) hbox
    exact models_bot_iff.mp (models_of_provable (T := 𝗜𝚺₁) (M := ℕ↓[ℒₒᵣ]) inferInstance hbot)
  have hnat : ℕ↓[ℒₒᵣ] ⊧ goedelISigma1 := by
    have hnbox : ¬ (ℕ↓[ℒₒᵣ] ⊧ dagBoxISigma1 goedelISigma1) :=
      fun hb => hnot_prov ((models_dagBoxISigma1_iff_provable hr8).mp hb)
    have mf2 := models_of_provable (T := 𝗜𝚺₁) (M := ℕ↓[ℒₒᵣ]) inferInstance hfix2
    rw [models_imp_iff, models_imp_iff, models_bot_iff] at mf2
    exact mf2 hnbox
  have hnot_refut : ¬ (𝗜𝚺₁ ⊢ ∼ goedelISigma1) := by
    intro hng
    have hm := models_of_provable (T := 𝗜𝚺₁) (M := ℕ↓[ℒₒᵣ]) inferInstance hng
    exact (models_neg_iff _).mp hm hnat
  -- Inside `𝗜𝚺₁`, `dagBoxISigma1 goedelISigma1 🡒 dagBoxISigma1 ⊥`; combined with `Con(𝗜𝚺₁)` in `𝗣𝗔`,
  -- `𝗣𝗔` proves `goedelISigma1`!
  have hr_fix1 : bpRank (goedelISigma1 🡒 (dagBoxISigma1 goedelISigma1 🡒 ⊥)) ≤ 8 := by
    rw [bpRank_imp, bpRank_imp, bpRank_bot]
    have h1 := bpRank_goedelISigma1_le
    have h2 := bpRank_dagBoxISigma1 goedelISigma1
    omega
  have hnec_f1 := dagBoxISigma1_nec_isigma1 hr_fix1 hfix1
  have hdist1 := isigma1_mp (dagBoxOf_dist_isigma1 true goedelISigma1
    (dagBoxISigma1 goedelISigma1 🡒 ⊥)) hnec_f1
  have hdist2 := dagBoxOf_dist_isigma1 true (dagBoxISigma1 goedelISigma1) ⊥
  have hfour := dagBoxOf_four_isigma1 true goedelISigma1
  have hbox_to_bot : 𝗜𝚺₁ ⊢ dagBoxISigma1 goedelISigma1 🡒 dagBoxISigma1 ⊥ := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have m1 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hdist1
    have m2 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hdist2
    have m4 := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfour
    rw [models_imp_iff] at m1 m4 ⊢
    rw [models_imp_iff, models_imp_iff] at m2
    exact fun hb => m2 (m1 hb) (m4 hb)
  have hpa_g : 𝗣𝗔 ⊢ goedelISigma1 := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have mb := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance (pa_of_isigma1 hbox_to_bot)
    have mc := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance
      pa_proves_dagBoxISigma1_bot_imp_bot
    have mf := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance (pa_of_isigma1 hfix2)
    rw [models_imp_iff] at mb mc
    rw [models_imp_iff, models_imp_iff] at mf
    exact mf fun hb => mc (mb hb)
  exact ⟨hfix, hnot_prov, hnot_refut, hpa_g, dagBoxPA_nec hpa_g, hnat⟩

/-- **Gödel's First Incompleteness Theorem for `𝗣𝗔` (`goedelPA_incompleteness`):**
`goedelPA` is a genuine self-referential `ℒₒᵣ` sentence (`𝗜𝚺₁ ⊢ goedelPA ⟷ ∼ dagBoxPA goedelPA`)
that is **strictly undecidable in `𝗣𝗔`** (`¬ 𝗣𝗔 ⊢ goedelPA` and `¬ 𝗣𝗔 ⊢ ∼ goedelPA`) yet
**true in `ℕ↓[ℒₒᵣ]`**! -/
theorem goedelPA_incompleteness :
    (𝗜𝚺₁ ⊢ (goedelPA 🡒 (dagBoxPA goedelPA 🡒 ⊥)) ⋏
           ((dagBoxPA goedelPA 🡒 ⊥) 🡒 goedelPA)) ∧
    ¬ (𝗣𝗔 ⊢ goedelPA) ∧
    ¬ (𝗣𝗔 ⊢ ∼ goedelPA) ∧
    (ℕ↓[ℒₒᵣ] ⊧ goedelPA) := by
  obtain ⟨_, hfwd, hbwd⟩ := dagBoxOf_payor_diag_isigma1 false ⊥
  have hfix1 : 𝗜𝚺₁ ⊢ goedelPA 🡒 (dagBoxPA goedelPA 🡒 ⊥) := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have mb := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hbwd
    rw [models_imp_iff] at mb
    rw [models_imp_iff, models_imp_iff, goedelPA, models_imp_iff]
    exact fun hg hbox => hg (mb hbox)
  have hfix2 : 𝗜𝚺₁ ⊢ (dagBoxPA goedelPA 🡒 ⊥) 🡒 goedelPA := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have mf := models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfwd
    rw [models_imp_iff] at mf
    rw [models_imp_iff, models_imp_iff]
    intro hnb
    rw [goedelPA, models_imp_iff]
    exact fun hchi => hnb (mf hchi)
  have hfix : 𝗜𝚺₁ ⊢ (goedelPA 🡒 (dagBoxPA goedelPA 🡒 ⊥)) ⋏
      ((dagBoxPA goedelPA 🡒 ⊥) 🡒 goedelPA) := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    exact (models_and_iff _ _).mpr
      ⟨models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfix1,
       models_of_provable (T := 𝗜𝚺₁) (M := V↓[ℒₒᵣ]) inferInstance hfix2⟩
  have hnot_prov : ¬ (𝗣𝗔 ⊢ goedelPA) := by
    intro hg
    have hbox := dagBoxPA_nec hg
    have hbot : 𝗣𝗔 ⊢ ⊥ := pa_mp (pa_mp (pa_of_isigma1 hfix1) hg) hbox
    exact models_bot_iff.mp (models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hbot)
  have hnat : ℕ↓[ℒₒᵣ] ⊧ goedelPA := by
    have hnbox : ¬ (ℕ↓[ℒₒᵣ] ⊧ dagBoxPA goedelPA) :=
      fun hb => hnot_prov ((models_dagBoxPA_iff_provable goedelPA).mp hb)
    have mf2 := models_of_provable (T := 𝗜𝚺₁) (M := ℕ↓[ℒₒᵣ]) inferInstance hfix2
    rw [models_imp_iff, models_imp_iff, models_bot_iff] at mf2
    exact mf2 hnbox
  have hnot_refut : ¬ (𝗣𝗔 ⊢ ∼ goedelPA) := by
    intro hng
    have hm := models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hng
    exact (models_neg_iff _).mp hm hnat
  exact ⟨hfix, hnot_prov, hnot_refut, hnat⟩

/-- Non-degenerate Gödel valuation `goedelVal : Bool → ArithmeticSentence` mapping `true` to
`goedelISigma1` (`𝗜𝚺₁`-undecidable, `𝗣𝗔`-provable) and `false` to `goedelPA` (`𝗣𝗔`-undecidable). -/
noncomputable def goedelVal : Bool → ArithmeticSentence :=
  fun b => bif b then goedelISigma1 else goedelPA

/-- **Non-Degenerate Bimodal `CS₂` Realization on Genuine Undecidable Gödel Sentences
(`cs2_realize_goedel_atoms`):**
`goedelVal` satisfies the `CS₂` rank bound `∀ b, bpRank (goedelVal b) ≤ 8` while mapping its two
atoms to genuinely self-referential, undecidable `ℒₒᵣ` sentences (neither `⊤` nor `⊥`), realizing
every `CS₂` theorem over `(goedelISigma1, goedelPA)` in `𝗣𝗔` and separating `□₁(atom true)`
(provable in `𝗣𝗔`) from `□₁(atom false)` (false in `ℕ↓[ℒₒᵣ]`)! -/
theorem cs2_realize_goedel_atoms :
    (∀ b : Bool, bpRank (goedelVal b) ≤ 8) ∧
    (∀ {φ : BiModalForm Bool}, (⊢_CS2 φ) → 𝗣𝗔 ⊢ realizeCS2 goedelVal φ) ∧
    ¬ (𝗜𝚺₁ ⊢ goedelVal true) ∧
    ¬ (𝗜𝚺₁ ⊢ ∼(goedelVal true)) ∧
    (𝗣𝗔 ⊢ realizeCS2 goedelVal (.box1 (.atom true))) ∧
    ¬ (𝗣𝗔 ⊢ goedelVal false) ∧
    ¬ (𝗣𝗔 ⊢ ∼(goedelVal false)) ∧
    (ℕ↓[ℒₒᵣ] ⊧ ∼(realizeCS2 goedelVal (.box1 (.atom false)))) := by
  have hv8 : ∀ b : Bool, bpRank (goedelVal b) ≤ 8 := by
    intro b; cases b
    · exact bpRank_goedelPA_le.trans (by omega)
    · exact bpRank_goedelISigma1_le.trans (by omega)
  obtain ⟨_, hn0_p, hn0_r, _, hbox1_g0, _⟩ := goedelISigma1_incompleteness
  obtain ⟨_, hn1_p, hn1_r, _⟩ := goedelPA_incompleteness
  have hnat_nbox1_g1 : ℕ↓[ℒₒᵣ] ⊧ ∼(realizeCS2 goedelVal (.box1 (.atom false))) := by
    rw [models_neg_iff]
    dsimp only [realizeCS2, realizeBiModalWith, goedelVal, cond]
    exact fun hb => hn1_p ((models_dagBoxPA_iff_provable goedelPA).mp hb)
  exact ⟨hv8, fun h => cs2_arithmetically_sound_pa hv8 h,
    hn0_p, hn0_r, hbox1_g0, hn1_p, hn1_r, hnat_nbox1_g1⟩


/-! ## Part II. Guaspari–Solovay / Rosser Simultaneous Proof-Race (`proofRacePA`) on `enumPADAG` -/

/-! ### 2.1 Minimal Witness Index (`firstProofIdx`), Witness Comparison (`≺_k`, `≼_k`), & `proofRacePA` -/

/-- Canonical minimal index in `enumPADAG k` of a valid `checkPADAG` proof of `σ` (`none` if `σ`
has no proof in `enumPADAG k`). -/
def firstProofIdx (k : ℕ) (σ : ArithmeticSentence) : Option ℕ :=
  (enumPADAG k).findIdx? fun P => checkPADAG P σ

@[simp] theorem firstProofIdx_zero (σ : ArithmeticSentence) :
    firstProofIdx 0 σ = none := rfl

theorem firstProofIdx_eq_none_iff (k : ℕ) (σ : ArithmeticSentence) :
    firstProofIdx k σ = none ↔ proofSearchPA k σ = false := by
  simp only [firstProofIdx, proofSearchPA, List.findIdx?_eq_none_iff, List.any_eq_false,
    Bool.not_eq_true]

/-- **Exact adequacy of `firstProofIdx` against `proofSearchPA` (`firstProofIdx_isSome_iff`).** -/
theorem firstProofIdx_isSome_iff (k : ℕ) (σ : ArithmeticSentence) :
    (firstProofIdx k σ).isSome = true ↔ proofSearchPA k σ = true := by
  cases h : firstProofIdx k σ with
  | none =>
    simp [(firstProofIdx_eq_none_iff k σ).mp h]
  | some i =>
    simp only [Option.isSome_some, true_iff]
    by_contra hns
    have hf : proofSearchPA k σ = false := Bool.eq_false_iff.mpr hns
    rw [← firstProofIdx_eq_none_iff] at hf
    rw [h] at hf
    cases hf

theorem firstProofIdx_eq_some_iff (k : ℕ) (σ : ArithmeticSentence) (i : ℕ) :
    firstProofIdx k σ = some i ↔
      ∃ (hi : i < (enumPADAG k).length),
        checkPADAG (GetElem.getElem (enumPADAG k) i hi) σ = true ∧
        ∀ (j : ℕ) (hj : j < i),
          checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_trans hj hi)) σ = false := by
  simp only [firstProofIdx, List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hi, hchk, hmin⟩
    exact ⟨hi, hchk, fun j hj => Bool.eq_false_iff.mpr (hmin j hj)⟩
  · rintro ⟨hi, hchk, hmin⟩
    exact ⟨hi, hchk, fun j hj => by simp [hmin j hj]⟩

theorem checkPADAG_false_of_lt_firstProofIdx {k i j : ℕ} {σ : ArithmeticSentence}
    (hi : firstProofIdx k σ = some i) (hj : j < i) :
    ∃ (hjl : j < (enumPADAG k).length),
      checkPADAG (GetElem.getElem (enumPADAG k) j hjl) σ = false := by
  obtain ⟨hil, _, hmin⟩ := (firstProofIdx_eq_some_iff k σ i).mp hi
  exact ⟨Nat.lt_trans hj hil, hmin j hj⟩

theorem firstProofIdx_le_of_checkPADAG {k j : ℕ} {σ : ArithmeticSentence}
    (hjl : j < (enumPADAG k).length)
    (hchk : checkPADAG (GetElem.getElem (enumPADAG k) j hjl) σ = true) :
    ∃ i, firstProofIdx k σ = some i ∧ i ≤ j := by
  have hmem : GetElem.getElem (enumPADAG k) j hjl ∈ enumPADAG k := List.getElem_mem hjl
  have hs : proofSearchPA k σ = true := by
    simp only [proofSearchPA, List.any_eq_true]
    exact ⟨_, hmem, hchk⟩
  have hsome := (firstProofIdx_isSome_iff k σ).mpr hs
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨i, hi, ?_⟩
  by_contra hlt
  have hji : j < i := Nat.lt_of_not_ge hlt
  obtain ⟨_, hf⟩ := checkPADAG_false_of_lt_firstProofIdx hi hji
  rw [hchk] at hf
  cases hf

/-- **Strict Bounded Witness Comparison (`□σ ≺_k □τ`, `precedesStrictPA`):**
`σ` has a valid `PADAGProof` in `enumPADAG k` at index `i`, and `τ` has **no** valid proof at any
index `≤ i` in `enumPADAG k`. -/
def precedesStrictPA (k : ℕ) (σ τ : ArithmeticSentence) : Bool :=
  match firstProofIdx k σ, firstProofIdx k τ with
  | some i, some j => decide (i < j)
  | some _, none => true
  | none, _ => false

/-- **Weak Bounded Witness Comparison (`□σ ≼_k □τ`, `precedesWeakPA`):**
`σ` has a valid `PADAGProof` in `enumPADAG k` at index `i`, and `τ` has **no** valid proof at any
strictly earlier index `< i` in `enumPADAG k`. -/
def precedesWeakPA (k : ℕ) (σ τ : ArithmeticSentence) : Bool :=
  match firstProofIdx k σ, firstProofIdx k τ with
  | some i, some j => decide (i ≤ j)
  | some _, none => true
  | none, _ => false

/-- **Simultaneous Bounded Proof-Race (`proofRacePA`):**
scans `enumPADAG k` simultaneously for `σ` and `τ`:
* `some true` if `precedesStrictPA k σ τ` (`σ` strictly beats `τ`);
* `some false` if `precedesWeakPA k τ σ` (`τ` weakly beats `σ`);
* `none` if neither `σ` nor `τ` has a proof in `enumPADAG k`. -/
def proofRacePA (k : ℕ) (σ τ : ArithmeticSentence) : Option Bool :=
  if precedesStrictPA k σ τ then some true
  else if precedesWeakPA k τ σ then some false
  else none

/-! #### Exact Index-Quantified & Imperative Single-Pass Loop Characterizations -/

/-- Exact existential characterization of `precedesStrictPA k σ τ`: `σ` is proved at some index
`i` in `enumPADAG k` while `τ` has no proof at any index `j ≤ i`. -/
theorem precedesStrictPA_iff_exists_idx (k : ℕ) (σ τ : ArithmeticSentence) :
    precedesStrictPA k σ τ = true ↔
      ∃ (i : ℕ) (hi : i < (enumPADAG k).length),
        checkPADAG (GetElem.getElem (enumPADAG k) i hi) σ = true ∧
        ∀ (j : ℕ) (hj : j ≤ i),
          checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_of_le_of_lt hj hi)) τ = false := by
  constructor
  · intro h
    simp only [precedesStrictPA] at h
    cases hs : firstProofIdx k σ with
    | none => rw [hs] at h; cases h
    | some i =>
      obtain ⟨hi, hchki, _⟩ := (firstProofIdx_eq_some_iff k σ i).mp hs
      cases ht : firstProofIdx k τ with
      | none =>
        have hnone := (firstProofIdx_eq_none_iff k τ).mp ht
        simp only [proofSearchPA, List.any_eq_false] at hnone
        exact ⟨i, hi, hchki, fun j hj => Bool.eq_false_iff.mpr
          (hnone _ (List.getElem_mem (Nat.lt_of_le_of_lt hj hi)))⟩
      | some j₀ =>
        rw [hs, ht] at h
        simp only [decide_eq_true_eq] at h
        obtain ⟨_, _, hmint⟩ := (firstProofIdx_eq_some_iff k τ j₀).mp ht
        exact ⟨i, hi, hchki, fun j hj => hmint j (Nat.lt_of_le_of_lt hj h)⟩
  · rintro ⟨i, hi, hchki, hnoτ⟩
    obtain ⟨i₀, hi₀, hi₀_le⟩ := firstProofIdx_le_of_checkPADAG hi hchki
    simp only [precedesStrictPA, hi₀]
    cases ht : firstProofIdx k τ with
    | none => rfl
    | some j₀ =>
      simp only [decide_eq_true_eq]
      obtain ⟨hj₀, hchkj₀, _⟩ := (firstProofIdx_eq_some_iff k τ j₀).mp ht
      by_contra hge
      have hj₀_le : j₀ ≤ i := Nat.le_trans (Nat.le_of_not_lt hge) hi₀_le
      have hf := hnoτ j₀ hj₀_le
      rw [hchkj₀] at hf
      cases hf

/-- Exact existential characterization of `precedesWeakPA k σ τ`: `σ` is proved at some index
`i` in `enumPADAG k` while `τ` has no proof at any strictly earlier index `j < i`. -/
theorem precedesWeakPA_iff_exists_idx (k : ℕ) (σ τ : ArithmeticSentence) :
    precedesWeakPA k σ τ = true ↔
      ∃ (i : ℕ) (hi : i < (enumPADAG k).length),
        checkPADAG (GetElem.getElem (enumPADAG k) i hi) σ = true ∧
        ∀ (j : ℕ) (hj : j < i),
          checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_trans hj hi)) τ = false := by
  constructor
  · intro h
    simp only [precedesWeakPA] at h
    cases hs : firstProofIdx k σ with
    | none => rw [hs] at h; cases h
    | some i =>
      obtain ⟨hi, hchki, _⟩ := (firstProofIdx_eq_some_iff k σ i).mp hs
      cases ht : firstProofIdx k τ with
      | none =>
        have hnone := (firstProofIdx_eq_none_iff k τ).mp ht
        simp only [proofSearchPA, List.any_eq_false] at hnone
        exact ⟨i, hi, hchki, fun j hj => Bool.eq_false_iff.mpr
          (hnone _ (List.getElem_mem (Nat.lt_trans hj hi)))⟩
      | some j₀ =>
        rw [hs, ht] at h
        simp only [decide_eq_true_eq] at h
        obtain ⟨_, _, hmint⟩ := (firstProofIdx_eq_some_iff k τ j₀).mp ht
        exact ⟨i, hi, hchki, fun j hj => hmint j (Nat.lt_of_lt_of_le hj h)⟩
  · rintro ⟨i, hi, hchki, hnoτ⟩
    obtain ⟨i₀, hi₀, hi₀_le⟩ := firstProofIdx_le_of_checkPADAG hi hchki
    simp only [precedesWeakPA, hi₀]
    cases ht : firstProofIdx k τ with
    | none => rfl
    | some j₀ =>
      simp only [decide_eq_true_eq]
      obtain ⟨hj₀, hchkj₀, _⟩ := (firstProofIdx_eq_some_iff k τ j₀).mp ht
      by_contra hgt
      have hj₀_lt : j₀ < i := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge hgt) hi₀_le
      have hf := hnoτ j₀ hj₀_lt
      rw [hchkj₀] at hf
      cases hf

/-- Single-pass imperative scan over a proof list (`for P in ps: if check P τ: return false;
if check P σ: return true`), matching the simultaneous search loop of
`transhumanist_atom_understander` (Dec 3, 2026) with `τ`-tie-break matching `precedesWeakPA k τ σ`. -/
def scanProofList (ps : List PADAGProof) (σ τ : ArithmeticSentence) : Option Bool :=
  match ps with
  | [] => none
  | P :: rest =>
    if checkPADAG P τ then some false
    else if checkPADAG P σ then some true
    else scanProofList rest σ τ

/-- `proofRacePA k σ τ` computes the exact same result as a single-pass scan over `enumPADAG k`. -/
theorem proofRacePA_eq_scanProofList (k : ℕ) (σ τ : ArithmeticSentence) :
    proofRacePA k σ τ = scanProofList (enumPADAG k) σ τ := by
  have hgen : ∀ (ps : List PADAGProof),
      (let iσ := ps.findIdx? fun P => checkPADAG P σ
       let iτ := ps.findIdx? fun P => checkPADAG P τ
       let strict := match iσ, iτ with
         | some i, some j => decide (i < j)
         | some _, none => true
         | none, _ => false
       let weak := match iτ, iσ with
         | some j, some i => decide (j ≤ i)
         | some _, none => true
         | none, _ => false
       if strict then some true else if weak then some false else none) =
      scanProofList ps σ τ := by
    intro ps
    induction ps with
    | nil => rfl
    | cons P rest ih =>
      simp only [scanProofList, List.findIdx?_cons]
      cases hτ : checkPADAG P τ <;> cases hσ : checkPADAG P σ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ih]
        cases hs : rest.findIdx? (fun Q => checkPADAG Q σ) <;>
          cases ht : rest.findIdx? (fun Q => checkPADAG Q τ)
        · rfl
        · rfl
        · rfl
        · simp only [Option.map, Nat.succ_lt_succ_iff, Nat.succ_le_succ_iff]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases ht : rest.findIdx? (fun Q => checkPADAG Q τ) <;> simp [Option.map]
      · simp only [↓reduceIte]
        cases hs : rest.findIdx? (fun Q => checkPADAG Q σ) <;> simp [Option.map]
      · simp
  exact hgen (enumPADAG k)

/-! #### Exact Tie Characterization: Distinct Sentences Tie on `P` Iff `P` Proves `⊥` -/

/-- **Exact Tie Characterization (`checkPADAG_both_iff_bot`):**
for any two distinct sentences `σ ≠ τ`, a single `PADAGProof` `P` validates both `checkPADAG P σ`
and `checkPADAG P τ` **if and only if** `P` validates `⊥` (`checkPADAG P ⊥ = true`)! -/
theorem checkPADAG_both_iff_bot {P : PADAGProof} {σ τ : ArithmeticSentence} (hne : σ ≠ τ) :
    (checkPADAG P σ = true ∧ checkPADAG P τ = true) ↔ checkPADAG P ⊥ = true := by
  constructor
  · rintro ⟨hσ, hτ⟩
    simp only [checkPADAG, checkDAGCore, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range] at hσ hτ ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hc⟩, ht⟩, hf⟩, hn⟩, hr⟩, hrw⟩, hp⟩, hst⟩, hlastσ⟩ := hσ
    obtain ⟨_, hlastτ⟩ := hτ
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hc⟩, ht⟩, hf⟩, hn⟩, hr⟩, hrw⟩, hp⟩, hst⟩, ?_⟩
    have hs_lt : P.steps.length - 1 < P.steps.length := by omega
    simp only [List.getElem?_eq_getElem hs_lt, List.getElem?_eq_getElem hc,
      Bool.or_eq_true] at hlastσ hlastτ ⊢
    rcases hlastσ with hbot | hnormσ
    · exact Or.inl hbot
    · rcases hlastτ with hbot | hnormτ
      · exact Or.inl hbot
      · simp only [Bool.and_eq_true, beq_iff_eq] at hnormσ hnormτ
        have htoks : toksOfForm σ = toksOfForm τ := hnormσ.2.symm.trans hnormτ.2
        have hcode : sentCode σ = sentCode τ := by simp [sentCode, htoks]
        exact False.elim (hne (sentCode_injective hcode))
  · intro hbot
    exact ⟨checkDAGCore_efq hbot, checkDAGCore_efq hbot⟩

/-- **Standard-Model Tie-Freedom (`precedesWeakPA_eq_precedesStrictPA_of_ne`):**
because `𝗣𝗔` is sound on `ℕ` (`checkPADAG P ⊥ = false` for all `P`), no `PADAGProof` ever proves
two distinct sentences `σ ≠ τ`; hence `precedesWeakPA k σ τ = precedesStrictPA k σ τ` for every
budget `k` whenever `σ ≠ τ`! -/
theorem precedesWeakPA_eq_precedesStrictPA_of_ne (k : ℕ) {σ τ : ArithmeticSentence}
    (hne : σ ≠ τ) :
    precedesWeakPA k σ τ = precedesStrictPA k σ τ := by
  cases hs : firstProofIdx k σ with
  | none => simp [precedesWeakPA, precedesStrictPA, hs]
  | some i =>
    cases ht : firstProofIdx k τ with
    | none => simp [precedesWeakPA, precedesStrictPA, hs, ht]
    | some j =>
      by_cases hij : i = j
      · subst hij
        obtain ⟨hi, hσ, _⟩ := (firstProofIdx_eq_some_iff k σ i).mp hs
        obtain ⟨_, hτ, _⟩ := (firstProofIdx_eq_some_iff k τ i).mp ht
        have hbot : checkPADAG (GetElem.getElem (enumPADAG k) i hi) ⊥ = true :=
          (checkPADAG_both_iff_bot hne).mp ⟨hσ, hτ⟩
        have hm := models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance
          (checkPADAG_sound hbot)
        exact False.elim (models_bot_iff.mp hm)
      · simp only [precedesWeakPA, precedesStrictPA, hs, ht, decide_eq_decide]
        omega

/-! ### 2.2 Guaspari–Solovay / Rosser Algebra & Game-Theoretic Properties of `proofRacePA` -/

theorem precedesStrictPA_not_and_precedesWeakPA (k : ℕ) (σ τ : ArithmeticSentence) :
    ¬ (precedesStrictPA k σ τ = true ∧ precedesWeakPA k τ σ = true) := by
  cases hs : firstProofIdx k σ <;> cases ht : firstProofIdx k τ
  · simp [precedesStrictPA, precedesWeakPA, hs, ht]
  · simp [precedesStrictPA, precedesWeakPA, hs, ht]
  · simp [precedesStrictPA, precedesWeakPA, hs, ht]
  · simp only [precedesStrictPA, precedesWeakPA, hs, ht, decide_eq_true_eq]
    omega

@[simp] theorem proofRacePA_eq_some_true_iff (k : ℕ) (σ τ : ArithmeticSentence) :
    proofRacePA k σ τ = some true ↔ precedesStrictPA k σ τ = true := by
  simp only [proofRacePA]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

@[simp] theorem proofRacePA_eq_some_false_iff (k : ℕ) (σ τ : ArithmeticSentence) :
    proofRacePA k σ τ = some false ↔ precedesWeakPA k τ σ = true := by
  simp only [proofRacePA]
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
    exact fun hw => precedesStrictPA_not_and_precedesWeakPA k σ τ ⟨h1, hw⟩
  · simp [h2]
  · simp [h2]

@[simp] theorem proofRacePA_eq_none_iff (k : ℕ) (σ τ : ArithmeticSentence) :
    proofRacePA k σ τ = none ↔ (proofSearchPA k σ = false ∧ proofSearchPA k τ = false) := by
  cases hs : firstProofIdx k σ <;> cases ht : firstProofIdx k τ
  · simp [proofRacePA, precedesStrictPA, precedesWeakPA, hs, ht,
      (firstProofIdx_eq_none_iff k σ).mp hs, (firstProofIdx_eq_none_iff k τ).mp ht]
  · have hts : proofSearchPA k τ = true :=
      (firstProofIdx_isSome_iff k τ).mp (by simp [ht])
    simp [proofRacePA, precedesStrictPA, precedesWeakPA, hs, ht, hts]
  · have hss : proofSearchPA k σ = true :=
      (firstProofIdx_isSome_iff k σ).mp (by simp [hs])
    simp [proofRacePA, precedesStrictPA, hs, ht, hss]
  · rename_i i j
    have hss : proofSearchPA k σ = true :=
      (firstProofIdx_isSome_iff k σ).mp (by simp [hs])
    by_cases hij : i < j
    · simp [proofRacePA, precedesStrictPA, hs, ht, hij, hss]
    · have hji : j ≤ i := Nat.le_of_not_lt hij
      simp [proofRacePA, precedesStrictPA, precedesWeakPA, hs, ht, hij, hji, hss]

/-- **Exact Partition / Trichotomy (`proofRacePA_trichotomy`):**
for every `(k, σ, τ)`, *exactly one* of the three conditions holds:
1. `precedesStrictPA k σ τ = true` (`proofRacePA k σ τ = some true`);
2. `precedesWeakPA k τ σ = true` (`proofRacePA k σ τ = some false`);
3. `proofSearchPA k σ = false ∧ proofSearchPA k τ = false` (`proofRacePA k σ τ = none`). -/
theorem proofRacePA_trichotomy (k : ℕ) (σ τ : ArithmeticSentence) :
    let A := precedesStrictPA k σ τ = true
    let B := precedesWeakPA k τ σ = true
    let C := proofSearchPA k σ = false ∧ proofSearchPA k τ = false
    (A ∨ B ∨ C) ∧ ¬ (A ∧ B) ∧ ¬ (A ∧ C) ∧ ¬ (B ∧ C) := by
  dsimp only
  rw [← proofRacePA_eq_some_true_iff, ← proofRacePA_eq_some_false_iff, ← proofRacePA_eq_none_iff]
  cases h : proofRacePA k σ τ with
  | none => simp
  | some b => cases b <;> simp

/-- **Guaspari–Solovay Prelinearity / Comparison Law (`precedes_or_precedes_of_search`):**
`(proofSearchPA k σ = true ∨ proofSearchPA k τ = true)` holds iff
`(precedesStrictPA k σ τ = true ∨ precedesWeakPA k τ σ = true)` (finite-budget realization of
`(□σ ∨ □τ) ↔ (□σ ≺ □τ ∨ □τ ≼ □σ)`). -/
theorem precedes_or_precedes_of_search (k : ℕ) (σ τ : ArithmeticSentence) :
    (proofSearchPA k σ = true ∨ proofSearchPA k τ = true) ↔
      (precedesStrictPA k σ τ = true ∨ precedesWeakPA k τ σ = true) := by
  obtain ⟨hor, _, hAC, hBC⟩ := proofRacePA_trichotomy k σ τ
  constructor
  · intro h
    rcases hor with hA | hB | ⟨hs, ht⟩
    · exact Or.inl hA
    · exact Or.inr hB
    · rcases h with h1 | h1 <;> simp [hs, ht] at h1
  · rintro (hA | hB)
    · cases hs : proofSearchPA k σ
      · cases ht : proofSearchPA k τ
        · exact False.elim (hAC ⟨hA, hs, ht⟩)
        · exact Or.inr rfl
      · exact Or.inl rfl
    · cases hs : proofSearchPA k σ
      · cases ht : proofSearchPA k τ
        · exact False.elim (hBC ⟨hB, hs, ht⟩)
        · exact Or.inr rfl
      · exact Or.inl rfl

/-- Strict witness comparison implies `proofSearchPA k σ = true`. -/
theorem proofSearchPA_of_precedesStrictPA {k : ℕ} {σ τ : ArithmeticSentence}
    (h : precedesStrictPA k σ τ = true) : proofSearchPA k σ = true := by
  cases hs : firstProofIdx k σ with
  | none => simp [precedesStrictPA, hs] at h
  | some _ => exact (firstProofIdx_isSome_iff k σ).mp (by simp [hs])

/-- Weak witness comparison implies `proofSearchPA k σ = true`. -/
theorem proofSearchPA_of_precedesWeakPA {k : ℕ} {σ τ : ArithmeticSentence}
    (h : precedesWeakPA k σ τ = true) : proofSearchPA k σ = true := by
  cases hs : firstProofIdx k σ with
  | none => simp [precedesWeakPA, hs] at h
  | some _ => exact (firstProofIdx_isSome_iff k σ).mp (by simp [hs])

/-- Strict comparison implies weak comparison (`□σ ≺_k □τ → □σ ≼_k □τ`). -/
theorem precedesWeakPA_of_precedesStrictPA {k : ℕ} {σ τ : ArithmeticSentence}
    (h : precedesStrictPA k σ τ = true) : precedesWeakPA k σ τ = true := by
  cases hs : firstProofIdx k σ <;> cases ht : firstProofIdx k τ
  · simp [precedesStrictPA, hs, ht] at h
  · simp [precedesStrictPA, hs, ht] at h
  · simp [precedesWeakPA, hs, ht]
  · simp only [precedesStrictPA, precedesWeakPA, hs, ht, decide_eq_true_eq] at h ⊢
    omega

/-- Irreflexivity of `precedesStrictPA`: `precedesStrictPA k σ σ = false`. -/
@[simp] theorem precedesStrictPA_irrefl (k : ℕ) (σ : ArithmeticSentence) :
    precedesStrictPA k σ σ = false := by
  cases hs : firstProofIdx k σ <;> simp [precedesStrictPA, hs]

/-- Diagonal law for `precedesWeakPA`: `precedesWeakPA k σ σ = proofSearchPA k σ`. -/
@[simp] theorem precedesWeakPA_self (k : ℕ) (σ : ArithmeticSentence) :
    precedesWeakPA k σ σ = proofSearchPA k σ := by
  cases hs : firstProofIdx k σ with
  | none =>
    simp [precedesWeakPA, hs, (firstProofIdx_eq_none_iff k σ).mp hs]
  | some _ =>
    simp [precedesWeakPA, hs, (firstProofIdx_isSome_iff k σ).mp (by simp [hs])]

/-- Asymmetry of `precedesStrictPA`. -/
theorem precedesStrictPA_asymm {k : ℕ} {σ τ : ArithmeticSentence}
    (h : precedesStrictPA k σ τ = true) : precedesStrictPA k τ σ = false := by
  by_contra h2
  have ht : precedesStrictPA k τ σ = true := Bool.eq_true_of_not_eq_false h2
  exact precedesStrictPA_not_and_precedesWeakPA k σ τ ⟨h, precedesWeakPA_of_precedesStrictPA ht⟩

/-- Transitivity of `precedesStrictPA` (`□σ ≺_k □τ → □τ ≺_k □ρ → □σ ≺_k □ρ`). -/
theorem precedesStrictPA_trans {k : ℕ} {σ τ ρ : ArithmeticSentence}
    (h1 : precedesStrictPA k σ τ = true) (h2 : precedesStrictPA k τ ρ = true) :
    precedesStrictPA k σ ρ = true := by
  cases hs : firstProofIdx k σ with
  | none => simp [precedesStrictPA, hs] at h1
  | some i =>
    cases ht : firstProofIdx k τ with
    | none =>
      cases hr : firstProofIdx k ρ <;> simp [precedesStrictPA, ht, hr] at h2
    | some j =>
      cases hr : firstProofIdx k ρ with
      | none => simp [precedesStrictPA, hs, hr]
      | some m =>
        simp only [precedesStrictPA, hs, ht, hr, decide_eq_true_eq] at h1 h2 ⊢
        omega

/-- Transitivity of `precedesWeakPA` (`□σ ≼_k □τ → □τ ≼_k □ρ → □σ ≼_k □ρ`). -/
theorem precedesWeakPA_trans {k : ℕ} {σ τ ρ : ArithmeticSentence}
    (h1 : precedesWeakPA k σ τ = true) (h2 : precedesWeakPA k τ ρ = true) :
    precedesWeakPA k σ ρ = true := by
  cases hs : firstProofIdx k σ with
  | none => simp [precedesWeakPA, hs] at h1
  | some i =>
    cases ht : firstProofIdx k τ with
    | none =>
      cases hr : firstProofIdx k ρ <;> simp [precedesWeakPA, ht, hr] at h2
    | some j =>
      cases hr : firstProofIdx k ρ with
      | none => simp [precedesWeakPA, hs, hr]
      | some m =>
        simp only [precedesWeakPA, hs, ht, hr, decide_eq_true_eq] at h1 h2 ⊢
        omega

/-- Mixed strict-weak transitivity (`□σ ≺_k □τ → □τ ≼_k □ρ → □σ ≺_k □ρ`). -/
theorem precedesStrictPA_of_strict_weak {k : ℕ} {σ τ ρ : ArithmeticSentence}
    (h1 : precedesStrictPA k σ τ = true) (h2 : precedesWeakPA k τ ρ = true) :
    precedesStrictPA k σ ρ = true := by
  cases hs : firstProofIdx k σ with
  | none => simp [precedesStrictPA, hs] at h1
  | some i =>
    cases ht : firstProofIdx k τ with
    | none =>
      cases hr : firstProofIdx k ρ <;> simp [precedesWeakPA, ht, hr] at h2
    | some j =>
      cases hr : firstProofIdx k ρ with
      | none => simp [precedesStrictPA, hs, hr]
      | some m =>
        simp only [precedesStrictPA, precedesWeakPA, hs, ht, hr, decide_eq_true_eq] at h1 h2 ⊢
        omega

/-- Mixed weak-strict transitivity (`□σ ≼_k □τ → □τ ≺_k □ρ → □σ ≺_k □ρ`). -/
theorem precedesStrictPA_of_weak_strict {k : ℕ} {σ τ ρ : ArithmeticSentence}
    (h1 : precedesWeakPA k σ τ = true) (h2 : precedesStrictPA k τ ρ = true) :
    precedesStrictPA k σ ρ = true := by
  cases hs : firstProofIdx k σ with
  | none => simp [precedesWeakPA, hs] at h1
  | some i =>
    cases ht : firstProofIdx k τ with
    | none =>
      cases hr : firstProofIdx k ρ <;> simp [precedesStrictPA, ht, hr] at h2
    | some j =>
      cases hr : firstProofIdx k ρ with
      | none => simp [precedesStrictPA, hs, hr]
      | some m =>
        simp only [precedesWeakPA, precedesStrictPA, hs, ht, hr, decide_eq_true_eq] at h1 h2 ⊢
        omega

/-! #### Standard-Model Soundness & False-Rival Collapse -/

/-- **Left Race Soundness (`proofRacePA_sound_left`):**
if `proofRacePA k σ τ = some true`, then `𝗣𝗔 ⊢ σ` and `ℕ↓[ℒₒᵣ] ⊧ σ`. -/
theorem proofRacePA_sound_left {k : ℕ} {σ τ : ArithmeticSentence}
    (h : proofRacePA k σ τ = some true) : ℕ↓[ℒₒᵣ] ⊧ σ :=
  proofSearchPA_sound_nat
    (proofSearchPA_of_precedesStrictPA ((proofRacePA_eq_some_true_iff k σ τ).mp h))

theorem proofRacePA_provable_left {k : ℕ} {σ τ : ArithmeticSentence}
    (h : proofRacePA k σ τ = some true) : 𝗣𝗔 ⊢ σ :=
  proofSearchPA_sound
    (proofSearchPA_of_precedesStrictPA ((proofRacePA_eq_some_true_iff k σ τ).mp h))

/-- **Right Race Soundness (`proofRacePA_sound_right`):**
if `proofRacePA k σ τ = some false`, then `𝗣𝗔 ⊢ τ` and `ℕ↓[ℒₒᵣ] ⊧ τ`. -/
theorem proofRacePA_sound_right {k : ℕ} {σ τ : ArithmeticSentence}
    (h : proofRacePA k σ τ = some false) : ℕ↓[ℒₒᵣ] ⊧ τ :=
  proofSearchPA_sound_nat
    (proofSearchPA_of_precedesWeakPA ((proofRacePA_eq_some_false_iff k σ τ).mp h))

theorem proofRacePA_provable_right {k : ℕ} {σ τ : ArithmeticSentence}
    (h : proofRacePA k σ τ = some false) : 𝗣𝗔 ⊢ τ :=
  proofSearchPA_sound
    (proofSearchPA_of_precedesWeakPA ((proofRacePA_eq_some_false_iff k σ τ).mp h))

/-- **False-Rival Collapse on the Right (`proofRacePA_of_false_right`):**
if `ℕ↓[ℒₒᵣ] ⊧ ∼τ`, then for **every** budget `k : ℕ`:
* `proofRacePA k σ τ ≠ some false`;
* `proofRacePA k σ τ = some true ↔ proofSearchPA k σ = true`! -/
theorem proofRacePA_of_false_right {σ τ : ArithmeticSentence}
    (hfalse : ℕ↓[ℒₒᵣ] ⊧ ∼τ) (k : ℕ) :
    (proofRacePA k σ τ = some true ↔ proofSearchPA k σ = true) ∧
    proofRacePA k σ τ ≠ some false := by
  have hnτ : ¬ (ℕ↓[ℒₒᵣ] ⊧ τ) := (models_neg_iff τ).mp hfalse
  have hsearchτ : proofSearchPA k τ = false := by
    cases ht : proofSearchPA k τ with
    | false => rfl
    | true => exact False.elim (hnτ (proofSearchPA_sound_nat ht))
  have hidxτ : firstProofIdx k τ = none := (firstProofIdx_eq_none_iff k τ).mpr hsearchτ
  refine ⟨?_, fun hrf => hnτ (proofRacePA_sound_right hrf)⟩
  rw [proofRacePA_eq_some_true_iff]
  simp only [precedesStrictPA, hidxτ]
  cases hs : firstProofIdx k σ with
  | none => simp [(firstProofIdx_eq_none_iff k σ).mp hs]
  | some _ => simp [(firstProofIdx_isSome_iff k σ).mp (by simp [hs])]

/-- **False-Rival Collapse on the Left (`proofRacePA_of_false_left`):**
if `ℕ↓[ℒₒᵣ] ⊧ ∼σ`, then for **every** budget `k : ℕ`:
* `proofRacePA k σ τ ≠ some true`;
* `proofRacePA k σ τ = some false ↔ proofSearchPA k τ = true`! -/
theorem proofRacePA_of_false_left {σ τ : ArithmeticSentence}
    (hfalse : ℕ↓[ℒₒᵣ] ⊧ ∼σ) (k : ℕ) :
    (proofRacePA k σ τ = some false ↔ proofSearchPA k τ = true) ∧
    proofRacePA k σ τ ≠ some true := by
  have hnσ : ¬ (ℕ↓[ℒₒᵣ] ⊧ σ) := (models_neg_iff σ).mp hfalse
  have hsearchσ : proofSearchPA k σ = false := by
    cases hs : proofSearchPA k σ with
    | false => rfl
    | true => exact False.elim (hnσ (proofSearchPA_sound_nat hs))
  have hidxσ : firstProofIdx k σ = none := (firstProofIdx_eq_none_iff k σ).mpr hsearchσ
  refine ⟨?_, fun hrt => hnσ (proofRacePA_sound_left hrt)⟩
  rw [proofRacePA_eq_some_false_iff]
  simp only [precedesWeakPA, hidxσ]
  cases ht : firstProofIdx k τ with
  | none => simp [(firstProofIdx_eq_none_iff k τ).mp ht]
  | some _ => simp [(firstProofIdx_isSome_iff k τ).mp (by simp [ht])]

/-! ### 2.3 Simultaneous-Race 3-Action Agent (`raceCDEAction`) & Consistency Hinge -/

/-- **Computable Simultaneous-Race 3-Action Rule (`raceCDEAction`):**
runs `proofRacePA k hypC hypD` on `enumPADAG k`, playing:
* `.C` if `hypC` strictly wins the race (`proofRacePA k hypC hypD = some true`),
* `.D` if `hypD` weakly wins the race (`proofRacePA k hypC hypD = some false`),
* `.E` if neither `hypC` nor `hypD` is proved within budget `k` (`none`). -/
def raceCDEAction (k : ℕ) (hypC hypD : ArithmeticSentence) : Action3 :=
  match proofRacePA k hypC hypD with
  | some true => .C
  | some false => .D
  | none => .E

@[simp] theorem raceCDEAction_eq_C_iff (k : ℕ) (hypC hypD : ArithmeticSentence) :
    raceCDEAction k hypC hypD = .C ↔ precedesStrictPA k hypC hypD = true := by
  simp only [raceCDEAction, ← proofRacePA_eq_some_true_iff]
  cases h : proofRacePA k hypC hypD with
  | none => simp
  | some b => cases b <;> simp

@[simp] theorem raceCDEAction_eq_D_iff (k : ℕ) (hypC hypD : ArithmeticSentence) :
    raceCDEAction k hypC hypD = .D ↔ precedesWeakPA k hypD hypC = true := by
  simp only [raceCDEAction, ← proofRacePA_eq_some_false_iff]
  cases h : proofRacePA k hypC hypD with
  | none => simp
  | some b => cases b <;> simp

@[simp] theorem raceCDEAction_eq_E_iff (k : ℕ) (hypC hypD : ArithmeticSentence) :
    raceCDEAction k hypC hypD = .E ↔
      (proofSearchPA k hypC = false ∧ proofSearchPA k hypD = false) := by
  simp only [raceCDEAction, ← proofRacePA_eq_none_iff]
  cases h : proofRacePA k hypC hypD with
  | none => simp
  | some b => cases b <;> simp

/-- **Unconditional Double Unexploitability & Non-Negative Minimax Payoff of `raceCDEAction`
(`raceCDEAction_doubly_unexploitable`):**
1. `raceCDEAction k hypC hypD = .C → ℕ↓[ℒₒᵣ] ⊧ hypC`;
2. `raceCDEAction k hypC hypD = .D → ℕ↓[ℒₒᵣ] ⊧ hypD`;
3. Whenever `hypC` entails `oppAct = .C` in `ℕ↓[ℒₒᵣ]` and `hypD` entails `oppAct = .D` in
   `ℕ↓[ℒₒᵣ]`, `raceCDEAction` never suffers `(C, D)`, `(C, E)`, or `(D, E)` and guarantees
   non-negative payoff `0 ≤ (epdPayoff (raceCDEAction k hypC hypD) oppAct).1` against **every**
   opponent action `oppAct : Action3`! -/
theorem raceCDEAction_doubly_unexploitable (k : ℕ) (hypC hypD : ArithmeticSentence) :
    (raceCDEAction k hypC hypD = .C → ℕ↓[ℒₒᵣ] ⊧ hypC) ∧
    (raceCDEAction k hypC hypD = .D → ℕ↓[ℒₒᵣ] ⊧ hypD) ∧
    (∀ oppAct : Action3,
      (ℕ↓[ℒₒᵣ] ⊧ hypC → oppAct = .C) →
      (ℕ↓[ℒₒᵣ] ⊧ hypD → oppAct = .D) →
      (raceCDEAction k hypC hypD = .C → oppAct = .C) ∧
      (raceCDEAction k hypC hypD = .D → oppAct = .D) ∧
      0 ≤ (epdPayoff (raceCDEAction k hypC hypD) oppAct).1) := by
  have hsC : raceCDEAction k hypC hypD = .C → ℕ↓[ℒₒᵣ] ⊧ hypC := fun h =>
    proofRacePA_sound_left ((proofRacePA_eq_some_true_iff k hypC hypD).mpr
      ((raceCDEAction_eq_C_iff k hypC hypD).mp h))
  have hsD : raceCDEAction k hypC hypD = .D → ℕ↓[ℒₒᵣ] ⊧ hypD := fun h =>
    proofRacePA_sound_right ((proofRacePA_eq_some_false_iff k hypC hypD).mpr
      ((raceCDEAction_eq_D_iff k hypC hypD).mp h))
  refine ⟨hsC, hsD, fun oppAct hrepC hrepD => ⟨fun hC => hrepC (hsC hC),
    fun hD => hrepD (hsD hD), ?_⟩⟩
  cases ha : raceCDEAction k hypC hypD
  · rw [hrepC (hsC ha)]; decide
  · rw [hrepD (hsD ha)]; decide
  · cases oppAct <;> decide

/-! #### Consistency-Hinge Theorems: Why Simultaneous Proof-Race Cannot Escape `Con(𝗣𝗔)` -/

/-- **Zero-Overhead EFQ Preemption on `enumPADAG` (`precedesWeakPA_implies_no_earlier_bot`):**
because `checkDAGCore_efq` makes every `PADAGProof` of `⊥` a valid `checkPADAG` proof of *every*
sentence `hypC` at the **exact same index** `j` in `enumPADAG k`, `precedesWeakPA k hypD hypC`
with first `hypD`-proof index `i` literally implies that **no index `j < i` in `enumPADAG k`
proves `⊥`**! -/
theorem precedesWeakPA_implies_no_earlier_bot {k i : ℕ} {hypD hypC : ArithmeticSentence}
    (hw : precedesWeakPA k hypD hypC = true)
    (hi : firstProofIdx k hypD = some i) :
    ∃ (hil : i < (enumPADAG k).length),
      ∀ (j : ℕ) (hj : j < i),
        checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_trans hj hil)) ⊥ = false := by
  obtain ⟨hil, _, _⟩ := (firstProofIdx_eq_some_iff k hypD i).mp hi
  refine ⟨hil, fun j hj => ?_⟩
  by_contra hbot_ne
  have hbot : checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_trans hj hil)) ⊥ = true :=
    Bool.eq_true_of_not_eq_false hbot_ne
  have hC : checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_trans hj hil)) hypC = true :=
    checkDAGCore_efq hbot
  obtain ⟨iC, hiC, hiC_le⟩ := firstProofIdx_le_of_checkPADAG (Nat.lt_trans hj hil) hC
  simp only [precedesWeakPA, hi, hiC, decide_eq_true_eq] at hw
  omega

/-- **Strict-Race EFQ Preemption (`precedesStrictPA_implies_no_le_bot`):**
if `precedesStrictPA k hypC hypD = true` with `firstProofIdx k hypC = some i`, then **no index
`j ≤ i` in `enumPADAG k` proves `⊥`** (including `i` itself!). -/
theorem precedesStrictPA_implies_no_le_bot {k i : ℕ} {hypC hypD : ArithmeticSentence}
    (hs : precedesStrictPA k hypC hypD = true)
    (hi : firstProofIdx k hypC = some i) :
    ∃ (hil : i < (enumPADAG k).length),
      ∀ (j : ℕ) (hj : j ≤ i),
        checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_of_le_of_lt hj hil)) ⊥ = false := by
  obtain ⟨hil, _, _⟩ := (firstProofIdx_eq_some_iff k hypC i).mp hi
  refine ⟨hil, fun j hj => ?_⟩
  by_contra hbot_ne
  have hbot : checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_of_le_of_lt hj hil)) ⊥ = true :=
    Bool.eq_true_of_not_eq_false hbot_ne
  have hD : checkPADAG (GetElem.getElem (enumPADAG k) j (Nat.lt_of_le_of_lt hj hil)) hypD = true :=
    checkDAGCore_efq hbot
  obtain ⟨iD, hiD, hiD_le⟩ := firstProofIdx_le_of_checkPADAG (Nat.lt_of_le_of_lt hj hil) hD
  simp only [precedesStrictPA, hi, hiD, decide_eq_true_eq] at hs
  omega

/-- **Full-Budget Consistency Hinge on `enumPADAG` (`precedesWeakPA_and_unproved_implies_con`):**
if `raceCDEAction k hypC hypD = .D` while `proofSearchPA k hypC = false`, then
`proofSearchPA k ⊥ = false` (`ℕ↓[ℒₒᵣ] ⊧ ∼ boxPA k ⊥`). -/
theorem precedesWeakPA_and_unproved_implies_con {k : ℕ} {hypC hypD : ArithmeticSentence}
    (_hw : precedesWeakPA k hypD hypC = true)
    (hnoC : proofSearchPA k hypC = false) :
    proofSearchPA k ⊥ = false := by
  cases hb : proofSearchPA k ⊥ with
  | false => rfl
  | true =>
    have hC := proofSearchPA_efq (σ := hypC) hb
    rw [hnoC] at hC
    cases hC

/-! #### Internalized Proof-Length Witness Comparison & Consistency Hinge Inside `𝗜𝚺₁` / `𝗣𝗔` -/

/-- Arithmetized bounded weak witness-length comparison `boxPrecedesWeakPA k τ σ`:
asserts in `ℒₒᵣ` that `τ` has a valid `𝗣𝗔` DAG proof of length `a < k + 1` while `σ` has **no**
valid `𝗣𝗔` DAG proof of any strictly smaller length `b < a`. -/
def boxPrecedesWeakPA (k : ℕ) (τ σ : ArithmeticSentence) : ArithmeticSentence :=
  ∃¹ ((SmallD0.lt #0 (bnumAt 1 (k + 1))).toForm ⋏
      Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode τ)] ⋏
      (∀¹ ((SmallD0.lt #0 #1).toForm 🡒
           ∼(Semiformula.subst boxPASemi ![#0, bnumAt 2 (sentCode σ)]))))

/-- Arithmetized bounded strict witness-length comparison `boxPrecedesStrictPA k σ τ`:
asserts in `ℒₒᵣ` that `σ` has a valid `𝗣𝗔` DAG proof of length `a < k + 1` while `τ` has **no**
valid `𝗣𝗔` DAG proof of any length `≤ a` (equivalently, `¬ boxPASemi(a, ⌜τ⌝)`). -/
def boxPrecedesStrictPA (k : ℕ) (σ τ : ArithmeticSentence) : ArithmeticSentence :=
  ∃¹ ((SmallD0.lt #0 (bnumAt 1 (k + 1))).toForm ⋏
      Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode σ)] ⋏
      ∼(Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode τ)]))

/-- Model-evaluation characterization of `boxPrecedesWeakPA k τ σ` in any `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀`. -/
theorem eval_boxPrecedesWeakPA {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (k : ℕ) (τ σ : ArithmeticSentence) :
    V↓[ℒₒᵣ] ⊧ boxPrecedesWeakPA k τ σ ↔
      ∃ a : V, a < ((k + 1 : ℕ) : V) ∧ BoxCoreV false a (sentCode τ : V) ∧
        ∀ b : V, b < a → ¬ BoxCoreV false b (sentCode σ : V) := by
  change V ⊧/![] (boxPrecedesWeakPA k τ σ) ↔ _
  rw [boxPrecedesWeakPA, evalb_exs_iff]
  refine exists_congr fun a => ?_
  have ha1 : (a :> (![] : Fin 0 → V)) = ![a] := by funext i; fin_cases i; rfl
  rw [ha1, evalb_and_iff, evalb_and_iff, evalb_all_iff]
  have hlt1 : V ⊧/![a] (SmallD0.lt #0 (bnumAt 1 (k + 1))).toForm ↔ a < ((k + 1 : ℕ) : V) := by
    rw [SmallD0.eval_lt #0 (bnumAt 1 (k + 1)) ![a]]
    simp [Semiterm.valb, bnumAt, bnumAux_val]
  have hboxτ : V ⊧/![a] (Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode τ)]) ↔
      BoxCoreV false a (sentCode τ : V) := by
    simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
    have hv : (Semiterm.val ![a] Empty.elim ∘ ![#0, bnumAt 1 (sentCode τ)]) =
        ![a, (sentCode τ : V)] := by
      funext i; fin_cases i
      · rfl
      · simp [bnumAt, bnumAux_val]
    rw [hv]
    exact boxPASemi_eval a (sentCode τ : V)
  have hallσ : (∀ b : V, V ⊧/(b :> ![a])
      ((SmallD0.lt #0 #1).toForm 🡒
        ∼(Semiformula.subst boxPASemi ![#0, bnumAt 2 (sentCode σ)]))) ↔
      ∀ b : V, b < a → ¬ BoxCoreV false b (sentCode σ : V) := by
    refine forall_congr' fun b => ?_
    have hba : (b :> ![a]) = ![b, a] := by funext i; fin_cases i <;> rfl
    rw [hba, eval_imp, evalb_neg_iff]
    have hlt2 : V ⊧/![b, a] (SmallD0.lt #0 #1).toForm ↔ b < a := by
      rw [SmallD0.eval_lt #0 #1 ![b, a]]
      simp [Semiterm.valb]
    have hboxσ : V ⊧/![b, a] (Semiformula.subst boxPASemi ![#0, bnumAt 2 (sentCode σ)]) ↔
        BoxCoreV false b (sentCode σ : V) := by
      simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
      have hv : (Semiterm.val ![b, a] Empty.elim ∘ ![#0, bnumAt 2 (sentCode σ)]) =
          ![b, (sentCode σ : V)] := by
        funext i; fin_cases i
        · rfl
        · simp [bnumAt, bnumAux_val]
      rw [hv]
      exact boxPASemi_eval b (sentCode σ : V)
    rw [hlt2, hboxσ]
  rw [hlt1, hboxτ, hallσ]

/-- Model-evaluation characterization of `boxPrecedesStrictPA k τ σ` in any `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀`. -/
theorem eval_boxPrecedesStrictPA {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (k : ℕ) (τ σ : ArithmeticSentence) :
    V↓[ℒₒᵣ] ⊧ boxPrecedesStrictPA k τ σ ↔
      ∃ a : V, a < ((k + 1 : ℕ) : V) ∧ BoxCoreV false a (sentCode τ : V) ∧
        ¬ BoxCoreV false a (sentCode σ : V) := by
  change V ⊧/![] (boxPrecedesStrictPA k τ σ) ↔ _
  rw [boxPrecedesStrictPA, evalb_exs_iff]
  refine exists_congr fun a => ?_
  have ha1 : (a :> (![] : Fin 0 → V)) = ![a] := by funext i; fin_cases i; rfl
  rw [ha1, evalb_and_iff, evalb_and_iff, evalb_neg_iff]
  have hlt1 : V ⊧/![a] (SmallD0.lt #0 (bnumAt 1 (k + 1))).toForm ↔ a < ((k + 1 : ℕ) : V) := by
    rw [SmallD0.eval_lt #0 (bnumAt 1 (k + 1)) ![a]]
    simp [Semiterm.valb, bnumAt, bnumAux_val]
  have hbox1 : ∀ ρ : ArithmeticSentence,
      V ⊧/![a] (Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode ρ)]) ↔
      BoxCoreV false a (sentCode ρ : V) := by
    intro ρ
    simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
    have hv : (Semiterm.val ![a] Empty.elim ∘ ![#0, bnumAt 1 (sentCode ρ)]) =
        ![a, (sentCode ρ : V)] := by
      funext i; fin_cases i
      · rfl
      · simp [bnumAt, bnumAux_val]
    rw [hv]
    exact boxPASemi_eval a (sentCode ρ : V)
  rw [hlt1, hbox1 τ, hbox1 σ]

/-- **Internalized Equal-Budget Consistency Hinge in `𝗜𝚺₁` (`isigma1_race_hinge_boxPA`):**
for *every* budget `m : ℕ` and *every* `hypC, hypD`, `𝗜𝚺₁` (and hence `𝗣𝗔`) proves
`(boxPA m hypD ⋏ ∼ boxPA m hypC) 🡒 ∼ boxPA m ⊥`! -/
theorem isigma1_race_hinge_boxPA (m : ℕ) (hypC hypD : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ (boxPA m hypD ⋏ ∼ boxPA m hypC) 🡒 ∼ boxPA m ⊥ := by
  refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
  have eval_boxPA_V : ∀ σ : ArithmeticSentence,
      V↓[ℒₒᵣ] ⊧ boxPA m σ ↔ BoxCoreV false (m : V) (sentCode σ : V) := by
    intro σ
    change V ⊧/![] (Semiformula.subst boxPASemi ![bnum m, bnum (sentCode σ)]) ↔ _
    simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
    have hv : (Semiterm.val (![] : Fin 0 → V) Empty.elim ∘ ![bnum m, bnum (sentCode σ)]) =
        ![(m : V), (sentCode σ : V)] := by
      funext i; fin_cases i <;> simp [bnum, bnumAux_val]
    rw [hv, boxPASemi_eval]
  rw [models_imp_iff, models_and_iff, models_neg_iff, models_neg_iff,
    eval_boxPA_V, eval_boxPA_V, eval_boxPA_V]
  rintro ⟨_, hnoC⟩ hbot
  exact hnoC (boxCoreV_efq hbot)

theorem pa_race_hinge_boxPA (m : ℕ) (hypC hypD : ArithmeticSentence) :
    𝗣𝗔 ⊢ (boxPA m hypD ⋏ ∼ boxPA m hypC) 🡒 ∼ boxPA m ⊥ :=
  pa_of_isigma1 (isigma1_race_hinge_boxPA m hypC hypD)

/-- **Internalized Witness-Race Consistency Hinge (`isigma1_boxPrecedesWeakPA_no_earlier_bot`):**
inside `𝗜𝚺₁` (and `𝗣𝗔`), `boxPrecedesWeakPA k hypD hypC` provably implies that at the witnessing
proof length `a < k + 1` of `hypD`, **no proof of `⊥` exists at any length `b < a`**, and combining
with `∼ boxPA k hypC` provably yields full bounded consistency `∼ boxPA k ⊥`! -/
theorem isigma1_boxPrecedesWeakPA_no_earlier_bot (k : ℕ) (hypC hypD : ArithmeticSentence) :
    (𝗜𝚺₁ ⊢ boxPrecedesWeakPA k hypD hypC 🡒 boxPrecedesWeakPA k hypD ⊥) ∧
    (𝗜𝚺₁ ⊢ (boxPrecedesWeakPA k hypD hypC ⋏ ∼ boxPA k hypC) 🡒 ∼ boxPA k ⊥) ∧
    (𝗜𝚺₁ ⊢ boxPrecedesStrictPA k hypD hypC 🡒 boxPrecedesStrictPA k hypD ⊥) := by
  have h1 : 𝗜𝚺₁ ⊢ boxPrecedesWeakPA k hypD hypC 🡒 boxPrecedesWeakPA k hypD ⊥ := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_imp_iff, eval_boxPrecedesWeakPA (V := V), eval_boxPrecedesWeakPA (V := V)]
    rintro ⟨a, halt, haD, hnoC⟩
    exact ⟨a, halt, haD, fun b hba hbot => hnoC b hba (boxCoreV_efq hbot)⟩
  have h2 : 𝗜𝚺₁ ⊢ (boxPrecedesWeakPA k hypD hypC ⋏ ∼ boxPA k hypC) 🡒 ∼ boxPA k ⊥ := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    have eval_boxPA_V : ∀ σ : ArithmeticSentence,
        V↓[ℒₒᵣ] ⊧ boxPA k σ ↔ BoxCoreV false (k : V) (sentCode σ : V) := by
      intro σ
      change V ⊧/![] (Semiformula.subst boxPASemi ![bnum k, bnum (sentCode σ)]) ↔ _
      simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
      have hv : (Semiterm.val (![] : Fin 0 → V) Empty.elim ∘ ![bnum k, bnum (sentCode σ)]) =
          ![(k : V), (sentCode σ : V)] := by
        funext i; fin_cases i <;> simp [bnum, bnumAux_val]
      rw [hv, boxPASemi_eval]
    rw [models_imp_iff, models_and_iff, models_neg_iff, models_neg_iff,
      eval_boxPA_V, eval_boxPA_V]
    rintro ⟨_, hnoC⟩ hbot
    exact hnoC (boxCoreV_efq hbot)
  have h3 : 𝗜𝚺₁ ⊢ boxPrecedesStrictPA k hypD hypC 🡒 boxPrecedesStrictPA k hypD ⊥ := by
    refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_imp_iff, eval_boxPrecedesStrictPA (V := V), eval_boxPrecedesStrictPA (V := V)]
    rintro ⟨a, halt, haD, hnoC⟩
    exact ⟨a, halt, haD, fun hbot => hnoC (boxCoreV_efq hbot)⟩
  exact ⟨h1, h2, h3⟩

/-! ### 2.4 Length-Stratified Simultaneous Proof-Race (`proofRaceByLenPA`) & Exact `ℕ↓[ℒₒᵣ]` Adequacy -/

/-- Computable length-stratified weak witness comparison (`□τ ≼^{len}_k □σ`): returns `true` iff
there is a proof length `a ≤ k` with `proofSearchPA a τ = true` and `proofSearchPA b σ = false`
for every `b < a`. -/
def precedesByLenWeakPA (k : ℕ) (τ σ : ArithmeticSentence) : Bool :=
  (List.range (k + 1)).any fun a =>
    proofSearchPA a τ && (List.range a).all fun b => !proofSearchPA b σ

/-- Computable length-stratified strict witness comparison (`□σ ≺^{len}_k □τ`): returns `true` iff
there is a proof length `a ≤ k` with `proofSearchPA a σ = true` and `proofSearchPA a τ = false`
(equivalently, by `proofSearchPA_mono`, `proofSearchPA b τ = false` for all `b ≤ a`). -/
def precedesByLenStrictPA (k : ℕ) (σ τ : ArithmeticSentence) : Bool :=
  (List.range (k + 1)).any fun a =>
    proofSearchPA a σ && !proofSearchPA a τ

/-- Computable length-stratified simultaneous proof race (`proofRaceByLenPA`). -/
def proofRaceByLenPA (k : ℕ) (σ τ : ArithmeticSentence) : Option Bool :=
  if precedesByLenStrictPA k σ τ then some true
  else if precedesByLenWeakPA k τ σ then some false
  else none

/-- Computable 3-action rule driven by `proofRaceByLenPA`. -/
def raceByLenCDEAction (k : ℕ) (hypC hypD : ArithmeticSentence) : Action3 :=
  match proofRaceByLenPA k hypC hypD with
  | some true => .C
  | some false => .D
  | none => .E

theorem precedesByLenWeakPA_iff_exists (k : ℕ) (τ σ : ArithmeticSentence) :
    precedesByLenWeakPA k τ σ = true ↔
      ∃ a < k + 1, proofSearchPA a τ = true ∧ ∀ b < a, proofSearchPA b σ = false := by
  simp only [precedesByLenWeakPA, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true']

theorem precedesByLenStrictPA_iff_exists (k : ℕ) (σ τ : ArithmeticSentence) :
    precedesByLenStrictPA k σ τ = true ↔
      ∃ a < k + 1, proofSearchPA a σ = true ∧ proofSearchPA a τ = false := by
  simp only [precedesByLenStrictPA, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true']

/-- **Exact Standard-Model Adequacy of `boxPrecedesWeakPA` (`models_boxPrecedesWeakPA_iff`):**
closes the adequacy seam between the `𝗜𝚺₁`-internalized `ℒₒᵣ` sentence `boxPrecedesWeakPA k τ σ`
and the computable length-stratified witness comparison `precedesByLenWeakPA k τ σ`! -/
theorem models_boxPrecedesWeakPA_iff (k : ℕ) (τ σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ boxPrecedesWeakPA k τ σ ↔ precedesByLenWeakPA k τ σ = true := by
  rw [eval_boxPrecedesWeakPA (V := ℕ), precedesByLenWeakPA_iff_exists]
  simp only [Arithmetic.natCast_nat]
  refine exists_congr fun a => and_congr Iff.rfl (and_congr ?_ ?_)
  · simpa [Arithmetic.natCast_nat, searchOf] using boxCoreV_nat_iff false a τ
  · refine forall_congr' fun b => imp_congr_right fun _ => ?_
    have hb : BoxCoreV false b (sentCode σ) ↔ proofSearchPA b σ = true := by
      simpa [Arithmetic.natCast_nat, searchOf] using boxCoreV_nat_iff false b σ
    rw [hb, Bool.not_eq_true]

/-- **Exact Standard-Model Adequacy of `boxPrecedesStrictPA` (`models_boxPrecedesStrictPA_iff`).** -/
theorem models_boxPrecedesStrictPA_iff (k : ℕ) (σ τ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ boxPrecedesStrictPA k σ τ ↔ precedesByLenStrictPA k σ τ = true := by
  rw [eval_boxPrecedesStrictPA (V := ℕ), precedesByLenStrictPA_iff_exists]
  simp only [Arithmetic.natCast_nat]
  refine exists_congr fun a => and_congr Iff.rfl (and_congr ?_ ?_)
  · simpa [Arithmetic.natCast_nat, searchOf] using boxCoreV_nat_iff false a σ
  · have hb : BoxCoreV false a (sentCode τ) ↔ proofSearchPA a τ = true := by
      simpa [Arithmetic.natCast_nat, searchOf] using boxCoreV_nat_iff false a τ
    rw [hb, Bool.not_eq_true]

/-- Mutual exclusion of `precedesByLenStrictPA k σ τ` and `precedesByLenWeakPA k τ σ` (by
monotonicity `proofSearchPA_mono`). -/
theorem precedesByLenStrictPA_not_and_weak (k : ℕ) (σ τ : ArithmeticSentence) :
    ¬ (precedesByLenStrictPA k σ τ = true ∧ precedesByLenWeakPA k τ σ = true) := by
  rw [precedesByLenStrictPA_iff_exists, precedesByLenWeakPA_iff_exists]
  rintro ⟨⟨a, _, haσ, haτ⟩, ⟨c, _, hcτ, hnoσ⟩⟩
  by_cases hac : a < c
  · have hf := hnoσ a hac
    rw [haσ] at hf
    cases hf
  · have hca : c ≤ a := Nat.le_of_not_lt hac
    have ht := proofSearchPA_mono hca hcτ
    rw [haτ] at ht
    cases ht

/-- Guaspari–Solovay prelinearity for length-stratified search (`precedesByLen_or_iff_search`). -/
theorem precedesByLen_or_iff_search (k : ℕ) (σ τ : ArithmeticSentence) :
    (proofSearchPA k σ = true ∨ proofSearchPA k τ = true) ↔
      (precedesByLenStrictPA k σ τ = true ∨ precedesByLenWeakPA k τ σ = true) := by
  rw [precedesByLenStrictPA_iff_exists, precedesByLenWeakPA_iff_exists]
  constructor
  · intro h
    cases ht_k : proofSearchPA k τ with
    | false =>
      have hs_k : proofSearchPA k σ = true := by
        rcases h with hs | ht
        · exact hs
        · rw [ht_k] at ht; cases ht
      exact Or.inl ⟨k, Nat.lt_succ_self k, hs_k, ht_k⟩
    | true =>
      -- Minimal witness length `c ≤ k` for `τ` by strong induction on `c`
      have hex : ∀ c : ℕ, c < k + 1 → proofSearchPA c τ = true →
          (∃ a < k + 1, proofSearchPA a σ = true ∧ proofSearchPA a τ = false) ∨
          (∃ a < k + 1, proofSearchPA a τ = true ∧ ∀ b < a, proofSearchPA b σ = false) := by
        intro c
        induction c using Nat.strongRecOn with
        | ind c ih =>
          intro hck hcτ
          by_cases hprevτ : ∃ b < c, proofSearchPA b τ = true
          · obtain ⟨b, hbc, hbτ⟩ := hprevτ
            exact ih b hbc (Nat.lt_trans hbc hck) hbτ
          · by_cases hprevσ : ∃ b < c, proofSearchPA b σ = true
            · obtain ⟨b, hbc, hbσ⟩ := hprevσ
              have hbτ : proofSearchPA b τ = false :=
                Bool.eq_false_iff.mpr fun hbt => hprevτ ⟨b, hbc, hbt⟩
              exact Or.inl ⟨b, Nat.lt_trans hbc hck, hbσ, hbτ⟩
            · exact Or.inr ⟨c, hck, hcτ, fun b hbc =>
                Bool.eq_false_iff.mpr fun hbs => hprevσ ⟨b, hbc, hbs⟩⟩
      exact hex k (Nat.lt_succ_self k) ht_k
  · rintro (⟨a, ha, haσ, _⟩ | ⟨a, ha, haτ, _⟩)
    · exact Or.inl (proofSearchPA_mono (Nat.lt_succ_iff.mp ha) haσ)
    · exact Or.inr (proofSearchPA_mono (Nat.lt_succ_iff.mp ha) haτ)

@[simp] theorem proofRaceByLenPA_eq_some_true_iff (k : ℕ) (σ τ : ArithmeticSentence) :
    proofRaceByLenPA k σ τ = some true ↔ precedesByLenStrictPA k σ τ = true := by
  simp only [proofRaceByLenPA]
  split_ifs with h1 h2 <;> simp [h1]

@[simp] theorem proofRaceByLenPA_eq_some_false_iff (k : ℕ) (σ τ : ArithmeticSentence) :
    proofRaceByLenPA k σ τ = some false ↔ precedesByLenWeakPA k τ σ = true := by
  simp only [proofRaceByLenPA]
  split_ifs with h1 h2
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
    exact fun hw => precedesByLenStrictPA_not_and_weak k σ τ ⟨h1, hw⟩
  · simp [h2]
  · simp [h2]

@[simp] theorem proofRaceByLenPA_eq_none_iff (k : ℕ) (σ τ : ArithmeticSentence) :
    proofRaceByLenPA k σ τ = none ↔ (proofSearchPA k σ = false ∧ proofSearchPA k τ = false) := by
  simp only [proofRaceByLenPA]
  split_ifs with h1 h2
  · simp only [false_iff]
    rintro ⟨hs, ht⟩
    rcases (precedesByLen_or_iff_search k σ τ).mpr (Or.inl h1) with h | h <;> simp [hs, ht] at h
  · simp only [false_iff]
    rintro ⟨hs, ht⟩
    rcases (precedesByLen_or_iff_search k σ τ).mpr (Or.inr h2) with h | h <;> simp [hs, ht] at h
  · simp only [true_iff]
    cases hs : proofSearchPA k σ <;> cases ht : proofSearchPA k τ
    · exact ⟨rfl, rfl⟩
    · rcases (precedesByLen_or_iff_search k σ τ).mp (Or.inr ht) with h | h
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)
    · rcases (precedesByLen_or_iff_search k σ τ).mp (Or.inl hs) with h | h
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)
    · rcases (precedesByLen_or_iff_search k σ τ).mp (Or.inl hs) with h | h
      · exact False.elim (h1 h)
      · exact False.elim (h2 h)

/-- **Exact Partition / Trichotomy for `proofRaceByLenPA` (`proofRaceByLenPA_trichotomy`).** -/
theorem proofRaceByLenPA_trichotomy (k : ℕ) (σ τ : ArithmeticSentence) :
    let A := precedesByLenStrictPA k σ τ = true
    let B := precedesByLenWeakPA k τ σ = true
    let C := proofSearchPA k σ = false ∧ proofSearchPA k τ = false
    (A ∨ B ∨ C) ∧ ¬ (A ∧ B) ∧ ¬ (A ∧ C) ∧ ¬ (B ∧ C) := by
  dsimp only
  rw [← proofRaceByLenPA_eq_some_true_iff, ← proofRaceByLenPA_eq_some_false_iff,
    ← proofRaceByLenPA_eq_none_iff]
  cases h : proofRaceByLenPA k σ τ with
  | none => simp
  | some b => cases b <;> simp

theorem proofRaceByLenPA_sound_left {k : ℕ} {σ τ : ArithmeticSentence}
    (h : proofRaceByLenPA k σ τ = some true) : ℕ↓[ℒₒᵣ] ⊧ σ := by
  obtain ⟨a, _, haσ, _⟩ :=
    (precedesByLenStrictPA_iff_exists k σ τ).mp ((proofRaceByLenPA_eq_some_true_iff k σ τ).mp h)
  exact proofSearchPA_sound_nat haσ

theorem proofRaceByLenPA_sound_right {k : ℕ} {σ τ : ArithmeticSentence}
    (h : proofRaceByLenPA k σ τ = some false) : ℕ↓[ℒₒᵣ] ⊧ τ := by
  obtain ⟨a, _, haτ, _⟩ :=
    (precedesByLenWeakPA_iff_exists k τ σ).mp ((proofRaceByLenPA_eq_some_false_iff k σ τ).mp h)
  exact proofSearchPA_sound_nat haτ

/-- **False-Rival Collapse on the Right for `proofRaceByLenPA` (`proofRaceByLenPA_of_false_right`):**
if `ℕ↓[ℒₒᵣ] ⊧ ∼τ`, then `proofRaceByLenPA k σ τ = proofRacePA k σ τ` and
`proofRaceByLenPA k σ τ = some true ↔ proofSearchPA k σ = true`! -/
theorem proofRaceByLenPA_of_false_right {σ τ : ArithmeticSentence}
    (hfalse : ℕ↓[ℒₒᵣ] ⊧ ∼τ) (k : ℕ) :
    (proofRaceByLenPA k σ τ = some true ↔ proofSearchPA k σ = true) ∧
    proofRaceByLenPA k σ τ ≠ some false ∧
    proofRaceByLenPA k σ τ = proofRacePA k σ τ := by
  have hnτ : ¬ (ℕ↓[ℒₒᵣ] ⊧ τ) := (models_neg_iff τ).mp hfalse
  have hno_false : proofRaceByLenPA k σ τ ≠ some false :=
    fun hf => hnτ (proofRaceByLenPA_sound_right hf)
  have hiff : proofRaceByLenPA k σ τ = some true ↔ proofSearchPA k σ = true := by
    rw [proofRaceByLenPA_eq_some_true_iff, precedesByLenStrictPA_iff_exists]
    constructor
    · rintro ⟨a, ha, haσ, _⟩
      exact proofSearchPA_mono (Nat.lt_succ_iff.mp ha) haσ
    · intro hs
      have ht : proofSearchPA k τ = false :=
        Bool.eq_false_iff.mpr fun htk => hnτ (proofSearchPA_sound_nat htk)
      exact ⟨k, Nat.lt_succ_self k, hs, ht⟩
  obtain ⟨hiff_idx, hno_idx⟩ := proofRacePA_of_false_right hfalse k
  refine ⟨hiff, hno_false, ?_⟩
  cases hs : proofSearchPA k σ
  · have h1 : proofRaceByLenPA k σ τ = none := by
      cases hr : proofRaceByLenPA k σ τ with
      | none => rfl
      | some b =>
        cases b
        · exact False.elim (hno_false hr)
        · have ht := hiff.mp hr; rw [hs] at ht; cases ht
    have h2 : proofRacePA k σ τ = none := by
      cases hr : proofRacePA k σ τ with
      | none => rfl
      | some b =>
        cases b
        · exact False.elim (hno_idx hr)
        · have ht := hiff_idx.mp hr; rw [hs] at ht; cases ht
    rw [h1, h2]
  · rw [hiff.mpr hs, hiff_idx.mpr hs]

/-- **False-Rival Collapse on the Left for `proofRaceByLenPA` (`proofRaceByLenPA_of_false_left`).** -/
theorem proofRaceByLenPA_of_false_left {σ τ : ArithmeticSentence}
    (hfalse : ℕ↓[ℒₒᵣ] ⊧ ∼σ) (k : ℕ) :
    (proofRaceByLenPA k σ τ = some false ↔ proofSearchPA k τ = true) ∧
    proofRaceByLenPA k σ τ ≠ some true ∧
    proofRaceByLenPA k σ τ = proofRacePA k σ τ := by
  have hnσ : ¬ (ℕ↓[ℒₒᵣ] ⊧ σ) := (models_neg_iff σ).mp hfalse
  have hno_true : proofRaceByLenPA k σ τ ≠ some true :=
    fun ht => hnσ (proofRaceByLenPA_sound_left ht)
  have hiff : proofRaceByLenPA k σ τ = some false ↔ proofSearchPA k τ = true := by
    rw [proofRaceByLenPA_eq_some_false_iff, precedesByLenWeakPA_iff_exists]
    constructor
    · rintro ⟨a, ha, haτ, _⟩
      exact proofSearchPA_mono (Nat.lt_succ_iff.mp ha) haτ
    · intro ht
      exact ⟨k, Nat.lt_succ_self k, ht, fun b _ =>
        Bool.eq_false_iff.mpr fun hbs => hnσ (proofSearchPA_sound_nat hbs)⟩
  obtain ⟨hiff_idx, hno_idx⟩ := proofRacePA_of_false_left hfalse k
  refine ⟨hiff, hno_true, ?_⟩
  cases ht : proofSearchPA k τ
  · have h1 : proofRaceByLenPA k σ τ = none := by
      cases hr : proofRaceByLenPA k σ τ with
      | none => rfl
      | some b =>
        cases b
        · have hf := hiff.mp hr; rw [ht] at hf; cases hf
        · exact False.elim (hno_true hr)
    have h2 : proofRacePA k σ τ = none := by
      cases hr : proofRacePA k σ τ with
      | none => rfl
      | some b =>
        cases b
        · have hf := hiff_idx.mp hr; rw [ht] at hf; cases hf
        · exact False.elim (hno_idx hr)
    rw [h1, h2]
  · rw [hiff.mpr ht, hiff_idx.mpr ht]

/-- **Unconditional Double Unexploitability & Exact `boxPrecedesWeakPA` Consistency Hinge for
`raceByLenCDEAction` (`raceByLenCDEAction_doubly_unexploitable_and_hinge`):**
1. `raceByLenCDEAction` is doubly unexploitable with non-negative minimax EPD payoff `≥ 0`;
2. `raceByLenCDEAction k hypC hypD = .D ↔ ℕ↓[ℒₒᵣ] ⊧ boxPrecedesWeakPA k hypD hypC` (exact
   standard-model match with `isigma1_boxPrecedesWeakPA_no_earlier_bot`);
3. `raceByLenCDEAction k hypC hypD = .C ↔ ℕ↓[ℒₒᵣ] ⊧ boxPrecedesStrictPA k hypC hypD`;
4. Playing `.D` implies `precedesByLenWeakPA k hypD ⊥ = true` (no proof of `⊥` at any length
   strictly below the winning `hypD` proof), and when `proofSearchPA k hypC = false`, implies
   `proofSearchPA k ⊥ = false`! -/
theorem raceByLenCDEAction_doubly_unexploitable_and_hinge
    (k : ℕ) (hypC hypD : ArithmeticSentence) :
    (raceByLenCDEAction k hypC hypD = .C ↔ ℕ↓[ℒₒᵣ] ⊧ boxPrecedesStrictPA k hypC hypD) ∧
    (raceByLenCDEAction k hypC hypD = .D ↔ ℕ↓[ℒₒᵣ] ⊧ boxPrecedesWeakPA k hypD hypC) ∧
    (raceByLenCDEAction k hypC hypD = .D → precedesByLenWeakPA k hypD ⊥ = true) ∧
    (raceByLenCDEAction k hypC hypD = .D → proofSearchPA k hypC = false →
      proofSearchPA k ⊥ = false) ∧
    (∀ oppAct : Action3,
      (ℕ↓[ℒₒᵣ] ⊧ hypC → oppAct = .C) →
      (ℕ↓[ℒₒᵣ] ⊧ hypD → oppAct = .D) →
      (raceByLenCDEAction k hypC hypD = .C → oppAct = .C) ∧
      (raceByLenCDEAction k hypC hypD = .D → oppAct = .D) ∧
      0 ≤ (epdPayoff (raceByLenCDEAction k hypC hypD) oppAct).1) := by
  have hC_iff : raceByLenCDEAction k hypC hypD = .C ↔ precedesByLenStrictPA k hypC hypD = true := by
    simp only [raceByLenCDEAction, ← proofRaceByLenPA_eq_some_true_iff]
    cases proofRaceByLenPA k hypC hypD with
    | none => simp
    | some b => cases b <;> simp
  have hD_iff : raceByLenCDEAction k hypC hypD = .D ↔ precedesByLenWeakPA k hypD hypC = true := by
    simp only [raceByLenCDEAction, ← proofRaceByLenPA_eq_some_false_iff]
    cases proofRaceByLenPA k hypC hypD with
    | none => simp
    | some b => cases b <;> simp
  have hC_mod : raceByLenCDEAction k hypC hypD = .C ↔
      ℕ↓[ℒₒᵣ] ⊧ boxPrecedesStrictPA k hypC hypD :=
    hC_iff.trans (models_boxPrecedesStrictPA_iff k hypC hypD).symm
  have hD_mod : raceByLenCDEAction k hypC hypD = .D ↔
      ℕ↓[ℒₒᵣ] ⊧ boxPrecedesWeakPA k hypD hypC :=
    hD_iff.trans (models_boxPrecedesWeakPA_iff k hypD hypC).symm
  have hD_bot : raceByLenCDEAction k hypC hypD = .D → precedesByLenWeakPA k hypD ⊥ = true := by
    intro hD
    have hm := hD_mod.mp hD
    have hstep := models_of_provable (T := 𝗜𝚺₁) (M := ℕ↓[ℒₒᵣ]) inferInstance
      (isigma1_boxPrecedesWeakPA_no_earlier_bot k hypC hypD).1
    rw [models_imp_iff] at hstep
    exact (models_boxPrecedesWeakPA_iff k hypD ⊥).mp (hstep hm)
  have hD_con : raceByLenCDEAction k hypC hypD = .D → proofSearchPA k hypC = false →
      proofSearchPA k ⊥ = false := by
    intro _ hnoC
    cases hb : proofSearchPA k ⊥ with
    | false => rfl
    | true =>
      have hC := proofSearchPA_efq (σ := hypC) hb
      rw [hnoC] at hC; cases hC
  have hsC : raceByLenCDEAction k hypC hypD = .C → ℕ↓[ℒₒᵣ] ⊧ hypC := fun h =>
    proofRaceByLenPA_sound_left ((proofRaceByLenPA_eq_some_true_iff k hypC hypD).mpr (hC_iff.mp h))
  have hsD : raceByLenCDEAction k hypC hypD = .D → ℕ↓[ℒₒᵣ] ⊧ hypD := fun h =>
    proofRaceByLenPA_sound_right ((proofRaceByLenPA_eq_some_false_iff k hypC hypD).mpr (hD_iff.mp h))
  refine ⟨hC_mod, hD_mod, hD_bot, hD_con, fun oppAct hrepC hrepD => ⟨fun hC => hrepC (hsC hC),
    fun hD => hrepD (hsD hD), ?_⟩⟩
  cases ha : raceByLenCDEAction k hypC hypD
  · rw [hrepC (hsC ha)]; decide
  · rw [hrepD (hsD ha)]; decide
  · cases oppAct <;> decide

/-! ### 2.5 Unbounded Witness Comparison & Simultaneous-Search `FairBot` Cooperation (Dec 3 Note) -/

/-- Unbounded `ℒₒᵣ` strict witness-length comparison `dagPrecedesStrictPA σ τ` (`□σ ≺ □τ`):
`∃ a, boxPASemi(a, ⌜σ⌝) ∧ ¬ boxPASemi(a, ⌜τ⌝)`. -/
def dagPrecedesStrictPA (σ τ : ArithmeticSentence) : ArithmeticSentence :=
  ∃¹ (Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode σ)] ⋏
      ∼(Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode τ)]))

/-- Unbounded `ℒₒᵣ` weak witness-length comparison `dagPrecedesWeakPA τ σ` (`□τ ≼ □σ`):
`∃ a, boxPASemi(a, ⌜τ⌝) ∧ ∀ b < a, ¬ boxPASemi(b, ⌜σ⌝)`. -/
def dagPrecedesWeakPA (τ σ : ArithmeticSentence) : ArithmeticSentence :=
  ∃¹ (Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode τ)] ⋏
      (∀¹ ((SmallD0.lt #0 #1).toForm 🡒
           ∼(Semiformula.subst boxPASemi ![#0, bnumAt 2 (sentCode σ)]))))

theorem eval_dagPrecedesStrictPA {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (σ τ : ArithmeticSentence) :
    V↓[ℒₒᵣ] ⊧ dagPrecedesStrictPA σ τ ↔
      ∃ a : V, BoxCoreV false a (sentCode σ : V) ∧ ¬ BoxCoreV false a (sentCode τ : V) := by
  change V ⊧/![] (dagPrecedesStrictPA σ τ) ↔ _
  rw [dagPrecedesStrictPA, evalb_exs_iff]
  refine exists_congr fun a => ?_
  have ha1 : (a :> (![] : Fin 0 → V)) = ![a] := by funext i; fin_cases i; rfl
  rw [ha1, evalb_and_iff, evalb_neg_iff]
  have hbox1 : ∀ ρ : ArithmeticSentence,
      V ⊧/![a] (Semiformula.subst boxPASemi ![#0, bnumAt 1 (sentCode ρ)]) ↔
      BoxCoreV false a (sentCode ρ : V) := by
    intro ρ
    simp only [Semiformula.Evalb, Semiformula.subst, Semiformula.eval_substs]
    have hv : (Semiterm.val ![a] Empty.elim ∘ ![#0, bnumAt 1 (sentCode ρ)]) =
        ![a, (sentCode ρ : V)] := by
      funext i; fin_cases i
      · rfl
      · simp [bnumAt, bnumAux_val]
    rw [hv]
    exact boxPASemi_eval a (sentCode ρ : V)
  rw [hbox1 σ, hbox1 τ]

/-- **Internalized Asymmetry & Negative Persistence of `dagPrecedesStrictPA` in `𝗜𝚺₁`
(`isigma1_dagPrecedesStrictPA_laws`):**
1. `𝗜𝚺₁ ⊢ ∼(dagPrecedesStrictPA σ τ ⋏ dagPrecedesStrictPA τ σ)` (via `boxCoreV_mono`);
2. `𝗜𝚺₁ ⊢ (dagBoxPA σ ⋏ ∼ dagBoxPA τ) 🡒 dagPrecedesStrictPA σ τ` (a proved sentence strictly
   precedes an unproved sentence);
3. `𝗜𝚺₁ ⊢ dagPrecedesStrictPA σ τ 🡒 dagBoxPA σ`. -/
theorem isigma1_dagPrecedesStrictPA_laws (σ τ : ArithmeticSentence) :
    (𝗜𝚺₁ ⊢ ∼(dagPrecedesStrictPA σ τ ⋏ dagPrecedesStrictPA τ σ)) ∧
    (𝗜𝚺₁ ⊢ (dagBoxPA σ ⋏ ∼ dagBoxPA τ) 🡒 dagPrecedesStrictPA σ τ) ∧
    (𝗜𝚺₁ ⊢ dagPrecedesStrictPA σ τ 🡒 dagBoxPA σ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_neg_iff, models_and_iff, eval_dagPrecedesStrictPA (V := V),
      eval_dagPrecedesStrictPA (V := V)]
    rintro ⟨⟨a, haσ, hnaτ⟩, ⟨b, hbτ, hnbσ⟩⟩
    rcases le_total a b with hab | hba
    · exact hnbσ (boxCoreV_mono hab haσ)
    · exact hnaτ (boxCoreV_mono hba hbτ)
  · refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_imp_iff, models_and_iff, models_neg_iff, models_dagBoxOf_iff, models_dagBoxOf_iff,
      eval_dagPrecedesStrictPA (V := V)]
    rintro ⟨⟨a, haσ⟩, hnτ⟩
    exact ⟨a, haσ, fun haτ => hnτ ⟨a, haτ⟩⟩
  · refine Arithmetic.complete.{0} 𝗜𝚺₁ _ fun V _ _ => ?_
    rw [models_imp_iff, eval_dagPrecedesStrictPA (V := V), models_dagBoxOf_iff]
    rintro ⟨a, haσ, _⟩
    exact ⟨a, haσ⟩

local macro "gl_taut" : tactic =>
  `(tactic| refine gl_of_propTaut _ (fun _ => by
    simp only [List.foldr_nil, propEval_bot_eq_true, propEval_imp_eq_true, propEval_neg_eq_true,
      propEval_top_eq_true, propEval_conj_eq_true, propEval_disj_eq_true, propEval_iff_eq_true,
      propEval_boxPlus_eq_true]; try tauto))

/-- **Modal Simultaneous-Search `FairBot` Cooperation Rule in `GL`
(`gl_simultaneous_fairbot_rule`):**
formalizes the cooperation closure argument of `transhumanist_atom_understander` (Dec 3, 2026):
from `(□□c₁ ⋀ □□c₂ ⋀ ∼□⊥) ⟶ (c₁ ⋀ c₂)`, `c₁ ⟶ □c₁`, and `c₂ ⟶ □c₂`, `GL` derives `□c₁ ⋀ □c₂`
and `∼□⊥ ⟶ (c₁ ⋀ c₂)` via Löb induction on `□(c₁ ⋀ c₂)`. -/
theorem gl_simultaneous_fairbot_rule {α : Type*} {c₁ c₂ : ModalForm α}
    (hcond : ⊢_GL (.imp
      (ModalForm.conj (ModalForm.conj (.box (.box c₁)) (.box (.box c₂))) (ModalForm.neg (.box .bot)))
      (ModalForm.conj c₁ c₂)))
    (hv₁ : ⊢_GL (.imp c₁ (.box c₁)))
    (hv₂ : ⊢_GL (.imp c₂ (.box c₂))) :
    (⊢_GL (ModalForm.conj (.box c₁) (.box c₂))) ∧
    (⊢_GL (.imp (ModalForm.neg (.box .bot)) (ModalForm.conj c₁ c₂))) := by
  let P := ModalForm.conj c₁ c₂
  have hP_c1 : ⊢_GL (.imp (.box P) (.box c₁)) := .mp (.ax_K P c₁) (.nec (by dsimp only [P]; gl_taut))
  have hP_c2 : ⊢_GL (.imp (.box P) (.box c₂)) := .mp (.ax_K P c₂) (.nec (by dsimp only [P]; gl_taut))
  have hPP_c1 : ⊢_GL (.imp (.box (.box P)) (.box (.box c₁))) := .mp (.ax_K _ _) (.nec hP_c1)
  have hPP_c2 : ⊢_GL (.imp (.box (.box P)) (.box (.box c₂))) := .mp (.ax_K _ _) (.nec hP_c2)
  have hbot_P : ⊢_GL (.imp (.box .bot) (.box P)) := .mp (.ax_K .bot P) (.nec (by gl_taut))
  have h_c12 : ⊢_GL (.imp (.box c₁) (.imp (.box c₂) (.box P))) := by
    have h1 : ⊢_GL (.imp (.box c₁) (.box (.imp c₂ P))) :=
      .mp (.ax_K _ _) (.nec (by dsimp only [P]; gl_taut))
    have h2 : ⊢_GL (.imp (.box (.imp c₂ P)) (.imp (.box c₂) (.box P))) := .ax_K c₂ P
    exact .mp (.mp (by gl_taut) h1) h2
  have hP_boxP : ⊢_GL (.imp P (.box P)) :=
    .mp (.mp (.mp (by dsimp only [P]; gl_taut) hv₁) hv₂) h_c12
  have hstep : ⊢_GL (.imp (.box (.box P)) (.box P)) :=
    .mp (.mp (.mp (.mp (.mp (by dsimp only [P]; gl_taut) hPP_c1) hPP_c2) hcond) hP_boxP) hbot_P
  have hboxboxP : ⊢_GL (.box (.box P)) := .mp (.ax_L (.box P)) (.nec hstep)
  have hboxP : ⊢_GL (.box P) := .mp hstep hboxboxP
  have hbc1 : ⊢_GL (.box c₁) := .mp hP_c1 hboxP
  have hbc2 : ⊢_GL (.box c₂) := .mp hP_c2 hboxP
  have hbbc1 : ⊢_GL (.box (.box c₁)) := .nec hbc1
  have hbbc2 : ⊢_GL (.box (.box c₂)) := .nec hbc2
  exact ⟨.mp (.mp (by gl_taut) hbc1) hbc2,
    .mp (.mp (.mp (by gl_taut) hbbc1) hbbc2) hcond⟩

/-- **Arithmetical Simultaneous-Search `FairBot` Self-Cooperation in `𝗣𝗔`
(`pa_simultaneous_fairbot_symmetry_coop`):**
formalizes both halves of `transhumanist_atom_understander` (Dec 3, 2026) directly in `𝗣𝗔`:
1. Given symmetric simultaneous-race `FairBot` hypotheses for players `1` and `2` (`Cᵢ ∨ Dᵢ` under
   `□□Cⱼ`, mutual exclusion `∼(Cᵢ ⋏ Dᵢ)`, defection condition `Dᵢ 🡒 □(□Dⱼ ≺ □Dᵢ)`, and `Σ₁`-style
   verifiability of `Cᵢ`, `Dᵢ`, and `□Dᵢ ≺ □Dⱼ`), `𝗣𝗔` proves the double-box conditional lemma
   `(□□C₁ ⋏ □□C₂ ⋏ ∼□⊥) 🡒 (C₁ ⋏ C₂)`;
2. Combining (1) with Löb induction on `□(C₁ ⋏ C₂)` and standard-model adequacy
   (`models_dagBoxPA_iff_provable`), **`𝗣𝗔` unconditionally proves `C₁ ⋏ C₂ ⋏ □C₁ ⋏ □C₂`**! -/
theorem pa_simultaneous_fairbot_symmetry_coop
    {C₁ D₁ C₂ D₂ : ArithmeticSentence}
    (hpre₁ : 𝗣𝗔 ⊢ dagBoxPA (dagBoxPA C₂) 🡒 (C₁ ⋎ D₁))
    (hpre₂ : 𝗣𝗔 ⊢ dagBoxPA (dagBoxPA C₁) 🡒 (C₂ ⋎ D₂))
    (hexcl₁ : 𝗣𝗔 ⊢ ∼(C₁ ⋏ D₁))
    (hexcl₂ : 𝗣𝗔 ⊢ ∼(C₂ ⋏ D₂))
    (hdef₁ : 𝗣𝗔 ⊢ D₁ 🡒 dagBoxPA (dagPrecedesStrictPA D₂ D₁))
    (hdef₂ : 𝗣𝗔 ⊢ D₂ 🡒 dagBoxPA (dagPrecedesStrictPA D₁ D₂))
    (hvC₁ : 𝗣𝗔 ⊢ C₁ 🡒 dagBoxPA C₁)
    (hvC₂ : 𝗣𝗔 ⊢ C₂ 🡒 dagBoxPA C₂)
    (hvD₁ : 𝗣𝗔 ⊢ D₁ 🡒 dagBoxPA D₁)
    (hvD₂ : 𝗣𝗔 ⊢ D₂ 🡒 dagBoxPA D₂)
    (hvP₁₂ : 𝗣𝗔 ⊢ dagPrecedesStrictPA D₁ D₂ 🡒 dagBoxPA (dagPrecedesStrictPA D₁ D₂))
    (hvP₂₁ : 𝗣𝗔 ⊢ dagPrecedesStrictPA D₂ D₁ 🡒 dagBoxPA (dagPrecedesStrictPA D₂ D₁)) :
    (𝗣𝗔 ⊢ (dagBoxPA (dagBoxPA C₁) ⋏ dagBoxPA (dagBoxPA C₂) ⋏ ∼ dagBoxPA ⊥) 🡒 (C₁ ⋏ C₂)) ∧
    (𝗣𝗔 ⊢ C₁ ⋏ C₂ ⋏ dagBoxPA C₁ ⋏ dagBoxPA C₂) ∧
    (ℕ↓[ℒₒᵣ] ⊧ C₁ ⋏ C₂) := by
  let S₁₂ := dagPrecedesStrictPA D₁ D₂
  let S₂₁ := dagPrecedesStrictPA D₂ D₁
  -- `𝗣𝗔` proves `∼(□S₁₂ ⋏ □S₂₁ ⋏ ∼□⊥)` from `isigma1_dagPrecedesStrictPA_laws`
  have hasym : 𝗣𝗔 ⊢ S₁₂ 🡒 (S₂₁ 🡒 ⊥) := by
    obtain ⟨ha, _, _⟩ := isigma1_dagPrecedesStrictPA_laws D₁ D₂
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance (pa_of_isigma1 ha)
    rw [models_neg_iff, models_and_iff] at hm
    rw [models_imp_iff, models_imp_iff, models_bot_iff]
    exact fun h1 h2 => hm ⟨h1, h2⟩
  have hbox_asym : 𝗣𝗔 ⊢ dagBoxPA S₁₂ 🡒 dagBoxPA S₂₁ 🡒 dagBoxPA ⊥ := by
    have h1 := pa_mp (dagBoxPA_dist S₁₂ (S₂₁ 🡒 ⊥)) (dagBoxPA_nec hasym)
    have h2 := dagBoxPA_dist S₂₁ ⊥
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have m1 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h1
    have m2 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h2
    rw [models_imp_iff] at m1
    rw [models_imp_iff, models_imp_iff] at m2 ⊢
    exact fun hb1 hb2 => m2 (m1 hb1) hb2
  -- From `hexclᵢ`, `𝗣𝗔 ⊢ □Cᵢ 🡒 □Dᵢ 🡒 □⊥`
  have hbox_excl₁ : 𝗣𝗔 ⊢ dagBoxPA C₁ 🡒 dagBoxPA D₁ 🡒 dagBoxPA ⊥ := by
    have he : 𝗣𝗔 ⊢ C₁ 🡒 (D₁ 🡒 ⊥) := by
      refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
      have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hexcl₁
      rw [models_neg_iff, models_and_iff] at hm
      rw [models_imp_iff, models_imp_iff, models_bot_iff]
      exact fun hc hd => hm ⟨hc, hd⟩
    have h1 := pa_mp (dagBoxPA_dist C₁ (D₁ 🡒 ⊥)) (dagBoxPA_nec he)
    have h2 := dagBoxPA_dist D₁ ⊥
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have m1 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h1
    have m2 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h2
    rw [models_imp_iff] at m1
    rw [models_imp_iff, models_imp_iff] at m2 ⊢
    exact fun hc hd => m2 (m1 hc) hd
  have hbox_excl₂ : 𝗣𝗔 ⊢ dagBoxPA C₂ 🡒 dagBoxPA D₂ 🡒 dagBoxPA ⊥ := by
    have he : 𝗣𝗔 ⊢ C₂ 🡒 (D₂ 🡒 ⊥) := by
      refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
      have hm := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hexcl₂
      rw [models_neg_iff, models_and_iff] at hm
      rw [models_imp_iff, models_imp_iff, models_bot_iff]
      exact fun hc hd => hm ⟨hc, hd⟩
    have h1 := pa_mp (dagBoxPA_dist C₂ (D₂ 🡒 ⊥)) (dagBoxPA_nec he)
    have h2 := dagBoxPA_dist D₂ ⊥
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have m1 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h1
    have m2 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance h2
    rw [models_imp_iff] at m1
    rw [models_imp_iff, models_imp_iff] at m2 ⊢
    exact fun hc hd => m2 (m1 hc) hd
  have hneg12 := pa_of_isigma1 (isigma1_dagPrecedesStrictPA_laws D₁ D₂).2.1
  have hneg21 := pa_of_isigma1 (isigma1_dagPrecedesStrictPA_laws D₂ D₁).2.1
  -- Part 1: `(□□C₁ ⋏ □□C₂ ⋏ ∼□⊥) 🡒 (C₁ ⋏ C₂)` in `𝗣𝗔`
  have hcond : 𝗣𝗔 ⊢ (dagBoxPA (dagBoxPA C₁) ⋏ dagBoxPA (dagBoxPA C₂) ⋏ ∼ dagBoxPA ⊥) 🡒
      (C₁ ⋏ C₂) := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have mp1 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hpre₁)
    have mp2 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hpre₂)
    have md1 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hdef₁)
    have md2 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hdef₂)
    have mvc1 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvC₁)
    have mvc2 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvC₂)
    have mvd1 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvD₁)
    have mvd2 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvD₂)
    have mvp12 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvP₁₂)
    have mvp21 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvP₂₁)
    have masym := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hbox_asym
    rw [models_imp_iff, models_imp_iff] at masym
    have mex1 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hbox_excl₁
    rw [models_imp_iff, models_imp_iff] at mex1
    have mex2 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hbox_excl₂
    rw [models_imp_iff, models_imp_iff] at mex2
    have mn12 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hneg12)
    have mn21 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hneg21)
    rw [models_imp_iff, models_and_iff, models_and_iff, models_neg_iff, models_and_iff]
    rintro ⟨hbbc1, hbbc2, hnbot⟩
    have hc1_or_d1 := (models_or_iff _ _).mp (mp1 hbbc2)
    have hc2_or_d2 := (models_or_iff _ _).mp (mp2 hbbc1)
    have hnotD1 : ¬ (V↓[ℒₒᵣ] ⊧ D₁) := by
      intro hd1
      have hbs21 := md1 hd1
      have hbd1 := mvd1 hd1
      rcases hc2_or_d2 with hc2 | hd2
      · have hbc2 := mvc2 hc2
        have hnbd2 : V↓[ℒₒᵣ] ⊧ ∼ dagBoxPA D₂ :=
          (models_neg_iff _).mpr fun hbd2 => hnbot (mex2 hbc2 hbd2)
        have hs12 := mn12 ((models_and_iff _ _).mpr ⟨hbd1, hnbd2⟩)
        exact hnbot (masym (mvp12 hs12) hbs21)
      · exact hnbot (masym (md2 hd2) hbs21)
    have hnotD2 : ¬ (V↓[ℒₒᵣ] ⊧ D₂) := by
      intro hd2
      have hbs12 := md2 hd2
      have hbd2 := mvd2 hd2
      rcases hc1_or_d1 with hc1 | hd1
      · have hbc1 := mvc1 hc1
        have hnbd1 : V↓[ℒₒᵣ] ⊧ ∼ dagBoxPA D₁ :=
          (models_neg_iff _).mpr fun hbd1 => hnbot (mex1 hbc1 hbd1)
        have hs21 := mn21 ((models_and_iff _ _).mpr ⟨hbd2, hnbd1⟩)
        exact hnbot (masym hbs12 (mvp21 hs21))
      · exact hnbot (masym hbs12 (md1 hd1))
    exact ⟨hc1_or_d1.resolve_right hnotD1, hc2_or_d2.resolve_right hnotD2⟩
  -- Part 2: Löb closure on `□(C₁ ⋏ C₂)` + standard-model reflection in `ℕ↓[ℒₒᵣ]`
  let P := C₁ ⋏ C₂
  have hP_c1 : 𝗣𝗔 ⊢ dagBoxPA P 🡒 dagBoxPA C₁ :=
    pa_mp (dagBoxPA_dist P C₁) (dagBoxPA_nec (Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => by
      rw [models_imp_iff, models_and_iff]; exact And.left))
  have hP_c2 : 𝗣𝗔 ⊢ dagBoxPA P 🡒 dagBoxPA C₂ :=
    pa_mp (dagBoxPA_dist P C₂) (dagBoxPA_nec (Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => by
      rw [models_imp_iff, models_and_iff]; exact And.right))
  have hPP_c1 : 𝗣𝗔 ⊢ dagBoxPA (dagBoxPA P) 🡒 dagBoxPA (dagBoxPA C₁) :=
    pa_mp (dagBoxPA_dist _ _) (dagBoxPA_nec hP_c1)
  have hPP_c2 : 𝗣𝗔 ⊢ dagBoxPA (dagBoxPA P) 🡒 dagBoxPA (dagBoxPA C₂) :=
    pa_mp (dagBoxPA_dist _ _) (dagBoxPA_nec hP_c2)
  have hbot_P : 𝗣𝗔 ⊢ dagBoxPA ⊥ 🡒 dagBoxPA P :=
    pa_mp (dagBoxPA_dist ⊥ P) (dagBoxPA_nec (Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => by
      rw [models_imp_iff, models_bot_iff]; exact False.elim))
  have hP_boxP : 𝗣𝗔 ⊢ P 🡒 dagBoxPA P := by
    have hconj_in : 𝗣𝗔 ⊢ C₁ 🡒 C₂ 🡒 P := Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => by
      rw [models_imp_iff, models_imp_iff, models_and_iff]; exact fun a b => ⟨a, b⟩
    have hb1 := pa_mp (dagBoxPA_dist C₁ (C₂ 🡒 P)) (dagBoxPA_nec hconj_in)
    have hb2 := dagBoxPA_dist C₂ P
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have mv1 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvC₁)
    have mv2 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hvC₂)
    have m1 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hb1)
    have m2 := models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hb2
    rw [models_imp_iff, models_imp_iff] at m2
    rw [models_imp_iff, models_and_iff]
    rintro ⟨hc1, hc2⟩
    exact m2 (m1 (mv1 hc1)) (mv2 hc2)
  have hlob_step : 𝗣𝗔 ⊢ dagBoxPA (dagBoxPA P) 🡒 dagBoxPA P := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    have mpp1 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hPP_c1)
    have mpp2 := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hPP_c2)
    have mcond := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hcond)
    have mpbox := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hP_boxP)
    have mbot := (models_imp_iff _ _).mp
      (models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hbot_P)
    rw [models_imp_iff]
    intro hbbP
    rcases Classical.em (V↓[ℒₒᵣ] ⊧ dagBoxPA ⊥) with hbot | hnbot
    · exact mbot hbot
    · have hnb : V↓[ℒₒᵣ] ⊧ ∼ dagBoxPA ⊥ := (models_neg_iff _).mpr hnbot
      have hin : V↓[ℒₒᵣ] ⊧ dagBoxPA (dagBoxPA C₁) ⋏ dagBoxPA (dagBoxPA C₂) ⋏ ∼ dagBoxPA ⊥ :=
        (models_and_iff _ _).mpr ⟨mpp1 hbbP, (models_and_iff _ _).mpr ⟨mpp2 hbbP, hnb⟩⟩
      exact mpbox (mcond hin)
  have hboxP : 𝗣𝗔 ⊢ dagBoxPA P := pa_lob_rule hlob_step
  have hboxC1 : 𝗣𝗔 ⊢ dagBoxPA C₁ := pa_mp hP_c1 hboxP
  have hboxC2 : 𝗣𝗔 ⊢ dagBoxPA C₂ := pa_mp hP_c2 hboxP
  have hprovC1 : 𝗣𝗔 ⊢ C₁ :=
    (models_dagBoxPA_iff_provable C₁).mp
      (models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hboxC1)
  have hprovC2 : 𝗣𝗔 ⊢ C₂ :=
    (models_dagBoxPA_iff_provable C₂).mp
      (models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hboxC2)
  have hall : 𝗣𝗔 ⊢ C₁ ⋏ C₂ ⋏ dagBoxPA C₁ ⋏ dagBoxPA C₂ := by
    refine Arithmetic.complete.{0} 𝗣𝗔 _ fun V _ _ => ?_
    rw [models_and_iff, models_and_iff, models_and_iff]
    exact ⟨models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hprovC1,
      models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hprovC2,
      models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hboxC1,
      models_of_provable (T := 𝗣𝗔) (M := V↓[ℒₒᵣ]) inferInstance hboxC2⟩
  have hnat_both : ℕ↓[ℒₒᵣ] ⊧ C₁ ⋏ C₂ :=
    (models_and_iff _ _).mpr
      ⟨models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hprovC1,
       models_of_provable (T := 𝗣𝗔) (M := ℕ↓[ℒₒᵣ]) inferInstance hprovC2⟩
  exact ⟨hcond, hall, hnat_both⟩

/-- **Computable Simultaneous-Race `FairBot` vs `CooperateBot` & `DefectBot`
(`raceCDEAction_vs_cooperate_and_defect`):**
for all sufficiently large budgets `k ≥ k_hat`, both `raceCDEAction` and `raceByLenCDEAction`:
1. Output `.C` against any provable cooperator (`𝗣𝗔 ⊢ hypC`, `ℕ↓[ℒₒᵣ] ⊧ ∼ hypD`);
2. Output `.D` against any provable defector (`ℕ↓[ℒₒᵣ] ⊧ ∼ hypC`, `𝗣𝗔 ⊢ hypD`). -/
theorem raceCDEAction_vs_cooperate_and_defect :
    (∀ {hypC hypD : ArithmeticSentence}, (𝗣𝗔 ⊢ hypC) → (ℕ↓[ℒₒᵣ] ⊧ ∼ hypD) →
      ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        raceCDEAction k hypC hypD = .C ∧ raceByLenCDEAction k hypC hypD = .C) ∧
    (∀ {hypC hypD : ArithmeticSentence}, (ℕ↓[ℒₒᵣ] ⊧ ∼ hypC) → (𝗣𝗔 ⊢ hypD) →
      ∃ k_hat : ℕ, ∀ k ≥ k_hat,
        raceCDEAction k hypC hypD = .D ∧ raceByLenCDEAction k hypC hypD = .D) := by
  refine ⟨?_, ?_⟩
  · intro hypC hypD hC hnoD
    obtain ⟨k_hat, hk_hat⟩ := pa_complete_dag hC
    refine ⟨k_hat, fun k hk => ?_⟩
    have hs : proofSearchPA k hypC = true := proofSearchPA_mono hk hk_hat
    obtain ⟨h1, _, heq⟩ := proofRaceByLenPA_of_false_right hnoD k
    have hr_len : proofRaceByLenPA k hypC hypD = some true := h1.mpr hs
    have hr_idx : proofRacePA k hypC hypD = some true := heq ▸ hr_len
    simp [raceCDEAction, raceByLenCDEAction, hr_idx, hr_len]
  · intro hypC hypD hnoC hD
    obtain ⟨k_hat, hk_hat⟩ := pa_complete_dag hD
    refine ⟨k_hat, fun k hk => ?_⟩
    have hs : proofSearchPA k hypD = true := proofSearchPA_mono hk hk_hat
    obtain ⟨h1, _, heq⟩ := proofRaceByLenPA_of_false_left hnoC k
    have hr_len : proofRaceByLenPA k hypC hypD = some false := h1.mpr hs
    have hr_idx : proofRacePA k hypC hypD = some false := heq ▸ hr_len
    simp [raceCDEAction, raceByLenCDEAction, hr_idx, hr_len]

end SOA.Logic.ArithPA
