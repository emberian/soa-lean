import SOA.Logic.ProvabilityLogic

set_option autoImplicit false

/-!
# Modal Agents, First-Action Impossibility in `GL`, and Bimodal `CS₂` Stratification

Connects Gödel–Löb provability logic (`SOA.Logic.ProvabilityLogic`) to open-source program
equilibrium and Critch–Dennis–Russell Open Problem 10 (`SOA.Agency.OpenSource.OpenProblem10`),
formalizing three linked results on proof-searching modal agents:

1. **Part I — Payorian Substitution Identities, Löb-Free Cooperation, & Depth-2 Kripke Semantics:**
   * Proves the Löbian-absorption substitution identities
     `⊢_GL (□(□q ⟶ q) ⟷ □q)` (`gl_box_lob_iff_box`) and
     `⊢_GL (□(□□q ⟶ q) ⟷ □q)` (`gl_box_two_lob_iff_box`), together with the contrapositive
     last-world regress cutoffs (`gl_dia_neg_imp_last_world`, `gl_not_dia_box_and_dia_neg`,
     `gl_not_dia_box_and_dia_dia_neg`).
   * Constructs the explicit Payorian self-referential sentence `payorFixedPoint` via
     `modalFixedPoint` on `□(□x ⟶ x)` and proves `⊢_GL (p ⋀ □p)` (`gl_payor_self_cooperation`)
     and mutual cooperation (`gl_payor_mutual_cooperation`) in four Hilbert lines using only
     `K`, `mp`, and `nec` — with no auxiliary Löb sentence and no invocation of `.ax_L`.
   * Proves the exact depth-2 Kripke characterization (`payor_kripke_depth_two_gen`,
     `payor_kripke_depth_two`) on arbitrary Kripke frames without irreflexivity or finiteness,
     and exhibits a concrete two-world transitive (`K4`) model (`nonLobianTopModel`,
     `barasz_vs_payor_non_lobian_separation`) with a reflexive top world where Bárász's
     `FairBot` (`p ⟷ □q`) mutually defects while Payorian `FairBot` (`p ⟷ □(□p ⟶ q)`) still
     forces mutual cooperation.

2. **Part II — The Single-Modal First-Action Theorem & `CDEBot` Impossibility in `GL`:**
   * Defines `IsPurelyModal` (every atom occurrence lies strictly inside `□`, proved equivalent
     to `∀ x, φ.IsModalizedIn x = true`) and `evalAtInconsistent : ModalForm α → Bool`
     (evaluating every `□ψ` to `true` under `□⊥`).
   * Proves `gl_box_bot_eval` / `gl_modalized_first_action`: under `□⊥`, every purely modal
     formula collapses in `GL` to its constant Boolean value `evalAtInconsistent φ`, making it
     provably blind to arbitrary substitutions of opponent formulas
     (`gl_pure_modal_opponent_blind_at_box_bot`) and forcing at most one mutually exclusive
     first action (`gl_pure_modal_unique_first_action`).
   * Proves the Critch–`orthonormal` obstruction (`gl_orthonormal_obstruction`):
     `⊢_GL ((□(□⊥ ⟶ (p ⟷ q)) ⋀ ∼□⊥) ⟶ ∼(□p ⋀ □∼q))`, alongside a 3-world countermodel showing
     the obstruction disappears once opponents condition on consistency
     (`gl_pa_plus_con_escapes_orthonormal`).
   * Derives `gl_first_action_obstruction` and **`gl_single_modal_cdeBot_impossibility_of_modD`**
     (and `gl_single_modal_cdeBot_impossibility`): as long as the `.D` guard `actD` is purely
     modal and mutually exclusive with `actC` (`⊢_GL ∼(actC ⋀ actD)`), **no** choice of `.C` guard
     `actC` (even non-modal!) can achieve `(C, C)` with `DUPOC` (`dupocC ⟷ □c₁`) and `(D, D)` with
     `EUPOD` (`eupodD ⟷ □d₂`) in any consistent world (`w ⊨ ∼□⊥`) or in `GL`, plus the explicit
     `(E, E)` stall theorem for naive single-modal `CDEBot` (`gl_naive_cdeBot_stalls_vs_eupod`).

3. **Part III — Bimodal Carlson–Smoryński Logic (`CS₂`), Constructive Bimodal Fixed Points, & Stratified `CDEBot` Escape:**
   * Defines bimodal formulas `BiModalForm α` (`□₀` for a weak subsystem such as `IΣ₁`, `□₁`
     for a stronger ambient system such as `PA`) and the Hilbert calculus `CS2Derivable`
     (`⊢_CS2`): `GL` for `□₀` and `□₁`, subtheory inclusion `□₀p ⟶ □₁p`, and provable
     subsystem consistency `□₁(∼□₀⊥)`.
   * Proves **Bimodal Fixed-Point Uniqueness** (`cs2_modal_fixed_point_unique_box0Plus`,
     `cs2_modal_fixed_point_unique`, `cs2_modal_fixed_point_unique_rule`) across *all* formulas
     modalized in `□₀`/`□₁`, together with **Constructive Bimodal de Jongh–Sambin Fixed-Point
     Existence** (`cs2ModalFixedPoint0`, `cs2_modal_fixed_point0`, `cs2ModalFixedPoint1`,
     `cs2_modal_fixed_point1`, `cs2_modal_fixed_point`).
   * Establishes finite Kripke soundness (`cs2_sound`) and constructs a concrete 3-world bimodal
     Kripke frame (`threeWorldCS2Frame` on `Fin 3` with `R₀ = (<)` and `R₁ = {(0, 1)}`) proving
     consistency of `CS₂`, unprovability of `□₀⊥`, `□₁⊥`, `∼□₀⊥`, and `□₁(∼□₁⊥)`, and refuting
     unsound negative introspection `∼□₀p ⟶ □₁(∼□₀p)` (`cs2_not_derivable_neg_introspect`).
   * Proves that Stratified `CDEBot` (`actC = □₀ oppC`, `actD = ∼□₀ oppC ⋀ □₁ oppD`) escapes
     the single-modal impossibility in `CS₂` (`cs2_stratified_vs_dupoc`,
     `cs2_stratified_vs_eupod`, `cs2_stratified_self_play`), constructs genuine de Jongh–Sambin
     fixed points (`canonicalCDEvsDupocC`, `canonicalCDEvsEupodD`, `canonicalEupodD`, etc.) inside
     `cs2_stratified_cdeBot_escape`, and proves their **semantic non-triviality**
     (`canonical_stratified_fixedPoints_nontrivial`): the *exact same* constructed fixed-point
     formulas stall to `(E, E)` on the unstratified 3-world chain `R₀ = R₁ = (<)` where `□₁(∼□₀⊥)`
     fails, while achieving `(D, D)` on `threeWorldCS2Frame`!

## References

* G. Boolos, *The Logic of Provability*, Cambridge University Press (1993).
* C. Smoryński, *Self-Reference and Modal Logic*, Springer (1985).
* T. Carlson, *Modal logics with several operators and provability interpretations*,
  Israel J. Math. 54 (1986), 14–24.
* L. D. Beklemishev, *Bimodal logics for extensions of arithmetical theories*,
  J. Symb. Log. 61 (1996), 91–124.
* M. Bárász, P. Christiano, B. Fallenstein, M. Herreshoff, P. LaVictoire, E. Yudkowsky,
  *Robust Cooperation in the Prisoner's Dilemma: Program Equilibrium via Provability Logic*,
  arXiv:1401.5577 (2014).
* A. Critch, M. Dennis, S. Russell, *Cooperative and Uncooperative Institution Designs:
  Surprises and Problems in Open-Source Game Theory*, arXiv:2208.07006 (2022), Open Problem 10.
-/

namespace SOA.Logic.ModalAgents

section SingleModal

open SOA.Logic.ProvabilityLogic

/-- Propositional tautology solver for `GL`, wrapping `gl_of_propTaut`. -/
local macro "gl_taut" : tactic =>
  `(tactic| refine gl_of_propTaut _ (fun _ => by
    simp only [List.foldr_nil, propEval_bot_eq_true, propEval_imp_eq_true, propEval_neg_eq_true,
      propEval_top_eq_true, propEval_conj_eq_true, propEval_disj_eq_true, propEval_iff_eq_true,
      propEval_boxPlus_eq_true]; try tauto))

/-! ### Part 1. Payorian Substitution Identities, Löb-Free Cooperation, & Depth-2 Kripke Frames -/

section PayorianSubstitution

variable {α : Type*}

/-- **First Payorian substitution identity (`gl_box_lob_iff_box`):**
Löb's axiom and modal monotonicity collapse `□(□q ⟶ q)` to `□q` in `GL`, turning Bárász's
`FairBot` (`p ⟷ □q`) into Payor's first cooperation condition (`p ⟷ □(p ⟶ q)`). -/
theorem gl_box_lob_iff_box (q : ModalForm α) : ⊢_GL (□(□q ⟶ q) ⟷ □q) :=
  gl_iff_symm (gl_box_solves_payor1 q)

/-- **Second Payorian substitution identity (`gl_box_two_lob_iff_box`):**
`□(□□q ⟶ q)` is `GL`-equivalent to `□q`, turning Bárász's `FairBot` (`p ⟷ □q`) into Payor's
second cooperation condition (`p ⟷ □(□p ⟶ q)`). -/
theorem gl_box_two_lob_iff_box (q : ModalForm α) : ⊢_GL (□(□□q ⟶ q) ⟷ □q) :=
  gl_iff_symm (gl_box_solves_payor2 q)

/-- **Contrapositive of Löb's axiom (`gl_dia_neg_imp_last_world`):**
If `∼p` is possible (`◇∼p`), there is an accessible "last defecting world" where `p` fails
while `□p` holds (`◇(□p ⋀ ∼p)`). -/
theorem gl_dia_neg_imp_last_world (p : ModalForm α) : ⊢_GL (◇(∼p) ⟶ ◇(□p ⋀ ∼p)) := by
  have h1 : ⊢_GL (∼(□p ⋀ ∼p) ⟶ (□p ⟶ p)) := by gl_taut
  have h2 : ⊢_GL (□(∼(□p ⋀ ∼p)) ⟶ □p) := gl_comp (gl_box_mono h1) (.ax_L p)
  have h3 : ⊢_GL (□p ⟶ □(∼∼p)) := gl_box_mono (by gl_taut : ⊢_GL (p ⟶ ∼∼p))
  have h4 : ⊢_GL (□(∼(□p ⋀ ∼p)) ⟶ □(∼∼p)) := gl_comp h2 h3
  exact .mp (by dsimp only [ModalForm.dia]; gl_taut) h4

/-- **Refutation of the depth-2 Payorian betrayal regress (`gl_not_dia_box_and_dia_neg`):**
One substitution in Payor's `∼p ⟷ ◇(□p ⋀ ∼q)` against `∼q ⟷ ◇∼p` yields `◇(□p ⋀ ◇∼p)`, whose
negation is derivable directly in `GL`: `□p` at depth 1 refutes `∼p` at depth 2. -/
theorem gl_not_dia_box_and_dia_neg (p : ModalForm α) : ⊢_GL ∼(◇(□p ⋀ ◇(∼p))) := by
  have hnn : ⊢_GL (p ⟶ ∼∼p) := by gl_taut
  have hb : ⊢_GL (□p ⟶ □(∼∼p)) := gl_box_mono hnn
  have h1 : ⊢_GL ∼(□p ⋀ ◇(∼p)) :=
    .mp (by dsimp only [ModalForm.dia]; gl_taut :
      ⊢_GL ((□p ⟶ □(∼∼p)) ⟶ ∼(□p ⋀ ◇(∼p)))) hb
  exact .mp (by dsimp only [ModalForm.dia]; gl_taut) (.nec h1)

/-- **Refutation of the depth-3 Löbian substitution regress (`gl_not_dia_box_and_dia_dia_neg`):**
`□q` at depth 1 implies `□□q` (via `gl_four`), refuting `∼q` two steps further down (`◇◇∼q`). -/
theorem gl_not_dia_box_and_dia_dia_neg (q : ModalForm α) : ⊢_GL ∼(◇(□q ⋀ ◇(◇(∼q)))) := by
  have hnn : ⊢_GL (q ⟶ ∼∼q) := by gl_taut
  have hb1 : ⊢_GL (□q ⟶ ∼∼(□(∼∼q))) :=
    gl_comp (gl_box_mono hnn) (by gl_taut : ⊢_GL (□(∼∼q) ⟶ ∼∼(□(∼∼q))))
  have hb2 : ⊢_GL (□q ⟶ □(∼∼(□(∼∼q)))) := gl_comp (gl_four q) (gl_box_mono hb1)
  have h1 : ⊢_GL ∼(□q ⋀ ◇(◇(∼q))) :=
    .mp (by dsimp only [ModalForm.dia]; gl_taut :
      ⊢_GL ((□q ⟶ □(∼∼(□(∼∼q)))) ⟶ ∼(□q ⋀ ◇(◇(∼q))))) hb2
  exact .mp (by dsimp only [ModalForm.dia]; gl_taut) (.nec h1)

/-- Explicit constructive Payorian self-cooperation sentence computed via `modalFixedPoint` on
`□(□x ⟶ x)` (with zero auxiliary Löb diagonalization). -/
def payorFixedPoint [DecidableEq α] (x : α) : ModalForm α :=
  modalFixedPoint x (□(□(.atom x) ⟶ .atom x))

/-- `payorFixedPoint x` is free of `x` and satisfies the Payorian fixed-point equation
`⊢_GL (p ⟷ □(□p ⟶ p))`. -/
theorem gl_payorFixedPoint_iff [DecidableEq α] (x : α) :
    (payorFixedPoint x).HasAtom x = false ∧
    (⊢_GL (payorFixedPoint x ⟷ □(□(payorFixedPoint x) ⟶ payorFixedPoint x))) := by
  have hmod : (□(□(.atom x : ModalForm α) ⟶ .atom x)).IsModalizedIn x = true := rfl
  obtain ⟨hno, hfix⟩ := gl_modal_fixed_point hmod
  refine ⟨hno, ?_⟩
  simpa [payorFixedPoint, ModalForm.subst] using hfix

/-- **Payorian Self-Cooperation Without Auxiliary Diagonalization (`gl_payor_self_cooperation`):**
For any `p` satisfying `⊢_GL (p ⟷ □(□p ⟶ p))`, `p` and `□p` follow directly in four Hilbert
steps using only `.ax_k_imp`, `gl_box_mono` (`.ax_K` + `.nec`), `.mp`, and `.nec` — neither
Löb's axiom `.ax_L` nor an auxiliary Löb sentence is used. -/
theorem gl_payor_self_cooperation {p : ModalForm α} (hp : ⊢_GL (p ⟷ □(□p ⟶ p))) :
    ⊢_GL (p ⋀ □p) := by
  have h1 : ⊢_GL (□p ⟶ □(□p ⟶ p)) := gl_box_mono (.ax_k_imp p (□p))
  have h2 : ⊢_GL (□p ⟶ p) := gl_comp h1 (gl_iff_mpr hp)
  have h3 : ⊢_GL (□(□p ⟶ p)) := .nec h2
  have h4 : ⊢_GL p := .mp (gl_iff_mpr hp) h3
  exact gl_conj_intro h4 (.nec h4)

/-- Instantiating `gl_payor_self_cooperation` on `payorFixedPoint x`. -/
theorem gl_payorFixedPoint_cooperates [DecidableEq α] (x : α) :
    ⊢_GL (payorFixedPoint x ⋀ □(payorFixedPoint x)) :=
  gl_payor_self_cooperation (gl_payorFixedPoint_iff x).2

/-- **Two-Player Payorian Mutual Cooperation Without Löb's Axiom (`gl_payor_mutual_cooperation`):**
Any `p, q` satisfying `⊢_GL (p ⟷ □(□p ⟶ q))` and `⊢_GL (q ⟷ □(□q ⟶ p))` satisfy
`⊢_GL ((p ⋀ q) ⋀ (□p ⋀ □q))` purely from `K`, `mp`, and `nec` (without `.ax_L`). -/
theorem gl_payor_mutual_cooperation {p q : ModalForm α}
    (hp : ⊢_GL (p ⟷ □(□p ⟶ q))) (hq : ⊢_GL (q ⟷ □(□q ⟶ p))) :
    ⊢_GL ((p ⋀ q) ⋀ (□p ⋀ □q)) := by
  have h_bp_q : ⊢_GL (□p ⟶ q) := gl_comp (gl_box_mono (.ax_k_imp p (□q))) (gl_iff_mpr hq)
  have hp_der : ⊢_GL p := .mp (gl_iff_mpr hp) (.nec h_bp_q)
  have h_bq_p : ⊢_GL (□q ⟶ p) := gl_comp (gl_box_mono (.ax_k_imp q (□p))) (gl_iff_mpr hp)
  have hq_der : ⊢_GL q := .mp (gl_iff_mpr hq) (.nec h_bq_p)
  exact gl_conj_intro (gl_conj_intro hp_der hq_der) (gl_conj_intro (.nec hp_der) (.nec hq_der))

end PayorianSubstitution

/-! #### Depth-2 Kripke Frame Characterization & Non-Löbian Separation from Bárász `FairBot` -/

/-- General Kripke frame `(W, R)` with no finiteness, transitivity, or irreflexivity assumptions,
used to isolate the exact frame hypotheses needed by Payorian vs. Löbian cooperation. -/
structure GenKripkeFrame.{u} where
  W : Type u
  R : W → W → Prop

/-- General Kripke model over an arbitrary `GenKripkeFrame`. -/
structure GenKripkeModel.{u, v} (α : Type u) where
  frame : GenKripkeFrame.{v}
  val : frame.W → α → Prop

/-- Kripke forcing on a `GenKripkeModel`. -/
def genForces {α : Type*} (M : GenKripkeModel α) : M.frame.W → ModalForm α → Prop
  | w, .atom a => M.val w a
  | _, .bot => False
  | w, .imp p q => genForces M w p → genForces M w q
  | w, .box p => ∀ v, M.frame.R w v → genForces M v p

section KripkeDepthTwo

variable {α : Type*}

@[simp] theorem genForces_neg (M : GenKripkeModel α) (w : M.frame.W) (p : ModalForm α) :
    genForces M w (∼p) ↔ ¬ genForces M w p := Iff.rfl

@[simp] theorem genForces_conj (M : GenKripkeModel α) (w : M.frame.W) (p q : ModalForm α) :
    genForces M w (p ⋀ q) ↔ genForces M w p ∧ genForces M w q := by
  simp only [ModalForm.conj, ModalForm.neg, genForces]
  tauto

@[simp] theorem genForces_iff (M : GenKripkeModel α) (w : M.frame.W) (p q : ModalForm α) :
    genForces M w (p ⟷ q) ↔ (genForces M w p ↔ genForces M w q) := by
  simp only [ModalForm.iff, genForces_conj, genForces]
  tauto

@[simp] theorem genForces_boxPlus (M : GenKripkeModel α) (w : M.frame.W) (p : ModalForm α) :
    genForces M w (□⁺p) ↔ genForces M w p ∧ ∀ v, M.frame.R w v → genForces M v p := by
  simp only [ModalForm.boxPlus, genForces_conj, genForces]

/-- Embed any `FiniteGLModel` as a `GenKripkeModel` with identical forcing relation. -/
def toGenModel (M : FiniteGLModel α) : GenKripkeModel α where
  frame := ⟨M.frame.W, M.frame.R⟩
  val := M.val

theorem genForces_toGenModel_iff (M : FiniteGLModel α) (w : M.frame.W) (φ : ModalForm α) :
    genForces (toGenModel M) w φ ↔ forces M w φ := by
  induction φ generalizing w with
  | atom _ | bot => rfl
  | imp p q ihp ihq => simp only [genForces, forces, ihp w, ihq w]
  | box p ih => exact forall_congr' fun v => imp_congr_right fun _ => ih v

private theorem exists_succ_of_not_box_imp (M : GenKripkeModel α) (w : M.frame.W)
    {a b : ModalForm α} (h : ¬ genForces M w (□(a ⟶ b))) :
    ∃ v, M.frame.R w v ∧ genForces M v a ∧ ¬ genForces M v b := by
  by_contra hall
  exact h fun v hwv hva => Classical.byContradiction fun hvb => hall ⟨v, hwv, hva, hvb⟩

/-- **Exact Depth-2 Kripke Step (`payor_kripke_depth_two_step`):**
On *any* Kripke model `M` (requiring neither finiteness, irreflexivity, nor even transitivity!),
if `w₀ ⊨ p ⟷ □(□p ⟶ q)` at depth 0 and `w₁ ⊨ q ⟷ □(□q ⟶ p)` at every depth-1 child `w₁` of
`w₀`, then `w₀ ⊨ p`: assuming `¬p` at `w₀` produces `w₁` (`R w₀ w₁`) with `w₁ ⊨ □p` and
`w₁ ⊨ ¬q`, which produces a depth-2 world `w₂` (`R w₁ w₂`) with `w₂ ⊨ ¬p`, contradicting
`w₁ ⊨ □p`. -/
theorem payor_kripke_depth_two_step (M : GenKripkeModel α) (w₀ : M.frame.W)
    {p q : ModalForm α}
    (hp₀ : genForces M w₀ (p ⟷ □(□p ⟶ q)))
    (hq₁ : genForces M w₀ (□(q ⟷ □(□q ⟶ p)))) :
    genForces M w₀ p := by
  rw [genForces_iff] at hp₀
  by_contra hnp₀
  have hnot_box : ¬ genForces M w₀ (□(□p ⟶ q)) := fun hb => hnp₀ (hp₀.mpr hb)
  obtain ⟨w₁, hw₀₁, hbox_p₁, hnq₁⟩ := exists_succ_of_not_box_imp M w₀ hnot_box
  have hq_iff₁ : genForces M w₁ q ↔ genForces M w₁ (□(□q ⟶ p)) :=
    (genForces_iff M w₁ _ _).mp (hq₁ w₁ hw₀₁)
  have hnot_box₂ : ¬ genForces M w₁ (□(□q ⟶ p)) := fun hb => hnq₁ (hq_iff₁.mpr hb)
  obtain ⟨w₂, hw₁₂, _, hnp₂⟩ := exists_succ_of_not_box_imp M w₁ hnot_box₂
  exact hnp₂ (hbox_p₁ w₂ hw₁₂)

/-- **General Depth-2 Payorian Cooperation (`payor_kripke_depth_two_gen`):**
On *any* Kripke frame `(W, R)` whatsoever, `□⁺(p ⟷ □(□p ⟶ q))` and `□⁺(q ⟷ □(□q ⟶ p))` at
`w₀` force mutual cooperation `p ⋀ q` at `w₀` in depth ≤ 2; if `R` is transitive (`K4`), they
also force `□p ⋀ □q` at `w₀`. -/
theorem payor_kripke_depth_two_gen (M : GenKripkeModel α) (w₀ : M.frame.W)
    {p q : ModalForm α}
    (hp : genForces M w₀ (□⁺(p ⟷ □(□p ⟶ q))))
    (hq : genForces M w₀ (□⁺(q ⟷ □(□q ⟶ p)))) :
    genForces M w₀ (p ⋀ q) := by
  rw [genForces_boxPlus] at hp hq
  rw [genForces_conj]
  exact ⟨payor_kripke_depth_two_step M w₀ hp.1 hq.2,
    payor_kripke_depth_two_step M w₀ hq.1 hp.2⟩

/-- Transitive (`K4`) strengthening of `payor_kripke_depth_two_gen` on arbitrary frames without
Löb's irreflexivity/converse-well-foundedness condition. -/
theorem payor_kripke_depth_two_transitive (M : GenKripkeModel α)
    (htrans : ∀ u v w, M.frame.R u v → M.frame.R v w → M.frame.R u w)
    (w₀ : M.frame.W) {p q : ModalForm α}
    (hp : genForces M w₀ (□⁺(p ⟷ □(□p ⟶ q))))
    (hq : genForces M w₀ (□⁺(q ⟷ □(□q ⟶ p)))) :
    genForces M w₀ ((p ⋀ q) ⋀ (□p ⋀ □q)) := by
  have hpq₀ := payor_kripke_depth_two_gen M w₀ hp hq
  rw [genForces_boxPlus] at hp hq
  rw [genForces_conj]
  refine ⟨hpq₀, (genForces_conj M w₀ _ _).mpr ⟨fun w₁ hw₀₁ => ?_, fun w₁ hw₀₁ => ?_⟩⟩
  · exact payor_kripke_depth_two_step M w₁ (hp.2 w₁ hw₀₁)
      (fun w₂ hw₁₂ => hq.2 w₂ (htrans w₀ w₁ w₂ hw₀₁ hw₁₂))
  · exact payor_kripke_depth_two_step M w₁ (hq.2 w₁ hw₀₁)
      (fun w₂ hw₁₂ => hp.2 w₂ (htrans w₀ w₁ w₂ hw₀₁ hw₁₂))

/-- **Depth-2 Kripke Characterization on `FiniteGLModel` (`payor_kripke_depth_two`):**
On any finite irreflexive transitive frame, `□⁺(p ⟷ □(□p ⟶ q))` and `□⁺(q ⟷ □(□q ⟶ p))`
at `w₀` force `(p ⋀ q) ⋀ (□p ⋀ □q)` via depth-2 simulation without well-founded induction. -/
theorem payor_kripke_depth_two (M : FiniteGLModel α) (w₀ : M.frame.W)
    {p q : ModalForm α}
    (hp : forces M w₀ (□⁺(p ⟷ □(□p ⟶ q))))
    (hq : forces M w₀ (□⁺(q ⟷ □(□q ⟶ p)))) :
    forces M w₀ ((p ⋀ q) ⋀ (□p ⋀ □q)) := by
  rw [← genForces_toGenModel_iff] at hp hq ⊢
  exact payor_kripke_depth_two_transitive (toGenModel M) M.frame.trans w₀ hp hq

/-- Concrete 2-world transitive (`K4`) frame `0 → 1 ↺` where root `0` is irreflexive and
consistent (`0` sees `1`), while top world `1` is reflexive (`R 1 1`), dropping Löb's axiom at
the top world while preserving strict transitivity everywhere. -/
abbrev nonLobianTopFrame : GenKripkeFrame.{0} where
  W := Fin 2
  R _ j := j = (1 : Fin 2)

theorem nonLobianTopFrame_trans :
    ∀ u v w : nonLobianTopFrame.W,
      nonLobianTopFrame.R u v → nonLobianTopFrame.R v w → nonLobianTopFrame.R u w :=
  fun _ _ _ _ hvw => hvw

theorem nonLobianTopFrame_root_irrefl : ¬ nonLobianTopFrame.R (0 : Fin 2) (0 : Fin 2) := by
  decide

/-- Explicit model on `nonLobianTopFrame` setting all atoms to `False`. -/
abbrev nonLobianTopModel : GenKripkeModel ℕ where
  frame := nonLobianTopFrame
  val _ _ := False

/-- **Non-Löbian Transitive Separation (`barasz_vs_payor_non_lobian_separation`):**
On the 2-world transitive (`K4`) frame `nonLobianTopFrame` (`0 → 1 ↺`), where root `0` is
consistent (`0 ⊨ ∼□⊥`) and Löb's axiom is dropped at top world `1`:
1. **Bárász's `FairBot` fails:** `nonLobianTopModel` satisfies `□⁺(p ⟷ □q)` and `□⁺(q ⟷ □p)`
   at root `0` (indeed at every world) together with `0 ⊨ ∼□⊥`, yet both players defect
   (`0 ⊨ ∼p ⋀ ∼q`).
2. **Payorian `FairBot` still cooperates:** for *every* valuation `V` on `nonLobianTopFrame`
   and *every* pair of formulas `p, q` satisfying `0 ⊨ □⁺(p ⟷ □(□p ⟶ q))` and
   `0 ⊨ □⁺(q ⟷ □(□q ⟶ p))`, mutual cooperation `0 ⊨ (p ⋀ q) ⋀ (□p ⋀ □q)` holds! -/
theorem barasz_vs_payor_non_lobian_separation :
    (genForces nonLobianTopModel (0 : Fin 2) (∼(□.bot)) ∧
     genForces nonLobianTopModel (0 : Fin 2) (□⁺(.atom 0 ⟷ □(.atom 1))) ∧
     genForces nonLobianTopModel (0 : Fin 2) (□⁺(.atom 1 ⟷ □(.atom 0))) ∧
     genForces nonLobianTopModel (0 : Fin 2) (∼(.atom 0) ⋀ ∼(.atom 1))) ∧
    (∀ (V : Fin 2 → α → Prop) (p q : ModalForm α),
      let M : GenKripkeModel α := ⟨nonLobianTopFrame, V⟩
      genForces M (0 : Fin 2) (□⁺(p ⟷ □(□p ⟶ q))) →
      genForces M (0 : Fin 2) (□⁺(q ⟷ □(□q ⟶ p))) →
      genForces M (0 : Fin 2) ((p ⋀ q) ⋀ (□p ⋀ □q))) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun V p q hp hq =>
    payor_kripke_depth_two_transitive ⟨nonLobianTopFrame, V⟩ nonLobianTopFrame_trans
      (0 : Fin 2) hp hq⟩
  · intro hbot
    exact hbot (1 : Fin 2) rfl
  · rw [genForces_boxPlus]
    have hall : ∀ w : nonLobianTopModel.frame.W,
        genForces nonLobianTopModel w (.atom 0 ⟷ □(.atom 1)) := by
      intro w
      rw [genForces_iff]
      exact ⟨fun h => False.elim h, fun hbox => hbox (1 : Fin 2) rfl⟩
    exact ⟨hall (0 : Fin 2), fun v _ => hall v⟩
  · rw [genForces_boxPlus]
    have hall : ∀ w : nonLobianTopModel.frame.W,
        genForces nonLobianTopModel w (.atom 1 ⟷ □(.atom 0)) := by
      intro w
      rw [genForces_iff]
      exact ⟨fun h => False.elim h, fun hbox => hbox (1 : Fin 2) rfl⟩
    exact ⟨hall (0 : Fin 2), fun v _ => hall v⟩
  · rw [genForces_conj]
    exact ⟨id, id⟩

end KripkeDepthTwo

/-! ### Part 2. The Single-Modal First-Action Theorem & `CDEBot` Impossibility in `GL` -/

section FirstActionImpossibility

variable {α β : Type*}

/-- Explosion under `□`: if `⊥` is provable (`□⊥`), every formula `ψ` is provable (`□ψ`). -/
theorem gl_box_bot_imp_box (ψ : ModalForm α) : ⊢_GL (□.bot ⟶ □ψ) :=
  gl_box_mono (by gl_taut : ⊢_GL (.bot ⟶ ψ))

/-- Modalized Gödel's Second Incompleteness Theorem in `GL`: `⊢_GL (□(∼□⊥) ⟶ □⊥)`. -/
theorem gl_box_con_imp_box_bot : ⊢_GL (□(∼(□(.bot : ModalForm α))) ⟶ □.bot) :=
  .ax_L .bot

/-- Contrapositive form of Gödel's Second Incompleteness Theorem in `GL`:
`⊢_GL (∼□⊥ ⟶ ∼□(∼□⊥))`. -/
theorem gl_goedel_second : ⊢_GL (∼(□(.bot : ModalForm α)) ⟶ ∼(□(∼(□.bot)))) :=
  .mp (by gl_taut : ⊢_GL ((□(∼(□.bot)) ⟶ □.bot) ⟶ (∼(□.bot) ⟶ ∼(□(∼(□.bot))))))
    gl_box_con_imp_box_bot

/-- Consistency `∼□⊥` is unprovable in `GL` over any atom type `α`. -/
theorem gl_not_derivable_neg_box_bot : ¬ (⊢_GL (∼(□(.bot : ModalForm α)))) := by
  intro h
  let F : FiniteGLFrame.{0} :=
    { W := Unit
      R := fun _ _ => False
      irrefl := fun _ hf => hf
      trans := fun _ _ _ hf _ => hf }
  have hs := gl_sound h ⟨F, fun _ _ => False⟩ ()
  exact hs (fun _ hf => False.elim hf)

/-- `□⊥` is also unprovable in `GL` over any atom type `α` (witnessed on the 2-world chain). -/
theorem gl_not_derivable_box_bot : ¬ (⊢_GL (□(.bot : ModalForm α))) := by
  intro h
  let F : FiniteGLFrame.{0} :=
    { W := Fin 2
      R := fun i j => i.val < j.val
      irrefl := fun w hw => Nat.lt_irrefl w.val hw
      trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2 }
  have hs := gl_sound h ⟨F, fun _ _ => False⟩ 0
  exact hs 1 Nat.zero_lt_one

/-- Simultaneous substitution replacing every atom `a : α` by `σ a : ModalForm β`. -/
def ModalForm_bind (σ : α → ModalForm β) : ModalForm α → ModalForm β
  | .atom a => σ a
  | .bot => .bot
  | .imp p q => .imp (ModalForm_bind σ p) (ModalForm_bind σ q)
  | .box p => .box (ModalForm_bind σ p)

/-- `GL` derivability is closed under arbitrary simultaneous substitution `ModalForm_bind`. -/
theorem gl_bind {φ : ModalForm α} (h : ⊢_GL φ) (σ : α → ModalForm β) :
    ⊢_GL (ModalForm_bind σ φ) := by
  induction h with
  | ax_k_imp _ _ => exact .ax_k_imp _ _
  | ax_s_imp _ _ _ => exact .ax_s_imp _ _ _
  | ax_dne _ => exact .ax_dne _
  | ax_K _ _ => exact .ax_K _ _
  | ax_L _ => exact .ax_L _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

/-- A formula is **purely modal** (equivalently, fully modalized in all atoms) when no atom
occurs outside the scope of a `□` operator. Every closed formula (`φ.atoms = []`) and every
modal agent template that inspects itself and its opponent solely via proof search `□(...)`
satisfies `IsPurelyModal φ = true`. -/
def IsPurelyModal : ModalForm α → Bool
  | .atom _ => false
  | .bot => true
  | .imp p q => IsPurelyModal p && IsPurelyModal q
  | .box _ => true

/-- `IsPurelyModal φ` holds iff `φ` is modalized in every atom `x : α`. -/
theorem isPurelyModal_iff_forall_isModalizedIn [DecidableEq α] (φ : ModalForm α) :
    IsPurelyModal φ = true ↔ ∀ x : α, φ.IsModalizedIn x = true := by
  induction φ with
  | atom a =>
    simp only [IsPurelyModal, Bool.false_eq_true, false_iff, Classical.not_forall]
    exact ⟨a, by simp [ModalForm.IsModalizedIn]⟩
  | bot => simp [IsPurelyModal, ModalForm.IsModalizedIn]
  | imp p q ihp ihq =>
    simp only [IsPurelyModal, ModalForm.IsModalizedIn, Bool.and_eq_true, ihp, ihq]
    exact ⟨fun ⟨hp, hq⟩ x => ⟨hp x, hq x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩
  | box _ => simp [IsPurelyModal, ModalForm.IsModalizedIn]

/-- Every atom-free (closed) formula is purely modal. -/
theorem isPurelyModal_of_atoms_nil {φ : ModalForm α} (h : φ.atoms = []) :
    IsPurelyModal φ = true := by
  induction φ with
  | atom a => simp [ModalForm.atoms] at h
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [ModalForm.atoms, List.append_eq_nil_iff] at h
    simp [IsPurelyModal, ihp h.1, ihq h.2]
  | box _ => rfl

/-- Constant Boolean evaluation of a modal formula under inconsistency (`□⊥`), where every
boxed subformula `□ψ` evaluates to `true`. -/
def evalAtInconsistent : ModalForm α → Bool
  | .atom _ => false
  | .bot => false
  | .imp p q => !(evalAtInconsistent p) || evalAtInconsistent q
  | .box _ => true

@[simp] theorem evalAtInconsistent_neg (p : ModalForm α) :
    evalAtInconsistent (∼p) = !evalAtInconsistent p := by
  simp [ModalForm.neg, evalAtInconsistent]

@[simp] theorem evalAtInconsistent_top :
    evalAtInconsistent (ModalForm.top : ModalForm α) = true := by
  simp [ModalForm.top, evalAtInconsistent]

@[simp] theorem evalAtInconsistent_conj (p q : ModalForm α) :
    evalAtInconsistent (p ⋀ q) = (evalAtInconsistent p && evalAtInconsistent q) := by
  cases h1 : evalAtInconsistent p <;> cases h2 : evalAtInconsistent q <;>
    simp [ModalForm.conj, evalAtInconsistent, h1, h2]

@[simp] theorem evalAtInconsistent_iff (p q : ModalForm α) :
    evalAtInconsistent (p ⟷ q) = (evalAtInconsistent p == evalAtInconsistent q) := by
  cases h1 : evalAtInconsistent p <;> cases h2 : evalAtInconsistent q <;>
    simp [ModalForm.iff, evalAtInconsistent, h1, h2]

/-- Purely modal formulas remain purely modal under any substitution `ModalForm_bind`. -/
theorem isPurelyModal_bind {φ : ModalForm α} (hmod : IsPurelyModal φ = true)
    (σ : α → ModalForm β) : IsPurelyModal (ModalForm_bind σ φ) = true := by
  induction φ with
  | atom a => simp [IsPurelyModal] at hmod
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [IsPurelyModal, Bool.and_eq_true] at hmod
    simp [ModalForm_bind, IsPurelyModal, ihp hmod.1, ihq hmod.2]
  | box _ => rfl

/-- Purely modal formulas have the **exact same** `evalAtInconsistent` value under every
substitution `σ`, because every atom sits strictly inside `□` where `evalAtInconsistent` is
constantly `true`. -/
theorem evalAtInconsistent_bind {φ : ModalForm α} (hmod : IsPurelyModal φ = true)
    (σ : α → ModalForm β) :
    evalAtInconsistent (ModalForm_bind σ φ) = evalAtInconsistent φ := by
  induction φ with
  | atom a => simp [IsPurelyModal] at hmod
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [IsPurelyModal, Bool.and_eq_true] at hmod
    simp [ModalForm_bind, evalAtInconsistent, ihp hmod.1, ihq hmod.2]
  | box _ => rfl

/-- **First-Action Evaluation Theorem (`gl_box_bot_eval`):**
For any purely modal formula `φ : ModalForm α`:
* if `evalAtInconsistent φ = true`, then `⊢_GL (□⊥ ⟶ φ)`;
* if `evalAtInconsistent φ = false`, then `⊢_GL (□⊥ ⟶ ∼φ)`. -/
theorem gl_box_bot_eval {φ : ModalForm α} (hmod : IsPurelyModal φ = true) :
    if evalAtInconsistent φ then ⊢_GL (□.bot ⟶ φ) else ⊢_GL (□.bot ⟶ ∼φ) := by
  induction φ with
  | atom a => simp [IsPurelyModal] at hmod
  | bot =>
    simp only [evalAtInconsistent, Bool.false_eq_true, ↓reduceIte]
    gl_taut
  | imp p q ihp ihq =>
    simp only [IsPurelyModal, Bool.and_eq_true] at hmod
    have hp := ihp hmod.1
    have hq := ihq hmod.2
    cases hvp : evalAtInconsistent p <;> cases hvq : evalAtInconsistent q <;>
      simp only [hvp, hvq, evalAtInconsistent, Bool.not_false, Bool.not_true,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hp hq ⊢
    · exact .mp (by gl_taut : ⊢_GL ((□.bot ⟶ ∼p) ⟶ (□.bot ⟶ (p ⟶ q)))) hp
    · exact .mp (by gl_taut : ⊢_GL ((□.bot ⟶ q) ⟶ (□.bot ⟶ (p ⟶ q)))) hq
    · exact .mp (.mp (by gl_taut : ⊢_GL ((□.bot ⟶ p) ⟶ (□.bot ⟶ ∼q) ⟶
        (□.bot ⟶ ∼(p ⟶ q)))) hp) hq
    · exact .mp (by gl_taut : ⊢_GL ((□.bot ⟶ q) ⟶ (□.bot ⟶ (p ⟶ q)))) hq
  | box p =>
    simp only [evalAtInconsistent, ↓reduceIte]
    exact gl_box_bot_imp_box p

theorem gl_box_bot_eval_true {φ : ModalForm α} (hmod : IsPurelyModal φ = true)
    (ht : evalAtInconsistent φ = true) : ⊢_GL (□.bot ⟶ φ) := by
  simpa [ht] using gl_box_bot_eval hmod

theorem gl_box_bot_eval_false {φ : ModalForm α} (hmod : IsPurelyModal φ = true)
    (hf : evalAtInconsistent φ = false) : ⊢_GL (□.bot ⟶ ∼φ) := by
  simpa [hf] using gl_box_bot_eval hmod

/-- **Modalized Collapse Under `□⊥` (`gl_modalized_first_action`):**
Every purely modal formula `φ` is `GL`-provably equivalent under `□⊥` to the constant truth
value `⊤` or `⊥` determined by `evalAtInconsistent φ`. -/
theorem gl_modalized_first_action {φ : ModalForm α} (hmod : IsPurelyModal φ = true) :
    ⊢_GL (□.bot ⟶ (φ ⟷ if evalAtInconsistent φ then ModalForm.top else .bot)) := by
  cases hv : evalAtInconsistent φ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact .mp (by gl_taut : ⊢_GL ((□.bot ⟶ ∼φ) ⟶ (□.bot ⟶ (φ ⟷ .bot))))
      (gl_box_bot_eval_false hmod hv)
  · simp only [↓reduceIte]
    exact .mp (by gl_taut : ⊢_GL ((□.bot ⟶ φ) ⟶ (□.bot ⟶ (φ ⟷ ModalForm.top))))
      (gl_box_bot_eval_true hmod hv)

/-- **Opponent-Blindness Under `□⊥` (`gl_pure_modal_opponent_blind_at_box_bot`):**
For any purely modal agent template `φ` and any two opponent/matchup substitutions `σ₁, σ₂`,
`GL` proves `□⊥ ⟶ (φ[σ₁] ⟷ φ[σ₂])` (and hence `□(□⊥ ⟶ (φ[σ₁] ⟷ φ[σ₂]))`). -/
theorem gl_pure_modal_opponent_blind_at_box_bot {φ : ModalForm α}
    (hmod : IsPurelyModal φ = true) (σ₁ σ₂ : α → ModalForm β) :
    ⊢_GL (□.bot ⟶ (ModalForm_bind σ₁ φ ⟷ ModalForm_bind σ₂ φ)) := by
  have hm1 := gl_modalized_first_action (isPurelyModal_bind hmod σ₁)
  have hm2 := gl_modalized_first_action (isPurelyModal_bind hmod σ₂)
  rw [evalAtInconsistent_bind hmod σ₁] at hm1
  rw [evalAtInconsistent_bind hmod σ₂] at hm2
  let c : ModalForm β := if evalAtInconsistent φ then ModalForm.top else .bot
  change ⊢_GL (□.bot ⟶ (ModalForm_bind σ₁ φ ⟷ c)) at hm1
  change ⊢_GL (□.bot ⟶ (ModalForm_bind σ₂ φ ⟷ c)) at hm2
  exact .mp (.mp (by gl_taut : ⊢_GL ((□.bot ⟶ (ModalForm_bind σ₁ φ ⟷ c)) ⟶
    (□.bot ⟶ (ModalForm_bind σ₂ φ ⟷ c)) ⟶
    (□.bot ⟶ (ModalForm_bind σ₁ φ ⟷ ModalForm_bind σ₂ φ)))) hm1) hm2

/-- **Uniqueness of the First Action (`gl_pure_modal_unique_first_action`):**
If `cSelf, dSelf` are purely modal action formulas that are `GL`-provably mutually exclusive
(`⊢_GL ∼(cSelf ⋀ dSelf)`), they cannot both evaluate to `true` under `□⊥`; consequently,
either `⊢_GL (□⊥ ⟶ ∼cSelf)` or `⊢_GL (□⊥ ⟶ ∼dSelf)`. -/
theorem gl_pure_modal_unique_first_action {cSelf dSelf : ModalForm α}
    (hc : IsPurelyModal cSelf = true) (hd : IsPurelyModal dSelf = true)
    (hexcl : ⊢_GL ∼(cSelf ⋀ dSelf)) :
    ¬ (evalAtInconsistent cSelf = true ∧ evalAtInconsistent dSelf = true) ∧
    ((⊢_GL (□.bot ⟶ ∼cSelf)) ∨ (⊢_GL (□.bot ⟶ ∼dSelf))) := by
  have hnot_both : ¬ (evalAtInconsistent cSelf = true ∧ evalAtInconsistent dSelf = true) := by
    rintro ⟨htc, htd⟩
    have h1 := gl_box_bot_eval_true hc htc
    have h2 := gl_box_bot_eval_true hd htd
    have hcon : ⊢_GL (∼(□.bot)) :=
      .mp (.mp (.mp (by gl_taut : ⊢_GL (∼(cSelf ⋀ dSelf) ⟶ (□.bot ⟶ cSelf) ⟶
        (□.bot ⟶ dSelf) ⟶ ∼(□.bot))) hexcl) h1) h2
    exact gl_not_derivable_neg_box_bot hcon
  refine ⟨hnot_both, ?_⟩
  cases hvc : evalAtInconsistent cSelf
  · exact Or.inl (gl_box_bot_eval_false hc hvc)
  · cases hvd : evalAtInconsistent dSelf
    · exact Or.inr (gl_box_bot_eval_false hd hvd)
    · exact False.elim (hnot_both ⟨hvc, hvd⟩)

/-- **The Critch–`orthonormal` First-Action Obstruction (`gl_orthonormal_obstruction`):**
Exact theorem of `transhumanist_atom_understander` (Dec 2, 2026):
if `p` ("`X(Y₁) = 1`") and `q` ("`X(Y₂) = 1`") provably agree under `□⊥` (`□(□⊥ ⟶ (p ⟷ q))`),
then under consistency `∼□⊥`, `Y₁` (`□p`) and `Y₂` (`□∼q`) cannot both cooperate
(`∼(□p ⋀ □∼q)`). -/
theorem gl_orthonormal_obstruction (p q : ModalForm α) :
    ⊢_GL ((□(□.bot ⟶ (p ⟷ q)) ⋀ ∼(□.bot)) ⟶ ∼(□p ⋀ □(∼q))) := by
  have h1 : ⊢_GL ((□.bot ⟶ (p ⟷ q)) ⟶ p ⟶ ∼q ⟶ (□.bot ⟶ .bot)) := by gl_taut
  have h2 : ⊢_GL (□(□.bot ⟶ (p ⟷ q)) ⟶ □(p ⟶ ∼q ⟶ (□.bot ⟶ .bot))) := gl_box_mono h1
  have h3 : ⊢_GL (□(p ⟶ ∼q ⟶ (□.bot ⟶ .bot)) ⟶ □p ⟶ □(∼q ⟶ (□.bot ⟶ .bot))) := .ax_K _ _
  have h4 : ⊢_GL (□(∼q ⟶ (□.bot ⟶ .bot)) ⟶ □(∼q) ⟶ □(□.bot ⟶ .bot)) := .ax_K _ _
  have h5 : ⊢_GL (□(□.bot ⟶ (p ⟷ q)) ⟶ □p ⟶ □(∼q) ⟶ □.bot) := by
    have ha : ⊢_GL (□(□.bot ⟶ (p ⟷ q)) ⟶ □p ⟶ □(∼q ⟶ (□.bot ⟶ .bot))) := gl_comp h2 h3
    have hb : ⊢_GL ((□p ⟶ □(∼q ⟶ (□.bot ⟶ .bot))) ⟶ □p ⟶ □(∼q) ⟶ □(□.bot ⟶ .bot)) :=
      .mp (gl_of_propTaut _ (fun _ => by
        simp only [propEval_imp_eq_true]; tauto)) h4
    have hc : ⊢_GL (□(□.bot ⟶ (p ⟷ q)) ⟶ □p ⟶ □(∼q) ⟶ □(□.bot ⟶ .bot)) := gl_comp ha hb
    have hd : ⊢_GL ((□p ⟶ □(∼q) ⟶ □(□.bot ⟶ .bot)) ⟶ □p ⟶ □(∼q) ⟶ □.bot) :=
      .mp (gl_of_propTaut _ (fun _ => by
        simp only [propEval_imp_eq_true]; tauto)) (.ax_L .bot)
    exact gl_comp hc hd
  exact .mp (by gl_taut) h5

/-- **Escape When Opponents Condition on Consistency (`gl_pa_plus_con_escapes_orthonormal`):**
Exact non-derivability observation from `transhumanist_atom_understander` (Dec 2, 2026):
replacing `□p` and `□∼q` by `□(∼□⊥ ⟶ p)` and `□(∼□⊥ ⟶ ∼q)` (searching in `PA + Con(PA)`)
is **not** blocked in `GL`, witnessed on the 3-world strict chain `0 < 1 < 2`. -/
theorem gl_pa_plus_con_escapes_orthonormal :
    ¬ (⊢_GL ((□(□.bot ⟶ (.atom 0 ⟷ .atom 1)) ⋀ ∼(□.bot)) ⟶
      ∼(□(∼(□.bot) ⟶ .atom 0) ⋀ □(∼(□.bot) ⟶ ∼(.atom 1))))) := by
  intro h
  let F : FiniteGLFrame.{0} :=
    { W := Fin 3
      R := fun i j => i.val < j.val
      irrefl := fun w hw => Nat.lt_irrefl w.val hw
      trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2 }
  -- Valuation: at leaf 2, atom 0 = True, atom 1 = True; at world 1, atom 0 = True, atom 1 = False.
  let M : FiniteGLModel ℕ :=
    { frame := F
      val := fun w a => (a = 0 ∧ (w.val = 1 ∨ w.val = 2)) ∨ (a = 1 ∧ w.val = 2) }
  have hs := gl_sound h M (0 : Fin 3)
  rw [← genForces_toGenModel_iff] at hs
  simp only [genForces, genForces_conj, genForces_neg, genForces_iff, toGenModel] at hs
  have hprem1 : ∀ v : Fin 3, (0 : Fin 3).val < v.val →
      (∀ u : Fin 3, v.val < u.val → False) →
      (M.val v 0 ↔ M.val v 1) := by
    intro v _ hvleaf
    match v with
    | ⟨0, _⟩ => exact False.elim (hvleaf ⟨1, by omega⟩ Nat.zero_lt_one)
    | ⟨1, _⟩ => exact False.elim (hvleaf ⟨2, by omega⟩ (Nat.lt_succ_self 1))
    | ⟨2, _⟩ => simp [M]
    | ⟨n + 3, hn⟩ => omega
  have hprem2 : ¬ ∀ v : Fin 3, (0 : Fin 3).val < v.val → False :=
    fun hall => hall (1 : Fin 3) Nat.zero_lt_one
  have hboxP : ∀ v : Fin 3, (0 : Fin 3).val < v.val →
      (¬ ∀ u : Fin 3, v.val < u.val → False) → M.val v 0 := by
    intro v hv _
    match v with
    | ⟨0, _⟩ => cases hv
    | ⟨1, _⟩ => simp [M]
    | ⟨2, _⟩ => simp [M]
    | ⟨n + 3, hn⟩ => omega
  have hboxNQ : ∀ v : Fin 3, (0 : Fin 3).val < v.val →
      (¬ ∀ u : Fin 3, v.val < u.val → False) → ¬ M.val v 1 := by
    intro v hv hcon
    match v with
    | ⟨0, _⟩ => cases hv
    | ⟨1, _⟩ => simp [M]
    | ⟨2, _⟩ =>
      exact False.elim (hcon fun u hu => by
        have hu3 := u.isLt
        change 2 < u.val at hu
        omega)
    | ⟨n + 3, hn⟩ => omega
  exact hs ⟨hprem1, hprem2⟩ ⟨hboxP, hboxNQ⟩

/-- **Core First-Action Obstruction Lemma (`gl_first_action_obstruction`):**
Whenever two formulas `p` and `q` cannot simultaneously hold under `□⊥`
(`⊢_GL (□⊥ ⟶ ∼(p ⋀ q))`):
1. `⊢_GL ((□p ⋀ □q) ⟶ □⊥)` (by Löb's axiom `.ax_L ⊥`);
2. `⊢_GL (∼□⊥ ⟶ ∼(□p ⋀ □q))` (in every consistent world, `□p` and `□q` are incompatible);
3. `¬ (⊢_GL p ∧ ⊢_GL q)` (`p` and `q` cannot both be `GL`-theorems);
4. `¬ (⊢_GL (□p) ∧ ⊢_GL (□q))` (`□p` and `□q` cannot both be `GL`-theorems). -/
theorem gl_first_action_obstruction {p q : ModalForm α}
    (h : ⊢_GL (□.bot ⟶ ∼(p ⋀ q))) :
    (⊢_GL ((□p ⋀ □q) ⟶ □.bot)) ∧
    (⊢_GL (∼(□.bot) ⟶ ∼(□p ⋀ □q))) ∧
    ¬ ((⊢_GL p) ∧ (⊢_GL q)) ∧
    ¬ ((⊢_GL (□p)) ∧ (⊢_GL (□q))) := by
  have h1 : ⊢_GL ((p ⋀ q) ⟶ (□.bot ⟶ .bot)) :=
    .mp (by gl_taut : ⊢_GL ((□.bot ⟶ ∼(p ⋀ q)) ⟶ ((p ⋀ q) ⟶ (□.bot ⟶ .bot)))) h
  have h2 : ⊢_GL ((□p ⋀ □q) ⟶ □(□.bot ⟶ .bot)) :=
    gl_comp (gl_box_conj p q) (gl_box_mono h1)
  have hbox_conflict : ⊢_GL ((□p ⋀ □q) ⟶ □.bot) := gl_comp h2 (.ax_L .bot)
  have hcon_conflict : ⊢_GL (∼(□.bot) ⟶ ∼(□p ⋀ □q)) :=
    .mp (by gl_taut) hbox_conflict
  have hnot_pq : ¬ ((⊢_GL p) ∧ (⊢_GL q)) := by
    rintro ⟨hp, hq⟩
    have ht : ⊢_GL (((p ⋀ q) ⟶ (□.bot ⟶ .bot)) ⟶ (p ⋀ q) ⟶ ∼(□.bot)) := by gl_taut
    have hcon : ⊢_GL (∼(□.bot)) := .mp (.mp ht h1) (gl_conj_intro hp hq)
    exact gl_not_derivable_neg_box_bot hcon
  have hnot_box : ¬ ((⊢_GL (□p)) ∧ (⊢_GL (□q))) := by
    rintro ⟨hbp, hbq⟩
    exact gl_not_derivable_box_bot (.mp hbox_conflict (gl_conj_intro hbp hbq))
  exact ⟨hbox_conflict, hcon_conflict, hnot_pq, hnot_box⟩

private theorem gl_not_conj_left {a a' b : ModalForm β}
    (ha : ⊢_GL (a ⟶ a')) (hn : ⊢_GL ∼(a' ⋀ b)) : ⊢_GL ∼(a ⋀ b) :=
  .mp (.mp (by gl_taut : ⊢_GL ((a ⟶ a') ⟶ ∼(a' ⋀ b) ⟶ ∼(a ⋀ b))) ha) hn

private theorem gl_not_conj_under {r a b₁ b₂ : ModalForm β}
    (hn : ⊢_GL ∼(a ⋀ b₁)) (hb : ⊢_GL (r ⟶ (b₂ ⟶ b₁))) :
    ⊢_GL (r ⟶ ∼(a ⋀ b₂)) :=
  .mp (.mp (by gl_taut : ⊢_GL (∼(a ⋀ b₁) ⟶ (r ⟶ (b₂ ⟶ b₁)) ⟶ (r ⟶ ∼(a ⋀ b₂)))) hn) hb

private theorem gl_imp_not_conj_mono {r a₁ a₂ b₁ b₂ : ModalForm β}
    (ha : ⊢_GL (a₁ ⟶ a₂)) (hb : ⊢_GL (b₁ ⟶ b₂)) (h : ⊢_GL (r ⟶ ∼(a₂ ⋀ b₂))) :
    ⊢_GL (r ⟶ ∼(a₁ ⋀ b₁)) := by
  have h1 : ⊢_GL (∼(a₂ ⋀ b₂) ⟶ ∼(a₁ ⋀ b₂)) :=
    .mp (by gl_taut : ⊢_GL ((a₁ ⟶ a₂) ⟶ (∼(a₂ ⋀ b₂) ⟶ ∼(a₁ ⋀ b₂)))) ha
  have h2 : ⊢_GL (∼(a₁ ⋀ b₂) ⟶ ∼(a₁ ⋀ b₁)) :=
    .mp (by gl_taut : ⊢_GL ((b₁ ⟶ b₂) ⟶ (∼(a₁ ⋀ b₂) ⟶ ∼(a₁ ⋀ b₁)))) hb
  exact gl_comp h (gl_comp h1 h2)

private theorem gl_dne_from_both {r s : ModalForm β}
    (hn : ⊢_GL (∼r ⟶ ∼s)) (hp : ⊢_GL (∼r ⟶ s)) : ⊢_GL r :=
  .mp (.mp (by gl_taut : ⊢_GL ((∼r ⟶ ∼s) ⟶ (∼r ⟶ s) ⟶ r)) hn) hp

/-- **Strengthened Single-Modal `CDEBot` Impossibility (`gl_single_modal_cdeBot_impossibility_of_modD`):**
Requires `IsPurelyModal` **only on the `.D` guard `actD`** — **no** modalization assumption on
`actC` is needed! Even if `actC` had unboxed oracle access to its opponent, mutual exclusivity
`⊢_GL ∼(actC ⋀ actD)` together with `actD`'s opponent-blindness under `□⊥` still implies
`⊢_GL (□⊥ ⟶ ∼(c₁ ⋀ d₂))`, blocking `(C, C)` with `DUPOC` and `(D, D)` with `EUPOD`:
1. `⊢_GL (∼□⊥ ⟶ ∼(dupocC ⋀ eupodD))`: in every consistent world, `DUPOC = C` and `EUPOD = D`
   cannot both occur;
2. `¬ (⊢_GL c₁ ∧ ⊢_GL d₂)`: `GL` cannot prove both `c₁` and `d₂`;
3. `¬ (⊢_GL dupocC ∧ ⊢_GL eupodD)`: `GL` cannot prove both `dupocC` and `eupodD`;
4. `¬ (⊢_GL (∼□⊥ ⟶ (dupocC ⋀ eupodD)))`: even assuming consistency `∼□⊥`, `GL` cannot derive
   `dupocC ⋀ eupodD`. -/
theorem gl_single_modal_cdeBot_impossibility_of_modD
    {actC actD : ModalForm α}
    (hmodD : IsPurelyModal actD = true)
    (hexcl : ⊢_GL ∼(actC ⋀ actD))
    (σ₁ σ₂ : α → ModalForm β)
    {c₁ d₂ dupocC eupodD : ModalForm β}
    (hc₁ : ⊢_GL (c₁ ⟷ ModalForm_bind σ₁ actC))
    (hd₂ : ⊢_GL (d₂ ⟷ ModalForm_bind σ₂ actD))
    (hdup : ⊢_GL (dupocC ⟷ □c₁))
    (heup : ⊢_GL (eupodD ⟷ □d₂)) :
    (⊢_GL (∼(□.bot) ⟶ ∼(dupocC ⋀ eupodD))) ∧
    ¬ ((⊢_GL c₁) ∧ (⊢_GL d₂)) ∧
    ¬ ((⊢_GL dupocC) ∧ (⊢_GL eupodD)) ∧
    ¬ (⊢_GL (∼(□.bot) ⟶ (dupocC ⋀ eupodD))) := by
  let A₁ := ModalForm_bind σ₁ actC
  let D₁ := ModalForm_bind σ₁ actD
  let D₂ := ModalForm_bind σ₂ actD
  have hexcl₁ : ⊢_GL ∼(A₁ ⋀ D₁) := by
    simpa [A₁, D₁, ModalForm_bind, ModalForm.conj, ModalForm.neg] using gl_bind hexcl σ₁
  have hexcl_c₁ : ⊢_GL ∼(c₁ ⋀ D₁) := gl_not_conj_left (gl_iff_mp hc₁) hexcl₁
  have hblindD : ⊢_GL (□.bot ⟶ (D₂ ⟶ D₁)) :=
    gl_comp (gl_pure_modal_opponent_blind_at_box_bot hmodD σ₂ σ₁) (by gl_taut)
  have hd₂_D₁ : ⊢_GL (□.bot ⟶ (d₂ ⟶ D₁)) :=
    gl_comp hblindD (.mp (gl_comp_thm d₂ D₂ D₁) (gl_iff_mp hd₂))
  have hbot_excl : ⊢_GL (□.bot ⟶ ∼(c₁ ⋀ d₂)) := gl_not_conj_under hexcl_c₁ hd₂_D₁
  obtain ⟨_, hcon_conf, hnot_cd, hnot_box⟩ := gl_first_action_obstruction hbot_excl
  have hcon_de : ⊢_GL (∼(□.bot) ⟶ ∼(dupocC ⋀ eupodD)) :=
    gl_imp_not_conj_mono (gl_iff_mp hdup) (gl_iff_mp heup) hcon_conf
  have hnot_de : ¬ ((⊢_GL dupocC) ∧ (⊢_GL eupodD)) := by
    rintro ⟨hd1, he2⟩
    exact hnot_box ⟨.mp (gl_iff_mp hdup) hd1, .mp (gl_iff_mp heup) he2⟩
  have hnot_under_con : ¬ (⊢_GL (∼(□.bot) ⟶ (dupocC ⋀ eupodD))) := fun hpos =>
    gl_not_derivable_box_bot (gl_dne_from_both hcon_de hpos)
  exact ⟨hcon_de, hnot_cd, hnot_de, hnot_under_con⟩

/-- **The Single-Modal `CDEBot` Impossibility Theorem (`gl_single_modal_cdeBot_impossibility`):**
Specialization of `gl_single_modal_cdeBot_impossibility_of_modD` when both `actC` and `actD` are
purely modal. -/
theorem gl_single_modal_cdeBot_impossibility
    {actC actD : ModalForm α}
    (_ : IsPurelyModal actC = true)
    (hmodD : IsPurelyModal actD = true)
    (hexcl : ⊢_GL ∼(actC ⋀ actD))
    (σ₁ σ₂ : α → ModalForm β)
    {c₁ d₂ dupocC eupodD : ModalForm β}
    (hc₁ : ⊢_GL (c₁ ⟷ ModalForm_bind σ₁ actC))
    (hd₂ : ⊢_GL (d₂ ⟷ ModalForm_bind σ₂ actD))
    (hdup : ⊢_GL (dupocC ⟷ □c₁))
    (heup : ⊢_GL (eupodD ⟷ □d₂)) :
    (⊢_GL (∼(□.bot) ⟶ ∼(dupocC ⋀ eupodD))) ∧
    ¬ ((⊢_GL c₁) ∧ (⊢_GL d₂)) ∧
    ¬ ((⊢_GL dupocC) ∧ (⊢_GL eupodD)) ∧
    ¬ (⊢_GL (∼(□.bot) ⟶ (dupocC ⋀ eupodD))) :=
  gl_single_modal_cdeBot_impossibility_of_modD hmodD hexcl σ₁ σ₂ hc₁ hd₂ hdup heup

/-- **Naive Single-Modal `CDEBot` Stalls Against `EUPOD` (`gl_naive_cdeBot_stalls_vs_eupod`):**
For the canonical single-modal `CDEBot` (`cdeC ⟷ □oppC`, `cdeD ⟷ (∼□oppC ⋀ □oppD)`):
* against `DUPOC` (`dupocC ⟷ □cdeC₁`), it cooperates (`⊢_GL (cdeC₁ ⋀ dupocC)`) because `C` is
  its first action;
* against `EUPOD` (`⊢_GL ∼eupodC`, `eupodD ⟷ □cdeD₂`), consistency `∼□⊥` refutes `eupodD`, and
  1-consistency `∼□□⊥` forces both players into `(E, E)` (`∼cdeC₂ ⋀ ∼cdeD₂ ⋀ ∼eupodD`). -/
theorem gl_naive_cdeBot_stalls_vs_eupod
    {cdeC₁ dupocC cdeC₂ cdeD₂ eupodC eupodD : ModalForm α}
    (hcde₁ : ⊢_GL (cdeC₁ ⟷ □dupocC))
    (hdup : ⊢_GL (dupocC ⟷ □cdeC₁))
    (hnoC : ⊢_GL (∼eupodC))
    (hcdeC₂ : ⊢_GL (cdeC₂ ⟷ □eupodC))
    (hcdeD₂ : ⊢_GL (cdeD₂ ⟷ (∼(□eupodC) ⋀ □eupodD)))
    (heupD : ⊢_GL (eupodD ⟷ □cdeD₂)) :
    (⊢_GL (cdeC₁ ⋀ dupocC)) ∧
    (⊢_GL (∼(□.bot) ⟶ ∼eupodD)) ∧
    (⊢_GL (∼(□□.bot) ⟶ (∼cdeC₂ ⋀ ∼cdeD₂ ⋀ ∼eupodD))) := by
  have hcoop : ⊢_GL (cdeC₁ ⋀ dupocC) := fairBot_self_coop_gl hcde₁ hdup
  have hbot_boxC : ⊢_GL (□.bot ⟶ □eupodC) := gl_box_bot_imp_box eupodC
  have hcdeC₂_bot : ⊢_GL (cdeC₂ ⟶ □.bot) :=
    gl_comp (gl_iff_mp hcdeC₂) (gl_box_mono hnoC)
  have hcdeD₂_nboxC : ⊢_GL (cdeD₂ ⟶ ∼(□eupodC)) :=
    gl_comp (gl_iff_mp hcdeD₂) (by gl_taut)
  have hcdeD₂_con : ⊢_GL (cdeD₂ ⟶ (□.bot ⟶ .bot)) := by
    have ht : ⊢_GL ((cdeD₂ ⟶ ∼(□eupodC)) ⟶ (□.bot ⟶ □eupodC) ⟶
        (cdeD₂ ⟶ (□.bot ⟶ .bot))) := by gl_taut
    exact .mp (.mp ht hcdeD₂_nboxC) hbot_boxC
  have heup_bot : ⊢_GL (eupodD ⟶ □.bot) :=
    gl_comp (gl_iff_mp heupD) (gl_comp (gl_box_mono hcdeD₂_con) (.ax_L .bot))
  have hcon_neup : ⊢_GL (∼(□.bot) ⟶ ∼eupodD) := .mp (by gl_taut) heup_bot
  have hcdeD₂_bb : ⊢_GL (cdeD₂ ⟶ □□.bot) := by
    have h1 : ⊢_GL (cdeD₂ ⟶ □eupodD) := gl_comp (gl_iff_mp hcdeD₂) (by gl_taut)
    exact gl_comp h1 (gl_box_mono heup_bot)
  have h4bot : ⊢_GL (□(.bot : ModalForm α) ⟶ □□.bot) := gl_four .bot
  have h1con_ncdeC : ⊢_GL (∼(□□.bot) ⟶ ∼cdeC₂) := by
    have h1 : ⊢_GL (cdeC₂ ⟶ □□.bot) := gl_comp hcdeC₂_bot h4bot
    exact .mp (by gl_taut) h1
  have h1con_ncdeD : ⊢_GL (∼(□□.bot) ⟶ ∼cdeD₂) := .mp (by gl_taut) hcdeD₂_bb
  have h1con_neup : ⊢_GL (∼(□□.bot) ⟶ ∼eupodD) := by
    have h1 : ⊢_GL (eupodD ⟶ □□.bot) := gl_comp heup_bot h4bot
    exact .mp (by gl_taut) h1
  have hstall : ⊢_GL (∼(□□.bot) ⟶ (∼cdeC₂ ⋀ ∼cdeD₂ ⋀ ∼eupodD)) := by
    have ht : ⊢_GL ((∼(□□.bot) ⟶ ∼cdeC₂) ⟶ (∼(□□.bot) ⟶ ∼cdeD₂) ⟶
        (∼(□□.bot) ⟶ ∼eupodD) ⟶ (∼(□□.bot) ⟶ (∼cdeC₂ ⋀ ∼cdeD₂ ⋀ ∼eupodD))) := by gl_taut
    exact .mp (.mp (.mp ht h1con_ncdeC) h1con_ncdeD) h1con_neup
  exact ⟨hcoop, hcon_neup, hstall⟩

end FirstActionImpossibility

end SingleModal

/-! ### Part 3. Bimodal Carlson–Smoryński Logic (`CS₂`) & Stratified `CDEBot` Escape -/

/-- Propositional bimodal formulas with a weak provability operator `box0` (`□₀`, modeling `IΣ₁`)
and a strong provability operator `box1` (`□₁`, modeling `PA`). -/
inductive BiModalForm (α : Type*) where
  | atom (a : α) : BiModalForm α
  | bot : BiModalForm α
  | imp (p q : BiModalForm α) : BiModalForm α
  | box0 (p : BiModalForm α) : BiModalForm α
  | box1 (p : BiModalForm α) : BiModalForm α
  deriving DecidableEq, Repr

namespace BiModalForm

variable {α : Type*}

/-- Negation `∼p := p ⟶ ⊥`. -/
def neg (p : BiModalForm α) : BiModalForm α := imp p bot

/-- Truth `⊤ := ⊥ ⟶ ⊥`. -/
def top : BiModalForm α := imp bot bot

/-- Conjunction `p ⋀ q := ∼(p ⟶ ∼q)`. -/
def conj (p q : BiModalForm α) : BiModalForm α := neg (imp p (neg q))

/-- Disjunction `p ⋁ q := ∼p ⟶ q`. -/
def disj (p q : BiModalForm α) : BiModalForm α := imp (neg p) q

/-- Biconditional `p ⟷ q := (p ⟶ q) ⋀ (q ⟶ p)`. -/
def iff (p q : BiModalForm α) : BiModalForm α := conj (imp p q) (imp q p)

/-- Weak dual diamond `◇₀p := ∼□₀∼p`. -/
def dia0 (p : BiModalForm α) : BiModalForm α := neg (box0 (neg p))

/-- Strong dual diamond `◇₁p := ∼□₁∼p`. -/
def dia1 (p : BiModalForm α) : BiModalForm α := neg (box1 (neg p))

/-- Reflexive weak box `□₀⁺p := p ⋀ □₀p`. -/
def box0Plus (p : BiModalForm α) : BiModalForm α := conj p (box0 p)

/-- Reflexive strong box `□₁⁺p := p ⋀ □₁p`. -/
def box1Plus (p : BiModalForm α) : BiModalForm α := conj p (box1 p)

/-- Whether atom `x` occurs anywhere in a bimodal formula. -/
def HasAtom [DecidableEq α] (φ : BiModalForm α) (x : α) : Bool :=
  match φ with
  | atom a => a == x
  | bot => false
  | imp p q => p.HasAtom x || q.HasAtom x
  | box0 p => p.HasAtom x
  | box1 p => p.HasAtom x

/-- Every occurrence of atom `x` lies strictly inside `□₀` or `□₁`. -/
def IsModalizedIn [DecidableEq α] (φ : BiModalForm α) (x : α) : Bool :=
  match φ with
  | atom a => a != x
  | bot => true
  | imp p q => p.IsModalizedIn x && q.IsModalizedIn x
  | box0 _ => true
  | box1 _ => true

/-- Every occurrence of `x` lies inside some outer `□₀` (arbitrary `□₁`s containing `x` are
allowed *inside* `□₀`, and `x`-free `□₁`s are allowed anywhere). -/
def IsBox0ModalizedIn [DecidableEq α] (φ : BiModalForm α) (x : α) : Bool :=
  match φ with
  | atom a => a != x
  | bot => true
  | imp p q => p.IsBox0ModalizedIn x && q.IsBox0ModalizedIn x
  | box0 _ => true
  | box1 p => !p.HasAtom x

/-- No `□₀` subformula anywhere in `φ` contains `x` (`x`-free `□₀` subformulas such as `∼□₀⊥`
are permitted anywhere). -/
def NoBox0With [DecidableEq α] (φ : BiModalForm α) (x : α) : Bool :=
  match φ with
  | atom _ => true
  | bot => true
  | imp p q => p.NoBox0With x && q.NoBox0With x
  | box0 p => !p.HasAtom x
  | box1 p => p.NoBox0With x

/-- Every occurrence of `x` lies inside `□₁` and no `□₀` subformula contains `x` (`x`-free `□₀`
subformulas such as `∼□₀⊥` or `∼□₀(eupodC)` are permitted anywhere). -/
def IsBox1ModalizedIn [DecidableEq α] (φ : BiModalForm α) (x : α) : Bool :=
  match φ with
  | atom a => a != x
  | bot => true
  | imp p q => p.IsBox1ModalizedIn x && q.IsBox1ModalizedIn x
  | box0 p => !p.HasAtom x
  | box1 p => p.NoBox0With x

/-- Uniform substitution `φ.subst x ψ` replacing atom `x` with `ψ` throughout `φ`. -/
def subst [DecidableEq α] (φ : BiModalForm α) (x : α) (ψ : BiModalForm α) : BiModalForm α :=
  match φ with
  | atom a => if a = x then ψ else atom a
  | bot => bot
  | imp p q => imp (p.subst x ψ) (q.subst x ψ)
  | box0 p => box0 (p.subst x ψ)
  | box1 p => box1 (p.subst x ψ)

theorem subst_of_not_hasAtom [DecidableEq α] {x : α} {ψ φ : BiModalForm α}
    (h : φ.HasAtom x = false) : φ.subst x ψ = φ := by
  induction φ with
  | atom a =>
    simp only [HasAtom, beq_eq_false_iff_ne] at h
    simp [subst, h]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [HasAtom, Bool.or_eq_false_iff] at h
    simp [subst, ihp h.1, ihq h.2]
  | box0 p ih =>
    simp only [HasAtom] at h
    simp [subst, ih h]
  | box1 p ih =>
    simp only [HasAtom] at h
    simp [subst, ih h]

theorem hasAtom_subst_of_not_hasAtom [DecidableEq α] {x : α} {ψ φ : BiModalForm α}
    (hψ : ψ.HasAtom x = false) : (φ.subst x ψ).HasAtom x = false := by
  induction φ with
  | atom a =>
    by_cases h : a = x
    · subst h; simp [subst, hψ]
    · simp [subst, HasAtom, h]
  | bot => rfl
  | imp p q ihp ihq => simp [subst, HasAtom, ihp, ihq]
  | box0 p ih => simp [subst, HasAtom, ih]
  | box1 p ih => simp [subst, HasAtom, ih]

theorem isModalizedIn_of_isBox0ModalizedIn [DecidableEq α] {x : α} {φ : BiModalForm α}
    (h : φ.IsBox0ModalizedIn x = true) : φ.IsModalizedIn x = true := by
  induction φ with
  | atom _ | bot => exact h
  | box0 _ | box1 _ => rfl
  | imp p q ihp ihq =>
    simp only [IsBox0ModalizedIn, Bool.and_eq_true] at h
    simp [IsModalizedIn, ihp h.1, ihq h.2]

theorem isModalizedIn_of_isBox1ModalizedIn [DecidableEq α] {x : α} {φ : BiModalForm α}
    (h : φ.IsBox1ModalizedIn x = true) : φ.IsModalizedIn x = true := by
  induction φ with
  | atom _ | bot => exact h
  | box0 _ | box1 _ => rfl
  | imp p q ihp ihq =>
    simp only [IsBox1ModalizedIn, Bool.and_eq_true] at h
    simp [IsModalizedIn, ihp h.1, ihq h.2]

theorem noBox0With_of_isBox1ModalizedIn [DecidableEq α] {x : α} {φ : BiModalForm α}
    (h : φ.IsBox1ModalizedIn x = true) : φ.NoBox0With x = true := by
  induction φ with
  | atom _ | bot => rfl
  | box0 _ | box1 _ => exact h
  | imp p q ihp ihq =>
    simp only [IsBox1ModalizedIn, Bool.and_eq_true] at h
    simp [NoBox0With, ihp h.1, ihq h.2]

end BiModalForm

namespace CS2

scoped infixr:25 " ⟶ " => BiModalForm.imp
scoped prefix:75 "∼" => BiModalForm.neg
scoped infixr:35 " ⋀ " => BiModalForm.conj
scoped infixr:30 " ⋁ " => BiModalForm.disj
scoped infix:20 " ⟷ " => BiModalForm.iff
scoped prefix:75 "□₀" => BiModalForm.box0
scoped prefix:75 "□₁" => BiModalForm.box1
scoped prefix:75 "◇₀" => BiModalForm.dia0
scoped prefix:75 "◇₁" => BiModalForm.dia1
scoped prefix:75 "□₀⁺" => BiModalForm.box0Plus
scoped prefix:75 "□₁⁺" => BiModalForm.box1Plus

end CS2

section BiModalCS2

open CS2

/-- **Hilbert System for Consistency-Stratified Bimodal Logic `CS₂`:**
Combines `GL` for `□₀` (`IΣ₁`) and `□₁` (`PA`) with subtheory inclusion `□₀p ⟶ □₁p` (`ax_sub`)
and `PA`'s proof of `IΣ₁`'s consistency `□₁(∼□₀⊥)` (`ax_con0`). -/
inductive CS2Derivable {α : Type*} : BiModalForm α → Prop where
  | ax_k_imp (p q : BiModalForm α) : CS2Derivable (p ⟶ q ⟶ p)
  | ax_s_imp (p q r : BiModalForm α) : CS2Derivable ((p ⟶ q ⟶ r) ⟶ (p ⟶ q) ⟶ (p ⟶ r))
  | ax_dne (p : BiModalForm α) : CS2Derivable ((∼∼p) ⟶ p)
  | ax_K0 (p q : BiModalForm α) : CS2Derivable (□₀(p ⟶ q) ⟶ □₀p ⟶ □₀q)
  | ax_L0 (p : BiModalForm α) : CS2Derivable (□₀(□₀p ⟶ p) ⟶ □₀p)
  | ax_K1 (p q : BiModalForm α) : CS2Derivable (□₁(p ⟶ q) ⟶ □₁p ⟶ □₁q)
  | ax_L1 (p : BiModalForm α) : CS2Derivable (□₁(□₁p ⟶ p) ⟶ □₁p)
  | ax_sub (p : BiModalForm α) : CS2Derivable (□₀p ⟶ □₁p)
  | ax_con0 : CS2Derivable (□₁(∼(□₀ .bot)))
  | mp {p q : BiModalForm α} : CS2Derivable (p ⟶ q) → CS2Derivable p → CS2Derivable q
  | nec0 {p : BiModalForm α} : CS2Derivable p → CS2Derivable (□₀p)
  | nec1 {p : BiModalForm α} : CS2Derivable p → CS2Derivable (□₁p)

scoped prefix:15 "⊢_CS2 " => CS2Derivable

/-! #### Propositional Completeness & Modal Calculus for `CS₂` -/

section CS2Propositional

variable {α : Type*}

theorem cs2_id (p : BiModalForm α) : ⊢_CS2 (p ⟶ p) :=
  .mp (.mp (.ax_s_imp p (p ⟶ p) p) (.ax_k_imp p (p ⟶ p))) (.ax_k_imp p p)

theorem cs2_mp_under {a b c : BiModalForm α} (h1 : ⊢_CS2 (a ⟶ b ⟶ c)) (h2 : ⊢_CS2 (a ⟶ b)) :
    ⊢_CS2 (a ⟶ c) :=
  .mp (.mp (.ax_s_imp a b c) h1) h2

theorem cs2_comp {a b c : BiModalForm α} (hab : ⊢_CS2 (a ⟶ b)) (hbc : ⊢_CS2 (b ⟶ c)) :
    ⊢_CS2 (a ⟶ c) :=
  cs2_mp_under (.mp (.ax_k_imp _ _) hbc) hab

theorem cs2_flip {a b c : BiModalForm α} (h : ⊢_CS2 (a ⟶ b ⟶ c)) : ⊢_CS2 (b ⟶ a ⟶ c) :=
  cs2_comp (.ax_k_imp b a) (.mp (.ax_s_imp a b c) h)

theorem cs2_comp_thm (a b c : BiModalForm α) : ⊢_CS2 ((a ⟶ b) ⟶ (b ⟶ c) ⟶ (a ⟶ c)) :=
  cs2_flip (cs2_comp (.ax_k_imp (b ⟶ c) a) (.ax_s_imp a b c))

theorem cs2_efq (p : BiModalForm α) : ⊢_CS2 (.bot ⟶ p) :=
  cs2_comp (.ax_k_imp .bot (∼p)) (.ax_dne p)

theorem cs2_contra_rev (a b : BiModalForm α) : ⊢_CS2 ((a ⟶ b) ⟶ (∼b ⟶ ∼a)) :=
  cs2_comp_thm a b .bot

theorem cs2_clavius (p : BiModalForm α) : ⊢_CS2 ((∼p ⟶ p) ⟶ p) :=
  cs2_comp (.mp (.ax_s_imp (∼p) p .bot) (cs2_id (∼p))) (.ax_dne p)

theorem cs2_case_split (a p : BiModalForm α) : ⊢_CS2 ((a ⟶ p) ⟶ (∼a ⟶ p) ⟶ p) := by
  have h1 : ⊢_CS2 ((a ⟶ p) ⟶ (∼p ⟶ ∼a)) := cs2_contra_rev a p
  have h2 : ⊢_CS2 ((∼p ⟶ ∼a) ⟶ (∼a ⟶ p) ⟶ (∼p ⟶ p)) := cs2_comp_thm (∼p) (∼a) p
  have h3 : ⊢_CS2 ((a ⟶ p) ⟶ (∼a ⟶ p) ⟶ (∼p ⟶ p)) := cs2_comp h1 h2
  have h4 : ⊢_CS2 (((∼a ⟶ p) ⟶ (∼p ⟶ p)) ⟶ ((∼a ⟶ p) ⟶ p)) :=
    .mp (cs2_flip (cs2_comp_thm (∼a ⟶ p) (∼p ⟶ p) p)) (cs2_clavius p)
  exact cs2_comp h3 h4

private theorem cs2_foldr_of_cs2 (Γ : List (BiModalForm α)) {p : BiModalForm α} (hp : ⊢_CS2 p) :
    ⊢_CS2 (Γ.foldr BiModalForm.imp p) := by
  induction Γ with
  | nil => exact hp
  | cons a Γ ih => exact .mp (.ax_k_imp _ a) ih

private theorem cs2_foldr_mp_thm (Γ : List (BiModalForm α)) (p q : BiModalForm α) :
    ⊢_CS2 (Γ.foldr BiModalForm.imp (p ⟶ q) ⟶
      Γ.foldr BiModalForm.imp p ⟶ Γ.foldr BiModalForm.imp q) := by
  induction Γ with
  | nil => exact cs2_id (p ⟶ q)
  | cons a Γ ih =>
    have h1 : ⊢_CS2 ((a ⟶ Γ.foldr BiModalForm.imp (p ⟶ q)) ⟶
        (a ⟶ Γ.foldr BiModalForm.imp p ⟶ Γ.foldr BiModalForm.imp q)) :=
      .mp (cs2_flip (cs2_comp_thm a _ _)) ih
    exact cs2_comp h1 (.ax_s_imp a _ _)

private theorem cs2_foldr_mp {Γ : List (BiModalForm α)} {p q : BiModalForm α}
    (hpq : ⊢_CS2 (Γ.foldr BiModalForm.imp (p ⟶ q))) (hp : ⊢_CS2 (Γ.foldr BiModalForm.imp p)) :
    ⊢_CS2 (Γ.foldr BiModalForm.imp q) :=
  .mp (.mp (cs2_foldr_mp_thm Γ p q) hpq) hp

private theorem cs2_foldr_head (p : BiModalForm α) (Γ : List (BiModalForm α)) :
    ⊢_CS2 (p ⟶ Γ.foldr BiModalForm.imp p) := by
  induction Γ with
  | nil => exact cs2_id p
  | cons b Γ ih => exact cs2_flip (.mp (.ax_k_imp _ b) ih)

private theorem cs2_foldr_mem {Γ : List (BiModalForm α)} {p : BiModalForm α} (hp : p ∈ Γ) :
    ⊢_CS2 (Γ.foldr BiModalForm.imp p) := by
  induction Γ with
  | nil => cases hp
  | cons a Γ ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact cs2_foldr_head p Γ
    · exact .mp (.ax_k_imp _ a) (ih hmem)

/-- Boolean propositional evaluation on `BiModalForm`, treating atoms, `□₀`, and `□₁` as
propositional primitives. -/
def biPropEval (v : BiModalForm α → Bool) : BiModalForm α → Bool
  | .atom a => v (.atom a)
  | .bot => false
  | .imp p q => !(biPropEval v p) || biPropEval v q
  | .box0 p => v (.box0 p)
  | .box1 p => v (.box1 p)

private def biPropPrimes : BiModalForm α → List (BiModalForm α)
  | .atom a => [.atom a]
  | .bot => []
  | .imp p q => biPropPrimes p ++ biPropPrimes q
  | .box0 p => [.box0 p]
  | .box1 p => [.box1 p]

private def biPropLit (v : BiModalForm α → Bool) (p : BiModalForm α) : BiModalForm α :=
  if biPropEval v p then p else ∼p

private theorem cs2_imp_of_neg (p q : BiModalForm α) : ⊢_CS2 (∼p ⟶ (p ⟶ q)) :=
  cs2_flip (cs2_comp (cs2_flip (cs2_id (∼p)))
    (.mp (cs2_flip (cs2_comp_thm (∼p) .bot q)) (cs2_efq q)))

private theorem cs2_neg_imp (p q : BiModalForm α) : ⊢_CS2 (p ⟶ ∼q ⟶ ∼(p ⟶ q)) :=
  cs2_comp (cs2_flip (cs2_id (p ⟶ q))) (cs2_contra_rev (p ⟶ q) q)

private theorem bi_kalmar_lemma (v : BiModalForm α → Bool) (A : List (BiModalForm α))
    (q : BiModalForm α) (hA : ∀ x ∈ biPropPrimes q, x ∈ A) :
    ⊢_CS2 ((A.map (biPropLit v)).foldr BiModalForm.imp (biPropLit v q)) := by
  induction q with
  | atom a =>
    exact cs2_foldr_mem (List.mem_map_of_mem (hA (.atom a) (by simp [biPropPrimes])))
  | box0 p =>
    exact cs2_foldr_mem (List.mem_map_of_mem (hA (.box0 p) (by simp [biPropPrimes])))
  | box1 p =>
    exact cs2_foldr_mem (List.mem_map_of_mem (hA (.box1 p) (by simp [biPropPrimes])))
  | bot =>
    exact cs2_foldr_of_cs2 _ (cs2_id .bot)
  | imp p q ihp ihq =>
    have hp := ihp fun x hx => hA x (by simp [biPropPrimes, hx])
    have hq := ihq fun x hx => hA x (by simp [biPropPrimes, hx])
    cases hvp : biPropEval v p <;> cases hvq : biPropEval v q
    · simp only [biPropLit, biPropEval, hvp, hvq, Bool.not_false, Bool.true_or, ↓reduceIte,
        Bool.false_eq_true] at hp ⊢
      exact cs2_foldr_mp (cs2_foldr_of_cs2 _ (cs2_imp_of_neg p q)) hp
    · simp only [biPropLit, biPropEval, hvp, hvq, Bool.or_true, ↓reduceIte] at hq ⊢
      exact cs2_foldr_mp (cs2_foldr_of_cs2 _ (.ax_k_imp q p)) hq
    · simp only [biPropLit, biPropEval, hvp, hvq, Bool.not_true, Bool.false_or, ↓reduceIte,
        Bool.false_eq_true] at hp hq ⊢
      exact cs2_foldr_mp (cs2_foldr_mp (cs2_foldr_of_cs2 _ (cs2_neg_imp p q)) hp) hq
    · simp only [biPropLit, biPropEval, hvp, hvq, Bool.or_true, ↓reduceIte] at hq ⊢
      exact cs2_foldr_mp (cs2_foldr_of_cs2 _ (.ax_k_imp q p)) hq

private def IsBiPrime : BiModalForm α → Prop
  | .atom _ => True
  | .box0 _ => True
  | .box1 _ => True
  | _ => False

private theorem isBiPrime_of_mem {q x : BiModalForm α} (hx : x ∈ biPropPrimes q) :
    IsBiPrime x := by
  induction q with
  | atom _ | box0 _ | box1 _ => simp [biPropPrimes] at hx; subst hx; trivial
  | bot => simp [biPropPrimes] at hx
  | imp p q ihp ihq =>
    simp only [biPropPrimes, List.mem_append] at hx
    rcases hx with h | h
    · exact ihp h
    · exact ihq h

private theorem biPropEval_of_isBiPrime (v : BiModalForm α → Bool) {x : BiModalForm α}
    (hx : IsBiPrime x) : biPropEval v x = v x := by
  cases x <;> first | rfl | exact False.elim hx

private theorem bi_kalmar_elim (A : List (BiModalForm α)) (p : BiModalForm α)
    (hnodup : A.Nodup) (hprime : ∀ x ∈ A, IsBiPrime x)
    (h : ∀ v : BiModalForm α → Bool, ⊢_CS2 ((A.map (biPropLit v)).foldr BiModalForm.imp p)) :
    ⊢_CS2 p := by
  classical
  induction A with
  | nil => exact h (fun _ => false)
  | cons a B ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨haB, hBnodup⟩ := hnodup
    have haPrime : IsBiPrime a := hprime a (List.mem_cons_self ..)
    have hBPrime : ∀ x ∈ B, IsBiPrime x := fun x hx => hprime x (List.mem_cons_of_mem a hx)
    refine ih hBnodup hBPrime fun v => ?_
    let vT : BiModalForm α → Bool := fun x => if x = a then true else v x
    let vF : BiModalForm α → Bool := fun x => if x = a then false else v x
    have hmapT : B.map (biPropLit vT) = B.map (biPropLit v) := by
      refine List.map_congr_left fun x hx => ?_
      have hne : x ≠ a := fun hxa => haB (hxa ▸ hx)
      simp [biPropLit, biPropEval_of_isBiPrime _ (hBPrime x hx), vT, hne]
    have hmapF : B.map (biPropLit vF) = B.map (biPropLit v) := by
      refine List.map_congr_left fun x hx => ?_
      have hne : x ≠ a := fun hxa => haB (hxa ▸ hx)
      simp [biPropLit, biPropEval_of_isBiPrime _ (hBPrime x hx), vF, hne]
    have hT : ⊢_CS2 (a ⟶ (B.map (biPropLit v)).foldr BiModalForm.imp p) := by
      have := h vT
      simp only [List.map_cons, List.foldr_cons, hmapT] at this
      have hlit : biPropLit vT a = a := by simp [biPropLit, biPropEval_of_isBiPrime _ haPrime, vT]
      rwa [hlit] at this
    have hF : ⊢_CS2 (∼a ⟶ (B.map (biPropLit v)).foldr BiModalForm.imp p) := by
      have := h vF
      simp only [List.map_cons, List.foldr_cons, hmapF] at this
      have hlit : biPropLit vF a = ∼a := by simp [biPropLit, biPropEval_of_isBiPrime _ haPrime, vF]
      rwa [hlit] at this
    exact .mp (.mp (cs2_case_split a _) hT) hF

/-- **Classical propositional completeness inside `CS₂`.** -/
theorem cs2_of_propTaut (p : BiModalForm α)
    (htaut : ∀ v : BiModalForm α → Bool, biPropEval v p = true) : ⊢_CS2 p := by
  classical
  let A := (biPropPrimes p).dedup
  refine bi_kalmar_elim A p (List.nodup_dedup _)
    (fun x hx => isBiPrime_of_mem (List.mem_dedup.mp hx)) fun v => ?_
  have hk := bi_kalmar_lemma v A p (fun x hx => List.mem_dedup.mpr hx)
  simp only [biPropLit, htaut v, ↓reduceIte] at hk
  exact hk

@[simp] theorem biPropEval_neg (v : BiModalForm α → Bool) (p : BiModalForm α) :
    biPropEval v (∼p) = !biPropEval v p := by simp [BiModalForm.neg, biPropEval]

@[simp] theorem biPropEval_top (v : BiModalForm α → Bool) :
    biPropEval v BiModalForm.top = true := by simp [BiModalForm.top, biPropEval]

@[simp] theorem biPropEval_conj (v : BiModalForm α → Bool) (p q : BiModalForm α) :
    biPropEval v (p ⋀ q) = (biPropEval v p && biPropEval v q) := by
  cases h1 : biPropEval v p <;> cases h2 : biPropEval v q <;>
    simp [BiModalForm.conj, biPropEval, h1, h2]

@[simp] theorem biPropEval_disj (v : BiModalForm α → Bool) (p q : BiModalForm α) :
    biPropEval v (p ⋁ q) = (biPropEval v p || biPropEval v q) := by
  cases h1 : biPropEval v p <;> cases h2 : biPropEval v q <;>
    simp [BiModalForm.disj, biPropEval, h1, h2]

@[simp] theorem biPropEval_iff (v : BiModalForm α → Bool) (p q : BiModalForm α) :
    biPropEval v (p ⟷ q) = (biPropEval v p == biPropEval v q) := by
  cases h1 : biPropEval v p <;> cases h2 : biPropEval v q <;>
    simp [BiModalForm.iff, biPropEval, h1, h2]

theorem biPropEval_bot_eq_true (v : BiModalForm α → Bool) :
    (biPropEval v .bot = true) ↔ False := by simp [biPropEval]

theorem biPropEval_imp_eq_true (v : BiModalForm α → Bool) (p q : BiModalForm α) :
    (biPropEval v (p ⟶ q) = true) ↔ (biPropEval v p = true → biPropEval v q = true) := by
  cases hp : biPropEval v p <;> cases hq : biPropEval v q <;> simp [biPropEval, hp, hq]

theorem biPropEval_neg_eq_true (v : BiModalForm α → Bool) (p : BiModalForm α) :
    (biPropEval v (∼p) = true) ↔ ¬ (biPropEval v p = true) := by
  cases hp : biPropEval v p <;> simp [biPropEval_neg, hp]

theorem biPropEval_top_eq_true (v : BiModalForm α → Bool) :
    (biPropEval v BiModalForm.top = true) ↔ True := by simp [biPropEval_top]

theorem biPropEval_conj_eq_true (v : BiModalForm α → Bool) (p q : BiModalForm α) :
    (biPropEval v (p ⋀ q) = true) ↔ (biPropEval v p = true ∧ biPropEval v q = true) := by
  cases hp : biPropEval v p <;> cases hq : biPropEval v q <;> simp [biPropEval_conj, hp, hq]

theorem biPropEval_disj_eq_true (v : BiModalForm α → Bool) (p q : BiModalForm α) :
    (biPropEval v (p ⋁ q) = true) ↔ (biPropEval v p = true ∨ biPropEval v q = true) := by
  cases hp : biPropEval v p <;> cases hq : biPropEval v q <;> simp [biPropEval_disj, hp, hq]

theorem biPropEval_iff_eq_true (v : BiModalForm α → Bool) (p q : BiModalForm α) :
    (biPropEval v (p ⟷ q) = true) ↔ (biPropEval v p = true ↔ biPropEval v q = true) := by
  cases hp : biPropEval v p <;> cases hq : biPropEval v q <;> simp [biPropEval_iff, hp, hq]

@[simp] theorem biPropEval_box0Plus (v : BiModalForm α → Bool) (p : BiModalForm α) :
    biPropEval v (□₀⁺p) = (biPropEval v p && biPropEval v (□₀p)) := by
  simp [BiModalForm.box0Plus]

theorem biPropEval_box0Plus_eq_true (v : BiModalForm α → Bool) (p : BiModalForm α) :
    (biPropEval v (□₀⁺p) = true) ↔ (biPropEval v p = true ∧ biPropEval v (□₀p) = true) := by
  cases hp : biPropEval v p <;> cases hbp : biPropEval v (□₀p) <;>
    simp [biPropEval_box0Plus, hp, hbp]

end CS2Propositional

local macro "cs2_taut" : tactic =>
  `(tactic| refine cs2_of_propTaut _ (fun _ => by
    simp only [List.foldr_nil, biPropEval_bot_eq_true, biPropEval_imp_eq_true,
      biPropEval_neg_eq_true, biPropEval_top_eq_true, biPropEval_conj_eq_true,
      biPropEval_disj_eq_true, biPropEval_iff_eq_true, biPropEval_box0Plus_eq_true]; try tauto))

section CS2ModalCalculus

variable {α : Type*}

theorem cs2_box0_mono {p q : BiModalForm α} (h : ⊢_CS2 (p ⟶ q)) : ⊢_CS2 (□₀p ⟶ □₀q) :=
  .mp (.ax_K0 p q) (.nec0 h)

theorem cs2_box1_mono {p q : BiModalForm α} (h : ⊢_CS2 (p ⟶ q)) : ⊢_CS2 (□₁p ⟶ □₁q) :=
  .mp (.ax_K1 p q) (.nec1 h)

theorem cs2_conj_intro {p q : BiModalForm α} (hp : ⊢_CS2 p) (hq : ⊢_CS2 q) : ⊢_CS2 (p ⋀ q) :=
  .mp (.mp (by cs2_taut : ⊢_CS2 (p ⟶ q ⟶ (p ⋀ q))) hp) hq

theorem cs2_iff_intro {p q : BiModalForm α} (h1 : ⊢_CS2 (p ⟶ q)) (h2 : ⊢_CS2 (q ⟶ p)) :
    ⊢_CS2 (p ⟷ q) :=
  cs2_conj_intro h1 h2

theorem cs2_iff_mp {p q : BiModalForm α} (h : ⊢_CS2 (p ⟷ q)) : ⊢_CS2 (p ⟶ q) :=
  .mp (by cs2_taut) h

theorem cs2_iff_mpr {p q : BiModalForm α} (h : ⊢_CS2 (p ⟷ q)) : ⊢_CS2 (q ⟶ p) :=
  .mp (by cs2_taut) h

theorem cs2_iff_refl (p : BiModalForm α) : ⊢_CS2 (p ⟷ p) := by cs2_taut

theorem cs2_box0_conj (p q : BiModalForm α) : ⊢_CS2 ((□₀p ⋀ □₀q) ⟶ □₀(p ⋀ q)) := by
  have h1 : ⊢_CS2 (□₀p ⟶ □₀q ⟶ □₀(p ⋀ q)) :=
    cs2_comp (cs2_box0_mono (by cs2_taut : ⊢_CS2 (p ⟶ q ⟶ (p ⋀ q)))) (.ax_K0 q (p ⋀ q))
  exact .mp (by cs2_taut) h1

theorem cs2_box1_conj (p q : BiModalForm α) : ⊢_CS2 ((□₁p ⋀ □₁q) ⟶ □₁(p ⋀ q)) := by
  have h1 : ⊢_CS2 (□₁p ⟶ □₁q ⟶ □₁(p ⋀ q)) :=
    cs2_comp (cs2_box1_mono (by cs2_taut : ⊢_CS2 (p ⟶ q ⟶ (p ⋀ q)))) (.ax_K1 q (p ⋀ q))
  exact .mp (by cs2_taut) h1

/-- Embedding `GL` into the weak modality `□₀` of `CS₂`. -/
def toCS2Box0 : SOA.Logic.ProvabilityLogic.ModalForm α → BiModalForm α
  | .atom a => .atom a
  | .bot => .bot
  | .imp p q => .imp (toCS2Box0 p) (toCS2Box0 q)
  | .box p => .box0 (toCS2Box0 p)

/-- Embedding `GL` into the strong modality `□₁` of `CS₂`. -/
def toCS2Box1 : SOA.Logic.ProvabilityLogic.ModalForm α → BiModalForm α
  | .atom a => .atom a
  | .bot => .bot
  | .imp p q => .imp (toCS2Box1 p) (toCS2Box1 q)
  | .box p => .box1 (toCS2Box1 p)

theorem cs2_of_gl_box0 {φ : SOA.Logic.ProvabilityLogic.ModalForm α}
    (h : SOA.Logic.ProvabilityLogic.GLDerivable φ) : ⊢_CS2 (toCS2Box0 φ) := by
  induction h with
  | ax_k_imp _ _ => exact .ax_k_imp _ _
  | ax_s_imp _ _ _ => exact .ax_s_imp _ _ _
  | ax_dne _ => exact .ax_dne _
  | ax_K _ _ => exact .ax_K0 _ _
  | ax_L _ => exact .ax_L0 _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec0 ih

theorem cs2_of_gl_box1 {φ : SOA.Logic.ProvabilityLogic.ModalForm α}
    (h : SOA.Logic.ProvabilityLogic.GLDerivable φ) : ⊢_CS2 (toCS2Box1 φ) := by
  induction h with
  | ax_k_imp _ _ => exact .ax_k_imp _ _
  | ax_s_imp _ _ _ => exact .ax_s_imp _ _ _
  | ax_dne _ => exact .ax_dne _
  | ax_K _ _ => exact .ax_K1 _ _
  | ax_L _ => exact .ax_L1 _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec1 ih

/-- Derived Axiom `4` for `□₀`: `⊢_CS2 (□₀p ⟶ □₀□₀p)`. -/
theorem cs2_four0 (p : BiModalForm α) : ⊢_CS2 (□₀p ⟶ □₀(□₀p)) := by
  let q := p ⋀ □₀p
  have hstep : ⊢_CS2 (p ⟶ □₀q ⟶ q) :=
    .mp (by dsimp only [q]; cs2_taut : ⊢_CS2 ((□₀q ⟶ □₀p) ⟶ p ⟶ □₀q ⟶ q))
      (cs2_box0_mono (by dsimp only [q]; cs2_taut))
  exact cs2_comp (cs2_comp (cs2_box0_mono hstep) (.ax_L0 q))
    (cs2_box0_mono (by dsimp only [q]; cs2_taut))

/-- Derived Axiom `4` for `□₁`: `⊢_CS2 (□₁p ⟶ □₁□₁p)`. -/
theorem cs2_four1 (p : BiModalForm α) : ⊢_CS2 (□₁p ⟶ □₁(□₁p)) := by
  let q := p ⋀ □₁p
  have hstep : ⊢_CS2 (p ⟶ □₁q ⟶ q) :=
    .mp (by dsimp only [q]; cs2_taut : ⊢_CS2 ((□₁q ⟶ □₁p) ⟶ p ⟶ □₁q ⟶ q))
      (cs2_box1_mono (by dsimp only [q]; cs2_taut))
  exact cs2_comp (cs2_comp (cs2_box1_mono hstep) (.ax_L1 q))
    (cs2_box1_mono (by dsimp only [q]; cs2_taut))

/-- Admissible Löb's rule for `□₀`. -/
theorem cs2_lob0 {p : BiModalForm α} (h : ⊢_CS2 (□₀p ⟶ p)) : ⊢_CS2 p :=
  .mp h (.mp (.ax_L0 p) (.nec0 h))

/-- Admissible Löb's rule for `□₁`. -/
theorem cs2_lob1 {p : BiModalForm α} (h : ⊢_CS2 (□₁p ⟶ p)) : ⊢_CS2 p :=
  .mp h (.mp (.ax_L1 p) (.nec1 h))

/-- Positive `Σ₁`-introspection of `□₀` into `□₁` (`⊢_CS2 (□₀p ⟶ □₁□₀p)`), derived from
`cs2_four0` and `ax_sub`. -/
theorem cs2_sigma1_pos (p : BiModalForm α) : ⊢_CS2 (□₀p ⟶ □₁(□₀p)) :=
  cs2_comp (cs2_four0 p) (.ax_sub (□₀p))

/-- Formalized subtheory embedding inside `□₀` (`⊢_CS2 □₀(□₀p ⟶ □₁p)`): the weak theory knows
every `□₀`-proof is a `□₁`-proof, derived immediately via `nec0` on `ax_sub`. -/
theorem cs2_box0_sub (p : BiModalForm α) : ⊢_CS2 (□₀(□₀p ⟶ □₁p)) :=
  .nec0 (.ax_sub p)

theorem cs2_iff_symm {p q : BiModalForm α} (h : ⊢_CS2 (p ⟷ q)) : ⊢_CS2 (q ⟷ p) :=
  cs2_iff_intro (cs2_iff_mpr h) (cs2_iff_mp h)

theorem cs2_iff_trans {p q r : BiModalForm α} (h1 : ⊢_CS2 (p ⟷ q)) (h2 : ⊢_CS2 (q ⟷ r)) :
    ⊢_CS2 (p ⟷ r) :=
  cs2_iff_intro (cs2_comp (cs2_iff_mp h1) (cs2_iff_mp h2))
    (cs2_comp (cs2_iff_mpr h2) (cs2_iff_mpr h1))

theorem cs2_box0_iff (p q : BiModalForm α) : ⊢_CS2 (□₀(p ⟷ q) ⟶ (□₀p ⟷ □₀q)) := by
  have h1 : ⊢_CS2 (□₀(p ⟷ q) ⟶ (□₀p ⟶ □₀q)) :=
    cs2_comp (cs2_box0_mono (by cs2_taut)) (.ax_K0 p q)
  have h2 : ⊢_CS2 (□₀(p ⟷ q) ⟶ (□₀q ⟶ □₀p)) :=
    cs2_comp (cs2_box0_mono (by cs2_taut)) (.ax_K0 q p)
  exact .mp (.mp (by cs2_taut) h1) h2

theorem cs2_box1_iff (p q : BiModalForm α) : ⊢_CS2 (□₁(p ⟷ q) ⟶ (□₁p ⟷ □₁q)) := by
  have h1 : ⊢_CS2 (□₁(p ⟷ q) ⟶ (□₁p ⟶ □₁q)) :=
    cs2_comp (cs2_box1_mono (by cs2_taut)) (.ax_K1 p q)
  have h2 : ⊢_CS2 (□₁(p ⟷ q) ⟶ (□₁q ⟶ □₁p)) :=
    cs2_comp (cs2_box1_mono (by cs2_taut)) (.ax_K1 q p)
  exact .mp (.mp (by cs2_taut) h1) h2

theorem cs2_box0_box0Plus (p : BiModalForm α) : ⊢_CS2 (□₀p ⟶ □₀(□₀⁺p)) := by
  have h1 : ⊢_CS2 (□₀p ⟶ (□₀p ⋀ □₀(□₀p))) :=
    .mp (by cs2_taut : ⊢_CS2 ((□₀p ⟶ □₀(□₀p)) ⟶ □₀p ⟶ (□₀p ⋀ □₀(□₀p)))) (cs2_four0 p)
  exact cs2_comp h1 (cs2_box0_conj p (□₀p))

theorem cs2_box0Plus_box0 (p : BiModalForm α) : ⊢_CS2 (□₀⁺p ⟶ □₀(□₀⁺p)) :=
  cs2_comp (by cs2_taut : ⊢_CS2 (□₀⁺p ⟶ □₀p)) (cs2_box0_box0Plus p)

/-- Cross-modal lift: `□₀p` implies `□₁(□₀⁺p)` by combining `ax_sub` (`□₀p ⟶ □₁p`) and
`cs2_sigma1_pos` (`□₀p ⟶ □₁□₀p`). -/
theorem cs2_box0_box1_box0Plus (p : BiModalForm α) : ⊢_CS2 (□₀p ⟶ □₁(□₀⁺p)) := by
  have h1 : ⊢_CS2 (□₀p ⟶ (□₁p ⋀ □₁(□₀p))) :=
    .mp (.mp (by cs2_taut : ⊢_CS2 ((□₀p ⟶ □₁p) ⟶ (□₀p ⟶ □₁(□₀p)) ⟶
      (□₀p ⟶ (□₁p ⋀ □₁(□₀p))))) (.ax_sub p)) (cs2_sigma1_pos p)
  exact cs2_comp h1 (cs2_box1_conj p (□₀p))

theorem cs2_box0Plus_box1_box0Plus (p : BiModalForm α) : ⊢_CS2 (□₀⁺p ⟶ □₁(□₀⁺p)) :=
  cs2_comp (by cs2_taut : ⊢_CS2 (□₀⁺p ⟶ □₀p)) (cs2_box0_box1_box0Plus p)

end CS2ModalCalculus

/-! #### Constructive Bimodal de Jongh–Sambin Fixed-Point Uniqueness & Existence in `CS₂` -/

section CS2BimodalFixedPoints

variable {α : Type*} [DecidableEq α]

/-- **Full Bimodal Substitution Congruence (`cs2_subst_iff`):**
Because `□₀⁺(a ⟷ b)` implies both `□₀(□₀⁺(a ⟷ b))` and `□₁(□₀⁺(a ⟷ b))`, `□₀⁺(a ⟷ b)`
substitutes equivalence through *arbitrary* bimodal formulas `γ` (including any nesting of `□₀`
and `□₁`). -/
theorem cs2_subst_iff (x : α) (a b γ : BiModalForm α) :
    ⊢_CS2 (□₀⁺(a ⟷ b) ⟶ (γ.subst x a ⟷ γ.subst x b)) := by
  induction γ with
  | atom v =>
    by_cases hv : v = x
    · subst hv; simp only [BiModalForm.subst, ↓reduceIte]; cs2_taut
    · simp only [BiModalForm.subst, hv, ↓reduceIte]; cs2_taut
  | bot => simp only [BiModalForm.subst]; cs2_taut
  | imp p q ihp ihq =>
    have ht : ⊢_CS2 ((□₀⁺(a ⟷ b) ⟶ (p.subst x a ⟷ p.subst x b)) ⟶
        (□₀⁺(a ⟷ b) ⟶ (q.subst x a ⟷ q.subst x b)) ⟶
        (□₀⁺(a ⟷ b) ⟶ ((p.subst x a ⟶ q.subst x a) ⟷ (p.subst x b ⟶ q.subst x b)))) := by
      cs2_taut
    exact .mp (.mp ht ihp) ihq
  | box0 p ih =>
    exact cs2_comp (cs2_comp (cs2_box0Plus_box0 (a ⟷ b)) (cs2_box0_mono ih))
      (cs2_box0_iff (p.subst x a) (p.subst x b))
  | box1 p ih =>
    exact cs2_comp (cs2_comp (cs2_box0Plus_box1_box0Plus (a ⟷ b)) (cs2_box1_mono ih))
      (cs2_box1_iff (p.subst x a) (p.subst x b))

/-- **Modalized Bimodal Congruence (`cs2_subst_iff_modalized`):**
Whenever every occurrence of `x` in `γ` lies inside `□₀` or `□₁`, `□₀(a ⟷ b)` alone suffices to
derive `γ[x := a] ⟷ γ[x := b]`. -/
theorem cs2_subst_iff_modalized (x : α) (a b γ : BiModalForm α)
    (hmod : γ.IsModalizedIn x = true) :
    ⊢_CS2 (□₀(a ⟷ b) ⟶ (γ.subst x a ⟷ γ.subst x b)) := by
  induction γ with
  | atom v =>
    simp only [BiModalForm.IsModalizedIn, bne_iff_ne] at hmod
    simp only [BiModalForm.subst, hmod, ↓reduceIte]; cs2_taut
  | bot => simp only [BiModalForm.subst]; cs2_taut
  | imp p q ihp ihq =>
    simp only [BiModalForm.IsModalizedIn, Bool.and_eq_true] at hmod
    have ht : ⊢_CS2 ((□₀(a ⟷ b) ⟶ (p.subst x a ⟷ p.subst x b)) ⟶
        (□₀(a ⟷ b) ⟶ (q.subst x a ⟷ q.subst x b)) ⟶
        (□₀(a ⟷ b) ⟶ ((p.subst x a ⟶ q.subst x a) ⟷ (p.subst x b ⟶ q.subst x b)))) := by
      cs2_taut
    exact .mp (.mp ht (ihp hmod.1)) (ihq hmod.2)
  | box0 p _ =>
    exact cs2_comp (cs2_comp (cs2_box0_box0Plus (a ⟷ b)) (cs2_box0_mono (cs2_subst_iff x a b p)))
      (cs2_box0_iff (p.subst x a) (p.subst x b))
  | box1 p _ =>
    exact cs2_comp (cs2_comp (cs2_box0_box1_box0Plus (a ⟷ b))
      (cs2_box1_mono (cs2_subst_iff x a b p))) (cs2_box1_iff (p.subst x a) (p.subst x b))

/-- **Object-Level Uniqueness of Bimodal Fixed Points (`cs2_modal_fixed_point_unique_box0Plus`):**
For *any* bimodal formula `φ` modalized in `x` (under arbitrary combinations of `□₀` and `□₁`),
any two `□₀⁺`-fixed points of `φ` are provably equivalent in `CS₂`. -/
theorem cs2_modal_fixed_point_unique_box0Plus {x : α} {φ p q : BiModalForm α}
    (hmod : φ.IsModalizedIn x = true) :
    ⊢_CS2 (□₀⁺(p ⟷ φ.subst x p) ⟶ □₀⁺(q ⟷ φ.subst x q) ⟶ □₀⁺(p ⟷ q)) := by
  let H := □₀⁺(p ⟷ φ.subst x p) ⋀ □₀⁺(q ⟷ φ.subst x q)
  have hcong := cs2_subst_iff_modalized x p q φ hmod
  have hstep1 : ⊢_CS2 (H ⟶ (□₀(p ⟷ q) ⟶ (p ⟷ q))) := by
    have ht : ⊢_CS2 ((□₀(p ⟷ q) ⟶ (φ.subst x p ⟷ φ.subst x q)) ⟶
        H ⟶ (□₀(p ⟷ q) ⟶ (p ⟷ q))) := by dsimp only [H]; cs2_taut
    exact .mp ht hcong
  have hHbox : ⊢_CS2 (H ⟶ □₀ H) := by
    have h1 := cs2_box0Plus_box0 (p ⟷ φ.subst x p)
    have h2 := cs2_box0Plus_box0 (q ⟷ φ.subst x q)
    have h3 : ⊢_CS2 (H ⟶ (□₀(□₀⁺(p ⟷ φ.subst x p)) ⋀ □₀(□₀⁺(q ⟷ φ.subst x q)))) := by
      have ht : ⊢_CS2 ((□₀⁺(p ⟷ φ.subst x p) ⟶ □₀(□₀⁺(p ⟷ φ.subst x p))) ⟶
          (□₀⁺(q ⟷ φ.subst x q) ⟶ □₀(□₀⁺(q ⟷ φ.subst x q))) ⟶
          H ⟶ (□₀(□₀⁺(p ⟷ φ.subst x p)) ⋀ □₀(□₀⁺(q ⟷ φ.subst x q)))) := by
        dsimp only [H]; cs2_taut
      exact .mp (.mp ht h1) h2
    exact cs2_comp h3 (cs2_box0_conj _ _)
  have hbox_pq : ⊢_CS2 (H ⟶ □₀(p ⟷ q)) :=
    cs2_comp (cs2_comp hHbox (cs2_box0_mono hstep1)) (.ax_L0 (p ⟷ q))
  have hpq : ⊢_CS2 (H ⟶ (p ⟷ q)) := cs2_mp_under hstep1 hbox_pq
  have hboth : ⊢_CS2 (H ⟶ □₀⁺(p ⟷ q)) :=
    .mp (.mp (by cs2_taut : ⊢_CS2 ((H ⟶ (p ⟷ q)) ⟶ (H ⟶ □₀(p ⟷ q)) ⟶ (H ⟶ □₀⁺(p ⟷ q))))
      hpq) hbox_pq
  exact .mp (by dsimp only [H]; cs2_taut) hboth

theorem cs2_modal_fixed_point_unique {x : α} {φ p q : BiModalForm α}
    (hmod : φ.IsModalizedIn x = true) :
    ⊢_CS2 (□₀⁺(p ⟷ φ.subst x p) ⟶ □₀⁺(q ⟷ φ.subst x q) ⟶ (p ⟷ q)) :=
  .mp (by cs2_taut) (cs2_modal_fixed_point_unique_box0Plus (p := p) (q := q) hmod)

/-- **Admissible-Rule Uniqueness of Bimodal Fixed Points (`cs2_modal_fixed_point_unique_rule`):**
Any two `CS₂`-fixed points of a modalized bimodal formula `φ` are `CS₂`-provably equivalent. -/
theorem cs2_modal_fixed_point_unique_rule {x : α} {φ p q : BiModalForm α}
    (hmod : φ.IsModalizedIn x = true)
    (hp : ⊢_CS2 (p ⟷ φ.subst x p)) (hq : ⊢_CS2 (q ⟷ φ.subst x q)) :
    ⊢_CS2 (p ⟷ q) :=
  .mp (.mp (cs2_modal_fixed_point_unique hmod) (cs2_conj_intro hp (.nec0 hp)))
    (cs2_conj_intro hq (.nec0 hq))

/-! ##### Constructive Existence I: `□₀`-Guarded Bimodal Formulas (`cs2ModalFixedPoint0`) -/

private def topBoxes0With (x : α) : BiModalForm α → List (BiModalForm α)
  | .atom _ | .bot | .box1 _ => []
  | .imp p q => topBoxes0With x p ++ topBoxes0With x q
  | .box0 t => if t.HasAtom x then [t] else []

private def substTopBox0 (t r : BiModalForm α) : BiModalForm α → BiModalForm α
  | .atom a => .atom a
  | .bot => .bot
  | .imp p q => .imp (substTopBox0 t r p) (substTopBox0 t r q)
  | .box0 u => if u = t then r else .box0 u
  | .box1 u => .box1 u

private theorem not_hasAtom_of_topBoxes0With_nil {x : α} {φ : BiModalForm α}
    (hmod : φ.IsBox0ModalizedIn x = true) (hnil : topBoxes0With x φ = []) :
    φ.HasAtom x = false := by
  induction φ with
  | atom a =>
    simp only [BiModalForm.IsBox0ModalizedIn, bne_iff_ne] at hmod
    simp [BiModalForm.HasAtom, hmod]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [BiModalForm.IsBox0ModalizedIn, Bool.and_eq_true] at hmod
    simp only [topBoxes0With, List.append_eq_nil_iff] at hnil
    simp [BiModalForm.HasAtom, ihp hmod.1 hnil.1, ihq hmod.2 hnil.2]
  | box0 t _ =>
    simp only [topBoxes0With] at hnil
    cases ht : t.HasAtom x
    · simpa [BiModalForm.HasAtom] using ht
    · simp [ht] at hnil
  | box1 t _ =>
    simp only [BiModalForm.IsBox0ModalizedIn, Bool.not_eq_true'] at hmod
    exact hmod

private theorem topBoxes0With_of_not_hasAtom {x : α} {r : BiModalForm α}
    (hr : r.HasAtom x = false) : topBoxes0With x r = [] := by
  induction r with
  | atom _ | bot | box1 _ => rfl
  | imp p q ihp ihq =>
    simp only [BiModalForm.HasAtom, Bool.or_eq_false_iff] at hr
    simp [topBoxes0With, ihp hr.1, ihq hr.2]
  | box0 t _ =>
    simp only [BiModalForm.HasAtom] at hr
    simp [topBoxes0With, hr]

private theorem isBox0ModalizedIn_of_not_hasAtom {x : α} {r : BiModalForm α}
    (hr : r.HasAtom x = false) : r.IsBox0ModalizedIn x = true := by
  induction r with
  | atom a =>
    simp only [BiModalForm.HasAtom, beq_eq_false_iff_ne] at hr
    simp [BiModalForm.IsBox0ModalizedIn, hr]
  | bot | box0 _ => rfl
  | imp p q ihp ihq =>
    simp only [BiModalForm.HasAtom, Bool.or_eq_false_iff] at hr
    simp [BiModalForm.IsBox0ModalizedIn, ihp hr.1, ihq hr.2]
  | box1 t _ =>
    simp only [BiModalForm.HasAtom] at hr
    simp [BiModalForm.IsBox0ModalizedIn, hr]

private theorem isBox0ModalizedIn_substTopBox0 {x : α} {t r φ : BiModalForm α}
    (hmod : φ.IsBox0ModalizedIn x = true) (hr : r.HasAtom x = false) :
    (substTopBox0 t r φ).IsBox0ModalizedIn x = true := by
  induction φ with
  | atom _ | bot | box1 _ => exact hmod
  | imp p q ihp ihq =>
    simp only [BiModalForm.IsBox0ModalizedIn, Bool.and_eq_true] at hmod
    simp [substTopBox0, BiModalForm.IsBox0ModalizedIn, ihp hmod.1, ihq hmod.2]
  | box0 u _ =>
    simp only [substTopBox0]
    split_ifs
    · exact isBox0ModalizedIn_of_not_hasAtom hr
    · rfl

private theorem mem_topBoxes0With_substTopBox0 {x : α} {t r φ u : BiModalForm α}
    (hr : r.HasAtom x = false)
    (hu : u ∈ topBoxes0With x (substTopBox0 t r φ)) :
    u ∈ topBoxes0With x φ ∧ u ≠ t := by
  induction φ with
  | atom _ | bot | box1 _ => simp [substTopBox0, topBoxes0With] at hu
  | imp p q ihp ihq =>
    simp only [substTopBox0, topBoxes0With, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact ⟨Or.inl (ihp h).1, (ihp h).2⟩
    · exact ⟨Or.inr (ihq h).1, (ihq h).2⟩
  | box0 w _ =>
    simp only [substTopBox0] at hu
    split_ifs at hu with hwt
    · rw [topBoxes0With_of_not_hasAtom hr] at hu; cases hu
    · simp only [topBoxes0With] at hu ⊢
      split_ifs at hu with hw
      · simp only [List.mem_singleton] at hu
        subst hu
        exact ⟨by simp [hw], hwt⟩
      · cases hu

private theorem topBoxes0_card_lt {x : α} {t r φ : BiModalForm α}
    (ht : t ∈ topBoxes0With x φ) (hr : r.HasAtom x = false) :
    (topBoxes0With x (substTopBox0 t r φ)).toFinset.card < (topBoxes0With x φ).toFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact (mem_topBoxes0With_substTopBox0 hr hu).1
  · intro heq
    have ht' : t ∈ (topBoxes0With x (substTopBox0 t r φ)).toFinset := by
      rw [heq, List.mem_toFinset]; exact ht
    exact (mem_topBoxes0With_substTopBox0 hr (List.mem_toFinset.mp ht')).2 rfl

private theorem cs2_substTopBox0_congr {x : α} (t r₁ r₂ φ p : BiModalForm α)
    (hmod : φ.IsBox0ModalizedIn x = true)
    (hr₁ : r₁.HasAtom x = false) (hr₂ : r₂.HasAtom x = false) :
    ⊢_CS2 ((r₁ ⟷ r₂) ⟶
      ((substTopBox0 t r₁ φ).subst x p ⟷ (substTopBox0 t r₂ φ).subst x p)) := by
  induction φ with
  | atom a =>
    simp only [BiModalForm.IsBox0ModalizedIn, bne_iff_ne] at hmod
    simp only [substTopBox0, BiModalForm.subst, hmod, ↓reduceIte]; cs2_taut
  | bot => simp only [substTopBox0, BiModalForm.subst]; cs2_taut
  | imp u w ihu ihw =>
    simp only [BiModalForm.IsBox0ModalizedIn, Bool.and_eq_true] at hmod
    have ht : ⊢_CS2 (((r₁ ⟷ r₂) ⟶
          ((substTopBox0 t r₁ u).subst x p ⟷ (substTopBox0 t r₂ u).subst x p)) ⟶
        ((r₁ ⟷ r₂) ⟶
          ((substTopBox0 t r₁ w).subst x p ⟷ (substTopBox0 t r₂ w).subst x p)) ⟶
        ((r₁ ⟷ r₂) ⟶
          (((substTopBox0 t r₁ u).subst x p ⟶ (substTopBox0 t r₁ w).subst x p) ⟷
           ((substTopBox0 t r₂ u).subst x p ⟶ (substTopBox0 t r₂ w).subst x p)))) := by
      cs2_taut
    exact .mp (.mp ht (ihu hmod.1)) (ihw hmod.2)
  | box0 u _ =>
    simp only [substTopBox0]
    split_ifs
    · rw [BiModalForm.subst_of_not_hasAtom hr₁, BiModalForm.subst_of_not_hasAtom hr₂]
      exact cs2_id (r₁ ⟷ r₂)
    · simp only [BiModalForm.subst]; cs2_taut
  | box1 u _ =>
    simp only [substTopBox0, BiModalForm.subst]; cs2_taut

private theorem cs2_substTopBox0_vs_orig {x : α} (t r φ p : BiModalForm α)
    (hmod : φ.IsBox0ModalizedIn x = true) (hr : r.HasAtom x = false) :
    ⊢_CS2 ((r ⟷ □₀(t.subst x p)) ⟶
      ((substTopBox0 t r φ).subst x p ⟷ φ.subst x p)) := by
  induction φ with
  | atom a =>
    simp only [BiModalForm.IsBox0ModalizedIn, bne_iff_ne] at hmod
    simp only [substTopBox0, BiModalForm.subst, hmod, ↓reduceIte]; cs2_taut
  | bot => simp only [substTopBox0, BiModalForm.subst]; cs2_taut
  | imp u w ihu ihw =>
    simp only [BiModalForm.IsBox0ModalizedIn, Bool.and_eq_true] at hmod
    have ht : ⊢_CS2 (((r ⟷ □₀(t.subst x p)) ⟶
          ((substTopBox0 t r u).subst x p ⟷ u.subst x p)) ⟶
        ((r ⟷ □₀(t.subst x p)) ⟶
          ((substTopBox0 t r w).subst x p ⟷ w.subst x p)) ⟶
        ((r ⟷ □₀(t.subst x p)) ⟶
          (((substTopBox0 t r u).subst x p ⟶ (substTopBox0 t r w).subst x p) ⟷
           (u.subst x p ⟶ w.subst x p)))) := by
      cs2_taut
    exact .mp (.mp ht (ihu hmod.1)) (ihw hmod.2)
  | box0 u _ =>
    simp only [substTopBox0]
    split_ifs with hut
    · subst hut
      rw [BiModalForm.subst_of_not_hasAtom hr]
      exact cs2_id (r ⟷ □₀(u.subst x p))
    · simp only [BiModalForm.subst]; cs2_taut
  | box1 u _ =>
    simp only [substTopBox0, BiModalForm.subst]; cs2_taut

private def cs2ModalFixedPoint0Aux (x : α) : ℕ → BiModalForm α → BiModalForm α
  | 0, φ => φ
  | n + 1, φ =>
    match topBoxes0With x φ with
    | [] => φ
    | t :: _ =>
      let φ₁ := substTopBox0 t BiModalForm.top φ
      let a := cs2ModalFixedPoint0Aux x n φ₁
      let β := □₀(t.subst x a)
      let φ₂ := substTopBox0 t β φ
      cs2ModalFixedPoint0Aux x n φ₂

/-- **Constructive `CS₂` de Jongh–Sambin Operator for `□₀`-Guarded Bimodal Formulas:**
given `φ` with `φ.IsBox0ModalizedIn x = true` (including mixed formulas such as `□₀(□₁ x)`),
computes an explicit `x`-free bimodal formula `ψ` satisfying `⊢_CS2 (ψ ⟷ φ.subst x ψ)`. -/
def cs2ModalFixedPoint0 (x : α) (φ : BiModalForm α) : BiModalForm α :=
  cs2ModalFixedPoint0Aux x (topBoxes0With x φ).toFinset.card φ

private theorem cs2ModalFixedPoint0Aux_spec (x : α) :
    ∀ (n : ℕ) (φ : BiModalForm α),
      φ.IsBox0ModalizedIn x = true →
      (topBoxes0With x φ).toFinset.card ≤ n →
      (cs2ModalFixedPoint0Aux x n φ).HasAtom x = false ∧
      (⊢_CS2 (cs2ModalFixedPoint0Aux x n φ ⟷ φ.subst x (cs2ModalFixedPoint0Aux x n φ))) := by
  intro n
  induction n with
  | zero =>
    intro φ hmod hcard
    have hnil : topBoxes0With x φ = [] := by
      cases h : topBoxes0With x φ with
      | nil => rfl
      | cons t rest =>
        have hpos : 0 < (topBoxes0With x φ).toFinset.card :=
          Finset.card_pos.mpr ⟨t, List.mem_toFinset.mpr (by simp [h])⟩
        omega
    have hno := not_hasAtom_of_topBoxes0With_nil hmod hnil
    refine ⟨hno, ?_⟩
    simp only [cs2ModalFixedPoint0Aux, BiModalForm.subst_of_not_hasAtom hno]
    exact cs2_iff_refl φ
  | succ n ih =>
    intro φ hmod hcard
    simp only [cs2ModalFixedPoint0Aux]
    cases htb : topBoxes0With x φ with
    | nil =>
      have hno := not_hasAtom_of_topBoxes0With_nil hmod htb
      refine ⟨hno, ?_⟩
      rw [BiModalForm.subst_of_not_hasAtom hno]
      exact cs2_iff_refl φ
    | cons t rest =>
      have ht_mem : t ∈ topBoxes0With x φ := by simp [htb]
      have htop_no : (BiModalForm.top : BiModalForm α).HasAtom x = false := rfl
      let φ₁ := substTopBox0 t BiModalForm.top φ
      have hmod₁ : φ₁.IsBox0ModalizedIn x = true := isBox0ModalizedIn_substTopBox0 hmod htop_no
      have hcard₁ : (topBoxes0With x φ₁).toFinset.card ≤ n :=
        Nat.lt_succ_iff.mp ((topBoxes0_card_lt ht_mem htop_no).trans_le hcard)
      obtain ⟨ha_no, ha_fix⟩ := ih φ₁ hmod₁ hcard₁
      let a := cs2ModalFixedPoint0Aux x n φ₁
      let β := □₀(t.subst x a)
      have hβ_no : β.HasAtom x = false := by
        simpa [β, BiModalForm.HasAtom] using BiModalForm.hasAtom_subst_of_not_hasAtom (φ := t) ha_no
      let φ₂ := substTopBox0 t β φ
      have hmod₂ : φ₂.IsBox0ModalizedIn x = true := isBox0ModalizedIn_substTopBox0 hmod hβ_no
      have hcard₂ : (topBoxes0With x φ₂).toFinset.card ≤ n :=
        Nat.lt_succ_iff.mp ((topBoxes0_card_lt ht_mem hβ_no).trans_le hcard)
      obtain ⟨hp_no, hp_fix⟩ := ih φ₂ hmod₂ hcard₂
      let p := cs2ModalFixedPoint0Aux x n φ₂
      refine ⟨hp_no, ?_⟩
      have hβ_top : ⊢_CS2 (β ⟶ □₀⁺(β ⟷ BiModalForm.top)) := by
        have h1 : ⊢_CS2 (β ⟶ □₀ β) := cs2_four0 (t.subst x a)
        have h2 : ⊢_CS2 (β ⟶ (β ⟷ BiModalForm.top)) := by cs2_taut
        have h4 : ⊢_CS2 (β ⟶ □₀(β ⟷ BiModalForm.top)) := cs2_comp h1 (cs2_box0_mono h2)
        exact .mp (.mp (by cs2_taut : ⊢_CS2 ((β ⟶ (β ⟷ BiModalForm.top)) ⟶
          (β ⟶ □₀(β ⟷ BiModalForm.top)) ⟶ (β ⟶ □₀⁺(β ⟷ BiModalForm.top)))) h2) h4
      have hcongr_p := cs2_substTopBox0_congr t β BiModalForm.top φ p hmod hβ_no htop_no
      have hp_eq₁_now : ⊢_CS2 (β ⟶ (p ⟷ φ₁.subst x p)) := by
        have h1 : ⊢_CS2 (β ⟶ (φ₂.subst x p ⟷ φ₁.subst x p)) :=
          cs2_comp (by cs2_taut : ⊢_CS2 (β ⟶ (β ⟷ BiModalForm.top))) hcongr_p
        exact .mp (.mp (by cs2_taut : ⊢_CS2 ((p ⟷ φ₂.subst x p) ⟶
          (β ⟶ (φ₂.subst x p ⟷ φ₁.subst x p)) ⟶ (β ⟶ (p ⟷ φ₁.subst x p)))) hp_fix) h1
      have hp_eq₁_box : ⊢_CS2 (β ⟶ □₀(p ⟷ φ₁.subst x p)) := by
        have h1 : ⊢_CS2 (β ⟶ □₀(φ₂.subst x p ⟷ φ₁.subst x p)) :=
          cs2_comp (cs2_comp hβ_top (by cs2_taut : ⊢_CS2 (□₀⁺(β ⟷ BiModalForm.top) ⟶
            □₀(β ⟷ BiModalForm.top)))) (cs2_box0_mono hcongr_p)
        have h2 : ⊢_CS2 ((p ⟷ φ₂.subst x p) ⟶ (φ₂.subst x p ⟷ φ₁.subst x p) ⟶
            (p ⟷ φ₁.subst x p)) := by cs2_taut
        have h3 : ⊢_CS2 (□₀(φ₂.subst x p ⟷ φ₁.subst x p) ⟶ □₀(p ⟷ φ₁.subst x p)) :=
          .mp (.ax_K0 _ _) (.mp (.mp (.ax_K0 _ _) (.nec0 h2)) (.nec0 hp_fix))
        exact cs2_comp h1 h3
      have hp_eq₁_bp : ⊢_CS2 (β ⟶ □₀⁺(p ⟷ φ₁.subst x p)) :=
        .mp (.mp (by cs2_taut) hp_eq₁_now) hp_eq₁_box
      have huniq : ⊢_CS2 (□₀⁺(p ⟷ φ₁.subst x p) ⟶ □₀⁺(p ⟷ a)) :=
        .mp (cs2_flip (cs2_modal_fixed_point_unique_box0Plus
          (p := p) (q := a) (BiModalForm.isModalizedIn_of_isBox0ModalizedIn hmod₁)))
          (cs2_conj_intro ha_fix (.nec0 ha_fix))
      have hβ_t : ⊢_CS2 (β ⟶ (t.subst x p ⟷ t.subst x a)) :=
        cs2_comp (cs2_comp hp_eq₁_bp huniq) (cs2_subst_iff x p a t)
      have hfwd : ⊢_CS2 (β ⟶ □₀(t.subst x p)) := by
        have h1 : ⊢_CS2 (β ⟶ □₀(t.subst x p ⟷ t.subst x a)) :=
          cs2_comp (cs2_four0 (t.subst x a)) (cs2_box0_mono hβ_t)
        have h2 : ⊢_CS2 (□₀(t.subst x p ⟷ t.subst x a) ⟶ (□₀(t.subst x a) ⟶ □₀(t.subst x p))) :=
          cs2_comp (cs2_box0_iff (t.subst x p) (t.subst x a)) (by cs2_taut)
        exact cs2_mp_under (cs2_comp h1 h2) (cs2_id β)
      have hbwd : ⊢_CS2 (□₀(t.subst x p) ⟶ β) := by
        have h1 : ⊢_CS2 (t.subst x p ⟶ (β ⟶ t.subst x a)) :=
          .mp (by cs2_taut) hβ_t
        exact cs2_comp (cs2_box0_mono h1) (.ax_L0 (t.subst x a))
      have hφ₂_φ : ⊢_CS2 (φ₂.subst x p ⟷ φ.subst x p) :=
        .mp (cs2_substTopBox0_vs_orig t β φ p hmod hβ_no) (cs2_iff_intro hfwd hbwd)
      exact cs2_iff_trans hp_fix hφ₂_φ

/-- **Bimodal Fixed-Point Theorem I (`cs2_modal_fixed_point0`):**
if `φ.IsBox0ModalizedIn x = true`, then `ψ := cs2ModalFixedPoint0 x φ` is `x`-free and satisfies
`⊢_CS2 (ψ ⟷ φ.subst x ψ)`. -/
theorem cs2_modal_fixed_point0 {x : α} {φ : BiModalForm α}
    (hmod : φ.IsBox0ModalizedIn x = true) :
    (cs2ModalFixedPoint0 x φ).HasAtom x = false ∧
    (⊢_CS2 (cs2ModalFixedPoint0 x φ ⟷ φ.subst x (cs2ModalFixedPoint0 x φ))) :=
  cs2ModalFixedPoint0Aux_spec x (topBoxes0With x φ).toFinset.card φ hmod le_rfl

/-! ##### Constructive Existence II: `□₁`-Modalized Formulas with `x`-Free `□₀`s (`cs2ModalFixedPoint1`) -/

private abbrev Box0Atom (α : Type*) [DecidableEq α] (x : α) :=
  α ⊕ { u : BiModalForm α // u.HasAtom x = false }

private def toModal1 (x : α) : BiModalForm α → SOA.Logic.ProvabilityLogic.ModalForm (Box0Atom α x)
  | .atom a => .atom (Sum.inl a)
  | .bot => .bot
  | .imp p q => .imp (toModal1 x p) (toModal1 x q)
  | .box0 u =>
    if hu : u.HasAtom x = false then .atom (Sum.inr ⟨u, hu⟩) else .bot
  | .box1 p => .box (toModal1 x p)

private def fromModal1 {x : α} :
    SOA.Logic.ProvabilityLogic.ModalForm (Box0Atom α x) → BiModalForm α
  | .atom (Sum.inl a) => .atom a
  | .atom (Sum.inr ⟨u, _⟩) => .box0 u
  | .bot => .bot
  | .imp p q => .imp (fromModal1 p) (fromModal1 q)
  | .box p => .box1 (fromModal1 p)

/-- Note: `fromModal1` maps `GL` derivations into the pure `GL(□₁)` fragment of `CS₂`
(using neither `ax_sub` nor `ax_con0`!). -/
private theorem cs2_fromModal1_of_gl {x : α}
    {θ : SOA.Logic.ProvabilityLogic.ModalForm (Box0Atom α x)}
    (h : SOA.Logic.ProvabilityLogic.GLDerivable θ) : ⊢_CS2 (fromModal1 θ) := by
  induction h with
  | ax_k_imp _ _ => exact .ax_k_imp _ _
  | ax_s_imp _ _ _ => exact .ax_s_imp _ _ _
  | ax_dne _ => exact .ax_dne _
  | ax_K _ _ => exact .ax_K1 _ _
  | ax_L _ => exact .ax_L1 _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec1 ih

private theorem isModalizedIn_toModal1 {x : α} {φ : BiModalForm α}
    (hmod : φ.IsBox1ModalizedIn x = true) :
    (toModal1 x φ).IsModalizedIn (Sum.inl x) = true := by
  induction φ with
  | atom a =>
    simp only [BiModalForm.IsBox1ModalizedIn, bne_iff_ne] at hmod
    simp [toModal1, SOA.Logic.ProvabilityLogic.ModalForm.IsModalizedIn, hmod]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [BiModalForm.IsBox1ModalizedIn, Bool.and_eq_true] at hmod
    simp [toModal1, SOA.Logic.ProvabilityLogic.ModalForm.IsModalizedIn, ihp hmod.1, ihq hmod.2]
  | box0 u _ =>
    simp only [BiModalForm.IsBox1ModalizedIn, Bool.not_eq_true'] at hmod
    simp [toModal1, hmod, SOA.Logic.ProvabilityLogic.ModalForm.IsModalizedIn]
  | box1 _ _ => rfl

private theorem fromModal1_subst_toModal1 {x : α} {φ : BiModalForm α}
    (hno0 : φ.NoBox0With x = true)
    (θ : SOA.Logic.ProvabilityLogic.ModalForm (Box0Atom α x)) :
    fromModal1 ((toModal1 x φ).subst (Sum.inl x) θ) = φ.subst x (fromModal1 θ) := by
  induction φ with
  | atom a =>
    by_cases hax : a = x
    · subst hax
      simp [toModal1, SOA.Logic.ProvabilityLogic.ModalForm.subst, BiModalForm.subst]
    · have hne : (Sum.inl a : Box0Atom α x) ≠ Sum.inl x := fun h => hax (Sum.inl.inj h)
      simp [toModal1, SOA.Logic.ProvabilityLogic.ModalForm.subst, fromModal1, BiModalForm.subst,
        hax, hne]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [BiModalForm.NoBox0With, Bool.and_eq_true] at hno0
    simp [toModal1, SOA.Logic.ProvabilityLogic.ModalForm.subst, fromModal1, BiModalForm.subst,
      ihp hno0.1, ihq hno0.2]
  | box0 u _ =>
    simp only [BiModalForm.NoBox0With, Bool.not_eq_true'] at hno0
    have hsub : (□₀ u).subst x (fromModal1 θ) = □₀ u :=
      BiModalForm.subst_of_not_hasAtom (φ := □₀ u) hno0
    simp [toModal1, hno0, SOA.Logic.ProvabilityLogic.ModalForm.subst, fromModal1, hsub]
  | box1 p ih =>
    simp only [BiModalForm.NoBox0With] at hno0
    simp [toModal1, SOA.Logic.ProvabilityLogic.ModalForm.subst, fromModal1, BiModalForm.subst,
      ih hno0]

private theorem hasAtom_fromModal1 {x : α}
    {θ : SOA.Logic.ProvabilityLogic.ModalForm (Box0Atom α x)}
    (hno : θ.HasAtom (Sum.inl x) = false) :
    (fromModal1 θ).HasAtom x = false := by
  induction θ with
  | atom s =>
    rcases s with a | ⟨u, hu⟩
    · simp only [SOA.Logic.ProvabilityLogic.ModalForm.HasAtom, beq_eq_false_iff_ne] at hno
      have hne : a ≠ x := fun h => hno (congrArg Sum.inl h)
      simp [fromModal1, BiModalForm.HasAtom, hne]
    · exact hu
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [SOA.Logic.ProvabilityLogic.ModalForm.HasAtom, Bool.or_eq_false_iff] at hno
    simp [fromModal1, BiModalForm.HasAtom, ihp hno.1, ihq hno.2]
  | box p ih =>
    simp only [SOA.Logic.ProvabilityLogic.ModalForm.HasAtom] at hno
    simp [fromModal1, BiModalForm.HasAtom, ih hno]

/-- **Constructive `CS₂` de Jongh–Sambin Operator for `□₁`-Modalized Formulas (`cs2ModalFixedPoint1`):**
given `φ` with `φ.IsBox1ModalizedIn x = true` (such as `∼□₀(eupodC) ⋀ □₁(□₁ x)`), computes an
explicit `x`-free bimodal formula `ψ` satisfying `⊢_CS2 (ψ ⟷ φ.subst x ψ)` purely inside the
`GL(□₁)` fragment of `CS₂` (using neither `ax_sub` nor `ax_con0`!). -/
def cs2ModalFixedPoint1 (x : α) (φ : BiModalForm α) : BiModalForm α :=
  fromModal1 (SOA.Logic.ProvabilityLogic.modalFixedPoint (Sum.inl x) (toModal1 x φ))

/-- **Bimodal Fixed-Point Theorem II (`cs2_modal_fixed_point1`):**
if `φ.IsBox1ModalizedIn x = true`, then `ψ := cs2ModalFixedPoint1 x φ` is `x`-free and satisfies
`⊢_CS2 (ψ ⟷ φ.subst x ψ)`. -/
theorem cs2_modal_fixed_point1 {x : α} {φ : BiModalForm α}
    (hmod : φ.IsBox1ModalizedIn x = true) :
    (cs2ModalFixedPoint1 x φ).HasAtom x = false ∧
    (⊢_CS2 (cs2ModalFixedPoint1 x φ ⟷ φ.subst x (cs2ModalFixedPoint1 x φ))) := by
  obtain ⟨hno, hgl⟩ := SOA.Logic.ProvabilityLogic.gl_modal_fixed_point (isModalizedIn_toModal1 hmod)
  refine ⟨hasAtom_fromModal1 hno, ?_⟩
  have hcs2 := cs2_fromModal1_of_gl hgl
  dsimp only [ SOA.Logic.ProvabilityLogic.ModalForm.iff,
    SOA.Logic.ProvabilityLogic.ModalForm.conj,
    SOA.Logic.ProvabilityLogic.ModalForm.neg, fromModal1] at hcs2
  rwa [fromModal1_subst_toModal1 (BiModalForm.noBox0With_of_isBox1ModalizedIn hmod)] at hcs2

/-- Unified constructive bimodal fixed-point operator (`cs2ModalFixedPoint`): dispatches to
`cs2ModalFixedPoint0` when `φ.IsBox0ModalizedIn x` holds and to `cs2ModalFixedPoint1` otherwise. -/
def cs2ModalFixedPoint (x : α) (φ : BiModalForm α) : BiModalForm α :=
  if φ.IsBox0ModalizedIn x then cs2ModalFixedPoint0 x φ else cs2ModalFixedPoint1 x φ

/-- **Combined Constructive Bimodal Fixed-Point Existence & Uniqueness (`cs2_modal_fixed_point`):**
whenever `φ.IsBox0ModalizedIn x = true ∨ φ.IsBox1ModalizedIn x = true`, `ψ := cs2ModalFixedPoint x φ`
is `x`-free, satisfies `⊢_CS2 (ψ ⟷ φ.subst x ψ)`, and is `CS₂`-provably unique among *all*
solutions (`∀ χ, ⊢_CS2 (χ ⟷ φ.subst x χ) → ⊢_CS2 (χ ⟷ ψ)`). -/
theorem cs2_modal_fixed_point {x : α} {φ : BiModalForm α}
    (hmod : φ.IsBox0ModalizedIn x = true ∨ φ.IsBox1ModalizedIn x = true) :
    let ψ := cs2ModalFixedPoint x φ
    ψ.HasAtom x = false ∧
    (⊢_CS2 (ψ ⟷ φ.subst x ψ)) ∧
    (∀ χ : BiModalForm α, (⊢_CS2 (χ ⟷ φ.subst x χ)) → (⊢_CS2 (χ ⟷ ψ))) := by
  dsimp only
  by_cases hb0 : φ.IsBox0ModalizedIn x = true
  · simp only [cs2ModalFixedPoint, hb0, ↓reduceIte]
    obtain ⟨hno, hfix⟩ := cs2_modal_fixed_point0 hb0
    exact ⟨hno, hfix, fun χ hχ =>
      cs2_modal_fixed_point_unique_rule (BiModalForm.isModalizedIn_of_isBox0ModalizedIn hb0) hχ hfix⟩
  · have hb1 : φ.IsBox1ModalizedIn x = true := hmod.resolve_left hb0
    simp only [cs2ModalFixedPoint, hb0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hno, hfix⟩ := cs2_modal_fixed_point1 hb1
    exact ⟨hno, hfix, fun χ hχ =>
      cs2_modal_fixed_point_unique_rule (BiModalForm.isModalizedIn_of_isBox1ModalizedIn hb1) hχ hfix⟩

end CS2BimodalFixedPoints

/-! #### Finite Bimodal Kripke Semantics & Concrete 3-World Consistency/Sharpness Model -/

/-- A finite bimodal Kripke frame for `CS₂`:
* `(W, R0)` and `(W, R1)` are finite irreflexive transitive frames;
* `R1 ⊆ R0` (contravariantly validating `□₀p ⟶ □₁p`);
* every `R1`-accessible world `u` has an `R0`-successor `v` (validating `□₁(∼□₀⊥)`). -/
structure FiniteCS2Frame.{u} where
  W : Type u
  [fintype : Fintype W]
  R0 : W → W → Prop
  R1 : W → W → Prop
  irrefl0 : ∀ w, ¬ R0 w w
  trans0 : ∀ u v w, R0 u v → R0 v w → R0 u w
  irrefl1 : ∀ w, ¬ R1 w w
  trans1 : ∀ u v w, R1 u v → R1 v w → R1 u w
  sub_rel : ∀ u v, R1 u v → R0 u v
  con0_rel : ∀ w u, R1 w u → ∃ v, R0 u v

attribute [instance] FiniteCS2Frame.fintype

/-- Finite bimodal `CS₂` Kripke model. -/
structure FiniteCS2Model.{u, v} (α : Type u) where
  frame : FiniteCS2Frame.{v}
  val : frame.W → α → Prop

/-- Bimodal Kripke forcing relation `M, w ⊨ φ`. -/
def cs2Forces {α : Type*} (M : FiniteCS2Model α) : M.frame.W → BiModalForm α → Prop
  | w, .atom a => M.val w a
  | _, .bot => False
  | w, .imp p q => cs2Forces M w p → cs2Forces M w q
  | w, .box0 p => ∀ v, M.frame.R0 w v → cs2Forces M v p
  | w, .box1 p => ∀ v, M.frame.R1 w v → cs2Forces M v p

theorem FiniteCS2Frame.converse_wf0 (F : FiniteCS2Frame) : WellFounded (flip F.R0) :=
  ({ W := F.W, R := F.R0, irrefl := F.irrefl0, trans := F.trans0 :
    SOA.Logic.ProvabilityLogic.FiniteGLFrame }).converse_wf

theorem FiniteCS2Frame.converse_wf1 (F : FiniteCS2Frame) : WellFounded (flip F.R1) :=
  ({ W := F.W, R := F.R1, irrefl := F.irrefl1, trans := F.trans1 :
    SOA.Logic.ProvabilityLogic.FiniteGLFrame }).converse_wf

/-- **Soundness of `CS₂`** with respect to all `FiniteCS2Frame` models. -/
theorem cs2_sound {α : Type*} {φ : BiModalForm α} (h : ⊢_CS2 φ) :
    ∀ (M : FiniteCS2Model α) (w : M.frame.W), cs2Forces M w φ := by
  induction h with
  | ax_k_imp _ _ => intro M w hp _; exact hp
  | ax_s_imp _ _ _ => intro M w hpqr hpq hp; exact hpqr hp (hpq hp)
  | ax_dne _ => intro M w hnn; exact Classical.byContradiction fun hp => hnn hp
  | ax_K0 _ _ => intro M w hpq hp v hwv; exact hpq v hwv (hp v hwv)
  | ax_L0 p =>
    intro M w hbox v hwv
    refine M.frame.converse_wf0.induction
      (C := fun v => M.frame.R0 w v → cs2Forces M v p) v ?_ hwv
    intro u ih hwu
    exact hbox u hwu fun z huz => ih z huz (M.frame.trans0 w u z hwu huz)
  | ax_K1 _ _ => intro M w hpq hp v hwv; exact hpq v hwv (hp v hwv)
  | ax_L1 p =>
    intro M w hbox v hwv
    refine M.frame.converse_wf1.induction
      (C := fun v => M.frame.R1 w v → cs2Forces M v p) v ?_ hwv
    intro u ih hwu
    exact hbox u hwu fun z huz => ih z huz (M.frame.trans1 w u z hwu huz)
  | ax_sub _ => intro M w h0 v hr1; exact h0 v (M.frame.sub_rel w v hr1)
  | ax_con0 =>
    intro M w u hr1 hbox0
    obtain ⟨v, hrv⟩ := M.frame.con0_rel w u hr1
    exact hbox0 v hrv
  | mp _ _ ih1 ih2 => intro M w; exact ih1 M w (ih2 M w)
  | nec0 _ ih => intro M w v _; exact ih M v
  | nec1 _ ih => intro M w v _; exact ih M v

/-- **Canonical 3-World `CS₂` Frame (`threeWorldCS2Frame` on `Fin 3`):**
* `R0` is the strict order `<` on `Fin 3` (`{(0, 1), (0, 2), (1, 2)}`);
* `R1` is the single edge `{(0, 1)}`.
Every `R1`-successor of `0` is `1`, which still sees `2` via `R0` (`1 ⊨ ∼□₀⊥`), while `1` and
`2` have no `R1`-successors (validating `□₁(∼□₀⊥)` everywhere) and `0` sees `1` under both `R1`
and `R0` (refuting both `□₁⊥` and `□₀⊥` at root `0`). -/
abbrev threeWorldCS2Frame : FiniteCS2Frame.{0} where
  W := Fin 3
  R0 i j := i.val < j.val
  R1 i j := i.val = 0 ∧ j.val = 1
  irrefl0 w hw := Nat.lt_irrefl w.val hw
  trans0 _ _ _ h1 h2 := Nat.lt_trans h1 h2
  irrefl1 w hw := by omega
  trans1 _ _ _ h1 h2 := by omega
  sub_rel _ _ h := by omega
  con0_rel _ u hu := ⟨(2 : Fin 3), by have := hu.2; simp [this]⟩

section CS2Sharpness

variable {α : Type*}

/-- **`CS₂` is consistent:** `⊥` is not derivable in `CS₂`. -/
theorem cs2_consistent : ¬ (⊢_CS2 (.bot : BiModalForm α)) := fun h =>
  cs2_sound h ⟨threeWorldCS2Frame, fun _ _ => False⟩ (0 : Fin 3)

/-- `□₁⊥` is not derivable in `CS₂` (the strong system `S₁` can be consistent). -/
theorem cs2_not_derivable_box1_bot : ¬ (⊢_CS2 (□₁ (.bot : BiModalForm α))) := fun h =>
  cs2_sound h ⟨threeWorldCS2Frame, fun _ _ => False⟩ (0 : Fin 3) (1 : Fin 3) ⟨rfl, rfl⟩

/-- `□₀⊥` is not derivable in `CS₂` (the weak system `S₀` can be consistent). -/
theorem cs2_not_derivable_box0_bot : ¬ (⊢_CS2 (□₀ (.bot : BiModalForm α))) := fun h =>
  cs2_sound h ⟨threeWorldCS2Frame, fun _ _ => False⟩ (0 : Fin 3) (1 : Fin 3) Nat.zero_lt_one

/-- Unboxed weak consistency `∼□₀⊥` is not unconditionally derivable in `CS₂` (at world `2` of
`threeWorldCS2Frame`, `□₀⊥` holds while all axioms of `CS₂` remain valid). -/
theorem cs2_not_derivable_con0_unboxed : ¬ (⊢_CS2 (∼(□₀ (.bot : BiModalForm α)))) := by
  intro h
  have hs := cs2_sound h ⟨threeWorldCS2Frame, fun _ _ => False⟩ (2 : Fin 3)
  exact hs (fun v hv => by
    change (2 : Fin 3).val < v.val at hv
    omega)

/-- Gödel's Second Incompleteness for the strong theory `S₁` in `CS₂`: `□₁(∼□₁⊥)` is not
derivable (`S₁` proves `Con(S₀)`, not `Con(S₁)`). -/
theorem cs2_not_derivable_box1_con1 : ¬ (⊢_CS2 (□₁ (∼(□₁ (.bot : BiModalForm α))))) := by
  intro h
  have hs := cs2_sound h ⟨threeWorldCS2Frame, fun _ _ => False⟩ (0 : Fin 3) (1 : Fin 3) ⟨rfl, rfl⟩
  exact hs (fun v hv => by
    change (1 : Fin 3).val = 0 ∧ v.val = 1 at hv
    omega)

/-- **Refutation of Unsound Negative Introspection (`cs2_not_derivable_neg_introspect`):**
`∼□₀p ⟶ □₁(∼□₀p)` is *not* derivable in `CS₂` (reflecting the arithmetic fact that `∼Prov_{IΣ₁}`
is `Π₁`, not `Σ₁`), witnessed on `threeWorldCS2Frame` by setting atom `0` true only at world `2`. -/
theorem cs2_not_derivable_neg_introspect :
    ¬ (⊢_CS2 (∼(□₀ (.atom 0 : BiModalForm ℕ)) ⟶ □₁ (∼(□₀ (.atom 0))))) := by
  intro h
  let M : FiniteCS2Model ℕ := ⟨threeWorldCS2Frame, fun w a => a = 0 ∧ w = (2 : Fin 3)⟩
  have hs := cs2_sound h M (0 : Fin 3)
  have hn0 : cs2Forces M (0 : Fin 3) (∼(□₀ (.atom 0))) := fun hall => by
    have h1 := hall (1 : Fin 3) (by decide)
    simp [cs2Forces, M] at h1
  have hb1 := hs hn0 (1 : Fin 3) ⟨rfl, rfl⟩
  exact hb1 fun v hv => by
    change (1 : Fin 3).val < v.val at hv
    have hv2 : v = (2 : Fin 3) := by
      ext
      change v.val = 2
      omega
    subst hv2
    exact ⟨rfl, rfl⟩

end CS2Sharpness

/-! #### Stratified `CDEBot` Escape in `CS₂` (General Theorems & Closed Fixed-Point Realization) -/

section StratifiedCDEBot

variable {α : Type*}

/-- Uniform `StratifiedCDEBot` Branch-1 template (`C`): searches in the weak system `□₀` (`IΣ₁`)
for a proof that the opponent plays `C`. -/
def stratifiedActC (oppC _oppD : BiModalForm α) : BiModalForm α := □₀ oppC

/-- Uniform `StratifiedCDEBot` Branch-2 template (`D`): checks that `□₀` did *not* prove
`opp = C`, and searches in the strong system `□₁` (`PA`) for a proof that `opp = D`. -/
def stratifiedActD (oppC oppD : BiModalForm α) : BiModalForm α := ∼(□₀ oppC) ⋀ □₁ oppD

/-- `StratifiedCDEBot`'s `C` and `D` branches are provably mutually exclusive for every opponent. -/
theorem cs2_stratified_actions_exclusive (oppC oppD : BiModalForm α) :
    ⊢_CS2 ∼(stratifiedActC oppC oppD ⋀ stratifiedActD oppC oppD) := by
  dsimp only [stratifiedActC, stratifiedActD]
  cs2_taut

/-- **Matchup 1 (`cs2_stratified_vs_dupoc`):**
Against `DUPOC` (`dupocC ⟷ □₁ cdeC`), `StratifiedCDEBot` (`cdeC ⟷ □₀ dupocC`) achieves mutual
cooperation `(C, C)` unconditionally in `CS₂`: `□₀ cdeC ⟶ □₁ cdeC ⟶ dupocC` is necessitated
inside `□₀`, triggering `□₀`-Löb without any consistency hypothesis. -/
theorem cs2_stratified_vs_dupoc {cdeC dupocC : BiModalForm α}
    (hcde : ⊢_CS2 (cdeC ⟷ □₀ dupocC))
    (hdup : ⊢_CS2 (dupocC ⟷ □₁ cdeC)) :
    ⊢_CS2 ((cdeC ⋀ dupocC) ⋀ (□₀ cdeC ⋀ □₁ dupocC)) := by
  have h1 : ⊢_CS2 (□₀ cdeC ⟶ dupocC) := cs2_comp (.ax_sub cdeC) (cs2_iff_mpr hdup)
  have h2 : ⊢_CS2 (□₀ cdeC ⟶ □₀ dupocC) := cs2_comp (cs2_four0 cdeC) (cs2_box0_mono h1)
  have h3 : ⊢_CS2 (□₀ cdeC ⟶ cdeC) := cs2_comp h2 (cs2_iff_mpr hcde)
  have hc : ⊢_CS2 cdeC := cs2_lob0 h3
  have hd : ⊢_CS2 dupocC := .mp (cs2_iff_mpr hdup) (.nec1 hc)
  exact cs2_conj_intro (cs2_conj_intro hc hd) (cs2_conj_intro (.nec0 hc) (.nec1 hd))

/-- Key stratification lemma: whenever `⊢_CS2 ∼ce`, `CS₂` proves `∼□₀⊥ ⟶ ∼□₀ ce` and therefore
(via `ax_con0 : ⊢_CS2 □₁(∼□₀⊥)`) unconditionally proves **`□₁(∼□₀ ce)`**! -/
theorem cs2_stratified_not_box0_of_neg {ce : BiModalForm α} (hnoC : ⊢_CS2 (∼ce)) :
    (⊢_CS2 (∼(□₀ .bot) ⟶ ∼(□₀ ce))) ∧ (⊢_CS2 (□₁(∼(□₀ ce)))) := by
  have h1 : ⊢_CS2 (□₀ ce ⟶ □₀ .bot) := cs2_box0_mono hnoC
  have hcon : ⊢_CS2 (∼(□₀ .bot) ⟶ ∼(□₀ ce)) := .mp (by cs2_taut) h1
  exact ⟨hcon, .mp (cs2_box1_mono hcon) .ax_con0⟩

/-- **Matchup 2 (`cs2_stratified_vs_eupod`):**
Against `EUPOD` (`⊢_CS2 ∼eupodC`, `eupodD ⟷ □₁ cdeD`), `StratifiedCDEBot`
(`cdeC ⟷ □₀ eupodC`, `cdeD ⟷ (∼□₀ eupodC ⋀ □₁ eupodD)`) escapes the single-modal stall:
1. `⊢_CS2 (eupodD ⋀ □₁ eupodD)`: `EUPOD` unconditionally outputs `D` (and `S₁` proves it);
2. `⊢_CS2 (□₁ (∼cdeC ⋀ cdeD))`: `S₁` unconditionally proves `StratifiedCDEBot` outputs `D`;
3. `⊢_CS2 (∼□₀⊥ ⟶ (∼cdeC ⋀ cdeD ⋀ eupodD))`: in every model where the weak subsystem `S₀` is
   consistent, both players output `(D, D)`. -/
theorem cs2_stratified_vs_eupod {cdeC cdeD eupodC eupodD : BiModalForm α}
    (hnoC : ⊢_CS2 (∼eupodC))
    (hcdeC : ⊢_CS2 (cdeC ⟷ □₀ eupodC))
    (hcdeD : ⊢_CS2 (cdeD ⟷ (∼(□₀ eupodC) ⋀ □₁ eupodD)))
    (heupD : ⊢_CS2 (eupodD ⟷ □₁ cdeD)) :
    (⊢_CS2 (eupodD ⋀ □₁ eupodD)) ∧
    (⊢_CS2 (□₁ (∼cdeC ⋀ cdeD))) ∧
    (⊢_CS2 (∼(□₀ .bot) ⟶ (∼cdeC ⋀ cdeD ⋀ eupodD))) := by
  obtain ⟨hcon_nb0, hbox1_nb0⟩ := cs2_stratified_not_box0_of_neg hnoC
  have hcon_ncdeC : ⊢_CS2 (∼(□₀ .bot) ⟶ ∼cdeC) :=
    .mp (.mp (by cs2_taut : ⊢_CS2 ((∼(□₀ .bot) ⟶ ∼(□₀ eupodC)) ⟶ (cdeC ⟷ □₀ eupodC) ⟶
      (∼(□₀ .bot) ⟶ ∼cdeC))) hcon_nb0) hcdeC
  have hbox1_ncdeC : ⊢_CS2 (□₁ (∼cdeC)) := .mp (cs2_box1_mono hcon_ncdeC) .ax_con0
  -- Inside `□₁`, combine `□₁(∼□₀ eupodC)` with `□₁ eupodD ⟶ □₁□₁ eupodD` to trigger `□₁`-Löb!
  have h_b1ed_conj : ⊢_CS2 (□₁ eupodD ⟶ (□₁(∼(□₀ eupodC)) ⋀ □₁(□₁ eupodD))) :=
    .mp (.mp (by cs2_taut : ⊢_CS2 (□₁(∼(□₀ eupodC)) ⟶ (□₁ eupodD ⟶ □₁(□₁ eupodD)) ⟶
      (□₁ eupodD ⟶ (□₁(∼(□₀ eupodC)) ⋀ □₁(□₁ eupodD))))) hbox1_nb0) (cs2_four1 eupodD)
  have h_b1ed_b1cd : ⊢_CS2 (□₁ eupodD ⟶ □₁ cdeD) :=
    cs2_comp (cs2_comp h_b1ed_conj (cs2_box1_conj _ _)) (cs2_box1_mono (cs2_iff_mpr hcdeD))
  have h_lob_step : ⊢_CS2 (□₁ eupodD ⟶ eupodD) := cs2_comp h_b1ed_b1cd (cs2_iff_mpr heupD)
  have hed : ⊢_CS2 eupodD := cs2_lob1 h_lob_step
  have hbox1_ed : ⊢_CS2 (□₁ eupodD) := .nec1 hed
  have hbox1_cd : ⊢_CS2 (□₁ cdeD) := .mp (cs2_iff_mp heupD) hed
  have hbox1_both : ⊢_CS2 (□₁ (∼cdeC ⋀ cdeD)) :=
    .mp (cs2_box1_conj (∼cdeC) cdeD) (cs2_conj_intro hbox1_ncdeC hbox1_cd)
  have h_con_full : ⊢_CS2 (∼(□₀ .bot) ⟶ (∼cdeC ⋀ cdeD ⋀ eupodD)) := by
    have ht : ⊢_CS2 ((∼(□₀ .bot) ⟶ ∼cdeC) ⟶ (∼(□₀ .bot) ⟶ ∼(□₀ eupodC)) ⟶
        (cdeD ⟷ (∼(□₀ eupodC) ⋀ □₁ eupodD)) ⟶ □₁ eupodD ⟶ eupodD ⟶
        (∼(□₀ .bot) ⟶ (∼cdeC ⋀ cdeD ⋀ eupodD))) := by cs2_taut
    exact .mp (.mp (.mp (.mp (.mp ht hcon_ncdeC) hcon_nb0) hcdeD) hbox1_ed) hed
  exact ⟨cs2_conj_intro hed hbox1_ed, hbox1_both, h_con_full⟩

/-- **Matchup 3 (`cs2_stratified_self_play`):**
In self-play (`cdeSelfC ⟷ □₀ cdeSelfC`), `StratifiedCDEBot` achieves mutual cooperation `(C, C)`
unconditionally via `□₀`-Löb. -/
theorem cs2_stratified_self_play {cdeSelfC : BiModalForm α}
    (hself : ⊢_CS2 (cdeSelfC ⟷ □₀ cdeSelfC)) :
    ⊢_CS2 (cdeSelfC ⋀ □₀ cdeSelfC) := by
  have hc : ⊢_CS2 cdeSelfC := cs2_lob0 (cs2_iff_mpr hself)
  exact cs2_conj_intro hc (.nec0 hc)

/-- Polymorphic embedding of atom-free `Unit`-indexed bimodal formulas into `BiModalForm α`. -/
def elimUnit {α : Type*} : BiModalForm Unit → BiModalForm α
  | .atom () => .bot
  | .bot => .bot
  | .imp p q => .imp (elimUnit p) (elimUnit q)
  | .box0 p => .box0 (elimUnit p)
  | .box1 p => .box1 (elimUnit p)

theorem cs2_elimUnit {α : Type*} {φ : BiModalForm Unit} (h : ⊢_CS2 φ) :
    ⊢_CS2 (elimUnit (α := α) φ) := by
  induction h with
  | ax_k_imp _ _ => exact .ax_k_imp _ _
  | ax_s_imp _ _ _ => exact .ax_s_imp _ _ _
  | ax_dne _ => exact .ax_dne _
  | ax_K0 _ _ => exact .ax_K0 _ _
  | ax_L0 _ => exact .ax_L0 _
  | ax_K1 _ _ => exact .ax_K1 _ _
  | ax_L1 _ => exact .ax_L1 _
  | ax_sub _ => exact .ax_sub _
  | ax_con0 => exact .ax_con0
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec0 _ ih => exact .nec0 ih
  | nec1 _ ih => exact .nec1 ih

/-- **Canonical Sambin Fixed Point for `StratifiedCDEBot` vs `DUPOC` (`canonicalCDEvsDupocC`):**
computed by `cs2ModalFixedPoint0` on `□₀(□₁ x)` (rather than trivial `(⊤, ⊥)`!). -/
def canonicalCDEvsDupocC {α : Type*} : BiModalForm α :=
  elimUnit (cs2ModalFixedPoint0 () (□₀ (□₁ (.atom ()))))

/-- Canonical `DUPOC` cooperation sentence `□₁ canonicalCDEvsDupocC`. -/
def canonicalDupocC {α : Type*} : BiModalForm α := □₁ canonicalCDEvsDupocC

/-- Canonical `DUPOC` defection sentence `∼canonicalDupocC`. -/
def canonicalDupocD {α : Type*} : BiModalForm α := ∼canonicalDupocC

/-- Canonical `StratifiedCDEBot` Branch-2 sentence against `DUPOC`. -/
def canonicalCDEvsDupocD {α : Type*} : BiModalForm α :=
  stratifiedActD canonicalDupocC canonicalDupocD

/-- Canonical `EUPOD` cooperation sentence (never plays `C`). -/
def canonicalEupodC {α : Type*} : BiModalForm α := .bot

/-- Canonical `StratifiedCDEBot` Branch-1 sentence against `EUPOD` (`□₀ canonicalEupodC`). -/
def canonicalCDEvsEupodC {α : Type*} : BiModalForm α :=
  stratifiedActC canonicalEupodC .bot

/-- **Canonical Sambin Fixed Point for `StratifiedCDEBot` vs `EUPOD` (`canonicalCDEvsEupodD`):**
computed mechanically by `cs2ModalFixedPoint1` on `∼(□₀ canonicalEupodC) ⋀ □₁(□₁ x)`, with zero
use of `ax_con0` in the fixed-point construction itself! -/
def canonicalCDEvsEupodD {α : Type*} : BiModalForm α :=
  elimUnit (cs2ModalFixedPoint1 () (∼(□₀ (.bot : BiModalForm Unit)) ⋀ □₁ (□₁ (.atom ()))))

/-- Canonical `EUPOD` defection sentence `□₁ canonicalCDEvsEupodD`. -/
def canonicalEupodD {α : Type*} : BiModalForm α := □₁ canonicalCDEvsEupodD

/-- **Canonical Sambin Fixed Point for `StratifiedCDEBot` Self-Play (`canonicalCDESelfC`):**
computed by `cs2ModalFixedPoint0` on `□₀ x`. -/
def canonicalCDESelfC {α : Type*} : BiModalForm α :=
  elimUnit (cs2ModalFixedPoint0 () (□₀ (.atom ())))

theorem cs2_canonical_m1_fixed_points :
    (⊢_CS2 ((canonicalCDEvsDupocC : BiModalForm α) ⟷
      stratifiedActC canonicalDupocC canonicalDupocD)) ∧
    (⊢_CS2 ((canonicalCDEvsDupocD : BiModalForm α) ⟷
      stratifiedActD canonicalDupocC canonicalDupocD)) ∧
    (⊢_CS2 ((canonicalDupocC : BiModalForm α) ⟷ □₁ canonicalCDEvsDupocC)) := by
  have hmod : (□₀ (□₁ (.atom () : BiModalForm Unit))).IsBox0ModalizedIn () = true := rfl
  have hfix_u := (cs2_modal_fixed_point0 hmod).2
  have hfix : ⊢_CS2 ((canonicalCDEvsDupocC : BiModalForm α) ⟷ □₀ canonicalDupocC) := by
    simpa [canonicalCDEvsDupocC, canonicalDupocC, BiModalForm.subst, BiModalForm.iff,
      BiModalForm.conj, BiModalForm.neg, elimUnit] using cs2_elimUnit (α := α) hfix_u
  exact ⟨hfix, cs2_iff_refl _, cs2_iff_refl _⟩

theorem cs2_canonical_m2_fixed_points :
    (⊢_CS2 (∼(canonicalEupodC : BiModalForm α))) ∧
    (⊢_CS2 ((canonicalCDEvsEupodC : BiModalForm α) ⟷
      stratifiedActC canonicalEupodC canonicalEupodD)) ∧
    (⊢_CS2 ((canonicalCDEvsEupodD : BiModalForm α) ⟷
      stratifiedActD canonicalEupodC canonicalEupodD)) ∧
    (⊢_CS2 ((canonicalEupodD : BiModalForm α) ⟷ □₁ canonicalCDEvsEupodD)) := by
  have hmod : (∼(□₀ (.bot : BiModalForm Unit)) ⋀ □₁ (□₁ (.atom ()))).IsBox1ModalizedIn () = true :=
    rfl
  have hfix_u := (cs2_modal_fixed_point1 hmod).2
  have hfix : ⊢_CS2 ((canonicalCDEvsEupodD : BiModalForm α) ⟷
      stratifiedActD canonicalEupodC canonicalEupodD) := by
    simpa [canonicalCDEvsEupodD, canonicalEupodC, canonicalEupodD, stratifiedActD,
      BiModalForm.subst, BiModalForm.iff, BiModalForm.conj, BiModalForm.neg, elimUnit] using
      cs2_elimUnit (α := α) hfix_u
  exact ⟨by dsimp only [canonicalEupodC]; cs2_taut, cs2_iff_refl _, hfix, cs2_iff_refl _⟩

theorem cs2_canonical_self_fixed_point :
    ⊢_CS2 ((canonicalCDESelfC : BiModalForm α) ⟷ stratifiedActC canonicalCDESelfC .bot) := by
  have hmod : (□₀ (.atom () : BiModalForm Unit)).IsBox0ModalizedIn () = true := rfl
  have hfix_u := (cs2_modal_fixed_point0 hmod).2
  simpa [canonicalCDESelfC, stratifiedActC, BiModalForm.subst, BiModalForm.iff,
    BiModalForm.conj, BiModalForm.neg, elimUnit] using cs2_elimUnit (α := α) hfix_u

/-- **Master Bimodal Escape & Non-Vacuity Theorem (`cs2_stratified_cdeBot_escape`):**
Realizes all three matchups (`DUPOC`, `EUPOD`, and self-play) using the genuine de Jongh–Sambin
fixed points `canonicalCDEvsDupocC`, `canonicalCDEvsEupodD`, `canonicalEupodD`, and
`canonicalCDESelfC`, derives all cooperation outcomes in `CS₂`, and verifies that at the
consistent root world `0 : Fin 3` of `threeWorldCS2Frame`, `∼□₁⊥`, `∼□₀⊥`, `(C, C)` with `DUPOC`,
`(D, D)` with `EUPOD`, and `(C, C)` in self-play **all hold simultaneously**. -/
theorem cs2_stratified_cdeBot_escape :
    ∃ (cdeC₁ cdeD₁ dupocC₁ dupocD₁ cdeC₂ cdeD₂ eupodC₂ eupodD₂ cdeSelfC : BiModalForm α),
      -- Matchup 1 fixed-point equations (`StratifiedCDEBot` vs `DUPOC`)
      (⊢_CS2 (cdeC₁ ⟷ stratifiedActC dupocC₁ dupocD₁)) ∧
      (⊢_CS2 (cdeD₁ ⟷ stratifiedActD dupocC₁ dupocD₁)) ∧
      (⊢_CS2 (dupocC₁ ⟷ □₁ cdeC₁)) ∧
      -- Matchup 2 fixed-point equations (`StratifiedCDEBot` vs `EUPOD`)
      (⊢_CS2 (∼eupodC₂)) ∧
      (⊢_CS2 (cdeC₂ ⟷ stratifiedActC eupodC₂ eupodD₂)) ∧
      (⊢_CS2 (cdeD₂ ⟷ stratifiedActD eupodC₂ eupodD₂)) ∧
      (⊢_CS2 (eupodD₂ ⟷ □₁ cdeD₂)) ∧
      -- Matchup 3 fixed-point equation (`StratifiedCDEBot` self-play)
      (⊢_CS2 (cdeSelfC ⟷ stratifiedActC cdeSelfC .bot)) ∧
      -- Derived `CS₂` outcomes
      (⊢_CS2 (cdeC₁ ⋀ dupocC₁)) ∧
      (⊢_CS2 (eupodD₂ ⋀ □₁ (∼cdeC₂ ⋀ cdeD₂))) ∧
      (⊢_CS2 (∼(□₀ .bot) ⟶ (∼cdeC₂ ⋀ cdeD₂ ⋀ eupodD₂))) ∧
      (⊢_CS2 cdeSelfC) ∧
      -- Simultaneous semantic satisfaction at consistent root world `0` of `threeWorldCS2Frame`
      (∀ V : Fin 3 → α → Prop,
        let M : FiniteCS2Model α := ⟨threeWorldCS2Frame, V⟩
        cs2Forces M (0 : Fin 3) (∼(□₁ .bot)) ∧
        cs2Forces M (0 : Fin 3) (∼(□₀ .bot)) ∧
        cs2Forces M (0 : Fin 3) (cdeC₁ ⋀ dupocC₁) ∧
        cs2Forces M (0 : Fin 3) (∼cdeC₂ ⋀ cdeD₂ ⋀ eupodD₂) ∧
        cs2Forces M (0 : Fin 3) cdeSelfC) := by
  obtain ⟨hm1_c, hm1_d, hm1_dup⟩ := cs2_canonical_m1_fixed_points (α := α)
  obtain ⟨hm2_noC, hm2_c, hm2_d, hm2_eup⟩ := cs2_canonical_m2_fixed_points (α := α)
  have hself := cs2_canonical_self_fixed_point (α := α)
  have hout_m1 : ⊢_CS2 (canonicalCDEvsDupocC ⋀ canonicalDupocC) :=
    .mp (by cs2_taut) (cs2_stratified_vs_dupoc hm1_c hm1_dup)
  obtain ⟨hout_ed, hout_b1, hout_con⟩ :=
    cs2_stratified_vs_eupod hm2_noC hm2_c hm2_d hm2_eup
  have hout_m2_b1 : ⊢_CS2 (canonicalEupodD ⋀ □₁ (∼canonicalCDEvsEupodC ⋀ canonicalCDEvsEupodD)) :=
    cs2_conj_intro (.mp (by cs2_taut) hout_ed) hout_b1
  have hout_self : ⊢_CS2 (canonicalCDESelfC : BiModalForm α) :=
    .mp (by cs2_taut) (cs2_stratified_self_play hself)
  refine ⟨canonicalCDEvsDupocC, canonicalCDEvsDupocD, canonicalDupocC, canonicalDupocD,
    canonicalCDEvsEupodC, canonicalCDEvsEupodD, canonicalEupodC, canonicalEupodD, canonicalCDESelfC,
    hm1_c, hm1_d, hm1_dup, hm2_noC, hm2_c, hm2_d, hm2_eup, hself,
    hout_m1, hout_m2_b1, hout_con, hout_self, ?_⟩
  intro V M
  have hn1 : cs2Forces M (0 : Fin 3) (∼(□₁ .bot)) := fun h => h (1 : Fin 3) ⟨rfl, rfl⟩
  have hn0 : cs2Forces M (0 : Fin 3) (∼(□₀ .bot)) := fun h => h (1 : Fin 3) Nat.zero_lt_one
  exact ⟨hn1, hn0, cs2_sound hout_m1 M (0 : Fin 3), cs2_sound hout_con M (0 : Fin 3) hn0,
    cs2_sound hout_self M (0 : Fin 3)⟩

/-- General bimodal Kripke model (without `ax_con0`'s `con0_rel` condition), used to prove that
the constructed canonical fixed points genuinely depend on `ax_con0` and are **not** `(⊤, ⊥)`! -/
structure GenBiModalModel.{u, v} (α : Type u) where
  W : Type v
  R0 : W → W → Prop
  R1 : W → W → Prop
  val : W → α → Prop

def genBiForces {α : Type*} (M : GenBiModalModel α) : M.W → BiModalForm α → Prop
  | w, .atom a => M.val w a
  | _, .bot => False
  | w, .imp p q => genBiForces M w p → genBiForces M w q
  | w, .box0 p => ∀ v, M.R0 w v → genBiForces M v p
  | w, .box1 p => ∀ v, M.R1 w v → genBiForces M v p

/-- Unstratified 3-world bimodal model (`R0 = R1 = (<)` on `Fin 3`), validating `GL(□₀)`,
`GL(□₁)`, and `ax_sub : □₀p ⟶ □₁p`, while dropping **only** `ax_con0 : □₁(∼□₀⊥)`. -/
abbrev unstratifiedThreeChain (V : Fin 3 → α → Prop) : GenBiModalModel α where
  W := Fin 3
  R0 i j := i.val < j.val
  R1 i j := i.val < j.val
  val := V

private theorem unstratified_iff_of_gl_fix
    (V : Fin 3 → α → Prop)
    (θ : SOA.Logic.ProvabilityLogic.ModalForm (Box0Atom Unit ()))
    (hgl : SOA.Logic.ProvabilityLogic.GLDerivable
      (SOA.Logic.ProvabilityLogic.ModalForm.iff θ
        ((toModal1 () (∼(□₀ (.bot : BiModalForm Unit)) ⋀ □₁ (□₁ (.atom ())))).subst
          (Sum.inl ()) θ))) :
    ∀ w : Fin 3,
      genBiForces (unstratifiedThreeChain V) w (elimUnit (fromModal1 θ)) ↔
      (¬ genBiForces (unstratifiedThreeChain V) w (□₀ .bot) ∧
       genBiForces (unstratifiedThreeChain V) w (□₁ (□₁ (elimUnit (fromModal1 θ))))) := by
  let F3 : SOA.Logic.ProvabilityLogic.FiniteGLFrame.{0} :=
    { W := Fin 3
      R := fun i j => i.val < j.val
      irrefl := fun w hw => Nat.lt_irrefl w.val hw
      trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2 }
  let M_gl : SOA.Logic.ProvabilityLogic.FiniteGLModel (Box0Atom Unit ()) :=
    { frame := F3
      val := fun w s =>
        match s with
        | Sum.inl () => False
        | Sum.inr ⟨u, _⟩ => genBiForces (unstratifiedThreeChain V) w (elimUnit (.box0 u)) }
  have hiso : ∀ (ξ : SOA.Logic.ProvabilityLogic.ModalForm (Box0Atom Unit ())) (w : Fin 3),
      SOA.Logic.ProvabilityLogic.forces M_gl w ξ ↔
        genBiForces (unstratifiedThreeChain V) w (elimUnit (fromModal1 ξ)) := by
    intro ξ
    induction ξ with
    | atom s =>
      intro w
      rcases s with ⟨⟩ | ⟨u, _⟩ <;> rfl
    | bot => intro _; rfl
    | imp p q ihp ihq =>
      intro w
      simp only [SOA.Logic.ProvabilityLogic.forces, fromModal1, elimUnit, genBiForces, ihp w, ihq w]
    | box p ih =>
      intro w
      exact forall_congr' fun v => imp_congr_right fun _ => ih v
  let φ_m2 : BiModalForm Unit := ∼(□₀ (.bot : BiModalForm Unit)) ⋀ □₁ (□₁ (.atom ()))
  have hno0 : φ_m2.NoBox0With () = true := rfl
  intro w
  have hs := SOA.Logic.ProvabilityLogic.gl_sound hgl M_gl w
  dsimp only [SOA.Logic.ProvabilityLogic.ModalForm.iff,
    SOA.Logic.ProvabilityLogic.ModalForm.conj,
    SOA.Logic.ProvabilityLogic.ModalForm.neg,
    SOA.Logic.ProvabilityLogic.forces] at hs
  have hlhs := hiso θ w
  have hrhs := hiso ((toModal1 () φ_m2).subst (Sum.inl ()) θ) w
  rw [fromModal1_subst_toModal1 hno0 θ] at hrhs
  have hforces_iff : SOA.Logic.ProvabilityLogic.forces M_gl w θ ↔
      SOA.Logic.ProvabilityLogic.forces M_gl w ((toModal1 () φ_m2).subst (Sum.inl ()) θ) :=
    ⟨fun h => Classical.byContradiction fun hn => hs (fun h1 _ => hn (h1 h)),
     fun h => Classical.byContradiction fun hn => hs (fun _ h2 => hn (h2 h))⟩
  have hbi_iff : genBiForces (unstratifiedThreeChain V) w (elimUnit (fromModal1 θ)) ↔
      genBiForces (unstratifiedThreeChain V) w (elimUnit (φ_m2.subst () (fromModal1 θ))) :=
    hlhs.symm.trans (hforces_iff.trans hrhs)
  have hrhs_eval : genBiForces (unstratifiedThreeChain V) w
      (elimUnit (φ_m2.subst () (fromModal1 θ))) ↔
      (¬ genBiForces (unstratifiedThreeChain V) w (□₀ .bot) ∧
       genBiForces (unstratifiedThreeChain V) w (□₁ (□₁ (elimUnit (fromModal1 θ))))) := by
    simp only [φ_m2, BiModalForm.conj, BiModalForm.neg, BiModalForm.subst, ↓reduceIte,
      elimUnit, genBiForces]
    tauto
  exact hbi_iff.trans hrhs_eval

/-- **Semantic Non-Triviality of the Canonical Sambin Fixed Points
(`canonical_stratified_fixedPoints_nontrivial`):**
The *exact same* Sambin fixed-point sentences `canonicalCDEvsEupodC`, `canonicalCDEvsEupodD`, and
`canonicalEupodD` used in `cs2_stratified_cdeBot_escape`:
1. **Stall to `(E, E)` without `ax_con0`:** at the consistent root world `0 : Fin 3` of
   `unstratifiedThreeChain` (`R₀ = R₁ = (<)`), `∼□₁⊥` and `∼□₀⊥` both hold, yet
   `canonicalCDEvsEupodC`, `canonicalCDEvsEupodD`, and `canonicalEupodD` are **all false**
   (proving in particular that neither `canonicalCDEvsEupodD` nor `canonicalEupodD` is `⊤`, and
   neither is derivable in `GL(□₀) + GL(□₁) + ax_sub` without `ax_con0`!);
2. **Escape to `(D, D)` with `ax_con0`:** on `threeWorldCS2Frame` (`R₀ = (<)`, `R₁ = {(0, 1)}`),
   at root world `0 : Fin 3`, `∼canonicalCDEvsEupodC`, `canonicalCDEvsEupodD`, and
   `canonicalEupodD` all hold! -/
theorem canonical_stratified_fixedPoints_nontrivial (V : Fin 3 → α → Prop) :
    let U := unstratifiedThreeChain V
    let S : FiniteCS2Model α := ⟨threeWorldCS2Frame, V⟩
    (genBiForces U (0 : Fin 3) (∼(□₁ .bot)) ∧
     genBiForces U (0 : Fin 3) (∼(□₀ .bot)) ∧
     ¬ genBiForces U (0 : Fin 3) canonicalCDEvsEupodC ∧
     ¬ genBiForces U (0 : Fin 3) canonicalCDEvsEupodD ∧
     ¬ genBiForces U (0 : Fin 3) canonicalEupodD) ∧
    (cs2Forces S (0 : Fin 3) (∼canonicalCDEvsEupodC ⋀ canonicalCDEvsEupodD ⋀ canonicalEupodD)) := by
  dsimp only
  have hmod : (∼(□₀ (.bot : BiModalForm Unit)) ⋀ □₁ (□₁ (.atom ()))).IsBox1ModalizedIn () = true :=
    rfl
  obtain ⟨_, hgl_fix⟩ := SOA.Logic.ProvabilityLogic.gl_modal_fixed_point (isModalizedIn_toModal1 hmod)
  have hfix_world : ∀ w : Fin 3,
      genBiForces (unstratifiedThreeChain V) w canonicalCDEvsEupodD ↔
      (¬ genBiForces (unstratifiedThreeChain V) w (□₀ .bot) ∧
       genBiForces (unstratifiedThreeChain V) w (□₁ canonicalEupodD)) :=
    unstratified_iff_of_gl_fix V _ hgl_fix
  -- Evaluate backward along `2 -> 1 -> 0` on `unstratifiedThreeChain`!
  have h2_bot0 : genBiForces (unstratifiedThreeChain V) (2 : Fin 3) (□₀ .bot) := fun v hv => by
    have hv3 := v.isLt
    change 2 < v.val at hv
    omega
  have h2_ncdeD : ¬ genBiForces (unstratifiedThreeChain V) (2 : Fin 3) canonicalCDEvsEupodD :=
    fun hd2 => ((hfix_world (2 : Fin 3)).mp hd2).1 h2_bot0
  have h1_neupD : ¬ genBiForces (unstratifiedThreeChain V) (1 : Fin 3) canonicalEupodD :=
    fun he1 => h2_ncdeD (he1 (2 : Fin 3) (Nat.lt_succ_self 1))
  have h0_neupD : ¬ genBiForces (unstratifiedThreeChain V) (0 : Fin 3) canonicalEupodD :=
    fun he0 => h2_ncdeD (he0 (2 : Fin 3) (Nat.zero_lt_succ 1))
  have h0_ncdeD : ¬ genBiForces (unstratifiedThreeChain V) (0 : Fin 3) canonicalCDEvsEupodD :=
    fun hd0 => h1_neupD (((hfix_world (0 : Fin 3)).mp hd0).2 (1 : Fin 3) Nat.zero_lt_one)
  have h0_nbot0 : ¬ genBiForces (unstratifiedThreeChain V) (0 : Fin 3) (□₀ .bot) :=
    fun hb0 => hb0 (1 : Fin 3) Nat.zero_lt_one
  have h0_nbot1 : ¬ genBiForces (unstratifiedThreeChain V) (0 : Fin 3) (□₁ .bot) :=
    fun hb1 => hb1 (1 : Fin 3) Nat.zero_lt_one
  -- And on `threeWorldCS2Frame`, `(D, D)` holds by `cs2_stratified_vs_eupod`!
  obtain ⟨hm2_noC, hm2_c, hm2_d, hm2_eup⟩ := cs2_canonical_m2_fixed_points (α := α)
  obtain ⟨_, _, hout_con⟩ := cs2_stratified_vs_eupod hm2_noC hm2_c hm2_d hm2_eup
  have hs_n0 : cs2Forces ⟨threeWorldCS2Frame, V⟩ (0 : Fin 3) (∼(□₀ .bot)) :=
    fun h => h (1 : Fin 3) Nat.zero_lt_one
  exact ⟨⟨h0_nbot1, h0_nbot0, h0_nbot0, h0_ncdeD, h0_neupD⟩,
    cs2_sound hout_con ⟨threeWorldCS2Frame, V⟩ (0 : Fin 3) hs_n0⟩

end StratifiedCDEBot

end BiModalCS2

end SOA.Logic.ModalAgents
