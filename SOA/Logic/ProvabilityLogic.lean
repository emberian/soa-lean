import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

set_option autoImplicit false

/-!
# Gödel–Löb Provability Logic (`GL`), Finite Kripke Completeness, and Modal Fixed Points

Formalizes the modal provability logic **GL** from first principles without external dependencies:

1. **Syntax & Hilbert Proof System (`ModalForm`, `GLDerivable`):**
   * Primitive connectives `atom`, `bot`, `imp`, `box` and derived `neg`, `top`, `conj`, `disj`,
     `iff`, `dia`, `boxPlus`.
   * Minimal Hilbert axiomatization: classical propositional basis (`K`, `S`, `DNE`), modal
     distribution `K` (`□(p ⟶ q) ⟶ □p ⟶ □q`), **Löb's axiom** `L` (`□(□p ⟶ p) ⟶ □p`),
     Modus Ponens, and Necessitation.
   * **Derived axiom `4` (`gl_four`):** proves `⊢_GL (□p ⟶ □□p)` purely inside `GL` via the
     de Jongh–Boolos derivation from Löb's axiom, without taking `4` as a primitive axiom.
   * Full classical propositional completeness (`gl_of_propTaut`) via Kalmár's proof.

2. **Finite Irreflexive Transitive Kripke Semantics, Completeness, & Decidability:**
   * `FiniteGLFrame` (finite irreflexive transitive frames, proved converse well-founded).
   * Soundness (`gl_sound`), finite-frame completeness via subformula-filtrated maximal consistent
     sets (`gl_complete_finite`), and a computable decision procedure `decideGL` with
     `decideGL_iff_derivable`.
   * Sharpness countermodels: reflection fails (`¬ ⊢_GL (□p ⟶ p)`), consistency is unprovable
     (`¬ ⊢_GL ◇⊤`), and `□⁺` cannot be dropped from object-level fixed-point uniqueness.

3. **Constructive de Jongh–Sambin Modal Fixed-Point Theorem & `FairBot` Equivalence:**
   * Computable `modalFixedPoint` eliminating top-level modalized boxes recursively, with
     `gl_modal_fixed_point` (existence, free of `x`) and `gl_modal_fixed_point_unique` (object-level
     `□⁺` uniqueness) plus `gl_modal_fixed_point_unique_rule` (admissible-rule uniqueness).
   * **`fairBot_variants_gl_equiv`:** proves that Bárász et al.'s `FairBot` (`p ⟷ □q`),
     Slepnev's `p ⟷ □(p ⟷ q)`, and Payor's `p ⟷ □(p ⟶ q)` and `p ⟷ □(□p ⟶ q)` are all
     provably equivalent in `GL`, alongside `fairBot_self_coop_gl`.

## References

* G. Boolos, *The Logic of Provability*, Cambridge University Press (1993).
* G. Sambin, *An effective fixed-point theorem in intuitionistic diagonalizable algebras*,
  Studia Logica 35 (1976), 345–361.
* M. Bárász, P. Christiano, B. Fallenstein, M. Herreshoff, P. LaVictoire, E. Yudkowsky,
  *Robust Cooperation in the Prisoner's Dilemma: Program Equilibrium via Provability Logic*,
  arXiv:1401.5577 (2014).
-/

namespace SOA.Logic.ProvabilityLogic

/-! ### 1. Modal Syntax and Derived Connectives -/

/-- Propositional modal formulas over an atom type `α`. -/
inductive ModalForm (α : Type*) where
  | atom (a : α) : ModalForm α
  | bot : ModalForm α
  | imp (p q : ModalForm α) : ModalForm α
  | box (p : ModalForm α) : ModalForm α
  deriving DecidableEq, Repr

namespace ModalForm

variable {α : Type*}

/-- Negation `∼p := p ⟶ ⊥`. -/
def neg (p : ModalForm α) : ModalForm α := imp p bot

/-- Truth `⊤ := ⊥ ⟶ ⊥`. -/
def top : ModalForm α := imp bot bot

/-- Conjunction `p ⋀ q := ∼(p ⟶ ∼q)`. -/
def conj (p q : ModalForm α) : ModalForm α := neg (imp p (neg q))

/-- Disjunction `p ⋁ q := ∼p ⟶ q`. -/
def disj (p q : ModalForm α) : ModalForm α := imp (neg p) q

/-- Biconditional `p ⟷ q := (p ⟶ q) ⋀ (q ⟶ p)`. -/
def iff (p q : ModalForm α) : ModalForm α := conj (imp p q) (imp q p)

/-- Dual diamond `◇p := ∼□∼p`. -/
def dia (p : ModalForm α) : ModalForm α := neg (box (neg p))

/-- Reflexive box `□⁺p := p ⋀ □p`. -/
def boxPlus (p : ModalForm α) : ModalForm α := conj p (box p)

/-- Every occurrence of atom `x` lies strictly inside the scope of some `box`. -/
def IsModalizedIn [DecidableEq α] (φ : ModalForm α) (x : α) : Bool :=
  match φ with
  | atom a => a != x
  | bot => true
  | imp p q => p.IsModalizedIn x && q.IsModalizedIn x
  | box _ => true

/-- Whether atom `x` occurs anywhere in the formula. -/
def HasAtom [DecidableEq α] (φ : ModalForm α) (x : α) : Bool :=
  match φ with
  | atom a => a == x
  | bot => false
  | imp p q => p.HasAtom x || q.HasAtom x
  | box p => p.HasAtom x

/-- Uniform substitution `φ.subst x ψ` replacing atom `x` with `ψ` throughout `φ`. -/
def subst [DecidableEq α] (φ : ModalForm α) (x : α) (ψ : ModalForm α) : ModalForm α :=
  match φ with
  | atom a => if a = x then ψ else atom a
  | bot => bot
  | imp p q => imp (p.subst x ψ) (q.subst x ψ)
  | box p => box (p.subst x ψ)

/-- List of atoms occurring in a formula. -/
def atoms : ModalForm α → List α
  | atom a => [a]
  | bot => []
  | imp p q => p.atoms ++ q.atoms
  | box p => p.atoms

/-- Finite set of all subformulas of a formula. -/
def subformulas [DecidableEq α] : ModalForm α → Finset (ModalForm α)
  | atom a => {atom a}
  | bot => {bot}
  | imp p q => insert (imp p q) (p.subformulas ∪ q.subformulas)
  | box p => insert (box p) p.subformulas

theorem mem_subformulas_self [DecidableEq α] (φ : ModalForm α) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

theorem subformulas_trans [DecidableEq α] {ψ φ : ModalForm α}
    (h : ψ ∈ φ.subformulas) : ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom a =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | bot =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | imp p q ihp ihq =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hp | hq
    · exact Finset.Subset.rfl
    · exact (ihp hp).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihq hq).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box p ihp =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | hp
    · exact Finset.Subset.rfl
    · exact (ihp hp).trans (Finset.subset_insert _ _)

theorem imp_left_mem_subformulas [DecidableEq α] {p q φ : ModalForm α}
    (h : imp p q ∈ φ.subformulas) : p ∈ φ.subformulas :=
  subformulas_trans h (by simp [subformulas, mem_subformulas_self])

theorem imp_right_mem_subformulas [DecidableEq α] {p q φ : ModalForm α}
    (h : imp p q ∈ φ.subformulas) : q ∈ φ.subformulas :=
  subformulas_trans h (by simp [subformulas, mem_subformulas_self])

theorem box_inner_mem_subformulas [DecidableEq α] {p φ : ModalForm α}
    (h : box p ∈ φ.subformulas) : p ∈ φ.subformulas :=
  subformulas_trans h (by simp [subformulas, mem_subformulas_self])

theorem subst_of_not_hasAtom [DecidableEq α] {x : α} {ψ φ : ModalForm α}
    (h : φ.HasAtom x = false) : φ.subst x ψ = φ := by
  induction φ with
  | atom a =>
    simp only [HasAtom, beq_eq_false_iff_ne] at h
    simp [subst, h]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [HasAtom, Bool.or_eq_false_iff] at h
    simp [subst, ihp h.1, ihq h.2]
  | box p ih =>
    simp only [HasAtom] at h
    simp [subst, ih h]

theorem hasAtom_subst_of_not_hasAtom [DecidableEq α] {x : α} {ψ φ : ModalForm α}
    (hψ : ψ.HasAtom x = false) : (φ.subst x ψ).HasAtom x = false := by
  induction φ with
  | atom a =>
    by_cases h : a = x
    · subst h; simp [subst, hψ]
    · simp [subst, HasAtom, h]
  | bot => rfl
  | imp p q ihp ihq => simp [subst, HasAtom, ihp, ihq]
  | box p ih => simp [subst, HasAtom, ih]

end ModalForm

scoped infixr:25 " ⟶ " => ModalForm.imp
scoped prefix:75 "∼" => ModalForm.neg
scoped infixr:35 " ⋀ " => ModalForm.conj
scoped infixr:30 " ⋁ " => ModalForm.disj
scoped infix:20 " ⟷ " => ModalForm.iff
scoped prefix:75 "□" => ModalForm.box
scoped prefix:75 "◇" => ModalForm.dia
scoped prefix:75 "□⁺" => ModalForm.boxPlus

/-! ### 2. Hilbert System for `GL` (Without Primitive Axiom `4`) -/

/-- Hilbert-style derivability in Gödel–Löb provability logic `GL`. Note that transitivity `4`
(`□p ⟶ □□p`) is intentionally omitted as a primitive axiom and derived from Löb's axiom in
`gl_four`. -/
inductive GLDerivable {α : Type*} : ModalForm α → Prop where
  | ax_k_imp (p q : ModalForm α) : GLDerivable (p ⟶ q ⟶ p)
  | ax_s_imp (p q r : ModalForm α) : GLDerivable ((p ⟶ q ⟶ r) ⟶ (p ⟶ q) ⟶ (p ⟶ r))
  | ax_dne (p : ModalForm α) : GLDerivable ((∼∼p) ⟶ p)
  | ax_K (p q : ModalForm α) : GLDerivable (□(p ⟶ q) ⟶ □p ⟶ □q)
  | ax_L (p : ModalForm α) : GLDerivable (□(□p ⟶ p) ⟶ □p)
  | mp {p q : ModalForm α} : GLDerivable (p ⟶ q) → GLDerivable p → GLDerivable q
  | nec {p : ModalForm α} : GLDerivable p → GLDerivable (□p)

scoped prefix:15 "⊢_GL " => GLDerivable

section PropositionalAutomation

variable {α : Type*}

theorem gl_id (p : ModalForm α) : ⊢_GL (p ⟶ p) :=
  .mp (.mp (.ax_s_imp p (p ⟶ p) p) (.ax_k_imp p (p ⟶ p))) (.ax_k_imp p p)

theorem gl_mp_under {a b c : ModalForm α} (h1 : ⊢_GL (a ⟶ b ⟶ c)) (h2 : ⊢_GL (a ⟶ b)) :
    ⊢_GL (a ⟶ c) :=
  .mp (.mp (.ax_s_imp a b c) h1) h2

theorem gl_comp {a b c : ModalForm α} (hab : ⊢_GL (a ⟶ b)) (hbc : ⊢_GL (b ⟶ c)) :
    ⊢_GL (a ⟶ c) :=
  gl_mp_under (.mp (.ax_k_imp _ _) hbc) hab

theorem gl_flip {a b c : ModalForm α} (h : ⊢_GL (a ⟶ b ⟶ c)) : ⊢_GL (b ⟶ a ⟶ c) :=
  gl_comp (.ax_k_imp b a) (.mp (.ax_s_imp a b c) h)

theorem gl_comp_thm (a b c : ModalForm α) : ⊢_GL ((a ⟶ b) ⟶ (b ⟶ c) ⟶ (a ⟶ c)) :=
  gl_flip (gl_comp (.ax_k_imp (b ⟶ c) a) (.ax_s_imp a b c))

theorem gl_efq (p : ModalForm α) : ⊢_GL (.bot ⟶ p) :=
  gl_comp (.ax_k_imp .bot (∼p)) (.ax_dne p)

theorem gl_contra_rev (a b : ModalForm α) : ⊢_GL ((a ⟶ b) ⟶ (∼b ⟶ ∼a)) :=
  gl_comp_thm a b .bot

theorem gl_clavius (p : ModalForm α) : ⊢_GL ((∼p ⟶ p) ⟶ p) :=
  gl_comp (.mp (.ax_s_imp (∼p) p .bot) (gl_id (∼p))) (.ax_dne p)

theorem gl_case_split (a p : ModalForm α) : ⊢_GL ((a ⟶ p) ⟶ (∼a ⟶ p) ⟶ p) := by
  have h1 : ⊢_GL ((a ⟶ p) ⟶ (∼p ⟶ ∼a)) := gl_contra_rev a p
  have h2 : ⊢_GL ((∼p ⟶ ∼a) ⟶ (∼a ⟶ p) ⟶ (∼p ⟶ p)) := gl_comp_thm (∼p) (∼a) p
  have h3 : ⊢_GL ((a ⟶ p) ⟶ (∼a ⟶ p) ⟶ (∼p ⟶ p)) := gl_comp h1 h2
  have h4 : ⊢_GL (((∼a ⟶ p) ⟶ (∼p ⟶ p)) ⟶ ((∼a ⟶ p) ⟶ p)) :=
    .mp (gl_flip (gl_comp_thm (∼a ⟶ p) (∼p ⟶ p) p)) (gl_clavius p)
  exact gl_comp h3 h4

theorem gl_foldr_of_gl (Γ : List (ModalForm α)) {p : ModalForm α} (hp : ⊢_GL p) :
    ⊢_GL (Γ.foldr ModalForm.imp p) := by
  induction Γ with
  | nil => exact hp
  | cons a Γ ih => exact .mp (.ax_k_imp _ a) ih

theorem gl_foldr_mp_thm (Γ : List (ModalForm α)) (p q : ModalForm α) :
    ⊢_GL (Γ.foldr ModalForm.imp (p ⟶ q) ⟶ Γ.foldr ModalForm.imp p ⟶ Γ.foldr ModalForm.imp q) := by
  induction Γ with
  | nil => exact gl_id (p ⟶ q)
  | cons a Γ ih =>
    have h1 : ⊢_GL ((a ⟶ Γ.foldr ModalForm.imp (p ⟶ q)) ⟶
        (a ⟶ Γ.foldr ModalForm.imp p ⟶ Γ.foldr ModalForm.imp q)) :=
      .mp (gl_flip (gl_comp_thm a _ _)) ih
    exact gl_comp h1 (.ax_s_imp a _ _)

theorem gl_foldr_mp {Γ : List (ModalForm α)} {p q : ModalForm α}
    (hpq : ⊢_GL (Γ.foldr ModalForm.imp (p ⟶ q))) (hp : ⊢_GL (Γ.foldr ModalForm.imp p)) :
    ⊢_GL (Γ.foldr ModalForm.imp q) :=
  .mp (.mp (gl_foldr_mp_thm Γ p q) hpq) hp

private theorem gl_foldr_head (p : ModalForm α) (Γ : List (ModalForm α)) :
    ⊢_GL (p ⟶ Γ.foldr ModalForm.imp p) := by
  induction Γ with
  | nil => exact gl_id p
  | cons b Γ ih => exact gl_flip (.mp (.ax_k_imp _ b) ih)

theorem gl_foldr_mem {Γ : List (ModalForm α)} {p : ModalForm α} (hp : p ∈ Γ) :
    ⊢_GL (Γ.foldr ModalForm.imp p) := by
  induction Γ with
  | nil => cases hp
  | cons a Γ ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact gl_foldr_head p Γ
    · exact .mp (.ax_k_imp _ a) (ih hmem)

/-- Boolean propositional evaluation treating atoms and `box` subformulas as propositional
primitives. -/
def propEval (v : ModalForm α → Bool) : ModalForm α → Bool
  | .atom a => v (.atom a)
  | .bot => false
  | .imp p q => !(propEval v p) || propEval v q
  | .box p => v (.box p)

/-- Propositional primitives (atoms and top-level boxes) occurring in a formula. -/
def propPrimes : ModalForm α → List (ModalForm α)
  | .atom a => [.atom a]
  | .bot => []
  | .imp p q => propPrimes p ++ propPrimes q
  | .box p => [.box p]

private def propLit (v : ModalForm α → Bool) (p : ModalForm α) : ModalForm α :=
  if propEval v p then p else ∼p

private theorem gl_imp_of_neg (p q : ModalForm α) : ⊢_GL (∼p ⟶ (p ⟶ q)) :=
  gl_flip (gl_comp (gl_flip (gl_id (∼p)))
    (.mp (gl_flip (gl_comp_thm (∼p) .bot q)) (gl_efq q)))

private theorem gl_neg_imp (p q : ModalForm α) : ⊢_GL (p ⟶ ∼q ⟶ ∼(p ⟶ q)) :=
  gl_comp (gl_flip (gl_id (p ⟶ q))) (gl_contra_rev (p ⟶ q) q)

private theorem kalmar_lemma (v : ModalForm α → Bool) (A : List (ModalForm α))
    (q : ModalForm α) (hA : ∀ x ∈ propPrimes q, x ∈ A) :
    ⊢_GL ((A.map (propLit v)).foldr ModalForm.imp (propLit v q)) := by
  induction q with
  | atom a =>
    exact gl_foldr_mem (List.mem_map_of_mem (hA (.atom a) (by simp [propPrimes])))
  | box p =>
    exact gl_foldr_mem (List.mem_map_of_mem (hA (.box p) (by simp [propPrimes])))
  | bot =>
    exact gl_foldr_of_gl _ (gl_id .bot)
  | imp p q ihp ihq =>
    have hp : ⊢_GL ((A.map (propLit v)).foldr ModalForm.imp (propLit v p)) :=
      ihp fun x hx => hA x (by simp [propPrimes, hx])
    have hq : ⊢_GL ((A.map (propLit v)).foldr ModalForm.imp (propLit v q)) :=
      ihq fun x hx => hA x (by simp [propPrimes, hx])
    cases hvp : propEval v p <;> cases hvq : propEval v q
    · simp only [propLit, propEval, hvp, hvq, Bool.not_false, Bool.true_or, ↓reduceIte,
        Bool.false_eq_true] at hp ⊢
      exact gl_foldr_mp (gl_foldr_of_gl _ (gl_imp_of_neg p q)) hp
    · simp only [propLit, propEval, hvp, hvq, Bool.or_true, ↓reduceIte] at hq ⊢
      exact gl_foldr_mp (gl_foldr_of_gl _ (.ax_k_imp q p)) hq
    · simp only [propLit, propEval, hvp, hvq, Bool.not_true, Bool.false_or, ↓reduceIte,
        Bool.false_eq_true] at hp hq ⊢
      exact gl_foldr_mp (gl_foldr_mp (gl_foldr_of_gl _ (gl_neg_imp p q)) hp) hq
    · simp only [propLit, propEval, hvp, hvq, Bool.or_true, ↓reduceIte] at hq ⊢
      exact gl_foldr_mp (gl_foldr_of_gl _ (.ax_k_imp q p)) hq

private def IsPrime : ModalForm α → Prop
  | .atom _ => True
  | .box _ => True
  | _ => False

private theorem isPrime_of_mem_propPrimes {q x : ModalForm α} (hx : x ∈ propPrimes q) :
    IsPrime x := by
  induction q with
  | atom a => simp [propPrimes] at hx; subst hx; trivial
  | bot => simp [propPrimes] at hx
  | imp p q ihp ihq =>
    simp only [propPrimes, List.mem_append] at hx
    rcases hx with h | h
    · exact ihp h
    · exact ihq h
  | box p => simp [propPrimes] at hx; subst hx; trivial

private theorem propEval_of_isPrime (v : ModalForm α → Bool) {x : ModalForm α} (hx : IsPrime x) :
    propEval v x = v x := by
  cases x <;> first | rfl | exact False.elim hx

private theorem kalmar_elim (A : List (ModalForm α)) (p : ModalForm α)
    (hnodup : A.Nodup) (hprime : ∀ x ∈ A, IsPrime x)
    (h : ∀ v : ModalForm α → Bool, ⊢_GL ((A.map (propLit v)).foldr ModalForm.imp p)) :
    ⊢_GL p := by
  classical
  induction A with
  | nil => exact h (fun _ => false)
  | cons a B ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨haB, hBnodup⟩ := hnodup
    have haPrime : IsPrime a := hprime a (List.mem_cons_self ..)
    have hBPrime : ∀ x ∈ B, IsPrime x := fun x hx => hprime x (List.mem_cons_of_mem a hx)
    refine ih hBnodup hBPrime fun v => ?_
    let vT : ModalForm α → Bool := fun x => if x = a then true else v x
    let vF : ModalForm α → Bool := fun x => if x = a then false else v x
    have hmapT : B.map (propLit vT) = B.map (propLit v) := by
      refine List.map_congr_left fun x hx => ?_
      have hne : x ≠ a := fun hxa => haB (hxa ▸ hx)
      simp [propLit, propEval_of_isPrime _ (hBPrime x hx), vT, hne]
    have hmapF : B.map (propLit vF) = B.map (propLit v) := by
      refine List.map_congr_left fun x hx => ?_
      have hne : x ≠ a := fun hxa => haB (hxa ▸ hx)
      simp [propLit, propEval_of_isPrime _ (hBPrime x hx), vF, hne]
    have hT : ⊢_GL (a ⟶ (B.map (propLit v)).foldr ModalForm.imp p) := by
      have := h vT
      simp only [List.map_cons, List.foldr_cons, hmapT] at this
      have hlit : propLit vT a = a := by
        simp [propLit, propEval_of_isPrime _ haPrime, vT]
      rwa [hlit] at this
    have hF : ⊢_GL (∼a ⟶ (B.map (propLit v)).foldr ModalForm.imp p) := by
      have := h vF
      simp only [List.map_cons, List.foldr_cons, hmapF] at this
      have hlit : propLit vF a = ∼a := by
        simp [propLit, propEval_of_isPrime _ haPrime, vF]
      rwa [hlit] at this
    exact .mp (.mp (gl_case_split a _) hT) hF

/-- **Classical propositional completeness inside `GL`:** every formula evaluating to `true`
under all truth assignments to its atoms and top-level boxes is derivable in `GL`. -/
theorem gl_of_propTaut (p : ModalForm α) (htaut : ∀ v : ModalForm α → Bool, propEval v p = true) :
    ⊢_GL p := by
  classical
  let A := (propPrimes p).dedup
  refine kalmar_elim A p (List.nodup_dedup _)
    (fun x hx => isPrime_of_mem_propPrimes (List.mem_dedup.mp hx)) fun v => ?_
  have hk := kalmar_lemma v A p (fun x hx => List.mem_dedup.mpr hx)
  simp only [propLit, htaut v, ↓reduceIte] at hk
  exact hk

@[simp] theorem propEval_neg (v : ModalForm α → Bool) (p : ModalForm α) :
    propEval v (∼p) = !propEval v p := by simp [ModalForm.neg, propEval]

@[simp] theorem propEval_top (v : ModalForm α → Bool) :
    propEval v ModalForm.top = true := by simp [ModalForm.top, propEval]

@[simp] theorem propEval_conj (v : ModalForm α → Bool) (p q : ModalForm α) :
    propEval v (p ⋀ q) = (propEval v p && propEval v q) := by
  cases h1 : propEval v p <;> cases h2 : propEval v q <;> simp [ModalForm.conj, propEval, h1, h2]

@[simp] theorem propEval_disj (v : ModalForm α → Bool) (p q : ModalForm α) :
    propEval v (p ⋁ q) = (propEval v p || propEval v q) := by
  cases h1 : propEval v p <;> cases h2 : propEval v q <;> simp [ModalForm.disj, propEval, h1, h2]

@[simp] theorem propEval_iff (v : ModalForm α → Bool) (p q : ModalForm α) :
    propEval v (p ⟷ q) = (propEval v p == propEval v q) := by
  cases h1 : propEval v p <;> cases h2 : propEval v q <;> simp [ModalForm.iff, propEval, h1, h2]

@[simp] theorem propEval_boxPlus (v : ModalForm α → Bool) (p : ModalForm α) :
    propEval v (□⁺p) = (propEval v p && propEval v (□p)) := by
  simp [ModalForm.boxPlus]

theorem propEval_bot_eq_true (v : ModalForm α → Bool) :
    (propEval v .bot = true) ↔ False := by simp [propEval]

theorem propEval_imp_eq_true (v : ModalForm α → Bool) (p q : ModalForm α) :
    (propEval v (p ⟶ q) = true) ↔ (propEval v p = true → propEval v q = true) := by
  cases hp : propEval v p <;> cases hq : propEval v q <;> simp [propEval, hp, hq]

theorem propEval_neg_eq_true (v : ModalForm α → Bool) (p : ModalForm α) :
    (propEval v (∼p) = true) ↔ ¬ (propEval v p = true) := by
  cases hp : propEval v p <;> simp [propEval_neg, hp]

theorem propEval_top_eq_true (v : ModalForm α → Bool) :
    (propEval v ModalForm.top = true) ↔ True := by simp [propEval_top]

theorem propEval_conj_eq_true (v : ModalForm α → Bool) (p q : ModalForm α) :
    (propEval v (p ⋀ q) = true) ↔ (propEval v p = true ∧ propEval v q = true) := by
  cases hp : propEval v p <;> cases hq : propEval v q <;> simp [propEval_conj, hp, hq]

theorem propEval_disj_eq_true (v : ModalForm α → Bool) (p q : ModalForm α) :
    (propEval v (p ⋁ q) = true) ↔ (propEval v p = true ∨ propEval v q = true) := by
  cases hp : propEval v p <;> cases hq : propEval v q <;> simp [propEval_disj, hp, hq]

theorem propEval_iff_eq_true (v : ModalForm α → Bool) (p q : ModalForm α) :
    (propEval v (p ⟷ q) = true) ↔ (propEval v p = true ↔ propEval v q = true) := by
  cases hp : propEval v p <;> cases hq : propEval v q <;> simp [propEval_iff, hp, hq]

theorem propEval_boxPlus_eq_true (v : ModalForm α → Bool) (p : ModalForm α) :
    (propEval v (□⁺p) = true) ↔ (propEval v p = true ∧ propEval v (□p) = true) := by
  cases hp : propEval v p <;> cases hbp : propEval v (□p) <;> simp [propEval_boxPlus, hp, hbp]

end PropositionalAutomation

/-- Tactic proving any classical propositional tautology inside `GL`. -/
local macro "gl_taut" : tactic =>
  `(tactic| refine gl_of_propTaut _ (fun _ => by
    simp only [List.foldr_nil, propEval_bot_eq_true, propEval_imp_eq_true, propEval_neg_eq_true,
      propEval_top_eq_true, propEval_conj_eq_true, propEval_disj_eq_true, propEval_iff_eq_true,
      propEval_boxPlus_eq_true]; try tauto))

/-! ### 3. Modal Reasoning in `GL` and Derivation of Axiom `4` -/

section GLModalCalculus

variable {α : Type*}

/-- Modal monotonicity (regularity): `⊢_GL (p ⟶ q)` implies `⊢_GL (□p ⟶ □q)`. -/
theorem gl_box_mono {p q : ModalForm α} (h : ⊢_GL (p ⟶ q)) : ⊢_GL (□p ⟶ □q) :=
  .mp (.ax_K p q) (.nec h)

theorem gl_conj_intro {p q : ModalForm α} (hp : ⊢_GL p) (hq : ⊢_GL q) : ⊢_GL (p ⋀ q) := by
  have ht : ⊢_GL (p ⟶ q ⟶ (p ⋀ q)) := by gl_taut
  exact .mp (.mp ht hp) hq

theorem gl_conj_left {p q : ModalForm α} (h : ⊢_GL (p ⋀ q)) : ⊢_GL p :=
  .mp (by gl_taut : ⊢_GL ((p ⋀ q) ⟶ p)) h

theorem gl_conj_right {p q : ModalForm α} (h : ⊢_GL (p ⋀ q)) : ⊢_GL q :=
  .mp (by gl_taut : ⊢_GL ((p ⋀ q) ⟶ q)) h

theorem gl_iff_intro {p q : ModalForm α} (h1 : ⊢_GL (p ⟶ q)) (h2 : ⊢_GL (q ⟶ p)) :
    ⊢_GL (p ⟷ q) :=
  gl_conj_intro h1 h2

theorem gl_iff_mp {p q : ModalForm α} (h : ⊢_GL (p ⟷ q)) : ⊢_GL (p ⟶ q) :=
  gl_conj_left h

theorem gl_iff_mpr {p q : ModalForm α} (h : ⊢_GL (p ⟷ q)) : ⊢_GL (q ⟶ p) :=
  gl_conj_right h

theorem gl_iff_refl (p : ModalForm α) : ⊢_GL (p ⟷ p) := by gl_taut

theorem gl_iff_symm {p q : ModalForm α} (h : ⊢_GL (p ⟷ q)) : ⊢_GL (q ⟷ p) :=
  gl_iff_intro (gl_iff_mpr h) (gl_iff_mp h)

theorem gl_iff_trans {p q r : ModalForm α} (h1 : ⊢_GL (p ⟷ q)) (h2 : ⊢_GL (q ⟷ r)) :
    ⊢_GL (p ⟷ r) :=
  gl_iff_intro (gl_comp (gl_iff_mp h1) (gl_iff_mp h2)) (gl_comp (gl_iff_mpr h2) (gl_iff_mpr h1))

theorem gl_box_conj (p q : ModalForm α) : ⊢_GL ((□p ⋀ □q) ⟶ □(p ⋀ q)) := by
  have h1 : ⊢_GL (p ⟶ q ⟶ (p ⋀ q)) := by gl_taut
  have h2 : ⊢_GL (□p ⟶ □(q ⟶ (p ⋀ q))) := gl_box_mono h1
  have h3 : ⊢_GL (□p ⟶ □q ⟶ □(p ⋀ q)) := gl_comp h2 (.ax_K q (p ⋀ q))
  have h4 : ⊢_GL ((□p ⟶ □q ⟶ □(p ⋀ q)) ⟶ (□p ⋀ □q) ⟶ □(p ⋀ q)) := by gl_taut
  exact .mp h4 h3

theorem gl_box_iff (p q : ModalForm α) : ⊢_GL (□(p ⟷ q) ⟶ (□p ⟷ □q)) := by
  have h1 : ⊢_GL (□(p ⟷ q) ⟶ □(p ⟶ q)) := gl_box_mono (by gl_taut)
  have h2 : ⊢_GL (□(p ⟷ q) ⟶ □(q ⟶ p)) := gl_box_mono (by gl_taut)
  have h3 : ⊢_GL (□(p ⟷ q) ⟶ (□p ⟶ □q)) := gl_comp h1 (.ax_K p q)
  have h4 : ⊢_GL (□(p ⟷ q) ⟶ (□q ⟶ □p)) := gl_comp h2 (.ax_K q p)
  have ht : ⊢_GL ((□(p ⟷ q) ⟶ (□p ⟶ □q)) ⟶ (□(p ⟷ q) ⟶ (□q ⟶ □p)) ⟶
      (□(p ⟷ q) ⟶ (□p ⟷ □q))) := by gl_taut
  exact .mp (.mp ht h3) h4

/-- **Derivation of Axiom `4` (`□p ⟶ □□p`) inside `GL`:** proved purely from `ax_K`, `ax_L`,
`mp`, `nec`, and classical propositional logic (de Jongh / Boolos proof). -/
theorem gl_four (p : ModalForm α) : ⊢_GL (□p ⟶ □□p) := by
  let q := p ⋀ □p
  have hqp : ⊢_GL (q ⟶ p) := by dsimp only [q]; gl_taut
  have hbox_qp : ⊢_GL (□q ⟶ □p) := gl_box_mono hqp
  have hstep : ⊢_GL (p ⟶ □q ⟶ q) :=
    .mp (by dsimp only [q]; gl_taut : ⊢_GL ((□q ⟶ □p) ⟶ p ⟶ □q ⟶ q)) hbox_qp
  have hbox_step : ⊢_GL (□p ⟶ □(□q ⟶ q)) := gl_box_mono hstep
  have hp_boxq : ⊢_GL (□p ⟶ □q) := gl_comp hbox_step (.ax_L q)
  have hq_boxp : ⊢_GL (q ⟶ □p) := by dsimp only [q]; gl_taut
  exact gl_comp hp_boxq (gl_box_mono hq_boxp)

/-- Löb's rule (admissible form of `ax_L`). -/
theorem gl_lob_rule {p : ModalForm α} (h : ⊢_GL (□p ⟶ p)) : ⊢_GL p :=
  .mp h (.mp (.ax_L p) (.nec h))

/-- `□p` implies `□(□⁺p)` via `gl_four`. -/
theorem gl_box_boxPlus (p : ModalForm α) : ⊢_GL (□p ⟶ □(□⁺p)) := by
  have h1 : ⊢_GL (□p ⟶ (□p ⋀ □□p)) :=
    .mp (by gl_taut : ⊢_GL ((□p ⟶ □□p) ⟶ □p ⟶ (□p ⋀ □□p))) (gl_four p)
  exact gl_comp h1 (gl_box_conj p (□p))

/-- `□⁺p` implies `□(□⁺p)`. -/
theorem gl_boxPlus_box (p : ModalForm α) : ⊢_GL (□⁺p ⟶ □(□⁺p)) :=
  gl_comp (by gl_taut : ⊢_GL (□⁺p ⟶ □p)) (gl_box_boxPlus p)

private theorem gl_box_foldr_imp (Γ : List (ModalForm α)) (ψ : ModalForm α) :
    ⊢_GL (□(Γ.foldr ModalForm.imp ψ) ⟶ (Γ.map ModalForm.box).foldr ModalForm.imp (□ψ)) := by
  induction Γ with
  | nil => exact gl_id (□ψ)
  | cons b Γ ih =>
    simp only [List.map_cons, List.foldr_cons]
    have h1 : ⊢_GL (□(b ⟶ Γ.foldr ModalForm.imp ψ) ⟶ □b ⟶ □(Γ.foldr ModalForm.imp ψ)) :=
      .ax_K b (Γ.foldr ModalForm.imp ψ)
    have h2 : ⊢_GL ((□b ⟶ □(Γ.foldr ModalForm.imp ψ)) ⟶
        □b ⟶ (Γ.map ModalForm.box).foldr ModalForm.imp (□ψ)) :=
      .mp (gl_flip (gl_comp_thm (□b) _ _)) ih
    exact gl_comp h1 h2

/-- Distributing `□` over a list of antecedents `Γ.foldr imp ψ`. -/
theorem gl_nec_foldr (Γ : List (ModalForm α)) (ψ : ModalForm α)
    (h : ⊢_GL (Γ.foldr ModalForm.imp ψ)) :
    ⊢_GL ((Γ.map ModalForm.box).foldr ModalForm.imp (□ψ)) :=
  .mp (gl_box_foldr_imp Γ ψ) (.nec h)

end GLModalCalculus

/-! ### 4. Finite Irreflexive Transitive Kripke Semantics, Soundness, Completeness, & Decidability -/

/-- A finite irreflexive transitive Kripke frame (equivalently, finite converse well-founded
transitive frame), the characteristic finite frame class of `GL`. -/
structure FiniteGLFrame.{u} where
  W : Type u
  [fintype : Fintype W]
  R : W → W → Prop
  irrefl : ∀ w, ¬ R w w
  trans : ∀ u v w, R u v → R v w → R u w

attribute [instance] FiniteGLFrame.fintype

/-- A finite `GL` Kripke model over atom type `α`. -/
structure FiniteGLModel.{u, v} (α : Type u) where
  frame : FiniteGLFrame.{v}
  val : frame.W → α → Prop

/-- Kripke forcing relation `M, w ⊨ φ`. -/
def forces {α : Type*} (M : FiniteGLModel α) : M.frame.W → ModalForm α → Prop
  | w, .atom a => M.val w a
  | _, .bot => False
  | w, .imp p q => forces M w p → forces M w q
  | w, .box p => ∀ v, M.frame.R w v → forces M v p

/-- Every finite irreflexive transitive relation is converse well-founded (`WellFounded (flip R)`). -/
theorem FiniteGLFrame.converse_wf (F : FiniteGLFrame) : WellFounded (flip F.R) := by
  classical
  let succSet (w : F.W) : Finset F.W := Finset.univ.filter fun v => F.R w v
  have hcard : ∀ u v, F.R u v → (succSet v).card < (succSet u).card := by
    intro u v huv
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact F.trans u v x huv hx
    · intro heq
      have hv_in : v ∈ succSet u := by simp [succSet, huv]
      rw [← heq] at hv_in
      simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
      exact F.irrefl v hv_in
  exact Subrelation.wf (r := InvImage (· < ·) (fun w => (succSet w).card))
    (fun {v u} h => hcard u v h) (InvImage.wf _ Nat.lt_wfRel.wf)

/-- **Soundness of `GL`** with respect to all finite irreflexive transitive Kripke models. -/
theorem gl_sound {α : Type*} {φ : ModalForm α} (h : ⊢_GL φ) :
    ∀ (M : FiniteGLModel α) (w : M.frame.W), forces M w φ := by
  induction h with
  | ax_k_imp p q => intro M w hp _; exact hp
  | ax_s_imp p q r => intro M w hpqr hpq hp; exact hpqr hp (hpq hp)
  | ax_dne p =>
    intro M w hnn
    exact Classical.byContradiction fun hp => hnn hp
  | ax_K p q => intro M w hpq hp v hwv; exact hpq v hwv (hp v hwv)
  | ax_L p =>
    intro M w hbox v hwv
    refine M.frame.converse_wf.induction
      (C := fun v => M.frame.R w v → forces M v p) v ?_ hwv
    intro u ih hwu
    refine hbox u hwu fun z huz => ?_
    exact ih z huz (M.frame.trans w u z hwu huz)
  | mp _ _ ih1 ih2 => intro M w; exact ih1 M w (ih2 M w)
  | nec _ ih => intro M w v _; exact ih M v

section ContextConsistency

variable {α : Type*}

/-- Consistency of a finite context `Γ`: `Γ` does not derive `⊥`. -/
private def CtxConsistent (Γ : List (ModalForm α)) : Prop :=
  ¬ (⊢_GL (Γ.foldr ModalForm.imp .bot))

private theorem ctxConsistent_mono {Γ Δ : List (ModalForm α)}
    (hsub : ∀ x ∈ Γ, x ∈ Δ) (hΔ : CtxConsistent Δ) : CtxConsistent Γ := by
  intro hΓ
  apply hΔ
  have hcut : ∀ (L : List (ModalForm α)) (ψ : ModalForm α),
      (∀ x ∈ L, x ∈ Δ) → (⊢_GL (L.foldr ModalForm.imp ψ)) → (⊢_GL (Δ.foldr ModalForm.imp ψ)) := by
    intro L ψ hL hder
    induction L generalizing ψ with
    | nil => exact gl_foldr_of_gl Δ hder
    | cons a L ih =>
      have hflip : ∀ (M : List (ModalForm α)),
          ⊢_GL ((a ⟶ M.foldr ModalForm.imp ψ) ⟶ M.foldr ModalForm.imp (a ⟶ ψ)) := by
        intro M
        induction M with
        | nil => exact gl_id (a ⟶ ψ)
        | cons b M ihM =>
          have ht : ⊢_GL ((a ⟶ b ⟶ M.foldr ModalForm.imp ψ) ⟶
              b ⟶ a ⟶ M.foldr ModalForm.imp ψ) := by gl_taut
          exact gl_comp ht (.mp (gl_flip (gl_comp_thm b _ _)) ihM)
      have h1 : ⊢_GL (Δ.foldr ModalForm.imp (a ⟶ ψ)) :=
        ih (a ⟶ ψ) (fun x hx => hL x (List.mem_cons_of_mem a hx)) (.mp (hflip L) hder)
      exact gl_foldr_mp h1 (gl_foldr_mem (hL a (List.mem_cons_self ..)))
  exact hcut Γ .bot hsub hΓ

private theorem ctxDer_strip {Γ : List (ModalForm α)} (Δ : List (ModalForm α)) (ψ : ModalForm α)
    (hΔ : ∀ x ∈ Δ, ⊢_GL (Γ.foldr ModalForm.imp x))
    (h : ⊢_GL (Γ.foldr ModalForm.imp (Δ.foldr ModalForm.imp ψ))) :
    ⊢_GL (Γ.foldr ModalForm.imp ψ) := by
  induction Δ with
  | nil => exact h
  | cons a Δ ih =>
    exact ih (fun x hx => hΔ x (List.mem_cons_of_mem a hx))
      (gl_foldr_mp h (hΔ a (List.mem_cons_self ..)))

private theorem ctxDer_of_foldr_imp {Γ Δ : List (ModalForm α)} {ψ : ModalForm α}
    (hΔ : ∀ x ∈ Δ, ⊢_GL (Γ.foldr ModalForm.imp x))
    (himp : ⊢_GL (Δ.foldr ModalForm.imp ψ)) :
    ⊢_GL (Γ.foldr ModalForm.imp ψ) :=
  ctxDer_strip Δ ψ hΔ (gl_foldr_of_gl Γ himp)

/-- Finite Lindenbaum extension of a consistent context `Γ` across a finite list `pending`. -/
private noncomputable def lindenbaumExtend (pending Γ : List (ModalForm α)) : List (ModalForm α) :=
  letI := Classical.propDecidable
  match pending with
  | [] => Γ
  | ψ :: rest =>
    if CtxConsistent (ψ :: Γ) then
      lindenbaumExtend rest (ψ :: Γ)
    else
      lindenbaumExtend rest (∼ψ :: Γ)

private theorem lindenbaumExtend_consistent (pending Γ : List (ModalForm α))
    (hΓ : CtxConsistent Γ) : CtxConsistent (lindenbaumExtend pending Γ) := by
  induction pending generalizing Γ with
  | nil => exact hΓ
  | cons ψ rest ih =>
    simp only [lindenbaumExtend]
    split_ifs with h
    · exact ih (ψ :: Γ) h
    · refine ih (∼ψ :: Γ) fun hneg => hΓ ?_
      simp only [CtxConsistent, List.foldr_cons] at h
      have hpos : ⊢_GL (ψ ⟶ Γ.foldr ModalForm.imp .bot) := Classical.not_not.mp h
      exact .mp (.mp (gl_case_split ψ _) hpos) hneg

private theorem lindenbaumExtend_subset (pending Γ : List (ModalForm α)) :
    ∀ x ∈ Γ, x ∈ lindenbaumExtend pending Γ := by
  induction pending generalizing Γ with
  | nil => intro x hx; exact hx
  | cons ψ rest ih =>
    intro x hx
    simp only [lindenbaumExtend]
    split_ifs
    · exact ih (ψ :: Γ) x (List.mem_cons_of_mem ψ hx)
    · exact ih (∼ψ :: Γ) x (List.mem_cons_of_mem (∼ψ) hx)

private theorem lindenbaumExtend_complete (pending Γ : List (ModalForm α)) :
    ∀ ψ ∈ pending, ψ ∈ lindenbaumExtend pending Γ ∨ ∼ψ ∈ lindenbaumExtend pending Γ := by
  induction pending generalizing Γ with
  | nil => intro ψ hψ; cases hψ
  | cons a rest ih =>
    intro ψ hψ
    simp only [List.mem_cons] at hψ
    simp only [lindenbaumExtend]
    split_ifs
    · rcases hψ with rfl | hmem
      · exact Or.inl (lindenbaumExtend_subset rest (ψ :: Γ) ψ (List.mem_cons_self ..))
      · exact ih (a :: Γ) ψ hmem
    · rcases hψ with rfl | hmem
      · exact Or.inr (lindenbaumExtend_subset rest (∼ψ :: Γ) (∼ψ) (List.mem_cons_self ..))
      · exact ih (∼a :: Γ) ψ hmem

private theorem not_mem_neg_of_consistent {Γ : List (ModalForm α)} {ψ : ModalForm α}
    (hcons : CtxConsistent Γ) (h1 : ψ ∈ Γ) (h2 : ∼ψ ∈ Γ) : False :=
  hcons (gl_foldr_mp (gl_foldr_mem h2) (gl_foldr_mem h1))

end ContextConsistency

section FiniteCompleteness

universe u
variable {α : Type u} [DecidableEq α]

/-- Characteristic literal list of a Boolean assignment on `φ.subformulas`. -/
private noncomputable def charList (φ : ModalForm α)
    (s : {ψ // ψ ∈ φ.subformulas} → Bool) : List (ModalForm α) :=
  φ.subformulas.toList.attach.map fun ⟨ψ, hψ⟩ =>
    if s ⟨ψ, Finset.mem_toList.mp hψ⟩ then ψ else ∼ψ

private theorem mem_charList_of_true {φ : ModalForm α}
    {s : {ψ // ψ ∈ φ.subformulas} → Bool} {ψ : ModalForm α} (hψ : ψ ∈ φ.subformulas)
    (ht : s ⟨ψ, hψ⟩ = true) : ψ ∈ charList φ s := by
  simp only [charList, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  exact ⟨ψ, Finset.mem_toList.mpr hψ, by simp [ht]⟩

private theorem neg_mem_charList_of_false {φ : ModalForm α}
    {s : {ψ // ψ ∈ φ.subformulas} → Bool} {ψ : ModalForm α} (hψ : ψ ∈ φ.subformulas)
    (hf : s ⟨ψ, hψ⟩ = false) : ∼ψ ∈ charList φ s := by
  simp only [charList, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  exact ⟨ψ, Finset.mem_toList.mpr hψ, by simp [hf]⟩

/-- Construct a consistent assignment on `φ.subformulas` from any consistent context `Γ`. -/
private theorem exists_consistent_assignment (φ : ModalForm α) (Γ : List (ModalForm α))
    (hΓ : CtxConsistent Γ) :
    ∃ s : {ψ // ψ ∈ φ.subformulas} → Bool,
      CtxConsistent (charList φ s) ∧
      (∀ ψ (hψ : ψ ∈ φ.subformulas), ψ ∈ Γ → s ⟨ψ, hψ⟩ = true) ∧
      (∀ ψ (hψ : ψ ∈ φ.subformulas), ∼ψ ∈ Γ → s ⟨ψ, hψ⟩ = false) := by
  classical
  let E := lindenbaumExtend φ.subformulas.toList Γ
  have hEcons : CtxConsistent E := lindenbaumExtend_consistent _ _ hΓ
  let s : {ψ // ψ ∈ φ.subformulas} → Bool := fun x => decide (x.1 ∈ E)
  refine ⟨s, ?_, ?_, ?_⟩
  · refine ctxConsistent_mono ?_ hEcons
    intro x hx
    simp only [charList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    rcases hx with ⟨ψ, hψL, rfl⟩
    by_cases hmem : ψ ∈ E
    · simp [s, hmem]
    · simp only [s, hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases lindenbaumExtend_complete φ.subformulas.toList Γ ψ hψL with h | h
      · exact False.elim (hmem h)
      · exact h
  · intro ψ hψ hmem
    simp only [s, decide_eq_true_eq]
    exact lindenbaumExtend_subset _ _ ψ hmem
  · intro ψ hψ hneg
    simp only [s, decide_eq_false_iff_not]
    intro hmem
    exact not_mem_neg_of_consistent hEcons hmem (lindenbaumExtend_subset _ _ (∼ψ) hneg)

/-- Canonical `GL` finite Kripke frame for `φ`: worlds are consistent Boolean assignments on
`φ.subformulas`. -/
private noncomputable def canonicalFrame (φ : ModalForm α) : FiniteGLFrame :=
  letI := Classical.decPred (fun s : {ψ // ψ ∈ φ.subformulas} → Bool =>
    CtxConsistent (charList φ s))
  { W := {s : {ψ // ψ ∈ φ.subformulas} → Bool // CtxConsistent (charList φ s)}
    R := fun u v =>
      (∀ χ (h : □χ ∈ φ.subformulas), u.1 ⟨□χ, h⟩ = true →
        v.1 ⟨□χ, h⟩ = true ∧ v.1 ⟨χ, ModalForm.box_inner_mem_subformulas h⟩ = true) ∧
      (∃ χ, ∃ h : □χ ∈ φ.subformulas, u.1 ⟨□χ, h⟩ = false ∧ v.1 ⟨□χ, h⟩ = true)
    irrefl := fun u ⟨_, χ, h, hf, ht⟩ => by rw [hf] at ht; cases ht
    trans := fun u v w ⟨huv1, χ, hχ, hu, hv⟩ ⟨hvw1, _⟩ =>
      ⟨fun θ hθ huθ => hvw1 θ hθ (huv1 θ hθ huθ).1,
       ⟨χ, hχ, hu, (hvw1 χ hχ hv).1⟩⟩ }

private noncomputable def canonicalModel (φ : ModalForm α) : FiniteGLModel α :=
  { frame := canonicalFrame φ
    val := fun u a => ∃ h : ModalForm.atom a ∈ φ.subformulas, u.1 ⟨.atom a, h⟩ = true }

private theorem canonical_truth (φ : ModalForm α) :
    ∀ (ψ : ModalForm α) (hψ : ψ ∈ φ.subformulas) (u : (canonicalFrame φ).W),
      forces (canonicalModel φ) u ψ ↔ u.1 ⟨ψ, hψ⟩ = true := by
  intro ψ
  induction ψ with
  | atom a =>
    intro hψ u
    simp only [forces, canonicalModel]
    exact ⟨fun ⟨_, ht⟩ => ht, fun ht => ⟨hψ, ht⟩⟩
  | bot =>
    intro hψ u
    simp only [forces, false_iff, Bool.not_eq_true]
    cases h : u.1 ⟨.bot, hψ⟩ with
    | false => rfl
    | true =>
      exact False.elim (u.2 (gl_foldr_mem (mem_charList_of_true hψ h)))
  | imp p q ihp ihq =>
    intro hψ u
    have hp : p ∈ φ.subformulas := ModalForm.imp_left_mem_subformulas hψ
    have hq : q ∈ φ.subformulas := ModalForm.imp_right_mem_subformulas hψ
    simp only [forces, ihp hp u, ihq hq u]
    constructor
    · intro h
      cases hpq : u.1 ⟨p ⟶ q, hψ⟩ with
      | true => rfl
      | false =>
        exfalso
        have hneg : ⊢_GL ((charList φ u.1).foldr ModalForm.imp (∼(p ⟶ q))) :=
          gl_foldr_mem (neg_mem_charList_of_false hψ hpq)
        have hder_p : ⊢_GL ((charList φ u.1).foldr ModalForm.imp p) :=
          gl_foldr_mp (gl_foldr_of_gl _ (by gl_taut : ⊢_GL (∼(p ⟶ q) ⟶ p))) hneg
        have hder_nq : ⊢_GL ((charList φ u.1).foldr ModalForm.imp (∼q)) :=
          gl_foldr_mp (gl_foldr_of_gl _ (by gl_taut : ⊢_GL (∼(p ⟶ q) ⟶ ∼q))) hneg
        have hup : u.1 ⟨p, hp⟩ = true := by
          cases h1 : u.1 ⟨p, hp⟩ with
          | true => rfl
          | false =>
            exact False.elim (u.2 (gl_foldr_mp (gl_foldr_mem (neg_mem_charList_of_false hp h1)) hder_p))
        have huq : u.1 ⟨q, hq⟩ = true := h hup
        exact u.2 (gl_foldr_mp hder_nq (gl_foldr_mem (mem_charList_of_true hq huq)))
    · intro hpq hup
      cases huq : u.1 ⟨q, hq⟩ with
      | true => rfl
      | false =>
        exfalso
        have h1 := gl_foldr_mem (mem_charList_of_true hψ hpq)
        have h2 := gl_foldr_mem (mem_charList_of_true hp hup)
        have h3 := gl_foldr_mem (neg_mem_charList_of_false hq huq)
        exact u.2 (gl_foldr_mp h3 (gl_foldr_mp h1 h2))
  | box χ ihχ =>
    intro hψ u
    have hχ : χ ∈ φ.subformulas := ModalForm.box_inner_mem_subformulas hψ
    constructor
    · intro hforce
      cases hu : u.1 ⟨□χ, hψ⟩ with
      | true => rfl
      | false =>
        exfalso
        let boxedList : List (ModalForm α) :=
          φ.subformulas.toList.filterMap fun θ =>
            match θ with
            | .box γ =>
              if hγ : □γ ∈ φ.subformulas then
                if u.1 ⟨□γ, hγ⟩ = true then some γ else none
              else none
            | _ => none
        let Δ : List (ModalForm α) :=
          (□χ) :: (∼χ) :: boxedList.flatMap (fun γ => [□γ, γ])
        have hΔcons : CtxConsistent Δ := by
          intro hΔ
          have hstep1 : ⊢_GL ((boxedList.flatMap (fun γ => [□γ, γ])).foldr ModalForm.imp
              (□χ ⟶ χ)) := by
            have hflip : ∀ (M : List (ModalForm α)),
                ⊢_GL ((□χ ⟶ ∼χ ⟶ M.foldr ModalForm.imp .bot) ⟶
                  M.foldr ModalForm.imp (□χ ⟶ χ)) := by
              intro M
              induction M with
              | nil => gl_taut
              | cons b M ihM =>
                have ht : ⊢_GL ((□χ ⟶ ∼χ ⟶ b ⟶ M.foldr ModalForm.imp .bot) ⟶
                    b ⟶ □χ ⟶ ∼χ ⟶ M.foldr ModalForm.imp .bot) := by gl_taut
                exact gl_comp ht (.mp (gl_flip (gl_comp_thm b _ _)) ihM)
            exact .mp (hflip _) hΔ
          have hnec := gl_nec_foldr _ _ hstep1
          have hlob : ⊢_GL (((boxedList.flatMap (fun γ => [□γ, γ])).map ModalForm.box).foldr
              ModalForm.imp (□χ)) := by
            have hpost : ∀ (M : List (ModalForm α)),
                ⊢_GL (M.foldr ModalForm.imp (□(□χ ⟶ χ)) ⟶ M.foldr ModalForm.imp (□χ)) := by
              intro M
              induction M with
              | nil => exact .ax_L χ
              | cons b M ihM => exact .mp (gl_flip (gl_comp_thm b _ _)) ihM
            exact .mp (hpost _) hnec
          have hall : ∀ x ∈ (boxedList.flatMap (fun γ => [□γ, γ])).map ModalForm.box,
              ⊢_GL ((charList φ u.1).foldr ModalForm.imp x) := by
            intro x hx
            simp only [List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            rcases hx with ⟨y, ⟨γ, hγmem, rfl | rfl⟩, rfl⟩
            · simp only [boxedList, List.mem_filterMap] at hγmem
              rcases hγmem with ⟨θ, _, hθ⟩
              cases θ with
              | box γ' =>
                dsimp only at hθ
                split_ifs at hθ with h1 h2
                · cases hθ
                  have hboxγ := gl_foldr_mem (mem_charList_of_true h1 h2)
                  exact gl_foldr_mp (gl_foldr_of_gl _ (gl_four γ)) hboxγ
              | _ => cases hθ
            · simp only [boxedList, List.mem_filterMap] at hγmem
              rcases hγmem with ⟨θ, _, hθ⟩
              cases θ with
              | box γ' =>
                dsimp only at hθ
                split_ifs at hθ with h1 h2
                · cases hθ
                  exact gl_foldr_mem (mem_charList_of_true h1 h2)
              | _ => cases hθ
          have hu_boxχ : ⊢_GL ((charList φ u.1).foldr ModalForm.imp (□χ)) :=
            ctxDer_of_foldr_imp hall hlob
          have hu_nboxχ : ⊢_GL ((charList φ u.1).foldr ModalForm.imp (∼(□χ))) :=
            gl_foldr_mem (neg_mem_charList_of_false hψ hu)
          exact u.2 (gl_foldr_mp hu_nboxχ hu_boxχ)
        obtain ⟨sv, hsv_cons, hsv_t, hsv_f⟩ := exists_consistent_assignment φ Δ hΔcons
        let v : (canonicalFrame φ).W := ⟨sv, hsv_cons⟩
        have huv : (canonicalFrame φ).R u v := by
          refine ⟨fun γ hγ huγ => ?_, ⟨χ, hψ, hu, hsv_t (□χ) hψ (by simp [Δ])⟩⟩
          have hγ_in : γ ∈ boxedList := by
            simp only [boxedList, List.mem_filterMap]
            exact ⟨□γ, Finset.mem_toList.mpr hγ, by simp [hγ, huγ]⟩
          refine ⟨hsv_t (□γ) hγ ?_, hsv_t γ (ModalForm.box_inner_mem_subformulas hγ) ?_⟩
          · simp only [Δ, List.mem_cons, List.mem_flatMap]
            exact Or.inr (Or.inr ⟨γ, hγ_in, by simp⟩)
          · simp only [Δ, List.mem_cons, List.mem_flatMap]
            exact Or.inr (Or.inr ⟨γ, hγ_in, by simp⟩)
        have hv_χ : forces (canonicalModel φ) v χ := hforce v huv
        rw [ihχ hχ v] at hv_χ
        have hv_f : sv ⟨χ, hχ⟩ = false := hsv_f χ hχ (by simp [Δ])
        dsimp only [v] at hv_χ
        rw [hv_f] at hv_χ
        cases hv_χ
    · intro hu v huv
      rw [ihχ hχ v]
      exact (huv.1 χ hψ hu).2

/-- **Finite-frame completeness of `GL`:** if `¬ ⊢_GL φ`, there exists a finite irreflexive
transitive Kripke model `M` with at most `2 ^ φ.subformulas.card` worlds and a world `w`
refuting `φ`. -/
theorem gl_complete_finite (φ : ModalForm α) (hnot : ¬ (⊢_GL φ)) :
    ∃ (M : FiniteGLModel.{u, u} α) (w : M.frame.W),
      Fintype.card M.frame.W ≤ 2 ^ φ.subformulas.card ∧ ¬ forces M w φ := by
  have hcons : CtxConsistent [∼φ] := by
    intro h
    exact hnot (.mp (.ax_dne φ) h)
  obtain ⟨s, hs_cons, _, hs_f⟩ := exists_consistent_assignment φ [∼φ] hcons
  let w : (canonicalFrame φ).W := ⟨s, hs_cons⟩
  refine ⟨canonicalModel φ, w, ?_, ?_⟩
  · have hle : Fintype.card (canonicalModel φ).frame.W ≤
        Fintype.card ({ψ // ψ ∈ φ.subformulas} → Bool) :=
      Fintype.card_le_of_injective (fun u : (canonicalModel φ).frame.W => u.1)
        (fun _ _ h => Subtype.ext h)
    have hcard : Fintype.card ({ψ // ψ ∈ φ.subformulas} → Bool) = 2 ^ φ.subformulas.card := by
      simp
    exact hle.trans_eq hcard
  · rw [canonical_truth φ φ (ModalForm.mem_subformulas_self φ) w]
    dsimp only [w]
    rw [hs_f φ (ModalForm.mem_subformulas_self φ) (List.mem_cons_self ..)]
    decide

/-! ### 5. Computable Decidability of `GL` -/

/-- Executable Kripke evaluation on a concrete finite model over `Fin n`. -/
def evalFinModel {n : ℕ} (R : Fin n → Fin n → Bool) (V : Fin n → α → Bool) :
    Fin n → ModalForm α → Bool
  | w, .atom a => V w a
  | _, .bot => false
  | w, .imp p q => !(evalFinModel R V w p) || evalFinModel R V w q
  | w, .box p => (List.finRange n).all fun v => !(R w v) || evalFinModel R V v p

omit [DecidableEq α] in
private theorem evalFinModel_congr {n : ℕ} (R : Fin n → Fin n → Bool)
    {V₁ V₂ : Fin n → α → Bool} (φ : ModalForm α)
    (h : ∀ w, ∀ a ∈ φ.atoms, V₁ w a = V₂ w a) :
    ∀ w, evalFinModel R V₁ w φ = evalFinModel R V₂ w φ := by
  induction φ with
  | atom a => intro w; exact h w a (by simp [ModalForm.atoms])
  | bot => intro _; rfl
  | imp p q ihp ihq =>
    intro w
    simp only [evalFinModel,
      ihp (fun u a ha => h u a (by simp [ModalForm.atoms, ha])) w,
      ihq (fun u a ha => h u a (by simp [ModalForm.atoms, ha])) w]
  | box p ih =>
    intro w
    simp only [evalFinModel]
    congr 1; funext v
    rw [ih h v]

private def isGLRel {n : ℕ} (R : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => !R i i) &&
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      (List.finRange n).all fun k => !(R i j && R j k) || R i k

private theorem isGLRel_iff {n : ℕ} (R : Fin n → Fin n → Bool) :
    isGLRel R = true ↔
      (∀ i, R i i = false) ∧ (∀ i j k, R i j = true → R j k = true → R i k = true) := by
  simp only [isGLRel, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', Bool.or_eq_true, Bool.and_eq_false_iff]
  constructor
  · rintro ⟨hirr, htr⟩
    refine ⟨hirr, fun i j k hij hjk => ?_⟩
    rcases htr i j k with (h | h) | h
    · rw [hij] at h; cases h
    · rw [hjk] at h; cases h
    · exact h
  · rintro ⟨hirr, htr⟩
    refine ⟨hirr, fun i j k => ?_⟩
    cases hij : R i j
    · exact Or.inl (Or.inl rfl)
    · cases hjk : R j k
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (htr i j k hij hjk)

private def finCountermodelAt (n : ℕ) (as : List α) (φ : ModalForm α) : Bool :=
  decide (∃ (R : Fin n → Fin n → Bool) (V : Fin n → Fin as.length → Bool) (w : Fin n),
    isGLRel R = true ∧
    evalFinModel R (fun u a =>
      let idx := as.idxOf a
      if h : idx < as.length then V u ⟨idx, h⟩ else false) w φ = false)

/-- Computable decision procedure for Gödel–Löb provability logic `GL`: returns `true` iff
no finite irreflexive transitive Kripke model up to the canonical size bound `2^|subformulas φ|`
falsifies `φ`. -/
def decideGL (φ : ModalForm α) : Bool :=
  let as := φ.atoms.dedup
  let maxN := 2 ^ φ.subformulas.card
  !((List.range (maxN + 1)).any fun n => finCountermodelAt n as φ)

omit [DecidableEq α] in
private theorem forces_iff_evalFinModel {n : ℕ} (R : Fin n → Fin n → Bool)
    (V : Fin n → α → Bool) (hR : isGLRel R = true) (φ : ModalForm α) :
    let F : FiniteGLFrame.{0} :=
      { W := Fin n
        R := fun i j => R i j = true
        irrefl := fun i hi => by rw [(isGLRel_iff R).mp hR |>.1 i] at hi; cases hi
        trans := (isGLRel_iff R).mp hR |>.2 }
    ∀ w, forces ⟨F, fun i a => V i a = true⟩ w φ ↔ evalFinModel R V w φ = true := by
  intro F
  induction φ with
  | atom a => intro w; rfl
  | bot => intro w; simp [forces, evalFinModel]
  | imp p q ihp ihq =>
    intro w
    simp only [forces, evalFinModel, ihp w, ihq w, Bool.or_eq_true, Bool.not_eq_true']
    cases evalFinModel R V w p <;> cases evalFinModel R V w q <;> decide
  | box p ih =>
    intro w
    simp only [forces, evalFinModel, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h v
      cases hrv : R w v
      · exact Or.inl rfl
      · exact Or.inr ((ih v).mp (h v hrv))
    · intro h v hrv
      rcases h v with h1 | h2
      · rw [hrv] at h1; cases h1
      · exact (ih v).mpr h2

/-- **Decidability of `GL`:** `decideGL φ = true` if and only if `⊢_GL φ`. -/
theorem decideGL_iff_derivable (φ : ModalForm α) : decideGL φ = true ↔ (⊢_GL φ) := by
  constructor
  · intro hdec
    by_contra hnot
    obtain ⟨M, w₀, hcard, hnf⟩ := gl_complete_finite φ hnot
    classical
    let n := Fintype.card M.frame.W
    let e := Fintype.equivFin M.frame.W
    let as := φ.atoms.dedup
    let R : Fin n → Fin n → Bool := fun i j => decide (M.frame.R (e.symm i) (e.symm j))
    let V : Fin n → Fin as.length → Bool := fun i k =>
      decide (M.val (e.symm i) (as[k.1]'k.2))
    have hR : isGLRel R = true := (isGLRel_iff R).mpr
      ⟨fun i => by simp [R, M.frame.irrefl],
       fun i j k hij hjk => by
         simp only [R, decide_eq_true_eq] at hij hjk ⊢
         exact M.frame.trans _ _ _ hij hjk⟩
    let Vfull : Fin n → α → Bool := fun i a => decide (M.val (e.symm i) a)
    let Vres : Fin n → α → Bool := fun u a =>
      let idx := as.idxOf a
      if h : idx < as.length then V u ⟨idx, h⟩ else false
    have hVeq : ∀ u, ∀ a ∈ φ.atoms, Vres u a = Vfull u a := by
      intro u a ha
      have ha_as : a ∈ as := List.mem_dedup.mpr ha
      have hidx : as.idxOf a < as.length := List.idxOf_lt_length_of_mem ha_as
      simp only [Vres, Vfull, V, hidx, ↓reduceDIte, List.getElem_idxOf]
    have hforces_iso : ∀ (ψ : ModalForm α) (u : M.frame.W),
        forces M u ψ ↔ evalFinModel R Vfull (e u) ψ = true := by
      intro ψ
      induction ψ with
      | atom a => intro u; simp [forces, evalFinModel, Vfull]
      | bot => intro u; simp [forces, evalFinModel]
      | imp p q ihp ihq =>
        intro u
        simp only [forces, evalFinModel, ihp u, ihq u, Bool.or_eq_true, Bool.not_eq_true']
        cases evalFinModel R Vfull (e u) p <;> cases evalFinModel R Vfull (e u) q <;> decide
      | box p ih =>
        intro u
        simp only [forces, evalFinModel, List.all_eq_true, List.mem_finRange, true_implies,
          Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · intro h v
          cases hrv : R (e u) v
          · exact Or.inl rfl
          · right
            have hrel : M.frame.R u (e.symm v) := by
              simpa [R] using of_decide_eq_true hrv
            have := (ih (e.symm v)).mp (h (e.symm v) hrel)
            simpa using this
        · intro h v huv
          rcases h (e v) with h1 | h2
          · exfalso
            have : R (e u) (e v) = true := by simpa [R] using huv
            rw [this] at h1; cases h1
          · exact (ih v).mpr h2
    have hfeval : evalFinModel R Vres (e w₀) φ = false := by
      rw [evalFinModel_congr R φ hVeq (e w₀)]
      cases h : evalFinModel R Vfull (e w₀) φ with
      | false => rfl
      | true => exact False.elim (hnf ((hforces_iso φ w₀).mpr h))
    have hcm : finCountermodelAt n as φ = true := by
      simp only [finCountermodelAt, decide_eq_true_eq]
      exact ⟨R, V, e w₀, hR, hfeval⟩
    have hn_mem : n ∈ List.range (2 ^ φ.subformulas.card + 1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le hcard)
    simp only [decideGL, Bool.not_eq_true', List.any_eq_false] at hdec
    have hfalse := hdec n hn_mem
    rw [hcm] at hfalse
    exact hfalse rfl
  · intro hder
    simp only [decideGL, Bool.not_eq_true', List.any_eq_false]
    intro n _ hcm
    simp only [finCountermodelAt, decide_eq_true_eq] at hcm
    rcases hcm with ⟨R, V, w, hR, hfeval⟩
    let Vres : Fin n → α → Bool := fun u a =>
      let idx := φ.atoms.dedup.idxOf a
      if h : idx < φ.atoms.dedup.length then V u ⟨idx, h⟩ else false
    let F : FiniteGLFrame.{0} :=
      { W := Fin n
        R := fun i j => R i j = true
        irrefl := fun i hi => by rw [(isGLRel_iff R).mp hR |>.1 i] at hi; cases hi
        trans := (isGLRel_iff R).mp hR |>.2 }
    have hs := gl_sound hder ⟨F, fun i a => Vres i a = true⟩ w
    have ht := (forces_iff_evalFinModel R Vres hR φ w).mp hs
    rw [hfeval] at ht
    cases ht

end FiniteCompleteness

/-! ### 6. Constructive de Jongh–Sambin Modal Fixed-Point Theorem -/

section ModalFixedPoint

variable {α : Type*} [DecidableEq α]

/-- Congruence of `□⁺(a ⟷ b)` under arbitrary substitution into any formula `γ`. -/
theorem gl_subst_iff (x : α) (a b : ModalForm α) (γ : ModalForm α) :
    ⊢_GL (□⁺(a ⟷ b) ⟶ (γ.subst x a ⟷ γ.subst x b)) := by
  induction γ with
  | atom v =>
    by_cases hv : v = x
    · subst hv; simp only [ModalForm.subst, ↓reduceIte]; gl_taut
    · simp only [ModalForm.subst, hv, ↓reduceIte]; gl_taut
  | bot => simp only [ModalForm.subst]; gl_taut
  | imp p q ihp ihq =>
    have ht : ⊢_GL ((□⁺(a ⟷ b) ⟶ (p.subst x a ⟷ p.subst x b)) ⟶
        (□⁺(a ⟷ b) ⟶ (q.subst x a ⟷ q.subst x b)) ⟶
        (□⁺(a ⟷ b) ⟶ ((p.subst x a ⟶ q.subst x a) ⟷ (p.subst x b ⟶ q.subst x b)))) := by
      gl_taut
    exact .mp (.mp ht ihp) ihq
  | box p ih =>
    have h1 : ⊢_GL (□(□⁺(a ⟷ b)) ⟶ □(p.subst x a ⟷ p.subst x b)) := gl_box_mono ih
    have h2 : ⊢_GL (□⁺(a ⟷ b) ⟶ □(□⁺(a ⟷ b))) := gl_boxPlus_box (a ⟷ b)
    exact gl_comp (gl_comp h2 h1) (gl_box_iff (p.subst x a) (p.subst x b))

/-- Strengthened congruence when `γ` is modalized in `x`: `□(a ⟷ b)` alone suffices. -/
theorem gl_subst_iff_modalized (x : α) (a b : ModalForm α) (γ : ModalForm α)
    (hmod : γ.IsModalizedIn x = true) :
    ⊢_GL (□(a ⟷ b) ⟶ (γ.subst x a ⟷ γ.subst x b)) := by
  induction γ with
  | atom v =>
    simp only [ModalForm.IsModalizedIn, bne_iff_ne] at hmod
    simp only [ModalForm.subst, hmod, ↓reduceIte]; gl_taut
  | bot => simp only [ModalForm.subst]; gl_taut
  | imp p q ihp ihq =>
    simp only [ModalForm.IsModalizedIn, Bool.and_eq_true] at hmod
    have ht : ⊢_GL ((□(a ⟷ b) ⟶ (p.subst x a ⟷ p.subst x b)) ⟶
        (□(a ⟷ b) ⟶ (q.subst x a ⟷ q.subst x b)) ⟶
        (□(a ⟷ b) ⟶ ((p.subst x a ⟶ q.subst x a) ⟷ (p.subst x b ⟶ q.subst x b)))) := by
      gl_taut
    exact .mp (.mp ht (ihp hmod.1)) (ihq hmod.2)
  | box p _ =>
    have h1 : ⊢_GL (□(a ⟷ b) ⟶ □(□⁺(a ⟷ b))) := gl_box_boxPlus (a ⟷ b)
    have h2 : ⊢_GL (□(□⁺(a ⟷ b)) ⟶ □(p.subst x a ⟷ p.subst x b)) :=
      gl_box_mono (gl_subst_iff x a b p)
    exact gl_comp (gl_comp h1 h2) (gl_box_iff (p.subst x a) (p.subst x b))

/-- **Object-level Uniqueness of Modal Fixed Points (`□⁺` form, Boolos Ch. 8 / Bárász et al.
Thm 4.3):** for any formula `φ` modalized in `x`, any two `□⁺`-fixed points of `φ` are
`GL`-provably equivalent (even under `□⁺`). Note that `□⁺` is sharp and cannot be dropped
(see `gl_modal_fixed_point_unique_needs_boxPlus`). -/
theorem gl_modal_fixed_point_unique_boxPlus {x : α} {φ p q : ModalForm α}
    (hmod : φ.IsModalizedIn x = true) :
    ⊢_GL (□⁺(p ⟷ φ.subst x p) ⟶ □⁺(q ⟷ φ.subst x q) ⟶ □⁺(p ⟷ q)) := by
  let H := □⁺(p ⟷ φ.subst x p) ⋀ □⁺(q ⟷ φ.subst x q)
  have hcong := gl_subst_iff_modalized x p q φ hmod
  have hstep1 : ⊢_GL (H ⟶ (□(p ⟷ q) ⟶ (p ⟷ q))) := by
    have ht : ⊢_GL ((□(p ⟷ q) ⟶ (φ.subst x p ⟷ φ.subst x q)) ⟶
        H ⟶ (□(p ⟷ q) ⟶ (p ⟷ q))) := by dsimp only [H]; gl_taut
    exact .mp ht hcong
  have hHbox : ⊢_GL (H ⟶ □H) := by
    have h1 := gl_boxPlus_box (p ⟷ φ.subst x p)
    have h2 := gl_boxPlus_box (q ⟷ φ.subst x q)
    have h3 : ⊢_GL (H ⟶ (□(□⁺(p ⟷ φ.subst x p)) ⋀ □(□⁺(q ⟷ φ.subst x q)))) := by
      have ht : ⊢_GL ((□⁺(p ⟷ φ.subst x p) ⟶ □(□⁺(p ⟷ φ.subst x p))) ⟶
          (□⁺(q ⟷ φ.subst x q) ⟶ □(□⁺(q ⟷ φ.subst x q))) ⟶
          H ⟶ (□(□⁺(p ⟷ φ.subst x p)) ⋀ □(□⁺(q ⟷ φ.subst x q)))) := by
        dsimp only [H]; gl_taut
      exact .mp (.mp ht h1) h2
    exact gl_comp h3 (gl_box_conj _ _)
  have hbox_pq : ⊢_GL (H ⟶ □(p ⟷ q)) :=
    gl_comp (gl_comp hHbox (gl_box_mono hstep1)) (.ax_L (p ⟷ q))
  have hpq : ⊢_GL (H ⟶ (p ⟷ q)) := gl_mp_under hstep1 hbox_pq
  have hboth : ⊢_GL (H ⟶ □⁺(p ⟷ q)) := by
    have ht : ⊢_GL ((H ⟶ (p ⟷ q)) ⟶ (H ⟶ □(p ⟷ q)) ⟶ (H ⟶ □⁺(p ⟷ q))) := by gl_taut
    exact .mp (.mp ht hpq) hbox_pq
  exact .mp (by dsimp only [H]; gl_taut : ⊢_GL ((H ⟶ □⁺(p ⟷ q)) ⟶
      □⁺(p ⟷ φ.subst x p) ⟶ □⁺(q ⟷ φ.subst x q) ⟶ □⁺(p ⟷ q))) hboth

/-- **Uniqueness of Modal Fixed Points (`gl_modal_fixed_point_unique`):** object-level `GL`
uniqueness under `□⁺`. -/
theorem gl_modal_fixed_point_unique {x : α} {φ p q : ModalForm α}
    (hmod : φ.IsModalizedIn x = true) :
    ⊢_GL (□⁺(p ⟷ φ.subst x p) ⟶ □⁺(q ⟷ φ.subst x q) ⟶ (p ⟷ q)) :=
  .mp (by gl_taut) (gl_modal_fixed_point_unique_boxPlus (p := p) (q := q) hmod)

/-- **Admissible-rule Uniqueness of Modal Fixed Points:** if `⊢_GL (p ⟷ φ[x := p])` and
`⊢_GL (q ⟷ φ[x := q])` for `φ` modalized in `x`, then `⊢_GL (p ⟷ q)`. -/
theorem gl_modal_fixed_point_unique_rule {x : α} {φ p q : ModalForm α}
    (hmod : φ.IsModalizedIn x = true)
    (hp : ⊢_GL (p ⟷ φ.subst x p)) (hq : ⊢_GL (q ⟷ φ.subst x q)) :
    ⊢_GL (p ⟷ q) :=
  .mp (.mp (gl_modal_fixed_point_unique hmod) (gl_conj_intro hp (.nec hp)))
    (gl_conj_intro hq (.nec hq))

/-- Top-level boxed subformulas (outside outer boxes) containing atom `x`. -/
private def topBoxesWith (x : α) : ModalForm α → List (ModalForm α)
  | .atom _ => []
  | .bot => []
  | .imp p q => topBoxesWith x p ++ topBoxesWith x q
  | .box t => if t.HasAtom x then [t] else []

/-- Replace every top-level occurrence (outside outer boxes) of `□t` by `r`. -/
private def substTopBox (t r : ModalForm α) : ModalForm α → ModalForm α
  | .atom a => .atom a
  | .bot => .bot
  | .imp p q => .imp (substTopBox t r p) (substTopBox t r q)
  | .box u => if u = t then r else .box u

private theorem not_hasAtom_of_topBoxesWith_nil {x : α} {φ : ModalForm α}
    (hmod : φ.IsModalizedIn x = true) (hnil : topBoxesWith x φ = []) :
    φ.HasAtom x = false := by
  induction φ with
  | atom a =>
    simp only [ModalForm.IsModalizedIn, bne_iff_ne] at hmod
    simp [ModalForm.HasAtom, hmod]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [ModalForm.IsModalizedIn, Bool.and_eq_true] at hmod
    simp only [topBoxesWith, List.append_eq_nil_iff] at hnil
    simp [ModalForm.HasAtom, ihp hmod.1 hnil.1, ihq hmod.2 hnil.2]
  | box t _ =>
    simp only [topBoxesWith] at hnil
    cases ht : t.HasAtom x
    · simpa [ModalForm.HasAtom] using ht
    · simp [ht] at hnil

private theorem topBoxesWith_of_not_hasAtom {x : α} {r : ModalForm α}
    (hr : r.HasAtom x = false) : topBoxesWith x r = [] := by
  induction r with
  | atom _ | bot => rfl
  | imp p q ihp ihq =>
    simp only [ModalForm.HasAtom, Bool.or_eq_false_iff] at hr
    simp [topBoxesWith, ihp hr.1, ihq hr.2]
  | box t _ =>
    simp only [ModalForm.HasAtom] at hr
    simp [topBoxesWith, hr]

private theorem isModalizedIn_of_not_hasAtom {x : α} {r : ModalForm α}
    (hr : r.HasAtom x = false) : r.IsModalizedIn x = true := by
  induction r with
  | atom a =>
    simp only [ModalForm.HasAtom, beq_eq_false_iff_ne] at hr
    simp [ModalForm.IsModalizedIn, hr]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [ModalForm.HasAtom, Bool.or_eq_false_iff] at hr
    simp [ModalForm.IsModalizedIn, ihp hr.1, ihq hr.2]
  | box _ _ => rfl

private theorem isModalizedIn_substTopBox {x : α} {t r φ : ModalForm α}
    (hmod : φ.IsModalizedIn x = true) (hr : r.HasAtom x = false) :
    (substTopBox t r φ).IsModalizedIn x = true := by
  induction φ with
  | atom _ | bot => exact hmod
  | imp p q ihp ihq =>
    simp only [ModalForm.IsModalizedIn, Bool.and_eq_true] at hmod
    simp [substTopBox, ModalForm.IsModalizedIn, ihp hmod.1, ihq hmod.2]
  | box u _ =>
    simp only [substTopBox]
    split_ifs
    · exact isModalizedIn_of_not_hasAtom hr
    · rfl

private theorem mem_topBoxesWith_substTopBox {x : α} {t r φ u : ModalForm α}
    (hr : r.HasAtom x = false)
    (hu : u ∈ topBoxesWith x (substTopBox t r φ)) :
    u ∈ topBoxesWith x φ ∧ u ≠ t := by
  induction φ with
  | atom _ | bot => simp [substTopBox, topBoxesWith] at hu
  | imp p q ihp ihq =>
    simp only [substTopBox, topBoxesWith, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact ⟨Or.inl (ihp h).1, (ihp h).2⟩
    · exact ⟨Or.inr (ihq h).1, (ihq h).2⟩
  | box w _ =>
    simp only [substTopBox] at hu
    split_ifs at hu with hwt
    · rw [topBoxesWith_of_not_hasAtom hr] at hu; cases hu
    · simp only [topBoxesWith] at hu ⊢
      split_ifs at hu with hw
      · simp only [List.mem_singleton] at hu
        subst hu
        exact ⟨by simp [hw], hwt⟩
      · cases hu

private theorem topBoxes_card_lt {x : α} {t r φ : ModalForm α}
    (ht : t ∈ topBoxesWith x φ) (hr : r.HasAtom x = false) :
    (topBoxesWith x (substTopBox t r φ)).toFinset.card < (topBoxesWith x φ).toFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact (mem_topBoxesWith_substTopBox hr hu).1
  · intro heq
    have ht' : t ∈ (topBoxesWith x (substTopBox t r φ)).toFinset := by
      rw [heq, List.mem_toFinset]; exact ht
    exact (mem_topBoxesWith_substTopBox hr (List.mem_toFinset.mp ht')).2 rfl

private theorem gl_substTopBox_congr {x : α} (t r₁ r₂ φ p : ModalForm α)
    (hmod : φ.IsModalizedIn x = true)
    (hr₁ : r₁.HasAtom x = false) (hr₂ : r₂.HasAtom x = false) :
    ⊢_GL ((r₁ ⟷ r₂) ⟶
      ((substTopBox t r₁ φ).subst x p ⟷ (substTopBox t r₂ φ).subst x p)) := by
  induction φ with
  | atom a =>
    simp only [ModalForm.IsModalizedIn, bne_iff_ne] at hmod
    simp only [substTopBox, ModalForm.subst, hmod, ↓reduceIte]; gl_taut
  | bot => simp only [substTopBox, ModalForm.subst]; gl_taut
  | imp u w ihu ihw =>
    simp only [ModalForm.IsModalizedIn, Bool.and_eq_true] at hmod
    have ht : ⊢_GL (((r₁ ⟷ r₂) ⟶
          ((substTopBox t r₁ u).subst x p ⟷ (substTopBox t r₂ u).subst x p)) ⟶
        ((r₁ ⟷ r₂) ⟶
          ((substTopBox t r₁ w).subst x p ⟷ (substTopBox t r₂ w).subst x p)) ⟶
        ((r₁ ⟷ r₂) ⟶
          (((substTopBox t r₁ u).subst x p ⟶ (substTopBox t r₁ w).subst x p) ⟷
           ((substTopBox t r₂ u).subst x p ⟶ (substTopBox t r₂ w).subst x p)))) := by
      gl_taut
    exact .mp (.mp ht (ihu hmod.1)) (ihw hmod.2)
  | box u _ =>
    simp only [substTopBox]
    split_ifs
    · rw [ModalForm.subst_of_not_hasAtom hr₁, ModalForm.subst_of_not_hasAtom hr₂]
      exact gl_id (r₁ ⟷ r₂)
    · simp only [ModalForm.subst]; gl_taut

private theorem gl_substTopBox_vs_orig {x : α} (t r φ p : ModalForm α)
    (hmod : φ.IsModalizedIn x = true) (hr : r.HasAtom x = false) :
    ⊢_GL ((r ⟷ □(t.subst x p)) ⟶
      ((substTopBox t r φ).subst x p ⟷ φ.subst x p)) := by
  induction φ with
  | atom a =>
    simp only [ModalForm.IsModalizedIn, bne_iff_ne] at hmod
    simp only [substTopBox, ModalForm.subst, hmod, ↓reduceIte]; gl_taut
  | bot => simp only [substTopBox, ModalForm.subst]; gl_taut
  | imp u w ihu ihw =>
    simp only [ModalForm.IsModalizedIn, Bool.and_eq_true] at hmod
    have ht : ⊢_GL (((r ⟷ □(t.subst x p)) ⟶
          ((substTopBox t r u).subst x p ⟷ u.subst x p)) ⟶
        ((r ⟷ □(t.subst x p)) ⟶
          ((substTopBox t r w).subst x p ⟷ w.subst x p)) ⟶
        ((r ⟷ □(t.subst x p)) ⟶
          (((substTopBox t r u).subst x p ⟶ (substTopBox t r w).subst x p) ⟷
           (u.subst x p ⟶ w.subst x p)))) := by
      gl_taut
    exact .mp (.mp ht (ihu hmod.1)) (ihw hmod.2)
  | box u _ =>
    simp only [substTopBox]
    split_ifs with hut
    · subst hut
      rw [ModalForm.subst_of_not_hasAtom hr]
      exact gl_id (r ⟷ □(u.subst x p))
    · simp only [ModalForm.subst]; gl_taut

/-- Auxiliary recursion for `modalFixedPoint` bounded by fuel `n` (number of distinct top-level
boxed subformulas containing `x`). -/
private def modalFixedPointAux (x : α) : ℕ → ModalForm α → ModalForm α
  | 0, φ => φ
  | n + 1, φ =>
    match topBoxesWith x φ with
    | [] => φ
    | t :: _ =>
      let φ₁ := substTopBox t ModalForm.top φ
      let a := modalFixedPointAux x n φ₁
      let β := □(t.subst x a)
      let φ₂ := substTopBox t β φ
      modalFixedPointAux x n φ₂

/-- **Constructive de Jongh–Sambin Modal Fixed-Point Operator:** given an atom `x` and a formula
`φ` modalized in `x`, computes an explicit `x`-free formula `ψ` satisfying
`⊢_GL (ψ ⟷ φ.subst x ψ)`. -/
def modalFixedPoint (x : α) (φ : ModalForm α) : ModalForm α :=
  modalFixedPointAux x (topBoxesWith x φ).toFinset.card φ

private theorem modalFixedPointAux_spec (x : α) :
    ∀ (n : ℕ) (φ : ModalForm α),
      φ.IsModalizedIn x = true →
      (topBoxesWith x φ).toFinset.card ≤ n →
      (modalFixedPointAux x n φ).HasAtom x = false ∧
      (⊢_GL (modalFixedPointAux x n φ ⟷ φ.subst x (modalFixedPointAux x n φ))) := by
  intro n
  induction n with
  | zero =>
    intro φ hmod hcard
    have hnil : topBoxesWith x φ = [] := by
      cases h : topBoxesWith x φ with
      | nil => rfl
      | cons t rest =>
        have hpos : 0 < (topBoxesWith x φ).toFinset.card :=
          Finset.card_pos.mpr ⟨t, List.mem_toFinset.mpr (by simp [h])⟩
        omega
    have hno := not_hasAtom_of_topBoxesWith_nil hmod hnil
    refine ⟨hno, ?_⟩
    simp only [modalFixedPointAux, ModalForm.subst_of_not_hasAtom hno]
    exact gl_iff_refl φ
  | succ n ih =>
    intro φ hmod hcard
    simp only [modalFixedPointAux]
    cases htb : topBoxesWith x φ with
    | nil =>
      have hno := not_hasAtom_of_topBoxesWith_nil hmod htb
      refine ⟨hno, ?_⟩
      rw [ModalForm.subst_of_not_hasAtom hno]
      exact gl_iff_refl φ
    | cons t rest =>
      have ht_mem : t ∈ topBoxesWith x φ := by simp [htb]
      have htop_no : (ModalForm.top : ModalForm α).HasAtom x = false := rfl
      let φ₁ := substTopBox t ModalForm.top φ
      have hmod₁ : φ₁.IsModalizedIn x = true := isModalizedIn_substTopBox hmod htop_no
      have hcard₁ : (topBoxesWith x φ₁).toFinset.card ≤ n :=
        Nat.lt_succ_iff.mp ((topBoxes_card_lt ht_mem htop_no).trans_le hcard)
      obtain ⟨ha_no, ha_fix⟩ := ih φ₁ hmod₁ hcard₁
      let a := modalFixedPointAux x n φ₁
      let β := □(t.subst x a)
      have hβ_no : β.HasAtom x = false := by
        simpa [β, ModalForm.HasAtom] using ModalForm.hasAtom_subst_of_not_hasAtom (φ := t) ha_no
      let φ₂ := substTopBox t β φ
      have hmod₂ : φ₂.IsModalizedIn x = true := isModalizedIn_substTopBox hmod hβ_no
      have hcard₂ : (topBoxesWith x φ₂).toFinset.card ≤ n :=
        Nat.lt_succ_iff.mp ((topBoxes_card_lt ht_mem hβ_no).trans_le hcard)
      obtain ⟨hp_no, hp_fix⟩ := ih φ₂ hmod₂ hcard₂
      let p := modalFixedPointAux x n φ₂
      refine ⟨hp_no, ?_⟩
      -- Step 1: `⊢_GL (β ⟶ □⁺(β ⟷ ⊤))` via `gl_four`
      have hβ_top : ⊢_GL (β ⟶ □⁺(β ⟷ ModalForm.top)) := by
        have h1 : ⊢_GL (β ⟶ □β) := gl_four (t.subst x a)
        have h2 : ⊢_GL (β ⟶ (β ⟷ ModalForm.top)) := by gl_taut
        have h3 : ⊢_GL (□β ⟶ □(β ⟷ ModalForm.top)) := gl_box_mono h2
        have h4 : ⊢_GL (β ⟶ □(β ⟷ ModalForm.top)) := gl_comp h1 h3
        have ht : ⊢_GL ((β ⟶ (β ⟷ ModalForm.top)) ⟶ (β ⟶ □(β ⟷ ModalForm.top)) ⟶
            (β ⟶ □⁺(β ⟷ ModalForm.top))) := by gl_taut
        exact .mp (.mp ht h2) h4
      -- Step 2: `⊢_GL (β ⟶ □⁺(p ⟷ φ₁[p]))`
      have hcongr_p : ⊢_GL ((β ⟷ ModalForm.top) ⟶ (φ₂.subst x p ⟷ φ₁.subst x p)) :=
        gl_substTopBox_congr t β ModalForm.top φ p hmod hβ_no htop_no
      have hcongr_box : ⊢_GL (□(β ⟷ ModalForm.top) ⟶ □(φ₂.subst x p ⟷ φ₁.subst x p)) :=
        gl_box_mono hcongr_p
      have hp_box : ⊢_GL (□(p ⟷ φ₂.subst x p)) := .nec hp_fix
      have hp_eq₁_now : ⊢_GL (β ⟶ (p ⟷ φ₁.subst x p)) := by
        have h1 : ⊢_GL (β ⟶ (φ₂.subst x p ⟷ φ₁.subst x p)) :=
          gl_comp (by gl_taut : ⊢_GL (β ⟶ (β ⟷ ModalForm.top))) hcongr_p
        have ht : ⊢_GL ((p ⟷ φ₂.subst x p) ⟶ (β ⟶ (φ₂.subst x p ⟷ φ₁.subst x p)) ⟶
            (β ⟶ (p ⟷ φ₁.subst x p))) := by gl_taut
        exact .mp (.mp ht hp_fix) h1
      have hp_eq₁_box : ⊢_GL (β ⟶ □(p ⟷ φ₁.subst x p)) := by
        have h1 : ⊢_GL (β ⟶ □(φ₂.subst x p ⟷ φ₁.subst x p)) :=
          gl_comp (gl_comp hβ_top (by gl_taut : ⊢_GL (□⁺(β ⟷ ModalForm.top) ⟶
            □(β ⟷ ModalForm.top)))) hcongr_box
        have h2 : ⊢_GL ((p ⟷ φ₂.subst x p) ⟶ (φ₂.subst x p ⟷ φ₁.subst x p) ⟶
            (p ⟷ φ₁.subst x p)) := by gl_taut
        have h3 : ⊢_GL (□(φ₂.subst x p ⟷ φ₁.subst x p) ⟶ □(p ⟷ φ₁.subst x p)) :=
          .mp (.ax_K _ _) (.mp (.mp (.ax_K _ _) (.nec h2)) hp_box)
        exact gl_comp h1 h3
      have hp_eq₁_bp : ⊢_GL (β ⟶ □⁺(p ⟷ φ₁.subst x p)) := by
        have ht : ⊢_GL ((β ⟶ (p ⟷ φ₁.subst x p)) ⟶ (β ⟶ □(p ⟷ φ₁.subst x p)) ⟶
            (β ⟶ □⁺(p ⟷ φ₁.subst x p))) := by gl_taut
        exact .mp (.mp ht hp_eq₁_now) hp_eq₁_box
      -- Step 3: by fixed-point uniqueness on `φ₁`, `⊢_GL (β ⟶ □⁺(p ⟷ a))`
      have huniq : ⊢_GL (□⁺(p ⟷ φ₁.subst x p) ⟶ □⁺(p ⟷ a)) :=
        .mp (gl_flip (gl_modal_fixed_point_unique_boxPlus (p := p) (q := a) hmod₁))
          (gl_conj_intro ha_fix (.nec ha_fix))
      have hβ_pa : ⊢_GL (β ⟶ □⁺(p ⟷ a)) := gl_comp hp_eq₁_bp huniq
      -- Step 4: congruence on `t` gives `⊢_GL (β ⟶ (t[p] ⟷ t[a]))`
      have hβ_t : ⊢_GL (β ⟶ (t.subst x p ⟷ t.subst x a)) :=
        gl_comp hβ_pa (gl_subst_iff x p a t)
      -- Step 5: `⊢_GL (β ⟶ □(t[p]))`
      have hfwd : ⊢_GL (β ⟶ □(t.subst x p)) := by
        have h1 : ⊢_GL (β ⟶ □(t.subst x p ⟷ t.subst x a)) :=
          gl_comp (gl_four (t.subst x a)) (gl_box_mono hβ_t)
        have h2 : ⊢_GL (□(t.subst x p ⟷ t.subst x a) ⟶ (□(t.subst x a) ⟶ □(t.subst x p))) :=
          gl_comp (gl_box_iff (t.subst x p) (t.subst x a)) (by gl_taut)
        exact gl_mp_under (gl_comp h1 h2) (gl_id β)
      -- Step 6: `⊢_GL (□(t[p]) ⟶ β)` via Löb's axiom `ax_L (t[a])`
      have hbwd : ⊢_GL (□(t.subst x p) ⟶ β) := by
        have h1 : ⊢_GL (t.subst x p ⟶ (β ⟶ t.subst x a)) :=
          .mp (by gl_taut : ⊢_GL ((β ⟶ (t.subst x p ⟷ t.subst x a)) ⟶
              (t.subst x p ⟶ (β ⟶ t.subst x a)))) hβ_t
        exact gl_comp (gl_box_mono h1) (.ax_L (t.subst x a))
      -- Step 7: `⊢_GL (β ⟷ □(t[p]))` yields `⊢_GL (p ⟷ φ[p])`
      have hβ_iff : ⊢_GL (β ⟷ □(t.subst x p)) := gl_iff_intro hfwd hbwd
      have hφ₂_φ : ⊢_GL (φ₂.subst x p ⟷ φ.subst x p) :=
        .mp (gl_substTopBox_vs_orig t β φ p hmod hβ_no) hβ_iff
      exact gl_iff_trans hp_fix hφ₂_φ

/-- **de Jongh–Sambin Modal Fixed-Point Theorem (Existence):** if `φ` is modalized in `x`,
then `ψ := modalFixedPoint x φ` is free of `x` and satisfies `⊢_GL (ψ ⟷ φ.subst x ψ)`. -/
theorem gl_modal_fixed_point {x : α} {φ : ModalForm α} (hmod : φ.IsModalizedIn x = true) :
    (modalFixedPoint x φ).HasAtom x = false ∧
    (⊢_GL (modalFixedPoint x φ ⟷ φ.subst x (modalFixedPoint x φ))) :=
  modalFixedPointAux_spec x (topBoxesWith x φ).toFinset.card φ hmod le_rfl

end ModalFixedPoint

/-! ### 7. Sharpness Countermodels & 2026 `FairBot` Equivalence Corollaries -/

/-- One-world irreflexive frame (`W = Unit`, `R = ∅`) for sharpness counterexamples. -/
private def oneWorldFrame : FiniteGLFrame.{0} where
  W := Unit
  R _ _ := False
  irrefl _ h := h
  trans _ _ _ h _ := h

/-- Two-world strict chain `0 → 1` (`Fin 2`, `R i j ↔ i < j`) for sharpness counterexamples. -/
private def twoWorldChain : FiniteGLFrame.{0} where
  W := Fin 2
  R i j := i.val < j.val
  irrefl w h := Nat.lt_irrefl w.val h
  trans _ _ _ h1 h2 := Nat.lt_trans h1 h2

/-- **Sharpness countermodel 1:** reflection `□p ⟶ p` is NOT derivable in `GL`. -/
theorem gl_not_derivable_reflection (a : ℕ) : ¬ (⊢_GL (□(.atom a) ⟶ .atom a)) := by
  intro h
  have hs := gl_sound h ⟨oneWorldFrame, fun _ _ => False⟩ ()
  exact hs (fun _ hv => False.elim hv)

/-- **Sharpness countermodel 2:** consistency `◇⊤` is NOT derivable in `GL` (modal G2). -/
theorem gl_not_derivable_consistency : ¬ (⊢_GL (◇(ModalForm.top : ModalForm ℕ))) := by
  intro h
  have hs := gl_sound h ⟨oneWorldFrame, fun _ _ => False⟩ ()
  exact hs (fun _ hv => False.elim hv)

/-- **Sharpness countermodel 3:** `□⁺` cannot be dropped from object-level modal fixed-point
uniqueness (`((p ⟷ □p) ⟶ (q ⟷ □q) ⟶ (p ⟷ q))` is NOT a theorem of `GL`). -/
theorem gl_modal_fixed_point_unique_needs_boxPlus :
    ¬ (⊢_GL ((.atom 0 ⟷ □(.atom 0)) ⟶ (.atom 1 ⟷ □(.atom 1)) ⟶ (.atom 0 ⟷ .atom 1))) := by
  intro h
  let M : FiniteGLModel ℕ :=
    { frame := twoWorldChain
      val := fun _ a => a = 0 }
  have hs := gl_sound h M (0 : Fin 2)
  have hp : forces M (0 : Fin 2) (.atom 0 ⟷ □(.atom 0)) := by
    intro hne
    exact hne (fun _ _ _ => rfl) (fun _ => rfl)
  have hq : forces M (0 : Fin 2) (.atom 1 ⟷ □(.atom 1)) := by
    intro hne
    exact hne
      (fun h1 => by cases h1)
      (fun hbox => by
        have h1 : (1 : ℕ) = 0 := hbox (1 : Fin 2) Nat.zero_lt_one
        cases h1)
  have hpq := hs hp hq
  exact hpq (fun h01 => by
    have : (1 : ℕ) = 0 := h01 rfl
    cases this)

/-- **Bárász et al. (2014) Theorem 3.1 in `GL`:** two `FairBot` modal equations `a ⟷ □b` and
`b ⟷ □a` yield mutual cooperation `⊢_GL (a ⋀ b)`. -/
theorem fairBot_self_coop_gl {α : Type*} {a b : ModalForm α}
    (ha : ⊢_GL (a ⟷ □b)) (hb : ⊢_GL (b ⟷ □a)) :
    ⊢_GL (a ⋀ b) := by
  have h1 : ⊢_GL (□(a ⋀ b) ⟶ □b) := gl_box_mono (by gl_taut)
  have h2 : ⊢_GL (□(a ⋀ b) ⟶ □a) := gl_box_mono (by gl_taut)
  have h3 : ⊢_GL (□(a ⋀ b) ⟶ a) := gl_comp h1 (gl_iff_mpr ha)
  have h4 : ⊢_GL (□(a ⋀ b) ⟶ b) := gl_comp h2 (gl_iff_mpr hb)
  have h5 : ⊢_GL (□(a ⋀ b) ⟶ (a ⋀ b)) := by
    have ht : ⊢_GL ((□(a ⋀ b) ⟶ a) ⟶ (□(a ⋀ b) ⟶ b) ⟶ (□(a ⋀ b) ⟶ (a ⋀ b))) := by gl_taut
    exact .mp (.mp ht h3) h4
  exact gl_lob_rule h5

/-- `□q` solves Slepnev's fixed-point equation `p ⟷ □(p ⟷ q)` in `GL`. -/
theorem gl_box_solves_slepnev {α : Type*} (q : ModalForm α) :
    ⊢_GL (□q ⟷ □(□q ⟷ q)) := by
  have hfwd : ⊢_GL (□q ⟶ □(□q ⟷ q)) := by
    have h1 : ⊢_GL (□q ⟶ (□q ⋀ □□q)) :=
      .mp (by gl_taut : ⊢_GL ((□q ⟶ □□q) ⟶ □q ⟶ (□q ⋀ □□q))) (gl_four q)
    have h2 : ⊢_GL ((□q ⋀ □□q) ⟶ □(q ⋀ □q)) := gl_box_conj q (□q)
    have h3 : ⊢_GL (□(q ⋀ □q) ⟶ □(□q ⟷ q)) := gl_box_mono (by gl_taut)
    exact gl_comp (gl_comp h1 h2) h3
  have hbwd : ⊢_GL (□(□q ⟷ q) ⟶ □q) :=
    gl_comp (gl_box_mono (by gl_taut : ⊢_GL ((□q ⟷ q) ⟶ (□q ⟶ q)))) (.ax_L q)
  exact gl_iff_intro hfwd hbwd

/-- `□q` solves Payor's first fixed-point equation `p ⟷ □(p ⟶ q)` in `GL`. -/
theorem gl_box_solves_payor1 {α : Type*} (q : ModalForm α) :
    ⊢_GL (□q ⟷ □(□q ⟶ q)) :=
  gl_iff_intro (gl_box_mono (.ax_k_imp q (□q))) (.ax_L q)

/-- `□q` solves Payor's second fixed-point equation `p ⟷ □(□p ⟶ q)` in `GL`. -/
theorem gl_box_solves_payor2 {α : Type*} (q : ModalForm α) :
    ⊢_GL (□q ⟷ □(□□q ⟶ q)) := by
  have hfwd : ⊢_GL (□q ⟶ □(□□q ⟶ q)) := gl_box_mono (.ax_k_imp q (□□q))
  have hstep : ⊢_GL ((□□q ⟶ q) ⟶ (□q ⟶ q)) :=
    .mp (by gl_taut : ⊢_GL ((□q ⟶ □□q) ⟶ (□□q ⟶ q) ⟶ (□q ⟶ q))) (gl_four q)
  have hbwd : ⊢_GL (□(□□q ⟶ q) ⟶ □q) := gl_comp (gl_box_mono hstep) (.ax_L q)
  exact gl_iff_intro hfwd hbwd

private def liftOpt {α : Type*} : ModalForm α → ModalForm (Option α)
  | .atom a => .atom (some a)
  | .bot => .bot
  | .imp u v => .imp (liftOpt u) (liftOpt v)
  | .box u => .box (liftOpt u)

private def elimOpt {α : Type*} (r : ModalForm α) : ModalForm (Option α) → ModalForm α
  | .atom (some a) => .atom a
  | .atom none => r
  | .bot => .bot
  | .imp u v => .imp (elimOpt r u) (elimOpt r v)
  | .box u => .box (elimOpt r u)

private theorem liftOpt_der {α : Type*} {u : ModalForm α} (hu : ⊢_GL u) : ⊢_GL (liftOpt u) := by
  induction hu with
  | ax_k_imp _ _ => exact .ax_k_imp _ _
  | ax_s_imp _ _ _ => exact .ax_s_imp _ _ _
  | ax_dne _ => exact .ax_dne _
  | ax_K _ _ => exact .ax_K _ _
  | ax_L _ => exact .ax_L _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

private theorem elimOpt_der {α : Type*} {r : ModalForm α} {u : ModalForm (Option α)}
    (hu : ⊢_GL u) : ⊢_GL (elimOpt r u) := by
  induction hu with
  | ax_k_imp _ _ => exact .ax_k_imp _ _
  | ax_s_imp _ _ _ => exact .ax_s_imp _ _ _
  | ax_dne _ => exact .ax_dne _
  | ax_K _ _ => exact .ax_K _ _
  | ax_L _ => exact .ax_L _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

private theorem elimOpt_liftOpt {α : Type*} (r : ModalForm α) (u : ModalForm α) :
    elimOpt r (liftOpt u) = u := by
  induction u with
  | atom _ | bot => rfl
  | imp a b iha ihb => simp [liftOpt, elimOpt, iha, ihb]
  | box a iha => simp [liftOpt, elimOpt, iha]

private theorem liftOpt_no_none {α : Type*} [DecidableEq α] (u : ModalForm α) :
    (liftOpt u).HasAtom none = false := by
  induction u with
  | atom _ | bot => rfl
  | imp a b iha ihb => simp [liftOpt, ModalForm.HasAtom, iha, ihb]
  | box a iha => simp [liftOpt, ModalForm.HasAtom, iha]

/-- **2026 `FairBot` Equivalence Theorem (`fairBot_variants_gl_equiv`):**
Using `gl_modal_fixed_point_unique_rule`, Bárász et al.'s `FairBot` (`p₁ ⟷ □q`),
Slepnev's `p₂ ⟷ □(p₂ ⟷ q)`, and Payor's `p₃ ⟷ □(p₃ ⟶ q)` and `p₄ ⟷ □(□p₄ ⟶ q)` are all
provably equivalent in `GL` (each being uniquely `GL`-equivalent to `□q`). -/
theorem fairBot_variants_gl_equiv {α : Type*} [DecidableEq α]
    {q p₁ p₂ p₃ p₄ : ModalForm α}
    (h₁ : ⊢_GL (p₁ ⟷ □q))
    (h₂ : ⊢_GL (p₂ ⟷ □(p₂ ⟷ q)))
    (h₃ : ⊢_GL (p₃ ⟷ □(p₃ ⟶ q)))
    (h₄ : ⊢_GL (p₄ ⟷ □(□p₄ ⟶ q))) :
    (⊢_GL (p₁ ⟷ p₂)) ∧ (⊢_GL (p₂ ⟷ p₃)) ∧ (⊢_GL (p₃ ⟷ p₄)) ∧ (⊢_GL (p₁ ⟷ □q)) := by
  have hlift_subst : ∀ (u v : ModalForm α), (liftOpt u).subst none (liftOpt v) = liftOpt u :=
    fun u v => ModalForm.subst_of_not_hasAtom (liftOpt_no_none u)
  -- Slepnev: `φ₂(x) := □(x ⟷ liftOpt q)`
  have hp2_box : ⊢_GL (p₂ ⟷ □q) := by
    let φ₂ : ModalForm (Option α) := □(.atom none ⟷ liftOpt q)
    have hmod₂ : φ₂.IsModalizedIn none = true := rfl
    have hsub₂ : ∀ u : ModalForm α, φ₂.subst none (liftOpt u) = liftOpt (□(u ⟷ q)) := by
      intro u
      simp [φ₂, ModalForm.subst, ModalForm.iff, ModalForm.conj, ModalForm.neg, liftOpt, hlift_subst]
    have hl : ⊢_GL (liftOpt p₂ ⟷ liftOpt (□q)) :=
      gl_modal_fixed_point_unique_rule hmod₂
        (by rw [hsub₂ p₂]; exact liftOpt_der h₂)
        (by rw [hsub₂ (□q)]; exact liftOpt_der (gl_box_solves_slepnev q))
    simpa [elimOpt, ModalForm.iff, ModalForm.conj, ModalForm.neg, elimOpt_liftOpt] using
      elimOpt_der (r := .bot) hl
  -- Payor 1: `φ₃(x) := □(x ⟶ liftOpt q)`
  have hp3_box : ⊢_GL (p₃ ⟷ □q) := by
    let φ₃ : ModalForm (Option α) := □(.atom none ⟶ liftOpt q)
    have hmod₃ : φ₃.IsModalizedIn none = true := rfl
    have hsub₃ : ∀ u : ModalForm α, φ₃.subst none (liftOpt u) = liftOpt (□(u ⟶ q)) := by
      intro u; simp [φ₃, ModalForm.subst, liftOpt, hlift_subst]
    have hl : ⊢_GL (liftOpt p₃ ⟷ liftOpt (□q)) :=
      gl_modal_fixed_point_unique_rule hmod₃
        (by rw [hsub₃ p₃]; exact liftOpt_der h₃)
        (by rw [hsub₃ (□q)]; exact liftOpt_der (gl_box_solves_payor1 q))
    simpa [elimOpt, ModalForm.iff, ModalForm.conj, ModalForm.neg, elimOpt_liftOpt] using
      elimOpt_der (r := .bot) hl
  -- Payor 2: `φ₄(x) := □(□x ⟶ liftOpt q)`
  have hp4_box : ⊢_GL (p₄ ⟷ □q) := by
    let φ₄ : ModalForm (Option α) := □(□(.atom none) ⟶ liftOpt q)
    have hmod₄ : φ₄.IsModalizedIn none = true := rfl
    have hsub₄ : ∀ u : ModalForm α, φ₄.subst none (liftOpt u) = liftOpt (□(□u ⟶ q)) := by
      intro u; simp [φ₄, ModalForm.subst, liftOpt, hlift_subst]
    have hl : ⊢_GL (liftOpt p₄ ⟷ liftOpt (□q)) :=
      gl_modal_fixed_point_unique_rule hmod₄
        (by rw [hsub₄ p₄]; exact liftOpt_der h₄)
        (by rw [hsub₄ (□q)]; exact liftOpt_der (gl_box_solves_payor2 q))
    simpa [elimOpt, ModalForm.iff, ModalForm.conj, ModalForm.neg, elimOpt_liftOpt] using
      elimOpt_der (r := .bot) hl
  exact ⟨gl_iff_trans h₁ (gl_iff_symm hp2_box),
    gl_iff_trans hp2_box (gl_iff_symm hp3_box),
    gl_iff_trans hp3_box (gl_iff_symm hp4_box),
    h₁⟩

end SOA.Logic.ProvabilityLogic
