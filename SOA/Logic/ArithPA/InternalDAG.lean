import Foundation.FirstOrder.Arithmetic.HFS
import SOA.Logic.ArithPA.SyntaxCode
import SOA.Logic.ArithPA.BetaCRT
import SOA.Logic.ArithPA.DAGProof

set_option autoImplicit false

/-!
# Internalized Gödel-`β` DAG Provability Predicate for `𝗣𝗔` and `𝗜𝚺₁`

Formalizes the internalized `Δ₀` DAG verifier (`validDAGBody`), the `Σ₁` provability predicates
`boxPASemi`, `boxISigma1Semi`, `boxPA`, and `boxISigma1`, exact standard-model adequacy against
`proofSearchPA` and `proofSearchISigma1`, and the internal arithmetic metatheory in `𝗜𝚺₀` / `𝗜𝚺₁`:

1. **`SmallD0` AST**: bounded `Δ₀` formula AST with non-nested small-bound universal loops,
   modular substitution, `isDelta0` certification, and `Δ₀`-absoluteness between `ℕ` and models
   of `𝗣𝗔⁻`.
2. **Flat Gödel-`β` Layout**: pure `+` and `*` encoding of `PADAGProof` plus Horner suffix codes
   (`H`, `DH`, `P32`) into a single `(c, d)` pair of length `6*nT + 7*nF + 8*nR + 6*nS + 7*nP + 4`.
3. **Exact `ℕ`-Adequacy & Standard Lifting**: `models_boxPA_iff`, `models_boxISigma1_iff`, and
   `lift_std_proof`.
4. **Internal Metatheory in `𝗜𝚺₀` / `𝗜𝚺₁`**: monotonicity, `1×` subtheory embedding, zero-overhead
   EFQ, polynomial bit-length witness re-packing (`boxCoreV_small_witness`), and internalized `+1`
   additive Modus Ponens (`codeImpV`, `boxCoreV_dist`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

section GeneralSpec

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### 1. `SmallD0` AST, Term Helpers, `isDelta0`, Substitution, and `Δ₀`-Absoluteness -/

/-- Closed `ℒₒᵣ`-semiterm with `n` bound variables (`ξ = Empty`). -/
abbrev ArithTerm (n : ℕ) := ClosedSemiterm ℒₒᵣ n

def tZero {n : ℕ} : ArithTerm n := Semiterm.func Language.Zero.zero ![]
def tOne {n : ℕ} : ArithTerm n := Semiterm.func Language.One.one ![]
def tAdd {n : ℕ} (t₁ t₂ : ArithTerm n) : ArithTerm n :=
  Semiterm.func Language.Add.add ![t₁, t₂]
def tMul {n : ℕ} (t₁ t₂ : ArithTerm n) : ArithTerm n :=
  Semiterm.func Language.Mul.mul ![t₁, t₂]
def tNum {n : ℕ} (k : ℕ) : ArithTerm n := bnumAt n k

section ArithTermEval

variable {V : Type*} [ORingStructure V]

@[simp] lemma valb_bvar {n : ℕ} (e : Fin n → V) (i : Fin n) :
    (#i : ArithTerm n).valb e = e i := rfl

@[simp] lemma comp_vecCons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (u : Fin n → α) :
    f ∘ (a :> u) = (f a :> f ∘ u) := by
  funext i; cases i using Fin.cases <;> rfl

@[simp] lemma comp_vecEmpty {α β : Type*} (f : α → β) :
    f ∘ (![] : Fin 0 → α) = ![] :=
  Matrix.empty_eq _

@[simp] lemma tZero_valb {n : ℕ} (e : Fin n → V) :
    (tZero : ArithTerm n).valb e = 0 := by
  simp [tZero, Semiterm.valb, Semiterm.val_func]

@[simp] lemma tOne_valb {n : ℕ} (e : Fin n → V) :
    (tOne : ArithTerm n).valb e = 1 := by
  simp [tOne, Semiterm.valb, Semiterm.val_func]

@[simp] lemma tAdd_valb {n : ℕ} (t₁ t₂ : ArithTerm n) (e : Fin n → V) :
    (tAdd t₁ t₂).valb e = t₁.valb e + t₂.valb e := by
  simp [tAdd, Semiterm.valb, Semiterm.val_func]

@[simp] lemma tMul_valb {n : ℕ} (t₁ t₂ : ArithTerm n) (e : Fin n → V) :
    (tMul t₁ t₂).valb e = t₁.valb e * t₂.valb e := by
  simp [tMul, Semiterm.valb, Semiterm.val_func]

@[simp] lemma tNum_valb [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {n : ℕ} (k : ℕ) (e : Fin n → V) :
    (tNum k : ArithTerm n).valb (M := V) e = (k : V) :=
  bnumAux_val k e Empty.elim

lemma valb_bShift {n : ℕ} (t : ArithTerm n) (w : V) (e : Fin n → V) :
    (Rew.bShift t).valb (w :> e) = t.valb e := by
  induction t with
  | bvar x => simp [Semiterm.valb]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    simp only [Rew.func, Semiterm.valb, Semiterm.val_func]
    congr 1; funext i; exact ih i

lemma valb_subst {m n : ℕ} (v : Fin m → ArithTerm n) (t : ArithTerm m) (e : Fin n → V) :
    (Rew.subst v t).valb e = t.valb (fun i => (v i).valb e) := by
  induction t with
  | bvar x => simp [Semiterm.valb]
  | fvar x => exact Empty.elim x
  | @func ar f w ih =>
    simp only [Rew.func, Semiterm.valb, Semiterm.val_func]
    congr 1; funext i; exact ih i

lemma valb_cast [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {n : ℕ} (t : ArithTerm n) (e : Fin n → ℕ) :
    t.valb (M := V) (fun i => (e i : V)) = ((t.valb (M := ℕ) e : ℕ) : V) := by
  induction t with
  | bvar x => simp [Semiterm.valb]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      have hv : v = ![] := Matrix.empty_eq v
      subst hv
      change (tZero : ArithTerm n).valb (M := V) _ = (((tZero : ArithTerm n).valb (M := ℕ) e : ℕ) : V)
      simp
    | 0, .one =>
      have hv : v = ![] := Matrix.empty_eq v
      subst hv
      change (tOne : ArithTerm n).valb (M := V) _ = (((tOne : ArithTerm n).valb (M := ℕ) e : ℕ) : V)
      simp
    | 2, .add =>
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv]
      change (tAdd (v 0) (v 1)).valb (M := V) _ = (((tAdd (v 0) (v 1)).valb (M := ℕ) e : ℕ) : V)
      simp only [tAdd_valb, ih 0, ih 1, Nat.cast_add]
    | 2, .mul =>
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv]
      change (tMul (v 0) (v 1)).valb (M := V) _ = (((tMul (v 0) (v 1)).valb (M := ℕ) e : ℕ) : V)
      simp only [tMul_valb, ih 0, ih 1, Nat.cast_mul]

end ArithTermEval

/-- Small-universal `Δ₀` formula AST over `ℒₒᵣ`, designed for both modular semantic evaluation and
downstream polynomial `Δ₀`/`Σ₁`-completeness compilation. -/
inductive SmallD0 : ℕ → Type
  | verum {n : ℕ} : SmallD0 n
  | falsum {n : ℕ} : SmallD0 n
  | eq {n : ℕ} : ArithTerm n → ArithTerm n → SmallD0 n
  | neq {n : ℕ} : ArithTerm n → ArithTerm n → SmallD0 n
  | lt {n : ℕ} : ArithTerm n → ArithTerm n → SmallD0 n
  | nlt {n : ℕ} : ArithTerm n → ArithTerm n → SmallD0 n
  | and {n : ℕ} : SmallD0 n → SmallD0 n → SmallD0 n
  | or {n : ℕ} : SmallD0 n → SmallD0 n → SmallD0 n
  | bex {n : ℕ} : ArithTerm n → SmallD0 (n + 1) → SmallD0 n
  | ballSmall {n : ℕ} : ArithTerm n → SmallD0 (n + 1) → SmallD0 n

namespace SmallD0

/-- Translate a `SmallD0` AST directly into a closed `ℒₒᵣ`-semiformula. -/
def toForm : {n : ℕ} → SmallD0 n → ArithmeticSemisentence n
  | _, .verum => ⊤
  | _, .falsum => ⊥
  | _, .eq t₁ t₂ => .rel (arity := 2) Language.ORing.Rel.eq ![t₁, t₂]
  | _, .neq t₁ t₂ => .nrel (arity := 2) Language.ORing.Rel.eq ![t₁, t₂]
  | _, .lt t₁ t₂ => .rel (arity := 2) Language.ORing.Rel.lt ![t₁, t₂]
  | _, .nlt t₁ t₂ => .nrel (arity := 2) Language.ORing.Rel.lt ![t₁, t₂]
  | _, .and φ ψ => φ.toForm ⋏ ψ.toForm
  | _, .or φ ψ => φ.toForm ⋎ ψ.toForm
  | _, .bex t φ => ∃¹ ((.rel (arity := 2) Language.ORing.Rel.lt ![#0, Rew.bShift t]) ⋏ φ.toForm)
  | _, .ballSmall t φ =>
      ∀¹ ((.nrel (arity := 2) Language.ORing.Rel.lt ![#0, Rew.bShift t]) ⋎ φ.toForm)

/-- Every `SmallD0` formula translates to a certified `Δ₀` semisentence (`isDelta0 = true`). -/
theorem isDelta0_toForm : {n : ℕ} → (φ : SmallD0 n) → isDelta0 φ.toForm = true
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .eq _ _ => rfl
  | _, .neq _ _ => rfl
  | _, .lt _ _ => rfl
  | _, .nlt _ _ => rfl
  | _, .and φ ψ => by simp [toForm, SOA.Logic.ArithPA.isDelta0, isDelta0_toForm φ, isDelta0_toForm ψ]
  | _, .or φ ψ => by simp [toForm, SOA.Logic.ArithPA.isDelta0, isDelta0_toForm φ, isDelta0_toForm ψ]
  | _, .bex t φ => by
      change (isPosTerm (Rew.bShift t) && isDelta0 φ.toForm) = true
      simp [isPosTerm_bShift t, isDelta0_toForm φ]
  | _, .ballSmall t φ => by
      change (isPosTerm (Rew.bShift t) && isDelta0 φ.toForm) = true
      simp [isPosTerm_bShift t, isDelta0_toForm φ]

/-- `true` iff `φ` contains no universal quantifiers `ballSmall`. -/
def noBall : {n : ℕ} → SmallD0 n → Bool
  | _, .verum => true
  | _, .falsum => true
  | _, .eq _ _ => true
  | _, .neq _ _ => true
  | _, .lt _ _ => true
  | _, .nlt _ _ => true
  | _, .and φ ψ => φ.noBall && ψ.noBall
  | _, .or φ ψ => φ.noBall && ψ.noBall
  | _, .bex _ φ => φ.noBall
  | _, .ballSmall _ _ => false

/-- `true` iff no `ballSmall` occurs inside the body of another `ballSmall`. -/
def noNestedBall : {n : ℕ} → SmallD0 n → Bool
  | _, .verum => true
  | _, .falsum => true
  | _, .eq _ _ => true
  | _, .neq _ _ => true
  | _, .lt _ _ => true
  | _, .nlt _ _ => true
  | _, .and φ ψ => φ.noNestedBall && ψ.noNestedBall
  | _, .or φ ψ => φ.noNestedBall && ψ.noNestedBall
  | _, .bex _ φ => φ.noNestedBall
  | _, .ballSmall _ φ => φ.noBall

lemma noNestedBall_of_noBall : {n : ℕ} → (φ : SmallD0 n) → φ.noBall = true → φ.noNestedBall = true
  | _, .verum, _ => rfl
  | _, .falsum, _ => rfl
  | _, .eq _ _, _ => rfl
  | _, .neq _ _, _ => rfl
  | _, .lt _ _, _ => rfl
  | _, .nlt _ _, _ => rfl
  | _, .and φ ψ, h => by
      simp only [noBall, noNestedBall, Bool.and_eq_true] at h ⊢
      exact ⟨noNestedBall_of_noBall φ h.1, noNestedBall_of_noBall ψ h.2⟩
  | _, .or φ ψ, h => by
      simp only [noBall, noNestedBall, Bool.and_eq_true] at h ⊢
      exact ⟨noNestedBall_of_noBall φ h.1, noNestedBall_of_noBall ψ h.2⟩
  | _, .bex _ φ, h => noNestedBall_of_noBall φ h
  | _, .ballSmall _ _, h => by simp [noBall] at h

/-- Simultaneous bound-variable substitution on `SmallD0` ASTs. -/
def subst : {m n : ℕ} → (Fin m → ArithTerm n) → SmallD0 m → SmallD0 n
  | _, _, _, .verum => .verum
  | _, _, _, .falsum => .falsum
  | _, _, v, .eq t₁ t₂ => .eq (Rew.subst v t₁) (Rew.subst v t₂)
  | _, _, v, .neq t₁ t₂ => .neq (Rew.subst v t₁) (Rew.subst v t₂)
  | _, _, v, .lt t₁ t₂ => .lt (Rew.subst v t₁) (Rew.subst v t₂)
  | _, _, v, .nlt t₁ t₂ => .nlt (Rew.subst v t₁) (Rew.subst v t₂)
  | _, _, v, .and φ ψ => .and (φ.subst v) (ψ.subst v)
  | _, _, v, .or φ ψ => .or (φ.subst v) (ψ.subst v)
  | _, _, v, .bex t φ => .bex (Rew.subst v t) (φ.subst (#0 :> fun i => Rew.bShift (v i)))
  | _, _, v, .ballSmall t φ =>
      .ballSmall (Rew.subst v t) (φ.subst (#0 :> fun i => Rew.bShift (v i)))

lemma rew_q_subst_eq {m n : ℕ} (v : Fin m → ArithTerm n) :
    (Rew.subst v).q = Rew.subst (#0 :> fun i => Rew.bShift (v i)) := by
  ext i
  · cases i using Fin.cases with
    | zero => simp [Rew.q]
    | succ i => simp [Rew.q]
  · exact Empty.elim i

lemma rew_q_bShift {m n : ℕ} (v : Fin m → ArithTerm n) (t : ArithTerm m) :
    (Rew.subst v).q (Rew.bShift t) = Rew.bShift (Rew.subst v t) := by
  induction t with
  | bvar x => simp [Rew.q]
  | fvar x => exact Empty.elim x
  | @func ar f w ih =>
    simp only [Rew.func]
    congr 1; funext i; exact ih i

theorem toForm_subst : {m n : ℕ} → (v : Fin m → ArithTerm n) → (φ : SmallD0 m) →
    (φ.subst v).toForm = Rew.subst v ▹ φ.toForm
  | _, _, _, .verum => rfl
  | _, _, _, .falsum => rfl
  | _, _, v, .eq t₁ t₂ => by
      simp only [subst, toForm, Semiformula.rew_rel]
      congr 1; funext i; fin_cases i <;> rfl
  | _, _, v, .neq t₁ t₂ => by
      simp only [subst, toForm, Semiformula.rew_nrel]
      congr 1; funext i; fin_cases i <;> rfl
  | _, _, v, .lt t₁ t₂ => by
      simp only [subst, toForm, Semiformula.rew_rel]
      congr 1; funext i; fin_cases i <;> rfl
  | _, _, v, .nlt t₁ t₂ => by
      simp only [subst, toForm, Semiformula.rew_nrel]
      congr 1; funext i; fin_cases i <;> rfl
  | _, _, v, .and φ ψ => by
      simp [subst, toForm, toForm_subst v φ, toForm_subst v ψ]
  | _, _, v, .or φ ψ => by
      simp [subst, toForm, toForm_subst v φ, toForm_subst v ψ]
  | _, _, v, .bex t φ => by
      change ∃¹ (Semiformula.rel Language.ORing.Rel.lt ![#0, Rew.bShift (Rew.subst v t)] ⋏ (φ.subst _).toForm) =
        ∃¹ (Semiformula.rel Language.ORing.Rel.lt ((Rew.subst v).q ∘ ![#0, Rew.bShift t]) ⋏ ((Rew.subst v).q ▹ φ.toForm))
      congr 1; congr 1
      · congr 1; funext i; fin_cases i
        · simp [Rew.q]
        · exact (rew_q_bShift v t).symm
      · rw [toForm_subst, ← rew_q_subst_eq]
  | _, _, v, .ballSmall t φ => by
      change ∀¹ (Semiformula.nrel Language.ORing.Rel.lt ![#0, Rew.bShift (Rew.subst v t)] ⋎ (φ.subst _).toForm) =
        ∀¹ (Semiformula.nrel Language.ORing.Rel.lt ((Rew.subst v).q ∘ ![#0, Rew.bShift t]) ⋎ ((Rew.subst v).q ▹ φ.toForm))
      congr 1; congr 1
      · congr 1; funext i; fin_cases i
        · simp [Rew.q]
        · exact (rew_q_bShift v t).symm
      · rw [toForm_subst, ← rew_q_subst_eq]

@[simp] lemma noBall_subst : {m n : ℕ} → (v : Fin m → ArithTerm n) → (φ : SmallD0 m) →
    (φ.subst v).noBall = φ.noBall
  | _, _, _, .verum => rfl
  | _, _, _, .falsum => rfl
  | _, _, _, .eq _ _ => rfl
  | _, _, _, .neq _ _ => rfl
  | _, _, _, .lt _ _ => rfl
  | _, _, _, .nlt _ _ => rfl
  | _, _, v, .and φ ψ => by simp [subst, noBall, noBall_subst v φ, noBall_subst v ψ]
  | _, _, v, .or φ ψ => by simp [subst, noBall, noBall_subst v φ, noBall_subst v ψ]
  | _, _, v, .bex _ φ => noBall_subst _ φ
  | _, _, _, .ballSmall _ _ => rfl

@[simp] lemma noNestedBall_subst : {m n : ℕ} → (v : Fin m → ArithTerm n) → (φ : SmallD0 m) →
    (φ.subst v).noNestedBall = φ.noNestedBall
  | _, _, _, .verum => rfl
  | _, _, _, .falsum => rfl
  | _, _, _, .eq _ _ => rfl
  | _, _, _, .neq _ _ => rfl
  | _, _, _, .lt _ _ => rfl
  | _, _, _, .nlt _ _ => rfl
  | _, _, v, .and φ ψ => by
      simp [subst, noNestedBall, noNestedBall_subst v φ, noNestedBall_subst v ψ]
  | _, _, v, .or φ ψ => by
      simp [subst, noNestedBall, noNestedBall_subst v φ, noNestedBall_subst v ψ]
  | _, _, v, .bex _ φ => noNestedBall_subst _ φ
  | _, _, v, .ballSmall _ φ => noBall_subst _ φ

section Eval

variable {V : Type*} [ORingStructure V]

@[simp] lemma eval_verum {n : ℕ} (e : Fin n → V) :
    V ⊧/e (SmallD0.verum : SmallD0 n).toForm ↔ True := by
  simp [toForm]

@[simp] lemma eval_falsum {n : ℕ} (e : Fin n → V) :
    V ⊧/e (SmallD0.falsum : SmallD0 n).toForm ↔ False := by
  simp [toForm]

@[simp] lemma eval_eq {n : ℕ} (t₁ t₂ : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (SmallD0.eq t₁ t₂).toForm ↔ t₁.valb e = t₂.valb e := by
  change V ⊧/e (.rel Language.Eq.eq ![t₁, t₂]) ↔ _
  simp [Semiterm.valb]

@[simp] lemma eval_neq {n : ℕ} (t₁ t₂ : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (SmallD0.neq t₁ t₂).toForm ↔ t₁.valb e ≠ t₂.valb e := by
  change V ⊧/e (.nrel Language.Eq.eq ![t₁, t₂]) ↔ _
  simp [Semiterm.valb]

@[simp] lemma eval_lt {n : ℕ} (t₁ t₂ : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (SmallD0.lt t₁ t₂).toForm ↔ t₁.valb e < t₂.valb e := by
  change V ⊧/e (.rel Language.LT.lt ![t₁, t₂]) ↔ _
  simp [Semiterm.valb]

@[simp] lemma eval_nlt {n : ℕ} (t₁ t₂ : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (SmallD0.nlt t₁ t₂).toForm ↔ ¬(t₁.valb e < t₂.valb e) := by
  change V ⊧/e (.nrel Language.LT.lt ![t₁, t₂]) ↔ _
  simp [Semiterm.valb]

@[simp] lemma eval_and {n : ℕ} (φ ψ : SmallD0 n) (e : Fin n → V) :
    V ⊧/e (φ.and ψ).toForm ↔ V ⊧/e φ.toForm ∧ V ⊧/e ψ.toForm := by
  simp [toForm]

@[simp] lemma eval_or {n : ℕ} (φ ψ : SmallD0 n) (e : Fin n → V) :
    V ⊧/e (φ.or ψ).toForm ↔ V ⊧/e φ.toForm ∨ V ⊧/e ψ.toForm := by
  simp [toForm]

@[simp] lemma eval_bex {n : ℕ} (t : ArithTerm n) (φ : SmallD0 (n + 1)) (e : Fin n → V) :
    V ⊧/e (SmallD0.bex t φ).toForm ↔ ∃ w < t.valb e, V ⊧/(w :> e) φ.toForm := by
  change (V ⊧/e (∃¹ ((.rel Language.LT.lt ![#0, Rew.bShift t]) ⋏ φ.toForm))) ↔ _
  simp [Semiterm.valb]

@[simp] lemma eval_ballSmall {n : ℕ} (t : ArithTerm n) (φ : SmallD0 (n + 1)) (e : Fin n → V) :
    V ⊧/e (SmallD0.ballSmall t φ).toForm ↔ ∀ w < t.valb e, V ⊧/(w :> e) φ.toForm := by
  change (V ⊧/e (∀¹ ((.nrel Language.LT.lt ![#0, Rew.bShift t]) ⋎ φ.toForm))) ↔ _
  simp [Semiterm.valb, imp_iff_not_or]

theorem eval_subst {m n : ℕ} (v : Fin m → ArithTerm n) (φ : SmallD0 m) (e : Fin n → V) :
    V ⊧/e (φ.subst v).toForm ↔ V ⊧/(Semiterm.valb e ∘ v) φ.toForm := by
  rw [toForm_subst]
  simp [Semiformula.Evalb, Semiformula.eval_rew, Semiterm.valb, Function.comp_def]

/-- Bounded-witness evaluation semantics for `SmallD0`: certifies that every `ballSmall` bound is
`≤ B` and every existential `bex` witness chosen is `≤ W`. -/
def EvalBounded (B W : V) : {n : ℕ} → SmallD0 n → (Fin n → V) → Prop
  | _, .verum, _ => True
  | _, .falsum, _ => False
  | _, .eq t₁ t₂, e => t₁.valb e = t₂.valb e
  | _, .neq t₁ t₂, e => t₁.valb e ≠ t₂.valb e
  | _, .lt t₁ t₂, e => t₁.valb e < t₂.valb e
  | _, .nlt t₁ t₂, e => ¬(t₁.valb e < t₂.valb e)
  | _, .and φ ψ, e => φ.EvalBounded B W e ∧ ψ.EvalBounded B W e
  | _, .or φ ψ, e => φ.EvalBounded B W e ∨ ψ.EvalBounded B W e
  | _, .bex t φ, e => ∃ w < t.valb e, w ≤ W ∧ φ.EvalBounded B W (w :> e)
  | _, .ballSmall t φ, e => t.valb e ≤ B ∧ ∀ w < t.valb e, φ.EvalBounded B W (w :> e)

theorem EvalBounded.to_eval {B W : V} : {n : ℕ} → (φ : SmallD0 n) → {e : Fin n → V} →
    φ.EvalBounded B W e → V ⊧/e φ.toForm
  | _, .verum, _, _ => by simp
  | _, .falsum, _, h => h
  | _, .eq _ _, _, h => by simpa [EvalBounded] using h
  | _, .neq _ _, _, h => by simpa [EvalBounded] using h
  | _, .lt _ _, _, h => by simpa [EvalBounded] using h
  | _, .nlt _ _, _, h => by simpa [EvalBounded] using h
  | _, .and φ ψ, _, h => by
      simp only [EvalBounded] at h
      simp [h.1.to_eval φ, h.2.to_eval ψ]
  | _, .or φ ψ, _, h => by
      simp only [EvalBounded] at h
      rcases h with h1 | h2
      · simp [h1.to_eval φ]
      · simp [h2.to_eval ψ]
  | _, .bex _ φ, _, h => by
      simp only [EvalBounded] at h
      rcases h with ⟨w, hlt, _, hw⟩
      simp; exact ⟨w, hlt, hw.to_eval φ⟩
  | _, .ballSmall _ φ, _, h => by
      simp only [EvalBounded] at h
      rcases h with ⟨_, hall⟩
      simp; exact fun w hlt => (hall w hlt).to_eval φ

theorem evalBounded_subst {B W : V} : {m n : ℕ} → (v : Fin m → ArithTerm n) → (φ : SmallD0 m) →
    (e : Fin n → V) →
    (φ.subst v).EvalBounded B W e ↔ φ.EvalBounded B W (fun i => (v i).valb e)
  | _, _, _, .verum, _ => Iff.rfl
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, v, .eq t₁ t₂, e => by simp [subst, EvalBounded, valb_subst]
  | _, _, v, .neq t₁ t₂, e => by simp [subst, EvalBounded, valb_subst]
  | _, _, v, .lt t₁ t₂, e => by simp [subst, EvalBounded, valb_subst]
  | _, _, v, .nlt t₁ t₂, e => by simp [subst, EvalBounded, valb_subst]
  | _, _, v, .and φ ψ, e => by
      simp [subst, EvalBounded, evalBounded_subst v φ e, evalBounded_subst v ψ e]
  | _, _, v, .or φ ψ, e => by
      simp [subst, EvalBounded, evalBounded_subst v φ e, evalBounded_subst v ψ e]
  | _, _, v, .bex t φ, e => by
      simp only [subst, EvalBounded, valb_subst]
      refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [evalBounded_subst]
      have hv : (fun i : Fin (_ + 1) => ((#0 :> fun j => Rew.bShift (v j)) i).valb (w :> e)) =
          (w :> fun j => (v j).valb e) := by
        funext i; cases i using Fin.cases with
        | zero => simp [Semiterm.valb]
        | succ j => simp [Semiterm.valb]
      rw [hv]
  | _, _, v, .ballSmall t φ, e => by
      simp only [subst, EvalBounded, valb_subst]
      refine and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => ?_
      rw [evalBounded_subst]
      have hv : (fun i : Fin (_ + 1) => ((#0 :> fun j => Rew.bShift (v j)) i).valb (w :> e)) =
          (w :> fun j => (v j).valb e) := by
        funext i; cases i using Fin.cases with
        | zero => simp [Semiterm.valb]
        | succ j => simp [Semiterm.valb]
      rw [hv]

/-- Every element strictly below a standard numeral `(m : V)` in a model of `𝗣𝗔⁻` is itself a
standard numeral `(k : V)` with `k < m`. -/
lemma lt_natCast_exists [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : ∀ {m : ℕ} {w : V}, w < (m : V) →
    ∃ k < m, w = (k : V)
  | 0, w, h => by simp at h
  | m + 1, w, h => by
      rw [Nat.cast_add, Nat.cast_one] at h
      rcases lt_or_eq_of_le (le_iff_lt_succ.mpr h) with hlt | rfl
      · obtain ⟨k, hk, rfl⟩ := lt_natCast_exists hlt
        exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩

/-- Exact `Δ₀`-absoluteness of `SmallD0` formulas between `ℕ` and any model `V` of `𝗣𝗔⁻`. -/
theorem eval_cast_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : {n : ℕ} → (φ : SmallD0 n) → (e : Fin n → ℕ) →
    (V ⊧/(fun i => (e i : V)) φ.toForm ↔ ℕ ⊧/e φ.toForm)
  | _, .verum, _ => by simp
  | _, .falsum, _ => by simp
  | _, .eq t₁ t₂, e => by simp [valb_cast]
  | _, .neq t₁ t₂, e => by simp [valb_cast]
  | _, .lt t₁ t₂, e => by simp [valb_cast]
  | _, .nlt t₁ t₂, e => by simp [valb_cast]
  | _, .and φ ψ, e => by simp [eval_cast_iff φ e, eval_cast_iff ψ e]
  | _, .or φ ψ, e => by simp [eval_cast_iff φ e, eval_cast_iff ψ e]
  | _, .bex t φ, e => by
      simp only [eval_bex, valb_cast]
      constructor
      · rintro ⟨w, hlt, hw⟩
        obtain ⟨k, hk, rfl⟩ := lt_natCast_exists hlt
        have hvec : ((k : V) :> fun i => (e i : V)) = fun i => ((k :> e) i : V) := by
          funext i; cases i using Fin.cases <;> simp
        rw [hvec] at hw
        exact ⟨k, hk, (eval_cast_iff φ (k :> e)).mp hw⟩
      · rintro ⟨k, hk, hkφ⟩
        refine ⟨(k : V), by exact_mod_cast hk, ?_⟩
        have hvec : ((k : V) :> fun i => (e i : V)) = fun i => ((k :> e) i : V) := by
          funext i; cases i using Fin.cases <;> simp
        rw [hvec]
        exact (eval_cast_iff φ (k :> e)).mpr hkφ
  | _, .ballSmall t φ, e => by
      simp only [eval_ballSmall, valb_cast]
      constructor
      · intro h k hk
        have hw := h (k : V) (by exact_mod_cast hk)
        have hvec : ((k : V) :> fun i => (e i : V)) = fun i => ((k :> e) i : V) := by
          funext i; cases i using Fin.cases <;> simp
        rw [hvec] at hw
        exact (eval_cast_iff φ (k :> e)).mp hw
      · intro h w hlt
        obtain ⟨k, hk, rfl⟩ := lt_natCast_exists hlt
        have hvec : ((k : V) :> fun i => (e i : V)) = fun i => ((k :> e) i : V) := by
          funext i; cases i using Fin.cases <;> simp
        rw [hvec]
        exact (eval_cast_iff φ (k :> e)).mpr (h k hk)

end Eval

/-! #### Combinators (`le`, `conj`, `disj`, `isMax`, `isMin`, `letEq`, `letBeta`) -/

def le {n : ℕ} (t₁ t₂ : ArithTerm n) : SmallD0 n := .nlt t₂ t₁

def conj {n : ℕ} : List (SmallD0 n) → SmallD0 n
  | [] => .verum
  | [φ] => φ
  | φ :: rest => .and φ (conj rest)

def disj {n : ℕ} : List (SmallD0 n) → SmallD0 n
  | [] => .falsum
  | [φ] => φ
  | φ :: rest => .or φ (disj rest)

def isMax {n : ℕ} (m x y : ArithTerm n) : SmallD0 n :=
  .or (.and (le y x) (.eq m x)) (.and (.lt x y) (.eq m y))

def isMin {n : ℕ} (m x y : ArithTerm n) : SmallD0 n :=
  .or (.and (le x y) (.eq m x)) (.and (.lt y x) (.eq m y))

/-- Bind a fresh variable `#0 = rhs` under an explicit upper bound `bound` (`rhs < bound`). -/
def letEq {n : ℕ} (bound rhs : ArithTerm n) (body : SmallD0 (n + 1)) : SmallD0 n :=
  .bex bound (.and (.eq #0 (Rew.bShift rhs)) body)

/-- Bind a fresh variable `#0 = beta c d idx` via a pure `Δ₀` bounded existential (`≤ c`). -/
def letBeta {n : ℕ} (c d idx : ArithTerm n) (body : SmallD0 (n + 1)) : SmallD0 n :=
  let c' := Rew.bShift c
  let d' := Rew.bShift d
  let idx' := Rew.bShift idx
  let c'' := Rew.bShift c'
  let d'' := Rew.bShift d'
  let idx'' := Rew.bShift idx'
  let modTerm := tAdd tOne (tMul (tAdd idx'' tOne) d'')
  let sub : Fin (n + 1) → ArithTerm (n + 2) := #1 :> fun i => #i.succ.succ
  .bex (tAdd c tOne)
    (.bex (tAdd c' tOne)
      (.and (.eq c'' (tAdd (tMul #0 modTerm) #1))
        (.and (.lt #1 modTerm)
          (body.subst sub))))

section CombinatorLemmas

variable {V : Type*} [ORingStructure V]

@[simp] lemma eval_le [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {n : ℕ} (t₁ t₂ : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (SmallD0.le t₁ t₂).toForm ↔ t₁.valb e ≤ t₂.valb e := by
  simp [le]

@[simp] lemma eval_isMax [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {n : ℕ} (m x y : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (SmallD0.isMax m x y).toForm ↔
      (y.valb e ≤ x.valb e ∧ m.valb e = x.valb e) ∨
      (x.valb e < y.valb e ∧ m.valb e = y.valb e) := by
  simp [isMax]

@[simp] lemma eval_isMin [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {n : ℕ} (m x y : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (SmallD0.isMin m x y).toForm ↔
      (x.valb e ≤ y.valb e ∧ m.valb e = x.valb e) ∨
      (y.valb e < x.valb e ∧ m.valb e = y.valb e) := by
  simp [isMin]

lemma eval_letEq {n : ℕ} (bound rhs : ArithTerm n) (body : SmallD0 (n + 1)) (e : Fin n → V)
    (hbound : rhs.valb e < bound.valb e) :
    V ⊧/e (letEq bound rhs body).toForm ↔ V ⊧/(rhs.valb e :> e) body.toForm := by
  simp only [letEq, eval_bex, eval_and, eval_eq]
  constructor
  · rintro ⟨w, _, heq, hbody⟩
    have hw : w = rhs.valb e := by simpa [Semiterm.valb] using heq
    subst hw; exact hbody
  · intro hbody
    exact ⟨rhs.valb e, hbound, by simp [Semiterm.valb], hbody⟩

lemma eval_letBeta [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {n : ℕ} (c d idx : ArithTerm n) (body : SmallD0 (n + 1))
    (e : Fin n → V) :
    V ⊧/e (letBeta c d idx body).toForm ↔
      V ⊧/(beta (c.valb e) (d.valb e) (idx.valb e) :> e) body.toForm := by
  simp only [letBeta, eval_bex, eval_and, eval_eq, eval_lt, eval_subst,
    tAdd_valb, tMul_valb, tOne_valb, valb_bShift]
  let sub : Fin (n + 1) → ArithTerm (n + 2) := #1 :> fun j => #j.succ.succ
  have hvec : ∀ (u q : V), (Semiterm.valb (q :> u :> e) ∘ sub) = (u :> e) := by
    intro u q; funext i; cases i using Fin.cases with
    | zero => simp [sub]
    | succ j => simp [sub]
  constructor
  · rintro ⟨u, _, q, hq, heq, hlt, hbody⟩
    have hrel : BetaRel (c.valb e) (d.valb e) (idx.valb e) u :=
      ⟨q, le_iff_lt_succ.mpr hq, by simpa [Semiterm.valb] using heq,
        by simpa [Semiterm.valb] using hlt⟩
    have hu : u = beta (c.valb e) (d.valb e) (idx.valb e) :=
      (BetaRel_iff_eq_beta _ _ _ _).mp hrel
    have hbody' : V ⊧/(u :> e) body.toForm := by
      simpa [sub, hvec u q] using hbody
    rwa [← hu]
  · intro hbody
    have hrel : BetaRel (c.valb e) (d.valb e) (idx.valb e)
        (beta (c.valb e) (d.valb e) (idx.valb e)) :=
      (BetaRel_iff_eq_beta _ _ _ _).mpr rfl
    rcases hrel with ⟨q, hq, heq, hlt⟩
    have hu_le : beta (c.valb e) (d.valb e) (idx.valb e) ≤ c.valb e := by
      conv_rhs => rw [heq]
      exact le_add_self
    refine ⟨beta (c.valb e) (d.valb e) (idx.valb e), lt_succ_iff_le.mpr hu_le,
      q, lt_succ_iff_le.mpr hq, by simpa [Semiterm.valb] using heq,
      by simpa [Semiterm.valb] using hlt, ?_⟩
    simpa [sub, hvec (beta (c.valb e) (d.valb e) (idx.valb e)) q] using hbody

lemma evalBounded_letEq {B W : V} {n : ℕ} (bound rhs : ArithTerm n) (body : SmallD0 (n + 1))
    (e : Fin n → V) (hbound : rhs.valb e < bound.valb e) (hW : rhs.valb e ≤ W)
    (hbody : body.EvalBounded B W (rhs.valb e :> e)) :
    (letEq bound rhs body).EvalBounded B W e := by
  simp only [letEq, EvalBounded]
  exact ⟨rhs.valb e, hbound, hW, by simp [Semiterm.valb], hbody⟩

lemma evalBounded_letBeta [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {B W : V} {n : ℕ}
    (c d idx : ArithTerm n) (body : SmallD0 (n + 1)) (e : Fin n → V)
    (hcW : c.valb e ≤ W)
    (hbody : body.EvalBounded B W (beta (c.valb e) (d.valb e) (idx.valb e) :> e)) :
    (letBeta c d idx body).EvalBounded B W e := by
  have hrel : BetaRel (c.valb e) (d.valb e) (idx.valb e)
      (beta (c.valb e) (d.valb e) (idx.valb e)) :=
    (BetaRel_iff_eq_beta _ _ _ _).mpr rfl
  rcases hrel with ⟨q, hq, heq, hlt⟩
  have hu_le : beta (c.valb e) (d.valb e) (idx.valb e) ≤ c.valb e := by
    conv_rhs => rw [heq]
    exact le_add_self
  simp only [letBeta, EvalBounded, evalBounded_subst,
    tAdd_valb, tMul_valb, tOne_valb, valb_bShift]
  refine ⟨beta (c.valb e) (d.valb e) (idx.valb e), lt_succ_iff_le.mpr hu_le,
    le_trans hu_le hcW, q, lt_succ_iff_le.mpr hq, le_trans hq hcW,
    by simpa [Semiterm.valb] using heq, by simpa [Semiterm.valb] using hlt, ?_⟩
  let sub : Fin (n + 1) → ArithTerm (n + 2) := #1 :> fun j => #j.succ.succ
  have hvec :
      (fun i : Fin (n + 1) =>
        (sub i).valb (q :> beta (c.valb e) (d.valb e) (idx.valb e) :> e)) =
        (beta (c.valb e) (d.valb e) (idx.valb e) :> e) := by
    funext i; cases i using Fin.cases with
    | zero => simp [sub, Semiterm.valb]
    | succ j => simp [sub, Semiterm.valb]
  simpa [sub, hvec] using hbody

@[simp] lemma noBall_le {n : ℕ} (t₁ t₂ : ArithTerm n) : (le t₁ t₂).noBall = true := rfl
@[simp] lemma noBall_isMax {n : ℕ} (m x y : ArithTerm n) : (isMax m x y).noBall = true := rfl
@[simp] lemma noBall_isMin {n : ℕ} (m x y : ArithTerm n) : (isMin m x y).noBall = true := rfl
@[simp] lemma noBall_letEq {n : ℕ} (bound rhs : ArithTerm n) (body : SmallD0 (n + 1)) :
    (letEq bound rhs body).noBall = body.noBall := by
  simp [letEq, noBall]
@[simp] lemma noBall_letBeta {n : ℕ} (c d idx : ArithTerm n) (body : SmallD0 (n + 1)) :
    (letBeta c d idx body).noBall = body.noBall := by
  simp [letBeta, noBall]
@[simp] lemma noNestedBall_letBeta {n : ℕ} (c d idx : ArithTerm n) (body : SmallD0 (n + 1)) :
    (letBeta c d idx body).noNestedBall = body.noNestedBall := by
  simp [letBeta, noNestedBall]

lemma noBall_conj {n : ℕ} : ∀ {l : List (SmallD0 n)},
    (∀ φ ∈ l, φ.noBall = true) → (conj l).noBall = true
  | [], _ => rfl
  | [φ], h => h φ (List.mem_cons_self ..)
  | φ :: ψ :: rest, h => by
      simp only [conj, noBall, Bool.and_eq_true]
      exact ⟨h φ (List.mem_cons_self ..),
        noBall_conj fun χ hχ => h χ (List.mem_cons_of_mem φ hχ)⟩

lemma noBall_disj {n : ℕ} : ∀ {l : List (SmallD0 n)},
    (∀ φ ∈ l, φ.noBall = true) → (disj l).noBall = true
  | [], _ => rfl
  | [φ], h => h φ (List.mem_cons_self ..)
  | φ :: ψ :: rest, h => by
      simp only [disj, noBall, Bool.and_eq_true]
      exact ⟨h φ (List.mem_cons_self ..),
        noBall_disj fun χ hχ => h χ (List.mem_cons_of_mem φ hχ)⟩

/-- For any `noBall` formula, if every `bex` bound along the evaluation is `≤ W + 1`, then
ordinary evaluation implies `EvalBounded B W`. -/
def BexBoundsLe [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (W : V) : {n : ℕ} → SmallD0 n → (Fin n → V) → Prop
  | _, .verum, _ => True
  | _, .falsum, _ => True
  | _, .eq _ _, _ => True
  | _, .neq _ _, _ => True
  | _, .lt _ _, _ => True
  | _, .nlt _ _, _ => True
  | _, .and φ ψ, e => φ.BexBoundsLe W e ∧ ψ.BexBoundsLe W e
  | _, .or φ ψ, e => φ.BexBoundsLe W e ∧ ψ.BexBoundsLe W e
  | _, .bex t φ, e => t.valb e ≤ W + 1 ∧ ∀ w < t.valb e, φ.BexBoundsLe W (w :> e)
  | _, .ballSmall t φ, e => ∀ w < t.valb e, φ.BexBoundsLe W (w :> e)

lemma evalBounded_of_eval_of_noBall [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {B W : V} :
    {n : ℕ} → (φ : SmallD0 n) → {e : Fin n → V} →
    φ.noBall = true → φ.BexBoundsLe W e → V ⊧/e φ.toForm → φ.EvalBounded B W e
  | _, .verum, _, _, _, _ => trivial
  | _, .falsum, _, _, _, h => by simp at h
  | _, .eq _ _, _, _, _, h => by simpa [EvalBounded] using h
  | _, .neq _ _, _, _, _, h => by simpa [EvalBounded] using h
  | _, .lt _ _, _, _, _, h => by simpa [EvalBounded] using h
  | _, .nlt _ _, _, _, _, h => by simpa [EvalBounded] using h
  | _, .and φ ψ, _, hnb, hb, hev => by
      simp only [noBall, Bool.and_eq_true] at hnb
      simp only [BexBoundsLe] at hb
      simp only [eval_and] at hev
      simp only [EvalBounded]
      exact ⟨evalBounded_of_eval_of_noBall φ hnb.1 hb.1 hev.1,
        evalBounded_of_eval_of_noBall ψ hnb.2 hb.2 hev.2⟩
  | _, .or φ ψ, _, hnb, hb, hev => by
      simp only [noBall, Bool.and_eq_true] at hnb
      simp only [BexBoundsLe] at hb
      simp only [eval_or] at hev
      simp only [EvalBounded]
      rcases hev with h1 | h2
      · exact Or.inl (evalBounded_of_eval_of_noBall φ hnb.1 hb.1 h1)
      · exact Or.inr (evalBounded_of_eval_of_noBall ψ hnb.2 hb.2 h2)
  | _, .bex t φ, _, hnb, hb, hev => by
      simp only [BexBoundsLe] at hb
      simp only [eval_bex] at hev
      simp only [EvalBounded]
      rcases hev with ⟨w, hlt, hw⟩
      have hwW : w ≤ W := le_iff_lt_succ.mpr (lt_of_lt_of_le hlt hb.1)
      exact ⟨w, hlt, hwW, evalBounded_of_eval_of_noBall φ hnb (hb.2 w hlt) hw⟩
  | _, .ballSmall _ _, _, hnb, _, _ => by simp [noBall] at hnb

lemma bexBoundsLe_subst [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} :
    {m n : ℕ} → (v : Fin m → ArithTerm n) → (φ : SmallD0 m) → (e : Fin n → V) →
    (φ.subst v).BexBoundsLe W e ↔ φ.BexBoundsLe W (Semiterm.valb e ∘ v)
  | _, _, _, .verum, _ => Iff.rfl
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .neq _ _, _ => Iff.rfl
  | _, _, _, .lt _ _, _ => Iff.rfl
  | _, _, _, .nlt _ _, _ => Iff.rfl
  | _, _, v, .and φ ψ, e => by
      simp [subst, BexBoundsLe, bexBoundsLe_subst v φ e, bexBoundsLe_subst v ψ e]
  | _, _, v, .or φ ψ, e => by
      simp [subst, BexBoundsLe, bexBoundsLe_subst v φ e, bexBoundsLe_subst v ψ e]
  | _, _, v, .bex t φ, e => by
      simp only [subst, BexBoundsLe, valb_subst]
      refine and_congr_right fun _ => forall_congr' fun w => imp_congr_right fun _ => ?_
      rw [bexBoundsLe_subst]
      have hv : (Semiterm.valb (w :> e) ∘ (#0 :> fun j => Rew.bShift (v j))) =
          (w :> (Semiterm.valb e ∘ v)) := by
        funext i; cases i using Fin.cases with
        | zero => simp [Semiterm.valb]
        | succ j => simp [Semiterm.valb]
      rw [hv]
  | _, _, v, .ballSmall t φ, e => by
      simp only [subst, BexBoundsLe, valb_subst]
      refine forall_congr' fun w => imp_congr_right fun _ => ?_
      rw [bexBoundsLe_subst]
      have hv : (Semiterm.valb (w :> e) ∘ (#0 :> fun j => Rew.bShift (v j))) =
          (w :> (Semiterm.valb e ∘ v)) := by
        funext i; cases i using Fin.cases with
        | zero => simp [Semiterm.valb]
        | succ j => simp [Semiterm.valb]
      rw [hv]

lemma bexBoundsLe_letBeta [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ}
    (c d idx : ArithTerm n) (body : SmallD0 (n + 1)) (e : Fin n → V)
    (hcW : c.valb e ≤ W) (hbody : ∀ u < c.valb e + 1, body.BexBoundsLe W (u :> e)) :
    (letBeta c d idx body).BexBoundsLe W e := by
  simp only [letBeta, BexBoundsLe, bexBoundsLe_subst, tAdd_valb, tOne_valb, valb_bShift]
  refine ⟨add_le_add hcW (le_refl 1), fun u hu => ⟨add_le_add hcW (le_refl 1), fun q _ => ?_⟩⟩
  refine ⟨trivial, trivial, ?_⟩
  let sub : Fin (n + 1) → ArithTerm (n + 2) := #1 :> fun j => #j.succ.succ
  have hvec : (Semiterm.valb (q :> u :> e) ∘ sub) = (u :> e) := by
    funext i; cases i using Fin.cases with
    | zero => simp [sub]
    | succ j => simp [sub]
  simpa [sub, hvec] using hbody u hu

end CombinatorLemmas

end SmallD0

/-! ### 2. `wrapParams2` Ranks and Token Length -/

theorem bpRanks_wrapParams2 {θ : ArithmeticSemisentence 2}
    (h : sigRank θ ≤ 1 ∧ piRank θ ≤ 2) :
    sigRank (wrapParams2 θ) ≤ 1 ∧ piRank (wrapParams2 θ) ≤ 2 := by
  have heq1 : bpRanks (“#1 = #2” : ArithmeticSemisentence 4) = (0, 0) := rfl
  have heq2 : bpRanks (“#0 = #3” : ArithmeticSemisentence 4) = (0, 0) := rfl
  simp only [wrapParams2, sigRank, piRank] at h ⊢
  change (bpRanks (∃¹ (∃¹ ((“#1 = #2” : ArithmeticSemisentence 4) ⋏
    (“#0 = #3” : ArithmeticSemisentence 4) ⋏ (Rew.subst ![#1, #0] ▹ θ))))).1 ≤ 1 ∧
    (bpRanks (∃¹ (∃¹ ((“#1 = #2” : ArithmeticSemisentence 4) ⋏
    (“#0 = #3” : ArithmeticSemisentence 4) ⋏ (Rew.subst ![#1, #0] ▹ θ))))).2 ≤ 2
  dsimp only [bpRanks]
  simp only [heq1, heq2, bpRanks_rew]
  split_ifs <;> omega

theorem sentTokLen_subst_wrapParams2_bnum (θ : ArithmeticSemisentence 2) :
    ∃ c d, ∀ k σ,
      sentTokLen (Semiformula.subst (wrapParams2 θ) ![bnum k, bnum (sentCode σ)]) ≤
        c + d * (Nat.log2 k + sentTokLen σ) := by
  let θInner : ArithmeticSemisentence 2 := Rew.subst ![#1, #0] ▹ θ
  refine ⟨(toksOfForm θInner).length + 20, 30, fun k σ => ?_⟩
  have h1 : (toksOfTerm (bnumAt (ξ := Empty) 2 k)).length ≤ 6 * Nat.log2 k + 1 :=
    bnumAux_tokLen_le k
  have h2 : (toksOfTerm (bnumAt (ξ := Empty) 2 (sentCode σ))).length ≤
      6 * Nat.log2 (sentCode σ) + 1 :=
    bnumAux_tokLen_le (sentCode σ)
  have h3 : Nat.log2 (sentCode σ) ≤ 5 * sentTokLen σ := log2_sentCode_le σ
  have hrew : Semiformula.subst (wrapParams2 θ) ![bnum k, bnum (sentCode σ)] =
      ∃¹ (∃¹ ((.rel (arity := 2) Language.ORing.Rel.eq ![#1, bnumAt 2 k]) ⋏
        ((.rel (arity := 2) Language.ORing.Rel.eq ![#0, bnumAt 2 (sentCode σ)]) ⋏ θInner))) := by
    let ω : Rew ℒₒᵣ Empty 4 Empty 2 := (Rew.subst ![bnum k, bnum (sentCode σ)]).q.q
    change ∃¹ (∃¹ (ω ▹ ((.rel (arity := 2) Language.ORing.Rel.eq ![#1, #2]) ⋏
      ((.rel (arity := 2) Language.ORing.Rel.eq ![#0, #3]) ⋏
        (Rew.subst ![#1, #0] ▹ θ))))) = _
    change ∃¹ (∃¹ ((.rel (arity := 2) Language.ORing.Rel.eq (ω ∘ ![#1, #2])) ⋏
      ((.rel (arity := 2) Language.ORing.Rel.eq (ω ∘ ![#0, #3])) ⋏
        (ω ▹ (Rew.subst ![#1, #0] ▹ θ))))) = _
    refine congrArg Semiformula.exs (congrArg Semiformula.exs
      (congrArg₂ Semiformula.and ?_ (congrArg₂ Semiformula.and ?_ ?_)))
    · congr 1; funext i; fin_cases i
      · simp [ω, Rew.q]
      · simp [ω, Rew.q, rew_bnumAux, bnum, bnumAt]
    · congr 1; funext i; fin_cases i
      · simp [ω, Rew.q]
      · simp [ω, Rew.q, rew_bnumAux, bnum, bnumAt]
    · rw [← TransitiveRewriting.comp_app]
      have hω : ω.comp (Rew.subst ![#1, #0]) = Rew.subst ![#1, #0] := by
        ext i
        · fin_cases i <;> simp [ω, Rew.q, Rew.comp_app]
        · exact Empty.elim i
      rw [hω]
  rw [sentTokLen, hrew]
  simp only [toksOfForm, toksOfTerm, toksOfBvar, List.length_cons, List.length_append,
    List.length_nil, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-! ### 3. Flat Gödel-`β` Layout and Semantic `ValidDAGV` in `𝗜𝚺₀` -/

section FlatLayoutAndSemantics

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- Total packed array length:
`5*nT + (nT + 1) + 7*nF + 8*nR + 6*nS + 4*nP + 3*(nP + 1) = 6*nT + 7*nF + 8*nR + 6*nS + 7*nP + 4`. -/
def dagTotalLen (nT nF nR nS nP : ℕ) : ℕ :=
  6 * nT + 7 * nF + 8 * nR + 6 * nS + 7 * nP + 4

def dagOffC (nT : V) : V := 5 * nT
def dagOffF (nT : V) : V := 6 * nT + 1
def dagOffR (nT nF : V) : V := dagOffF nT + 7 * nF
def dagOffS (nT nF nR : V) : V := dagOffR nT nF + 8 * nR
def dagOffP (nT nF nR nS : V) : V := dagOffS nT nF nR + 6 * nS
def dagOffH (nT nF nR nS nP : V) : V := dagOffP nT nF nR nS + 4 * nP
def dagOffD (nT nF nR nS nP : V) : V := dagOffH nT nF nR nS nP + nP + 1
def dagOffPow (nT nF nR nS nP : V) : V := dagOffD nT nF nR nS nP + nP + 1
def totalLenV (nT nF nR nS nP : V) : V := dagOffPow nT nF nR nS nP + nP + 1

/-! #### Record Field Accessors via `BetaCRT.beta` -/

noncomputable abbrev dagT [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d i k : V) : V := beta c d (5 * i + k)
noncomputable abbrev dagC [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT k : V) : V := beta c d (5 * nT + k)
noncomputable abbrev dagF [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offF i k : V) : V := beta c d (offF + 7 * i + k)
noncomputable abbrev dagR [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offR e k : V) : V := beta c d (offR + 8 * e + k)
noncomputable abbrev dagS [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offS i k : V) : V := beta c d (offS + 6 * i + k)
noncomputable abbrev dagP [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offP j k : V) : V := beta c d (offP + 4 * j + k)
noncomputable abbrev dagH [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offH j : V) : V := beta c d (offH + j)
noncomputable abbrev dagDH [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offD j : V) : V := beta c d (offD + j)
noncomputable abbrev dagP32 [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offPow k : V) : V := beta c d (offPow + k)

@[simp] lemma dagT_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d i : V) : dagT c d i 0 = beta c d (5 * i) := by
  simp [dagT]
@[simp] lemma dagC_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT : V) : dagC c d nT 0 = beta c d (5 * nT) := by
  simp [dagC]
@[simp] lemma dagF_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offF i : V) :
    dagF c d offF i 0 = beta c d (offF + 7 * i) := by simp [dagF]
@[simp] lemma dagR_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offR e : V) :
    dagR c d offR e 0 = beta c d (offR + 8 * e) := by simp [dagR]
@[simp] lemma dagS_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offS i : V) :
    dagS c d offS i 0 = beta c d (offS + 6 * i) := by simp [dagS]
@[simp] lemma dagP_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offP j : V) :
    dagP c d offP j 0 = beta c d (offP + 4 * j) := by simp [dagP]
@[simp] lemma dagP32_zero [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offPow : V) :
    dagP32 c d offPow 0 = beta c d offPow := by simp [dagP32]

/-- Pure `𝗣𝗔⁻` relational specification of `max` (`m = max x y`). -/
def IsMaxV (m x y : V) : Prop := (y ≤ x ∧ m = x) ∨ (x < y ∧ m = y)

/-- Pure `𝗣𝗔⁻` relational specification of `min` (`m = min x y`). -/
def IsMinV (m x y : V) : Prop := (x ≤ y ∧ m = x) ∨ (y < x ∧ m = y)

/-- Pure `𝗣𝗔⁻` relational specification of `flipTok` (`ft = flipTok t`). -/
def FlipTokRelV (t ft : V) : Prop :=
  (t < 7 ∧ ft = t) ∨
  (t = 7 ∧ ft = 8) ∨ (t = 8 ∧ ft = 7) ∨
  (t = 9 ∧ ft = 10) ∨ (t = 10 ∧ ft = 9) ∨
  (t = 11 ∧ ft = 12) ∨ (t = 12 ∧ ft = 11) ∨
  (t = 13 ∧ ft = 14) ∨ (t = 14 ∧ ft = 13) ∨
  (t = 15 ∧ ft = 16) ∨ (t = 16 ∧ ft = 15) ∨
  (16 < t ∧ ft = t)

/-- Local validity of term node `i` (`terms[i]`). -/
def TermRecOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d i : V) : Prop :=
  let tag := dagT c d i 0
  let a1 := dagT c d i 1
  let a2 := dagT c d i 2
  let minBv := dagT c d i 3
  let pos := dagT c d i 4
  ((tag = 0 ∨ tag = 1) ∧ a1 = 0 ∧ a2 = 0 ∧ minBv = 0 ∧ pos = 1) ∨
  (tag = 2 ∧ a2 = 0 ∧ minBv = a1 + 1 ∧ ((a1 = 0 ∧ pos = 0) ∨ (a1 ≠ 0 ∧ pos = 1))) ∨
  (tag = 3 ∧ a2 = 0 ∧ minBv = 0 ∧ pos = 1) ∨
  ((tag = 4 ∨ tag = 5) ∧ a1 < i ∧ a2 < i ∧
    IsMaxV minBv (dagT c d a1 3) (dagT c d a2 3) ∧
    IsMinV pos (dagT c d a1 4) (dagT c d a2 4))

/-- Recurrence step for the term cost prefix sum `C[i+1] = C[i] + cost(terms[i])`. -/
def TermCostStepV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT i : V) : Prop :=
  let tag := dagT c d i 0
  let a1 := dagT c d i 1
  ((tag = 2 ∨ tag = 3) ∧ dagC c d nT (i + 1) = dagC c d nT i + 1 + a1) ∨
  (tag ≠ 2 ∧ tag ≠ 3 ∧ dagC c d nT (i + 1) = dagC c d nT i + 1)

/-- Semantic check that `forms[body]` is `(#0 ≮ t) ⋎ ψ` with `t.Positive` and `ψ` `Δ₀`. -/
def IsBallBodyV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT nF offF body : V) : Prop :=
  let fb_a1 := dagF c d offF body 1
  let fb_a2 := dagF c d offF body 2
  let fl_a1 := dagF c d offF fb_a1 1
  let fl_a2 := dagF c d offF fb_a1 2
  dagF c d offF body 0 = 7 ∧ fb_a1 < nF ∧ fb_a2 < nF ∧
  dagF c d offF fb_a1 0 = 5 ∧
  dagF c d offF fb_a2 5 = 0 ∧ dagF c d offF fb_a2 6 = 0 ∧
  fl_a1 < nT ∧ fl_a2 < nT ∧
  dagT c d fl_a1 0 = 2 ∧ dagT c d fl_a1 1 = 0 ∧ dagT c d fl_a2 4 = 1

/-- Semantic check that `forms[body]` is `(#0 < t) ⋏ ψ` with `t.Positive` and `ψ` `Δ₀`. -/
def IsBexBodyV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT nF offF body : V) : Prop :=
  let fb_a1 := dagF c d offF body 1
  let fb_a2 := dagF c d offF body 2
  let fl_a1 := dagF c d offF fb_a1 1
  let fl_a2 := dagF c d offF fb_a1 2
  dagF c d offF body 0 = 6 ∧ fb_a1 < nF ∧ fb_a2 < nF ∧
  dagF c d offF fb_a1 0 = 4 ∧
  dagF c d offF fb_a2 5 = 0 ∧ dagF c d offF fb_a2 6 = 0 ∧
  fl_a1 < nT ∧ fl_a2 < nT ∧
  dagT c d fl_a1 0 = 2 ∧ dagT c d fl_a1 1 = 0 ∧ dagT c d fl_a2 4 = 1

/-- Local structural + `bv` + `bpRank` validity of formula node `i` (`forms[i]`). -/
def FormStructOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT nF offF i : V) : Prop :=
  let tag := dagF c d offF i 0
  let a1 := dagF c d offF i 1
  let a2 := dagF c d offF i 2
  let bv := dagF c d offF i 3
  let neg := dagF c d offF i 4
  let sr := dagF c d offF i 5
  let pr := dagF c d offF i 6
  bv ≤ nF ∧ neg < nF ∧
  (((tag = 0 ∨ tag = 1) ∧ a1 = 0 ∧ a2 = 0 ∧ sr = 0 ∧ pr = 0) ∨
   ((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) ∧ a1 < nT ∧ a2 < nT ∧ sr = 0 ∧ pr = 0 ∧
     dagT c d a1 3 ≤ bv ∧ dagT c d a2 3 ≤ bv) ∨
   ((tag = 6 ∨ tag = 7) ∧ a1 < i ∧ a2 < i ∧
     dagF c d offF a1 3 = bv ∧ dagF c d offF a2 3 = bv ∧
     IsMaxV sr (dagF c d offF a1 5) (dagF c d offF a2 5) ∧
     IsMaxV pr (dagF c d offF a1 6) (dagF c d offF a2 6)) ∨
   (tag = 8 ∧ a1 < i ∧ a2 = 0 ∧ dagF c d offF a1 3 = bv + 1 ∧
     ((IsBallBodyV c d nT nF offF a1 ∧ sr = 0 ∧ pr = 0) ∨
      (¬IsBallBodyV c d nT nF offF a1 ∧ IsMaxV pr 1 (dagF c d offF a1 6) ∧ sr = pr + 1))) ∨
   (tag = 9 ∧ a1 < i ∧ a2 = 0 ∧ dagF c d offF a1 3 = bv + 1 ∧
     ((IsBexBodyV c d nT nF offF a1 ∧ sr = 0 ∧ pr = 0) ∨
      (¬IsBexBodyV c d nT nF offF a1 ∧ IsMaxV sr 1 (dagF c d offF a1 5) ∧ pr = sr + 1))))

/-- Local De Morgan negation consistency of `forms[i].neg`. -/
def FormNegOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nF offF i : V) : Prop :=
  let tag := dagF c d offF i 0
  let a1 := dagF c d offF i 1
  let a2 := dagF c d offF i 2
  let bv := dagF c d offF i 3
  let neg := dagF c d offF i 4
  let sr := dagF c d offF i 5
  let pr := dagF c d offF i 6
  neg < nF ∧
  dagF c d offF neg 4 = i ∧ dagF c d offF neg 3 = bv ∧
  dagF c d offF neg 5 = pr ∧ dagF c d offF neg 6 = sr ∧
  ((tag = 0 ∧ dagF c d offF neg 0 = 1) ∨
   (tag = 1 ∧ dagF c d offF neg 0 = 0) ∨
   (tag = 2 ∧ dagF c d offF neg 0 = 3 ∧ dagF c d offF neg 1 = a1 ∧ dagF c d offF neg 2 = a2) ∨
   (tag = 3 ∧ dagF c d offF neg 0 = 2 ∧ dagF c d offF neg 1 = a1 ∧ dagF c d offF neg 2 = a2) ∨
   (tag = 4 ∧ dagF c d offF neg 0 = 5 ∧ dagF c d offF neg 1 = a1 ∧ dagF c d offF neg 2 = a2) ∨
   (tag = 5 ∧ dagF c d offF neg 0 = 4 ∧ dagF c d offF neg 1 = a1 ∧ dagF c d offF neg 2 = a2) ∨
   (tag = 6 ∧ dagF c d offF neg 0 = 7 ∧ a1 < nF ∧ a2 < nF ∧
     dagF c d offF neg 1 = dagF c d offF a1 4 ∧ dagF c d offF neg 2 = dagF c d offF a2 4) ∨
   (tag = 7 ∧ dagF c d offF neg 0 = 6 ∧ a1 < nF ∧ a2 < nF ∧
     dagF c d offF neg 1 = dagF c d offF a1 4 ∧ dagF c d offF neg 2 = dagF c d offF a2 4) ∨
   (tag = 8 ∧ dagF c d offF neg 0 = 9 ∧ a1 < nF ∧ dagF c d offF neg 1 = dagF c d offF a1 4) ∨
   (tag = 9 ∧ dagF c d offF neg 0 = 8 ∧ a1 < nF ∧ dagF c d offF neg 1 = dagF c d offF a1 4))

/-- Helper: child rewrite witness match for `rws[childIdx]`. -/
def RwChildMatchV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offR wantIsForm kind tIdx depth src dst childIdx : V) :
    Prop :=
  dagR c d offR childIdx 0 = wantIsForm ∧
  dagR c d offR childIdx 1 = kind ∧
  dagR c d offR childIdx 2 = tIdx ∧
  dagR c d offR childIdx 3 = depth ∧
  dagR c d offR childIdx 4 = src ∧
  dagR c d offR childIdx 5 = dst

/-- Local validity of rewrite witness `rws[e]`. -/
def RwRecOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT nF offF offR e : V) : Prop :=
  let isForm := dagR c d offR e 0
  let kind := dagR c d offR e 1
  let tIdx := dagR c d offR e 2
  let depth := dagR c d offR e 3
  let src := dagR c d offR e 4
  let dst := dagR c d offR e 5
  let c1 := dagR c d offR e 6
  let c2 := dagR c d offR e 7
  kind < 4 ∧ depth ≤ nF ∧
  ((kind = 0 ∧ tIdx < nT ∧ dagT c d tIdx 3 = 0) ∨ (kind ≠ 0 ∧ tIdx = 0)) ∧
  ((isForm = 0 ∧ src < nT ∧ dst < nT ∧
    let ts_tag := dagT c d src 0; let ts_a1 := dagT c d src 1; let ts_a2 := dagT c d src 2
    let td_tag := dagT c d dst 0; let td_a1 := dagT c d dst 1; let td_a2 := dagT c d dst 2
    (((ts_tag = 0 ∨ ts_tag = 1) ∧ c1 = 0 ∧ c2 = 0 ∧ td_tag = ts_tag) ∨
     (ts_tag = 2 ∧ c1 = 0 ∧ c2 = 0 ∧
       ((kind = 0 ∧
          ((ts_a1 < depth ∧ td_tag = 2 ∧ td_a1 = ts_a1) ∨
           (ts_a1 = depth ∧ dst = tIdx) ∨
           (depth < ts_a1 ∧ td_tag = 2 ∧ td_a1 + 1 = ts_a1))) ∨
        (kind = 1 ∧
          ((ts_a1 = depth ∧ td_tag = 4 ∧ td_a1 < nT ∧ td_a2 < nT ∧
            dagT c d td_a1 0 = 2 ∧ dagT c d td_a1 1 = depth ∧ dagT c d td_a2 0 = 1) ∨
           (ts_a1 ≠ depth ∧ td_tag = 2 ∧ td_a1 = ts_a1))) ∨
        ((kind = 2 ∨ kind = 3) ∧ ts_a1 < depth ∧ td_tag = 2 ∧ td_a1 = ts_a1))) ∨
     (ts_tag = 3 ∧ c1 = 0 ∧ c2 = 0 ∧
       ((kind = 2 ∧ ((ts_a1 = 0 ∧ td_tag = 2 ∧ td_a1 = depth) ∨
                     (ts_a1 ≠ 0 ∧ td_tag = 3 ∧ td_a1 + 1 = ts_a1))) ∨
        (kind ≠ 2 ∧ td_tag = 3 ∧ td_a1 = ts_a1))) ∨
     ((ts_tag = 4 ∨ ts_tag = 5) ∧ td_tag = ts_tag ∧ c1 < e ∧ c2 < e ∧
       RwChildMatchV c d offR 0 kind tIdx depth ts_a1 td_a1 c1 ∧
       RwChildMatchV c d offR 0 kind tIdx depth ts_a2 td_a2 c2))) ∨
   (isForm = 1 ∧ src < nF ∧ dst < nF ∧
    let fs_tag := dagF c d offF src 0; let fs_a1 := dagF c d offF src 1
    let fs_a2 := dagF c d offF src 2; let fs_bv := dagF c d offF src 3
    let fd_tag := dagF c d offF dst 0; let fd_a1 := dagF c d offF dst 1
    let fd_a2 := dagF c d offF dst 2; let fd_bv := dagF c d offF dst 3
    ((kind = 0 ∧ fs_bv = depth + 1 ∧ fd_bv = depth) ∨
     (kind = 1 ∧ fs_bv = depth + 1 ∧ fd_bv = depth + 1) ∨
     ((kind = 2 ∨ kind = 3) ∧ fs_bv = depth ∧ fd_bv = depth + 1)) ∧
    fd_tag = fs_tag ∧
    (((fs_tag = 0 ∨ fs_tag = 1) ∧ c1 = 0 ∧ c2 = 0) ∨
     ((fs_tag = 2 ∨ fs_tag = 3 ∨ fs_tag = 4 ∨ fs_tag = 5) ∧ c1 < e ∧ c2 < e ∧
       RwChildMatchV c d offR 0 kind tIdx depth fs_a1 fd_a1 c1 ∧
       RwChildMatchV c d offR 0 kind tIdx depth fs_a2 fd_a2 c2) ∨
     ((fs_tag = 6 ∨ fs_tag = 7) ∧ c1 < e ∧ c2 < e ∧
       RwChildMatchV c d offR 1 kind tIdx depth fs_a1 fd_a1 c1 ∧
       RwChildMatchV c d offR 1 kind tIdx depth fs_a2 fd_a2 c2) ∨
     ((fs_tag = 8 ∨ fs_tag = 9) ∧ c1 < e ∧ c2 = 0 ∧
       RwChildMatchV c d offR 1 kind tIdx (depth + 1) fs_a1 fd_a1 c1))))

/-- Local validity of Polish parse table entry `parse[j]`. -/
def ParseRecOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT nF nP offF offP j : V) : Prop :=
  let tok := dagP c d offP j 0
  let endPos := dagP c d offP j 1
  let node := dagP c d offP j 2
  let isForm := dagP c d offP j 3
  j < endPos ∧ endPos ≤ nP ∧
  ((isForm = 0 ∧ node < nT ∧
    let tn_tag := dagT c d node 0; let tn_a1 := dagT c d node 1; let tn_a2 := dagT c d node 2
    ((tok = 1 ∧ endPos = j + 1 ∧ tn_tag = 0) ∨
     (tok = 2 ∧ endPos = j + 1 ∧ tn_tag = 1) ∨
     (tok = 5 ∧ endPos = j + 1 ∧ tn_tag = 2 ∧ tn_a1 = 0) ∨
     (tok = 6 ∧ j + 1 < nP ∧
       dagP c d offP (j + 1) 3 = 0 ∧ endPos = dagP c d offP (j + 1) 1 ∧
       tn_tag = 2 ∧ dagP c d offP (j + 1) 2 < nT ∧
       dagT c d (dagP c d offP (j + 1) 2) 0 = 2 ∧
       tn_a1 = dagT c d (dagP c d offP (j + 1) 2) 1 + 1) ∨
     ((tok = 3 ∨ tok = 4) ∧ j + 1 < nP ∧
       let p1_end := dagP c d offP (j + 1) 1
       let p1_node := dagP c d offP (j + 1) 2
       dagP c d offP (j + 1) 3 = 0 ∧ p1_end < nP ∧
       dagP c d offP p1_end 3 = 0 ∧ endPos = dagP c d offP p1_end 1 ∧
       tn_tag = tok + 1 ∧ tn_a1 = p1_node ∧ tn_a2 = dagP c d offP p1_end 2))) ∨
   (isForm = 1 ∧ node < nF ∧
    let fn_tag := dagF c d offF node 0; let fn_a1 := dagF c d offF node 1
    let fn_a2 := dagF c d offF node 2
    ((tok = 7 ∧ endPos = j + 1 ∧ fn_tag = 0) ∨
     (tok = 8 ∧ endPos = j + 1 ∧ fn_tag = 1) ∨
     ((tok = 9 ∨ tok = 10 ∨ tok = 11 ∨ tok = 12) ∧ j + 1 < nP ∧
       let p1_end := dagP c d offP (j + 1) 1
       let p1_node := dagP c d offP (j + 1) 2
       dagP c d offP (j + 1) 3 = 0 ∧ p1_end < nP ∧
       dagP c d offP p1_end 3 = 0 ∧ endPos = dagP c d offP p1_end 1 ∧
       fn_tag + 7 = tok ∧ fn_a1 = p1_node ∧ fn_a2 = dagP c d offP p1_end 2) ∨
     ((tok = 13 ∨ tok = 14) ∧ j + 1 < nP ∧
       let p1_end := dagP c d offP (j + 1) 1
       let p1_node := dagP c d offP (j + 1) 2
       dagP c d offP (j + 1) 3 = 1 ∧ p1_end < nP ∧
       dagP c d offP p1_end 3 = 1 ∧ endPos = dagP c d offP p1_end 1 ∧
       fn_tag + 7 = tok ∧ fn_a1 = p1_node ∧ fn_a2 = dagP c d offP p1_end 2) ∨
     ((tok = 15 ∨ tok = 16) ∧ j + 1 < nP ∧
       dagP c d offP (j + 1) 3 = 1 ∧ endPos = dagP c d offP (j + 1) 1 ∧
       fn_tag + 7 = tok ∧ fn_a1 = dagP c d offP (j + 1) 2))))

/-- Local Horner suffix-code & power-of-32 recurrences at parse index `j < nP`. -/
def HornerOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d offP offH offD offPow j : V) : Prop :=
  let tok := dagP c d offP j 0
  dagH c d offH j = tok + 32 * dagH c d offH (j + 1) ∧
  (∃ ft < 17, FlipTokRelV tok ft ∧ dagDH c d offD j = ft + 32 * dagDH c d offD (j + 1)) ∧
  dagP32 c d offPow (j + 1) = 32 * dagP32 c d offPow j

/-- Semantic implication unwrap `forms[idx] = ∼p ⋎ q`. -/
def UnwrapImpV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nF offF idx p q : V) : Prop :=
  idx < nF ∧ dagF c d offF idx 0 = 7 ∧ dagF c d offF idx 1 < nF ∧
  p = dagF c d offF (dagF c d offF idx 1) 4 ∧ q = dagF c d offF idx 2

/-- Local validity of proof step `steps[i]`. -/
def StepRecOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (restrict : Bool)
    (c d nT nF nR nP offF offR offS offP offH offD offPow i : V) : Prop :=
  let form := dagS c d offS i 0
  let rule := dagS c d offS i 1
  let a1 := dagS c d offS i 2
  let a2 := dagS c d offS i 3
  let a3 := dagS c d offS i 4
  let a4 := dagS c d offS i 5
  form < nF ∧ dagF c d offF form 3 = 0 ∧ (rule = 11 ∨ (a3 = 0 ∧ a4 = 0)) ∧
  ((rule = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ dagF c d offF form 0 = 0) ∨
   (rule = 1 ∧ a1 = 0 ∧ a2 = 0 ∧
     ∃ p rhs q p', UnwrapImpV c d nF offF form p rhs ∧ UnwrapImpV c d nF offF rhs q p' ∧ p = p') ∨
   (rule = 2 ∧ a1 = 0 ∧ a2 = 0 ∧
     ∃ lhs rhs p1 qr pq pr q1 r1 p2 q2 p3 r2,
       UnwrapImpV c d nF offF form lhs rhs ∧
       UnwrapImpV c d nF offF lhs p1 qr ∧
       UnwrapImpV c d nF offF rhs pq pr ∧
       UnwrapImpV c d nF offF qr q1 r1 ∧
       UnwrapImpV c d nF offF pq p2 q2 ∧
       UnwrapImpV c d nF offF pr p3 r2 ∧
       p1 = p2 ∧ p1 = p3 ∧ q1 = q2 ∧ r1 = r2) ∨
   (rule = 3 ∧ a1 = 0 ∧ a2 = 0 ∧
     ∃ lhs rhs np nq q p,
       UnwrapImpV c d nF offF form lhs rhs ∧
       UnwrapImpV c d nF offF lhs np nq ∧
       UnwrapImpV c d nF offF rhs q p ∧
       p < nF ∧ q < nF ∧ np = dagF c d offF p 4 ∧ nq = dagF c d offF q 4) ∨
   (rule = 4 ∧ a2 = 0 ∧ a1 < nR ∧
     ∃ lhs rhs, UnwrapImpV c d nF offF form lhs rhs ∧ lhs < nF ∧
       dagF c d offF lhs 0 = 8 ∧
       dagR c d offR a1 0 = 1 ∧ dagR c d offR a1 1 = 0 ∧ dagR c d offR a1 3 = 0 ∧
       dagR c d offR a1 4 = dagF c d offF lhs 1 ∧ dagR c d offR a1 5 = rhs) ∨
   (rule = 5 ∧ a1 = 0 ∧ a2 = 0 ∧
     ∃ lhs rhs ap aq p1 q1,
       UnwrapImpV c d nF offF form lhs rhs ∧ lhs < nF ∧
       UnwrapImpV c d nF offF rhs ap aq ∧
       dagF c d offF lhs 0 = 8 ∧
       UnwrapImpV c d nF offF (dagF c d offF lhs 1) p1 q1 ∧
       ap < nF ∧ aq < nF ∧
       dagF c d offF ap 0 = 8 ∧ dagF c d offF aq 0 = 8 ∧
       dagF c d offF ap 1 = p1 ∧ dagF c d offF aq 1 = q1) ∨
   (rule = 6 ∧ a2 = 0 ∧ a1 < nR ∧
     ∃ lhs rhs, UnwrapImpV c d nF offF form lhs rhs ∧ rhs < nF ∧
       dagF c d offF rhs 0 = 8 ∧
       dagR c d offR a1 0 = 1 ∧ dagR c d offR a1 1 = 3 ∧ dagR c d offR a1 3 = 0 ∧
       dagR c d offR a1 4 = lhs ∧ dagR c d offR a1 5 = dagF c d offF rhs 1) ∨
   (rule = 7 ∧ a2 < nP ∧
     dagP c d offP a2 3 = 1 ∧ dagP c d offP a2 2 = form ∧
     ∃ m : Fin 26,
       a1 = (m.val : V) ∧
       dagP c d offP a2 1 = a2 + ((toksOfForm paMinusAxioms[m.val]).length : V) ∧
       dagH c d offH a2 = (sentCode paMinusAxioms[m.val] : V) +
         dagP32 c d offPow ((toksOfForm paMinusAxioms[m.val]).length : V) *
           dagH c d offH (dagP c d offP a2 1)) ∨
   (rule = 8 ∧ a1 < nR ∧ a2 < nR ∧
     ∃ phi0 rhs stepAll conclAll phi1 phiS,
       UnwrapImpV c d nF offF form phi0 rhs ∧
       UnwrapImpV c d nF offF rhs stepAll conclAll ∧
       stepAll < nF ∧ conclAll < nF ∧
       dagF c d offF stepAll 0 = 8 ∧ dagF c d offF conclAll 0 = 8 ∧
       UnwrapImpV c d nF offF (dagF c d offF stepAll 1) phi1 phiS ∧
       dagR c d offR a1 2 < nT ∧ dagF c d offF conclAll 1 < nF ∧
       phi1 = dagF c d offF conclAll 1 ∧
       dagR c d offR a1 0 = 1 ∧ dagR c d offR a1 1 = 0 ∧
       dagT c d (dagR c d offR a1 2) 0 = 0 ∧
       dagR c d offR a1 3 = 0 ∧ dagR c d offR a1 4 = phi1 ∧ dagR c d offR a1 5 = phi0 ∧
       dagR c d offR a2 0 = 1 ∧ dagR c d offR a2 1 = 1 ∧
       dagR c d offR a2 3 = 0 ∧ dagR c d offR a2 4 = phi1 ∧ dagR c d offR a2 5 = phiS ∧
       (if restrict then dagF c d offF (dagF c d offF conclAll 1) 5 ≤ 1 else True)) ∨
   (rule = 9 ∧ a1 < i ∧ a2 < i ∧
     ∃ p q, UnwrapImpV c d nF offF (dagS c d offS a1 0) p q ∧
       p = dagS c d offS a2 0 ∧ q = form) ∨
   (rule = 10 ∧ a1 < i ∧ a2 < nR ∧
     dagF c d offF form 0 = 8 ∧
     dagR c d offR a2 0 = 1 ∧ dagR c d offR a2 1 = 2 ∧ dagR c d offR a2 3 = 0 ∧
     dagR c d offR a2 4 = dagS c d offS a1 0 ∧ dagR c d offR a2 5 = dagF c d offF form 1) ∨
   (rule = 11 ∧ a1 < i ∧ a2 < i ∧ a3 < nP ∧ a4 < nP ∧ a3 + 1 < nP ∧
     dagP c d offP a3 3 = 1 ∧ dagP c d offP a3 2 = dagS c d offS a1 0 ∧
     dagP c d offP a3 0 = 14 ∧
     dagP c d offP a4 3 = 1 ∧ dagP c d offP a4 2 = dagS c d offS a2 0 ∧
     let pL_end := dagP c d offP (a3 + 1) 1
     let pA_end := dagP c d offP a4 1
     pL_end < nP ∧ dagP c d offP pL_end 2 = form ∧
     ∃ len < nP + 1,
       (a3 + 1) + len = pL_end ∧ a4 + len = pA_end ∧
       dagH c d offH (a3 + 1) + dagP32 c d offPow len * dagDH c d offD pA_end =
         dagDH c d offD a4 + dagP32 c d offPow len * dagH c d offH pL_end))

/-- Semantic final conclusion check (including zero-overhead EFQ clause). -/
def ConclOkV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF nS nP offF offS offP offH offPow conclP x : V) : Prop :=
  ∃ lastIdx < nS, lastIdx + 1 = nS ∧
    let lastForm := dagS c d offS lastIdx 0
    (lastForm < nF ∧ dagF c d offF lastForm 0 = 1) ∨
    (dagP c d offP conclP 3 = 1 ∧ dagP c d offP conclP 2 = lastForm ∧
      ∃ len < nP + 1,
        conclP + len = dagP c d offP conclP 1 ∧
        dagH c d offH conclP = x + dagP32 c d offPow len * dagH c d offH (dagP c d offP conclP 1))

/-- Full validity of a Gödel-`β`-packed DAG proof with explicit counts `(nT, nF, nR, nS, nP, conclP)`. -/
def ValidDAGVAt [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (restrict : Bool)
    (c d a x nT nF nR nS nP conclP : V) : Prop :=
  let offF := dagOffF nT
  let offR := dagOffR nT nF
  let offS := dagOffS nT nF nR
  let offP := dagOffP nT nF nR nS
  let offH := dagOffH nT nF nR nS nP
  let offD := dagOffD nT nF nR nS nP
  let offPow := dagOffPow nT nF nR nS nP
  nT ≤ a ∧ nF ≤ a ∧ nR ≤ a ∧ nS ≤ a ∧ nP ≤ a ∧
  0 < nS ∧ conclP < nP ∧
  dagC c d nT 0 = 0 ∧
  dagC c d nT nT + nF + nR + nS + nP ≤ a ∧
  dagH c d offH nP = 0 ∧
  dagDH c d offD nP = 0 ∧
  dagP32 c d offPow 0 = 1 ∧
  (∀ i < nT, TermRecOkV c d i ∧ TermCostStepV c d nT i) ∧
  (∀ i < nF, FormStructOkV c d nT nF offF i ∧ FormNegOkV c d nF offF i ∧
    (if restrict then dagF c d offF i 5 ≤ 10 ∧ dagF c d offF i 6 ≤ 10 else True)) ∧
  (∀ e < nR, RwRecOkV c d nT nF offF offR e) ∧
  (∀ j < nP, ParseRecOkV c d nT nF nP offF offP j ∧ HornerOkV c d offP offH offD offPow j) ∧
  (∀ i < nS, StepRecOkV restrict c d nT nF nR nP offF offR offS offP offH offD offPow i) ∧
  ConclOkV c d nF nS nP offF offS offP offH offPow conclP x

/-- Semantic validity of `(c, d)` as a length-`≤ a` DAG proof of code `x`. -/
def ValidDAGV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (restrict : Bool) (c d a x : V) : Prop :=
  ∃ nT ≤ a, ∃ nF ≤ a, ∃ nR ≤ a, ∃ nS ≤ a, ∃ nP ≤ a, ∃ conclP < nP,
    ValidDAGVAt restrict c d a x nT nF nR nS nP conclP

/-- Semantic `Σ₁` resource-bounded provability in `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀`. -/
def BoxCoreV [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (restrict : Bool) (a x : V) : Prop :=
  ∃ c d, ValidDAGV restrict c d a x

end FlatLayoutAndSemantics

/-! ### 4. Modular `SmallD0` Builders for `validDAGBody`, `boxPASemi`, and `boxISigma1Semi` -/

namespace SmallD0

section MultiFieldCombinators

variable {V : Type*} [ORingStructure V]

lemma eval_conj {n : ℕ} (e : Fin n → V) : ∀ (l : List (SmallD0 n)),
    V ⊧/e (conj l).toForm ↔ ∀ φ ∈ l, V ⊧/e φ.toForm
  | [] => by simp [conj]
  | [φ] => by simp [conj]
  | φ :: ψ :: rest => by
      simp only [conj, eval_and, eval_conj e (ψ :: rest), List.mem_cons, forall_eq_or_imp]

lemma eval_disj {n : ℕ} (e : Fin n → V) : ∀ (l : List (SmallD0 n)),
    V ⊧/e (disj l).toForm ↔ ∃ φ ∈ l, V ⊧/e φ.toForm
  | [] => by simp [disj]
  | [φ] => by simp [disj]
  | φ :: ψ :: rest => by
      simp only [disj, eval_or, eval_disj e (ψ :: rest), List.mem_cons, exists_eq_or_imp]

lemma bexBoundsLe_conj [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ} (e : Fin n → V) :
    ∀ {l : List (SmallD0 n)},
      (∀ φ ∈ l, φ.BexBoundsLe W e) → (conj l).BexBoundsLe W e
  | [], _ => trivial
  | [φ], h => h φ (List.mem_cons_self ..)
  | φ :: _ :: _, h =>
      ⟨h φ (List.mem_cons_self ..),
        bexBoundsLe_conj e fun χ hχ => h χ (List.mem_cons_of_mem φ hχ)⟩

lemma bexBoundsLe_disj [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ} (e : Fin n → V) :
    ∀ {l : List (SmallD0 n)},
      (∀ φ ∈ l, φ.BexBoundsLe W e) → (disj l).BexBoundsLe W e
  | [], _ => trivial
  | [φ], h => h φ (List.mem_cons_self ..)
  | φ :: _ :: _, h =>
      ⟨h φ (List.mem_cons_self ..),
        bexBoundsLe_disj e fun χ hχ => h χ (List.mem_cons_of_mem φ hχ)⟩

/-- Bind 4 consecutive `beta` fields `#0 = base+0 .. #3 = base+3`. -/
def letBeta4 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 4)) : SmallD0 n :=
  let c1 := Rew.bShift c; let d1 := Rew.bShift d; let b1 := Rew.bShift base
  let c2 := Rew.bShift c1; let d2 := Rew.bShift d1; let b2 := Rew.bShift b1
  let c3 := Rew.bShift c2; let d3 := Rew.bShift d2; let b3 := Rew.bShift b2
  letBeta c d (tAdd base (tNum 3)) <|
    letBeta c1 d1 (tAdd b1 (tNum 2)) <|
      letBeta c2 d2 (tAdd b2 (tNum 1)) <|
        letBeta c3 d3 b3 body

/-- Bind 5 consecutive `beta` fields `#0 = base+0 .. #4 = base+4`. -/
def letBeta5 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 5)) : SmallD0 n :=
  let c1 := Rew.bShift c; let d1 := Rew.bShift d; let b1 := Rew.bShift base
  letBeta c d (tAdd base (tNum 4)) (letBeta4 c1 d1 b1 body)

/-- Bind 6 consecutive `beta` fields `#0 = base+0 .. #5 = base+5`. -/
def letBeta6 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 6)) : SmallD0 n :=
  let c1 := Rew.bShift c; let d1 := Rew.bShift d; let b1 := Rew.bShift base
  letBeta c d (tAdd base (tNum 5)) (letBeta5 c1 d1 b1 body)

/-- Bind 7 consecutive `beta` fields `#0 = base+0 .. #6 = base+6`. -/
def letBeta7 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 7)) : SmallD0 n :=
  let c1 := Rew.bShift c; let d1 := Rew.bShift d; let b1 := Rew.bShift base
  letBeta c d (tAdd base (tNum 6)) (letBeta6 c1 d1 b1 body)

/-- Bind 8 consecutive `beta` fields `#0 = base+0 .. #7 = base+7`. -/
def letBeta8 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 8)) : SmallD0 n :=
  let c1 := Rew.bShift c; let d1 := Rew.bShift d; let b1 := Rew.bShift base
  letBeta c d (tAdd base (tNum 7)) (letBeta7 c1 d1 b1 body)

lemma eval_letBeta4 [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {n : ℕ} (c d base : ArithTerm n)
    (body : SmallD0 (n + 4)) (e : Fin n → V) :
    V ⊧/e (letBeta4 c d base body).toForm ↔
      V ⊧/(beta (c.valb e) (d.valb e) (base.valb e) :>
           beta (c.valb e) (d.valb e) (base.valb e + 1) :>
           beta (c.valb e) (d.valb e) (base.valb e + 2) :>
           beta (c.valb e) (d.valb e) (base.valb e + 3) :> e) body.toForm := by
  simp [letBeta4, eval_letBeta]

lemma eval_letBeta5 [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {n : ℕ} (c d base : ArithTerm n)
    (body : SmallD0 (n + 5)) (e : Fin n → V) :
    V ⊧/e (letBeta5 c d base body).toForm ↔
      V ⊧/(beta (c.valb e) (d.valb e) (base.valb e) :>
           beta (c.valb e) (d.valb e) (base.valb e + 1) :>
           beta (c.valb e) (d.valb e) (base.valb e + 2) :>
           beta (c.valb e) (d.valb e) (base.valb e + 3) :>
           beta (c.valb e) (d.valb e) (base.valb e + 4) :> e) body.toForm := by
  simp [letBeta5, eval_letBeta, eval_letBeta4]

lemma eval_letBeta6 [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {n : ℕ} (c d base : ArithTerm n)
    (body : SmallD0 (n + 6)) (e : Fin n → V) :
    V ⊧/e (letBeta6 c d base body).toForm ↔
      V ⊧/(beta (c.valb e) (d.valb e) (base.valb e) :>
           beta (c.valb e) (d.valb e) (base.valb e + 1) :>
           beta (c.valb e) (d.valb e) (base.valb e + 2) :>
           beta (c.valb e) (d.valb e) (base.valb e + 3) :>
           beta (c.valb e) (d.valb e) (base.valb e + 4) :>
           beta (c.valb e) (d.valb e) (base.valb e + 5) :> e) body.toForm := by
  simp [letBeta6, eval_letBeta, eval_letBeta5]

lemma eval_letBeta7 [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {n : ℕ} (c d base : ArithTerm n)
    (body : SmallD0 (n + 7)) (e : Fin n → V) :
    V ⊧/e (letBeta7 c d base body).toForm ↔
      V ⊧/(beta (c.valb e) (d.valb e) (base.valb e) :>
           beta (c.valb e) (d.valb e) (base.valb e + 1) :>
           beta (c.valb e) (d.valb e) (base.valb e + 2) :>
           beta (c.valb e) (d.valb e) (base.valb e + 3) :>
           beta (c.valb e) (d.valb e) (base.valb e + 4) :>
           beta (c.valb e) (d.valb e) (base.valb e + 5) :>
           beta (c.valb e) (d.valb e) (base.valb e + 6) :> e) body.toForm := by
  simp [letBeta7, eval_letBeta, eval_letBeta6]

lemma eval_letBeta8 [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {n : ℕ} (c d base : ArithTerm n)
    (body : SmallD0 (n + 8)) (e : Fin n → V) :
    V ⊧/e (letBeta8 c d base body).toForm ↔
      V ⊧/(beta (c.valb e) (d.valb e) (base.valb e) :>
           beta (c.valb e) (d.valb e) (base.valb e + 1) :>
           beta (c.valb e) (d.valb e) (base.valb e + 2) :>
           beta (c.valb e) (d.valb e) (base.valb e + 3) :>
           beta (c.valb e) (d.valb e) (base.valb e + 4) :>
           beta (c.valb e) (d.valb e) (base.valb e + 5) :>
           beta (c.valb e) (d.valb e) (base.valb e + 6) :>
           beta (c.valb e) (d.valb e) (base.valb e + 7) :> e) body.toForm := by
  simp [letBeta8, eval_letBeta, eval_letBeta7]

@[simp] lemma noBall_letBeta4 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 4)) :
    (letBeta4 c d base body).noBall = body.noBall := by simp [letBeta4]
@[simp] lemma noBall_letBeta5 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 5)) :
    (letBeta5 c d base body).noBall = body.noBall := by simp [letBeta5]
@[simp] lemma noBall_letBeta6 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 6)) :
    (letBeta6 c d base body).noBall = body.noBall := by simp [letBeta6]
@[simp] lemma noBall_letBeta7 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 7)) :
    (letBeta7 c d base body).noBall = body.noBall := by simp [letBeta7]
@[simp] lemma noBall_letBeta8 {n : ℕ} (c d base : ArithTerm n) (body : SmallD0 (n + 8)) :
    (letBeta8 c d base body).noBall = body.noBall := by simp [letBeta8]

lemma bexBoundsLe_letBeta4 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ}
    (c d base : ArithTerm n) (body : SmallD0 (n + 4)) (e : Fin n → V)
    (hcW : c.valb e ≤ W)
    (hbody : ∀ u0 u1 u2 u3, body.BexBoundsLe W (u0 :> u1 :> u2 :> u3 :> e)) :
    (letBeta4 c d base body).BexBoundsLe W e := by
  refine bexBoundsLe_letBeta _ _ _ _ e hcW fun u3 _ => ?_
  refine bexBoundsLe_letBeta _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun u2 _ => ?_
  refine bexBoundsLe_letBeta _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun u1 _ => ?_
  refine bexBoundsLe_letBeta _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun u0 _ => ?_
  exact hbody u0 u1 u2 u3

lemma bexBoundsLe_letBeta5 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ}
    (c d base : ArithTerm n) (body : SmallD0 (n + 5)) (e : Fin n → V)
    (hcW : c.valb e ≤ W)
    (hbody : ∀ u0 u1 u2 u3 u4, body.BexBoundsLe W (u0 :> u1 :> u2 :> u3 :> u4 :> e)) :
    (letBeta5 c d base body).BexBoundsLe W e := by
  refine bexBoundsLe_letBeta _ _ _ _ e hcW fun u4 _ => ?_
  exact bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun u0 u1 u2 u3 =>
    hbody u0 u1 u2 u3 u4

lemma bexBoundsLe_letBeta6 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ}
    (c d base : ArithTerm n) (body : SmallD0 (n + 6)) (e : Fin n → V)
    (hcW : c.valb e ≤ W)
    (hbody : ∀ u0 u1 u2 u3 u4 u5,
      body.BexBoundsLe W (u0 :> u1 :> u2 :> u3 :> u4 :> u5 :> e)) :
    (letBeta6 c d base body).BexBoundsLe W e := by
  refine bexBoundsLe_letBeta _ _ _ _ e hcW fun u5 _ => ?_
  exact bexBoundsLe_letBeta5 _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun u0 u1 u2 u3 u4 =>
    hbody u0 u1 u2 u3 u4 u5

lemma bexBoundsLe_letBeta7 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ}
    (c d base : ArithTerm n) (body : SmallD0 (n + 7)) (e : Fin n → V)
    (hcW : c.valb e ≤ W)
    (hbody : ∀ u0 u1 u2 u3 u4 u5 u6,
      body.BexBoundsLe W (u0 :> u1 :> u2 :> u3 :> u4 :> u5 :> u6 :> e)) :
    (letBeta7 c d base body).BexBoundsLe W e := by
  refine bexBoundsLe_letBeta _ _ _ _ e hcW fun u6 _ => ?_
  exact bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun u0 u1 u2 u3 u4 u5 =>
    hbody u0 u1 u2 u3 u4 u5 u6

lemma bexBoundsLe_letBeta8 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ}
    (c d base : ArithTerm n) (body : SmallD0 (n + 8)) (e : Fin n → V)
    (hcW : c.valb e ≤ W)
    (hbody : ∀ u0 u1 u2 u3 u4 u5 u6 u7,
      body.BexBoundsLe W (u0 :> u1 :> u2 :> u3 :> u4 :> u5 :> u6 :> u7 :> e)) :
    (letBeta8 c d base body).BexBoundsLe W e := by
  refine bexBoundsLe_letBeta _ _ _ _ e hcW fun u7 _ => ?_
  exact bexBoundsLe_letBeta7 _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun u0 u1 u2 u3 u4 u5 u6 =>
    hbody u0 u1 u2 u3 u4 u5 u6 u7

/-- Unwrap an implication `forms[idx] = ∼p ⋎ q`, binding `#0 = p`, `#1 = q` in `body`. -/
def withUnwrapImp {n : ℕ} (c d nF offF idx : ArithTerm n) (body : SmallD0 (n + 2)) : SmallD0 n :=
  let base := tAdd offF (tMul (tNum 7) idx)
  let c1 := Rew.bShift c; let d1 := Rew.bShift d; let nF1 := Rew.bShift nF
  let offF1 := Rew.bShift offF; let b1 := Rew.bShift base
  let c2 := Rew.bShift c1; let d2 := Rew.bShift d1; let nF2 := Rew.bShift nF1
  let offF2 := Rew.bShift offF1; let b2 := Rew.bShift b1
  let c3 := Rew.bShift c2; let d3 := Rew.bShift d2; let nF3 := Rew.bShift nF2
  let offF3 := Rew.bShift offF2
  let sub : Fin (n + 2) → ArithTerm (n + 4) :=
    #0 :> #3 :> fun j => #j.succ.succ.succ.succ
  -- Push q = f.a2 (#3), then f.tag (#2), then f.a1 (#1), then p = fl.neg (#0).
  .and (.lt idx nF) <|
    letBeta c d (tAdd base (tNum 2)) <|
      letBeta c1 d1 b1 <|
        letBeta c2 d2 (tAdd b2 (tNum 1)) <|
          .and (.eq #1 (tNum 7)) <|
            .and (.lt #0 nF3) <|
              letBeta c3 d3 (tAdd (tAdd offF3 (tMul (tNum 7) #0)) (tNum 4))
                (body.subst sub)

lemma eval_withUnwrapImp [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {n : ℕ}
    (c d nF offF idx : ArithTerm n) (body : SmallD0 (n + 2)) (e : Fin n → V) :
    V ⊧/e (withUnwrapImp c d nF offF idx body).toForm ↔
      ∃ p q, UnwrapImpV (c.valb e) (d.valb e) (nF.valb e) (offF.valb e) (idx.valb e) p q ∧
        V ⊧/(p :> q :> e) body.toForm := by
  simp only [withUnwrapImp, UnwrapImpV, eval_and, eval_lt, eval_eq, eval_letBeta, eval_subst,
    tAdd_valb, tMul_valb, tNum_valb, valb_bShift, valb_bvar, Nat.cast_ofNat, Nat.cast_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, dagF_zero]
  let sub : Fin (n + 2) → ArithTerm (n + 4) := #0 :> #3 :> fun j => #j.succ.succ.succ.succ
  have hvec : ∀ (p fa1 ft q : V),
      (Semiterm.valb (p :> fa1 :> ft :> q :> e) ∘ sub) = (p :> q :> e) := by
    intro p fa1 ft q; funext i
    cases i using Fin.cases with
    | zero => simp [sub]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [sub]
      | succ j => simp [sub]
  constructor
  · rintro ⟨hidx, ht7, hfa1, hbody⟩
    refine ⟨dagF (c.valb e) (d.valb e) (offF.valb e)
        (dagF (c.valb e) (d.valb e) (offF.valb e) (idx.valb e) 1) 4,
      dagF (c.valb e) (d.valb e) (offF.valb e) (idx.valb e) 2,
      ⟨hidx, ht7, hfa1, rfl, rfl⟩, ?_⟩
    simpa [sub, hvec] using hbody
  · rintro ⟨p, q, ⟨hidx, ht7, hfa1, rfl, rfl⟩, hbody⟩
    refine ⟨hidx, ht7, hfa1, ?_⟩
    simpa [sub, hvec] using hbody

@[simp] lemma noBall_withUnwrapImp {n : ℕ} (c d nF offF idx : ArithTerm n) (body : SmallD0 (n + 2)) :
    (withUnwrapImp c d nF offF idx body).noBall = body.noBall := by
  simp [withUnwrapImp, noBall]

lemma bexBoundsLe_withUnwrapImp [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {W : V} {n : ℕ}
    (c d nF offF idx : ArithTerm n) (body : SmallD0 (n + 2)) (e : Fin n → V)
    (hcW : c.valb e ≤ W) (hbody : ∀ p q, body.BexBoundsLe W (p :> q :> e)) :
    (withUnwrapImp c d nF offF idx body).BexBoundsLe W e := by
  refine ⟨trivial, bexBoundsLe_letBeta _ _ _ _ e hcW fun q _ =>
    bexBoundsLe_letBeta _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun ft _ =>
      bexBoundsLe_letBeta _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun fa1 _ =>
        ⟨trivial, trivial,
          bexBoundsLe_letBeta _ _ _ _ _ (by simpa [valb_bShift] using hcW) fun p _ => ?_⟩⟩
  rw [bexBoundsLe_subst]
  let sub : Fin (n + 2) → ArithTerm (n + 4) := #0 :> #3 :> fun j => #j.succ.succ.succ.succ
  have hvec : (Semiterm.valb (p :> fa1 :> ft :> q :> e) ∘ sub) = (p :> q :> e) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [sub]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [sub]
      | succ j => simp [sub]
  simpa [sub, hvec] using hbody p q

end MultiFieldCombinators

end SmallD0

/-! #### 4.1 Term & Cost `SmallD0` Builders -/

section TermBuilders

/-- Check binary term `minBv = max tl.minBv tr.minBv ∧ pos = min tl.pos tr.pos`.
Env: `![c, d, minBv, pos, a1, a2]`. -/
def termBinCheckD0 : SmallD0 6 :=
  SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 5) #4) (tNum 3)) <| -- #0 = tl_minBv
    SmallD0.letBeta #1 #2 (tAdd (tMul (tNum 5) #5) (tNum 4)) <| -- #0 = tl_pos, #1 = tl_minBv
      SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 5) #7) (tNum 3)) <| -- #0 = tr_minBv
        SmallD0.letBeta #3 #4 (tAdd (tMul (tNum 5) #8) (tNum 4)) <| -- #0 = tr_pos
          -- #0=tr_pos, #1=tr_minBv, #2=tl_pos, #3=tl_minBv, #4=c, #5=d, #6=minBv, #7=pos, #8=a1, #9=a2
          .and (SmallD0.isMax #6 #3 #1) (SmallD0.isMin #7 #2 #0)

lemma noBall_termBinCheckD0 : termBinCheckD0.noBall = true := rfl

lemma eval_termBinCheckD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d minBv pos a1 a2 : V) :
    V ⊧/![c, d, minBv, pos, a1, a2] termBinCheckD0.toForm ↔
      IsMaxV minBv (dagT c d a1 3) (dagT c d a2 3) ∧
      IsMinV pos (dagT c d a1 4) (dagT c d a2 4) := by
  simp [termBinCheckD0, SmallD0.eval_letBeta, IsMaxV, IsMinV, Semiterm.valb]

lemma bexBoundsLe_termBinCheckD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d minBv pos a1 a2 : V) (hcW : c ≤ W) :
    termBinCheckD0.BexBoundsLe W ![c, d, minBv, pos, a1, a2] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩

/-- Term record local validity (`TermRecOkV`). Env: `![c, d, i]`. -/
def termRecOkD0 : SmallD0 3 :=
  SmallD0.letBeta5 #0 #1 (tMul (tNum 5) #2) <|
    -- #0=tag, #1=a1, #2=a2, #3=minBv, #4=pos, #5=c, #6=d, #7=i
    SmallD0.disj
      [ SmallD0.conj [.or (.eq #0 (tNum 0)) (.eq #0 (tNum 1)),
          .eq #1 (tNum 0), .eq #2 (tNum 0), .eq #3 (tNum 0), .eq #4 (tNum 1)],
        SmallD0.conj [.eq #0 (tNum 2), .eq #2 (tNum 0), .eq #3 (tAdd #1 tOne),
          .or (.and (.eq #1 (tNum 0)) (.eq #4 (tNum 0)))
              (.and (.neq #1 (tNum 0)) (.eq #4 (tNum 1)))],
        SmallD0.conj [.eq #0 (tNum 3), .eq #2 (tNum 0), .eq #3 (tNum 0), .eq #4 (tNum 1)],
        SmallD0.conj [.or (.eq #0 (tNum 4)) (.eq #0 (tNum 5)),
          .lt #1 #7, .lt #2 #7,
          termBinCheckD0.subst ![#5, #6, #3, #4, #1, #2]] ]

lemma noBall_termRecOkD0 : termRecOkD0.noBall = true := by
  simp [termRecOkD0, SmallD0.disj, SmallD0.conj, SmallD0.noBall, noBall_termBinCheckD0]

lemma eval_termRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d i : V) :
    V ⊧/![c, d, i] termRecOkD0.toForm ↔ TermRecOkV c d i := by
  simp [termRecOkD0, SmallD0.eval_letBeta5, SmallD0.disj, SmallD0.conj,
    SmallD0.eval_subst, eval_termBinCheckD0, TermRecOkV]

lemma bexBoundsLe_termRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d i : V) (hcW : c ≤ W) :
    termRecOkD0.BexBoundsLe W ![c, d, i] := by
  refine SmallD0.bexBoundsLe_letBeta5 _ _ _ _ _ (by simpa using hcW)
    fun u0 u1 u2 u3 u4 => ?_
  simp only [SmallD0.disj, SmallD0.conj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst,
    comp_vecCons, comp_vecEmpty, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
    ⟨trivial, trivial, trivial, trivial⟩,
    ⟨⟨trivial, trivial⟩, trivial, trivial, bexBoundsLe_termBinCheckD0 c d u3 u4 u1 u2 hcW⟩⟩

/-- Term cost prefix sum step (`TermCostStepV`). Env: `![c, d, nT, i]`. -/
def termCostStepD0 : SmallD0 4 :=
  SmallD0.letBeta #0 #1 (tMul (tNum 5) #3) <| -- #0 = tag
    SmallD0.letBeta #1 #2 (tAdd (tMul (tNum 5) #4) tOne) <| -- #0 = a1, #1 = tag
      SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 5) #4) #5) <| -- #0 = C[i]
        SmallD0.letBeta #3 #4 (tAdd (tMul (tNum 5) #5) (tAdd #6 tOne)) <| -- #0 = C[i+1]
          -- #0=C[i+1], #1=C[i], #2=a1, #3=tag, #4=c, #5=d, #6=nT, #7=i
          .or
            (.and (.or (.eq #3 (tNum 2)) (.eq #3 (tNum 3)))
              (.eq #0 (tAdd (tAdd #1 tOne) #2)))
            (.and (.and (.neq #3 (tNum 2)) (.neq #3 (tNum 3)))
              (.eq #0 (tAdd #1 tOne)))

lemma noBall_termCostStepD0 : termCostStepD0.noBall = true := rfl

lemma eval_termCostStepD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d nT i : V) :
    V ⊧/![c, d, nT, i] termCostStepD0.toForm ↔ TermCostStepV c d nT i := by
  simp [termCostStepD0, SmallD0.eval_letBeta, TermCostStepV, and_assoc]

lemma bexBoundsLe_termCostStepD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nT i : V) (hcW : c ≤ W) :
    termCostStepD0.BexBoundsLe W ![c, d, nT, i] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩

end TermBuilders

/-! #### 4.2 Formula `SmallD0` Builders -/

section FormBuilders

/-- Check `tl.minBv ≤ bv ∧ tr.minBv ≤ bv`. Env: `![c, d, bv, a1, a2]`. -/
def formRelTermsOkD0 : SmallD0 5 :=
  SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 5) #3) (tNum 3)) <|
    SmallD0.letBeta #1 #2 (tAdd (tMul (tNum 5) #5) (tNum 3)) <|
      -- #0=tr_minBv, #1=tl_minBv, #2=c, #3=d, #4=bv, #5=a1, #6=a2
      .and (SmallD0.le #1 #4) (SmallD0.le #0 #4)

lemma noBall_formRelTermsOkD0 : formRelTermsOkD0.noBall = true := rfl

lemma eval_formRelTermsOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d bv a1 a2 : V) :
    V ⊧/![c, d, bv, a1, a2] formRelTermsOkD0.toForm ↔
      dagT c d a1 3 ≤ bv ∧ dagT c d a2 3 ≤ bv := by
  simp [formRelTermsOkD0, SmallD0.eval_letBeta, Semiterm.valb]

lemma bexBoundsLe_formRelTermsOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d bv a1 a2 : V) (hcW : c ≤ W) :
    formRelTermsOkD0.BexBoundsLe W ![c, d, bv, a1, a2] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      ⟨trivial, trivial⟩

/-- Check binary formula children: `fl.bv = bv ∧ fr.bv = bv ∧ isMax sr ∧ isMax pr`.
Env: `![c, d, offF, bv, sr, pr, a1, a2]`. -/
def formBinFormsOkD0 : SmallD0 8 :=
  SmallD0.letBeta #0 #1 (tAdd (tAdd #2 (tMul (tNum 7) #6)) (tNum 3)) <| -- fl_bv
    SmallD0.letBeta #1 #2 (tAdd (tAdd #3 (tMul (tNum 7) #7)) (tNum 5)) <| -- fl_sr
      SmallD0.letBeta #2 #3 (tAdd (tAdd #4 (tMul (tNum 7) #8)) (tNum 6)) <| -- fl_pr
        SmallD0.letBeta #3 #4 (tAdd (tAdd #5 (tMul (tNum 7) #10)) (tNum 3)) <| -- fr_bv
          SmallD0.letBeta #4 #5 (tAdd (tAdd #6 (tMul (tNum 7) #11)) (tNum 5)) <| -- fr_sr
            SmallD0.letBeta #5 #6 (tAdd (tAdd #7 (tMul (tNum 7) #12)) (tNum 6)) <| -- fr_pr
              -- #0=fr_pr, #1=fr_sr, #2=fr_bv, #3=fl_pr, #4=fl_sr, #5=fl_bv,
              -- #6=c, #7=d, #8=offF, #9=bv, #10=sr, #11=pr, #12=a1, #13=a2
              SmallD0.conj [.eq #5 #9, .eq #2 #9,
                SmallD0.isMax #10 #4 #1, SmallD0.isMax #11 #3 #0]

lemma noBall_formBinFormsOkD0 : formBinFormsOkD0.noBall = true := rfl

lemma eval_formBinFormsOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d offF bv sr pr a1 a2 : V) :
    V ⊧/![c, d, offF, bv, sr, pr, a1, a2] formBinFormsOkD0.toForm ↔
      dagF c d offF a1 3 = bv ∧ dagF c d offF a2 3 = bv ∧
      IsMaxV sr (dagF c d offF a1 5) (dagF c d offF a2 5) ∧
      IsMaxV pr (dagF c d offF a1 6) (dagF c d offF a2 6) := by
  simp [formBinFormsOkD0, SmallD0.conj, SmallD0.eval_letBeta, IsMaxV, Semiterm.valb]

lemma bexBoundsLe_formBinFormsOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d offF bv sr pr a1 a2 : V) (hcW : c ≤ W) :
    formBinFormsOkD0.BexBoundsLe W ![c, d, offF, bv, sr, pr, a1, a2] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
              ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
                ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩

/-- Inner stage of `isBallBody`/`isBexBody` rank check (quantifier-free after binding `t0, t1`).
Env: `![c, d, nT, nF, sr, pr, fb_sr, fb_pr, fb_tag, fb_a1, fb_a2, fl_tag, fl_a1, fl_a2, fr_sr, fr_pr]`. -/
def formQuantStage2D0 (isBall : Bool) : SmallD0 16 :=
  let wantFbTag := if isBall then 7 else 6
  let wantFlTag := if isBall then 5 else 4
  SmallD0.letBeta #0 #1 (tMul (tNum 5) #12) <| -- t0_tag
    SmallD0.letBeta #1 #2 (tAdd (tMul (tNum 5) #13) tOne) <| -- t0_a1
      SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 5) #15) (tNum 4)) <| -- t1_pos
        -- #0=t1_pos, #1=t0_a1, #2=t0_tag,
        -- #3=c, #4=d, #5=nT, #6=nF, #7=sr, #8=pr, #9=fb_sr, #10=fb_pr,
        -- #11=fb_tag, #12=fb_a1, #13=fb_a2, #14=fl_tag, #15=fl_a1, #16=fl_a2, #17=fr_sr, #18=fr_pr
        let condPos : SmallD0 19 := SmallD0.conj
          [ .eq #11 (tNum wantFbTag), .lt #12 #6, .lt #13 #6,
            .eq #14 (tNum wantFlTag), .eq #17 (tNum 0), .eq #18 (tNum 0),
            .lt #15 #5, .lt #16 #5,
            .eq #2 (tNum 2), .eq #1 (tNum 0), .eq #0 (tNum 1) ]
        let condNeg : SmallD0 19 := SmallD0.disj
          [ .neq #11 (tNum wantFbTag), .nlt #12 #6, .nlt #13 #6,
            .neq #14 (tNum wantFlTag), .neq #17 (tNum 0), .neq #18 (tNum 0),
            .nlt #15 #5, .nlt #16 #5,
            .neq #2 (tNum 2), .neq #1 (tNum 0), .neq #0 (tNum 1) ]
        let elseBranch : SmallD0 19 :=
          if isBall then .and (SmallD0.isMax #8 tOne #10) (.eq #7 (tAdd #8 tOne))
          else .and (SmallD0.isMax #7 tOne #9) (.eq #8 (tAdd #7 tOne))
        .or (.and condPos (.and (.eq #7 (tNum 0)) (.eq #8 (tNum 0))))
            (.and condNeg elseBranch)

lemma noBall_formQuantStage2D0 (isBall : Bool) : (formQuantStage2D0 isBall).noBall = true := by
  cases isBall <;> rfl

lemma eval_formQuantStage2D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (isBall : Bool) (c d nT nF sr pr fb_sr fb_pr fb_tag fb_a1 fb_a2 fl_tag fl_a1 fl_a2 fr_sr fr_pr : V) :
    V ⊧/![c, d, nT, nF, sr, pr, fb_sr, fb_pr, fb_tag, fb_a1, fb_a2, fl_tag, fl_a1, fl_a2, fr_sr, fr_pr]
      (formQuantStage2D0 isBall).toForm ↔
      let P : Prop :=
        fb_tag = (if isBall then 7 else 6) ∧ fb_a1 < nF ∧ fb_a2 < nF ∧
        fl_tag = (if isBall then 5 else 4) ∧ fr_sr = 0 ∧ fr_pr = 0 ∧
        fl_a1 < nT ∧ fl_a2 < nT ∧
        dagT c d fl_a1 0 = 2 ∧ dagT c d fl_a1 1 = 0 ∧ dagT c d fl_a2 4 = 1
      (P ∧ sr = 0 ∧ pr = 0) ∨
      (¬P ∧ (if isBall then IsMaxV pr 1 fb_pr ∧ sr = pr + 1
             else IsMaxV sr 1 fb_sr ∧ pr = sr + 1)) := by
  cases isBall <;>
  · simp [formQuantStage2D0, SmallD0.conj, SmallD0.disj, SmallD0.eval_letBeta,
      IsMaxV, -not_and, not_and_or]

lemma bexBoundsLe_formQuantStage2D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (isBall : Bool)
    (c d nT nF sr pr fb_sr fb_pr fb_tag fb_a1 fb_a2 fl_tag fl_a1 fl_a2 fr_sr fr_pr : V)
    (hcW : c ≤ W) :
    (formQuantStage2D0 isBall).BexBoundsLe W
      ![c, d, nT, nF, sr, pr, fb_sr, fb_pr, fb_tag, fb_a1, fb_a2, fl_tag, fl_a1, fl_a2, fr_sr, fr_pr] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => ?_
  cases isBall <;> simp [SmallD0.conj, SmallD0.disj, SmallD0.isMax, SmallD0.le, SmallD0.BexBoundsLe]

/-- Full quantifier body check (`fb.bv = bv + 1` and `isBall`/`isBex` rank rule).
Env: `![c, d, nT, nF, offF, bv, sr, pr, a1]`. -/
def formQuantOkD0 (isBall : Bool) : SmallD0 9 :=
  SmallD0.letBeta7 #0 #1 (tAdd #4 (tMul (tNum 7) #8)) <|
    -- #0..#6 = fb_tag, fb_a1, fb_a2, fb_bv, fb_neg, fb_sr, fb_pr
    -- #7=c, #8=d, #9=nT, #10=nF, #11=offF, #12=bv, #13=sr, #14=pr, #15=a1
    .and (.eq #3 (tAdd #12 tOne)) <|
      SmallD0.letBeta #7 #8 (tAdd #11 (tMul (tNum 7) #1)) <| -- fl_tag
        SmallD0.letBeta #8 #9 (tAdd (tAdd #12 (tMul (tNum 7) #2)) tOne) <| -- fl_a1
          SmallD0.letBeta #9 #10 (tAdd (tAdd #13 (tMul (tNum 7) #3)) (tNum 2)) <| -- fl_a2
            SmallD0.letBeta #10 #11 (tAdd (tAdd #14 (tMul (tNum 7) #5)) (tNum 5)) <| -- fr_sr
              SmallD0.letBeta #11 #12 (tAdd (tAdd #15 (tMul (tNum 7) #6)) (tNum 6)) <| -- fr_pr
                -- #0=fr_pr, #1=fr_sr, #2=fl_a2, #3=fl_a1, #4=fl_tag,
                -- #5=fb_tag, #6=fb_a1, #7=fb_a2, #8=fb_bv, #9=fb_neg, #10=fb_sr, #11=fb_pr,
                -- #12=c, #13=d, #14=nT, #15=nF, #16=offF, #17=bv, #18=sr, #19=pr, #20=a1
                (formQuantStage2D0 isBall).subst
                  ![#12, #13, #14, #15, #18, #19, #10, #11, #5, #6, #7, #4, #3, #2, #1, #0]

lemma noBall_formQuantOkD0 (isBall : Bool) : (formQuantOkD0 isBall).noBall = true := by
  simp [formQuantOkD0, SmallD0.noBall, noBall_formQuantStage2D0]

lemma eval_formQuantOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (isBall : Bool) (c d nT nF offF bv sr pr a1 : V) :
    V ⊧/![c, d, nT, nF, offF, bv, sr, pr, a1] (formQuantOkD0 isBall).toForm ↔
      dagF c d offF a1 3 = bv + 1 ∧
      if isBall then
        (IsBallBodyV c d nT nF offF a1 ∧ sr = 0 ∧ pr = 0) ∨
        (¬IsBallBodyV c d nT nF offF a1 ∧ IsMaxV pr 1 (dagF c d offF a1 6) ∧ sr = pr + 1)
      else
        (IsBexBodyV c d nT nF offF a1 ∧ sr = 0 ∧ pr = 0) ∨
        (¬IsBexBodyV c d nT nF offF a1 ∧ IsMaxV sr 1 (dagF c d offF a1 5) ∧ pr = sr + 1) := by
  simp only [formQuantOkD0, SmallD0.eval_letBeta7, SmallD0.eval_and, SmallD0.eval_eq,
    SmallD0.eval_letBeta, SmallD0.eval_subst, tAdd_valb, tMul_valb, tNum_valb, tOne_valb,
    comp_vecCons, comp_vecEmpty, valb_bvar, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [eval_formQuantStage2D0]
  cases isBall <;> simp [IsBallBodyV, IsBexBodyV]

lemma bexBoundsLe_formQuantOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (isBall : Bool) (c d nT nF offF bv sr pr a1 : V) (hcW : c ≤ W) :
    (formQuantOkD0 isBall).BexBoundsLe W ![c, d, nT, nF, offF, bv, sr, pr, a1] := by
  refine SmallD0.bexBoundsLe_letBeta7 _ _ _ _ _ (by simpa using hcW)
    fun u0 u1 u2 u3 u4 u5 u6 => ⟨trivial, ?_⟩
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun v0 _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun v1 _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun v2 _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun v3 _ =>
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun v4 _ => ?_
  simp only [SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact bexBoundsLe_formQuantStage2D0 isBall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcW

/-- Formula structural validity (`FormStructOkV`). Env: `![c, d, nT, nF, offF, i]`. -/
def formStructOkD0 : SmallD0 6 :=
  SmallD0.letBeta7 #0 #1 (tAdd #4 (tMul (tNum 7) #5)) <|
    -- #0=tag, #1=a1, #2=a2, #3=bv, #4=neg, #5=sr, #6=pr,
    -- #7=c, #8=d, #9=nT, #10=nF, #11=offF, #12=i
    SmallD0.conj
      [ SmallD0.le #3 #10, .lt #4 #10,
        SmallD0.disj
          [ SmallD0.conj [.or (.eq #0 (tNum 0)) (.eq #0 (tNum 1)),
              .eq #1 (tNum 0), .eq #2 (tNum 0), .eq #5 (tNum 0), .eq #6 (tNum 0)],
            SmallD0.conj [SmallD0.disj [.eq #0 (tNum 2), .eq #0 (tNum 3), .eq #0 (tNum 4), .eq #0 (tNum 5)],
              .lt #1 #9, .lt #2 #9, .eq #5 (tNum 0), .eq #6 (tNum 0),
              formRelTermsOkD0.subst ![#7, #8, #3, #1, #2]],
            SmallD0.conj [.or (.eq #0 (tNum 6)) (.eq #0 (tNum 7)),
              .lt #1 #12, .lt #2 #12,
              formBinFormsOkD0.subst ![#7, #8, #11, #3, #5, #6, #1, #2]],
            SmallD0.conj [.eq #0 (tNum 8), .lt #1 #12, .eq #2 (tNum 0),
              (formQuantOkD0 true).subst ![#7, #8, #9, #10, #11, #3, #5, #6, #1]],
            SmallD0.conj [.eq #0 (tNum 9), .lt #1 #12, .eq #2 (tNum 0),
              (formQuantOkD0 false).subst ![#7, #8, #9, #10, #11, #3, #5, #6, #1]] ] ]

lemma noBall_formStructOkD0 : formStructOkD0.noBall = true := by
  simp [formStructOkD0, SmallD0.conj, SmallD0.disj, SmallD0.noBall,
    noBall_formRelTermsOkD0, noBall_formBinFormsOkD0, noBall_formQuantOkD0]

lemma eval_formStructOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nT nF offF i : V) :
    V ⊧/![c, d, nT, nF, offF, i] formStructOkD0.toForm ↔ FormStructOkV c d nT nF offF i := by
  simp [formStructOkD0, SmallD0.eval_letBeta7, SmallD0.conj, SmallD0.disj,
    SmallD0.eval_subst, eval_formRelTermsOkD0, eval_formBinFormsOkD0, eval_formQuantOkD0,
    FormStructOkV]

lemma bexBoundsLe_formStructOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nT nF offF i : V) (hcW : c ≤ W) :
    formStructOkD0.BexBoundsLe W ![c, d, nT, nF, offF, i] := by
  refine SmallD0.bexBoundsLe_letBeta7 _ _ _ _ _ (by simpa using hcW)
    fun u0 u1 u2 u3 u4 u5 u6 => ?_
  simp only [SmallD0.conj, SmallD0.disj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst,
    comp_vecCons, comp_vecEmpty, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨trivial, trivial,
    ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩,
    ⟨⟨trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial,
      bexBoundsLe_formRelTermsOkD0 _ _ _ _ _ hcW⟩,
    ⟨⟨trivial, trivial⟩, trivial, trivial, bexBoundsLe_formBinFormsOkD0 _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, trivial, trivial, bexBoundsLe_formQuantOkD0 true _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, trivial, trivial, bexBoundsLe_formQuantOkD0 false _ _ _ _ _ _ _ _ _ hcW⟩⟩

/-- Formula negation consistency (`FormNegOkV`). Env: `![c, d, nF, offF, i]`. -/
def formNegOkD0 : SmallD0 5 :=
  SmallD0.letBeta7 #0 #1 (tAdd #3 (tMul (tNum 7) #4)) <|
    -- #0..#6 = r.(tag,a1,a2,bv,neg,sr,pr), #7=c, #8=d, #9=nF, #10=offF, #11=i
    .and (.lt #4 #9) <|
      SmallD0.letBeta7 #7 #8 (tAdd #10 (tMul (tNum 7) #4)) <|
        -- #0..#6 = rn.(tag,a1,a2,bv,neg,sr,pr),
        -- #7..#13 = r.(tag,a1,a2,bv,neg,sr,pr), #14=c, #15=d, #16=nF, #17=offF, #18=i
        SmallD0.letBeta #14 #15 (tAdd (tAdd #17 (tMul (tNum 7) #8)) (tNum 4)) <| -- fl_neg
          SmallD0.letBeta #15 #16 (tAdd (tAdd #18 (tMul (tNum 7) #10)) (tNum 4)) <| -- fr_neg
            -- #0=fr_neg, #1=fl_neg,
            -- #2..#8 = rn.(tag,a1,a2,bv,neg,sr,pr),
            -- #9..#15 = r.(tag,a1,a2,bv,neg,sr,pr), #16=c, #17=d, #18=nF, #19=offF, #20=i
            SmallD0.conj
              [ .eq #6 #20, .eq #5 #12, .eq #7 #15, .eq #8 #14,
                SmallD0.disj
                  [ .and (.eq #9 (tNum 0)) (.eq #2 (tNum 1)),
                    .and (.eq #9 (tNum 1)) (.eq #2 (tNum 0)),
                    SmallD0.conj [.eq #9 (tNum 2), .eq #2 (tNum 3), .eq #3 #10, .eq #4 #11],
                    SmallD0.conj [.eq #9 (tNum 3), .eq #2 (tNum 2), .eq #3 #10, .eq #4 #11],
                    SmallD0.conj [.eq #9 (tNum 4), .eq #2 (tNum 5), .eq #3 #10, .eq #4 #11],
                    SmallD0.conj [.eq #9 (tNum 5), .eq #2 (tNum 4), .eq #3 #10, .eq #4 #11],
                    SmallD0.conj [.eq #9 (tNum 6), .eq #2 (tNum 7), .lt #10 #18, .lt #11 #18,
                      .eq #3 #1, .eq #4 #0],
                    SmallD0.conj [.eq #9 (tNum 7), .eq #2 (tNum 6), .lt #10 #18, .lt #11 #18,
                      .eq #3 #1, .eq #4 #0],
                    SmallD0.conj [.eq #9 (tNum 8), .eq #2 (tNum 9), .lt #10 #18, .eq #3 #1],
                    SmallD0.conj [.eq #9 (tNum 9), .eq #2 (tNum 8), .lt #10 #18, .eq #3 #1] ] ]

lemma noBall_formNegOkD0 : formNegOkD0.noBall = true := rfl

lemma eval_formNegOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF offF i : V) :
    V ⊧/![c, d, nF, offF, i] formNegOkD0.toForm ↔ FormNegOkV c d nF offF i := by
  simp [formNegOkD0, SmallD0.conj, SmallD0.disj, SmallD0.eval_letBeta7, SmallD0.eval_letBeta,
    FormNegOkV]

lemma bexBoundsLe_formNegOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF offF i : V) (hcW : c ≤ W) :
    formNegOkD0.BexBoundsLe W ![c, d, nF, offF, i] := by
  refine SmallD0.bexBoundsLe_letBeta7 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
    fun _ _ _ _ _ _ _ => ⟨trivial,
      SmallD0.bexBoundsLe_letBeta7 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
        fun _ _ _ _ _ _ _ =>
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
              by simp [SmallD0.conj, SmallD0.disj, SmallD0.BexBoundsLe]⟩

/-- Formula rank ceiling `sr ≤ 10 ∧ pr ≤ 10` (for `restrict = true`). Env: `![c, d, offF, i]`. -/
def formRankBoundD0 : SmallD0 4 :=
  SmallD0.letBeta #0 #1 (tAdd (tAdd #2 (tMul (tNum 7) #3)) (tNum 5)) <|
    SmallD0.letBeta #1 #2 (tAdd (tAdd #3 (tMul (tNum 7) #4)) (tNum 6)) <|
      .and (SmallD0.le #1 (tNum 10)) (SmallD0.le #0 (tNum 10))

lemma noBall_formRankBoundD0 : formRankBoundD0.noBall = true := rfl

lemma eval_formRankBoundD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d offF i : V) :
    V ⊧/![c, d, offF, i] formRankBoundD0.toForm ↔
      dagF c d offF i 5 ≤ 10 ∧ dagF c d offF i 6 ≤ 10 := by
  simp [formRankBoundD0, SmallD0.eval_letBeta, Semiterm.valb]

lemma bexBoundsLe_formRankBoundD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d offF i : V) (hcW : c ≤ W) :
    formRankBoundD0.BexBoundsLe W ![c, d, offF, i] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      ⟨trivial, trivial⟩

end FormBuilders

/-! #### 4.3 Rewrite `SmallD0` Builders -/

section RwBuilders

/-- Check child rewrite witness match `RwChildMatchV`.
Env: `![c, d, offR, kind, tIdx, depth, src, dst, childIdx]`. -/
def rwChildMatchD0 (wantIsForm : ℕ) (incDepth : Bool) : SmallD0 9 :=
  SmallD0.letBeta6 #0 #1 (tAdd #2 (tMul (tNum 8) #8)) <|
    -- #0..#5 = rc.(isForm,kind,tIdx,depth,src,dst),
    -- #6=c, #7=d, #8=offR, #9=kind, #10=tIdx, #11=depth, #12=src, #13=dst, #14=childIdx
    SmallD0.conj
      [ .eq #0 (tNum wantIsForm), .eq #1 #9, .eq #2 #10,
        .eq #3 (if incDepth then tAdd #11 tOne else #11),
        .eq #4 #12, .eq #5 #13 ]

lemma noBall_rwChildMatchD0 (w : ℕ) (inc : Bool) : (rwChildMatchD0 w inc).noBall = true := by
  cases inc <;> rfl

lemma eval_rwChildMatchD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (wantIsForm : ℕ) (incDepth : Bool) (c d offR kind tIdx depth src dst childIdx : V) :
    V ⊧/![c, d, offR, kind, tIdx, depth, src, dst, childIdx] (rwChildMatchD0 wantIsForm incDepth).toForm ↔
      RwChildMatchV c d offR (wantIsForm : V) kind tIdx
        (if incDepth then depth + 1 else depth) src dst childIdx := by
  cases incDepth <;>
    simp [rwChildMatchD0, SmallD0.conj, SmallD0.eval_letBeta6, RwChildMatchV]

lemma bexBoundsLe_rwChildMatchD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (wantIsForm : ℕ) (incDepth : Bool) (c d offR kind tIdx depth src dst childIdx : V)
    (hcW : c ≤ W) :
    (rwChildMatchD0 wantIsForm incDepth).BexBoundsLe W
      ![c, d, offR, kind, tIdx, depth, src, dst, childIdx] := by
  refine SmallD0.bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
    fun _ _ _ _ _ _ => ?_
  cases incDepth <;> simp [SmallD0.conj, SmallD0.BexBoundsLe]

/-- Check `td = bvar(depth) + 1`. Env: `![c, d, nT, depth, td_tag, td_a1, td_a2]`. -/
def rwTermSuccCheckD0 : SmallD0 7 :=
  SmallD0.conj
    [ .eq #4 (tNum 4), .lt #5 #2, .lt #6 #2,
      SmallD0.letBeta #0 #1 (tMul (tNum 5) #5) <| -- tl_tag
        SmallD0.letBeta #1 #2 (tAdd (tMul (tNum 5) #6) tOne) <| -- tl_a1
          SmallD0.letBeta #2 #3 (tMul (tNum 5) #8) <| -- tr_tag
            -- #0=tr_tag, #1=tl_a1, #2=tl_tag, #3=c, #4=d, #5=nT, #6=depth, #7=td_tag, #8=td_a1, #9=td_a2
            SmallD0.conj [.eq #2 (tNum 2), .eq #1 #6, .eq #0 (tNum 1)] ]

lemma noBall_rwTermSuccCheckD0 : rwTermSuccCheckD0.noBall = true := rfl

lemma eval_rwTermSuccCheckD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nT depth td_tag td_a1 td_a2 : V) :
    V ⊧/![c, d, nT, depth, td_tag, td_a1, td_a2] rwTermSuccCheckD0.toForm ↔
      td_tag = 4 ∧ td_a1 < nT ∧ td_a2 < nT ∧
      dagT c d td_a1 0 = 2 ∧ dagT c d td_a1 1 = depth ∧ dagT c d td_a2 0 = 1 := by
  simp [rwTermSuccCheckD0, SmallD0.conj, SmallD0.eval_letBeta]

lemma bexBoundsLe_rwTermSuccCheckD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nT depth td_tag td_a1 td_a2 : V) (hcW : c ≤ W) :
    rwTermSuccCheckD0.BexBoundsLe W ![c, d, nT, depth, td_tag, td_a1, td_a2] := by
  refine ⟨trivial, trivial, trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          ⟨trivial, trivial, trivial⟩⟩

/-- Term-level rewrite check (`isForm = 0` branch of `RwRecOkV`).
Env: `![c, d, nT, offR, e, kind, tIdx, depth, src, dst, c1, c2]`. -/
def rwTermBodyD0 : SmallD0 12 :=
  SmallD0.conj
    [ .lt #8 #2, .lt #9 #2,
      SmallD0.letBeta #0 #1 (tMul (tNum 5) #8) <| -- ts_tag
        SmallD0.letBeta #1 #2 (tAdd (tMul (tNum 5) #9) tOne) <| -- ts_a1
          SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 5) #10) (tNum 2)) <| -- ts_a2
            SmallD0.letBeta #3 #4 (tMul (tNum 5) #12) <| -- td_tag
              SmallD0.letBeta #4 #5 (tAdd (tMul (tNum 5) #13) tOne) <| -- td_a1
                SmallD0.letBeta #5 #6 (tAdd (tMul (tNum 5) #14) (tNum 2)) <| -- td_a2
                  -- #0=td_a2, #1=td_a1, #2=td_tag, #3=ts_a2, #4=ts_a1, #5=ts_tag,
                  -- #6=c, #7=d, #8=nT, #9=offR, #10=e, #11=kind, #12=tIdx, #13=depth,
                  -- #14=src, #15=dst, #16=c1, #17=c2
                  SmallD0.disj
                    [ SmallD0.conj [.or (.eq #5 (tNum 0)) (.eq #5 (tNum 1)),
                        .eq #16 (tNum 0), .eq #17 (tNum 0), .eq #2 #5],
                      SmallD0.conj [.eq #5 (tNum 2), .eq #16 (tNum 0), .eq #17 (tNum 0),
                        SmallD0.disj
                          [ .and (.eq #11 (tNum 0)) <|
                              SmallD0.disj
                                [ SmallD0.conj [.lt #4 #13, .eq #2 (tNum 2), .eq #1 #4],
                                  .and (.eq #4 #13) (.eq #15 #12),
                                  SmallD0.conj [.lt #13 #4, .eq #2 (tNum 2), .eq (tAdd #1 tOne) #4] ],
                            .and (.eq #11 (tNum 1)) <|
                              .or
                                (.and (.eq #4 #13)
                                  (rwTermSuccCheckD0.subst ![#6, #7, #8, #13, #2, #1, #0]))
                                (SmallD0.conj [.neq #4 #13, .eq #2 (tNum 2), .eq #1 #4]),
                            SmallD0.conj [.or (.eq #11 (tNum 2)) (.eq #11 (tNum 3)),
                              .lt #4 #13, .eq #2 (tNum 2), .eq #1 #4] ]],
                      SmallD0.conj [.eq #5 (tNum 3), .eq #16 (tNum 0), .eq #17 (tNum 0),
                        .or
                          (.and (.eq #11 (tNum 2))
                            (.or (SmallD0.conj [.eq #4 (tNum 0), .eq #2 (tNum 2), .eq #1 #13])
                                 (SmallD0.conj [.neq #4 (tNum 0), .eq #2 (tNum 3), .eq (tAdd #1 tOne) #4])))
                          (SmallD0.conj [.neq #11 (tNum 2), .eq #2 (tNum 3), .eq #1 #4])],
                      SmallD0.conj [.or (.eq #5 (tNum 4)) (.eq #5 (tNum 5)),
                        .eq #2 #5, .lt #16 #10, .lt #17 #10,
                        (rwChildMatchD0 0 false).subst ![#6, #7, #9, #11, #12, #13, #4, #1, #16],
                        (rwChildMatchD0 0 false).subst ![#6, #7, #9, #11, #12, #13, #3, #0, #17]] ] ]

lemma noBall_rwTermBodyD0 : rwTermBodyD0.noBall = true := by
  simp [rwTermBodyD0, SmallD0.conj, SmallD0.disj, SmallD0.noBall,
    noBall_rwTermSuccCheckD0, noBall_rwChildMatchD0]

lemma eval_rwTermBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nT offR e kind tIdx depth src dst c1 c2 : V) :
    V ⊧/![c, d, nT, offR, e, kind, tIdx, depth, src, dst, c1, c2] rwTermBodyD0.toForm ↔
      src < nT ∧ dst < nT ∧
      let ts_tag := dagT c d src 0; let ts_a1 := dagT c d src 1; let ts_a2 := dagT c d src 2
      let td_tag := dagT c d dst 0; let td_a1 := dagT c d dst 1; let td_a2 := dagT c d dst 2
      (((ts_tag = 0 ∨ ts_tag = 1) ∧ c1 = 0 ∧ c2 = 0 ∧ td_tag = ts_tag) ∨
       (ts_tag = 2 ∧ c1 = 0 ∧ c2 = 0 ∧
         ((kind = 0 ∧
            ((ts_a1 < depth ∧ td_tag = 2 ∧ td_a1 = ts_a1) ∨
             (ts_a1 = depth ∧ dst = tIdx) ∨
             (depth < ts_a1 ∧ td_tag = 2 ∧ td_a1 + 1 = ts_a1))) ∨
          (kind = 1 ∧
            ((ts_a1 = depth ∧ td_tag = 4 ∧ td_a1 < nT ∧ td_a2 < nT ∧
              dagT c d td_a1 0 = 2 ∧ dagT c d td_a1 1 = depth ∧ dagT c d td_a2 0 = 1) ∨
             (ts_a1 ≠ depth ∧ td_tag = 2 ∧ td_a1 = ts_a1))) ∨
          ((kind = 2 ∨ kind = 3) ∧ ts_a1 < depth ∧ td_tag = 2 ∧ td_a1 = ts_a1))) ∨
       (ts_tag = 3 ∧ c1 = 0 ∧ c2 = 0 ∧
         ((kind = 2 ∧ ((ts_a1 = 0 ∧ td_tag = 2 ∧ td_a1 = depth) ∨
                       (ts_a1 ≠ 0 ∧ td_tag = 3 ∧ td_a1 + 1 = ts_a1))) ∨
          (kind ≠ 2 ∧ td_tag = 3 ∧ td_a1 = ts_a1))) ∨
       ((ts_tag = 4 ∨ ts_tag = 5) ∧ td_tag = ts_tag ∧ c1 < e ∧ c2 < e ∧
         RwChildMatchV c d offR 0 kind tIdx depth ts_a1 td_a1 c1 ∧
         RwChildMatchV c d offR 0 kind tIdx depth ts_a2 td_a2 c2)) := by
  simp [rwTermBodyD0, SmallD0.conj, SmallD0.disj, SmallD0.eval_letBeta, SmallD0.eval_subst,
    eval_rwTermSuccCheckD0, eval_rwChildMatchD0]

lemma bexBoundsLe_rwTermBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nT offR e kind tIdx depth src dst c1 c2 : V) (hcW : c ≤ W) :
    rwTermBodyD0.BexBoundsLe W ![c, d, nT, offR, e, kind, tIdx, depth, src, dst, c1, c2] := by
  refine ⟨trivial, trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun u5 _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun u4 _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun u3 _ =>
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun u2 _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun u1 _ =>
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun u0 _ => ?_⟩
  simp only [SmallD0.conj, SmallD0.disj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst,
    comp_vecCons, comp_vecEmpty, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by trivial,
    ⟨trivial, trivial, trivial, by trivial,
      ⟨trivial, ⟨trivial, bexBoundsLe_rwTermSuccCheckD0 _ _ _ _ _ _ _ hcW⟩, by trivial⟩, by trivial⟩,
    by trivial,
    ⟨⟨trivial, trivial⟩, trivial, trivial, trivial,
      bexBoundsLe_rwChildMatchD0 0 false _ _ _ _ _ _ _ _ _ hcW,
      bexBoundsLe_rwChildMatchD0 0 false _ _ _ _ _ _ _ _ _ hcW⟩⟩

/-- Formula-level rewrite check (`isForm = 1` branch of `RwRecOkV`).
Env: `![c, d, nF, offF, offR, e, kind, tIdx, depth, src, dst, c1, c2]`. -/
def rwFormBodyD0 : SmallD0 13 :=
  SmallD0.conj
    [ .lt #9 #2, .lt #10 #2,
      SmallD0.letBeta4 #0 #1 (tAdd #3 (tMul (tNum 7) #9)) <|
        -- #0..#3 = fs.(tag,a1,a2,bv), #4=c, #5=d, #6=nF, #7=offF, #8=offR, #9=e,
        -- #10=kind, #11=tIdx, #12=depth, #13=src, #14=dst, #15=c1, #16=c2
        SmallD0.letBeta4 #4 #5 (tAdd #7 (tMul (tNum 7) #14)) <|
          -- #0..#3 = fd.(tag,a1,a2,bv), #4..#7 = fs.(tag,a1,a2,bv),
          -- #8=c, #9=d, #10=nF, #11=offF, #12=offR, #13=e,
          -- #14=kind, #15=tIdx, #16=depth, #17=src, #18=dst, #19=c1, #20=c2
          SmallD0.conj
            [ SmallD0.disj
                [ SmallD0.conj [.eq #14 (tNum 0), .eq #7 (tAdd #16 tOne), .eq #3 #16],
                  SmallD0.conj [.eq #14 (tNum 1), .eq #7 (tAdd #16 tOne), .eq #3 (tAdd #16 tOne)],
                  SmallD0.conj [.or (.eq #14 (tNum 2)) (.eq #14 (tNum 3)),
                    .eq #7 #16, .eq #3 (tAdd #16 tOne)] ],
              .eq #0 #4,
              SmallD0.disj
                [ SmallD0.conj [.or (.eq #4 (tNum 0)) (.eq #4 (tNum 1)),
                    .eq #19 (tNum 0), .eq #20 (tNum 0)],
                  SmallD0.conj
                    [ SmallD0.disj [.eq #4 (tNum 2), .eq #4 (tNum 3), .eq #4 (tNum 4), .eq #4 (tNum 5)],
                      .lt #19 #13, .lt #20 #13,
                      (rwChildMatchD0 0 false).subst ![#8, #9, #12, #14, #15, #16, #5, #1, #19],
                      (rwChildMatchD0 0 false).subst ![#8, #9, #12, #14, #15, #16, #6, #2, #20] ],
                  SmallD0.conj
                    [ .or (.eq #4 (tNum 6)) (.eq #4 (tNum 7)),
                      .lt #19 #13, .lt #20 #13,
                      (rwChildMatchD0 1 false).subst ![#8, #9, #12, #14, #15, #16, #5, #1, #19],
                      (rwChildMatchD0 1 false).subst ![#8, #9, #12, #14, #15, #16, #6, #2, #20] ],
                  SmallD0.conj
                    [ .or (.eq #4 (tNum 8)) (.eq #4 (tNum 9)),
                      .lt #19 #13, .eq #20 (tNum 0),
                      (rwChildMatchD0 1 true).subst ![#8, #9, #12, #14, #15, #16, #5, #1, #19] ] ] ] ]

lemma noBall_rwFormBodyD0 : rwFormBodyD0.noBall = true := by
  simp [rwFormBodyD0, SmallD0.conj, SmallD0.disj, SmallD0.noBall, noBall_rwChildMatchD0]

lemma eval_rwFormBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF offF offR e kind tIdx depth src dst c1 c2 : V) :
    V ⊧/![c, d, nF, offF, offR, e, kind, tIdx, depth, src, dst, c1, c2] rwFormBodyD0.toForm ↔
      src < nF ∧ dst < nF ∧
      let fs_tag := dagF c d offF src 0; let fs_a1 := dagF c d offF src 1
      let fs_a2 := dagF c d offF src 2; let fs_bv := dagF c d offF src 3
      let fd_tag := dagF c d offF dst 0; let fd_a1 := dagF c d offF dst 1
      let fd_a2 := dagF c d offF dst 2; let fd_bv := dagF c d offF dst 3
      ((kind = 0 ∧ fs_bv = depth + 1 ∧ fd_bv = depth) ∨
       (kind = 1 ∧ fs_bv = depth + 1 ∧ fd_bv = depth + 1) ∨
       ((kind = 2 ∨ kind = 3) ∧ fs_bv = depth ∧ fd_bv = depth + 1)) ∧
      fd_tag = fs_tag ∧
      (((fs_tag = 0 ∨ fs_tag = 1) ∧ c1 = 0 ∧ c2 = 0) ∨
       ((fs_tag = 2 ∨ fs_tag = 3 ∨ fs_tag = 4 ∨ fs_tag = 5) ∧ c1 < e ∧ c2 < e ∧
         RwChildMatchV c d offR 0 kind tIdx depth fs_a1 fd_a1 c1 ∧
         RwChildMatchV c d offR 0 kind tIdx depth fs_a2 fd_a2 c2) ∨
       ((fs_tag = 6 ∨ fs_tag = 7) ∧ c1 < e ∧ c2 < e ∧
         RwChildMatchV c d offR 1 kind tIdx depth fs_a1 fd_a1 c1 ∧
         RwChildMatchV c d offR 1 kind tIdx depth fs_a2 fd_a2 c2) ∨
       ((fs_tag = 8 ∨ fs_tag = 9) ∧ c1 < e ∧ c2 = 0 ∧
         RwChildMatchV c d offR 1 kind tIdx (depth + 1) fs_a1 fd_a1 c1)) := by
  simp [rwFormBodyD0, SmallD0.conj, SmallD0.disj, SmallD0.eval_letBeta4, SmallD0.eval_subst,
    eval_rwChildMatchD0]

lemma bexBoundsLe_rwFormBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF offF offR e kind tIdx depth src dst c1 c2 : V) (hcW : c ≤ W) :
    rwFormBodyD0.BexBoundsLe W ![c, d, nF, offF, offR, e, kind, tIdx, depth, src, dst, c1, c2] := by
  refine ⟨trivial, trivial,
    SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa using hcW) fun s0 s1 s2 s3 =>
      SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa using hcW) fun d0 d1 d2 d3 => ?_⟩
  simp only [SmallD0.conj, SmallD0.disj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst,
    comp_vecCons, comp_vecEmpty, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by trivial, trivial, by trivial,
    ⟨by trivial, trivial, trivial,
      bexBoundsLe_rwChildMatchD0 0 false _ _ _ _ _ _ _ _ _ hcW,
      bexBoundsLe_rwChildMatchD0 0 false _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨by trivial, trivial, trivial,
      bexBoundsLe_rwChildMatchD0 1 false _ _ _ _ _ _ _ _ _ hcW,
      bexBoundsLe_rwChildMatchD0 1 false _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨by trivial, trivial, trivial,
      bexBoundsLe_rwChildMatchD0 1 true _ _ _ _ _ _ _ _ _ hcW⟩⟩

/-- Full rewrite witness validity (`RwRecOkV`). Env: `![c, d, nT, nF, offF, offR, e]`. -/
def rwRecOkD0 : SmallD0 7 :=
  SmallD0.letBeta8 #0 #1 (tAdd #5 (tMul (tNum 8) #6)) <|
    -- #0..#7 = r.(isForm,kind,tIdx,depth,src,dst,c1,c2)
    -- #8=c, #9=d, #10=nT, #11=nF, #12=offF, #13=offR, #14=e
    SmallD0.letBeta #8 #9 (tAdd (tMul (tNum 5) #2) (tNum 3)) <| -- tt_minBv
      -- #0=tt_minBv, #1..#8 = r.(isForm,kind,tIdx,depth,src,dst,c1,c2),
      -- #9=c, #10=d, #11=nT, #12=nF, #13=offF, #14=offR, #15=e
      SmallD0.conj
        [ .lt #2 (tNum 4), SmallD0.le #4 #12,
          .or (SmallD0.conj [.eq #2 (tNum 0), .lt #3 #11, .eq #0 (tNum 0)])
              (.and (.neq #2 (tNum 0)) (.eq #3 (tNum 0))),
          .or (.and (.eq #1 (tNum 0))
                (rwTermBodyD0.subst ![#9, #10, #11, #14, #15, #2, #3, #4, #5, #6, #7, #8]))
              (.and (.eq #1 (tNum 1))
                (rwFormBodyD0.subst ![#9, #10, #12, #13, #14, #15, #2, #3, #4, #5, #6, #7, #8])) ]

lemma noBall_rwRecOkD0 : rwRecOkD0.noBall = true := by
  simp [rwRecOkD0, SmallD0.conj, SmallD0.noBall, noBall_rwTermBodyD0, noBall_rwFormBodyD0]

lemma eval_rwRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nT nF offF offR e : V) :
    V ⊧/![c, d, nT, nF, offF, offR, e] rwRecOkD0.toForm ↔ RwRecOkV c d nT nF offF offR e := by
  simp [rwRecOkD0, SmallD0.eval_letBeta8, SmallD0.eval_letBeta, SmallD0.conj,
    SmallD0.eval_subst, eval_rwTermBodyD0, eval_rwFormBodyD0, RwRecOkV]

lemma bexBoundsLe_rwRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nT nF offF offR e : V) (hcW : c ≤ W) :
    rwRecOkD0.BexBoundsLe W ![c, d, nT, nF, offF, offR, e] := by
  refine SmallD0.bexBoundsLe_letBeta8 _ _ _ _ _ (by simpa using hcW)
    fun u0 u1 u2 u3 u4 u5 u6 u7 =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun tmv _ => ?_
  simp only [SmallD0.conj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst,
    comp_vecCons, comp_vecEmpty, valb_bvar, Matrix.cons_val]
  exact ⟨trivial, trivial, by trivial,
    ⟨trivial, bexBoundsLe_rwTermBodyD0 _ _ _ _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, bexBoundsLe_rwFormBodyD0 _ _ _ _ _ _ _ _ _ _ _ _ _ hcW⟩⟩

end RwBuilders

/-! #### 4.4 Parse & Horner `SmallD0` Builders -/

section ParseAndHornerBuilders

/-- `FlipTokRelV t ft`. Env: `![t, ft]`. -/
def flipTokRelD0 : SmallD0 2 :=
  SmallD0.disj
    [ .and (.lt #0 (tNum 7)) (.eq #1 #0),
      .and (.eq #0 (tNum 7)) (.eq #1 (tNum 8)),
      .and (.eq #0 (tNum 8)) (.eq #1 (tNum 7)),
      .and (.eq #0 (tNum 9)) (.eq #1 (tNum 10)),
      .and (.eq #0 (tNum 10)) (.eq #1 (tNum 9)),
      .and (.eq #0 (tNum 11)) (.eq #1 (tNum 12)),
      .and (.eq #0 (tNum 12)) (.eq #1 (tNum 11)),
      .and (.eq #0 (tNum 13)) (.eq #1 (tNum 14)),
      .and (.eq #0 (tNum 14)) (.eq #1 (tNum 13)),
      .and (.eq #0 (tNum 15)) (.eq #1 (tNum 16)),
      .and (.eq #0 (tNum 16)) (.eq #1 (tNum 15)),
      .and (.lt (tNum 16) #0) (.eq #1 #0) ]

lemma noBall_flipTokRelD0 : flipTokRelD0.noBall = true := rfl

lemma eval_flipTokRelD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (t ft : V) :
    V ⊧/![t, ft] flipTokRelD0.toForm ↔ FlipTokRelV t ft := by
  simp [flipTokRelD0, SmallD0.disj, FlipTokRelV]

lemma bexBoundsLe_flipTokRelD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (t ft : V) :
    flipTokRelD0.BexBoundsLe W ![t, ft] := by
  simp [flipTokRelD0, SmallD0.disj, SmallD0.BexBoundsLe]

/-- `isForm = 0` branch of `ParseRecOkV`. Env: `![c, d, nT, nP, offP, j, tok, endPos, node]`. -/
def parseTermBodyD0 : SmallD0 9 :=
  .and (.lt #8 #2) <|
    SmallD0.letBeta #0 #1 (tMul (tNum 5) #8) <| -- tn_tag
      SmallD0.letBeta #1 #2 (tAdd (tMul (tNum 5) #9) tOne) <| -- tn_a1
        SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 5) #10) (tNum 2)) <| -- tn_a2
          -- #0=tn_a2, #1=tn_a1, #2=tn_tag,
          -- #3=c, #4=d, #5=nT, #6=nP, #7=offP, #8=j, #9=tok, #10=endPos, #11=node
          SmallD0.letBeta4 #3 #4 (tAdd #7 (tMul (tNum 4) (tAdd #8 tOne))) <|
            -- #0..#3 = p1.(tok,endPos,node,isForm),
            -- #4=tn_a2, #5=tn_a1, #6=tn_tag,
            -- #7=c, #8=d, #9=nT, #10=nP, #11=offP, #12=j, #13=tok, #14=endPos, #15=node
            SmallD0.letBeta #7 #8 (tMul (tNum 5) #2) <| -- tn1_tag
              SmallD0.letBeta #8 #9 (tAdd (tMul (tNum 5) #3) tOne) <| -- tn1_a1
                SmallD0.letBeta4 #9 #10 (tAdd #13 (tMul (tNum 4) #3)) <|
                  -- #0..#3 = p2.(tok,endPos,node,isForm),
                  -- #4=tn1_a1, #5=tn1_tag,
                  -- #6..#9 = p1.(tok,endPos,node,isForm),
                  -- #10=tn_a2, #11=tn_a1, #12=tn_tag,
                  -- #13=c, #14=d, #15=nT, #16=nP, #17=offP, #18=j, #19=tok, #20=endPos, #21=node
                  SmallD0.disj
                    [ SmallD0.conj [.eq #19 (tNum 1), .eq #20 (tAdd #18 tOne), .eq #12 (tNum 0)],
                      SmallD0.conj [.eq #19 (tNum 2), .eq #20 (tAdd #18 tOne), .eq #12 (tNum 1)],
                      SmallD0.conj [.eq #19 (tNum 5), .eq #20 (tAdd #18 tOne),
                        .eq #12 (tNum 2), .eq #11 (tNum 0)],
                      SmallD0.conj [.eq #19 (tNum 6), .lt (tAdd #18 tOne) #16,
                        .eq #9 (tNum 0), .eq #20 #7, .eq #12 (tNum 2),
                        .lt #8 #15, .eq #5 (tNum 2), .eq #11 (tAdd #4 tOne)],
                      SmallD0.conj [.or (.eq #19 (tNum 3)) (.eq #19 (tNum 4)),
                        .lt (tAdd #18 tOne) #16, .eq #9 (tNum 0), .lt #7 #16,
                        .eq #3 (tNum 0), .eq #20 #1,
                        .eq #12 (tAdd #19 tOne), .eq #11 #8, .eq #10 #2] ]

lemma noBall_parseTermBodyD0 : parseTermBodyD0.noBall = true := rfl

lemma eval_parseTermBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nT nP offP j tok endPos node : V) :
    V ⊧/![c, d, nT, nP, offP, j, tok, endPos, node] parseTermBodyD0.toForm ↔
      node < nT ∧
      let tn_tag := dagT c d node 0; let tn_a1 := dagT c d node 1; let tn_a2 := dagT c d node 2
      ((tok = 1 ∧ endPos = j + 1 ∧ tn_tag = 0) ∨
       (tok = 2 ∧ endPos = j + 1 ∧ tn_tag = 1) ∨
       (tok = 5 ∧ endPos = j + 1 ∧ tn_tag = 2 ∧ tn_a1 = 0) ∨
       (tok = 6 ∧ j + 1 < nP ∧
         dagP c d offP (j + 1) 3 = 0 ∧ endPos = dagP c d offP (j + 1) 1 ∧
         tn_tag = 2 ∧ dagP c d offP (j + 1) 2 < nT ∧
         dagT c d (dagP c d offP (j + 1) 2) 0 = 2 ∧
         tn_a1 = dagT c d (dagP c d offP (j + 1) 2) 1 + 1) ∨
       ((tok = 3 ∨ tok = 4) ∧ j + 1 < nP ∧
         let p1_end := dagP c d offP (j + 1) 1
         let p1_node := dagP c d offP (j + 1) 2
         dagP c d offP (j + 1) 3 = 0 ∧ p1_end < nP ∧
         dagP c d offP p1_end 3 = 0 ∧ endPos = dagP c d offP p1_end 1 ∧
         tn_tag = tok + 1 ∧ tn_a1 = p1_node ∧ tn_a2 = dagP c d offP p1_end 2)) := by
  simp [parseTermBodyD0, SmallD0.conj, SmallD0.disj, SmallD0.eval_letBeta, SmallD0.eval_letBeta4]

lemma bexBoundsLe_parseTermBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nT nP offP j tok endPos node : V) (hcW : c ≤ W) :
    parseTermBodyD0.BexBoundsLe W ![c, d, nT, nP, offP, j, tok, endPos, node] := by
  refine ⟨trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ _ _ =>
                  by simp [SmallD0.conj, SmallD0.disj, SmallD0.BexBoundsLe]⟩

/-- `isForm = 1` branch of `ParseRecOkV`. Env: `![c, d, nF, nP, offF, offP, j, tok, endPos, node]`. -/
def parseFormBodyD0 : SmallD0 10 :=
  .and (.lt #9 #2) <|
    SmallD0.letBeta #0 #1 (tAdd #4 (tMul (tNum 7) #9)) <| -- fn_tag
      SmallD0.letBeta #1 #2 (tAdd (tAdd #5 (tMul (tNum 7) #10)) tOne) <| -- fn_a1
        SmallD0.letBeta #2 #3 (tAdd (tAdd #6 (tMul (tNum 7) #11)) (tNum 2)) <| -- fn_a2
          -- #0=fn_a2, #1=fn_a1, #2=fn_tag,
          -- #3=c, #4=d, #5=nF, #6=nP, #7=offF, #8=offP, #9=j, #10=tok, #11=endPos, #12=node
          SmallD0.letBeta4 #3 #4 (tAdd #8 (tMul (tNum 4) (tAdd #9 tOne))) <|
            -- #0..#3 = p1.(tok,endPos,node,isForm),
            -- #4=fn_a2, #5=fn_a1, #6=fn_tag,
            -- #7=c, #8=d, #9=nF, #10=nP, #11=offF, #12=offP, #13=j, #14=tok, #15=endPos, #16=node
            SmallD0.letBeta4 #7 #8 (tAdd #12 (tMul (tNum 4) #1)) <|
              -- #0..#3 = p2.(tok,endPos,node,isForm),
              -- #4..#7 = p1.(tok,endPos,node,isForm),
              -- #8=fn_a2, #9=fn_a1, #10=fn_tag,
              -- #11=c, #12=d, #13=nF, #14=nP, #15=offF, #16=offP, #17=j, #18=tok, #19=endPos, #20=node
              SmallD0.disj
                [ SmallD0.conj [.eq #18 (tNum 7), .eq #19 (tAdd #17 tOne), .eq #10 (tNum 0)],
                  SmallD0.conj [.eq #18 (tNum 8), .eq #19 (tAdd #17 tOne), .eq #10 (tNum 1)],
                  SmallD0.conj
                    [ SmallD0.disj [.eq #18 (tNum 9), .eq #18 (tNum 10), .eq #18 (tNum 11), .eq #18 (tNum 12)],
                      .lt (tAdd #17 tOne) #14, .eq #7 (tNum 0), .lt #5 #14,
                      .eq #3 (tNum 0), .eq #19 #1,
                      .eq (tAdd #10 (tNum 7)) #18, .eq #9 #6, .eq #8 #2 ],
                  SmallD0.conj
                    [ .or (.eq #18 (tNum 13)) (.eq #18 (tNum 14)),
                      .lt (tAdd #17 tOne) #14, .eq #7 (tNum 1), .lt #5 #14,
                      .eq #3 (tNum 1), .eq #19 #1,
                      .eq (tAdd #10 (tNum 7)) #18, .eq #9 #6, .eq #8 #2 ],
                  SmallD0.conj
                    [ .or (.eq #18 (tNum 15)) (.eq #18 (tNum 16)),
                      .lt (tAdd #17 tOne) #14, .eq #7 (tNum 1), .eq #19 #5,
                      .eq (tAdd #10 (tNum 7)) #18, .eq #9 #6 ] ]

lemma noBall_parseFormBodyD0 : parseFormBodyD0.noBall = true := rfl

lemma eval_parseFormBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF nP offF offP j tok endPos node : V) :
    V ⊧/![c, d, nF, nP, offF, offP, j, tok, endPos, node] parseFormBodyD0.toForm ↔
      node < nF ∧
      let fn_tag := dagF c d offF node 0; let fn_a1 := dagF c d offF node 1
      let fn_a2 := dagF c d offF node 2
      ((tok = 7 ∧ endPos = j + 1 ∧ fn_tag = 0) ∨
       (tok = 8 ∧ endPos = j + 1 ∧ fn_tag = 1) ∨
       ((tok = 9 ∨ tok = 10 ∨ tok = 11 ∨ tok = 12) ∧ j + 1 < nP ∧
         let p1_end := dagP c d offP (j + 1) 1
         let p1_node := dagP c d offP (j + 1) 2
         dagP c d offP (j + 1) 3 = 0 ∧ p1_end < nP ∧
         dagP c d offP p1_end 3 = 0 ∧ endPos = dagP c d offP p1_end 1 ∧
         fn_tag + 7 = tok ∧ fn_a1 = p1_node ∧ fn_a2 = dagP c d offP p1_end 2) ∨
       ((tok = 13 ∨ tok = 14) ∧ j + 1 < nP ∧
         let p1_end := dagP c d offP (j + 1) 1
         let p1_node := dagP c d offP (j + 1) 2
         dagP c d offP (j + 1) 3 = 1 ∧ p1_end < nP ∧
         dagP c d offP p1_end 3 = 1 ∧ endPos = dagP c d offP p1_end 1 ∧
         fn_tag + 7 = tok ∧ fn_a1 = p1_node ∧ fn_a2 = dagP c d offP p1_end 2) ∨
       ((tok = 15 ∨ tok = 16) ∧ j + 1 < nP ∧
         dagP c d offP (j + 1) 3 = 1 ∧ endPos = dagP c d offP (j + 1) 1 ∧
         fn_tag + 7 = tok ∧ fn_a1 = dagP c d offP (j + 1) 2)) := by
  simp [parseFormBodyD0, SmallD0.conj, SmallD0.disj, SmallD0.eval_letBeta, SmallD0.eval_letBeta4]

lemma bexBoundsLe_parseFormBodyD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF nP offF offP j tok endPos node : V) (hcW : c ≤ W) :
    parseFormBodyD0.BexBoundsLe W ![c, d, nF, nP, offF, offP, j, tok, endPos, node] := by
  refine ⟨trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ _ _ =>
            SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ _ _ =>
              by simp [SmallD0.conj, SmallD0.disj, SmallD0.BexBoundsLe]⟩

/-- Full parse table entry check (`ParseRecOkV`). Env: `![c, d, nT, nF, nP, offF, offP, j]`. -/
def parseRecOkD0 : SmallD0 8 :=
  SmallD0.letBeta4 #0 #1 (tAdd #6 (tMul (tNum 4) #7)) <|
    -- #0=tok, #1=endPos, #2=node, #3=isForm,
    -- #4=c, #5=d, #6=nT, #7=nF, #8=nP, #9=offF, #10=offP, #11=j
    SmallD0.conj
      [ .lt #11 #1, SmallD0.le #1 #8,
        .or (.and (.eq #3 (tNum 0))
              (parseTermBodyD0.subst ![#4, #5, #6, #8, #10, #11, #0, #1, #2]))
            (.and (.eq #3 (tNum 1))
              (parseFormBodyD0.subst ![#4, #5, #7, #8, #9, #10, #11, #0, #1, #2])) ]

lemma noBall_parseRecOkD0 : parseRecOkD0.noBall = true := by
  simp [parseRecOkD0, SmallD0.conj, SmallD0.noBall, noBall_parseTermBodyD0, noBall_parseFormBodyD0]

lemma eval_parseRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nT nF nP offF offP j : V) :
    V ⊧/![c, d, nT, nF, nP, offF, offP, j] parseRecOkD0.toForm ↔
      ParseRecOkV c d nT nF nP offF offP j := by
  simp [parseRecOkD0, SmallD0.eval_letBeta4, SmallD0.conj, SmallD0.eval_subst,
    eval_parseTermBodyD0, eval_parseFormBodyD0, ParseRecOkV]

lemma bexBoundsLe_parseRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nT nF nP offF offP j : V) (hcW : c ≤ W) :
    parseRecOkD0.BexBoundsLe W ![c, d, nT, nF, nP, offF, offP, j] := by
  refine SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa using hcW)
    fun u0 u1 u2 u3 => ?_
  simp only [SmallD0.conj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst,
    comp_vecCons, comp_vecEmpty, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨trivial, trivial,
    ⟨trivial, bexBoundsLe_parseTermBodyD0 _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, bexBoundsLe_parseFormBodyD0 _ _ _ _ _ _ _ _ _ _ hcW⟩⟩

/-- Horner suffix-code & power-of-32 recurrences (`HornerOkV`).
Env: `![c, d, offP, offH, offD, offPow, j]`. -/
def hornerOkD0 : SmallD0 7 :=
  SmallD0.letBeta #0 #1 (tAdd #2 (tMul (tNum 4) #6)) <| -- tok
    SmallD0.letBeta #1 #2 (tAdd #4 #7) <| -- H[j]
      SmallD0.letBeta #2 #3 (tAdd #5 (tAdd #8 tOne)) <| -- H[j+1]
        SmallD0.letBeta #3 #4 (tAdd #7 #9) <| -- DH[j]
          SmallD0.letBeta #4 #5 (tAdd #8 (tAdd #10 tOne)) <| -- DH[j+1]
            SmallD0.letBeta #5 #6 (tAdd #10 #11) <| -- P32[j]
              SmallD0.letBeta #6 #7 (tAdd #11 (tAdd #12 tOne)) <| -- P32[j+1]
                -- #0=P32[j+1], #1=P32[j], #2=DH[j+1], #3=DH[j], #4=H[j+1], #5=H[j], #6=tok
                SmallD0.conj
                  [ .eq #5 (tAdd #6 (tMul (tNum 32) #4)),
                    .bex (tNum 17)
                      (.and (flipTokRelD0.subst ![#7, #0])
                        (.eq #4 (tAdd #0 (tMul (tNum 32) #3)))),
                    .eq #0 (tMul (tNum 32) #1) ]

lemma noBall_hornerOkD0 : hornerOkD0.noBall = true := by
  simp [hornerOkD0, SmallD0.conj, SmallD0.noBall, noBall_flipTokRelD0]

lemma eval_hornerOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d offP offH offD offPow j : V) :
    V ⊧/![c, d, offP, offH, offD, offPow, j] hornerOkD0.toForm ↔
      HornerOkV c d offP offH offD offPow j := by
  simp [hornerOkD0, SmallD0.eval_letBeta, SmallD0.conj, SmallD0.eval_subst,
    eval_flipTokRelD0, HornerOkV]

lemma bexBoundsLe_hornerOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d offP offH offD offPow j : V) (hcW : c ≤ W) (h16 : (16 : V) ≤ W) :
    hornerOkD0.BexBoundsLe W ![c, d, offP, offH, offD, offPow, j] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => ?_
  refine ⟨trivial, ⟨?_, fun w _ => ⟨?_, trivial⟩⟩, trivial⟩
  · have h17 : (17 : V) = 16 + 1 := by norm_num
    simpa [h17] using add_le_add h16 (le_refl 1)
  · simp only [SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty, valb_bvar,
      Matrix.cons_val_zero, Matrix.cons_val]
    exact bexBoundsLe_flipTokRelD0 _ _

end ParseAndHornerBuilders

/-! #### 4.5 Proof Step `SmallD0` Builders (Rules 0..11) -/

section StepBuilders

/-- Rule 1 (K): `p 🡒 (q 🡒 p)`. Env: `![c, d, nF, offF, form]`. -/
def stepRule1D0 : SmallD0 5 :=
  SmallD0.withUnwrapImp #0 #1 #2 #3 #4 <|
    -- #0=p, #1=rhs, #2=c, #3=d, #4=nF, #5=offF, #6=form
    SmallD0.withUnwrapImp #2 #3 #4 #5 #1 <|
      -- #0=q, #1=p', #2=p, #3=rhs, ...
      .eq #2 #1

lemma noBall_stepRule1D0 : stepRule1D0.noBall = true := rfl

lemma eval_stepRule1D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF offF form : V) :
    V ⊧/![c, d, nF, offF, form] stepRule1D0.toForm ↔
      ∃ p rhs q p', UnwrapImpV c d nF offF form p rhs ∧ UnwrapImpV c d nF offF rhs q p' ∧ p = p' := by
  simp only [stepRule1D0, SmallD0.eval_withUnwrapImp, SmallD0.eval_eq, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨p, rhs, h1, q, p', h2, heq⟩; exact ⟨p, rhs, q, p', h1, h2, heq⟩
  · rintro ⟨p, rhs, q, p', h1, h2, heq⟩; exact ⟨p, rhs, h1, q, p', h2, heq⟩

lemma bexBoundsLe_stepRule1D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF offF form : V) (hcW : c ≤ W) :
    stepRule1D0.BexBoundsLe W ![c, d, nF, offF, form] :=
  SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      trivial

/-- Rule 2 (S): `(p 🡒 (q 🡒 r)) 🡒 ((p 🡒 q) 🡒 (p 🡒 r))`. Env: `![c, d, nF, offF, form]`. -/
def stepRule2D0 : SmallD0 5 :=
  SmallD0.withUnwrapImp #0 #1 #2 #3 #4 <| -- #0=lhs, #1=rhs, #2=c, #3=d, #4=nF, #5=offF
    SmallD0.withUnwrapImp #2 #3 #4 #5 #0 <| -- #0=p1, #1=qr, #2=lhs, #3=rhs, #4=c, #5=d, #6=nF, #7=offF
      SmallD0.withUnwrapImp #4 #5 #6 #7 #3 <| -- #0=pq, #1=pr, #2=p1, #3=qr, #4=lhs, #5=rhs, #6=c, #7=d, #8=nF, #9=offF
        SmallD0.withUnwrapImp #6 #7 #8 #9 #3 <| -- #0=q1, #1=r1, #2=pq, #3=pr, #4=p1, #5=qr, ..., #8=c, #9=d, #10=nF, #11=offF
          SmallD0.withUnwrapImp #8 #9 #10 #11 #2 <| -- #0=p2, #1=q2, #2=q1, #3=r1, #4=pq, #5=pr, #6=p1, ..., #10=c, #11=d, #12=nF, #13=offF
            SmallD0.withUnwrapImp #10 #11 #12 #13 #5 <| -- #0=p3, #1=r2, #2=p2, #3=q2, #4=q1, #5=r1, #6=pq, #7=pr, #8=p1
              SmallD0.conj [.eq #8 #2, .eq #8 #0, .eq #4 #3, .eq #5 #1]

lemma noBall_stepRule2D0 : stepRule2D0.noBall = true := rfl

lemma eval_stepRule2D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF offF form : V) :
    V ⊧/![c, d, nF, offF, form] stepRule2D0.toForm ↔
      ∃ lhs rhs p1 qr pq pr q1 r1 p2 q2 p3 r2,
        UnwrapImpV c d nF offF form lhs rhs ∧
        UnwrapImpV c d nF offF lhs p1 qr ∧
        UnwrapImpV c d nF offF rhs pq pr ∧
        UnwrapImpV c d nF offF qr q1 r1 ∧
        UnwrapImpV c d nF offF pq p2 q2 ∧
        UnwrapImpV c d nF offF pr p3 r2 ∧
        p1 = p2 ∧ p1 = p3 ∧ q1 = q2 ∧ r1 = r2 := by
  simp only [stepRule2D0, SmallD0.conj, SmallD0.eval_withUnwrapImp, SmallD0.eval_and,
    SmallD0.eval_eq, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨lhs, rhs, h1, p1, qr, h2, pq, pr, h3, q1, r1, h4, p2, q2, h5, p3, r2, h6, h7⟩
    exact ⟨lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨lhs, rhs, h1, p1, qr, h2, pq, pr, h3, q1, r1, h4, p2, q2, h5, p3, r2, h6, h7⟩

lemma bexBoundsLe_stepRule2D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF offF form : V) (hcW : c ≤ W) :
    stepRule2D0.BexBoundsLe W ![c, d, nF, offF, form] :=
  SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
              by simp [SmallD0.conj, SmallD0.BexBoundsLe]

/-- Rule 3 (Contra): `(∼p 🡒 ∼q) 🡒 (q 🡒 p)`. Env: `![c, d, nF, offF, form]`. -/
def stepRule3D0 : SmallD0 5 :=
  SmallD0.withUnwrapImp #0 #1 #2 #3 #4 <| -- #0=lhs, #1=rhs, #2=c, #3=d, #4=nF, #5=offF
    SmallD0.withUnwrapImp #2 #3 #4 #5 #0 <| -- #0=np, #1=nq, #2=lhs, #3=rhs, #4=c, #5=d, #6=nF, #7=offF
      SmallD0.withUnwrapImp #4 #5 #6 #7 #3 <| -- #0=q, #1=p, #2=np, #3=nq, ..., #6=c, #7=d, #8=nF, #9=offF
        SmallD0.conj
          [ .lt #1 #8, .lt #0 #8,
            SmallD0.letBeta #6 #7 (tAdd (tAdd #9 (tMul (tNum 7) #1)) (tNum 4)) <| -- fp_neg
              SmallD0.letBeta #7 #8 (tAdd (tAdd #10 (tMul (tNum 7) #1)) (tNum 4)) <| -- fq_neg
                -- #0=fq_neg, #1=fp_neg, #2=q, #3=p, #4=np, #5=nq
                .and (.eq #4 #1) (.eq #5 #0) ]

lemma noBall_stepRule3D0 : stepRule3D0.noBall = true := rfl

lemma eval_stepRule3D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF offF form : V) :
    V ⊧/![c, d, nF, offF, form] stepRule3D0.toForm ↔
      ∃ lhs rhs np nq q p,
        UnwrapImpV c d nF offF form lhs rhs ∧
        UnwrapImpV c d nF offF lhs np nq ∧
        UnwrapImpV c d nF offF rhs q p ∧
        p < nF ∧ q < nF ∧ np = dagF c d offF p 4 ∧ nq = dagF c d offF q 4 := by
  simp only [stepRule3D0, SmallD0.conj, SmallD0.eval_withUnwrapImp, SmallD0.eval_letBeta,
    SmallD0.eval_and, SmallD0.eval_eq, SmallD0.eval_lt, tAdd_valb, tMul_valb, tNum_valb,
    valb_bvar, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨lhs, rhs, h1, np, nq, h2, q, p, h3, h4⟩
    exact ⟨lhs, rhs, np, nq, q, p, h1, h2, h3, h4⟩
  · rintro ⟨lhs, rhs, np, nq, q, p, h1, h2, h3, h4⟩
    exact ⟨lhs, rhs, h1, np, nq, h2, q, p, h3, h4⟩

lemma bexBoundsLe_stepRule3D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF offF form : V) (hcW : c ≤ W) :
    stepRule3D0.BexBoundsLe W ![c, d, nF, offF, form] :=
  SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        ⟨trivial, trivial,
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
              ⟨trivial, trivial⟩⟩

/-- Rule 4 (AllElim). Env: `![c, d, nF, nR, offF, offR, form, a1]`. -/
def stepRule4D0 : SmallD0 8 :=
  .and (.lt #7 #3) <|
    SmallD0.withUnwrapImp #0 #1 #2 #4 #6 <|
      -- #0=lhs, #1=rhs, #2=c, #3=d, #4=nF, #5=nR, #6=offF, #7=offR, #8=form, #9=a1
      .and (.lt #0 #4) <|
        SmallD0.letBeta #2 #3 (tAdd #6 (tMul (tNum 7) #0)) <| -- fl_tag
          SmallD0.letBeta #3 #4 (tAdd (tAdd #7 (tMul (tNum 7) #1)) tOne) <| -- fl_a1
            SmallD0.letBeta6 #4 #5 (tAdd #9 (tMul (tNum 8) #11)) <|
              -- #0..#5 = rw.(isForm,kind,tIdx,depth,src,dst),
              -- #6=fl_a1, #7=fl_tag, #8=lhs, #9=rhs
              SmallD0.conj
                [ .eq #7 (tNum 8), .eq #0 (tNum 1), .eq #1 (tNum 0), .eq #3 (tNum 0),
                  .eq #4 #6, .eq #5 #9 ]

lemma noBall_stepRule4D0 : stepRule4D0.noBall = true := rfl

lemma eval_stepRule4D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF nR offF offR form a1 : V) :
    V ⊧/![c, d, nF, nR, offF, offR, form, a1] stepRule4D0.toForm ↔
      a1 < nR ∧ ∃ lhs rhs, UnwrapImpV c d nF offF form lhs rhs ∧ lhs < nF ∧
        dagF c d offF lhs 0 = 8 ∧
        dagR c d offR a1 0 = 1 ∧ dagR c d offR a1 1 = 0 ∧ dagR c d offR a1 3 = 0 ∧
        dagR c d offR a1 4 = dagF c d offF lhs 1 ∧ dagR c d offR a1 5 = rhs := by
  simp [stepRule4D0, SmallD0.conj, SmallD0.eval_withUnwrapImp, SmallD0.eval_letBeta,
    SmallD0.eval_letBeta6]

lemma bexBoundsLe_stepRule4D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF nR offF offR form a1 : V) (hcW : c ≤ W) :
    stepRule4D0.BexBoundsLe W ![c, d, nF, nR, offF, offR, form, a1] :=
  ⟨trivial, SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    ⟨trivial,
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
            fun _ _ _ _ _ _ => by simp [SmallD0.conj, SmallD0.BexBoundsLe]⟩⟩

/-- Rule 5 (AllDist). Env: `![c, d, nF, offF, form]`. -/
def stepRule5D0 : SmallD0 5 :=
  SmallD0.withUnwrapImp #0 #1 #2 #3 #4 <| -- #0=lhs, #1=rhs, #2=c, #3=d, #4=nF, #5=offF
    .and (.lt #0 #4) <|
      SmallD0.withUnwrapImp #2 #3 #4 #5 #1 <| -- #0=ap, #1=aq, #2=lhs, #3=rhs, #4=c, #5=d, #6=nF, #7=offF
        SmallD0.letBeta #4 #5 (tAdd #7 (tMul (tNum 7) #2)) <| -- fl_tag
          SmallD0.letBeta #5 #6 (tAdd (tAdd #8 (tMul (tNum 7) #3)) tOne) <| -- fl_a1
            -- #0=fl_a1, #1=fl_tag, #2=ap, #3=aq, #4=lhs, #5=rhs, #6=c, #7=d, #8=nF, #9=offF
            .and (.eq #1 (tNum 8)) <|
              SmallD0.withUnwrapImp #6 #7 #8 #9 #0 <|
                -- #0=p1, #1=q1, #2=fl_a1, #3=fl_tag, #4=ap, #5=aq, #6=lhs, #7=rhs, #8=c, #9=d, #10=nF, #11=offF
                SmallD0.conj
                  [ .lt #4 #10, .lt #5 #10,
                    SmallD0.letBeta #8 #9 (tAdd #11 (tMul (tNum 7) #4)) <| -- fap_tag
                      SmallD0.letBeta #9 #10 (tAdd (tAdd #12 (tMul (tNum 7) #5)) tOne) <| -- fap_a1
                        SmallD0.letBeta #10 #11 (tAdd #13 (tMul (tNum 7) #7)) <| -- faq_tag
                          SmallD0.letBeta #11 #12 (tAdd (tAdd #14 (tMul (tNum 7) #8)) tOne) <| -- faq_a1
                            -- #0=faq_a1, #1=faq_tag, #2=fap_a1, #3=fap_tag, #4=p1, #5=q1
                            SmallD0.conj [.eq #3 (tNum 8), .eq #1 (tNum 8), .eq #2 #4, .eq #0 #5] ]

lemma noBall_stepRule5D0 : stepRule5D0.noBall = true := rfl

lemma eval_stepRule5D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF offF form : V) :
    V ⊧/![c, d, nF, offF, form] stepRule5D0.toForm ↔
      ∃ lhs rhs ap aq p1 q1,
        UnwrapImpV c d nF offF form lhs rhs ∧ lhs < nF ∧
        UnwrapImpV c d nF offF rhs ap aq ∧
        dagF c d offF lhs 0 = 8 ∧
        UnwrapImpV c d nF offF (dagF c d offF lhs 1) p1 q1 ∧
        ap < nF ∧ aq < nF ∧
        dagF c d offF ap 0 = 8 ∧ dagF c d offF aq 0 = 8 ∧
        dagF c d offF ap 1 = p1 ∧ dagF c d offF aq 1 = q1 := by
  simp only [stepRule5D0, SmallD0.conj, SmallD0.eval_withUnwrapImp, SmallD0.eval_letBeta,
    SmallD0.eval_and, SmallD0.eval_eq, SmallD0.eval_lt, tAdd_valb, tMul_valb, tNum_valb, tOne_valb,
    valb_bvar, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dagF_zero]
  constructor
  · rintro ⟨lhs, rhs, h1, hl, ap, aq, h2, ht8, p1, q1, h3, h4⟩
    exact ⟨lhs, rhs, ap, aq, p1, q1, h1, hl, h2, ht8, h3, h4⟩
  · rintro ⟨lhs, rhs, ap, aq, p1, q1, h1, hl, h2, ht8, h3, h4⟩
    exact ⟨lhs, rhs, h1, hl, ap, aq, h2, ht8, p1, q1, h3, h4⟩

lemma bexBoundsLe_stepRule5D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF offF form : V) (hcW : c ≤ W) :
    stepRule5D0.BexBoundsLe W ![c, d, nF, offF, form] :=
  SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    ⟨trivial, SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          ⟨trivial, SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
            ⟨trivial, trivial,
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                  SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                      by simp [SmallD0.conj, SmallD0.BexBoundsLe]⟩⟩⟩

/-- Rule 6 (AllVac). Env: `![c, d, nF, nR, offF, offR, form, a1]`. -/
def stepRule6D0 : SmallD0 8 :=
  .and (.lt #7 #3) <|
    SmallD0.withUnwrapImp #0 #1 #2 #4 #6 <|
      -- #0=lhs, #1=rhs, #2=c, #3=d, #4=nF, #5=nR, #6=offF, #7=offR, #8=form, #9=a1
      .and (.lt #1 #4) <|
        SmallD0.letBeta #2 #3 (tAdd #6 (tMul (tNum 7) #1)) <| -- fr_tag
          SmallD0.letBeta #3 #4 (tAdd (tAdd #7 (tMul (tNum 7) #2)) tOne) <| -- fr_a1
            SmallD0.letBeta6 #4 #5 (tAdd #9 (tMul (tNum 8) #11)) <|
              -- #0..#5 = rw.(isForm,kind,tIdx,depth,src,dst),
              -- #6=fr_a1, #7=fr_tag, #8=lhs, #9=rhs
              SmallD0.conj
                [ .eq #7 (tNum 8), .eq #0 (tNum 1), .eq #1 (tNum 3), .eq #3 (tNum 0),
                  .eq #4 #8, .eq #5 #6 ]

lemma noBall_stepRule6D0 : stepRule6D0.noBall = true := rfl

lemma eval_stepRule6D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF nR offF offR form a1 : V) :
    V ⊧/![c, d, nF, nR, offF, offR, form, a1] stepRule6D0.toForm ↔
      a1 < nR ∧ ∃ lhs rhs, UnwrapImpV c d nF offF form lhs rhs ∧ rhs < nF ∧
        dagF c d offF rhs 0 = 8 ∧
        dagR c d offR a1 0 = 1 ∧ dagR c d offR a1 1 = 3 ∧ dagR c d offR a1 3 = 0 ∧
        dagR c d offR a1 4 = lhs ∧ dagR c d offR a1 5 = dagF c d offF rhs 1 := by
  simp [stepRule6D0, SmallD0.conj, SmallD0.eval_withUnwrapImp, SmallD0.eval_letBeta,
    SmallD0.eval_letBeta6]

lemma bexBoundsLe_stepRule6D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF nR offF offR form a1 : V) (hcW : c ≤ W) :
    stepRule6D0.BexBoundsLe W ![c, d, nF, nR, offF, offR, form, a1] :=
  ⟨trivial, SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    ⟨trivial,
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
            fun _ _ _ _ _ _ => by simp [SmallD0.conj, SmallD0.BexBoundsLe]⟩⟩

/-- Rule 7 (`PAminus`, explicit 26-way disjunction over `paMinusAxioms`).
Env: `![c, d, nP, offP, offH, offPow, form, a1, a2]`. -/
def stepRule7D0 : SmallD0 9 :=
  .and (.lt #8 #2) <|
    SmallD0.letBeta4 #0 #1 (tAdd #3 (tMul (tNum 4) #8)) <|
      -- #0=tok, #1=endPos, #2=node, #3=isForm,
      -- #4=c, #5=d, #6=nP, #7=offP, #8=offH, #9=offPow, #10=form, #11=a1, #12=a2
      SmallD0.conj
        [ .eq #3 (tNum 1), .eq #2 #10,
          SmallD0.letBeta #4 #5 (tAdd #8 #12) <| -- H[a2]
            SmallD0.letBeta #5 #6 (tAdd #9 #2) <| -- H[endPos]
              -- #0=H[endPos], #1=H[a2], #2..#5=pr.(tok,endPos,node,isForm),
              -- #6=c, #7=d, #8=nP, #9=offP, #10=offH, #11=offPow, #12=form, #13=a1, #14=a2
              SmallD0.disj ((List.finRange 26).map fun m =>
                let len := (toksOfForm paMinusAxioms[m.val]).length
                let code := sentCode paMinusAxioms[m.val]
                SmallD0.conj
                  [ .eq #13 (tNum m.val),
                    .eq #3 (tAdd #14 (tNum len)),
                    SmallD0.letBeta #6 #7 (tAdd #11 (tNum len)) <| -- P32[len]
                      .eq #2 (tAdd (tNum code) (tMul #0 #1)) ]) ]

lemma noBall_stepRule7D0 : stepRule7D0.noBall = true := by
  simp only [stepRule7D0, SmallD0.conj, SmallD0.noBall, SmallD0.noBall_letBeta4,
    SmallD0.noBall_letBeta]
  refine SmallD0.noBall_disj ?_
  intro φ hφ
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨m, _, rfl⟩
  rfl

lemma eval_stepRule7D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nP offP offH offPow form a1 a2 : V) :
    V ⊧/![c, d, nP, offP, offH, offPow, form, a1, a2] stepRule7D0.toForm ↔
      a2 < nP ∧ dagP c d offP a2 3 = 1 ∧ dagP c d offP a2 2 = form ∧
      ∃ m : Fin 26,
        a1 = (m.val : V) ∧
        dagP c d offP a2 1 = a2 + ((toksOfForm paMinusAxioms[m.val]).length : V) ∧
        dagH c d offH a2 = (sentCode paMinusAxioms[m.val] : V) +
          dagP32 c d offPow ((toksOfForm paMinusAxioms[m.val]).length : V) *
            dagH c d offH (dagP c d offP a2 1) := by
  simp only [stepRule7D0, SmallD0.conj, SmallD0.eval_and, SmallD0.eval_lt, SmallD0.eval_eq,
    SmallD0.eval_letBeta4, SmallD0.eval_letBeta, SmallD0.eval_disj, List.mem_map,
    List.mem_finRange, true_and, exists_exists_eq_and,
    tAdd_valb, tMul_valb, tNum_valb, valb_bvar, Nat.cast_ofNat, Nat.cast_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

lemma bexBoundsLe_stepRule7D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nP offP offH offPow form a1 a2 : V) (hcW : c ≤ W) :
    stepRule7D0.BexBoundsLe W ![c, d, nP, offP, offH, offPow, form, a1, a2] := by
  refine ⟨trivial,
    SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ _ _ =>
      ⟨trivial, trivial,
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_disj _ fun φ hφ => ?_⟩⟩
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨m, _, rfl⟩
  exact ⟨trivial, trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ => trivial⟩

/-- Rule 8 (Induction, with optional `restrict` requiring `fphi.sr ≤ 1`).
Env: `![c, d, nT, nF, nR, offF, offR, form, a1, a2]`. -/
def stepRule8InnerD0 (restrict : Bool) : SmallD0 14 :=
  -- Env: ![c, d, nT, nF, offF, offR, a1, a2, phi0, phi1, phiS, fsa_tag, fca_tag, fca_a1]
  SmallD0.letBeta6 #0 #1 (tAdd #5 (tMul (tNum 8) #6)) <| -- #0..#5 = rw0
    SmallD0.letBeta6 #6 #7 (tAdd #11 (tMul (tNum 8) #13)) <| -- #0..#5 = rwS, #6..#11 = rw0
      -- #0..#5=rwS, #6..#11=rw0,
      -- #12=c, #13=d, #14=nT, #15=nF, #16=offF, #17=offR, #18=a1, #19=a2,
      -- #20=phi0, #21=phi1, #22=phiS, #23=fsa_tag, #24=fca_tag, #25=fca_a1
      SmallD0.letBeta #12 #13 (tMul (tNum 5) #8) <| -- tz_tag
        SmallD0.letBeta #13 #14 (tAdd (tAdd #17 (tMul (tNum 7) #26)) (tNum 5)) <| -- fphi_sr
          -- #0=fphi_sr, #1=tz_tag, #2..#7=rwS, #8..#13=rw0,
          -- #14=c, #15=d, #16=nT, #17=nF, #18=offF, #19=offR, #20=a1, #21=a2,
          -- #22=phi0, #23=phi1, #24=phiS, #25=fsa_tag, #26=fca_tag, #27=fca_a1
          SmallD0.conj
            [ .eq #25 (tNum 8), .eq #26 (tNum 8),
              .lt #10 #16, .lt #27 #17,
              .eq #23 #27,
              .eq #8 (tNum 1), .eq #9 (tNum 0), .eq #1 (tNum 0),
              .eq #11 (tNum 0), .eq #12 #23, .eq #13 #22,
              .eq #2 (tNum 1), .eq #3 (tNum 1),
              .eq #5 (tNum 0), .eq #6 #23, .eq #7 #24,
              if restrict then SmallD0.le #0 (tNum 1) else .verum ]

lemma noBall_stepRule8InnerD0 (restrict : Bool) : (stepRule8InnerD0 restrict).noBall = true := by
  cases restrict <;> rfl

lemma eval_stepRule8InnerD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (restrict : Bool) (c d nT nF offF offR a1 a2 phi0 phi1 phiS fsa_tag fca_tag fca_a1 : V) :
    V ⊧/![c, d, nT, nF, offF, offR, a1, a2, phi0, phi1, phiS, fsa_tag, fca_tag, fca_a1]
      (stepRule8InnerD0 restrict).toForm ↔
      fsa_tag = 8 ∧ fca_tag = 8 ∧
      dagR c d offR a1 2 < nT ∧ fca_a1 < nF ∧
      phi1 = fca_a1 ∧
      dagR c d offR a1 0 = 1 ∧ dagR c d offR a1 1 = 0 ∧
      dagT c d (dagR c d offR a1 2) 0 = 0 ∧
      dagR c d offR a1 3 = 0 ∧ dagR c d offR a1 4 = phi1 ∧ dagR c d offR a1 5 = phi0 ∧
      dagR c d offR a2 0 = 1 ∧ dagR c d offR a2 1 = 1 ∧
      dagR c d offR a2 3 = 0 ∧ dagR c d offR a2 4 = phi1 ∧ dagR c d offR a2 5 = phiS ∧
      (if restrict then dagF c d offF fca_a1 5 ≤ 1 else True) := by
  cases restrict <;>
    simp [stepRule8InnerD0, SmallD0.conj, SmallD0.eval_letBeta6, SmallD0.eval_letBeta]

lemma bexBoundsLe_stepRule8InnerD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (restrict : Bool)
    (c d nT nF offF offR a1 a2 phi0 phi1 phiS fsa_tag fca_tag fca_a1 : V) (hcW : c ≤ W) :
    (stepRule8InnerD0 restrict).BexBoundsLe W
      ![c, d, nT, nF, offF, offR, a1, a2, phi0, phi1, phiS, fsa_tag, fca_tag, fca_a1] := by
  refine SmallD0.bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
    fun _ _ _ _ _ _ =>
      SmallD0.bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
        fun _ _ _ _ _ _ =>
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ => ?_
  cases restrict <;> simp [SmallD0.conj, SmallD0.le, SmallD0.BexBoundsLe]

/-- Full Rule 8 (Induction). Env: `![c, d, nT, nF, nR, offF, offR, form, a1, a2]`. -/
def stepRule8D0 (restrict : Bool) : SmallD0 10 :=
  SmallD0.conj
    [ .lt #8 #4, .lt #9 #4,
      SmallD0.withUnwrapImp #0 #1 #3 #5 #7 <| -- #0=phi0, #1=rhs, #2=c,#3=d,#4=nT,#5=nF,#6=nR,#7=offF,#8=offR,#9=form,#10=a1,#11=a2
        SmallD0.withUnwrapImp #2 #3 #5 #7 #1 <| -- #0=stepAll, #1=conclAll, #2=phi0, #3=rhs, #4=c,#5=d,#6=nT,#7=nF,#8=nR,#9=offF,#10=offR,#11=form,#12=a1,#13=a2
          SmallD0.conj
            [ .lt #0 #7, .lt #1 #7,
              SmallD0.letBeta #4 #5 (tAdd #9 (tMul (tNum 7) #0)) <| -- fsa_tag
                SmallD0.letBeta #5 #6 (tAdd (tAdd #10 (tMul (tNum 7) #1)) tOne) <| -- fsa_a1
                  SmallD0.letBeta #6 #7 (tAdd #11 (tMul (tNum 7) #3)) <| -- fca_tag
                    SmallD0.letBeta #7 #8 (tAdd (tAdd #12 (tMul (tNum 7) #4)) tOne) <| -- fca_a1
                      -- #0=fca_a1, #1=fca_tag, #2=fsa_a1, #3=fsa_tag,
                      -- #4=stepAll, #5=conclAll, #6=phi0, #7=rhs,
                      -- #8=c, #9=d, #10=nT, #11=nF, #12=nR, #13=offF, #14=offR, #15=form, #16=a1, #17=a2
                      SmallD0.withUnwrapImp #8 #9 #11 #13 #2 <|
                        -- #0=phi1, #1=phiS, #2=fca_a1, #3=fca_tag, #4=fsa_a1, #5=fsa_tag,
                        -- #6=stepAll, #7=conclAll, #8=phi0, #9=rhs,
                        -- #10=c, #11=d, #12=nT, #13=nF, #14=nR, #15=offF, #16=offR, #17=form, #18=a1, #19=a2
                        (stepRule8InnerD0 restrict).subst
                          ![#10, #11, #12, #13, #15, #16, #18, #19, #8, #0, #1, #5, #3, #2] ] ]

lemma noBall_stepRule8D0 (restrict : Bool) : (stepRule8D0 restrict).noBall = true := by
  simp [stepRule8D0, SmallD0.conj, SmallD0.noBall, noBall_stepRule8InnerD0]

lemma eval_stepRule8D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (restrict : Bool) (c d nT nF nR offF offR form a1 a2 : V) :
    V ⊧/![c, d, nT, nF, nR, offF, offR, form, a1, a2] (stepRule8D0 restrict).toForm ↔
      a1 < nR ∧ a2 < nR ∧
      ∃ phi0 rhs stepAll conclAll phi1 phiS,
        UnwrapImpV c d nF offF form phi0 rhs ∧
        UnwrapImpV c d nF offF rhs stepAll conclAll ∧
        stepAll < nF ∧ conclAll < nF ∧
        dagF c d offF stepAll 0 = 8 ∧ dagF c d offF conclAll 0 = 8 ∧
        UnwrapImpV c d nF offF (dagF c d offF stepAll 1) phi1 phiS ∧
        dagR c d offR a1 2 < nT ∧ dagF c d offF conclAll 1 < nF ∧
        phi1 = dagF c d offF conclAll 1 ∧
        dagR c d offR a1 0 = 1 ∧ dagR c d offR a1 1 = 0 ∧
        dagT c d (dagR c d offR a1 2) 0 = 0 ∧
        dagR c d offR a1 3 = 0 ∧ dagR c d offR a1 4 = phi1 ∧ dagR c d offR a1 5 = phi0 ∧
        dagR c d offR a2 0 = 1 ∧ dagR c d offR a2 1 = 1 ∧
        dagR c d offR a2 3 = 0 ∧ dagR c d offR a2 4 = phi1 ∧ dagR c d offR a2 5 = phiS ∧
        (if restrict then dagF c d offF (dagF c d offF conclAll 1) 5 ≤ 1 else True) := by
  simp only [stepRule8D0, SmallD0.conj, SmallD0.eval_and, SmallD0.eval_lt,
    SmallD0.eval_withUnwrapImp, SmallD0.eval_letBeta, SmallD0.eval_subst,
    tAdd_valb, tMul_valb, tNum_valb, tOne_valb, comp_vecCons, comp_vecEmpty, valb_bvar,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    eval_stepRule8InnerD0, dagF_zero]
  constructor
  · rintro ⟨ha1, ha2, phi0, rhs, h1, stepAll, conclAll, h2, hsa, hca, phi1, phiS, h3, h4⟩
    exact ⟨ha1, ha2, phi0, rhs, stepAll, conclAll, phi1, phiS, h1, h2, hsa, hca,
      h4.1, h4.2.1, h3, h4.2.2⟩
  · rintro ⟨ha1, ha2, phi0, rhs, stepAll, conclAll, phi1, phiS, h1, h2, hsa, hca,
      ht1, ht2, h3, h4⟩
    exact ⟨ha1, ha2, phi0, rhs, h1, stepAll, conclAll, h2, hsa, hca, phi1, phiS, h3,
      ht1, ht2, h4⟩

lemma bexBoundsLe_stepRule8D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (restrict : Bool) (c d nT nF nR offF offR form a1 a2 : V) (hcW : c ≤ W) :
    (stepRule8D0 restrict).BexBoundsLe W ![c, d, nT, nF, nR, offF, offR, form, a1, a2] :=
  ⟨trivial, trivial,
    SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa using hcW) fun _ _ =>
        ⟨trivial, trivial,
          SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
                SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
                  SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa using hcW) fun _ _ => by
                    simp only [SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty, valb_bvar,
                      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                    exact bexBoundsLe_stepRule8InnerD0 restrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcW⟩⟩

/-- Rule 9 (MP). Env: `![c, d, nF, offF, offS, i, form, a1, a2]`. -/
def stepRule9D0 : SmallD0 9 :=
  SmallD0.conj
    [ .lt #7 #5, .lt #8 #5,
      SmallD0.letBeta #0 #1 (tAdd #4 (tMul (tNum 6) #7)) <| -- s1_form
        SmallD0.letBeta #1 #2 (tAdd #5 (tMul (tNum 6) #9)) <| -- s2_form
          -- #0=s2_form, #1=s1_form, #2=c,#3=d,#4=nF,#5=offF,#6=offS,#7=i,#8=form,#9=a1,#10=a2
          SmallD0.withUnwrapImp #2 #3 #4 #5 #1 <|
            -- #0=p, #1=q, #2=s2_form, #3=s1_form, ..., #10=form
            .and (.eq #0 #2) (.eq #1 #10) ]

lemma noBall_stepRule9D0 : stepRule9D0.noBall = true := rfl

lemma eval_stepRule9D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF offF offS i form a1 a2 : V) :
    V ⊧/![c, d, nF, offF, offS, i, form, a1, a2] stepRule9D0.toForm ↔
      a1 < i ∧ a2 < i ∧
      ∃ p q, UnwrapImpV c d nF offF (dagS c d offS a1 0) p q ∧
        p = dagS c d offS a2 0 ∧ q = form := by
  simp [stepRule9D0, SmallD0.conj, SmallD0.eval_letBeta, SmallD0.eval_withUnwrapImp]

lemma bexBoundsLe_stepRule9D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF offF offS i form a1 a2 : V) (hcW : c ≤ W) :
    stepRule9D0.BexBoundsLe W ![c, d, nF, offF, offS, i, form, a1, a2] :=
  ⟨trivial, trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_withUnwrapImp _ _ _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          ⟨trivial, trivial⟩⟩

/-- Rule 10 (Gen). Env: `![c, d, nR, offF, offR, offS, i, form, a1, a2]`. -/
def stepRule10D0 : SmallD0 10 :=
  SmallD0.conj
    [ .lt #8 #6, .lt #9 #2,
      SmallD0.letBeta #0 #1 (tAdd #3 (tMul (tNum 7) #7)) <| -- sf_tag
        SmallD0.letBeta #1 #2 (tAdd (tAdd #4 (tMul (tNum 7) #8)) tOne) <| -- sf_a1
          SmallD0.letBeta #2 #3 (tAdd #7 (tMul (tNum 6) #10)) <| -- s1_form
            SmallD0.letBeta6 #3 #4 (tAdd #7 (tMul (tNum 8) #12)) <| -- rw
              -- #0..#5=rw, #6=s1_form, #7=sf_a1, #8=sf_tag
              SmallD0.conj
                [ .eq #8 (tNum 8), .eq #0 (tNum 1), .eq #1 (tNum 2), .eq #3 (tNum 0),
                  .eq #4 #6, .eq #5 #7 ] ]

lemma noBall_stepRule10D0 : stepRule10D0.noBall = true := rfl

lemma eval_stepRule10D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nR offF offR offS i form a1 a2 : V) :
    V ⊧/![c, d, nR, offF, offR, offS, i, form, a1, a2] stepRule10D0.toForm ↔
      a1 < i ∧ a2 < nR ∧ dagF c d offF form 0 = 8 ∧
      dagR c d offR a2 0 = 1 ∧ dagR c d offR a2 1 = 2 ∧ dagR c d offR a2 3 = 0 ∧
      dagR c d offR a2 4 = dagS c d offS a1 0 ∧ dagR c d offR a2 5 = dagF c d offF form 1 := by
  simp [stepRule10D0, SmallD0.conj, SmallD0.eval_letBeta, SmallD0.eval_letBeta6]

lemma bexBoundsLe_stepRule10D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nR offF offR offS i form a1 a2 : V) (hcW : c ≤ W) :
    stepRule10D0.BexBoundsLe W ![c, d, nR, offF, offR, offS, i, form, a1, a2] :=
  ⟨trivial, trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          SmallD0.bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW)
            fun _ _ _ _ _ _ => by simp [SmallD0.conj, SmallD0.BexBoundsLe]⟩

/-- Inner Horner check for Rule 11 (`ParseMP`).
Env: `![c, d, nP, offH, offD, offPow, a3, a4, pL_end, pA_end]`. -/
def stepRule11HornerD0 : SmallD0 10 :=
  SmallD0.letBeta #0 #1 (tAdd #3 (tAdd #6 tOne)) <| -- H[a3+1]
    SmallD0.letBeta #1 #2 (tAdd #4 #9) <| -- H[pL_end]
      SmallD0.letBeta #2 #3 (tAdd #6 #9) <| -- DH[a4]
        SmallD0.letBeta #3 #4 (tAdd #7 #12) <| -- DH[pA_end]
          -- #0=DH[pA_end], #1=DH[a4], #2=H[pL_end], #3=H[a3+1],
          -- #4=c, #5=d, #6=nP, #7=offH, #8=offD, #9=offPow, #10=a3, #11=a4, #12=pL_end, #13=pA_end
          .bex (tAdd #6 tOne) <| -- #0 = len
            SmallD0.conj
              [ .eq (tAdd (tAdd #11 tOne) #0) #13,
                .eq (tAdd #12 #0) #14,
                SmallD0.letBeta #5 #6 (tAdd #10 #0) <| -- #0=P32[len], #1=len, #2=DH[pA_end], #3=DH[a4], #4=H[pL_end], #5=H[a3+1]
                  .eq (tAdd #5 (tMul #0 #2)) (tAdd #3 (tMul #0 #4)) ]

lemma noBall_stepRule11HornerD0 : stepRule11HornerD0.noBall = true := rfl

lemma eval_stepRule11HornerD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nP offH offD offPow a3 a4 pL_end pA_end : V) :
    V ⊧/![c, d, nP, offH, offD, offPow, a3, a4, pL_end, pA_end] stepRule11HornerD0.toForm ↔
      ∃ len < nP + 1,
        (a3 + 1) + len = pL_end ∧ a4 + len = pA_end ∧
        dagH c d offH (a3 + 1) + dagP32 c d offPow len * dagDH c d offD pA_end =
          dagDH c d offD a4 + dagP32 c d offPow len * dagH c d offH pL_end := by
  simp [stepRule11HornerD0, SmallD0.conj, SmallD0.eval_letBeta]

lemma bexBoundsLe_stepRule11HornerD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nP offH offD offPow a3 a4 pL_end pA_end : V)
    (hcW : c ≤ W) (hnPW : nP ≤ W) :
    stepRule11HornerD0.BexBoundsLe W ![c, d, nP, offH, offD, offPow, a3, a4, pL_end, pA_end] := by
  refine SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
          ⟨by simpa [Semiterm.valb] using add_le_add hnPW (le_refl 1), fun len _ =>
            ⟨trivial, trivial,
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                trivial⟩⟩

/-- Full Rule 11 (`ParseMP`).
Env: `![c, d, nP, offS, offP, offH, offD, offPow, i, form, a1, a2, a3, a4]`. -/
def stepRule11D0 : SmallD0 14 :=
  SmallD0.conj
    [ .lt #10 #8, .lt #11 #8, .lt #12 #2, .lt #13 #2, .lt (tAdd #12 tOne) #2,
      SmallD0.letBeta #0 #1 (tAdd #3 (tMul (tNum 6) #10)) <| -- s1_form
        SmallD0.letBeta #1 #2 (tAdd #4 (tMul (tNum 6) #12)) <| -- s2_form
          SmallD0.letBeta4 #2 #3 (tAdd #6 (tMul (tNum 4) #14)) <| -- pImp (#0..#3)
            SmallD0.letBeta4 #6 #7 (tAdd #10 (tMul (tNum 4) #19)) <| -- pAnt (#0..#3)
              -- #0..#3=pAnt, #4..#7=pImp, #8=s2_form, #9=s1_form,
              -- #10=c, #11=d, #12=nP, #13=offS, #14=offP, #15=offH, #16=offD, #17=offPow,
              -- #18=i, #19=form, #20=a1, #21=a2, #22=a3, #23=a4
              SmallD0.letBeta #10 #11 (tAdd (tAdd #14 (tMul (tNum 4) (tAdd #22 tOne))) tOne) <| -- pL_end
                SmallD0.letBeta #11 #12 (tAdd (tAdd #15 (tMul (tNum 4) #0)) (tNum 2)) <| -- pR_node
                  -- #0=pR_node, #1=pL_end, #2..#5=pAnt, #6..#9=pImp, #10=s2_form, #11=s1_form,
                  -- #12=c, #13=d, #14=nP, #15=offS, #16=offP, #17=offH, #18=offD, #19=offPow,
                  -- #20=i, #21=form, #22=a1, #23=a2, #24=a3, #25=a4
                  SmallD0.conj
                    [ .eq #9 (tNum 1), .eq #8 #11, .eq #6 (tNum 14),
                      .eq #5 (tNum 1), .eq #4 #10,
                      .lt #1 #14, .eq #0 #21,
                      stepRule11HornerD0.subst ![#12, #13, #14, #17, #18, #19, #24, #25, #1, #3] ] ]

lemma noBall_stepRule11D0 : stepRule11D0.noBall = true := by
  simp [stepRule11D0, SmallD0.conj, SmallD0.noBall, noBall_stepRule11HornerD0]

lemma eval_stepRule11D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nP offS offP offH offD offPow i form a1 a2 a3 a4 : V) :
    V ⊧/![c, d, nP, offS, offP, offH, offD, offPow, i, form, a1, a2, a3, a4] stepRule11D0.toForm ↔
      a1 < i ∧ a2 < i ∧ a3 < nP ∧ a4 < nP ∧ a3 + 1 < nP ∧
      dagP c d offP a3 3 = 1 ∧ dagP c d offP a3 2 = dagS c d offS a1 0 ∧
      dagP c d offP a3 0 = 14 ∧
      dagP c d offP a4 3 = 1 ∧ dagP c d offP a4 2 = dagS c d offS a2 0 ∧
      let pL_end := dagP c d offP (a3 + 1) 1
      let pA_end := dagP c d offP a4 1
      pL_end < nP ∧ dagP c d offP pL_end 2 = form ∧
      ∃ len < nP + 1,
        (a3 + 1) + len = pL_end ∧ a4 + len = pA_end ∧
        dagH c d offH (a3 + 1) + dagP32 c d offPow len * dagDH c d offD pA_end =
          dagDH c d offD a4 + dagP32 c d offPow len * dagH c d offH pL_end := by
  simp [stepRule11D0, SmallD0.conj, SmallD0.eval_letBeta, SmallD0.eval_letBeta4,
    SmallD0.eval_subst, eval_stepRule11HornerD0]

lemma bexBoundsLe_stepRule11D0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nP offS offP offH offD offPow i form a1 a2 a3 a4 : V)
    (hcW : c ≤ W) (hnPW : nP ≤ W) :
    stepRule11D0.BexBoundsLe W ![c, d, nP, offS, offP, offH, offD, offPow, i, form, a1, a2, a3, a4] := by
  refine ⟨trivial, trivial, trivial, trivial, trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa using hcW) fun _ _ _ _ =>
          SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa using hcW) fun _ _ _ _ =>
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ =>
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => ?_⟩
  simp only [SmallD0.conj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst, comp_vecCons,
    comp_vecEmpty, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    bexBoundsLe_stepRule11HornerD0 _ _ _ _ _ _ _ _ _ _ hcW hnPW⟩

/-- Full step validity (`StepRecOkV`).
Env: `![c, d, nT, nF, nR, nP, offF, offR, offS, offP, offH, offD, offPow, i]`. -/
def stepRecOkD0 (restrict : Bool) : SmallD0 14 :=
  SmallD0.letBeta6 #0 #1 (tAdd #8 (tMul (tNum 6) #13)) <|
    -- #0=form, #1=rule, #2=a1, #3=a2, #4=a3, #5=a4,
    -- #6=c, #7=d, #8=nT, #9=nF, #10=nR, #11=nP, #12=offF, #13=offR, #14=offS, #15=offP, #16=offH, #17=offD, #18=offPow, #19=i
    SmallD0.letBeta #6 #7 (tAdd #12 (tMul (tNum 7) #0)) <| -- sf_tag
      SmallD0.letBeta #7 #8 (tAdd (tAdd #13 (tMul (tNum 7) #1)) (tNum 3)) <| -- sf_bv
        -- #0=sf_bv, #1=sf_tag, #2=form, #3=rule, #4=a1, #5=a2, #6=a3, #7=a4,
        -- #8=c, #9=d, #10=nT, #11=nF, #12=nR, #13=nP, #14=offF, #15=offR, #16=offS, #17=offP, #18=offH, #19=offD, #20=offPow, #21=i
        SmallD0.conj
          [ .lt #2 #11, .eq #0 (tNum 0),
            .or (.eq #3 (tNum 11)) (.and (.eq #6 (tNum 0)) (.eq #7 (tNum 0))),
            SmallD0.disj
              [ SmallD0.conj [.eq #3 (tNum 0), .eq #4 (tNum 0), .eq #5 (tNum 0), .eq #1 (tNum 0)],
                SmallD0.conj [.eq #3 (tNum 1), .eq #4 (tNum 0), .eq #5 (tNum 0),
                  stepRule1D0.subst ![#8, #9, #11, #14, #2]],
                SmallD0.conj [.eq #3 (tNum 2), .eq #4 (tNum 0), .eq #5 (tNum 0),
                  stepRule2D0.subst ![#8, #9, #11, #14, #2]],
                SmallD0.conj [.eq #3 (tNum 3), .eq #4 (tNum 0), .eq #5 (tNum 0),
                  stepRule3D0.subst ![#8, #9, #11, #14, #2]],
                SmallD0.conj [.eq #3 (tNum 4), .eq #5 (tNum 0),
                  stepRule4D0.subst ![#8, #9, #11, #12, #14, #15, #2, #4]],
                SmallD0.conj [.eq #3 (tNum 5), .eq #4 (tNum 0), .eq #5 (tNum 0),
                  stepRule5D0.subst ![#8, #9, #11, #14, #2]],
                SmallD0.conj [.eq #3 (tNum 6), .eq #5 (tNum 0),
                  stepRule6D0.subst ![#8, #9, #11, #12, #14, #15, #2, #4]],
                .and (.eq #3 (tNum 7))
                  (stepRule7D0.subst ![#8, #9, #13, #17, #18, #20, #2, #4, #5]),
                .and (.eq #3 (tNum 8))
                  ((stepRule8D0 restrict).subst ![#8, #9, #10, #11, #12, #14, #15, #2, #4, #5]),
                .and (.eq #3 (tNum 9))
                  (stepRule9D0.subst ![#8, #9, #11, #14, #16, #21, #2, #4, #5]),
                .and (.eq #3 (tNum 10))
                  (stepRule10D0.subst ![#8, #9, #12, #14, #15, #16, #21, #2, #4, #5]),
                .and (.eq #3 (tNum 11))
                  (stepRule11D0.subst ![#8, #9, #13, #16, #17, #18, #19, #20, #21, #2, #4, #5, #6, #7]) ] ]

lemma noBall_stepRecOkD0 (restrict : Bool) : (stepRecOkD0 restrict).noBall = true := by
  simp [stepRecOkD0, SmallD0.conj, SmallD0.disj, SmallD0.noBall,
    noBall_stepRule1D0, noBall_stepRule2D0, noBall_stepRule3D0, noBall_stepRule4D0,
    noBall_stepRule5D0, noBall_stepRule6D0, noBall_stepRule7D0, noBall_stepRule8D0,
    noBall_stepRule9D0, noBall_stepRule10D0, noBall_stepRule11D0]

lemma eval_stepRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (restrict : Bool) (c d nT nF nR nP offF offR offS offP offH offD offPow i : V) :
    V ⊧/![c, d, nT, nF, nR, nP, offF, offR, offS, offP, offH, offD, offPow, i]
      (stepRecOkD0 restrict).toForm ↔
      StepRecOkV restrict c d nT nF nR nP offF offR offS offP offH offD offPow i := by
  simp [stepRecOkD0, SmallD0.eval_letBeta6, SmallD0.eval_letBeta, SmallD0.conj, SmallD0.disj,
    SmallD0.eval_subst, eval_stepRule1D0, eval_stepRule2D0, eval_stepRule3D0, eval_stepRule4D0,
    eval_stepRule5D0, eval_stepRule6D0, eval_stepRule7D0, eval_stepRule8D0,
    eval_stepRule9D0, eval_stepRule10D0, eval_stepRule11D0, StepRecOkV]

lemma bexBoundsLe_stepRecOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (restrict : Bool) (c d nT nF nR nP offF offR offS offP offH offD offPow i : V)
    (hcW : c ≤ W) (hnPW : nP ≤ W) :
    (stepRecOkD0 restrict).BexBoundsLe W
      ![c, d, nT, nF, nR, nP, offF, offR, offS, offP, offH, offD, offPow, i] := by
  refine SmallD0.bexBoundsLe_letBeta6 _ _ _ _ _ (by simpa using hcW)
    fun u0 u1 u2 u3 u4 u5 =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun sft _ =>
        SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun sfbv _ => ?_
  simp only [SmallD0.conj, SmallD0.disj, SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst,
    comp_vecCons, comp_vecEmpty, valb_bvar, Matrix.cons_val]
  exact ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, trivial⟩,
    ⟨trivial, trivial, trivial, bexBoundsLe_stepRule1D0 _ _ _ _ _ hcW⟩,
    ⟨trivial, trivial, trivial, bexBoundsLe_stepRule2D0 _ _ _ _ _ hcW⟩,
    ⟨trivial, trivial, trivial, bexBoundsLe_stepRule3D0 _ _ _ _ _ hcW⟩,
    ⟨trivial, trivial, bexBoundsLe_stepRule4D0 _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, trivial, trivial, bexBoundsLe_stepRule5D0 _ _ _ _ _ hcW⟩,
    ⟨trivial, trivial, bexBoundsLe_stepRule6D0 _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, bexBoundsLe_stepRule7D0 _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, bexBoundsLe_stepRule8D0 restrict _ _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, bexBoundsLe_stepRule9D0 _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, bexBoundsLe_stepRule10D0 _ _ _ _ _ _ _ _ _ _ hcW⟩,
    ⟨trivial, bexBoundsLe_stepRule11D0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcW hnPW⟩⟩

end StepBuilders

/-! #### 4.6 Conclusion Check and Full `validDAGBodyAST` / `boxPASemi` / `boxISigma1Semi` -/

section Assembly

/-- Final conclusion check (`ConclOkV`, including EFQ clause).
Env: `![c, d, nF, nS, nP, offF, offS, offP, offH, offPow, conclP, x]`. -/
def conclOkD0 : SmallD0 12 :=
  .bex #3 <| -- #0 = lastIdx
    -- #0=lastIdx, #1=c, #2=d, #3=nF, #4=nS, #5=nP, #6=offF, #7=offS, #8=offP, #9=offH, #10=offPow, #11=conclP, #12=x
    .and (.eq (tAdd #0 tOne) #4) <|
      SmallD0.letBeta #1 #2 (tAdd #7 (tMul (tNum 6) #0)) <| -- lastForm
        SmallD0.letBeta #2 #3 (tAdd #7 (tMul (tNum 7) #0)) <| -- sfLast_tag
          SmallD0.letBeta4 #3 #4 (tAdd #10 (tMul (tNum 4) #13)) <| -- pRoot (#0..#3)
            -- #0=pRoot_tok, #1=pRoot_end, #2=pRoot_node, #3=pRoot_isForm,
            -- #4=sfLast_tag, #5=lastForm, #6=lastIdx,
            -- #7=c, #8=d, #9=nF, #10=nS, #11=nP, #12=offF, #13=offS, #14=offP, #15=offH, #16=offPow, #17=conclP, #18=x
            .or (.and (.lt #5 #9) (.eq #4 (tNum 1))) <|
              SmallD0.conj
                [ .eq #3 (tNum 1), .eq #2 #5,
                  SmallD0.letBeta #7 #8 (tAdd #15 #17) <| -- H[conclP]
                    SmallD0.letBeta #8 #9 (tAdd #16 #2) <| -- H[pRoot_end]
                      -- #0=H[pRoot_end], #1=H[conclP], #2=pRoot_tok, #3=pRoot_end, ...,
                      -- #9=c, #10=d, #11=nF, #12=nS, #13=nP, #14=offF, #15=offS, #16=offP, #17=offH, #18=offPow, #19=conclP, #20=x
                      .bex (tAdd #13 tOne) <| -- #0 = len
                        .and (.eq (tAdd #20 #0) #4) <|
                          SmallD0.letBeta #10 #11 (tAdd #19 #0) <| -- #0 = P32[len], #1 = len, #2 = H[pRoot_end], #3 = H[conclP], ..., #22 = x
                            .eq #3 (tAdd #22 (tMul #0 #2)) ]

lemma noBall_conclOkD0 : conclOkD0.noBall = true := rfl

lemma eval_conclOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (c d nF nS nP offF offS offP offH offPow conclP x : V) :
    V ⊧/![c, d, nF, nS, nP, offF, offS, offP, offH, offPow, conclP, x] conclOkD0.toForm ↔
      ConclOkV c d nF nS nP offF offS offP offH offPow conclP x := by
  simp [conclOkD0, SmallD0.conj, SmallD0.eval_letBeta, SmallD0.eval_letBeta4, ConclOkV]

lemma bexBoundsLe_conclOkD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {W : V} (c d nF nS nP offF offS offP offH offPow conclP x : V)
    (hcW : c ≤ W) (hnSW : nS ≤ W) (hnPW : nP ≤ W) :
    conclOkD0.BexBoundsLe W ![c, d, nF, nS, nP, offF, offS, offP, offH, offPow, conclP, x] := by
  refine ⟨le_trans hnSW le_self_add, fun lastIdx _ => ⟨trivial,
    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
      SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
        SmallD0.bexBoundsLe_letBeta4 _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ _ _ =>
          ⟨⟨trivial, trivial⟩, trivial, trivial,
            SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
              SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                ⟨by simpa [Semiterm.valb] using add_le_add hnPW (le_refl 1), fun len _ =>
                  ⟨trivial,
                    SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa [Semiterm.valb] using hcW) fun _ _ =>
                      trivial⟩⟩⟩⟩⟩

/-- Inner body of `validDAGBodyAST` after all counts and offsets have been bound.
Env (17 vars):
`![offPow, offD, offH, offP, offS, offR, offF, conclP, nP, nS, nR, nF, nT, c, d, a, x]`. -/
def validDAGBodyInner (restrict : Bool) : SmallD0 17 :=
  SmallD0.conj
    [ .lt (tNum 0) #9, -- 0 < nS
      -- Boundary checks: C[0] = 0, C[nT] + nF + nR + nS + nP ≤ a, H[nP] = 0, DH[nP] = 0, P32[0] = 1
      SmallD0.letBeta #13 #14 (tMul (tNum 5) #12) (.eq #0 (tNum 0)),
      SmallD0.letBeta #13 #14 (tAdd (tMul (tNum 5) #12) #12)
        (SmallD0.le (tAdd (tAdd (tAdd (tAdd #0 #12) #11) #10) #9) #16),
      SmallD0.letBeta #13 #14 (tAdd #2 #8) (.eq #0 (tNum 0)),
      SmallD0.letBeta #13 #14 (tAdd #1 #8) (.eq #0 (tNum 0)),
      SmallD0.letBeta #13 #14 #0 (.eq #0 (tNum 1)),
      -- 5 non-nested small-universal loops (bounds: nT, nF, nR, nP, nS ≤ a)
      .ballSmall #12 (.and (termRecOkD0.subst ![#14, #15, #0])
                           (termCostStepD0.subst ![#14, #15, #13, #0])),
      .ballSmall #11 (SmallD0.conj
        [ formStructOkD0.subst ![#14, #15, #13, #12, #7, #0],
          formNegOkD0.subst ![#14, #15, #12, #7, #0],
          if restrict then formRankBoundD0.subst ![#14, #15, #7, #0] else .verum ]),
      .ballSmall #10 (rwRecOkD0.subst ![#14, #15, #13, #12, #7, #6, #0]),
      .ballSmall #8 (.and (parseRecOkD0.subst ![#14, #15, #13, #12, #9, #7, #4, #0])
                          (hornerOkD0.subst ![#14, #15, #4, #3, #2, #1, #0])),
      .ballSmall #9 ((stepRecOkD0 restrict).subst
        ![#14, #15, #13, #12, #11, #9, #7, #6, #5, #4, #3, #2, #1, #0]),
      conclOkD0.subst ![#13, #14, #11, #9, #8, #6, #4, #3, #2, #0, #7, #16] ]

lemma noNestedBall_validDAGBodyInner (restrict : Bool) :
    (validDAGBodyInner restrict).noNestedBall = true := by
  cases restrict <;>
    simp [validDAGBodyInner, SmallD0.conj, SmallD0.le, SmallD0.noNestedBall, SmallD0.noBall,
      noBall_termRecOkD0, noBall_termCostStepD0, noBall_formStructOkD0, noBall_formNegOkD0,
      noBall_formRankBoundD0, noBall_rwRecOkD0, noBall_parseRecOkD0, noBall_hornerOkD0,
      noBall_stepRecOkD0, SmallD0.noNestedBall_of_noBall _ noBall_conclOkD0]

/-- Top-level `SmallD0` AST for the internalized `Δ₀` DAG proof verifier (`![c, d, a, x]`). -/
def validDAGBodyAST (restrict : Bool) : SmallD0 4 :=
  -- Env: #0=c, #1=d, #2=a, #3=x
  .bex (tAdd #2 tOne) <| -- #0=nT, #1=c, #2=d, #3=a, #4=x
    .bex (tAdd #3 tOne) <| -- #0=nF, #1=nT, #2=c, #3=d, #4=a, #5=x
      .bex (tAdd #4 tOne) <| -- #0=nR, #1=nF, #2=nT, #3=c, #4=d, #5=a, #6=x
        .bex (tAdd #5 tOne) <| -- #0=nS, #1=nR, #2=nF, #3=nT, #4=c, #5=d, #6=a, #7=x
          .bex (tAdd #6 tOne) <| -- #0=nP, #1=nS, #2=nR, #3=nF, #4=nT, #5=c, #6=d, #7=a, #8=x
            .bex #0 <| -- #0=conclP, #1=nP, #2=nS, #3=nR, #4=nF, #5=nT, #6=c, #7=d, #8=a, #9=x
              -- Bind offsets once via `letEq` so every inner reference is a single variable!
              SmallD0.letEq (tAdd (tMul (tNum 6) #8) (tNum 2)) (tAdd (tMul (tNum 6) #5) tOne) <|
                -- #0=offF, ..., #5=nF, #6=nT, #7=c, #8=d, #9=a, #10=x
                SmallD0.letEq (tAdd (tMul (tNum 13) #9) (tNum 2)) (tAdd #0 (tMul (tNum 7) #5)) <|
                  -- #0=offR, #1=offF, ..., #5=nR, #6=nF, #7=nT, #8=c, #9=d, #10=a, #11=x
                  SmallD0.letEq (tAdd (tMul (tNum 21) #10) (tNum 2)) (tAdd #0 (tMul (tNum 8) #5)) <|
                    -- #0=offS, #1=offR, #2=offF, ..., #5=nS, ..., #11=a
                    SmallD0.letEq (tAdd (tMul (tNum 27) #11) (tNum 2)) (tAdd #0 (tMul (tNum 6) #5)) <|
                      -- #0=offP, #1=offS, #2=offR, #3=offF, #4=conclP, #5=nP, ..., #12=a
                      SmallD0.letEq (tAdd (tMul (tNum 31) #12) (tNum 2)) (tAdd #0 (tMul (tNum 4) #5)) <|
                        -- #0=offH, ..., #6=nP, ..., #13=a
                        SmallD0.letEq (tAdd (tMul (tNum 32) #13) (tNum 3)) (tAdd (tAdd #0 #6) tOne) <|
                          -- #0=offD, #1=offH, ..., #7=nP, ..., #14=a
                          SmallD0.letEq (tAdd (tMul (tNum 33) #14) (tNum 4)) (tAdd (tAdd #0 #7) tOne)
                            (validDAGBodyInner restrict)

theorem validDAGBodyAST_noNestedBall (restrict : Bool) :
    (validDAGBodyAST restrict).noNestedBall = true := by
  simp [validDAGBodyAST, SmallD0.letEq, SmallD0.noNestedBall, noNestedBall_validDAGBodyInner]

/-- Internalized `Δ₀` DAG proof verifier semisentence `validDAGBody restrict c d a x`. -/
def validDAGBody (restrict : Bool) : ArithmeticSemisentence 4 :=
  (validDAGBodyAST restrict).toForm

lemma validDAGBody_eq_toForm (restrict : Bool) :
    validDAGBody restrict = (validDAGBodyAST restrict).toForm := rfl

theorem isDelta0_validDAGBody (restrict : Bool) : isDelta0 (validDAGBody restrict) = true :=
  SmallD0.isDelta0_toForm (validDAGBodyAST restrict)

/-- Core `Σ₁` resource-bounded provability semisentence `∃ d c, validDAGBody restrict c d a x`. -/
def boxCoreSemi (restrict : Bool) : ArithmeticSemisentence 2 :=
  ∃¹ (∃¹ (validDAGBody restrict))

lemma boxCoreSemi_def (restrict : Bool) :
    boxCoreSemi restrict = ∃¹ (∃¹ (validDAGBody restrict)) := rfl

/-- Single-occurrence wrapped `Σ₁` resource-bounded provability semisentence for `𝗣𝗔`. -/
def boxPASemi : ArithmeticSemisentence 2 := wrapParams2 (boxCoreSemi false)

lemma boxPASemi_def : boxPASemi = wrapParams2 (boxCoreSemi false) := rfl

/-- Single-occurrence wrapped `Σ₁` resource-bounded provability semisentence for `𝗜𝚺₁`. -/
def boxISigma1Semi : ArithmeticSemisentence 2 := wrapParams2 (boxCoreSemi true)

lemma boxISigma1Semi_def : boxISigma1Semi = wrapParams2 (boxCoreSemi true) := rfl

/-- Concrete sentence asserting `𝗣𝗔` proves `σ` within DAG proof length `≤ k`. -/
def boxPA (k : ℕ) (σ : ArithmeticSentence) : ArithmeticSentence :=
  Semiformula.subst boxPASemi ![bnum k, bnum (sentCode σ)]

/-- Concrete sentence asserting `𝗜𝚺₁` proves `σ` within DAG proof length `≤ k`. -/
def boxISigma1 (k : ℕ) (σ : ArithmeticSentence) : ArithmeticSentence :=
  Semiformula.subst boxISigma1Semi ![bnum k, bnum (sentCode σ)]

theorem bpRanks_boxCoreSemi (restrict : Bool) :
    sigRank (boxCoreSemi restrict) ≤ 1 ∧ piRank (boxCoreSemi restrict) ≤ 2 := by
  have h0 : bpRanks (validDAGBody restrict) = (0, 0) :=
    (bpRanks_zero_iff_isDelta0 _).mpr (isDelta0_validDAGBody restrict)
  simp only [boxCoreSemi, sigRank, piRank]
  dsimp only [bpRanks]
  simp only [h0]
  split_ifs <;> omega

theorem bpRanks_boxPASemi : sigRank boxPASemi ≤ 1 ∧ piRank boxPASemi ≤ 2 :=
  bpRanks_wrapParams2 (bpRanks_boxCoreSemi false)

theorem bpRanks_boxISigma1Semi : sigRank boxISigma1Semi ≤ 1 ∧ piRank boxISigma1Semi ≤ 2 :=
  bpRanks_wrapParams2 (bpRanks_boxCoreSemi true)

theorem bpRank_boxPA (k : ℕ) (σ : ArithmeticSentence) : bpRank (boxPA k σ) ≤ 2 := by
  have h := bpRanks_boxPASemi
  simp only [boxPA, bpRank, sigRank, piRank, Semiformula.subst, Rewriting.subst, bpRanks_rew] at h ⊢
  omega

theorem bpRank_boxISigma1 (k : ℕ) (σ : ArithmeticSentence) : bpRank (boxISigma1 k σ) ≤ 2 := by
  have h := bpRanks_boxISigma1Semi
  simp only [boxISigma1, bpRank, sigRank, piRank, Semiformula.subst, Rewriting.subst, bpRanks_rew] at h ⊢
  omega

theorem sentTokLen_boxPA_le :
    ∃ c d, ∀ k σ, sentTokLen (boxPA k σ) ≤ c + d * (Nat.log2 k + sentTokLen σ) :=
  sentTokLen_subst_wrapParams2_bnum (boxCoreSemi false)

theorem sentTokLen_boxISigma1_le :
    ∃ c d, ∀ k σ, sentTokLen (boxISigma1 k σ) ≤ c + d * (Nat.log2 k + sentTokLen σ) :=
  sentTokLen_subst_wrapParams2_bnum (boxCoreSemi true)

/-! #### 4.7 Semantic Evaluation & Bounded-Witness Theorems -/

section SemanticEval

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma offset_bounds {a nT nF nR nS nP : V}
    (hT : nT ≤ a) (hF : nF ≤ a) (hR : nR ≤ a) (hS : nS ≤ a) (hP : nP ≤ a) :
    dagOffF nT < 6 * a + 2 ∧
    dagOffR nT nF < 13 * a + 2 ∧
    dagOffS nT nF nR < 21 * a + 2 ∧
    dagOffP nT nF nR nS < 27 * a + 2 ∧
    dagOffH nT nF nR nS nP < 31 * a + 2 ∧
    dagOffD nT nF nR nS nP < 32 * a + 3 ∧
    dagOffPow nT nF nR nS nP < 33 * a + 4 := by
  have h1 : 6 * nT ≤ 6 * a := mul_le_mul_left hT
  have h2 : 7 * nF ≤ 7 * a := mul_le_mul_left hF
  have h3 : 8 * nR ≤ 8 * a := mul_le_mul_left hR
  have h4 : 6 * nS ≤ 6 * a := mul_le_mul_left hS
  have h5 : 4 * nP ≤ 4 * a := mul_le_mul_left hP
  have hF_le : dagOffF nT ≤ 6 * a + 1 := add_le_add h1 (le_refl 1)
  have hR_le : dagOffR nT nF ≤ 13 * a + 1 := by
    calc dagOffF nT + 7 * nF ≤ (6 * a + 1) + 7 * a := add_le_add hF_le h2
      _ = 13 * a + 1 := by ring
  have hS_le : dagOffS nT nF nR ≤ 21 * a + 1 := by
    calc dagOffR nT nF + 8 * nR ≤ (13 * a + 1) + 8 * a := add_le_add hR_le h3
      _ = 21 * a + 1 := by ring
  have hP_le : dagOffP nT nF nR nS ≤ 27 * a + 1 := by
    calc dagOffS nT nF nR + 6 * nS ≤ (21 * a + 1) + 6 * a := add_le_add hS_le h4
      _ = 27 * a + 1 := by ring
  have hH_le : dagOffH nT nF nR nS nP ≤ 31 * a + 1 := by
    calc dagOffP nT nF nR nS + 4 * nP ≤ (27 * a + 1) + 4 * a := add_le_add hP_le h5
      _ = 31 * a + 1 := by ring
  have hD_le : dagOffD nT nF nR nS nP ≤ 32 * a + 2 := by
    calc dagOffH nT nF nR nS nP + nP + 1 ≤ (31 * a + 1) + a + 1 :=
          add_le_add (add_le_add hH_le hP) (le_refl 1)
      _ = 32 * a + 2 := by ring
  have hPow_le : dagOffPow nT nF nR nS nP ≤ 33 * a + 3 := by
    calc dagOffD nT nF nR nS nP + nP + 1 ≤ (32 * a + 2) + a + 1 :=
          add_le_add (add_le_add hD_le hP) (le_refl 1)
      _ = 33 * a + 3 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact lt_of_le_of_lt (by assumption) (by
      have hsucc : ∀ z : V, z < z + 1 := lt_add_one
      first
      | exact (by rw [show (6 * a + 2 : V) = (6 * a + 1) + 1 by ring]; exact hsucc _)
      | exact (by rw [show (13 * a + 2 : V) = (13 * a + 1) + 1 by ring]; exact hsucc _)
      | exact (by rw [show (21 * a + 2 : V) = (21 * a + 1) + 1 by ring]; exact hsucc _)
      | exact (by rw [show (27 * a + 2 : V) = (27 * a + 1) + 1 by ring]; exact hsucc _)
      | exact (by rw [show (31 * a + 2 : V) = (31 * a + 1) + 1 by ring]; exact hsucc _)
      | exact (by rw [show (32 * a + 3 : V) = (32 * a + 2) + 1 by ring]; exact hsucc _)
      | exact (by rw [show (33 * a + 4 : V) = (33 * a + 3) + 1 by ring]; exact hsucc _))

private lemma eval_validDAGBodyInner (restrict : Bool) (c d a x nT nF nR nS nP conclP : V)
    (hT : nT ≤ a) (hF : nF ≤ a) (hR : nR ≤ a) (hS : nS ≤ a) (hP : nP ≤ a) (hcP : conclP < nP) :
    V ⊧/![dagOffPow nT nF nR nS nP, dagOffD nT nF nR nS nP, dagOffH nT nF nR nS nP,
          dagOffP nT nF nR nS, dagOffS nT nF nR, dagOffR nT nF, dagOffF nT,
          conclP, nP, nS, nR, nF, nT, c, d, a, x] (validDAGBodyInner restrict).toForm ↔
      ValidDAGVAt restrict c d a x nT nF nR nS nP conclP := by
  cases restrict <;>
    simp [validDAGBodyInner, SmallD0.conj, SmallD0.eval_letBeta, SmallD0.eval_subst,
      eval_termRecOkD0, eval_termCostStepD0, eval_formStructOkD0, eval_formNegOkD0,
      eval_formRankBoundD0, eval_rwRecOkD0, eval_parseRecOkD0, eval_hornerOkD0,
      eval_stepRecOkD0, eval_conclOkD0, ValidDAGVAt, hT, hF, hR, hS, hP, hcP]

theorem validDAGBody_eval (restrict : Bool) (c d a x : V) :
    V ⊧/![c, d, a, x] (validDAGBody restrict) ↔ ValidDAGV restrict c d a x := by
  rw [validDAGBody_eq_toForm]
  simp only [validDAGBodyAST, ValidDAGV, SmallD0.eval_bex, tAdd_valb, tOne_valb, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val, lt_succ_iff_le]
  refine exists_congr fun nT => and_congr_right fun hT =>
    exists_congr fun nF => and_congr_right fun hF =>
      exists_congr fun nR => and_congr_right fun hR =>
        exists_congr fun nS => and_congr_right fun hS =>
          exists_congr fun nP => and_congr_right fun hP =>
            exists_congr fun conclP => and_congr_right fun hcP => ?_
  obtain ⟨hbF, hbR, hbS, hbP, hbH, hbD, hbPow⟩ := offset_bounds hT hF hR hS hP
  rw [SmallD0.eval_letEq _ _ _ _ (by simpa [dagOffF] using hbF)]
  rw [SmallD0.eval_letEq _ _ _ _ (by simpa [dagOffR, dagOffF] using hbR)]
  rw [SmallD0.eval_letEq _ _ _ _ (by simpa [dagOffS, dagOffR, dagOffF] using hbS)]
  rw [SmallD0.eval_letEq _ _ _ _ (by simpa [dagOffP, dagOffS, dagOffR, dagOffF] using hbP)]
  rw [SmallD0.eval_letEq _ _ _ _ (by simpa [dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hbH)]
  rw [SmallD0.eval_letEq _ _ _ _ (by simpa [dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hbD)]
  rw [SmallD0.eval_letEq _ _ _ _ (by simpa [dagOffPow, dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hbPow)]
  simp only [tAdd_valb, tMul_valb, tNum_valb, tOne_valb, valb_bvar, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val]
  have hvec :
      (dagOffPow nT nF nR nS nP :> dagOffD nT nF nR nS nP :> dagOffH nT nF nR nS nP :>
       dagOffP nT nF nR nS :> dagOffS nT nF nR :> dagOffR nT nF :> dagOffF nT :>
       conclP :> nP :> nS :> nR :> nF :> nT :> ![c, d, a, x]) =
      ![dagOffPow nT nF nR nS nP, dagOffD nT nF nR nS nP, dagOffH nT nF nR nS nP,
        dagOffP nT nF nR nS, dagOffS nT nF nR, dagOffR nT nF, dagOffF nT,
        conclP, nP, nS, nR, nF, nT, c, d, a, x] := by
    funext i; fin_cases i <;> rfl
  change V ⊧/(dagOffPow nT nF nR nS nP :> dagOffD nT nF nR nS nP :> dagOffH nT nF nR nS nP :>
       dagOffP nT nF nR nS :> dagOffS nT nF nR :> dagOffR nT nF :> dagOffF nT :>
       conclP :> nP :> nS :> nR :> nF :> nT :> ![c, d, a, x]) (validDAGBodyInner restrict).toForm ↔ _
  rw [hvec]
  exact eval_validDAGBodyInner restrict c d a x nT nF nR nS nP conclP hT hF hR hS hP hcP

/-- Bounded-witness certification for `validDAGBodyAST`: every `ballSmall` loop has bound `≤ a`
and every `bex` witness chosen is `≤ c + 33 * a + 20`. -/
theorem validDAGBodyAST_evalBounded (restrict : Bool) {c d a x : V}
    (h : ValidDAGV restrict c d a x) :
    (validDAGBodyAST restrict).EvalBounded a (c + 33 * a + 20) ![c, d, a, x] := by
  set W : V := c + 33 * a + 20
  have hcW : c ≤ W := by
    calc c ≤ c + 33 * a := le_self_add
      _ ≤ c + 33 * a + 20 := le_self_add
  have h16W : (16 : V) ≤ W := by
    have h1620 : (16 : V) ≤ 20 := by
      have : (16 : V) + 4 = 20 := by norm_num
      rw [← this]; exact le_self_add
    exact le_trans h1620 le_add_self
  have h33W : 33 * a + 3 ≤ W := by
    have h320 : (3 : V) ≤ 20 := by
      have : (3 : V) + 17 = 20 := by norm_num
      rw [← this]; exact le_self_add
    calc 33 * a + 3 ≤ (c + 33 * a) + 3 := add_le_add le_add_self (le_refl 3)
      _ ≤ (c + 33 * a) + 20 := add_le_add (le_refl _) h320
  rcases h with ⟨nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, conclP, hcP, hv⟩
  have haW : a ≤ W := by
    have h1 : a ≤ 33 * a := by
      calc a = 1 * a := (one_mul a).symm
        _ ≤ 33 * a := mul_le_mul_right (by norm_num)
    exact le_trans (le_trans h1 le_self_add) h33W
  obtain ⟨hbF, hbR, hbS, hbP, hbH, hbD, hbPow⟩ := offset_bounds hT hF hR hS hP
  have hltW : ∀ u : V, u ≤ 33 * a + 3 → u ≤ W := fun u hu => le_trans hu h33W
  simp only [validDAGBodyAST, SmallD0.EvalBounded, tAdd_valb, tOne_valb, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val]
  refine ⟨nT, lt_succ_iff_le.mpr hT, le_trans hT haW,
    nF, lt_succ_iff_le.mpr hF, le_trans hF haW,
    nR, lt_succ_iff_le.mpr hR, le_trans hR haW,
    nS, lt_succ_iff_le.mpr hS, le_trans hS haW,
    nP, lt_succ_iff_le.mpr hP, le_trans hP haW,
    conclP, hcP, le_trans (le_of_lt hcP) (le_trans hP haW), ?_⟩
  have hOffLe : dagOffF nT ≤ 33 * a + 3 ∧ dagOffR nT nF ≤ 33 * a + 3 ∧
      dagOffS nT nF nR ≤ 33 * a + 3 ∧ dagOffP nT nF nR nS ≤ 33 * a + 3 ∧
      dagOffH nT nF nR nS nP ≤ 33 * a + 3 ∧ dagOffD nT nF nR nS nP ≤ 33 * a + 3 ∧
      dagOffPow nT nF nR nS nP ≤ 33 * a + 3 := by
    have hF1 : dagOffF nT ≤ 6 * a + 1 :=
      le_iff_lt_succ.mpr (by simpa [show (6 * a + 1 : V) + 1 = 6 * a + 2 by ring] using hbF)
    have hR1 : dagOffR nT nF ≤ 13 * a + 1 :=
      le_iff_lt_succ.mpr (by simpa [show (13 * a + 1 : V) + 1 = 13 * a + 2 by ring] using hbR)
    have hS1 : dagOffS nT nF nR ≤ 21 * a + 1 :=
      le_iff_lt_succ.mpr (by simpa [show (21 * a + 1 : V) + 1 = 21 * a + 2 by ring] using hbS)
    have hP1 : dagOffP nT nF nR nS ≤ 27 * a + 1 :=
      le_iff_lt_succ.mpr (by simpa [show (27 * a + 1 : V) + 1 = 27 * a + 2 by ring] using hbP)
    have hH1 : dagOffH nT nF nR nS nP ≤ 31 * a + 1 :=
      le_iff_lt_succ.mpr (by simpa [show (31 * a + 1 : V) + 1 = 31 * a + 2 by ring] using hbH)
    have hD1 : dagOffD nT nF nR nS nP ≤ 32 * a + 2 :=
      le_iff_lt_succ.mpr (by simpa [show (32 * a + 2 : V) + 1 = 32 * a + 3 by ring] using hbD)
    have hPow1 : dagOffPow nT nF nR nS nP ≤ 33 * a + 3 :=
      le_iff_lt_succ.mpr (by simpa [show (33 * a + 3 : V) + 1 = 33 * a + 4 by ring] using hbPow)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hPow1⟩
    · calc dagOffF nT ≤ 6 * a + 1 := hF1
        _ ≤ 33 * a + 3 := add_le_add (mul_le_mul_right (by norm_num)) (by norm_num)
    · calc dagOffR nT nF ≤ 13 * a + 1 := hR1
        _ ≤ 33 * a + 3 := add_le_add (mul_le_mul_right (by norm_num)) (by norm_num)
    · calc dagOffS nT nF nR ≤ 21 * a + 1 := hS1
        _ ≤ 33 * a + 3 := add_le_add (mul_le_mul_right (by norm_num)) (by norm_num)
    · calc dagOffP nT nF nR nS ≤ 27 * a + 1 := hP1
        _ ≤ 33 * a + 3 := add_le_add (mul_le_mul_right (by norm_num)) (by norm_num)
    · calc dagOffH nT nF nR nS nP ≤ 31 * a + 1 := hH1
        _ ≤ 33 * a + 3 := add_le_add (mul_le_mul_right (by norm_num)) (by norm_num)
    · calc dagOffD nT nF nR nS nP ≤ 32 * a + 2 := hD1
        _ ≤ 33 * a + 3 := add_le_add (mul_le_mul_right (by norm_num)) (by norm_num)
  refine SmallD0.evalBounded_letEq _ _ _ _ (by simpa [dagOffF] using hbF)
    (by simpa [dagOffF] using hltW _ hOffLe.1) ?_
  refine SmallD0.evalBounded_letEq _ _ _ _ (by simpa [dagOffR, dagOffF] using hbR)
    (by simpa [dagOffR, dagOffF] using hltW _ hOffLe.2.1) ?_
  refine SmallD0.evalBounded_letEq _ _ _ _ (by simpa [dagOffS, dagOffR, dagOffF] using hbS)
    (by simpa [dagOffS, dagOffR, dagOffF] using hltW _ hOffLe.2.2.1) ?_
  refine SmallD0.evalBounded_letEq _ _ _ _ (by simpa [dagOffP, dagOffS, dagOffR, dagOffF] using hbP)
    (by simpa [dagOffP, dagOffS, dagOffR, dagOffF] using hltW _ hOffLe.2.2.2.1) ?_
  refine SmallD0.evalBounded_letEq _ _ _ _ (by simpa [dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hbH)
    (by simpa [dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hltW _ hOffLe.2.2.2.2.1) ?_
  refine SmallD0.evalBounded_letEq _ _ _ _ (by simpa [dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hbD)
    (by simpa [dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hltW _ hOffLe.2.2.2.2.2.1) ?_
  refine SmallD0.evalBounded_letEq _ _ _ _ (by simpa [dagOffPow, dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hbPow)
    (by simpa [dagOffPow, dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF] using hltW _ hOffLe.2.2.2.2.2.2) ?_
  have hev := (eval_validDAGBodyInner restrict c d a x nT nF nR nS nP conclP hT hF hR hS hP hcP).mpr hv
  simp only [tAdd_valb, tMul_valb, tNum_valb, tOne_valb, valb_bvar, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val]
  have hvec :
      (dagOffPow nT nF nR nS nP :> dagOffD nT nF nR nS nP :> dagOffH nT nF nR nS nP :>
       dagOffP nT nF nR nS :> dagOffS nT nF nR :> dagOffR nT nF :> dagOffF nT :>
       conclP :> nP :> nS :> nR :> nF :> nT :> ![c, d, a, x]) =
      ![dagOffPow nT nF nR nS nP, dagOffD nT nF nR nS nP, dagOffH nT nF nR nS nP,
        dagOffP nT nF nR nS, dagOffS nT nF nR, dagOffR nT nF, dagOffF nT,
        conclP, nP, nS, nR, nF, nT, c, d, a, x] := by
    funext i; fin_cases i <;> rfl
  change (validDAGBodyInner restrict).EvalBounded a W
    (dagOffPow nT nF nR nS nP :> dagOffD nT nF nR nS nP :> dagOffH nT nF nR nS nP :>
     dagOffP nT nF nR nS :> dagOffS nT nF nR :> dagOffR nT nF :> dagOffF nT :>
     conclP :> nP :> nS :> nR :> nF :> nT :> ![c, d, a, x])
  rw [hvec]
  simp only [validDAGBodyInner, SmallD0.conj, SmallD0.eval_and] at hev
  simp only [validDAGBodyInner, SmallD0.conj, SmallD0.EvalBounded]
  rcases hev with ⟨h0, h1, h2, h3, h4, h5, hL1, hL2, hL3, hL4, hL5, hC⟩
  refine ⟨by simpa [SmallD0.EvalBounded] using h0,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => trivial) h1,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => trivial) h2,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => trivial) h3,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => trivial) h4,
    SmallD0.evalBounded_of_eval_of_noBall _ rfl
      (SmallD0.bexBoundsLe_letBeta _ _ _ _ _ (by simpa using hcW) fun _ _ => trivial) h5,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simpa using hT, fun i hi => ?_⟩
    have hi' := (SmallD0.eval_ballSmall _ _ _).mp hL1 i hi
    refine SmallD0.evalBounded_of_eval_of_noBall _
      (by simp [SmallD0.noBall, noBall_termRecOkD0, noBall_termCostStepD0]) ?_ hi'
    simp only [SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty,
      valb_bvar, Matrix.cons_val_zero, Matrix.cons_val]
    exact ⟨bexBoundsLe_termRecOkD0 c d i hcW, bexBoundsLe_termCostStepD0 c d nT i hcW⟩
  · refine ⟨by simpa using hF, fun i hi => ?_⟩
    have hi' := (SmallD0.eval_ballSmall _ _ _).mp hL2 i hi
    refine SmallD0.evalBounded_of_eval_of_noBall _
      (by cases restrict <;> simp [SmallD0.noBall, noBall_formStructOkD0,
        noBall_formNegOkD0, noBall_formRankBoundD0]) ?_ hi'
    cases restrict <;>
    · simp only [SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst, comp_vecCons,
        comp_vecEmpty, valb_bvar, Matrix.cons_val_zero, Matrix.cons_val]
      refine ⟨bexBoundsLe_formStructOkD0 c d nT nF (dagOffF nT) i hcW,
        bexBoundsLe_formNegOkD0 c d nF (dagOffF nT) i hcW, ?_⟩
      first | trivial | exact bexBoundsLe_formRankBoundD0 c d (dagOffF nT) i hcW
  · refine ⟨by simpa using hR, fun e he => ?_⟩
    have he' := (SmallD0.eval_ballSmall _ _ _).mp hL3 e he
    refine SmallD0.evalBounded_of_eval_of_noBall _ (by simp [noBall_rwRecOkD0]) ?_ he'
    simp only [SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty, valb_bvar,
      Matrix.cons_val_zero, Matrix.cons_val]
    exact bexBoundsLe_rwRecOkD0 c d nT nF (dagOffF nT) (dagOffR nT nF) e hcW
  · refine ⟨by simpa using hP, fun j hj => ?_⟩
    have hj' := (SmallD0.eval_ballSmall _ _ _).mp hL4 j hj
    refine SmallD0.evalBounded_of_eval_of_noBall _
      (by simp [SmallD0.noBall, noBall_parseRecOkD0, noBall_hornerOkD0]) ?_ hj'
    simp only [SmallD0.BexBoundsLe, SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty,
      valb_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨bexBoundsLe_parseRecOkD0 c d nT nF nP (dagOffF nT) (dagOffP nT nF nR nS) j hcW,
      bexBoundsLe_hornerOkD0 _ _ _ _ _ _ _ hcW h16W⟩
  · refine ⟨by simpa using hS, fun i hi => ?_⟩
    have hi' := (SmallD0.eval_ballSmall _ _ _).mp hL5 i hi
    refine SmallD0.evalBounded_of_eval_of_noBall _ (by simp [noBall_stepRecOkD0]) ?_ hi'
    simp only [SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty, valb_bvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact bexBoundsLe_stepRecOkD0 restrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcW (le_trans hP haW)
  · refine SmallD0.evalBounded_of_eval_of_noBall _ (by simp [noBall_conclOkD0]) ?_ hC
    simp only [SmallD0.bexBoundsLe_subst, comp_vecCons, comp_vecEmpty, valb_bvar,
      Matrix.cons_val_zero, Matrix.cons_val]
    exact bexBoundsLe_conclOkD0 _ _ _ _ _ _ _ _ _ _ _ _ hcW (le_trans hS haW) (le_trans hP haW)

theorem boxCoreSemi_eval (restrict : Bool) (a x : V) :
    V ⊧/![a, x] (boxCoreSemi restrict) ↔ BoxCoreV restrict a x := by
  rw [boxCoreSemi_def]
  simp only [Semiformula.Evalb, Semiformula.eval_ex, BoxCoreV]
  constructor
  · rintro ⟨d, c, h⟩
    have hv : (c :> d :> ![a, x]) = ![c, d, a, x] := by funext i; fin_cases i <;> rfl
    rw [hv] at h
    exact ⟨c, d, (validDAGBody_eval restrict c d a x).mp h⟩
  · rintro ⟨c, d, h⟩
    refine ⟨d, c, ?_⟩
    have hv : (c :> d :> ![a, x]) = ![c, d, a, x] := by funext i; fin_cases i <;> rfl
    rw [hv]
    exact (validDAGBody_eval restrict c d a x).mpr h

theorem boxPASemi_eval (a x : V) :
    V ⊧/![a, x] boxPASemi ↔ BoxCoreV false a x := by
  rw [boxPASemi_def, eval_wrapParams2]
  exact boxCoreSemi_eval false a x

theorem boxISigma1Semi_eval (a x : V) :
    V ⊧/![a, x] boxISigma1Semi ↔ BoxCoreV true a x := by
  rw [boxISigma1Semi_def, eval_wrapParams2]
  exact boxCoreSemi_eval true a x

end SemanticEval

attribute [irreducible] validDAGBody boxCoreSemi boxPASemi boxISigma1Semi

end Assembly

end GeneralSpec

/-! ### 5. Exact `ℕ`-Adequacy (`models_boxPA_iff`, `models_boxISigma1_iff`) and `lift_std_proof` -/

section StandardAdequacy

/-- The numeral `n` of the standard model, read through the model-theoretic instances, is `n`. -/
lemma foundation_ofNat_nat (n : ℕ) [inst : Nat.AtLeastTwo n] :
    @OfNat.ofNat ℕ n
      (@instOfNatAtLeastTwo ℕ n
        (@Semiring.toNatCast ℕ (@CommSemiring.toSemiring ℕ FFL.FirstOrder.Arithmetic.instCommSemiring_foundation))
        inst) = n :=
  Arithmetic.natCast_nat n

lemma foundation_le_nat_iff (x y : ℕ) :
    @LE.le ℕ FFL.FirstOrder.Arithmetic.instLE_foundation x y ↔ x ≤ y := by
  change (x = y ∨ x < y) ↔ x ≤ y; omega

attribute [local simp] foundation_ofNat_nat foundation_le_nat_iff

/-! #### 5.1 List Packing & Indexing Lemmas -/

private lemma flatMap_fixed_length {α β : Type*} (K : ℕ) (f : α → List β)
    (hf : ∀ x, (f x).length = K) (xs : List α) :
    (xs.flatMap f).length = K * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, hf x, ih, List.length_cons]
    ring

private lemma flatMap_fixed_getElem {α β : Type*} (K : ℕ) (f : α → List β)
    (hf : ∀ x, (f x).length = K) (xs : List α) {i k : ℕ} (hi : i < xs.length) (hk : k < K) :
    let ys := xs.flatMap f
    let fx := f xs[i]
    ys[K * i + k]'(by rw [flatMap_fixed_length K f hf]; nlinarith) =
      fx[k]'(by rw [hf]; exact hk) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, mul_zero, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf]; exact hk)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (f x).length ≤ K * (i + 1) + k := by rw [hf]; nlinarith
      rw [List.getElem_append_right hge]
      have hsub : K * (i + 1) + k - (f x).length = K * i + k := by
        rw [hf, Nat.mul_add, Nat.mul_one]; omega
      simp only [hsub]
      exact ih (Nat.lt_of_succ_lt_succ hi)

/-- Pack a concrete `PADAGProof` into the flat `ℕ`-array matching `ValidDAGVAt`. -/
def packDAGProof (P : PADAGProof) : List ℕ :=
  let nT := P.terms.length
  let nP := P.parse.length
  (P.terms.flatMap fun r => [r.tag, r.a1, r.a2, r.minBv, r.pos]) ++
  ((List.range (nT + 1)).map fun k => ((P.terms.take k).map TermRec.cost).sum) ++
  (P.forms.flatMap fun r => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) ++
  (P.rws.flatMap fun r => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) ++
  (P.steps.flatMap fun r => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) ++
  (P.parse.flatMap fun r => [r.tok, r.endPos, r.node, r.isForm]) ++
  ((List.range (nP + 1)).map fun j => encodeTokens ((P.parse.drop j).map ParseRec.tok)) ++
  ((List.range (nP + 1)).map fun j => encodeTokens (((P.parse.drop j).map ParseRec.tok).map flipTok)) ++
  ((List.range (nP + 1)).map fun k => 32 ^ k)

lemma packDAGProof_length (P : PADAGProof) :
    (packDAGProof P).length =
      dagTotalLen P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length := by
  simp only [packDAGProof, dagTotalLen, List.length_append, List.length_map, List.length_range,
    flatMap_fixed_length 5 (fun r : TermRec => [r.tag, r.a1, r.a2, r.minBv, r.pos]) (fun _ => rfl),
    flatMap_fixed_length 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl),
    flatMap_fixed_length 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl),
    flatMap_fixed_length 6 (fun r : StepRec => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) (fun _ => rfl),
    flatMap_fixed_length 4 (fun r : ParseRec => [r.tok, r.endPos, r.node, r.isForm]) (fun _ => rfl)]
  omega

private lemma getElem_append_seg {α : Type*} (l₁ l₂ l₃ : List α) {i : ℕ} (hi : i < l₂.length) :
    let l := l₁ ++ l₂ ++ l₃
    l[l₁.length + i]'(by simp [l]; omega) = l₂[i] := by
  dsimp only
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

lemma packDAGProof_beta_access (P : PADAGProof) {c d : ℕ}
    (hbeta : ∀ idx (hi : idx < (packDAGProof P).length),
      let xs := packDAGProof P
      beta c d idx = xs[idx]'hi) :
    let nT := P.terms.length; let nF := P.forms.length; let nR := P.rws.length
    let nS := P.steps.length; let nP := P.parse.length
    (∀ i (hi : i < nT),
      dagT c d i 0 = P.terms[i].tag ∧ dagT c d i 1 = P.terms[i].a1 ∧
      dagT c d i 2 = P.terms[i].a2 ∧ dagT c d i 3 = P.terms[i].minBv ∧
      dagT c d i 4 = P.terms[i].pos) ∧
    (∀ k (_ : k ≤ nT), dagC c d nT k = ((P.terms.take k).map TermRec.cost).sum) ∧
    (∀ i (hi : i < nF),
      dagF c d (dagOffF nT) i 0 = P.forms[i].tag ∧ dagF c d (dagOffF nT) i 1 = P.forms[i].a1 ∧
      dagF c d (dagOffF nT) i 2 = P.forms[i].a2 ∧ dagF c d (dagOffF nT) i 3 = P.forms[i].bv ∧
      dagF c d (dagOffF nT) i 4 = P.forms[i].neg ∧ dagF c d (dagOffF nT) i 5 = P.forms[i].sr ∧
      dagF c d (dagOffF nT) i 6 = P.forms[i].pr) ∧
    (∀ e (he : e < nR),
      dagR c d (dagOffR nT nF) e 0 = P.rws[e].isForm ∧ dagR c d (dagOffR nT nF) e 1 = P.rws[e].kind ∧
      dagR c d (dagOffR nT nF) e 2 = P.rws[e].tIdx ∧ dagR c d (dagOffR nT nF) e 3 = P.rws[e].depth ∧
      dagR c d (dagOffR nT nF) e 4 = P.rws[e].src ∧ dagR c d (dagOffR nT nF) e 5 = P.rws[e].dst ∧
      dagR c d (dagOffR nT nF) e 6 = P.rws[e].c1 ∧ dagR c d (dagOffR nT nF) e 7 = P.rws[e].c2) ∧
    (∀ i (hi : i < nS),
      dagS c d (dagOffS nT nF nR) i 0 = P.steps[i].form ∧
      dagS c d (dagOffS nT nF nR) i 1 = P.steps[i].rule ∧
      dagS c d (dagOffS nT nF nR) i 2 = P.steps[i].a1 ∧
      dagS c d (dagOffS nT nF nR) i 3 = P.steps[i].a2 ∧
      dagS c d (dagOffS nT nF nR) i 4 = P.steps[i].a3 ∧
      dagS c d (dagOffS nT nF nR) i 5 = P.steps[i].a4) ∧
    (∀ j (hj : j < nP),
      dagP c d (dagOffP nT nF nR nS) j 0 = P.parse[j].tok ∧
      dagP c d (dagOffP nT nF nR nS) j 1 = P.parse[j].endPos ∧
      dagP c d (dagOffP nT nF nR nS) j 2 = P.parse[j].node ∧
      dagP c d (dagOffP nT nF nR nS) j 3 = P.parse[j].isForm) ∧
    (∀ j (_ : j ≤ nP),
      dagH c d (dagOffH nT nF nR nS nP) j = encodeTokens ((P.parse.drop j).map ParseRec.tok)) ∧
    (∀ j (_ : j ≤ nP),
      dagDH c d (dagOffD nT nF nR nS nP) j =
        encodeTokens (((P.parse.drop j).map ParseRec.tok).map flipTok)) ∧
    (∀ k (_ : k ≤ nP), dagP32 c d (dagOffPow nT nF nR nS nP) k = 32 ^ k) := by
  set nT := P.terms.length; set nF := P.forms.length; set nR := P.rws.length
  set nS := P.steps.length; set nP := P.parse.length
  set lT := P.terms.flatMap fun r => [r.tag, r.a1, r.a2, r.minBv, r.pos]
  set lC := (List.range (nT + 1)).map fun k => ((P.terms.take k).map TermRec.cost).sum
  set lF := P.forms.flatMap fun r => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]
  set lR := P.rws.flatMap fun r => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]
  set lS := P.steps.flatMap fun r => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]
  set lP := P.parse.flatMap fun r => [r.tok, r.endPos, r.node, r.isForm]
  set lH := (List.range (nP + 1)).map fun j => encodeTokens ((P.parse.drop j).map ParseRec.tok)
  set lD := (List.range (nP + 1)).map fun j => encodeTokens (((P.parse.drop j).map ParseRec.tok).map flipTok)
  set lPow := (List.range (nP + 1)).map fun k => 32 ^ k
  have hlenT : lT.length = 5 * nT := flatMap_fixed_length 5 _ (fun _ => rfl) P.terms
  have hlenC : lC.length = nT + 1 := by simp [lC]
  have hlenF : lF.length = 7 * nF := flatMap_fixed_length 7 _ (fun _ => rfl) P.forms
  have hlenR : lR.length = 8 * nR := flatMap_fixed_length 8 _ (fun _ => rfl) P.rws
  have hlenS : lS.length = 6 * nS := flatMap_fixed_length 6 _ (fun _ => rfl) P.steps
  have hlenP : lP.length = 4 * nP := flatMap_fixed_length 4 _ (fun _ => rfl) P.parse
  have hlenH : lH.length = nP + 1 := by simp [lH]
  have hlenD : lD.length = nP + 1 := by simp [lD]
  have hlenPow : lPow.length = nP + 1 := by simp [lPow]
  have hpack : packDAGProof P = lT ++ lC ++ lF ++ lR ++ lS ++ lP ++ lH ++ lD ++ lPow := rfl
  have hlenTot : (packDAGProof P).length = dagTotalLen nT nF nR nS nP := packDAGProof_length P
  have hgetT : ∀ idx (h : idx < 5 * nT), beta c d idx = lT[idx]'(by omega) := fun idx h => by
    rw [hbeta idx (by rw [hlenTot]; simp [dagTotalLen]; omega)]
    simp only [hpack, List.append_assoc]
    rw [List.getElem_append_left (by omega)]
  have hgetC : ∀ idx (h : idx < nT + 1), beta c d (5 * nT + idx) = lC[idx]'(by omega) := fun idx h => by
    rw [hbeta (5 * nT + idx) (by rw [hlenTot]; simp [dagTotalLen]; omega)]
    have hsplit : packDAGProof P = lT ++ lC ++ (lF ++ lR ++ lS ++ lP ++ lH ++ lD ++ lPow) := by
      simp [hpack, List.append_assoc]
    have hidx : 5 * nT + idx = lT.length + idx := by omega
    simp only [hsplit, hidx]
    exact getElem_append_seg lT lC _ (by omega)
  have hgetF : ∀ idx (h : idx < 7 * nF), beta c d (dagOffF nT + idx) = lF[idx]'(by omega) := fun idx h => by
    rw [hbeta (dagOffF nT + idx) (by rw [hlenTot]; simp [dagTotalLen, dagOffF]; omega)]
    have hsplit : packDAGProof P = (lT ++ lC) ++ lF ++ (lR ++ lS ++ lP ++ lH ++ lD ++ lPow) := by
      simp [hpack, List.append_assoc]
    have hidx : dagOffF nT + idx = (lT ++ lC).length + idx := by simp [dagOffF, hlenT, hlenC]; omega
    simp only [hsplit, hidx]
    exact getElem_append_seg (lT ++ lC) lF _ (by omega)
  have hgetR : ∀ idx (h : idx < 8 * nR), beta c d (dagOffR nT nF + idx) = lR[idx]'(by omega) := fun idx h => by
    rw [hbeta (dagOffR nT nF + idx) (by rw [hlenTot]; simp [dagTotalLen, dagOffR, dagOffF]; omega)]
    have hsplit : packDAGProof P = (lT ++ lC ++ lF) ++ lR ++ (lS ++ lP ++ lH ++ lD ++ lPow) := by
      simp [hpack, List.append_assoc]
    have hidx : dagOffR nT nF + idx = (lT ++ lC ++ lF).length + idx := by
      simp [dagOffR, dagOffF, hlenT, hlenC, hlenF]; omega
    simp only [hsplit, hidx]
    exact getElem_append_seg (lT ++ lC ++ lF) lR _ (by omega)
  have hgetS : ∀ idx (h : idx < 6 * nS), beta c d (dagOffS nT nF nR + idx) = lS[idx]'(by omega) := fun idx h => by
    rw [hbeta (dagOffS nT nF nR + idx) (by rw [hlenTot]; simp [dagTotalLen, dagOffS, dagOffR, dagOffF]; omega)]
    have hsplit : packDAGProof P = (lT ++ lC ++ lF ++ lR) ++ lS ++ (lP ++ lH ++ lD ++ lPow) := by
      simp [hpack, List.append_assoc]
    have hidx : dagOffS nT nF nR + idx = (lT ++ lC ++ lF ++ lR).length + idx := by
      simp [dagOffS, dagOffR, dagOffF, hlenT, hlenC, hlenF, hlenR]; omega
    simp only [hsplit, hidx]
    exact getElem_append_seg (lT ++ lC ++ lF ++ lR) lS _ (by omega)
  have hgetP : ∀ idx (h : idx < 4 * nP), beta c d (dagOffP nT nF nR nS + idx) = lP[idx]'(by omega) := fun idx h => by
    rw [hbeta (dagOffP nT nF nR nS + idx) (by rw [hlenTot]; simp [dagTotalLen, dagOffP, dagOffS, dagOffR, dagOffF]; omega)]
    have hsplit : packDAGProof P = (lT ++ lC ++ lF ++ lR ++ lS) ++ lP ++ (lH ++ lD ++ lPow) := by
      simp [hpack, List.append_assoc]
    have hidx : dagOffP nT nF nR nS + idx = (lT ++ lC ++ lF ++ lR ++ lS).length + idx := by
      simp [dagOffP, dagOffS, dagOffR, dagOffF, hlenT, hlenC, hlenF, hlenR, hlenS]; omega
    simp only [hsplit, hidx]
    exact getElem_append_seg (lT ++ lC ++ lF ++ lR ++ lS) lP _ (by omega)
  have hgetH : ∀ idx (h : idx < nP + 1), beta c d (dagOffH nT nF nR nS nP + idx) = lH[idx]'(by omega) := fun idx h => by
    rw [hbeta (dagOffH nT nF nR nS nP + idx) (by rw [hlenTot]; simp [dagTotalLen, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF]; omega)]
    have hsplit : packDAGProof P = (lT ++ lC ++ lF ++ lR ++ lS ++ lP) ++ lH ++ (lD ++ lPow) := by
      simp [hpack, List.append_assoc]
    have hidx : dagOffH nT nF nR nS nP + idx = (lT ++ lC ++ lF ++ lR ++ lS ++ lP).length + idx := by
      simp [dagOffH, dagOffP, dagOffS, dagOffR, dagOffF, hlenT, hlenC, hlenF, hlenR, hlenS, hlenP]; omega
    simp only [hsplit, hidx]
    exact getElem_append_seg (lT ++ lC ++ lF ++ lR ++ lS ++ lP) lH _ (by omega)
  have hgetD : ∀ idx (h : idx < nP + 1), beta c d (dagOffD nT nF nR nS nP + idx) = lD[idx]'(by omega) := fun idx h => by
    rw [hbeta (dagOffD nT nF nR nS nP + idx) (by rw [hlenTot]; simp [dagTotalLen, dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF]; omega)]
    have hsplit : packDAGProof P = (lT ++ lC ++ lF ++ lR ++ lS ++ lP ++ lH) ++ lD ++ lPow := by
      simp [hpack, List.append_assoc]
    have hidx : dagOffD nT nF nR nS nP + idx = (lT ++ lC ++ lF ++ lR ++ lS ++ lP ++ lH).length + idx := by
      simp [dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF, hlenT, hlenC, hlenF, hlenR, hlenS, hlenP, hlenH]; omega
    simp only [hsplit, hidx]
    exact getElem_append_seg (lT ++ lC ++ lF ++ lR ++ lS ++ lP ++ lH) lD _ (by omega)
  have hgetPow : ∀ idx (h : idx < nP + 1), beta c d (dagOffPow nT nF nR nS nP + idx) = lPow[idx]'(by omega) := fun idx h => by
    rw [hbeta (dagOffPow nT nF nR nS nP + idx) (by rw [hlenTot]; simp [dagTotalLen, dagOffPow, dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF]; omega)]
    have hsplit : packDAGProof P = (lT ++ lC ++ lF ++ lR ++ lS ++ lP ++ lH ++ lD) ++ lPow ++ [] := by
      simp [hpack, List.append_assoc]
    have hidx : dagOffPow nT nF nR nS nP + idx = (lT ++ lC ++ lF ++ lR ++ lS ++ lP ++ lH ++ lD).length + idx := by
      simp [dagOffPow, dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF,
        hlenT, hlenC, hlenF, hlenR, hlenS, hlenP, hlenH, hlenD]; omega
    simp only [hsplit, hidx]
    exact getElem_append_seg (lT ++ lC ++ lF ++ lR ++ lS ++ lP ++ lH ++ lD) lPow [] (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [dagT]; simp only [foundation_ofNat_nat]; rw [hgetT _ (by omega)]
      simpa [lT] using flatMap_fixed_getElem 5 (fun r : TermRec => [r.tag, r.a1, r.a2, r.minBv, r.pos]) (fun _ => rfl) P.terms hi (k := 0) (by omega)
    · dsimp only [dagT]; simp only [foundation_ofNat_nat]; rw [hgetT _ (by omega)]
      simpa [lT] using flatMap_fixed_getElem 5 (fun r : TermRec => [r.tag, r.a1, r.a2, r.minBv, r.pos]) (fun _ => rfl) P.terms hi (k := 1) (by omega)
    · dsimp only [dagT]; simp only [foundation_ofNat_nat]; rw [hgetT _ (by omega)]
      simpa [lT] using flatMap_fixed_getElem 5 (fun r : TermRec => [r.tag, r.a1, r.a2, r.minBv, r.pos]) (fun _ => rfl) P.terms hi (k := 2) (by omega)
    · dsimp only [dagT]; simp only [foundation_ofNat_nat]; rw [hgetT _ (by omega)]
      simpa [lT] using flatMap_fixed_getElem 5 (fun r : TermRec => [r.tag, r.a1, r.a2, r.minBv, r.pos]) (fun _ => rfl) P.terms hi (k := 3) (by omega)
    · dsimp only [dagT]; simp only [foundation_ofNat_nat]; rw [hgetT _ (by omega)]
      simpa [lT] using flatMap_fixed_getElem 5 (fun r : TermRec => [r.tag, r.a1, r.a2, r.minBv, r.pos]) (fun _ => rfl) P.terms hi (k := 4) (by omega)
  · intro k hk
    dsimp only [dagC]; simp only [foundation_ofNat_nat]; rw [hgetC k (by omega)]; simp [lC]
  · intro i hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [dagF]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetF _ (by omega)]
      simpa [lF] using flatMap_fixed_getElem 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl) P.forms hi (k := 0) (by omega)
    · dsimp only [dagF]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetF _ (by omega)]
      simpa [lF] using flatMap_fixed_getElem 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl) P.forms hi (k := 1) (by omega)
    · dsimp only [dagF]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetF _ (by omega)]
      simpa [lF] using flatMap_fixed_getElem 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl) P.forms hi (k := 2) (by omega)
    · dsimp only [dagF]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetF _ (by omega)]
      simpa [lF] using flatMap_fixed_getElem 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl) P.forms hi (k := 3) (by omega)
    · dsimp only [dagF]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetF _ (by omega)]
      simpa [lF] using flatMap_fixed_getElem 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl) P.forms hi (k := 4) (by omega)
    · dsimp only [dagF]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetF _ (by omega)]
      simpa [lF] using flatMap_fixed_getElem 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl) P.forms hi (k := 5) (by omega)
    · dsimp only [dagF]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetF _ (by omega)]
      simpa [lF] using flatMap_fixed_getElem 7 (fun r : FormRec => [r.tag, r.a1, r.a2, r.bv, r.neg, r.sr, r.pr]) (fun _ => rfl) P.forms hi (k := 6) (by omega)
  · intro e he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 0) (by omega)
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 1) (by omega)
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 2) (by omega)
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 3) (by omega)
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 4) (by omega)
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 5) (by omega)
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 6) (by omega)
    · dsimp only [dagR]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetR _ (by omega)]
      simpa [lR] using flatMap_fixed_getElem 8 (fun r : RwRec => [r.isForm, r.kind, r.tIdx, r.depth, r.src, r.dst, r.c1, r.c2]) (fun _ => rfl) P.rws he (k := 7) (by omega)
  · intro i hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [dagS]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetS _ (by omega)]
      simpa [lS] using flatMap_fixed_getElem 6 (fun r : StepRec => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) (fun _ => rfl) P.steps hi (k := 0) (by omega)
    · dsimp only [dagS]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetS _ (by omega)]
      simpa [lS] using flatMap_fixed_getElem 6 (fun r : StepRec => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) (fun _ => rfl) P.steps hi (k := 1) (by omega)
    · dsimp only [dagS]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetS _ (by omega)]
      simpa [lS] using flatMap_fixed_getElem 6 (fun r : StepRec => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) (fun _ => rfl) P.steps hi (k := 2) (by omega)
    · dsimp only [dagS]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetS _ (by omega)]
      simpa [lS] using flatMap_fixed_getElem 6 (fun r : StepRec => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) (fun _ => rfl) P.steps hi (k := 3) (by omega)
    · dsimp only [dagS]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetS _ (by omega)]
      simpa [lS] using flatMap_fixed_getElem 6 (fun r : StepRec => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) (fun _ => rfl) P.steps hi (k := 4) (by omega)
    · dsimp only [dagS]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetS _ (by omega)]
      simpa [lS] using flatMap_fixed_getElem 6 (fun r : StepRec => [r.form, r.rule, r.a1, r.a2, r.a3, r.a4]) (fun _ => rfl) P.steps hi (k := 5) (by omega)
  · intro j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [dagP]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetP _ (by omega)]
      simpa [lP] using flatMap_fixed_getElem 4 (fun r : ParseRec => [r.tok, r.endPos, r.node, r.isForm]) (fun _ => rfl) P.parse hj (k := 0) (by omega)
    · dsimp only [dagP]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetP _ (by omega)]
      simpa [lP] using flatMap_fixed_getElem 4 (fun r : ParseRec => [r.tok, r.endPos, r.node, r.isForm]) (fun _ => rfl) P.parse hj (k := 1) (by omega)
    · dsimp only [dagP]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetP _ (by omega)]
      simpa [lP] using flatMap_fixed_getElem 4 (fun r : ParseRec => [r.tok, r.endPos, r.node, r.isForm]) (fun _ => rfl) P.parse hj (k := 2) (by omega)
    · dsimp only [dagP]; simp only [foundation_ofNat_nat]; rw [Nat.add_assoc, hgetP _ (by omega)]
      simpa [lP] using flatMap_fixed_getElem 4 (fun r : ParseRec => [r.tok, r.endPos, r.node, r.isForm]) (fun _ => rfl) P.parse hj (k := 3) (by omega)
  · intro j hj; dsimp only [dagH]; rw [hgetH j (by omega)]; simp [lH]
  · intro j hj; dsimp only [dagDH]; rw [hgetD j (by omega)]; simp [lD]
  · intro k hk; dsimp only [dagP32]; rw [hgetPow k (by omega)]; simp [lPow]

/-! #### 5.2 Forward & Backward Adequacy Lemmas on `ℕ` -/

private lemma isMaxV_nat_iff (m x y : ℕ) : IsMaxV m x y ↔ m = max x y := by
  simp only [IsMaxV, foundation_le_nat_iff]; omega

private lemma isMinV_nat_iff (m x y : ℕ) : IsMinV m x y ↔ m = min x y := by
  simp only [IsMinV, foundation_le_nat_iff]; omega

private lemma flipTokRelV_nat_iff (t ft : ℕ) : FlipTokRelV t ft ↔ ft = flipTok t := by
  simp only [FlipTokRelV, foundation_ofNat_nat]
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
    simp [flipTok]

private lemma flipTok_lt_17 {t : ℕ} (ht : t ≤ 16) : flipTok t < 17 := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | decide | omega

private lemma flipTok_mem_range {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 16) :
    1 ≤ flipTok t ∧ flipTok t ≤ 16 := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | decide | omega

private lemma horner_seg_eq (parse : List ParseRec) {j e : ℕ} (hje : j ≤ e) (he : e ≤ parse.length) :
    encodeTokens ((parse.drop j).map ParseRec.tok) =
      encodeTokens (((parse.drop j).take (e - j)).map ParseRec.tok) +
        32 ^ (e - j) * encodeTokens ((parse.drop e).map ParseRec.tok) := by
  have hsp : parse.drop j = (parse.drop j).take (e - j) ++ parse.drop e := by
    conv_lhs => rw [← List.take_append_drop (e - j) (parse.drop j)]
    rw [List.drop_drop, show j + (e - j) = e by omega]
  have hlen : (((parse.drop j).take (e - j)).map ParseRec.tok).length = e - j := by
    simp; omega
  conv_lhs => rw [hsp]
  rw [List.map_append, encodeTokens_append, hlen]; rfl

private lemma horner_dual_seg_eq (parse : List ParseRec) {j e : ℕ} (hje : j ≤ e) (he : e ≤ parse.length) :
    encodeTokens (((parse.drop j).map ParseRec.tok).map flipTok) =
      encodeTokens ((((parse.drop j).take (e - j)).map ParseRec.tok).map flipTok) +
        32 ^ (e - j) * encodeTokens (((parse.drop e).map ParseRec.tok).map flipTok) := by
  have hsp : parse.drop j = (parse.drop j).take (e - j) ++ parse.drop e := by
    conv_lhs => rw [← List.take_append_drop (e - j) (parse.drop j)]
    rw [List.drop_drop, show j + (e - j) = e by omega]
  have hlen : ((((parse.drop j).take (e - j)).map ParseRec.tok).map flipTok).length = e - j := by
    simp; omega
  conv_lhs => rw [hsp]
  rw [List.map_append, List.map_append, encodeTokens_append, hlen]; rfl

private lemma take_cost_succ (ts : List TermRec) {i : ℕ} (hi : i < ts.length) :
    ((ts.take (i + 1)).map TermRec.cost).sum =
      ((ts.take i).map TermRec.cost).sum + ts[i].cost := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

lemma termRecOk_iff_V {terms : List TermRec} {c d : ℕ}
    (hT : ∀ i (hi : i < terms.length),
      dagT c d i 0 = terms[i].tag ∧ dagT c d i 1 = terms[i].a1 ∧
      dagT c d i 2 = terms[i].a2 ∧ dagT c d i 3 = terms[i].minBv ∧
      dagT c d i 4 = terms[i].pos)
    {i : ℕ} (hi : i < terms.length) :
    termRecOk terms i = true ↔ TermRecOkV (V := ℕ) c d i := by
  obtain ⟨htag, ha1, ha2, hmb, hpos⟩ := hT i hi
  simp only [termRecOk, List.getElem?_eq_getElem hi, TermRecOkV,
    foundation_ofNat_nat, htag, ha1, ha2, hmb, hpos]
  rcases h : terms[i].tag with _ | _ | _ | _ | _ | _ | _
  · simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
  · simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.reduceAdd, Nat.reduceEqDiff,
      false_or, or_false, true_and, false_and, and_assoc]
    by_cases h0 : terms[i].a1 = 0 <;> simp [h0]
  · simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_eq_zero_iff, false_or, false_and,
      or_false, true_and, Nat.reduceEqDiff]
    constructor
    · rintro ⟨⟨hl, hr⟩, hb⟩
      rw [List.getElem?_eq_getElem (lt_trans hl hi), List.getElem?_eq_getElem (lt_trans hr hi)] at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨_, _, _, hmb1, hpos1⟩ := hT _ (lt_trans hl hi)
      obtain ⟨_, _, _, hmb2, hpos2⟩ := hT _ (lt_trans hr hi)
      exact ⟨hl, hr, (isMaxV_nat_iff _ _ _).mpr (by rw [hmb1, hmb2]; exact hb.1),
        (isMinV_nat_iff _ _ _).mpr (by rw [hpos1, hpos2]; exact hb.2)⟩
    · rintro ⟨hl, hr, hmax, hmin⟩
      refine ⟨⟨hl, hr⟩, ?_⟩
      rw [List.getElem?_eq_getElem (lt_trans hl hi), List.getElem?_eq_getElem (lt_trans hr hi)]
      obtain ⟨_, _, _, hmb1, hpos1⟩ := hT _ (lt_trans hl hi)
      obtain ⟨_, _, _, hmb2, hpos2⟩ := hT _ (lt_trans hr hi)
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨by rw [← hmb1, ← hmb2]; exact (isMaxV_nat_iff _ _ _).mp hmax,
        by rw [← hpos1, ← hpos2]; exact (isMinV_nat_iff _ _ _).mp hmin⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_eq_zero_iff, false_or, false_and,
      or_false, true_and, Nat.reduceEqDiff]
    constructor
    · rintro ⟨⟨hl, hr⟩, hb⟩
      rw [List.getElem?_eq_getElem (lt_trans hl hi), List.getElem?_eq_getElem (lt_trans hr hi)] at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨_, _, _, hmb1, hpos1⟩ := hT _ (lt_trans hl hi)
      obtain ⟨_, _, _, hmb2, hpos2⟩ := hT _ (lt_trans hr hi)
      exact ⟨hl, hr, (isMaxV_nat_iff _ _ _).mpr (by rw [hmb1, hmb2]; exact hb.1),
        (isMinV_nat_iff _ _ _).mpr (by rw [hpos1, hpos2]; exact hb.2)⟩
    · rintro ⟨hl, hr, hmax, hmin⟩
      refine ⟨⟨hl, hr⟩, ?_⟩
      rw [List.getElem?_eq_getElem (lt_trans hl hi), List.getElem?_eq_getElem (lt_trans hr hi)]
      obtain ⟨_, _, _, hmb1, hpos1⟩ := hT _ (lt_trans hl hi)
      obtain ⟨_, _, _, hmb2, hpos2⟩ := hT _ (lt_trans hr hi)
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨by rw [← hmb1, ← hmb2]; exact (isMaxV_nat_iff _ _ _).mp hmax,
        by rw [← hpos1, ← hpos2]; exact (isMinV_nat_iff _ _ _).mp hmin⟩
  · simp

private lemma isBallBody_iff_V {terms : List TermRec} {forms : List FormRec} {c d offF : ℕ}
    (hT : ∀ i (hi : i < terms.length),
      dagT c d i 0 = terms[i].tag ∧ dagT c d i 1 = terms[i].a1 ∧
      dagT c d i 2 = terms[i].a2 ∧ dagT c d i 3 = terms[i].minBv ∧
      dagT c d i 4 = terms[i].pos)
    (hF : ∀ i (hi : i < forms.length),
      dagF c d offF i 0 = forms[i].tag ∧ dagF c d offF i 1 = forms[i].a1 ∧
      dagF c d offF i 2 = forms[i].a2 ∧ dagF c d offF i 3 = forms[i].bv ∧
      dagF c d offF i 4 = forms[i].neg ∧ dagF c d offF i 5 = forms[i].sr ∧
      dagF c d offF i 6 = forms[i].pr)
    {body : ℕ} (hb : body < forms.length) :
    isBallBody terms forms body = true ↔
      IsBallBodyV (V := ℕ) c d terms.length forms.length offF body := by
  obtain ⟨hbt, hba1, hba2, _, _, _, _⟩ := hF body hb
  simp only [isBallBody, List.getElem?_eq_getElem hb, IsBallBodyV,
    foundation_ofNat_nat, hbt, hba1, hba2]
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ht7, hrest⟩ := h
    cases h1 : forms[forms[body].a1]? with
    | none => rw [h1] at hrest; cases hrest
    | some fl =>
      cases h2 : forms[forms[body].a2]? with
      | none => rw [h1, h2] at hrest; cases hrest
      | some fr =>
        have hlt1 : forms[body].a1 < forms.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
        have hlt2 : forms[body].a2 < forms.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
        rw [List.getElem?_eq_getElem hlt1] at h1; cases h1
        rw [List.getElem?_eq_getElem hlt2] at h2; cases h2
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hrest
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨⟨hflt, hsr⟩, hpr⟩, htrest⟩ := hrest
        obtain ⟨hflt', hfla1', hfla2', _, _, _, _⟩ := hF _ hlt1
        obtain ⟨_, _, _, _, _, hfrsr', hfrpr'⟩ := hF _ hlt2
        cases ht0 : terms[forms[forms[body].a1].a1]? with
        | none => rw [ht0] at htrest; cases htrest
        | some t0 =>
          cases ht1 : terms[forms[forms[body].a1].a2]? with
          | none => rw [ht0, ht1] at htrest; cases htrest
          | some t1 =>
            have htlt0 : forms[forms[body].a1].a1 < terms.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at ht0; cases ht0
            have htlt1 : forms[forms[body].a1].a2 < terms.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at ht1; cases ht1
            rw [List.getElem?_eq_getElem htlt0] at ht0; cases ht0
            rw [List.getElem?_eq_getElem htlt1] at ht1; cases ht1
            rw [List.getElem?_eq_getElem htlt0, List.getElem?_eq_getElem htlt1] at htrest
            simp only [Bool.and_eq_true, beq_iff_eq] at htrest
            obtain ⟨ht0t, ht0a, _, _, _⟩ := hT _ htlt0
            obtain ⟨_, _, _, _, ht1p⟩ := hT _ htlt1
            exact ⟨ht7, hlt1, hlt2, by rw [hflt']; exact hflt, by rw [hfrsr']; exact hsr,
              by rw [hfrpr']; exact hpr, by rw [hfla1']; exact htlt0, by rw [hfla2']; exact htlt1,
              by rw [hfla1', ht0t]; exact htrest.1.1, by rw [hfla1', ht0a]; exact htrest.1.2,
              by rw [hfla2', ht1p]; exact htrest.2⟩
  · rintro ⟨ht7, hlt1, hlt2, hflt, hsr, hpr, htlt0, htlt1, ht0t, ht0a, ht1p⟩
    obtain ⟨hflt', hfla1', hfla2', _, _, _, _⟩ := hF _ hlt1
    obtain ⟨_, _, _, _, _, hfrsr', hfrpr'⟩ := hF _ hlt2
    rw [hfla1'] at htlt0 ht0t ht0a; rw [hfla2'] at htlt1 ht1p
    obtain ⟨ht0t', ht0a', _, _, _⟩ := hT _ htlt0
    obtain ⟨_, _, _, _, ht1p'⟩ := hT _ htlt1
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    dsimp only
    rw [List.getElem?_eq_getElem htlt0, List.getElem?_eq_getElem htlt1]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨ht7, ⟨⟨by rw [← hflt']; exact hflt, by rw [← hfrsr']; exact hsr⟩,
      by rw [← hfrpr']; exact hpr⟩,
      ⟨by rw [← ht0t']; exact ht0t, by rw [← ht0a']; exact ht0a⟩,
      by rw [← ht1p']; exact ht1p⟩

private lemma isBexBody_iff_V {terms : List TermRec} {forms : List FormRec} {c d offF : ℕ}
    (hT : ∀ i (hi : i < terms.length),
      dagT c d i 0 = terms[i].tag ∧ dagT c d i 1 = terms[i].a1 ∧
      dagT c d i 2 = terms[i].a2 ∧ dagT c d i 3 = terms[i].minBv ∧
      dagT c d i 4 = terms[i].pos)
    (hF : ∀ i (hi : i < forms.length),
      dagF c d offF i 0 = forms[i].tag ∧ dagF c d offF i 1 = forms[i].a1 ∧
      dagF c d offF i 2 = forms[i].a2 ∧ dagF c d offF i 3 = forms[i].bv ∧
      dagF c d offF i 4 = forms[i].neg ∧ dagF c d offF i 5 = forms[i].sr ∧
      dagF c d offF i 6 = forms[i].pr)
    {body : ℕ} (hb : body < forms.length) :
    isBexBody terms forms body = true ↔
      IsBexBodyV (V := ℕ) c d terms.length forms.length offF body := by
  obtain ⟨hbt, hba1, hba2, _, _, _, _⟩ := hF body hb
  simp only [isBexBody, List.getElem?_eq_getElem hb, IsBexBodyV,
    foundation_ofNat_nat, hbt, hba1, hba2]
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ht6, hrest⟩ := h
    cases h1 : forms[forms[body].a1]? with
    | none => rw [h1] at hrest; cases hrest
    | some fl =>
      cases h2 : forms[forms[body].a2]? with
      | none => rw [h1, h2] at hrest; cases hrest
      | some fr =>
        have hlt1 : forms[body].a1 < forms.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
        have hlt2 : forms[body].a2 < forms.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at h2; cases h2
        rw [List.getElem?_eq_getElem hlt1] at h1; cases h1
        rw [List.getElem?_eq_getElem hlt2] at h2; cases h2
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hrest
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨⟨hflt, hsr⟩, hpr⟩, htrest⟩ := hrest
        obtain ⟨hflt', hfla1', hfla2', _, _, _, _⟩ := hF _ hlt1
        obtain ⟨_, _, _, _, _, hfrsr', hfrpr'⟩ := hF _ hlt2
        cases ht0 : terms[forms[forms[body].a1].a1]? with
        | none => rw [ht0] at htrest; cases htrest
        | some t0 =>
          cases ht1 : terms[forms[forms[body].a1].a2]? with
          | none => rw [ht0, ht1] at htrest; cases htrest
          | some t1 =>
            have htlt0 : forms[forms[body].a1].a1 < terms.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at ht0; cases ht0
            have htlt1 : forms[forms[body].a1].a2 < terms.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at ht1; cases ht1
            rw [List.getElem?_eq_getElem htlt0] at ht0; cases ht0
            rw [List.getElem?_eq_getElem htlt1] at ht1; cases ht1
            rw [List.getElem?_eq_getElem htlt0, List.getElem?_eq_getElem htlt1] at htrest
            simp only [Bool.and_eq_true, beq_iff_eq] at htrest
            obtain ⟨ht0t, ht0a, _, _, _⟩ := hT _ htlt0
            obtain ⟨_, _, _, _, ht1p⟩ := hT _ htlt1
            exact ⟨ht6, hlt1, hlt2, by rw [hflt']; exact hflt, by rw [hfrsr']; exact hsr,
              by rw [hfrpr']; exact hpr, by rw [hfla1']; exact htlt0, by rw [hfla2']; exact htlt1,
              by rw [hfla1', ht0t]; exact htrest.1.1, by rw [hfla1', ht0a]; exact htrest.1.2,
              by rw [hfla2', ht1p]; exact htrest.2⟩
  · rintro ⟨ht6, hlt1, hlt2, hflt, hsr, hpr, htlt0, htlt1, ht0t, ht0a, ht1p⟩
    obtain ⟨hflt', hfla1', hfla2', _, _, _, _⟩ := hF _ hlt1
    obtain ⟨_, _, _, _, _, hfrsr', hfrpr'⟩ := hF _ hlt2
    rw [hfla1'] at htlt0 ht0t ht0a; rw [hfla2'] at htlt1 ht1p
    obtain ⟨ht0t', ht0a', _, _, _⟩ := hT _ htlt0
    obtain ⟨_, _, _, _, ht1p'⟩ := hT _ htlt1
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
    dsimp only
    rw [List.getElem?_eq_getElem htlt0, List.getElem?_eq_getElem htlt1]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨ht6, ⟨⟨by rw [← hflt']; exact hflt, by rw [← hfrsr']; exact hsr⟩,
      by rw [← hfrpr']; exact hpr⟩,
      ⟨by rw [← ht0t']; exact ht0t, by rw [← ht0a']; exact ht0a⟩,
      by rw [← ht1p']; exact ht1p⟩

lemma formStructOk_iff_V {terms : List TermRec} {forms : List FormRec} {c d offF : ℕ}
    (hT : ∀ i (hi : i < terms.length),
      dagT c d i 0 = terms[i].tag ∧ dagT c d i 1 = terms[i].a1 ∧
      dagT c d i 2 = terms[i].a2 ∧ dagT c d i 3 = terms[i].minBv ∧
      dagT c d i 4 = terms[i].pos)
    (hF : ∀ i (hi : i < forms.length),
      dagF c d offF i 0 = forms[i].tag ∧ dagF c d offF i 1 = forms[i].a1 ∧
      dagF c d offF i 2 = forms[i].a2 ∧ dagF c d offF i 3 = forms[i].bv ∧
      dagF c d offF i 4 = forms[i].neg ∧ dagF c d offF i 5 = forms[i].sr ∧
      dagF c d offF i 6 = forms[i].pr)
    {i : ℕ} (hi : i < forms.length) :
    formStructOk terms forms i = true ↔
      FormStructOkV (V := ℕ) c d terms.length forms.length offF i := by
  obtain ⟨htag, ha1, ha2, hbv, hneg, hsr, hpr⟩ := hF i hi
  simp only [formStructOk, List.getElem?_eq_getElem hi, FormStructOkV,
    foundation_ofNat_nat, foundation_le_nat_iff,
    htag, ha1, ha2, hbv, hneg, hsr, hpr, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨hbv', hneg'⟩, hrest⟩ => ⟨hbv', hneg', ?_⟩,
    fun ⟨hbv', hneg', hrest⟩ => ⟨⟨hbv', hneg'⟩, ?_⟩⟩
  · rcases h : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [h, Nat.reduceAdd, Nat.reduceEqDiff, or_true, false_or, or_false,
        true_and, false_and] at hrest ⊢
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest; tauto
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest; tauto
    all_goals first
    | ( simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨hl, hr⟩, hs⟩, hp⟩, hb⟩ := hrest
        rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨_, _, _, h1, _⟩ := hT _ hl; obtain ⟨_, _, _, h2, _⟩ := hT _ hr
        exact ⟨hl, hr, hs, hp, by rw [h1]; exact hb.1, by rw [h2]; exact hb.2⟩ )
    | ( simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨⟨hl, hr⟩, hb⟩ := hrest
        rw [List.getElem?_eq_getElem (lt_trans hl hi), List.getElem?_eq_getElem (lt_trans hr hi)] at hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨_, _, _, hbv1, _, hsr1, hpr1⟩ := hF _ (lt_trans hl hi)
        obtain ⟨_, _, _, hbv2, _, hsr2, hpr2⟩ := hF _ (lt_trans hr hi)
        exact ⟨hl, hr, by rw [hbv1]; exact hb.1.1.1, by rw [hbv2]; exact hb.1.1.2,
          (isMaxV_nat_iff _ _ _).mpr (by rw [hsr1, hsr2]; exact hb.1.2),
          (isMaxV_nat_iff _ _ _).mpr (by rw [hpr1, hpr2]; exact hb.2)⟩ )
    | ( simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
        obtain ⟨⟨hl, ha2z⟩, hb⟩ := hrest
        rw [List.getElem?_eq_getElem (lt_trans hl hi)] at hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨_, _, _, hbv1, _, hsr1, hpr1⟩ := hF _ (lt_trans hl hi)
        refine ⟨hl, ha2z, by rw [hbv1]; exact hb.1, ?_⟩
        first
        | ( split_ifs at hb with hisb
            · simp only [Bool.and_eq_true, beq_iff_eq] at hb
              exact Or.inl ⟨(isBallBody_iff_V hT hF (lt_trans hl hi)).mp hisb, hb.2.1, hb.2.2⟩
            · simp only [Bool.and_eq_true, beq_iff_eq] at hb
              obtain ⟨_, hpr_eq, hsr_eq⟩ := hb
              refine Or.inr ⟨fun h' => hisb ((isBallBody_iff_V hT hF (lt_trans hl hi)).mpr h'),
                (isMaxV_nat_iff _ _ _).mpr (by rw [hpr1]; exact hpr_eq), by rw [hpr_eq]; exact hsr_eq⟩ )
        | ( split_ifs at hb with hisb
            · simp only [Bool.and_eq_true, beq_iff_eq] at hb
              exact Or.inl ⟨(isBexBody_iff_V hT hF (lt_trans hl hi)).mp hisb, hb.2.1, hb.2.2⟩
            · simp only [Bool.and_eq_true, beq_iff_eq] at hb
              obtain ⟨_, hsr_eq, hpr_eq⟩ := hb
              refine Or.inr ⟨fun h' => hisb ((isBexBody_iff_V hT hF (lt_trans hl hi)).mpr h'),
                (isMaxV_nat_iff _ _ _).mpr (by rw [hsr1]; exact hsr_eq), by rw [hsr_eq]; exact hpr_eq⟩ ) )
    | cases hrest
  · rcases h : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [h, Nat.reduceAdd, Nat.reduceEqDiff, or_true, false_or, or_false,
        true_and, false_and] at hrest ⊢
    · simp only [Bool.and_eq_true, beq_iff_eq]; tauto
    · simp only [Bool.and_eq_true, beq_iff_eq]; tauto
    all_goals first
    | ( obtain ⟨hl, hr, hs, hp, h1, h2⟩ := hrest
        obtain ⟨_, _, _, ht1, _⟩ := hT _ hl; obtain ⟨_, _, _, ht2, _⟩ := hT _ hr
        rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨⟨⟨hl, hr⟩, hs⟩, hp⟩, by rw [← ht1]; exact h1, by rw [← ht2]; exact h2⟩ )
    | ( obtain ⟨hl, hr, hb1, hb2, hm1, hm2⟩ := hrest
        obtain ⟨_, _, _, hbv1, _, hsr1, hpr1⟩ := hF _ (lt_trans hl hi)
        obtain ⟨_, _, _, hbv2, _, hsr2, hpr2⟩ := hF _ (lt_trans hr hi)
        rw [List.getElem?_eq_getElem (lt_trans hl hi), List.getElem?_eq_getElem (lt_trans hr hi)]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨hl, hr⟩, ⟨⟨⟨by rw [← hbv1]; exact hb1, by rw [← hbv2]; exact hb2⟩,
          by rw [← hsr1, ← hsr2]; exact (isMaxV_nat_iff _ _ _).mp hm1⟩,
          by rw [← hpr1, ← hpr2]; exact (isMaxV_nat_iff _ _ _).mp hm2⟩⟩ )
    | ( obtain ⟨hl, ha2z, hbv1, hq⟩ := hrest
        obtain ⟨_, _, _, hbv', _, hsr', hpr'⟩ := hF _ (lt_trans hl hi)
        rw [List.getElem?_eq_getElem (lt_trans hl hi)]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨hl, ha2z⟩, by rw [← hbv']; exact hbv1, ?_⟩
        first
        | ( split_ifs with hisb
            · simp only [Bool.and_eq_true, beq_iff_eq]
              rcases hq with ⟨_, hs, hp⟩ | ⟨hn, _, _⟩
              · exact ⟨hs, hp⟩
              · exact absurd ((isBallBody_iff_V hT hF (lt_trans hl hi)).mp hisb) hn
            · simp only [Bool.and_eq_true, beq_iff_eq]
              rcases hq with ⟨hb, _, _⟩ | ⟨_, hm, hsr_eq⟩
              · exact absurd ((isBallBody_iff_V hT hF (lt_trans hl hi)).mpr hb) hisb
              · have hm' := (isMaxV_nat_iff _ _ _).mp hm; rw [hpr'] at hm'
                exact ⟨hm', by rw [← hm']; exact hsr_eq⟩ )
        | ( split_ifs with hisb
            · simp only [Bool.and_eq_true, beq_iff_eq]
              rcases hq with ⟨_, hs, hp⟩ | ⟨hn, _, _⟩
              · exact ⟨hs, hp⟩
              · exact absurd ((isBexBody_iff_V hT hF (lt_trans hl hi)).mp hisb) hn
            · simp only [Bool.and_eq_true, beq_iff_eq]
              rcases hq with ⟨hb, _, _⟩ | ⟨_, hm, hpr_eq⟩
              · exact absurd ((isBexBody_iff_V hT hF (lt_trans hl hi)).mpr hb) hisb
              · have hm' := (isMaxV_nat_iff _ _ _).mp hm; rw [hsr'] at hm'
                exact ⟨hm', by rw [← hm']; exact hpr_eq⟩ ) )

lemma formNegOk_iff_V {forms : List FormRec} {c d offF : ℕ}
    (hF : ∀ i (hi : i < forms.length),
      dagF c d offF i 0 = forms[i].tag ∧ dagF c d offF i 1 = forms[i].a1 ∧
      dagF c d offF i 2 = forms[i].a2 ∧ dagF c d offF i 3 = forms[i].bv ∧
      dagF c d offF i 4 = forms[i].neg ∧ dagF c d offF i 5 = forms[i].sr ∧
      dagF c d offF i 6 = forms[i].pr)
    {i : ℕ} (hi : i < forms.length) :
    formNegOk forms i = true ↔ FormNegOkV (V := ℕ) c d forms.length offF i := by
  obtain ⟨htag, ha1, ha2, hbv, hneg, hsr, hpr⟩ := hF i hi
  simp only [formNegOk, List.getElem?_eq_getElem hi, FormNegOkV,
    foundation_ofNat_nat,
    htag, ha1, ha2, hbv, hneg, hsr, hpr]
  by_cases hn : forms[i].neg < forms.length
  · rw [List.getElem?_eq_getElem hn]
    obtain ⟨hnt, hna1, hna2, hnbv, hnneg, hnsr, hnpr⟩ := hF _ hn
    simp only [hn, true_and, hnt, hna1, hna2, hnbv, hnneg, hnsr, hnpr, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rcases h : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [h, Nat.reduceAdd, Nat.reduceEqDiff, false_or, or_false,
          true_and, false_and] at hrest ⊢
      all_goals first
      | ( simp only [Bool.and_eq_true, beq_iff_eq] at hrest; tauto )
      | ( simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨hnt', hchild⟩ := hrest
          cases hf1 : forms[forms[i].a1]? with
          | none => rw [hf1] at hchild; cases hchild
          | some fl =>
            cases hf2 : forms[forms[i].a2]? with
            | none => rw [hf1, hf2] at hchild; cases hchild
            | some fr =>
              have h1l : forms[i].a1 < forms.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hf1; cases hf1
              have h2l : forms[i].a2 < forms.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hf2; cases hf2
              rw [List.getElem?_eq_getElem h1l] at hf1; cases hf1
              rw [List.getElem?_eq_getElem h2l] at hf2; cases hf2
              rw [List.getElem?_eq_getElem h1l, List.getElem?_eq_getElem h2l] at hchild
              simp only [Bool.and_eq_true, beq_iff_eq] at hchild
              obtain ⟨_, _, _, _, hfn1, _, _⟩ := hF _ h1l
              obtain ⟨_, _, _, _, hfn2, _, _⟩ := hF _ h2l
              exact ⟨hnt', h1l, h2l, by rw [hfn1]; exact hchild.1, by rw [hfn2]; exact hchild.2⟩ )
      | ( simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨hnt', hchild⟩ := hrest
          cases hf1 : forms[forms[i].a1]? with
          | none => rw [hf1] at hchild; cases hchild
          | some fb =>
            have h1l : forms[i].a1 < forms.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hf1; cases hf1
            rw [List.getElem?_eq_getElem h1l] at hf1; cases hf1
            rw [List.getElem?_eq_getElem h1l] at hchild
            simp only [beq_iff_eq] at hchild
            obtain ⟨_, _, _, _, hfn1, _, _⟩ := hF _ h1l
            exact ⟨hnt', h1l, by rw [hfn1]; exact hchild⟩ )
      | cases hrest
    · rintro ⟨h1, h2, h3, h4, hrest⟩
      refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
      rcases h : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [h, Nat.reduceAdd, Nat.reduceEqDiff, false_or, or_false,
          true_and, false_and] at hrest ⊢
      all_goals first
      | ( simp only [Bool.and_eq_true, beq_iff_eq]; tauto )
      | ( obtain ⟨hnt', h1l, h2l, he1, he2⟩ := hrest
          obtain ⟨_, _, _, _, hfn1, _, _⟩ := hF _ h1l
          obtain ⟨_, _, _, _, hfn2, _, _⟩ := hF _ h2l
          rw [List.getElem?_eq_getElem h1l, List.getElem?_eq_getElem h2l]
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hnt', by rw [← hfn1]; exact he1, by rw [← hfn2]; exact he2⟩ )
      | ( obtain ⟨hnt', h1l, he1⟩ := hrest
          obtain ⟨_, _, _, _, hfn1, _, _⟩ := hF _ h1l
          rw [List.getElem?_eq_getElem h1l]
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hnt', by rw [← hfn1]; exact he1⟩ )
  · rw [List.getElem?_eq_none (by omega)]
    simp [hn]

private lemma rwChildMatchV_iff {rws : List RwRec} {c d offR : ℕ}
    (hR : ∀ e (he : e < rws.length),
      dagR c d offR e 0 = rws[e].isForm ∧ dagR c d offR e 1 = rws[e].kind ∧
      dagR c d offR e 2 = rws[e].tIdx ∧ dagR c d offR e 3 = rws[e].depth ∧
      dagR c d offR e 4 = rws[e].src ∧ dagR c d offR e 5 = rws[e].dst ∧
      dagR c d offR e 6 = rws[e].c1 ∧ dagR c d offR e 7 = rws[e].c2)
    {childIdx : ℕ} (hc : childIdx < rws.length) (w k ti dep s dt : ℕ) :
    RwChildMatchV (V := ℕ) c d offR w k ti dep s dt childIdx ↔
      rws[childIdx].isForm = w ∧ rws[childIdx].kind = k ∧ rws[childIdx].tIdx = ti ∧
      rws[childIdx].depth = dep ∧ rws[childIdx].src = s ∧ rws[childIdx].dst = dt := by
  obtain ⟨h0, h1, h2, h3, h4, h5, _, _⟩ := hR childIdx hc
  simp [RwChildMatchV, h0, h1, h2, h3, h4, h5]

lemma rwRecOk_iff_V {terms : List TermRec} {forms : List FormRec} {rws : List RwRec}
    {c d offF offR : ℕ}
    (hT : ∀ i (hi : i < terms.length),
      dagT c d i 0 = terms[i].tag ∧ dagT c d i 1 = terms[i].a1 ∧
      dagT c d i 2 = terms[i].a2 ∧ dagT c d i 3 = terms[i].minBv ∧
      dagT c d i 4 = terms[i].pos)
    (hF : ∀ i (hi : i < forms.length),
      dagF c d offF i 0 = forms[i].tag ∧ dagF c d offF i 1 = forms[i].a1 ∧
      dagF c d offF i 2 = forms[i].a2 ∧ dagF c d offF i 3 = forms[i].bv ∧
      dagF c d offF i 4 = forms[i].neg ∧ dagF c d offF i 5 = forms[i].sr ∧
      dagF c d offF i 6 = forms[i].pr)
    (hR : ∀ e (he : e < rws.length),
      dagR c d offR e 0 = rws[e].isForm ∧ dagR c d offR e 1 = rws[e].kind ∧
      dagR c d offR e 2 = rws[e].tIdx ∧ dagR c d offR e 3 = rws[e].depth ∧
      dagR c d offR e 4 = rws[e].src ∧ dagR c d offR e 5 = rws[e].dst ∧
      dagR c d offR e 6 = rws[e].c1 ∧ dagR c d offR e 7 = rws[e].c2)
    {e : ℕ} (he : e < rws.length) :
    rwRecOk terms forms rws e = true ↔
      RwRecOkV (V := ℕ) c d terms.length forms.length offF offR e := by
  obtain ⟨hif, hkind, htidx, hdep, hsrc, hdst, hc1, hc2⟩ := hR e he
  simp only [rwRecOk, List.getElem?_eq_getElem he, RwRecOkV,
    foundation_ofNat_nat, foundation_le_nat_iff,
    hif, hkind, htidx, hdep, hsrc, hdst, hc1, hc2, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have htidx_iff :
      ((match rws[e].kind with
        | 0 => decide (rws[e].tIdx < terms.length) &&
               match terms[rws[e].tIdx]? with | some tt => tt.minBv == 0 | none => false
        | _ => rws[e].tIdx == 0) = true) ↔
      ((rws[e].kind = 0 ∧ rws[e].tIdx < terms.length ∧ dagT c d rws[e].tIdx 3 = 0) ∨
       (rws[e].kind ≠ 0 ∧ rws[e].tIdx = 0)) := by
    cases hk : rws[e].kind with
    | zero =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      by_cases hlt : rws[e].tIdx < terms.length
      · rw [List.getElem?_eq_getElem hlt]; obtain ⟨_, _, _, hmb, _⟩ := hT _ hlt
        simp [hlt, hmb]
      · rw [List.getElem?_eq_none (by omega)]; simp [hlt]
    | succ _ => simp [beq_iff_eq]
  rw [← htidx_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rcases hifv : rws[e].isForm with _ | _ | _
  · -- isForm = 0
    simp only [true_and, Nat.zero_ne_one, false_and, or_false, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hs : rws[e].src < terms.length <;> by_cases hd : rws[e].dst < terms.length
    · rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hd]
      obtain ⟨hst, hsa1, hsa2, _, _⟩ := hT _ hs
      obtain ⟨hdt, hda1, hda2, _, _⟩ := hT _ hd
      simp only [hs, hd, true_and, hst, hsa1, hsa2, hdt, hda1, hda2]
      rcases hts : terms[rws[e].src].tag with _ | _ | _ | _ | _ | _ | _
      · simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
      · simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
      · simp only [Bool.and_eq_true, beq_iff_eq, Nat.reduceAdd, Nat.reduceEqDiff,
          false_or, or_false, true_and, false_and, and_assoc]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rcases hk : rws[e].kind with _ | _ | _ | _ | _
        · simp only [true_and, Nat.reduceEqDiff, false_and, or_false]
          split_ifs with h1 h2
          · simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨fun h => Or.inl ⟨h1, h⟩, fun h => by rcases h with ⟨_, h⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;> first | exact h | omega⟩
          · simp only [beq_iff_eq]
            exact ⟨fun h => Or.inr (Or.inl ⟨h2, h⟩), fun h => by rcases h with ⟨h', _⟩ | ⟨_, h⟩ | ⟨h', _⟩ <;> first | exact h | omega⟩
          · simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨fun h => Or.inr (Or.inr ⟨by omega, h⟩), fun h => by rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h⟩ <;> first | exact h | omega⟩
        · simp only [Nat.reduceAdd, Nat.reduceEqDiff, false_and, false_or, true_and, or_false]
          split_ifs with h1
          · simp only [Bool.and_eq_true, beq_iff_eq]
            by_cases h1l : terms[rws[e].dst].a1 < terms.length <;>
            by_cases h2l : terms[rws[e].dst].a2 < terms.length
            · rw [List.getElem?_eq_getElem h1l, List.getElem?_eq_getElem h2l]
              obtain ⟨htl0, htl1, _, _, _⟩ := hT _ h1l; obtain ⟨htr0, _, _, _, _⟩ := hT _ h2l
              simp only [Bool.and_eq_true, beq_iff_eq, h1, true_and, ne_eq, not_true_eq_false, false_and, or_false,
                h1l, h2l, htl0, htl1, htr0]
              tauto
            · rw [List.getElem?_eq_getElem h1l, List.getElem?_eq_none (by omega)]
              simp [h1, h2l]
            · rw [List.getElem?_eq_none (by omega)]
              simp [h1, h1l]
            · rw [List.getElem?_eq_none (by omega)]
              simp [h1, h1l]
          · simp [Bool.and_eq_true, beq_iff_eq, h1]
        · simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
        · simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
        · simp [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
          intro _; omega
      · simp only [Bool.and_eq_true, beq_iff_eq, Nat.reduceAdd, Nat.reduceEqDiff,
          false_or, or_false, true_and, false_and, and_assoc]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rcases hk : rws[e].kind with _ | _ | _ | _
        all_goals first
        | ( simp only [Nat.reduceAdd, Nat.reduceEqDiff, false_and, false_or, ne_eq,
              not_false_eq_true, true_and, Bool.and_eq_true, beq_iff_eq]; done )
        | ( simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
            split_ifs with h0 <;> simp [Bool.and_eq_true, beq_iff_eq, h0] )
      all_goals first
      | ( simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.reduceAdd, Nat.reduceEqDiff,
            false_or, false_and, or_false, true_and]
          by_cases h1 : rws[e].c1 < e <;> by_cases h2 : rws[e].c2 < e
          · rw [List.getElem?_eq_getElem (lt_trans h1 he), List.getElem?_eq_getElem (lt_trans h2 he)]
            simp only [h1, h2, true_and, rwChildMatchV_iff hR (lt_trans h1 he),
              rwChildMatchV_iff hR (lt_trans h2 he), Bool.and_eq_true, beq_iff_eq, and_assoc]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2] )
      | ( simp )
    all_goals simp [hs, hd]
  · -- isForm = 1
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, false_and, false_or, true_and, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hs : rws[e].src < forms.length <;> by_cases hd : rws[e].dst < forms.length
    · rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hd]
      obtain ⟨hst, hsa1, hsa2, hsbv, _, _, _⟩ := hF _ hs
      obtain ⟨hdt, hda1, hda2, hdbv, _, _, _⟩ := hF _ hd
      simp only [hs, hd, true_and, hst, hsa1, hsa2, hsbv, hdt, hda1, hda2, hdbv, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hbv', ht_eq⟩, hrest⟩
        have hbv_v : (rws[e].kind = 0 ∧ forms[rws[e].src].bv = rws[e].depth + 1 ∧ forms[rws[e].dst].bv = rws[e].depth) ∨
           (rws[e].kind = 1 ∧ forms[rws[e].src].bv = rws[e].depth + 1 ∧ forms[rws[e].dst].bv = rws[e].depth + 1) ∨
           ((rws[e].kind = 2 ∨ rws[e].kind = 3) ∧ forms[rws[e].src].bv = rws[e].depth ∧ forms[rws[e].dst].bv = rws[e].depth + 1) := by
          rcases hk : rws[e].kind with _ | _ | _ | _ | _ <;> simp [hk, Bool.and_eq_true, beq_iff_eq] at hbv' ⊢
          all_goals first | exact hbv' | omega
        refine ⟨hbv_v, ht_eq, ?_⟩
        rcases hfs : forms[rws[e].src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [hfs, Nat.reduceAdd, Nat.reduceEqDiff, or_true, false_or, or_false,
            true_and, false_and] at hrest ⊢
        · simp only [Bool.and_eq_true, beq_iff_eq] at hrest; exact hrest
        · simp only [Bool.and_eq_true, beq_iff_eq] at hrest; exact hrest
        all_goals first
        | ( simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
            obtain ⟨⟨h1, h2⟩, hb⟩ := hrest
            rw [List.getElem?_eq_getElem (lt_trans h1 he), List.getElem?_eq_getElem (lt_trans h2 he)] at hb
            simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hb
            obtain ⟨m1, m2, m3, m4, m5, m6, n1, n2, n3, n4, n5, n6⟩ := hb
            exact ⟨h1, h2, (rwChildMatchV_iff hR (lt_trans h1 he) ..).mpr ⟨m1, m2, m3, m4, m5, m6⟩,
              (rwChildMatchV_iff hR (lt_trans h2 he) ..).mpr ⟨n1, n2, n3, n4, n5, n6⟩⟩ )
        | ( simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
            obtain ⟨⟨h1, h2⟩, hb⟩ := hrest
            rw [List.getElem?_eq_getElem (lt_trans h1 he)] at hb
            simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hb
            obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hb
            exact ⟨h1, h2, (rwChildMatchV_iff hR (lt_trans h1 he) ..).mpr ⟨m1, m2, m3, m4, m5, m6⟩⟩ )
        | cases hrest
      · rintro ⟨hbv_v, ht_eq, hrest⟩
        have hbv' : (match rws[e].kind with
            | 0 => forms[rws[e].src].bv == rws[e].depth + 1 && forms[rws[e].dst].bv == rws[e].depth
            | 1 => forms[rws[e].src].bv == rws[e].depth + 1 && forms[rws[e].dst].bv == rws[e].depth + 1
            | _ => forms[rws[e].src].bv == rws[e].depth && forms[rws[e].dst].bv == rws[e].depth + 1) = true := by
          rcases hbv_v with ⟨hk, h1, h2⟩ | ⟨hk, h1, h2⟩ | ⟨hk | hk, h1, h2⟩ <;>
            simp [hk, h1, h2]
        refine ⟨⟨hbv', ht_eq⟩, ?_⟩
        rcases hfs : forms[rws[e].src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [hfs, Nat.reduceAdd, Nat.reduceEqDiff, or_true, false_or, or_false,
            true_and, false_and] at hrest ⊢
        · simp only [Bool.and_eq_true, beq_iff_eq]; exact hrest
        · simp only [Bool.and_eq_true, beq_iff_eq]; exact hrest
        all_goals first
        | ( obtain ⟨h1, h2, hm1, hm2⟩ := hrest
            rw [List.getElem?_eq_getElem (lt_trans h1 he), List.getElem?_eq_getElem (lt_trans h2 he)]
            rw [rwChildMatchV_iff hR (lt_trans h1 he)] at hm1
            rw [rwChildMatchV_iff hR (lt_trans h2 he)] at hm2
            obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm1
            obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hm2
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
            exact ⟨h1, h2, m1, m2, m3, m4, m5, m6, n1, n2, n3, n4, n5, n6⟩ )
        | ( obtain ⟨h1, h2, hm1⟩ := hrest
            rw [List.getElem?_eq_getElem (lt_trans h1 he)]
            rw [rwChildMatchV_iff hR (lt_trans h1 he)] at hm1
            obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm1
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
            exact ⟨h1, h2, m1, m2, m3, m4, m5, m6⟩ )
    all_goals simp [hs, hd]
  · simp

private lemma parseRecOk_iff_V {terms : List TermRec} {forms : List FormRec} {parse : List ParseRec}
    {c d offF offP : ℕ}
    (hT : ∀ i (hi : i < terms.length),
      dagT c d i 0 = terms[i].tag ∧ dagT c d i 1 = terms[i].a1 ∧
      dagT c d i 2 = terms[i].a2 ∧ dagT c d i 3 = terms[i].minBv ∧
      dagT c d i 4 = terms[i].pos)
    (hF : ∀ i (hi : i < forms.length),
      dagF c d offF i 0 = forms[i].tag ∧ dagF c d offF i 1 = forms[i].a1 ∧
      dagF c d offF i 2 = forms[i].a2 ∧ dagF c d offF i 3 = forms[i].bv ∧
      dagF c d offF i 4 = forms[i].neg ∧ dagF c d offF i 5 = forms[i].sr ∧
      dagF c d offF i 6 = forms[i].pr)
    (hP : ∀ j (hj : j < parse.length),
      dagP c d offP j 0 = parse[j].tok ∧ dagP c d offP j 1 = parse[j].endPos ∧
      dagP c d offP j 2 = parse[j].node ∧ dagP c d offP j 3 = parse[j].isForm)
    {j : ℕ} (hj : j < parse.length) :
    parseRecOk terms forms parse j = true ↔
      ParseRecOkV (V := ℕ) c d terms.length forms.length parse.length offF offP j := by
  rw [parseRecOk_some (List.getElem?_eq_getElem hj)]
  obtain ⟨htok, hend, hnode, hisf⟩ := hP j hj
  simp only [ParseRecOkV, foundation_ofNat_nat, foundation_le_nat_iff,
    htok, hend, hnode, hisf, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨⟨h1, h2⟩, hr⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, hr⟩ => ⟨⟨h1, h2⟩, ?_⟩⟩
  · rcases his : parse[j].isForm with _ | _ | _ <;>
      simp only [his, Nat.reduceAdd, Nat.reduceEqDiff, false_or, or_false,
        true_and, false_and] at hr ⊢
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨hn, hb⟩ := hr
      rw [List.getElem?_eq_getElem hn] at hb
      obtain ⟨hnt, hna1, hna2, _, _⟩ := hT _ hn
      refine ⟨hn, ?_⟩
      simp only [hnt, hna1, hna2]
      rcases htk : parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htk, Nat.reduceAdd, Nat.reduceEqDiff, or_true, false_or, or_false,
          true_and, false_and] at hb ⊢
      · cases hb
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; tauto
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; tauto
      all_goals first
      | ( simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨hj1, hb2⟩ := hb
          rw [List.getElem?_eq_getElem hj1] at hb2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2
          obtain ⟨⟨hp1f, hp1e⟩, hb3⟩ := hb2
          rw [List.getElem?_eq_getElem hp1e] at hb3
          simp only [Bool.and_eq_true, beq_iff_eq] at hb3
          obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
          obtain ⟨_, hp2_e, hp2_n, hp2_f⟩ := hP _ hp1e
          rw [hp1_f, hp1_e, hp1_n, hp2_f, hp2_e, hp2_n]
          exact ⟨hj1, hp1f, hp1e, hb3.1.1.1.1, hb3.1.1.1.2, hb3.1.1.2, hb3.1.2, hb3.2⟩ )
      | ( simp only [Bool.and_eq_true, beq_iff_eq] at hb; tauto )
      | ( simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨hj1, hb2⟩ := hb
          rw [List.getElem?_eq_getElem hj1] at hb2
          simp only [Bool.and_eq_true, beq_iff_eq] at hb2
          obtain ⟨⟨⟨hp1f, hre⟩, htnt⟩, htn1⟩ := hb2
          cases ht1 : terms[parse[j + 1].node]? with
          | none => rw [ht1] at htn1; cases htn1
          | some tn1 =>
            have hn1 : parse[j + 1].node < terms.length := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at ht1; cases ht1
            rw [List.getElem?_eq_getElem hn1] at ht1; cases ht1
            rw [List.getElem?_eq_getElem hn1] at htn1
            simp only [Bool.and_eq_true, beq_iff_eq] at htn1
            obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
            obtain ⟨ht1t, ht1a, _, _, _⟩ := hT _ hn1
            rw [hp1_f, hp1_e, hp1_n, ht1t, ht1a]
            exact ⟨hj1, hp1f, hre, htnt, hn1, htn1.1, htn1.2⟩ )
      | cases hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨hn, hb⟩ := hr
      rw [List.getElem?_eq_getElem hn] at hb
      obtain ⟨hnt, hna1, hna2, _, _, _, _⟩ := hF _ hn
      refine ⟨hn, ?_⟩
      simp only [hnt, hna1, hna2]
      rcases htk : parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htk, Nat.reduceAdd, Nat.reduceEqDiff, or_true, false_or, or_false,
          true_and, false_and, and_false] at hb ⊢
      all_goals try cases hb
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; tauto
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; tauto
      all_goals first
      | ( simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨hj1, hb2⟩ := hb
          rw [List.getElem?_eq_getElem hj1] at hb2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2
          obtain ⟨⟨hp1f, hp1e⟩, hb3⟩ := hb2
          rw [List.getElem?_eq_getElem hp1e] at hb3
          simp only [Bool.and_eq_true, beq_iff_eq] at hb3
          obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
          obtain ⟨_, hp2_e, hp2_n, hp2_f⟩ := hP _ hp1e
          rw [hp1_f, hp1_e, hp1_n, hp2_f, hp2_e, hp2_n]
          exact ⟨hj1, hp1f, hp1e, hb3.1.1.1.1, hb3.1.1.1.2, by omega, hb3.1.2, hb3.2⟩ )
      | ( simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨hj1, hb2⟩ := hb
          rw [List.getElem?_eq_getElem hj1] at hb2
          simp only [Bool.and_eq_true, beq_iff_eq] at hb2
          obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
          rw [hp1_f, hp1_e, hp1_n]
          exact ⟨hj1, hb2.1.1.1, hb2.1.1.2, by omega, hb2.2⟩ )
    · cases hr
  · rcases hr with ⟨his, hn, hb⟩ | ⟨his, hn, hb⟩
    · simp only [his, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.getElem?_eq_getElem hn]
      obtain ⟨hnt, hna1, hna2, _, _⟩ := hT _ hn
      simp only [hnt, hna1, hna2] at hb
      refine ⟨hn, ?_⟩
      rcases hb with ⟨ht, h3, h4⟩ | ⟨ht, h3, h4⟩ | ⟨ht, h3, h4, h5⟩ |
          ⟨ht, hj1, hp1f, hre, htnt, hn1, ht1t, ht1a⟩ |
          ⟨ht | ht, hj1, hp1f, hp1e, hp2f, hre, htnt, ha1, ha2⟩
      · simp [ht, h3, h4]
      · simp [ht, h3, h4]
      · simp [ht, h3, h4, h5]
      · obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
        simp only [hp1_f, hp1_e, hp1_n] at hp1f hre hn1 ht1t ht1a
        obtain ⟨ht1t', ht1a', _, _, _⟩ := hT _ hn1
        simp only [ht1t', ht1a'] at ht1t ht1a
        simp [ht, hj1, List.getElem?_eq_getElem hn1,
          hp1f, hre, htnt, ht1t, ht1a]
      · obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
        simp only [hp1_f, hp1_e, hp1_n] at hp1f hp1e hp2f hre ha1 ha2
        obtain ⟨_, hp2_e, hp2_n, hp2_f⟩ := hP _ hp1e
        simp only [hp2_f, hp2_e, hp2_n] at hp2f hre ha2
        simp [ht, hj1, hp1e,
          hp1f, hp2f, hre, htnt, ha1, ha2]
      · obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
        simp only [hp1_f, hp1_e, hp1_n] at hp1f hp1e hp2f hre ha1 ha2
        obtain ⟨_, hp2_e, hp2_n, hp2_f⟩ := hP _ hp1e
        simp only [hp2_f, hp2_e, hp2_n] at hp2f hre ha2
        simp [ht, hj1, hp1e,
          hp1f, hp2f, hre, htnt, ha1, ha2]
    · simp only [his, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.getElem?_eq_getElem hn]
      obtain ⟨hnt, hna1, hna2, _, _, _, _⟩ := hF _ hn
      simp only [hnt, hna1, hna2] at hb
      refine ⟨hn, ?_⟩
      rcases hb with ⟨ht, h3, h4⟩ | ⟨ht, h3, h4⟩ |
          ⟨ht | ht | ht | ht, hj1, hp1f, hp1e, hp2f, hre, htag, ha1, ha2⟩ |
          ⟨ht | ht, hj1, hp1f, hp1e, hp2f, hre, htag, ha1, ha2⟩ |
          ⟨ht | ht, hj1, hp1f, hre, htag, ha1⟩
      · simp [ht, h3, h4]
      · simp [ht, h3, h4]
      all_goals first
      | ( obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
          simp only [hp1_f, hp1_e, hp1_n] at hp1f hp1e hp2f hre ha1 ha2
          obtain ⟨_, hp2_e, hp2_n, hp2_f⟩ := hP _ hp1e
          simp only [hp2_f, hp2_e, hp2_n] at hp2f hre ha2
          simp [ht, hj1, hp1e,
            hp1f, hp2f, hre, show forms[parse[j].node].tag = parse[j].tok - 7 by omega, ha1, ha2] )
      | ( obtain ⟨_, hp1_e, hp1_n, hp1_f⟩ := hP _ hj1
          simp only [hp1_f, hp1_e, hp1_n] at hp1f hre ha1
          simp [ht, hj1,
            hp1f, hre, show forms[parse[j].node].tag = parse[j].tok - 7 by omega, ha1] )

private lemma parseRecOk_tok_bounds {terms : List TermRec} {forms : List FormRec} {parse : List ParseRec}
    {j : ℕ} (hj : j < parse.length) (hok : parseRecOk terms forms parse j = true) :
    1 ≤ parse[j].tok ∧ parse[j].tok ≤ 16 ∧ j < parse[j].endPos ∧ parse[j].endPos ≤ parse.length := by
  rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, h2⟩, hr⟩ := hok
  refine ⟨?_, ?_, h1, h2⟩
  · rcases his : parse[j].isForm with _ | _ | _ <;> simp only [his] at hr
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [List.getElem?_eq_getElem hr.1] at hr
      rcases htk : parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htk] at hr <;> first | omega | cases hr.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [List.getElem?_eq_getElem hr.1] at hr
      rcases htk : parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htk] at hr <;> first | omega | cases hr.2
    · cases hr
  · rcases his : parse[j].isForm with _ | _ | _ <;> simp only [his] at hr
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [List.getElem?_eq_getElem hr.1] at hr
      rcases htk : parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htk] at hr <;> first | omega | cases hr.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [List.getElem?_eq_getElem hr.1] at hr
      rcases htk : parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htk] at hr <;> first | omega | cases hr.2
    · cases hr

private lemma unwrapImp_iff_V {forms : List FormRec} {c d offF : ℕ}
    (hF : ∀ i (hi : i < forms.length),
      dagF c d offF i 0 = forms[i].tag ∧ dagF c d offF i 1 = forms[i].a1 ∧
      dagF c d offF i 2 = forms[i].a2 ∧ dagF c d offF i 3 = forms[i].bv ∧
      dagF c d offF i 4 = forms[i].neg ∧ dagF c d offF i 5 = forms[i].sr ∧
      dagF c d offF i 6 = forms[i].pr)
    (idx p q : ℕ) :
    unwrapImp forms idx = some (p, q) ↔ UnwrapImpV (V := ℕ) c d forms.length offF idx p q := by
  simp only [unwrapImp, UnwrapImpV, foundation_ofNat_nat]
  by_cases hidx : idx < forms.length
  · rw [List.getElem?_eq_getElem hidx]
    obtain ⟨ht, ha1, ha2, _, _, _, _⟩ := hF idx hidx
    simp only [hidx, true_and, ht, ha1, ha2]
    by_cases ht7 : forms[idx].tag = 7
    · simp only [ht7, beq_self_eq_true, ↓reduceIte, true_and]
      by_cases ha1l : forms[idx].a1 < forms.length
      · rw [List.getElem?_eq_getElem ha1l]
        obtain ⟨_, _, _, _, hneg, _, _⟩ := hF _ ha1l
        simp only [ha1l, true_and, hneg, Option.some.injEq, Prod.mk.injEq]
        tauto
      · rw [List.getElem?_eq_none (by omega)]; simp [ha1l]
    · simp [ht7]
  · rw [List.getElem?_eq_none (by omega)]; simp [hidx]

private lemma parseSeg_eq_iff_horner {parse : List ParseRec}
    (hptok : ∀ j (hj : j < parse.length), 1 ≤ parse[j].tok ∧ parse[j].tok ≤ 16)
    {j : ℕ} (hj : j < parse.length) (hje : j < parse[j].endPos) (he : parse[j].endPos ≤ parse.length)
    {xs : List ℕ} (hxs : ∀ t ∈ xs, 1 ≤ t ∧ t ≤ 16) :
    parseSegTokens parse j = xs ↔
      parse[j].endPos = j + xs.length ∧
      encodeTokens ((parse.drop j).map ParseRec.tok) =
        encodeTokens xs + 32 ^ xs.length * encodeTokens ((parse.drop parse[j].endPos).map ParseRec.tok) := by
  have hseg : parseSegTokens parse j = ((parse.drop j).take (parse[j].endPos - j)).map ParseRec.tok := by
    simp [parseSegTokens, List.getElem?_eq_getElem hj]
  have hhorner := horner_seg_eq parse (le_of_lt hje) he
  rw [← hseg] at hhorner
  constructor
  · intro h
    have hlen : parse[j].endPos - j = xs.length := by
      rw [← h, hseg]; simp; omega
    refine ⟨by omega, ?_⟩
    rw [hhorner, hlen, h]
  · rintro ⟨hend, heq⟩
    have hsub : parse[j].endPos - j = xs.length := by omega
    rw [hhorner, hsub] at heq
    have hcode : encodeTokens (parseSegTokens parse j) = encodeTokens xs := by omega
    refine encodeTokens_inj ?_ (fun t ht => by have := hxs t ht; simp only [TOK_BASE]; omega) hcode
    intro t ht
    rw [hseg, List.mem_map] at ht
    rcases ht with ⟨r, hr, rfl⟩
    have hmem : r ∈ parse := List.mem_of_mem_drop (List.mem_of_mem_take hr)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    have := hptok k hk
    simp only [TOK_BASE]; omega

private lemma parseSeg_dual_iff_horner {parse : List ParseRec}
    (hptok : ∀ j (hj : j < parse.length), 1 ≤ parse[j].tok ∧ parse[j].tok ≤ 16)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < parse.length) (hj₂ : j₂ < parse.length)
    (h1lt : j₁ < parse[j₁].endPos) (h1e : parse[j₁].endPos ≤ parse.length)
    (h2lt : j₂ < parse[j₂].endPos) (h2e : parse[j₂].endPos ≤ parse.length) :
    parseSegTokens parse j₁ = (parseSegTokens parse j₂).map flipTok ↔
      ∃ len < parse.length + 1,
        j₁ + len = parse[j₁].endPos ∧ j₂ + len = parse[j₂].endPos ∧
        encodeTokens ((parse.drop j₁).map ParseRec.tok) +
          32 ^ len * encodeTokens (((parse.drop parse[j₂].endPos).map ParseRec.tok).map flipTok) =
        encodeTokens (((parse.drop j₂).map ParseRec.tok).map flipTok) +
          32 ^ len * encodeTokens ((parse.drop parse[j₁].endPos).map ParseRec.tok) := by
  have hseg1 : parseSegTokens parse j₁ = ((parse.drop j₁).take (parse[j₁].endPos - j₁)).map ParseRec.tok := by
    simp [parseSegTokens, List.getElem?_eq_getElem hj₁]
  have hseg2 : parseSegTokens parse j₂ = ((parse.drop j₂).take (parse[j₂].endPos - j₂)).map ParseRec.tok := by
    simp [parseSegTokens, List.getElem?_eq_getElem hj₂]
  have hh1 := horner_seg_eq parse (le_of_lt h1lt) h1e
  have hh2 := horner_dual_seg_eq parse (le_of_lt h2lt) h2e
  rw [← hseg1] at hh1; rw [← hseg2] at hh2
  constructor
  · intro h
    have hlen1 : (parseSegTokens parse j₁).length = parse[j₁].endPos - j₁ := by rw [hseg1]; simp; omega
    have hlen2 : ((parseSegTokens parse j₂).map flipTok).length = parse[j₂].endPos - j₂ := by
      rw [List.length_map, hseg2]; simp; omega
    have hlen_eq : parse[j₁].endPos - j₁ = parse[j₂].endPos - j₂ := by rw [← hlen1, ← hlen2, h]
    refine ⟨parse[j₁].endPos - j₁, by omega, by omega, by omega, ?_⟩
    rw [hh1, hh2, ← hlen_eq, h]; ring
  · rintro ⟨len, _, h1, h2, heq⟩
    have hs1 : parse[j₁].endPos - j₁ = len := by omega
    have hs2 : parse[j₂].endPos - j₂ = len := by omega
    rw [hh1, hh2, hs1, hs2] at heq
    have hcode : encodeTokens (parseSegTokens parse j₁) =
        encodeTokens ((parseSegTokens parse j₂).map flipTok) := by omega
    refine encodeTokens_inj ?_ ?_ hcode
    · intro t ht
      rw [hseg1, List.mem_map] at ht; rcases ht with ⟨r, hr, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take hr))
      have := hptok k hk; simp only [TOK_BASE]; omega
    · intro t ht
      rw [List.mem_map] at ht; rcases ht with ⟨u, hu, rfl⟩
      rw [hseg2, List.mem_map] at hu; rcases hu with ⟨r, hr, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take hr))
      have := hptok k hk
      have hf := flipTok_mem_range this.1 this.2
      simp only [TOK_BASE]; omega

private lemma stepRecOk_iff_V {restrict : Bool} {P : PADAGProof} {c d : ℕ}
    (hT : ∀ i (hi : i < P.terms.length),
      dagT c d i 0 = P.terms[i].tag ∧ dagT c d i 1 = P.terms[i].a1 ∧
      dagT c d i 2 = P.terms[i].a2 ∧ dagT c d i 3 = P.terms[i].minBv ∧
      dagT c d i 4 = P.terms[i].pos)
    (hF : ∀ i (hi : i < P.forms.length),
      dagF c d (dagOffF P.terms.length) i 0 = P.forms[i].tag ∧
      dagF c d (dagOffF P.terms.length) i 1 = P.forms[i].a1 ∧
      dagF c d (dagOffF P.terms.length) i 2 = P.forms[i].a2 ∧
      dagF c d (dagOffF P.terms.length) i 3 = P.forms[i].bv ∧
      dagF c d (dagOffF P.terms.length) i 4 = P.forms[i].neg ∧
      dagF c d (dagOffF P.terms.length) i 5 = P.forms[i].sr ∧
      dagF c d (dagOffF P.terms.length) i 6 = P.forms[i].pr)
    (hR : ∀ e (he : e < P.rws.length),
      dagR c d (dagOffR P.terms.length P.forms.length) e 0 = P.rws[e].isForm ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 1 = P.rws[e].kind ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 2 = P.rws[e].tIdx ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 3 = P.rws[e].depth ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 4 = P.rws[e].src ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 5 = P.rws[e].dst ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 6 = P.rws[e].c1 ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 7 = P.rws[e].c2)
    (hS : ∀ i (hi : i < P.steps.length),
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 0 = P.steps[i].form ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 1 = P.steps[i].rule ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 2 = P.steps[i].a1 ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 3 = P.steps[i].a2 ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 4 = P.steps[i].a3 ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 5 = P.steps[i].a4)
    (hP : ∀ j (hj : j < P.parse.length),
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 0 = P.parse[j].tok ∧
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 1 = P.parse[j].endPos ∧
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 2 = P.parse[j].node ∧
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 3 = P.parse[j].isForm)
    (hH : ∀ j (_ : j ≤ P.parse.length),
      dagH c d (dagOffH P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length) j =
        encodeTokens ((P.parse.drop j).map ParseRec.tok))
    (hD : ∀ j (_ : j ≤ P.parse.length),
      dagDH c d (dagOffD P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length) j =
        encodeTokens (((P.parse.drop j).map ParseRec.tok).map flipTok))
    (hPow : ∀ k (_ : k ≤ P.parse.length),
      dagP32 c d (dagOffPow P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length) k = 32 ^ k)
    (hpok : ∀ j < P.parse.length, parseRecOk P.terms P.forms P.parse j = true)
    {i : ℕ} (hi : i < P.steps.length) :
    stepRecOk restrict P i = true ↔
      StepRecOkV (V := ℕ) restrict c d P.terms.length P.forms.length P.rws.length P.parse.length
        (dagOffF P.terms.length) (dagOffR P.terms.length P.forms.length)
        (dagOffS P.terms.length P.forms.length P.rws.length)
        (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length)
        (dagOffH P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length)
        (dagOffD P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length)
        (dagOffPow P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length) i := by
  have hptok : ∀ j (hj : j < P.parse.length), 1 ≤ P.parse[j].tok ∧ P.parse[j].tok ≤ 16 :=
    fun j hj => ⟨(parseRecOk_tok_bounds hj (hpok j hj)).1, (parseRecOk_tok_bounds hj (hpok j hj)).2.1⟩
  obtain ⟨hsf, hsr, hsa1, hsa2, hsa3, hsa4⟩ := hS i hi
  simp only [stepRecOk, List.getElem?_eq_getElem hi, StepRecOkV,
    foundation_ofNat_nat, foundation_le_nat_iff, Arithmetic.natCast_nat,
    hsf, hsr, hsa1, hsa2, hsa3, hsa4, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hfl : P.steps[i].form < P.forms.length
  · rw [List.getElem?_eq_getElem hfl]
    obtain ⟨hft, hfa1, _, hfbv, _, _, _⟩ := hF _ hfl
    simp only [hfl, true_and, hft, hfa1, hfbv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨fun ⟨⟨hbv, ha34⟩, hbody⟩ => ⟨hbv, ha34, ?_⟩,
      fun ⟨hbv, ha34, hbody⟩ => ⟨⟨hbv, ha34⟩, ?_⟩⟩
    · -- Forward: stepRecOk → StepRecOkV
      rcases hru : P.steps[i].rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [hru, Nat.reduceAdd, Nat.reduceEqDiff, false_or, or_false,
          true_and, false_and] at hbody ⊢
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody; exact ⟨hbody.1.1, hbody.1.2, hbody.2⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        obtain ⟨⟨ha1z, ha2z⟩, hu⟩ := hbody
        cases h1 : unwrapImp P.forms P.steps[i].form with
        | none => rw [h1] at hu; cases hu
        | some pr =>
          rcases pr with ⟨p, rhs⟩; rw [h1] at hu; dsimp only at hu
          cases h2 : unwrapImp P.forms rhs with
          | none => rw [h2] at hu; cases hu
          | some qp =>
            rcases qp with ⟨q, p'⟩; rw [h2] at hu; simp only [beq_iff_eq] at hu
            exact ⟨ha1z, ha2z, p, rhs, q, p',
              (unwrapImp_iff_V hF ..).mp h1, (unwrapImp_iff_V hF ..).mp h2, hu⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        obtain ⟨⟨ha1z, ha2z⟩, hu⟩ := hbody
        cases h1 : unwrapImp P.forms P.steps[i].form with
        | none => rw [h1] at hu; cases hu
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; rw [h1] at hu; dsimp only at hu
          cases h2 : unwrapImp P.forms lhs with
          | none => rw [h2] at hu; cases hu
          | some p1qr =>
            cases h3 : unwrapImp P.forms rhs with
            | none => rw [h2, h3] at hu; cases hu
            | some pqpr =>
              rcases p1qr with ⟨p1, qr⟩; rcases pqpr with ⟨pq, pr⟩; rw [h2, h3] at hu; dsimp only at hu
              cases h4 : unwrapImp P.forms qr with
              | none => rw [h4] at hu; cases hu
              | some q1r1 =>
                cases h5 : unwrapImp P.forms pq with
                | none => rw [h4, h5] at hu; cases hu
                | some p2q2 =>
                  cases h6 : unwrapImp P.forms pr with
                  | none => rw [h4, h5, h6] at hu; cases hu
                  | some p3r2 =>
                    rcases q1r1 with ⟨q1, r1⟩; rcases p2q2 with ⟨p2, q2⟩; rcases p3r2 with ⟨p3, r2⟩
                    rw [h4, h5, h6] at hu; simp only [Bool.and_eq_true, beq_iff_eq] at hu
                    exact ⟨ha1z, ha2z, lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2,
                      (unwrapImp_iff_V hF ..).mp h1, (unwrapImp_iff_V hF ..).mp h2,
                      (unwrapImp_iff_V hF ..).mp h3, (unwrapImp_iff_V hF ..).mp h4,
                      (unwrapImp_iff_V hF ..).mp h5, (unwrapImp_iff_V hF ..).mp h6,
                      hu.1.1.1, hu.1.1.2, hu.1.2, hu.2⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        obtain ⟨⟨ha1z, ha2z⟩, hu⟩ := hbody
        cases h1 : unwrapImp P.forms P.steps[i].form with
        | none => rw [h1] at hu; cases hu
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; rw [h1] at hu; dsimp only at hu
          cases h2 : unwrapImp P.forms lhs with
          | none => rw [h2] at hu; cases hu
          | some npnq =>
            cases h3 : unwrapImp P.forms rhs with
            | none => rw [h2, h3] at hu; cases hu
            | some qp =>
              rcases npnq with ⟨np, nq⟩; rcases qp with ⟨q, p⟩; rw [h2, h3] at hu; dsimp only at hu
              cases hfp : P.forms[p]? with
              | none => rw [hfp] at hu; cases hu
              | some fp =>
                cases hfq : P.forms[q]? with
                | none => rw [hfp, hfq] at hu; cases hu
                | some fq =>
                  have hp : p < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfp; cases hfp
                  have hq : q < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfq; cases hfq
                  rw [List.getElem?_eq_getElem hp] at hfp; cases hfp
                  rw [List.getElem?_eq_getElem hq] at hfq; cases hfq
                  rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq] at hu
                  simp only [Bool.and_eq_true, beq_iff_eq] at hu
                  obtain ⟨_, _, _, _, hpn, _, _⟩ := hF _ hp
                  obtain ⟨_, _, _, _, hqn, _, _⟩ := hF _ hq
                  exact ⟨ha1z, ha2z, lhs, rhs, np, nq, q, p,
                    (unwrapImp_iff_V hF ..).mp h1, (unwrapImp_iff_V hF ..).mp h2,
                    (unwrapImp_iff_V hF ..).mp h3, hp, hq, by rw [hpn]; exact hu.1, by rw [hqn]; exact hu.2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
        obtain ⟨⟨ha2z, ha1l⟩, hu⟩ := hbody
        rw [List.getElem?_eq_getElem ha1l] at hu
        cases h1 : unwrapImp P.forms P.steps[i].form with
        | none => rw [h1] at hu; cases hu
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; rw [h1] at hu; dsimp only at hu
          cases hfl' : P.forms[lhs]? with
          | none => rw [hfl'] at hu; cases hu
          | some fl =>
            have hll : lhs < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl'; cases hfl'
            rw [List.getElem?_eq_getElem hll] at hfl'; cases hfl'
            rw [List.getElem?_eq_getElem hll] at hu
            simp only [Bool.and_eq_true, beq_iff_eq] at hu
            obtain ⟨hflt, hfla1, _, _, _, _, _⟩ := hF _ hll
            obtain ⟨hr0, hr1, _, hr3, hr4, hr5, _, _⟩ := hR _ ha1l
            exact ⟨ha2z, ha1l, lhs, rhs, (unwrapImp_iff_V hF ..).mp h1, hll,
              by rw [hflt]; exact hu.1.1.1.1.1, by rw [hr0]; exact hu.1.1.1.1.2,
              by rw [hr1]; exact hu.1.1.1.2, by rw [hr3]; exact hu.1.1.2,
              by rw [hr4, hfla1]; exact hu.1.2, by rw [hr5]; exact hu.2⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        obtain ⟨⟨ha1z, ha2z⟩, hu⟩ := hbody
        cases h1 : unwrapImp P.forms P.steps[i].form with
        | none => rw [h1] at hu; cases hu
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; rw [h1] at hu; dsimp only at hu
          cases hfl' : P.forms[lhs]? with
          | none => rw [hfl'] at hu; cases hu
          | some fl =>
            cases h2 : unwrapImp P.forms rhs with
            | none => rw [hfl', h2] at hu; cases hu
            | some apaq =>
              have hll : lhs < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl'; cases hfl'
              rw [List.getElem?_eq_getElem hll] at hfl'; cases hfl'
              rcases apaq with ⟨ap, aq⟩; rw [List.getElem?_eq_getElem hll, h2] at hu; dsimp only at hu
              simp only [Bool.and_eq_true, beq_iff_eq] at hu
              obtain ⟨hflt8, hu2⟩ := hu
              cases h3 : unwrapImp P.forms P.forms[lhs].a1 with
              | none => rw [h3] at hu2; cases hu2
              | some p1q1 =>
                cases hfap : P.forms[ap]? with
                | none => rw [h3, hfap] at hu2; cases hu2
                | some fap =>
                  cases hfaq : P.forms[aq]? with
                  | none => rw [h3, hfap, hfaq] at hu2; cases hu2
                  | some faq =>
                    have hapl : ap < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfap; cases hfap
                    have haql : aq < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfaq; cases hfaq
                    rw [List.getElem?_eq_getElem hapl] at hfap; cases hfap
                    rw [List.getElem?_eq_getElem haql] at hfaq; cases hfaq
                    rcases p1q1 with ⟨p1, q1⟩
                    rw [h3, List.getElem?_eq_getElem hapl, List.getElem?_eq_getElem haql] at hu2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hu2
                    obtain ⟨hflt', hfla1', _, _, _, _, _⟩ := hF _ hll
                    obtain ⟨hapt, hapa1, _, _, _, _, _⟩ := hF _ hapl
                    obtain ⟨haqt, haqa1, _, _, _, _, _⟩ := hF _ haql
                    exact ⟨ha1z, ha2z, lhs, rhs, ap, aq, p1, q1,
                      (unwrapImp_iff_V hF ..).mp h1, hll, (unwrapImp_iff_V hF ..).mp h2,
                      by rw [hflt']; exact hflt8, by rw [hfla1']; exact (unwrapImp_iff_V hF ..).mp h3,
                      hapl, haql, by rw [hapt]; exact hu2.1.1.1, by rw [haqt]; exact hu2.1.1.2,
                      by rw [hapa1]; exact hu2.1.2, by rw [haqa1]; exact hu2.2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
        obtain ⟨⟨ha2z, ha1l⟩, hu⟩ := hbody
        rw [List.getElem?_eq_getElem ha1l] at hu
        cases h1 : unwrapImp P.forms P.steps[i].form with
        | none => rw [h1] at hu; cases hu
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; rw [h1] at hu; dsimp only at hu
          cases hfr' : P.forms[rhs]? with
          | none => rw [hfr'] at hu; cases hu
          | some fr =>
            have hrl : rhs < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfr'; cases hfr'
            rw [List.getElem?_eq_getElem hrl] at hfr'; cases hfr'
            rw [List.getElem?_eq_getElem hrl] at hu
            simp only [Bool.and_eq_true, beq_iff_eq] at hu
            obtain ⟨hfrt, hfra1, _, _, _, _, _⟩ := hF _ hrl
            obtain ⟨hr0, hr1, _, hr3, hr4, hr5, _, _⟩ := hR _ ha1l
            exact ⟨ha2z, ha1l, lhs, rhs, (unwrapImp_iff_V hF ..).mp h1, hrl,
              by rw [hfrt]; exact hu.1.1.1.1.1, by rw [hr0]; exact hu.1.1.1.1.2,
              by rw [hr1]; exact hu.1.1.1.2, by rw [hr3]; exact hu.1.1.2,
              by rw [hr4]; exact hu.1.2, by rw [hr5, hfra1]; exact hu.2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨⟨ha1l, ha2l⟩, hu⟩ := hbody
        have hm26 : P.steps[i].a1 < 26 := ha1l
        rw [List.getElem?_eq_getElem ha1l, List.getElem?_eq_getElem ha2l] at hu
        simp only [Bool.and_eq_true, beq_iff_eq] at hu
        obtain ⟨⟨hpif, hpnode⟩, hseg⟩ := hu
        have hpb := parseRecOk_tok_bounds ha2l (hpok _ ha2l)
        have hax_mem : ∀ t ∈ toksOfForm paMinusAxioms[P.steps[i].a1], 1 ≤ t ∧ t ≤ 16 :=
          fun t ht => toksOfForm_mem _ ht
        obtain ⟨hend_eq, hcode_eq⟩ := (parseSeg_eq_iff_horner hptok ha2l hpb.2.2.1 hpb.2.2.2 hax_mem).mp hseg
        obtain ⟨_, hpe, hpn, hpf⟩ := hP _ ha2l
        refine ⟨ha2l, by rw [hpf]; exact hpif, by rw [hpn]; exact hpnode,
          ⟨P.steps[i].a1, hm26⟩, rfl, by rw [hpe]; exact hend_eq, ?_⟩
        dsimp only
        have hlen_le : (toksOfForm paMinusAxioms[P.steps[i].a1]).length ≤ P.parse.length := by
          have := hpb.2.2.2; omega
        have hPow_eq := hPow (toksOfForm paMinusAxioms[P.steps[i].a1]).length hlen_le
        rw [hH _ (le_of_lt ha2l), hpe, hH _ hpb.2.2.2]
        simp only [sentCode]
        rw [← hPow_eq] at hcode_eq
        exact hcode_eq
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨⟨ha1l, ha2l⟩, hu⟩ := hbody
        rw [List.getElem?_eq_getElem ha1l, List.getElem?_eq_getElem ha2l] at hu
        cases h1 : unwrapImp P.forms P.steps[i].form with
        | none => rw [h1] at hu; cases hu
        | some p0r =>
          rcases p0r with ⟨phi0, rhs⟩; rw [h1] at hu; dsimp only at hu
          cases h2 : unwrapImp P.forms rhs with
          | none => rw [h2] at hu; cases hu
          | some sc =>
            rcases sc with ⟨sa, ca⟩; rw [h2] at hu; dsimp only at hu
            cases hfsa : P.forms[sa]? with
            | none => rw [hfsa] at hu; cases hu
            | some fsa =>
              cases hfca : P.forms[ca]? with
              | none => rw [hfsa, hfca] at hu; cases hu
              | some fca =>
                have hsal : sa < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfsa; cases hfsa
                have hcal : ca < P.forms.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfca; cases hfca
                rw [List.getElem?_eq_getElem hsal] at hfsa; cases hfsa
                rw [List.getElem?_eq_getElem hcal] at hfca; cases hfca
                rw [List.getElem?_eq_getElem hsal, List.getElem?_eq_getElem hcal] at hu; dsimp only at hu
                simp only [Bool.and_eq_true, beq_iff_eq] at hu
                obtain ⟨⟨hsat, hcat⟩, hu2⟩ := hu
                cases h3 : unwrapImp P.forms P.forms[sa].a1 with
                | none => rw [h3] at hu2; cases hu2
                | some p1s =>
                  cases htz : P.terms[P.rws[P.steps[i].a1].tIdx]? with
                  | none => rw [h3, htz] at hu2; cases hu2
                  | some tz =>
                    cases hfphi : P.forms[P.forms[ca].a1]? with
                    | none => rw [h3, htz, hfphi] at hu2; cases hu2
                    | some fphi =>
                      have htzl : P.rws[P.steps[i].a1].tIdx < P.terms.length := by
                        by_contra hge; rw [List.getElem?_eq_none (by omega)] at htz; cases htz
                      have hphil : P.forms[ca].a1 < P.forms.length := by
                        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfphi; cases hfphi
                      rw [List.getElem?_eq_getElem htzl] at htz; cases htz
                      rw [List.getElem?_eq_getElem hphil] at hfphi; cases hfphi
                      rcases p1s with ⟨phi1, phiS⟩
                      rw [h3, List.getElem?_eq_getElem htzl, List.getElem?_eq_getElem hphil] at hu2
                      simp only [Bool.and_eq_true, beq_iff_eq] at hu2
                      obtain ⟨hsat', hsaa1', _, _, _, _, _⟩ := hF _ hsal
                      obtain ⟨hcat', hcaa1', _, _, _, _, _⟩ := hF _ hcal
                      obtain ⟨_, _, _, _, _, hphisr', _⟩ := hF _ hphil
                      obtain ⟨htzt', _, _, _, _⟩ := hT _ htzl
                      obtain ⟨hr00, hr01, hr02, hr03, hr04, hr05, _, _⟩ := hR _ ha1l
                      obtain ⟨hrS0, hrS1, _, hrS3, hrS4, hrS5, _, _⟩ := hR _ ha2l
                      refine ⟨ha1l, ha2l, phi0, rhs, sa, ca, phi1, phiS,
                        (unwrapImp_iff_V hF ..).mp h1, (unwrapImp_iff_V hF ..).mp h2,
                        hsal, hcal, by rw [hsat']; exact hsat, by rw [hcat']; exact hcat,
                        by rw [hsaa1']; exact (unwrapImp_iff_V hF ..).mp h3,
                        by rw [hr02]; exact htzl, by rw [hcaa1']; exact hphil,
                        by rw [hcaa1']; exact hu2.1.1.1.1.1.1.1.1.1.1.1.1,
                        by rw [hr00]; exact hu2.1.1.1.1.1.1.1.1.1.1.1.2,
                        by rw [hr01]; exact hu2.1.1.1.1.1.1.1.1.1.1.2,
                        by rw [hr02, htzt']; exact hu2.1.1.1.1.1.1.1.1.1.2,
                        by rw [hr03]; exact hu2.1.1.1.1.1.1.1.1.2,
                        by rw [hr04]; exact hu2.1.1.1.1.1.1.1.2,
                        by rw [hr05]; exact hu2.1.1.1.1.1.1.2,
                        by rw [hrS0]; exact hu2.1.1.1.1.1.2,
                        by rw [hrS1]; exact hu2.1.1.1.1.2,
                        by rw [hrS3]; exact hu2.1.1.1.2,
                        by rw [hrS4]; exact hu2.1.1.2,
                        by rw [hrS5]; exact hu2.1.2, ?_⟩
                      cases restrict
                      · trivial
                      · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hu2
                        rw [hcaa1', hphisr']; exact hu2.2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨⟨ha1l, ha2l⟩, hu⟩ := hbody
        rw [List.getElem?_eq_getElem (lt_trans ha1l hi), List.getElem?_eq_getElem (lt_trans ha2l hi)] at hu
        dsimp only at hu
        cases h1 : unwrapImp P.forms P.steps[P.steps[i].a1].form with
        | none => rw [h1] at hu; cases hu
        | some pq =>
          rcases pq with ⟨p, q⟩; rw [h1] at hu; simp only [Bool.and_eq_true, beq_iff_eq] at hu
          obtain ⟨hs1f, _, _, _, _, _⟩ := hS _ (lt_trans ha1l hi)
          obtain ⟨hs2f, _, _, _, _, _⟩ := hS _ (lt_trans ha2l hi)
          exact ⟨ha1l, ha2l, p, q, by rw [hs1f]; exact (unwrapImp_iff_V hF ..).mp h1,
            by rw [hs2f]; exact hu.1, hu.2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨⟨ha1l, ha2l⟩, hu⟩ := hbody
        rw [List.getElem?_eq_getElem (lt_trans ha1l hi), List.getElem?_eq_getElem ha2l] at hu
        simp only [Bool.and_eq_true, beq_iff_eq] at hu
        obtain ⟨hs1f, _, _, _, _, _⟩ := hS _ (lt_trans ha1l hi)
        obtain ⟨hr0, hr1, _, hr3, hr4, hr5, _, _⟩ := hR _ ha2l
        exact ⟨ha1l, ha2l, hu.1.1.1.1.1, by rw [hr0]; exact hu.1.1.1.1.2,
          by rw [hr1]; exact hu.1.1.1.2, by rw [hr3]; exact hu.1.1.2,
          by rw [hr4, hs1f]; exact hu.1.2, by rw [hr5]; exact hu.2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨⟨⟨⟨⟨ha1l, ha2l⟩, ha3l⟩, ha4l⟩, ha31l⟩, hu⟩ := hbody
        rw [List.getElem?_eq_getElem (lt_trans ha1l hi), List.getElem?_eq_getElem (lt_trans ha2l hi),
          List.getElem?_eq_getElem ha3l, List.getElem?_eq_getElem ha4l, List.getElem?_eq_getElem ha31l] at hu
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hpl⟩, hu2⟩ := hu
        rw [List.getElem?_eq_getElem hpl] at hu2
        simp only [Bool.and_eq_true, beq_iff_eq] at hu2
        obtain ⟨hs1f, _, _, _, _, _⟩ := hS _ (lt_trans ha1l hi)
        obtain ⟨hs2f, _, _, _, _, _⟩ := hS _ (lt_trans ha2l hi)
        obtain ⟨hp3t, _, hp3n, hp3f⟩ := hP _ ha3l
        obtain ⟨_, hp4e, hp4n, hp4f⟩ := hP _ ha4l
        obtain ⟨_, hple, _, _⟩ := hP _ ha31l
        obtain ⟨_, _, hprn, _⟩ := hP _ hpl
        have hbL := parseRecOk_tok_bounds ha31l (hpok _ ha31l)
        have hbA := parseRecOk_tok_bounds ha4l (hpok _ ha4l)
        obtain ⟨len, hlen, he1, he2, hhor⟩ :=
          (parseSeg_dual_iff_horner hptok ha31l ha4l hbL.2.2.1 hbL.2.2.2 hbA.2.2.1 hbA.2.2.2).mp hu2.2
        refine ⟨ha1l, ha2l, ha3l, ha4l, ha31l,
          by rw [hp3f]; exact h1, by rw [hp3n, hs1f]; exact h2, by rw [hp3t]; exact h3,
          by rw [hp4f]; exact h4, by rw [hp4n, hs2f]; exact h5,
          by rw [hple]; exact hpl, by rw [hple, hprn]; exact hu2.1,
          len, hlen, by rw [hple]; exact he1, by rw [hp4e]; exact he2, ?_⟩
        rw [hH _ (le_of_lt ha31l), hPow _ (by omega), hp4e, hD _ hbA.2.2.2,
          hD _ (le_of_lt ha4l), hple, hH _ hbL.2.2.2]
        exact hhor
      · cases hbody
    · -- Backward: StepRecOkV → stepRecOk
      rcases hbody with ⟨hru, ha1z, ha2z, hft0⟩ | ⟨hru, ha1z, ha2z, p, rhs, q, p', h1, h2, hp⟩ |
          ⟨hru, ha1z, ha2z, lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2, h1, h2, h3, h4, h5, h6, h7⟩ |
          ⟨hru, ha1z, ha2z, lhs, rhs, np, nq, q, p, h1, h2, h3, hp, hq, hnp, hnq⟩ |
          ⟨hru, ha2z, ha1l, lhs, rhs, h1, hll, hflt, hr0, hr1, hr3, hr4, hr5⟩ |
          ⟨hru, ha1z, ha2z, lhs, rhs, ap, aq, p1, q1, h1, hll, h2, hflt, h3, hapl, haql, hapt, haqt, hapa, haqa⟩ |
          ⟨hru, ha2z, ha1l, lhs, rhs, h1, hrl, hfrt, hr0, hr1, hr3, hr4, hr5⟩ |
          ⟨hru, ha2l, hpf, hpn, ⟨m, hm26⟩, ha1m, hend, hhor⟩ |
          ⟨hru, ha1l, ha2l, phi0, rhs, sa, ca, phi1, phiS, h1, h2, hsal, hcal, hsat, hcat, h3, htzl, hphil, hrest⟩ |
          ⟨hru, ha1l, ha2l, p, q, h1, hp, hq⟩ |
          ⟨hru, ha1l, ha2l, hft8, hr0, hr1, hr3, hr4, hr5⟩ |
          ⟨hru, ha1l, ha2l, ha3l, ha4l, ha31l, h1, h2, h3, h4, h5, hpl, hprn, len, hlen, he1, he2, hhor⟩
      · simp [hru, ha1z, ha2z, hft0]
      · simp [hru, ha1z, ha2z, (unwrapImp_iff_V hF ..).mpr h1, (unwrapImp_iff_V hF ..).mpr h2, hp]
      · rcases h7 with ⟨rfl, rfl, rfl, rfl⟩
        simp [hru, ha1z, ha2z, (unwrapImp_iff_V hF ..).mpr h1, (unwrapImp_iff_V hF ..).mpr h2,
          (unwrapImp_iff_V hF ..).mpr h3, (unwrapImp_iff_V hF ..).mpr h4,
          (unwrapImp_iff_V hF ..).mpr h5, (unwrapImp_iff_V hF ..).mpr h6]
      · obtain ⟨_, _, _, _, hpn, _, _⟩ := hF _ hp
        obtain ⟨_, _, _, _, hqn, _, _⟩ := hF _ hq
        rw [hpn] at hnp; rw [hqn] at hnq
        simp [hru, ha1z, ha2z, (unwrapImp_iff_V hF ..).mpr h1, (unwrapImp_iff_V hF ..).mpr h2,
          (unwrapImp_iff_V hF ..).mpr h3, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq, hnp, hnq]
      · obtain ⟨hflt', hfla1', _, _, _, _, _⟩ := hF _ hll
        obtain ⟨hr0', hr1', _, hr3', hr4', hr5', _, _⟩ := hR _ ha1l
        rw [hflt'] at hflt; rw [hr0'] at hr0; rw [hr1'] at hr1; rw [hr3'] at hr3
        rw [hr4', hfla1'] at hr4; rw [hr5'] at hr5
        simp [hru, ha2z, ha1l, (unwrapImp_iff_V hF ..).mpr h1,
          List.getElem?_eq_getElem hll, hflt, hr0, hr1, hr3, hr4, hr5]
      · obtain ⟨hflt', hfla1', _, _, _, _, _⟩ := hF _ hll
        obtain ⟨hapt', hapa1', _, _, _, _, _⟩ := hF _ hapl
        obtain ⟨haqt', haqa1', _, _, _, _, _⟩ := hF _ haql
        rw [hflt'] at hflt; rw [hfla1'] at h3
        rw [hapt'] at hapt; rw [hapa1'] at hapa; rw [haqt'] at haqt; rw [haqa1'] at haqa
        simp [hru, ha1z, ha2z, (unwrapImp_iff_V hF ..).mpr h1, (unwrapImp_iff_V hF ..).mpr h2,
          (unwrapImp_iff_V hF ..).mpr h3, List.getElem?_eq_getElem hll,
          List.getElem?_eq_getElem hapl, List.getElem?_eq_getElem haql, hflt, hapt, haqt, hapa, haqa]
      · obtain ⟨hfrt', hfra1', _, _, _, _, _⟩ := hF _ hrl
        obtain ⟨hr0', hr1', _, hr3', hr4', hr5', _, _⟩ := hR _ ha1l
        rw [hfrt'] at hfrt; rw [hr0'] at hr0; rw [hr1'] at hr1; rw [hr3'] at hr3
        rw [hr4'] at hr4; rw [hr5', hfra1'] at hr5
        simp [hru, ha2z, ha1l, (unwrapImp_iff_V hF ..).mpr h1,
          List.getElem?_eq_getElem hrl, hfrt, hr0, hr1, hr3, hr4, hr5]
      · obtain ⟨_, hpe, hpn', hpf'⟩ := hP _ ha2l
        rw [hpf'] at hpf; rw [hpn'] at hpn; rw [hpe] at hend hhor
        have hpb := parseRecOk_tok_bounds ha2l (hpok _ ha2l)
        dsimp only at hend hhor
        have hlen_le : (toksOfForm paMinusAxioms[m]).length ≤ P.parse.length := by
          have := hpb.2.2.2; omega
        have hPow_eq := hPow (toksOfForm paMinusAxioms[m]).length hlen_le
        rw [hH _ (le_of_lt ha2l), hH _ hpb.2.2.2] at hhor
        simp only [sentCode] at hhor
        have hhor' : encodeTokens ((P.parse.drop P.steps[i].a2).map ParseRec.tok) =
            encodeTokens (toksOfForm paMinusAxioms[m]) +
              32 ^ (toksOfForm paMinusAxioms[m]).length *
                encodeTokens ((P.parse.drop P.parse[P.steps[i].a2].endPos).map ParseRec.tok) := by
          rw [← hPow_eq]; exact hhor
        have hax_mem : ∀ t ∈ toksOfForm paMinusAxioms[m], 1 ≤ t ∧ t ≤ 16 :=
          fun t ht => toksOfForm_mem _ ht
        have hseg := (parseSeg_eq_iff_horner hptok ha2l hpb.2.2.1 hpb.2.2.2 hax_mem).mpr ⟨hend, hhor'⟩
        simp only [hru, ha1m, paMinusAxioms_length, Bool.and_eq_true, decide_eq_true_eq]
        rw [List.getElem?_eq_getElem (by rw [paMinusAxioms_length]; exact hm26), List.getElem?_eq_getElem ha2l]
        simp [hm26, ha2l, hpf, hpn, hseg]
        rfl
      · obtain ⟨hsat', hsaa1', _, _, _, _, _⟩ := hF _ hsal
        obtain ⟨hcat', hcaa1', _, _, _, _, _⟩ := hF _ hcal
        obtain ⟨hr00, hr01, hr02, hr03, hr04, hr05, _, _⟩ := hR _ ha1l
        obtain ⟨hrS0, hrS1, _, hrS3, hrS4, hrS5, _, _⟩ := hR _ ha2l
        rw [hsat'] at hsat; rw [hcat'] at hcat; rw [hsaa1'] at h3
        rw [hr02] at htzl hrest; rw [hcaa1'] at hphil hrest
        obtain ⟨htzt', _, _, _, _⟩ := hT _ htzl
        obtain ⟨_, _, _, _, _, hphisr', _⟩ := hF _ hphil
        rw [hr00, hr01, hr03, hr04, hr05, hrS0, hrS1, hrS3, hrS4, hrS5, htzt', hphisr'] at hrest
        simp only [hru, ha1l, ha2l, List.getElem?_eq_getElem ha1l, List.getElem?_eq_getElem ha2l,
          (unwrapImp_iff_V hF ..).mpr h1, (unwrapImp_iff_V hF ..).mpr h2,
          List.getElem?_eq_getElem hsal, List.getElem?_eq_getElem hcal,
          hsat, hcat, (unwrapImp_iff_V hF ..).mpr h3,
          List.getElem?_eq_getElem htzl, List.getElem?_eq_getElem hphil,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, true_and]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrest.1, hrest.2.1⟩, hrest.2.2.1⟩,
          hrest.2.2.2.1⟩, hrest.2.2.2.2.1⟩, hrest.2.2.2.2.2.1⟩, hrest.2.2.2.2.2.2.1⟩,
          hrest.2.2.2.2.2.2.2.1⟩, hrest.2.2.2.2.2.2.2.2.1⟩, hrest.2.2.2.2.2.2.2.2.2.1⟩,
          hrest.2.2.2.2.2.2.2.2.2.2.1⟩, hrest.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_⟩
        cases restrict
        · simp
        · simpa using hrest.2.2.2.2.2.2.2.2.2.2.2.2
      · obtain ⟨hs1f, _, _, _, _, _⟩ := hS _ (lt_trans ha1l hi)
        obtain ⟨hs2f, _, _, _, _, _⟩ := hS _ (lt_trans ha2l hi)
        rw [hs1f] at h1; rw [hs2f] at hp
        simp [hru, ha1l, ha2l, List.getElem?_eq_getElem (lt_trans ha1l hi),
          List.getElem?_eq_getElem (lt_trans ha2l hi), (unwrapImp_iff_V hF ..).mpr h1, hp, hq]
      · obtain ⟨hs1f, _, _, _, _, _⟩ := hS _ (lt_trans ha1l hi)
        obtain ⟨hr0', hr1', _, hr3', hr4', hr5', _, _⟩ := hR _ ha2l
        rw [hr0'] at hr0; rw [hr1'] at hr1; rw [hr3'] at hr3; rw [hr4', hs1f] at hr4; rw [hr5'] at hr5
        simp [hru, ha1l, ha2l, List.getElem?_eq_getElem (lt_trans ha1l hi),
          hft8, hr0, hr1, hr3, hr4, hr5]
      · obtain ⟨hs1f, _, _, _, _, _⟩ := hS _ (lt_trans ha1l hi)
        obtain ⟨hs2f, _, _, _, _, _⟩ := hS _ (lt_trans ha2l hi)
        obtain ⟨hp3t, _, hp3n, hp3f⟩ := hP _ ha3l
        obtain ⟨_, hp4e, hp4n, hp4f⟩ := hP _ ha4l
        obtain ⟨_, hple, _, _⟩ := hP _ ha31l
        rw [hp3f] at h1; rw [hp3n, hs1f] at h2; rw [hp3t] at h3
        rw [hp4f] at h4; rw [hp4n, hs2f] at h5; rw [hple] at hpl hprn he1 hhor
        rw [hp4e] at he2 hhor
        obtain ⟨_, _, hprn', _⟩ := hP _ hpl
        rw [hprn'] at hprn
        have hbL := parseRecOk_tok_bounds ha31l (hpok _ ha31l)
        have hbA := parseRecOk_tok_bounds ha4l (hpok _ ha4l)
        rw [hH _ (le_of_lt ha31l), hPow _ (by omega), hD _ hbA.2.2.2,
          hD _ (le_of_lt ha4l), hH _ hbL.2.2.2] at hhor
        have hseg := (parseSeg_dual_iff_horner hptok ha31l ha4l hbL.2.2.1 hbL.2.2.2 hbA.2.2.1 hbA.2.2.2).mpr
          ⟨len, hlen, he1, he2, hhor⟩
        simp [hru, ha1l, ha2l, ha3l, ha4l, ha31l, hpl,
          List.getElem?_eq_getElem (lt_trans ha1l hi), List.getElem?_eq_getElem (lt_trans ha2l hi),
          h1, h2, h3, h4, h5, hprn, hseg, TOK_OR]
  · simp [hfl]

/-- Forward `ℕ`-adequacy: every valid `PADAGProof` yields a Gödel-`β` witness to `ValidDAGV`. -/
theorem validDAGV_nat_of_checkDAGCore {restrict : Bool} {P : PADAGProof} {σ : ArithmeticSentence}
    (h : checkDAGCore restrict P σ = true) :
    ∃ c d : ℕ, ValidDAGV (V := ℕ) restrict c d (dagProofLen P) (sentCode σ) := by
  obtain ⟨c, d, hbeta⟩ := crt_beta_exists_list (packDAGProof P)
  obtain ⟨hT, hC, hF, hR, hS, hP, hH, hD, hPow⟩ := packDAGProof_beta_access P hbeta
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_pos, hconcl⟩, htok⟩, hfok⟩, hnok⟩, hrank⟩, hrok⟩, hpok⟩, hsok⟩, hlast⟩ := h
  have hlens := lengths_le_dagProofLen P
  simp only [ValidDAGV, ValidDAGVAt, foundation_ofNat_nat, foundation_le_nat_iff]
  refine ⟨c, d, P.terms.length, by omega, P.forms.length, by omega, P.rws.length, by omega,
    P.steps.length, by omega, P.parse.length, by omega, P.conclP, hconcl, ?_⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega, hs_pos, hconcl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC 0 (Nat.zero_le _)]; simp
  · rw [hC P.terms.length (le_refl _), List.take_length]; exact le_refl (dagProofLen P)
  · rw [hH P.parse.length (le_refl _)]; simp [encodeTokens]
  · rw [hD P.parse.length (le_refl _)]; simp [encodeTokens]
  · rw [hPow 0 (Nat.zero_le _)]; rfl
  · intro i hi
    refine ⟨(termRecOk_iff_V hT hi).mp (htok i hi), ?_⟩
    obtain ⟨htag, ha1, _, _, _⟩ := hT i hi
    simp only [TermCostStepV, foundation_ofNat_nat, htag, ha1, hC i (le_of_lt hi),
      hC (i + 1) hi, take_cost_succ P.terms hi]
    rcases h : P.terms[i].tag with _ | _ | _ | _ | _
    · right; simp [TermRec.cost, h]
    · right; simp [TermRec.cost, h]
    · left; simp [TermRec.cost, h]; omega
    · left; simp [TermRec.cost, h]; omega
    · right; simp [TermRec.cost, h]
  · intro i hi
    refine ⟨(formStructOk_iff_V hT hF hi).mp (hfok i hi), (formNegOk_iff_V hF hi).mp (hnok i hi), ?_⟩
    cases restrict
    · trivial
    · simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hrank
      obtain ⟨_, _, _, _, _, hsr, hpr⟩ := hF i hi
      simp only [hsr, hpr]
      exact hrank P.forms[i] (List.getElem_mem hi)
  · intro e he
    exact (rwRecOk_iff_V hT hF hR he).mp (hrok e he)
  · intro j hj
    refine ⟨(parseRecOk_iff_V hT hF hP hj).mp (hpok j hj), ?_⟩
    obtain ⟨htok_j, _, _, _⟩ := hP j hj
    have htb := parseRecOk_tok_bounds hj (hpok j hj)
    simp only [HornerOkV, foundation_ofNat_nat, htok_j, hH j (le_of_lt hj), hH (j + 1) hj,
      hD j (le_of_lt hj), hD (j + 1) hj, hPow j (le_of_lt hj), hPow (j + 1) hj]
    refine ⟨?_, ⟨flipTok P.parse[j].tok, flipTok_lt_17 htb.2.1,
      (flipTokRelV_nat_iff _ _).mpr rfl, ?_⟩, by ring⟩
    · rw [List.drop_eq_getElem_cons hj, List.map_cons, encodeTokens]; rfl
    · rw [List.drop_eq_getElem_cons hj, List.map_cons, List.map_cons, encodeTokens]; rfl
  · intro i hi
    exact (stepRecOk_iff_V hT hF hR hS hP hH hD hPow hpok hi).mp (hsok i hi)
  · -- ConclOkV
    simp only [ConclOkV, foundation_ofNat_nat]
    have hptok : ∀ j (hj : j < P.parse.length), 1 ≤ P.parse[j].tok ∧ P.parse[j].tok ≤ 16 :=
      fun j hj => ⟨(parseRecOk_tok_bounds hj (hpok j hj)).1, (parseRecOk_tok_bounds hj (hpok j hj)).2.1⟩
    have hsl : P.steps.length - 1 < P.steps.length := by omega
    rw [List.getElem?_eq_getElem hsl, List.getElem?_eq_getElem hconcl] at hlast
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlast
    refine ⟨P.steps.length - 1, hsl, by omega, ?_⟩
    obtain ⟨hsf, _, _, _, _, _⟩ := hS _ hsl
    obtain ⟨_, hpe, hpn, hpf⟩ := hP _ hconcl
    simp only [hsf, hpe, hpn, hpf]
    rcases hlast with hbot | ⟨⟨hpf', hpn'⟩, hseg⟩
    · left
      cases hfm : P.forms[P.steps[P.steps.length - 1].form]? with
      | none => rw [hfm] at hbot; cases hbot
      | some sf =>
        have hfl : P.steps[P.steps.length - 1].form < P.forms.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfm; cases hfm
        rw [List.getElem?_eq_getElem hfl] at hfm; cases hfm
        rw [List.getElem?_eq_getElem hfl] at hbot; simp only [beq_iff_eq] at hbot
        obtain ⟨hft, _, _, _, _, _, _⟩ := hF _ hfl
        exact ⟨hfl, by rw [hft]; exact hbot⟩
    · right
      have hpb := parseRecOk_tok_bounds hconcl (hpok _ hconcl)
      have hsig_mem : ∀ t ∈ toksOfForm σ, 1 ≤ t ∧ t ≤ 16 := fun t ht => toksOfForm_mem σ ht
      obtain ⟨hend_eq, hcode_eq⟩ := (parseSeg_eq_iff_horner hptok hconcl hpb.2.2.1 hpb.2.2.2 hsig_mem).mp hseg
      refine ⟨hpf', hpn', (toksOfForm σ).length, by omega, hend_eq.symm, ?_⟩
      rw [hH _ (le_of_lt hconcl), hPow _ (by omega), hH _ hpb.2.2.2]
      exact hcode_eq

/-- Unpack a `PADAGProof` from a Gödel-`β` pair `(c, d)` and counts on `ℕ`. -/
noncomputable def unpackDAGProof (c d nT nF nR nS nP conclP : ℕ) : PADAGProof :=
  let offF := dagOffF nT
  let offR := dagOffR nT nF
  let offS := dagOffS nT nF nR
  let offP := dagOffP nT nF nR nS
  { terms := (List.range nT).map fun i =>
      ⟨dagT c d i 0, dagT c d i 1, dagT c d i 2, dagT c d i 3, dagT c d i 4⟩
    forms := (List.range nF).map fun i =>
      ⟨dagF c d offF i 0, dagF c d offF i 1, dagF c d offF i 2, dagF c d offF i 3,
       dagF c d offF i 4, dagF c d offF i 5, dagF c d offF i 6⟩
    rws := (List.range nR).map fun e =>
      ⟨dagR c d offR e 0, dagR c d offR e 1, dagR c d offR e 2, dagR c d offR e 3,
       dagR c d offR e 4, dagR c d offR e 5, dagR c d offR e 6, dagR c d offR e 7⟩
    steps := (List.range nS).map fun i =>
      ⟨dagS c d offS i 0, dagS c d offS i 1, dagS c d offS i 2, dagS c d offS i 3,
       dagS c d offS i 4, dagS c d offS i 5⟩
    parse := (List.range nP).map fun j =>
      ⟨dagP c d offP j 0, dagP c d offP j 1, dagP c d offP j 2, dagP c d offP j 3⟩
    conclP := conclP }

/-- Backward `ℕ`-adequacy: every Gödel-`β` witness to `ValidDAGV` unpacks to a valid `PADAGProof`
of length `≤ a`. -/
theorem checkDAGCore_of_validDAGV_nat {restrict : Bool} {c d a : ℕ} {σ : ArithmeticSentence}
    (h : ValidDAGV (V := ℕ) restrict c d a (sentCode σ)) :
    ∃ P : PADAGProof, dagProofLen P ≤ a ∧ checkDAGCore restrict P σ = true := by
  simp only [ValidDAGV, ValidDAGVAt, foundation_ofNat_nat, foundation_le_nat_iff] at h
  rcases h with ⟨nT, _, nF, _, nR, _, nS, _, nP, _, conclP, hcP, hv⟩
  rcases hv with ⟨_, _, _, _, _, hs_pos, _, hC0, hBud, hH_end, hD_end, hP0,
    hTerms, hForms, hRws, hParse, hSteps, hConcl⟩
  set P := unpackDAGProof c d nT nF nR nS nP conclP
  have hlenT : P.terms.length = nT := by simp [P, unpackDAGProof]
  have hlenF : P.forms.length = nF := by simp [P, unpackDAGProof]
  have hlenR : P.rws.length = nR := by simp [P, unpackDAGProof]
  have hlenS : P.steps.length = nS := by simp [P, unpackDAGProof]
  have hlenP : P.parse.length = nP := by simp [P, unpackDAGProof]
  have hT : ∀ i (hi : i < P.terms.length),
      dagT c d i 0 = P.terms[i].tag ∧ dagT c d i 1 = P.terms[i].a1 ∧
      dagT c d i 2 = P.terms[i].a2 ∧ dagT c d i 3 = P.terms[i].minBv ∧
      dagT c d i 4 = P.terms[i].pos := fun i hi => by
    simp [P, unpackDAGProof]
  have hF : ∀ i (hi : i < P.forms.length),
      dagF c d (dagOffF P.terms.length) i 0 = P.forms[i].tag ∧
      dagF c d (dagOffF P.terms.length) i 1 = P.forms[i].a1 ∧
      dagF c d (dagOffF P.terms.length) i 2 = P.forms[i].a2 ∧
      dagF c d (dagOffF P.terms.length) i 3 = P.forms[i].bv ∧
      dagF c d (dagOffF P.terms.length) i 4 = P.forms[i].neg ∧
      dagF c d (dagOffF P.terms.length) i 5 = P.forms[i].sr ∧
      dagF c d (dagOffF P.terms.length) i 6 = P.forms[i].pr := fun i hi => by
    simp [P, unpackDAGProof]
  have hR : ∀ e (he : e < P.rws.length),
      dagR c d (dagOffR P.terms.length P.forms.length) e 0 = P.rws[e].isForm ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 1 = P.rws[e].kind ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 2 = P.rws[e].tIdx ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 3 = P.rws[e].depth ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 4 = P.rws[e].src ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 5 = P.rws[e].dst ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 6 = P.rws[e].c1 ∧
      dagR c d (dagOffR P.terms.length P.forms.length) e 7 = P.rws[e].c2 := fun e he => by
    simp [P, unpackDAGProof]
  have hS : ∀ i (hi : i < P.steps.length),
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 0 = P.steps[i].form ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 1 = P.steps[i].rule ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 2 = P.steps[i].a1 ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 3 = P.steps[i].a2 ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 4 = P.steps[i].a3 ∧
      dagS c d (dagOffS P.terms.length P.forms.length P.rws.length) i 5 = P.steps[i].a4 := fun i hi => by
    simp [P, unpackDAGProof]
  have hP : ∀ j (hj : j < P.parse.length),
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 0 = P.parse[j].tok ∧
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 1 = P.parse[j].endPos ∧
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 2 = P.parse[j].node ∧
      dagP c d (dagOffP P.terms.length P.forms.length P.rws.length P.steps.length) j 3 = P.parse[j].isForm := fun j hj => by
    simp [P, unpackDAGProof]
  -- Prove `dagC k = ((P.terms.take k).map TermRec.cost).sum`
  have hC : ∀ k ≤ nT, dagC c d nT k = ((P.terms.take k).map TermRec.cost).sum := by
    intro k
    induction k with
    | zero => intro _; simpa using hC0
    | succ k ih =>
      intro hk1
      have hk : k < nT := by omega
      have hstep := (hTerms k hk).2
      rw [take_cost_succ P.terms (by omega)]
      rw [← ih (le_of_lt hk)]
      obtain ⟨htag, ha1, _, _, _⟩ := hT k (by omega)
      simp only [TermCostStepV, foundation_ofNat_nat, htag, ha1] at hstep
      rcases hstep with ⟨ht23, heq⟩ | ⟨hn2, hn3, heq⟩
      · rw [heq]; rcases ht23 with h2 | h3
        · simp [TermRec.cost, h2]; omega
        · simp [TermRec.cost, h3]; omega
      · rw [heq]
        have hcost : P.terms[k].cost = 1 := by
          rcases h : P.terms[k].tag with _ | _ | _ | _ | _ <;> simp [TermRec.cost, h] at hn2 hn3 ⊢
        omega
  -- Prove `dagP32 k = 32 ^ k`
  have hPow : ∀ k ≤ nP, dagP32 c d (dagOffPow nT nF nR nS nP) k = 32 ^ k := by
    intro k
    induction k with
    | zero => intro _; simpa using hP0
    | succ k ih =>
      intro hk1
      have hk : k < nP := by omega
      have hst := (hParse k hk).2.2.2
      simp only [foundation_ofNat_nat] at hst
      rw [hst, ih (le_of_lt hk)]; ring
  -- Prove `dagH j` and `dagDH j` by backward induction on `nP - j`
  have hHD : ∀ d' ≤ nP,
      dagH c d (dagOffH nT nF nR nS nP) (nP - d') = encodeTokens ((P.parse.drop (nP - d')).map ParseRec.tok) ∧
      dagDH c d (dagOffD nT nF nR nS nP) (nP - d') =
        encodeTokens (((P.parse.drop (nP - d')).map ParseRec.tok).map flipTok) := by
    intro d'
    induction d' with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨by simpa [encodeTokens] using hH_end, by simpa [encodeTokens] using hD_end⟩
    | succ d' ih =>
      intro hd'1
      have hj : nP - (d' + 1) < nP := by omega
      have hjP : nP - (d' + 1) < P.parse.length := by omega
      have hsucc : nP - (d' + 1) + 1 = nP - d' := by omega
      obtain ⟨ihH, ihD⟩ := ih (by omega)
      have hp2 := (hParse (nP - (d' + 1)) hj).2
      simp only [HornerOkV, foundation_ofNat_nat] at hp2
      obtain ⟨hHstep, ⟨ft, _, hftrel, hDstep⟩, _⟩ := hp2
      have hft_eq : ft = flipTok (dagP c d (dagOffP nT nF nR nS) (nP - (d' + 1)) 0) :=
        (flipTokRelV_nat_iff _ _).mp hftrel
      obtain ⟨htok, _, _, _⟩ := hP (nP - (d' + 1)) hjP
      simp only [hlenT, hlenF, hlenR, hlenS] at htok
      rw [hsucc] at hHstep hDstep
      refine ⟨?_, ?_⟩
      · rw [hHstep, ihH, htok, List.drop_eq_getElem_cons hjP, List.map_cons, encodeTokens, hsucc]; rfl
      · rw [hDstep, hft_eq, ihD, htok, List.drop_eq_getElem_cons hjP, List.map_cons,
          List.map_cons, encodeTokens, hsucc]; rfl
  have hH : ∀ j ≤ P.parse.length,
      dagH c d (dagOffH P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length) j =
        encodeTokens ((P.parse.drop j).map ParseRec.tok) := fun j hj => by
    simp only [hlenT, hlenF, hlenR, hlenS, hlenP] at hj ⊢
    simpa [show nP - (nP - j) = j by omega] using (hHD (nP - j) (by omega)).1
  have hD : ∀ j ≤ P.parse.length,
      dagDH c d (dagOffD P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length) j =
        encodeTokens (((P.parse.drop j).map ParseRec.tok).map flipTok) := fun j hj => by
    simp only [hlenT, hlenF, hlenR, hlenS, hlenP] at hj ⊢
    simpa [show nP - (nP - j) = j by omega] using (hHD (nP - j) (by omega)).2
  have hPow' : ∀ k ≤ P.parse.length,
      dagP32 c d (dagOffPow P.terms.length P.forms.length P.rws.length P.steps.length P.parse.length) k = 32 ^ k := by
    intro k hk; simp only [hlenT, hlenF, hlenR, hlenS, hlenP] at hk ⊢; exact hPow k hk
  have hpok : ∀ j < P.parse.length, parseRecOk P.terms P.forms P.parse j = true := fun j hj => by
    apply (parseRecOk_iff_V hT hF hP hj).mpr
    simpa [hlenT, hlenF, hlenR, hlenS, hlenP] using (hParse j (by omega)).1
  have hptok : ∀ j (hj : j < P.parse.length), 1 ≤ P.parse[j].tok ∧ P.parse[j].tok ≤ 16 :=
    fun j hj => ⟨(parseRecOk_tok_bounds hj (hpok j hj)).1, (parseRecOk_tok_bounds hj (hpok j hj)).2.1⟩
  refine ⟨P, ?_, ?_⟩
  · have hsum := hC nT (le_refl nT)
    rw [show P.terms.take nT = P.terms by rw [← hlenT, List.take_length]] at hsum
    simp only [dagProofLen, hlenF, hlenR, hlenS, hlenP, ← hsum]
    exact hBud
  · simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by simp [P, unpackDAGProof, hcP]⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hpok⟩, ?_⟩, ?_⟩
    · intro i hi; exact (termRecOk_iff_V hT hi).mpr (hTerms i (by omega)).1
    · intro i hi
      apply (formStructOk_iff_V hT hF hi).mpr
      simpa [hlenT, hlenF] using (hForms i (by omega)).1
    · intro i hi
      apply (formNegOk_iff_V hF hi).mpr
      simpa [hlenT, hlenF] using (hForms i (by omega)).2.1
    · cases restrict
      · simp
      · simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        intro f hf
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        obtain ⟨_, _, _, _, _, hsr, hpr⟩ := hF i hi
        rw [← hsr, ← hpr]
        simpa [hlenT, ISIGMA1_RANK_BOUND] using (hForms i (by omega)).2.2
    · intro e he
      apply (rwRecOk_iff_V hT hF hR he).mpr
      simpa [hlenT, hlenF] using hRws e (by omega)
    · intro i hi
      apply (stepRecOk_iff_V hT hF hR hS hP hH hD hPow' hpok hi).mpr
      simpa [hlenT, hlenF, hlenR, hlenS, hlenP] using hSteps i (by omega)
    · simp only [ConclOkV, foundation_ofNat_nat] at hConcl
      rcases hConcl with ⟨lastIdx, hlastLt, hlastEq, hcase⟩
      have hlast_is : P.steps.length - 1 = lastIdx := by omega
      have hconcl_is : P.conclP = conclP := rfl
      have hcP_P : conclP < P.parse.length := by omega
      rw [hlast_is, hconcl_is, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hcP_P]
      obtain ⟨hsf, _, _, _, _, _⟩ := hS lastIdx (by omega)
      obtain ⟨_, hpe, hpn, hpf⟩ := hP conclP hcP_P
      simp only [hlenT, hlenF, hlenR, hlenS] at hsf hpe hpn hpf
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      rcases hcase with ⟨hfl, hft1⟩ | ⟨hpf1, hpn1, len, hlen, hend, hhor⟩
      · left
        rw [hsf] at hfl hft1
        have hflP : P.steps[lastIdx].form < P.forms.length := by omega
        rw [List.getElem?_eq_getElem hflP]
        simp only [beq_iff_eq]
        obtain ⟨hft, _, _, _, _, _, _⟩ := hF _ hflP
        simp only [hlenT] at hft; rw [hft] at hft1; exact hft1
      · right
        rw [hsf] at hpn1; rw [hpf] at hpf1; rw [hpn] at hpn1; rw [hpe] at hend hhor
        have hpb := parseRecOk_tok_bounds hcP_P (hpok conclP hcP_P)
        have hH1 := hH conclP (le_of_lt hcP_P); simp only [hlenT, hlenF, hlenR, hlenS, hlenP] at hH1
        have hH2 := hH P.parse[conclP].endPos hpb.2.2.2; simp only [hlenT, hlenF, hlenR, hlenS, hlenP] at hH2
        have hPw := hPow len (by omega)
        rw [hH1, hH2, hPw] at hhor
        have hsig_mem : ∀ t ∈ toksOfForm σ, 1 ≤ t ∧ t ≤ 16 := fun t ht => toksOfForm_mem σ ht
        have hseg_eq : parseSegTokens P.parse conclP = toksOfForm σ := by
          have hseg1 : parseSegTokens P.parse conclP =
              ((P.parse.drop conclP).take (P.parse[conclP].endPos - conclP)).map ParseRec.tok := by
            simp [parseSegTokens, List.getElem?_eq_getElem hcP_P]
          have hh := horner_seg_eq P.parse (le_of_lt hpb.2.2.1) hpb.2.2.2
          rw [← hseg1, show P.parse[conclP].endPos - conclP = len by omega] at hh
          rw [hh] at hhor
          have hcode : encodeTokens (parseSegTokens P.parse conclP) = encodeTokens (toksOfForm σ) := by
            unfold sentCode at hhor; omega
          refine encodeTokens_inj ?_ (fun t ht => by have := hsig_mem t ht; simp only [TOK_BASE]; omega) hcode
          intro t ht
          rw [hseg1, List.mem_map] at ht; rcases ht with ⟨r, hr, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take hr))
          have := hptok k hk; simp only [TOK_BASE]; omega
        exact ⟨⟨hpf1, hpn1⟩, hseg_eq⟩

/-! #### 5.3 Headline `ℕ`-Adequacy and Standard Proof Lifting -/

private lemma models_subst2_bnum_iff (θ : ArithmeticSemisentence 2) (k : ℕ) (σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ Semiformula.subst θ ![bnum k, bnum (sentCode σ)] ↔
      ℕ ⊧/![k, sentCode σ] θ := by
  change (ℕ ⊧/![] (Rew.subst ![bnum k, bnum (sentCode σ)] ▹ θ)) ↔ _
  simp only [Semiformula.Evalb, Semiformula.eval_rew, Function.comp_def, Rew.subst_bvar]
  have hv : (fun i : Fin 2 => Semiterm.val ![] Empty.elim (![bnum k, bnum (sentCode σ)] i)) =
      ![k, sentCode σ] := by
    funext i; fin_cases i
    · simp
    · simp
  have hemp : (fun x : Empty => Semiterm.val (M := ℕ) ![] Empty.elim ((Rew.subst ![bnum k, bnum (sentCode σ)]) &x)) =
      Empty.elim := funext fun x => x.elim
  rw [hv, hemp]

/-- Exact standard-model adequacy of `boxPA` against computable `proofSearchPA`. -/
theorem models_boxPA_iff (k : ℕ) (σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ boxPA k σ ↔ proofSearchPA k σ = true := by
  rw [boxPA, models_subst2_bnum_iff, boxPASemi_eval, proofSearchPA_iff_exists]
  constructor
  · rintro ⟨c, d, h⟩
    exact checkDAGCore_of_validDAGV_nat h
  · rintro ⟨P, hlen, hchk⟩
    obtain ⟨c, d, hval⟩ := validDAGV_nat_of_checkDAGCore hchk
    simp only [BoxCoreV, ValidDAGV, ValidDAGVAt, foundation_ofNat_nat, foundation_le_nat_iff] at hval ⊢
    rcases hval with ⟨nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP, hv⟩
    rcases hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨c, d, nT, hT.trans hlen, nF, hF.trans hlen, nR, hR.trans hlen,
      nS, hS.trans hlen, nP, hP.trans hlen, cP, hcP,
      h1.trans hlen, h2.trans hlen, h3.trans hlen, h4.trans hlen, h5.trans hlen,
      h6, h7, h8, h9.trans hlen, h10⟩

/-- Exact standard-model adequacy of `boxISigma1` against computable `proofSearchISigma1`. -/
theorem models_boxISigma1_iff (k : ℕ) (σ : ArithmeticSentence) :
    ℕ↓[ℒₒᵣ] ⊧ boxISigma1 k σ ↔ proofSearchISigma1 k σ = true := by
  rw [boxISigma1, models_subst2_bnum_iff, boxISigma1Semi_eval, proofSearchISigma1_iff_exists]
  constructor
  · rintro ⟨c, d, h⟩
    exact checkDAGCore_of_validDAGV_nat h
  · rintro ⟨P, hlen, hchk⟩
    obtain ⟨c, d, hval⟩ := validDAGV_nat_of_checkDAGCore hchk
    simp only [BoxCoreV, ValidDAGV, ValidDAGVAt, foundation_ofNat_nat, foundation_le_nat_iff] at hval ⊢
    rcases hval with ⟨nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP, hv⟩
    rcases hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨c, d, nT, hT.trans hlen, nF, hF.trans hlen, nR, hR.trans hlen,
      nS, hS.trans hlen, nP, hP.trans hlen, cP, hcP,
      h1.trans hlen, h2.trans hlen, h3.trans hlen, h4.trans hlen, h5.trans hlen,
      h6, h7, h8, h9.trans hlen, h10⟩

/-- Standard-proof lifting: any concrete `checkDAGCore`-valid `PADAGProof` lifts into every model
`V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁` (in fact `𝗜𝚺₀`) via `Δ₀`-absoluteness of `validDAGBody`. -/
theorem lift_std_proof {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {restrict : Bool} (P : PADAGProof) (σ : ArithmeticSentence)
    (h : checkDAGCore restrict P σ = true) :
    BoxCoreV restrict (dagProofLen P : V) (sentCode σ : V) := by
  obtain ⟨c, d, hnat⟩ := validDAGV_nat_of_checkDAGCore h
  have hevNat := (validDAGBody_eval (V := ℕ) restrict c d (dagProofLen P) (sentCode σ)).mpr hnat
  rw [validDAGBody_eq_toForm] at hevNat
  have hevV := (SmallD0.eval_cast_iff (V := V) (validDAGBodyAST restrict)
    ![c, d, dagProofLen P, sentCode σ]).mpr hevNat
  have hvec : (fun i : Fin 4 => (![c, d, dagProofLen P, sentCode σ] i : V)) =
      ![(c : V), (d : V), (dagProofLen P : V), (sentCode σ : V)] := by
    funext i; fin_cases i <;> rfl
  rw [hvec, ← validDAGBody_eq_toForm, validDAGBody_eval] at hevV
  exact ⟨(c : V), (d : V), hevV⟩

end StandardAdequacy

/-! ### 6. Internal Properties in `𝗜𝚺₀` (`boxCoreV_mono`, `boxCoreV_embed`, `boxCoreV_efq`) -/

section InternalISigma0

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

theorem boxCoreV_mono {restrict : Bool} {a b x : V} (hab : a ≤ b) :
    BoxCoreV restrict a x → BoxCoreV restrict b x := by
  rintro ⟨c, d, nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨c, d, nT, le_trans hT hab, nF, le_trans hF hab, nR, le_trans hR hab,
    nS, le_trans hS hab, nP, le_trans hP hab, cP, hcP,
    le_trans h1 hab, le_trans h2 hab, le_trans h3 hab, le_trans h4 hab, le_trans h5 hab,
    h6, h7, h8, le_trans h9 hab, h10⟩

theorem boxCoreV_embed {a x : V} : BoxCoreV true a x → BoxCoreV false a x := by
  rintro ⟨c, d, nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hTerms, hForms, hRws, hParse, hSteps, hConcl⟩
  refine ⟨c, d, nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hTerms, ?_, hRws, hParse, ?_, hConcl⟩
  · intro i hi
    exact ⟨(hForms i hi).1, (hForms i hi).2.1, trivial⟩
  · intro i hi
    have hs := hSteps i hi
    rcases hs with ⟨hf, hbv, ha34, hrule⟩
    refine ⟨hf, hbv, ha34, ?_⟩
    rcases hrule with h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · rcases h with ⟨hr8, ha1, ha2, phi0, rhs, sa, ca, phi1, phiS,
        u1, u2, hsa, hca, ht1, ht2, u3, htz, hphi, hrest⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hr8, ha1, ha2, phi0, rhs, sa, ca, phi1, phiS,
          u1, u2, hsa, hca, ht1, ht2, u3, htz, hphi, ?_⟩))))))))
      exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
        hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
        hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.1,
        trivial⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))

private lemma sentCode_falsum : sentCode ⊥ = 8 := rfl

private lemma parseRecOkV_tok_le_16 {c d nT nF nP offF offP j : V}
    (hp : ParseRecOkV c d nT nF nP offF offP j) :
    dagP c d offP j 0 ≤ 16 := by
  rcases hp with ⟨_, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
  · rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht | ht, _⟩ <;> rw [ht] <;> norm_num
  · rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht | ht | ht | ht, _⟩ | ⟨ht | ht, _⟩ | ⟨ht | ht, _⟩ <;>
      rw [ht] <;> norm_num

private lemma parseRecOkV_tok_lt_32 {c d nT nF nP offF offP j : V}
    (hp : ParseRecOkV c d nT nF nP offF offP j) :
    dagP c d offP j 0 < 32 :=
  lt_of_le_of_lt (parseRecOkV_tok_le_16 hp) (by norm_num)

/-- Zero-overhead Ex Falso Quodlibet inside any model `V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀`. -/
theorem boxCoreV_efq {restrict : Bool} {a x : V} :
    BoxCoreV restrict a (sentCode ⊥ : V) → BoxCoreV restrict a x := by
  rintro ⟨c, d, nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hTerms, hForms, hRws, hParse, hSteps, hConcl⟩
  refine ⟨c, d, nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hTerms, hForms, hRws, hParse, hSteps, ?_⟩
  rcases hConcl with ⟨lastIdx, hlastLt, hlastEq, hbot | hnorm⟩
  · exact ⟨lastIdx, hlastLt, hlastEq, Or.inl hbot⟩
  · refine ⟨lastIdx, hlastLt, hlastEq, Or.inl ?_⟩
    rcases hnorm with ⟨hpf, hpn, len, hlen, hend, hhor⟩
    have hp_ok := (hParse cP hcP).1
    have hh_ok := (hParse cP hcP).2
    have hlt_end : cP < dagP c d (dagOffP nT nF nR nS) cP 1 := hp_ok.1
    have hle_end : dagP c d (dagOffP nT nF nR nS) cP 1 ≤ nP := hp_ok.2.1
    have hlen_pos : 0 < len := by
      rcases eq_zero_or_pos len with rfl | hpos
      · rw [add_zero] at hend; exact (ne_of_lt hlt_end hend).elim
      · exact hpos
    obtain ⟨len', rfl⟩ := eq_succ_of_pos hlen_pos
    have hlen'_lt : len' < nP := by
      have h1' : len' + 1 ≤ nP := by
        calc len' + 1 ≤ cP + (len' + 1) := le_add_self
          _ = dagP c d (dagOffP nT nF nR nS) cP 1 := hend
          _ ≤ nP := hle_end
      exact lt_iff_succ_le.mpr h1'
    have hp32_step := (hParse len' hlen'_lt).2.2.2
    have htok_lt := parseRecOkV_tok_lt_32 hp_ok
    have h32_pos : (0 : V) < 32 := by norm_num
    have h8_lt : (8 : V) < 32 := by norm_num
    have hcode_eq : dagP c d (dagOffP nT nF nR nS) cP 0 +
        32 * dagH c d (dagOffH nT nF nR nS nP) (cP + 1) =
        8 + 32 * (dagP32 c d (dagOffPow nT nF nR nS nP) len' *
          dagH c d (dagOffH nT nF nR nS nP) (dagP c d (dagOffP nT nF nR nS) cP 1)) := by
      rw [← hh_ok.1, hhor, sentCode_falsum, Nat.cast_ofNat, hp32_step, mul_assoc]
    have hmod := congrArg (· % (32 : V)) hcode_eq
    rw [mul_comm (32 : V), mod_add_mul _ _ h32_pos, mod_eq_self_of_lt htok_lt,
      mul_comm (32 : V), mod_add_mul _ _ h32_pos, mod_eq_self_of_lt h8_lt] at hmod
    -- `parse[cP]` has `isForm = 1` and `tok = 8`, hence `node < nF` and `forms[node].tag = 1`
    rcases hp_ok.2.2 with ⟨his0, _⟩ | ⟨_, hn_lt, htok_cases⟩
    · rw [hpf] at his0; exact absurd his0 (by norm_num)
    · rw [hmod] at htok_cases
      rcases htok_cases with ⟨h78, _⟩ | ⟨_, _, hft1⟩ | ⟨h9, _⟩ | ⟨h13, _⟩ | ⟨h15, _⟩
      · exact absurd h78 (by norm_num)
      · rw [← hpn]; exact ⟨hn_lt, hft1⟩
      · rcases h9 with h9 | h9 | h9 | h9 <;> exact absurd h9 (by norm_num)
      · rcases h13 with h13 | h13 <;> exact absurd h13 (by norm_num)
      · rcases h15 with h15 | h15 <;> exact absurd h15 (by norm_num)

end InternalISigma0

/-! ### 7. Small-Bit-Length Witness Re-Packing (`boxCoreV_small_witness` in `𝗜𝚺₁`) -/

section SmallWitness

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

private lemma mul_add_lt_mul [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {K i n f : V} (hi : i < n) (hf : f < K) :
    K * i + f < K * n := calc
  K * i + f < K * i + K := by simpa using hf
  _ = K * (i + 1) := by rw [mul_add, mul_one]
  _ ≤ K * n := mul_le_mul_left (lt_iff_succ_le.mp hi)

private lemma div_lt_of_lt_mul [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {r K n : V} (_hK : 0 < K) (hr : r < K * n) :
    r / K < n := by
  by_contra hge
  have hle : n ≤ r / K := not_lt.mp hge
  have h1 : K * n ≤ r := calc
    K * n ≤ K * (r / K) := mul_le_mul_left hle
    _ = (r / K) * K := mul_comm K (r / K)
    _ ≤ (r / K) * K + r % K := le_self_add
    _ = r := by rw [mul_comm, div_add_mod]
  exact not_lt_of_ge h1 hr

private lemma totalLenV_expand [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    totalLenV nT nF nR nS nP = 6 * nT + 7 * nF + 8 * nR + 6 * nS + 7 * nP + 4 := by
  simp only [totalLenV, dagOffPow, dagOffD, dagOffH, dagOffP, dagOffS, dagOffR, dagOffF]
  ring

private lemma dagOffC_add_le_dagOffF [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT : V) :
    5 * nT + (nT + 1) = dagOffF nT := by
  simp only [dagOffF]; ring

private lemma dagOff_chain [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    5 * nT ≤ dagOffF nT ∧
    dagOffF nT ≤ dagOffR nT nF ∧
    dagOffR nT nF ≤ dagOffS nT nF nR ∧
    dagOffS nT nF nR ≤ dagOffP nT nF nR nS ∧
    dagOffP nT nF nR nS ≤ dagOffH nT nF nR nS nP ∧
    dagOffH nT nF nR nS nP ≤ dagOffD nT nF nR nS nP ∧
    dagOffD nT nF nR nS nP ≤ dagOffPow nT nF nR nS nP ∧
    dagOffPow nT nF nR nS nP ≤ totalLenV nT nF nR nS nP := by
  refine ⟨?_, le_self_add, le_self_add, le_self_add, le_self_add, ?_, ?_, ?_⟩
  · rw [← dagOffC_add_le_dagOffF]; exact le_self_add
  · simp only [dagOffD]; exact le_trans le_self_add le_self_add
  · simp only [dagOffPow]; exact le_trans le_self_add le_self_add
  · simp only [totalLenV]; exact le_trans le_self_add le_self_add

private lemma dagOffF_le_totalLenV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    dagOffF nT ≤ totalLenV nT nF nR nS nP := by
  have h := dagOff_chain nT nF nR nS nP
  exact le_trans h.2.1 (le_trans h.2.2.1 (le_trans h.2.2.2.1 (le_trans h.2.2.2.2.1
    (le_trans h.2.2.2.2.2.1 (le_trans h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)))))

private lemma dagOffR_le_totalLenV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    dagOffR nT nF ≤ totalLenV nT nF nR nS nP := by
  have h := dagOff_chain nT nF nR nS nP
  exact le_trans h.2.2.1 (le_trans h.2.2.2.1 (le_trans h.2.2.2.2.1
    (le_trans h.2.2.2.2.2.1 (le_trans h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2))))

private lemma dagOffS_le_totalLenV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    dagOffS nT nF nR ≤ totalLenV nT nF nR nS nP := by
  have h := dagOff_chain nT nF nR nS nP
  exact le_trans h.2.2.2.1 (le_trans h.2.2.2.2.1
    (le_trans h.2.2.2.2.2.1 (le_trans h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)))

private lemma dagOffP_le_totalLenV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    dagOffP nT nF nR nS ≤ totalLenV nT nF nR nS nP := by
  have h := dagOff_chain nT nF nR nS nP
  exact le_trans h.2.2.2.2.1 (le_trans h.2.2.2.2.2.1 (le_trans h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2))

private lemma dagOffH_le_totalLenV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    dagOffH nT nF nR nS nP ≤ totalLenV nT nF nR nS nP := by
  have h := dagOff_chain nT nF nR nS nP
  exact le_trans h.2.2.2.2.2.1 (le_trans h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)

private lemma dagOffD_le_totalLenV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    dagOffD nT nF nR nS nP ≤ totalLenV nT nF nR nS nP := by
  have h := dagOff_chain nT nF nR nS nP
  exact le_trans h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

private lemma dagOffPow_le_totalLenV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (nT nF nR nS nP : V) :
    dagOffPow nT nF nR nS nP ≤ totalLenV nT nF nR nS nP :=
  (dagOff_chain nT nF nR nS nP).2.2.2.2.2.2.2

/-! #### 7.1 Congruence of `ValidDAGVAt` Under Pointwise `beta` Agreement -/

section Congruences

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma termRecOkV_congr {c₁ d₁ c₂ d₂ nT i : V} (hi : i < nT)
    (hT : ∀ j < nT, ∀ f < 5, dagT c₁ d₁ j f = dagT c₂ d₂ j f) :
    TermRecOkV c₁ d₁ i ↔ TermRecOkV c₂ d₂ i := by
  have h0 := hT i hi 0 (by norm_num)
  have h1 := hT i hi 1 (by norm_num)
  have h2 := hT i hi 2 (by norm_num)
  have h3 := hT i hi 3 (by norm_num)
  have h4 := hT i hi 4 (by norm_num)
  simp only [TermRecOkV, h0, h1, h2, h3, h4]
  refine or_congr_right (or_congr_right (or_congr_right (and_congr_right fun _ =>
    and_congr_right fun ha1 => and_congr_right fun ha2 => ?_)))
  rw [hT _ (lt_trans ha1 hi) 3 (by norm_num), hT _ (lt_trans ha2 hi) 3 (by norm_num),
    hT _ (lt_trans ha1 hi) 4 (by norm_num), hT _ (lt_trans ha2 hi) 4 (by norm_num)]

private lemma isBallBodyV_congr {c₁ d₁ c₂ d₂ nT nF offF₁ offF₂ body : V} (hb : body < nF)
    (hT : ∀ j < nT, ∀ f < 5, dagT c₁ d₁ j f = dagT c₂ d₂ j f)
    (hF : ∀ j < nF, ∀ f < 7, dagF c₁ d₁ offF₁ j f = dagF c₂ d₂ offF₂ j f) :
    IsBallBodyV c₁ d₁ nT nF offF₁ body ↔ IsBallBodyV c₂ d₂ nT nF offF₂ body := by
  simp only [IsBallBodyV, hF body hb 0 (by norm_num), hF body hb 1 (by norm_num),
    hF body hb 2 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [hF _ h1 0 (by norm_num), hF _ h2 5 (by norm_num), hF _ h2 6 (by norm_num),
    hF _ h1 1 (by norm_num), hF _ h1 2 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun ht1 => and_congr_right fun ht2 => ?_
  rw [hT _ ht1 0 (by norm_num), hT _ ht1 1 (by norm_num), hT _ ht2 4 (by norm_num)]

private lemma isBexBodyV_congr {c₁ d₁ c₂ d₂ nT nF offF₁ offF₂ body : V} (hb : body < nF)
    (hT : ∀ j < nT, ∀ f < 5, dagT c₁ d₁ j f = dagT c₂ d₂ j f)
    (hF : ∀ j < nF, ∀ f < 7, dagF c₁ d₁ offF₁ j f = dagF c₂ d₂ offF₂ j f) :
    IsBexBodyV c₁ d₁ nT nF offF₁ body ↔ IsBexBodyV c₂ d₂ nT nF offF₂ body := by
  simp only [IsBexBodyV, hF body hb 0 (by norm_num), hF body hb 1 (by norm_num),
    hF body hb 2 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [hF _ h1 0 (by norm_num), hF _ h2 5 (by norm_num), hF _ h2 6 (by norm_num),
    hF _ h1 1 (by norm_num), hF _ h1 2 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun ht1 => and_congr_right fun ht2 => ?_
  rw [hT _ ht1 0 (by norm_num), hT _ ht1 1 (by norm_num), hT _ ht2 4 (by norm_num)]

private lemma formStructOkV_congr {c₁ d₁ c₂ d₂ nT nF offF₁ offF₂ i : V} (hi : i < nF)
    (hT : ∀ j < nT, ∀ f < 5, dagT c₁ d₁ j f = dagT c₂ d₂ j f)
    (hF : ∀ j < nF, ∀ f < 7, dagF c₁ d₁ offF₁ j f = dagF c₂ d₂ offF₂ j f) :
    FormStructOkV c₁ d₁ nT nF offF₁ i ↔ FormStructOkV c₂ d₂ nT nF offF₂ i := by
  simp only [FormStructOkV, hF i hi 0 (by norm_num), hF i hi 1 (by norm_num),
    hF i hi 2 (by norm_num), hF i hi 3 (by norm_num), hF i hi 4 (by norm_num),
    hF i hi 5 (by norm_num), hF i hi 6 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    or_congr_right (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [hT _ h1 3 (by norm_num), hT _ h2 3 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [hF _ (lt_trans h1 hi) 3 (by norm_num), hF _ (lt_trans h2 hi) 3 (by norm_num),
      hF _ (lt_trans h1 hi) 5 (by norm_num), hF _ (lt_trans h2 hi) 5 (by norm_num),
      hF _ (lt_trans h1 hi) 6 (by norm_num), hF _ (lt_trans h2 hi) 6 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun _ => ?_
    rw [hF _ (lt_trans h1 hi) 3 (by norm_num), hF _ (lt_trans h1 hi) 6 (by norm_num),
      isBallBodyV_congr (lt_trans h1 hi) hT hF]
  · refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun _ => ?_
    rw [hF _ (lt_trans h1 hi) 3 (by norm_num), hF _ (lt_trans h1 hi) 5 (by norm_num),
      isBexBodyV_congr (lt_trans h1 hi) hT hF]

private lemma formNegOkV_congr {c₁ d₁ c₂ d₂ nF offF₁ offF₂ i : V} (hi : i < nF)
    (hF : ∀ j < nF, ∀ f < 7, dagF c₁ d₁ offF₁ j f = dagF c₂ d₂ offF₂ j f) :
    FormNegOkV c₁ d₁ nF offF₁ i ↔ FormNegOkV c₂ d₂ nF offF₂ i := by
  simp only [FormNegOkV, hF i hi 0 (by norm_num), hF i hi 1 (by norm_num),
    hF i hi 2 (by norm_num), hF i hi 3 (by norm_num), hF i hi 4 (by norm_num),
    hF i hi 5 (by norm_num), hF i hi 6 (by norm_num)]
  refine and_congr_right fun hn => ?_
  rw [hF _ hn 4 (by norm_num), hF _ hn 3 (by norm_num), hF _ hn 5 (by norm_num),
    hF _ hn 6 (by norm_num), hF _ hn 0 (by norm_num), hF _ hn 1 (by norm_num),
    hF _ hn 2 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ =>
    or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr_right
      (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))))))
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h1 =>
      and_congr_right fun h2 => ?_
    rw [hF _ h1 4 (by norm_num), hF _ h2 4 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h1 =>
      and_congr_right fun h2 => ?_
    rw [hF _ h1 4 (by norm_num), hF _ h2 4 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h1 => ?_
    rw [hF _ h1 4 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h1 => ?_
    rw [hF _ h1 4 (by norm_num)]

private lemma rwChildMatchV_congr {c₁ d₁ c₂ d₂ nR offR₁ offR₂ w k ti dep s dt ch : V}
    (hch : ch < nR)
    (hR : ∀ j < nR, ∀ f < 8, dagR c₁ d₁ offR₁ j f = dagR c₂ d₂ offR₂ j f) :
    RwChildMatchV c₁ d₁ offR₁ w k ti dep s dt ch ↔
      RwChildMatchV c₂ d₂ offR₂ w k ti dep s dt ch := by
  simp only [RwChildMatchV, hR ch hch 0 (by norm_num), hR ch hch 1 (by norm_num),
    hR ch hch 2 (by norm_num), hR ch hch 3 (by norm_num), hR ch hch 4 (by norm_num),
    hR ch hch 5 (by norm_num)]

private lemma rwRecOkV_congr {c₁ d₁ c₂ d₂ nT nF nR offF₁ offF₂ offR₁ offR₂ e : V} (he : e < nR)
    (hT : ∀ j < nT, ∀ f < 5, dagT c₁ d₁ j f = dagT c₂ d₂ j f)
    (hF : ∀ j < nF, ∀ f < 7, dagF c₁ d₁ offF₁ j f = dagF c₂ d₂ offF₂ j f)
    (hR : ∀ j < nR, ∀ f < 8, dagR c₁ d₁ offR₁ j f = dagR c₂ d₂ offR₂ j f) :
    RwRecOkV c₁ d₁ nT nF offF₁ offR₁ e ↔ RwRecOkV c₂ d₂ nT nF offF₂ offR₂ e := by
  simp only [RwRecOkV, hR e he 0 (by norm_num), hR e he 1 (by norm_num),
    hR e he 2 (by norm_num), hR e he 3 (by norm_num), hR e he 4 (by norm_num),
    hR e he 5 (by norm_num), hR e he 6 (by norm_num), hR e he 7 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (or_congr ?_ ?_)
  · refine or_congr_left (and_congr_right fun _ => and_congr_right fun ht => ?_)
    rw [hT _ ht 3 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun hs => and_congr_right fun hd => ?_
    rw [hT _ hs 0 (by norm_num), hT _ hs 1 (by norm_num), hT _ hs 2 (by norm_num),
      hT _ hd 0 (by norm_num), hT _ hd 1 (by norm_num), hT _ hd 2 (by norm_num)]
    refine or_congr_right (or_congr ?_ (or_congr_right ?_))
    · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        or_congr_right (or_congr_left (and_congr_right fun _ =>
          or_congr_left (and_congr_right fun _ => and_congr_right fun _ =>
            and_congr_right fun h1 => and_congr_right fun h2 => ?_)))
      rw [hT _ h1 0 (by norm_num), hT _ h1 1 (by norm_num), hT _ h2 0 (by norm_num)]
    · refine and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun hc1 => and_congr_right fun hc2 => ?_
      rw [rwChildMatchV_congr (lt_trans hc1 he) hR, rwChildMatchV_congr (lt_trans hc2 he) hR]
  · refine and_congr_right fun _ => and_congr_right fun hs => and_congr_right fun hd => ?_
    rw [hF _ hs 0 (by norm_num), hF _ hs 1 (by norm_num), hF _ hs 2 (by norm_num),
      hF _ hs 3 (by norm_num), hF _ hd 0 (by norm_num), hF _ hd 1 (by norm_num),
      hF _ hd 2 (by norm_num), hF _ hd 3 (by norm_num)]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      or_congr_right (or_congr ?_ (or_congr ?_ ?_))
    · refine and_congr_right fun _ => and_congr_right fun hc1 => and_congr_right fun hc2 => ?_
      rw [rwChildMatchV_congr (lt_trans hc1 he) hR, rwChildMatchV_congr (lt_trans hc2 he) hR]
    · refine and_congr_right fun _ => and_congr_right fun hc1 => and_congr_right fun hc2 => ?_
      rw [rwChildMatchV_congr (lt_trans hc1 he) hR, rwChildMatchV_congr (lt_trans hc2 he) hR]
    · refine and_congr_right fun _ => and_congr_right fun hc1 => and_congr_right fun _ => ?_
      rw [rwChildMatchV_congr (lt_trans hc1 he) hR]

private lemma parseRecOkV_congr {c₁ d₁ c₂ d₂ nT nF nP offF₁ offF₂ offP₁ offP₂ j : V} (hj : j < nP)
    (hT : ∀ k < nT, ∀ f < 5, dagT c₁ d₁ k f = dagT c₂ d₂ k f)
    (hF : ∀ k < nF, ∀ f < 7, dagF c₁ d₁ offF₁ k f = dagF c₂ d₂ offF₂ k f)
    (hP : ∀ k < nP, ∀ f < 4, dagP c₁ d₁ offP₁ k f = dagP c₂ d₂ offP₂ k f) :
    ParseRecOkV c₁ d₁ nT nF nP offF₁ offP₁ j ↔ ParseRecOkV c₂ d₂ nT nF nP offF₂ offP₂ j := by
  simp only [ParseRecOkV, hP j hj 0 (by norm_num), hP j hj 1 (by norm_num),
    hP j hj 2 (by norm_num), hP j hj 3 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · refine and_congr_right fun _ => and_congr_right fun hn => ?_
    rw [hT _ hn 0 (by norm_num), hT _ hn 1 (by norm_num), hT _ hn 2 (by norm_num)]
    refine or_congr_right (or_congr_right (or_congr_right (or_congr ?_ ?_)))
    · refine and_congr_right fun _ => and_congr_right fun hj1 => ?_
      rw [hP _ hj1 3 (by norm_num), hP _ hj1 1 (by norm_num), hP _ hj1 2 (by norm_num)]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun hn1 => ?_
      rw [hT _ hn1 0 (by norm_num), hT _ hn1 1 (by norm_num)]
    · refine and_congr_right fun _ => and_congr_right fun hj1 => ?_
      rw [hP _ hj1 3 (by norm_num), hP _ hj1 1 (by norm_num), hP _ hj1 2 (by norm_num)]
      refine and_congr_right fun _ => and_congr_right fun hp1 => ?_
      rw [hP _ hp1 3 (by norm_num), hP _ hp1 1 (by norm_num), hP _ hp1 2 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun hn => ?_
    rw [hF _ hn 0 (by norm_num), hF _ hn 1 (by norm_num), hF _ hn 2 (by norm_num)]
    refine or_congr_right (or_congr_right (or_congr ?_ (or_congr ?_ ?_)))
    · refine and_congr_right fun _ => and_congr_right fun hj1 => ?_
      rw [hP _ hj1 3 (by norm_num), hP _ hj1 1 (by norm_num), hP _ hj1 2 (by norm_num)]
      refine and_congr_right fun _ => and_congr_right fun hp1 => ?_
      rw [hP _ hp1 3 (by norm_num), hP _ hp1 1 (by norm_num), hP _ hp1 2 (by norm_num)]
    · refine and_congr_right fun _ => and_congr_right fun hj1 => ?_
      rw [hP _ hj1 3 (by norm_num), hP _ hj1 1 (by norm_num), hP _ hj1 2 (by norm_num)]
      refine and_congr_right fun _ => and_congr_right fun hp1 => ?_
      rw [hP _ hp1 3 (by norm_num), hP _ hp1 1 (by norm_num), hP _ hp1 2 (by norm_num)]
    · refine and_congr_right fun _ => and_congr_right fun hj1 => ?_
      rw [hP _ hj1 3 (by norm_num), hP _ hj1 1 (by norm_num), hP _ hj1 2 (by norm_num)]

private lemma unwrapImpV_congr {c₁ d₁ c₂ d₂ nF offF₁ offF₂ idx p q : V}
    (hF : ∀ k < nF, ∀ f < 7, dagF c₁ d₁ offF₁ k f = dagF c₂ d₂ offF₂ k f) :
    UnwrapImpV c₁ d₁ nF offF₁ idx p q ↔ UnwrapImpV c₂ d₂ nF offF₂ idx p q := by
  simp only [UnwrapImpV]
  refine and_congr_right fun hidx => ?_
  rw [hF _ hidx 0 (by norm_num), hF _ hidx 1 (by norm_num), hF _ hidx 2 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  rw [hF _ h1 4 (by norm_num)]

private lemma stepRecOkV_congr {restrict : Bool}
    {c₁ d₁ c₂ d₂ nT nF nR nS nP offF₁ offF₂ offR₁ offR₂ offS₁ offS₂
      offP₁ offP₂ offH₁ offH₂ offD₁ offD₂ offPow₁ offPow₂ i : V}
    (hi : i < nS)
    (hT : ∀ k < nT, ∀ f < 5, dagT c₁ d₁ k f = dagT c₂ d₂ k f)
    (hF : ∀ k < nF, ∀ f < 7, dagF c₁ d₁ offF₁ k f = dagF c₂ d₂ offF₂ k f)
    (hR : ∀ k < nR, ∀ f < 8, dagR c₁ d₁ offR₁ k f = dagR c₂ d₂ offR₂ k f)
    (hS : ∀ k < nS, ∀ f < 6, dagS c₁ d₁ offS₁ k f = dagS c₂ d₂ offS₂ k f)
    (hP : ∀ k < nP, ∀ f < 4, dagP c₁ d₁ offP₁ k f = dagP c₂ d₂ offP₂ k f)
    (hH : ∀ k ≤ nP, dagH c₁ d₁ offH₁ k = dagH c₂ d₂ offH₂ k)
    (hD : ∀ k ≤ nP, dagDH c₁ d₁ offD₁ k = dagDH c₂ d₂ offD₂ k)
    (hPow : ∀ k ≤ nP, dagP32 c₁ d₁ offPow₁ k = dagP32 c₂ d₂ offPow₂ k)
    (hPend : ∀ j < nP, dagP c₂ d₂ offP₂ j 1 ≤ nP) :
    StepRecOkV restrict c₁ d₁ nT nF nR nP offF₁ offR₁ offS₁ offP₁ offH₁ offD₁ offPow₁ i ↔
      StepRecOkV restrict c₂ d₂ nT nF nR nP offF₂ offR₂ offS₂ offP₂ offH₂ offD₂ offPow₂ i := by
  simp only [StepRecOkV, hS i hi 0 (by norm_num), hS i hi 1 (by norm_num),
    hS i hi 2 (by norm_num), hS i hi 3 (by norm_num), hS i hi 4 (by norm_num),
    hS i hi 5 (by norm_num)]
  refine and_congr_right fun hfm => ?_
  rw [hF _ hfm 3 (by norm_num), hF _ hfm 0 (by norm_num), hF _ hfm 1 (by norm_num)]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    or_congr_right (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_
      (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))))))))
  · simp only [unwrapImpV_congr hF]
  · simp only [unwrapImpV_congr hF]
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => ?_
    simp only [unwrapImpV_congr hF]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun hp => and_congr_right fun hq => ?_
    rw [hF _ hp 4 (by norm_num), hF _ hq 4 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ha1 =>
      exists_congr fun _ => exists_congr fun _ => ?_
    simp only [unwrapImpV_congr hF]
    refine and_congr_right fun _ => and_congr_right fun hl => ?_
    rw [hF _ hl 0 (by norm_num), hF _ hl 1 (by norm_num),
      hR _ ha1 0 (by norm_num), hR _ ha1 1 (by norm_num), hR _ ha1 3 (by norm_num),
      hR _ ha1 4 (by norm_num), hR _ ha1 5 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => ?_
    simp only [unwrapImpV_congr hF]
    refine and_congr_right fun _ => and_congr_right fun hl => and_congr_right fun _ => ?_
    rw [hF _ hl 0 (by norm_num), hF _ hl 1 (by norm_num)]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun hap => and_congr_right fun haq => ?_
    rw [hF _ hap 0 (by norm_num), hF _ haq 0 (by norm_num),
      hF _ hap 1 (by norm_num), hF _ haq 1 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun ha1 =>
      exists_congr fun _ => exists_congr fun _ => ?_
    simp only [unwrapImpV_congr hF]
    refine and_congr_right fun _ => and_congr_right fun hr => ?_
    rw [hF _ hr 0 (by norm_num), hF _ hr 1 (by norm_num),
      hR _ ha1 0 (by norm_num), hR _ ha1 1 (by norm_num), hR _ ha1 3 (by norm_num),
      hR _ ha1 4 (by norm_num), hR _ ha1 5 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun ha2 => ?_
    rw [hP _ ha2 3 (by norm_num), hP _ ha2 2 (by norm_num), hP _ ha2 1 (by norm_num)]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun m =>
      and_congr_right fun _ => and_congr_right fun hend => ?_
    have he_le : dagP c₂ d₂ offP₂ (dagS c₂ d₂ offS₂ i 3) 1 ≤ nP := hPend _ ha2
    have hlen_le : ((toksOfForm paMinusAxioms[m.val]).length : V) ≤ nP := by
      calc ((toksOfForm paMinusAxioms[m.val]).length : V)
          ≤ dagS c₂ d₂ offS₂ i 3 + ((toksOfForm paMinusAxioms[m.val]).length : V) := le_add_self
        _ = dagP c₂ d₂ offP₂ (dagS c₂ d₂ offS₂ i 3) 1 := hend.symm
        _ ≤ nP := he_le
    rw [hH _ (le_of_lt ha2), hPow _ hlen_le, hH _ he_le]
  · refine and_congr_right fun _ => and_congr_right fun ha1 => and_congr_right fun ha2 =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => ?_
    simp only [unwrapImpV_congr hF]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun hsa => and_congr_right fun hca => ?_
    rw [hF _ hsa 0 (by norm_num), hF _ hca 0 (by norm_num),
      hF _ hsa 1 (by norm_num), hF _ hca 1 (by norm_num),
      hR _ ha1 0 (by norm_num), hR _ ha1 1 (by norm_num), hR _ ha1 2 (by norm_num),
      hR _ ha1 3 (by norm_num), hR _ ha1 4 (by norm_num), hR _ ha1 5 (by norm_num),
      hR _ ha2 0 (by norm_num), hR _ ha2 1 (by norm_num),
      hR _ ha2 3 (by norm_num), hR _ ha2 4 (by norm_num), hR _ ha2 5 (by norm_num)]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun htz => and_congr_right fun hphi => ?_
    rw [hT _ htz 0 (by norm_num), hF _ hphi 5 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun ha1 => and_congr_right fun ha2 =>
      exists_congr fun _ => exists_congr fun _ => ?_
    rw [hS _ (lt_trans ha1 hi) 0 (by norm_num), hS _ (lt_trans ha2 hi) 0 (by norm_num),
      unwrapImpV_congr hF]
  · refine and_congr_right fun _ => and_congr_right fun ha1 => and_congr_right fun ha2 => ?_
    rw [hS _ (lt_trans ha1 hi) 0 (by norm_num),
      hR _ ha2 0 (by norm_num), hR _ ha2 1 (by norm_num), hR _ ha2 3 (by norm_num),
      hR _ ha2 4 (by norm_num), hR _ ha2 5 (by norm_num)]
  · refine and_congr_right fun _ => and_congr_right fun ha1 => and_congr_right fun ha2 =>
      and_congr_right fun ha3 => and_congr_right fun ha4 => and_congr_right fun ha31 => ?_
    rw [hS _ (lt_trans ha1 hi) 0 (by norm_num), hS _ (lt_trans ha2 hi) 0 (by norm_num),
      hP _ ha3 3 (by norm_num), hP _ ha3 2 (by norm_num), hP _ ha3 0 (by norm_num),
      hP _ ha4 3 (by norm_num), hP _ ha4 2 (by norm_num), hP _ ha4 1 (by norm_num),
      hP _ ha31 1 (by norm_num)]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hpl => ?_
    rw [hP _ hpl 2 (by norm_num)]
    refine and_congr_right fun _ => exists_congr fun len => and_congr_right fun hlen => ?_
    have hlen_le : len ≤ nP := le_iff_lt_succ.mpr hlen
    rw [hH _ (le_of_lt ha31), hPow _ hlen_le, hD _ (hPend _ ha4),
      hD _ (le_of_lt ha4), hH _ (hPend _ ha31)]

theorem ValidDAGVAt_congr {restrict : Bool}
    {c₁ d₁ c₂ d₂ a x nT nF nR nS nP conclP : V}
    (hagree : ∀ idx < totalLenV nT nF nR nS nP, beta c₁ d₁ idx = beta c₂ d₂ idx) :
    ValidDAGVAt restrict c₁ d₁ a x nT nF nR nS nP conclP →
      ValidDAGVAt restrict c₂ d₂ a x nT nF nR nS nP conclP := by
  have hT : ∀ j < nT, ∀ f < 5, dagT c₁ d₁ j f = dagT c₂ d₂ j f := fun j hj f hf =>
    hagree _ (lt_of_lt_of_le (mul_add_lt_mul hj hf)
      (le_trans (dagOff_chain nT nF nR nS nP).1 (dagOffF_le_totalLenV nT nF nR nS nP)))
  have hC : ∀ k ≤ nT, dagC c₁ d₁ nT k = dagC c₂ d₂ nT k := fun k hk => by
    apply hagree
    have hlt : 5 * nT + k < dagOffF nT := by
      rw [← dagOffC_add_le_dagOffF]
      simpa using (le_iff_lt_succ.mp hk)
    exact lt_of_lt_of_le hlt (dagOffF_le_totalLenV nT nF nR nS nP)
  have hF : ∀ j < nF, ∀ f < 7, dagF c₁ d₁ (dagOffF nT) j f = dagF c₂ d₂ (dagOffF nT) j f :=
    fun j hj f hf => by
      apply hagree
      rw [add_assoc]
      have hlt : dagOffF nT + (7 * j + f) < dagOffR nT nF := by
        simp only [dagOffR]; simpa using mul_add_lt_mul hj hf
      exact lt_of_lt_of_le hlt (dagOffR_le_totalLenV nT nF nR nS nP)
  have hR : ∀ e < nR, ∀ f < 8,
      dagR c₁ d₁ (dagOffR nT nF) e f = dagR c₂ d₂ (dagOffR nT nF) e f :=
    fun e he f hf => by
      apply hagree
      rw [add_assoc]
      have hlt : dagOffR nT nF + (8 * e + f) < dagOffS nT nF nR := by
        simp only [dagOffS]; simpa using mul_add_lt_mul he hf
      exact lt_of_lt_of_le hlt (dagOffS_le_totalLenV nT nF nR nS nP)
  have hS : ∀ i < nS, ∀ f < 6,
      dagS c₁ d₁ (dagOffS nT nF nR) i f = dagS c₂ d₂ (dagOffS nT nF nR) i f :=
    fun i hi f hf => by
      apply hagree
      rw [add_assoc]
      have hlt : dagOffS nT nF nR + (6 * i + f) < dagOffP nT nF nR nS := by
        simp only [dagOffP]; simpa using mul_add_lt_mul hi hf
      exact lt_of_lt_of_le hlt (dagOffP_le_totalLenV nT nF nR nS nP)
  have hP : ∀ j < nP, ∀ f < 4,
      dagP c₁ d₁ (dagOffP nT nF nR nS) j f = dagP c₂ d₂ (dagOffP nT nF nR nS) j f :=
    fun j hj f hf => by
      apply hagree
      rw [add_assoc]
      have hlt : dagOffP nT nF nR nS + (4 * j + f) < dagOffH nT nF nR nS nP := by
        simp only [dagOffH]; simpa using mul_add_lt_mul hj hf
      exact lt_of_lt_of_le hlt (dagOffH_le_totalLenV nT nF nR nS nP)
  have hH : ∀ j ≤ nP,
      dagH c₁ d₁ (dagOffH nT nF nR nS nP) j = dagH c₂ d₂ (dagOffH nT nF nR nS nP) j :=
    fun j hj => by
      apply hagree
      have hlt : dagOffH nT nF nR nS nP + j < dagOffD nT nF nR nS nP := by
        simp only [dagOffD, add_assoc]; simpa using (le_iff_lt_succ.mp hj)
      exact lt_of_lt_of_le hlt (dagOffD_le_totalLenV nT nF nR nS nP)
  have hD : ∀ j ≤ nP,
      dagDH c₁ d₁ (dagOffD nT nF nR nS nP) j = dagDH c₂ d₂ (dagOffD nT nF nR nS nP) j :=
    fun j hj => by
      apply hagree
      have hlt : dagOffD nT nF nR nS nP + j < dagOffPow nT nF nR nS nP := by
        simp only [dagOffPow, add_assoc]; simpa using (le_iff_lt_succ.mp hj)
      exact lt_of_lt_of_le hlt (dagOffPow_le_totalLenV nT nF nR nS nP)
  have hPow : ∀ k ≤ nP,
      dagP32 c₁ d₁ (dagOffPow nT nF nR nS nP) k = dagP32 c₂ d₂ (dagOffPow nT nF nR nS nP) k :=
    fun k hk => by
      apply hagree
      simp only [totalLenV, add_assoc]; simpa using (le_iff_lt_succ.mp hk)
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, hC0, hBud, hHend, hDend, hP0,
    hTerms, hForms, hRws, hParse, hSteps, hConcl⟩
  have hPend : ∀ j < nP, dagP c₂ d₂ (dagOffP nT nF nR nS) j 1 ≤ nP := fun j hj => by
    rw [← hP j hj 1 (by norm_num)]
    exact (hParse j hj).1.2.1
  refine ⟨h1, h2, h3, h4, h5, h6, h7,
    by rw [← hC 0 (Arithmetic.zero_le nT)]; exact hC0,
    by rw [← hC nT (le_refl nT)]; exact hBud,
    by rw [← hH nP (le_refl nP)]; exact hHend,
    by rw [← hD nP (le_refl nP)]; exact hDend,
    by rw [← hPow 0 (Arithmetic.zero_le nP)]; exact hP0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨(termRecOkV_congr hi hT).mp (hTerms i hi).1, ?_⟩
    have hcs := (hTerms i hi).2
    simp only [TermCostStepV, hT i hi 0 (by norm_num), hT i hi 1 (by norm_num),
      hC i (le_of_lt hi), hC (i + 1) (lt_iff_succ_le.mp hi)] at hcs
    exact hcs
  · intro i hi
    refine ⟨(formStructOkV_congr hi hT hF).mp (hForms i hi).1,
      (formNegOkV_congr hi hF).mp (hForms i hi).2.1, ?_⟩
    cases restrict
    · trivial
    · have hr := (hForms i hi).2.2
      rw [hF i hi 5 (by norm_num), hF i hi 6 (by norm_num)] at hr
      exact hr
  · intro e he
    exact (rwRecOkV_congr he hT hF hR).mp (hRws e he)
  · intro j hj
    refine ⟨(parseRecOkV_congr hj hT hF hP).mp (hParse j hj).1, ?_⟩
    have hh := (hParse j hj).2
    simp only [HornerOkV, hP j hj 0 (by norm_num), hH j (le_of_lt hj),
      hH (j + 1) (lt_iff_succ_le.mp hj), hD j (le_of_lt hj), hD (j + 1) (lt_iff_succ_le.mp hj),
      hPow j (le_of_lt hj), hPow (j + 1) (lt_iff_succ_le.mp hj)] at hh
    exact hh
  · intro i hi
    exact (stepRecOkV_congr hi hT hF hR hS hP hH hD hPow hPend).mp (hSteps i hi)
  · rcases hConcl with ⟨lastIdx, hlastLt, hlastEq, hcase⟩
    refine ⟨lastIdx, hlastLt, hlastEq, ?_⟩
    rw [hS lastIdx hlastLt 0 (by norm_num), hP conclP h7 3 (by norm_num),
      hP conclP h7 2 (by norm_num), hP conclP h7 1 (by norm_num)] at hcase
    rcases hcase with ⟨hfl, hft1⟩ | ⟨hpf, hpn, len, hlen, hend, hhor⟩
    · left; rw [hF _ hfl 0 (by norm_num)] at hft1; exact ⟨hfl, hft1⟩
    · right
      rw [hH conclP (le_of_lt h7), hPow len (le_iff_lt_succ.mpr hlen), hH _ (hPend conclP h7)] at hhor
      exact ⟨hpf, hpn, len, hlen, hend, hhor⟩

end Congruences

/-! #### 7.2 Uniform Entry Upper Bounds and `boxCoreV_small_witness` in `𝗜𝚺₁` -/

section SmallWitnessISigma1

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma exp_five_eq_32 : Exp.exp (5 : V) = 32 := by
  have h1 : (5 : V) = 4 + 1 := by norm_num
  have h2 : (4 : V) = 3 + 1 := by norm_num
  have h3 : (3 : V) = 2 + 1 := by norm_num
  have h4 : (2 : V) = 1 + 1 := by norm_num
  have h5 : (1 : V) = 0 + 1 := by norm_num
  rw [h1, exp_succ, h2, exp_succ, h3, exp_succ, h4, exp_succ, h5, exp_succ, exp_zero]
  norm_num

private lemma length_add_le (x y : V) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ + 1 := by
  have hx : x < Exp.exp ‖x‖ := lt_exp_len_self (exponential_exp ‖x‖)
  have hy : y < Exp.exp ‖y‖ := lt_exp_len_self (exponential_exp ‖y‖)
  have hlt : x + y < Exp.exp (‖x‖ + ‖y‖ + 1) := by
    rw [exp_succ, two_mul]
    exact add_lt_add
      (lt_of_lt_of_le hx (exp_monotone_le.mpr le_self_add))
      (lt_of_lt_of_le hy (exp_monotone_le.mpr le_add_self))
  exact (exponential_exp (‖x‖ + ‖y‖ + 1)).lt_iff_len_le.mp hlt

private lemma dagP32_eq_exp {restrict : Bool} {c d a x nT nF nR nS nP conclP : V}
    (hv : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP) :
    ∀ k ≤ nP, dagP32 c d (dagOffPow nT nF nR nS nP) k = Exp.exp (5 * k) := by
  set offPow := dagOffPow nT nF nR nS nP
  intro k
  induction k using ISigma1.sigma1_succ_induction with
  | hP => dsimp only [dagP32]; definability
  | zero =>
    intro _
    simp only [mul_zero, exp_zero]
    exact hv.2.2.2.2.2.2.2.2.2.2.2.1
  | succ k ih =>
    intro hk1
    have hk : k < nP := lt_iff_succ_le.mpr hk1
    have hst := (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk).2.2.2
    rw [hst, ih (le_of_lt hk), mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * k)), exp_five_eq_32]

private lemma dagH_dagDH_lt_exp {restrict : Bool} {c d a x nT nF nR nS nP conclP : V}
    (hv : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP) :
    ∀ d' ≤ nP,
      dagH c d (dagOffH nT nF nR nS nP) (nP - d') < Exp.exp (5 * d') ∧
      dagDH c d (dagOffD nT nF nR nS nP) (nP - d') < Exp.exp (5 * d') := by
  set offH := dagOffH nT nF nR nS nP
  set offD := dagOffD nT nF nR nS nP
  intro d'
  induction d' using ISigma1.sigma1_succ_induction with
  | hP => dsimp only [dagH, dagDH]; definability
  | zero =>
    intro _
    simp only [tsub_zero, mul_zero, exp_zero]
    rw [hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨one_pos, one_pos⟩
  | succ d' ih =>
    intro hd'1
    have hd' : d' < nP := lt_iff_succ_le.mpr hd'1
    have hsub_add : (nP - (d' + 1)) + (d' + 1) = nP := sub_add_self_of_le hd'1
    have hj : nP - (d' + 1) < nP := by
      have hpos : (0 : V) < d' + 1 := lt_of_lt_of_le one_pos le_add_self
      calc nP - (d' + 1) < nP - (d' + 1) + (d' + 1) := lt_add_of_pos_right _ hpos
        _ = nP := hsub_add
    have hsucc : nP - (d' + 1) + 1 = nP - d' := by
      have h1 : (nP - (d' + 1) + 1) + d' = (nP - d') + d' := by
        calc (nP - (d' + 1) + 1) + d' = (nP - (d' + 1)) + (d' + 1) := by ring
          _ = nP := hsub_add
          _ = (nP - d') + d' := (sub_add_self_of_le (le_of_lt hd')).symm
      exact add_right_cancel h1
    obtain ⟨ihH, ihD⟩ := ih (le_of_lt hd')
    have hp := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (nP - (d' + 1)) hj
    have htok_lt : dagP c d (dagOffP nT nF nR nS) (nP - (d' + 1)) 0 < 32 :=
      parseRecOkV_tok_lt_32 hp.1
    obtain ⟨hHstep, ⟨ft, hft17, _, hDstep⟩, _⟩ := hp.2
    rw [hsucc] at hHstep hDstep
    have hexp_step : Exp.exp (5 * (d' + 1)) = 32 * Exp.exp (5 * d') := by
      rw [mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * d')), exp_five_eq_32]
    have hft32 : ft < 32 := lt_trans hft17 (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [hHstep, hexp_step]
      calc dagP c d (dagOffP nT nF nR nS) (nP - (d' + 1)) 0 +
            32 * dagH c d offH (nP - d')
          < 32 + 32 * dagH c d offH (nP - d') := by simpa using htok_lt
        _ = 32 * (dagH c d offH (nP - d') + 1) := by ring
        _ ≤ 32 * Exp.exp (5 * d') := mul_le_mul_left (lt_iff_succ_le.mp ihH)
    · rw [hDstep, hexp_step]
      calc ft + 32 * dagDH c d offD (nP - d')
          < 32 + 32 * dagDH c d offD (nP - d') := by simpa using hft32
        _ = 32 * (dagDH c d offD (nP - d') + 1) := by ring
        _ ≤ 32 * Exp.exp (5 * d') := mul_le_mul_left (lt_iff_succ_le.mp ihD)

private lemma dagC_le_budget {restrict : Bool} {c d a x nT nF nR nS nP conclP : V}
    (hv : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP) :
    ∀ k ≤ nT, dagC c d nT k ≤ a := by
  have hCnT : dagC c d nT nT ≤ a := by
    have hb := hv.2.2.2.2.2.2.2.2.1
    exact le_trans (le_trans (le_trans (le_trans le_self_add le_self_add) le_self_add) le_self_add) hb
  have hind : ∀ d' ≤ nT, dagC c d nT (nT - d') ≤ dagC c d nT nT := by
    set bound := dagC c d nT nT
    intro d'
    induction d' using ISigma1.sigma1_succ_induction with
    | hP => dsimp only [dagC]; definability
    | zero => intro _; simp [bound]
    | succ d' ih =>
      intro hd'1
      have hd' : d' < nT := lt_iff_succ_le.mpr hd'1
      have hsub_add : (nT - (d' + 1)) + (d' + 1) = nT := sub_add_self_of_le hd'1
      have hj : nT - (d' + 1) < nT := by
        have hpos : (0 : V) < d' + 1 := lt_of_lt_of_le one_pos le_add_self
        calc nT - (d' + 1) < nT - (d' + 1) + (d' + 1) := lt_add_of_pos_right _ hpos
          _ = nT := hsub_add
      have hsucc : nT - (d' + 1) + 1 = nT - d' := by
        have h1 : (nT - (d' + 1) + 1) + d' = (nT - d') + d' := by
          calc (nT - (d' + 1) + 1) + d' = (nT - (d' + 1)) + (d' + 1) := by ring
            _ = nT := hsub_add
            _ = (nT - d') + d' := (sub_add_self_of_le (le_of_lt hd')).symm
        exact add_right_cancel h1
      have hstep := (hv.2.2.2.2.2.2.2.2.2.2.2.2.1 (nT - (d' + 1)) hj).2
      simp only [TermCostStepV] at hstep
      rw [hsucc] at hstep
      have hle : dagC c d nT (nT - (d' + 1)) ≤ dagC c d nT (nT - d') := by
        rcases hstep with ⟨_, heq⟩ | ⟨_, _, heq⟩
        · rw [heq]; exact le_trans le_self_add le_self_add
        · rw [heq]; exact le_self_add
      exact le_trans hle (ih (le_of_lt hd'))
  intro k hk
  have hk_eq : nT - (nT - k) = k := by
    have h1 : (nT - (nT - k)) + (nT - k) = k + (nT - k) := by
      rw [sub_add_self_of_le (sub_le_self nT k), add_comm k, sub_add_self_of_le hk]
    exact add_right_cancel h1
  rw [← hk_eq]
  exact le_trans (hind (nT - k) (sub_le_self nT k)) hCnT

private lemma dagT_fields_le {restrict : Bool} {c d a x nT nF nR nS nP conclP : V}
    (hv : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP) :
    ∀ i < nT,
      dagT c d i 0 ≤ 5 ∧ dagT c d i 1 ≤ a ∧ dagT c d i 2 ≤ a ∧
      dagT c d i 3 ≤ a ∧ dagT c d i 4 ≤ 1 := by
  have hnT : nT ≤ a := hv.1
  have hC := dagC_le_budget hv
  intro i
  induction i using ISigma1.sigma1_order_induction with
  | hP => dsimp only [dagT]; definability
  | ind i ih =>
    intro hi
    have htok := (hv.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).1
    have hcs := (hv.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).2
    have hCi1 : dagC c d nT (i + 1) ≤ a := hC (i + 1) (lt_iff_succ_le.mp hi)
    rcases htok with ⟨ht01, ha1, ha2, hmb, hpos⟩ | ⟨ht2, ha2, hmb, hpos⟩ |
        ⟨ht3, ha2, hmb, hpos⟩ | ⟨ht45, ha1, ha2, hmax, hmin⟩
    · refine ⟨?_, by rw [ha1]; simp, by rw [ha2]; simp, by rw [hmb]; simp, by rw [hpos]⟩
      rcases ht01 with h | h <;> rw [h] <;> norm_num
    · have ha1_plus : dagT c d i 1 + 1 ≤ a := by
        rcases hcs with ⟨_, heq⟩ | ⟨hn2, _, _⟩
        · have h1 : dagT c d i 1 + 1 ≤ dagC c d nT i + 1 + dagT c d i 1 := by
            rw [add_comm (dagT c d i 1) 1, add_assoc]
            exact le_add_self
          exact le_trans h1 (heq ▸ hCi1)
        · exact (hn2 ht2).elim
      refine ⟨by rw [ht2]; norm_num, le_trans le_self_add ha1_plus, by rw [ha2]; simp,
        by rw [hmb]; exact ha1_plus, ?_⟩
      rcases hpos with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; simp
      · rw [h]
    · have ha1_le : dagT c d i 1 ≤ a := by
        rcases hcs with ⟨_, heq⟩ | ⟨_, hn3, _⟩
        · exact le_trans le_add_self (heq ▸ hCi1)
        · exact (hn3 ht3).elim
      exact ⟨by rw [ht3]; norm_num, ha1_le, by rw [ha2]; simp, by rw [hmb]; simp, by rw [hpos]⟩
    · obtain ⟨_, _, _, hmb1, hpos1⟩ := ih _ ha1 (lt_trans ha1 hi)
      obtain ⟨_, _, _, hmb2, hpos2⟩ := ih _ ha2 (lt_trans ha2 hi)
      refine ⟨by rcases ht45 with h | h
                 · rw [h]; norm_num
                 · rw [h],
        le_trans (le_of_lt (lt_trans ha1 hi)) hnT,
        le_trans (le_of_lt (lt_trans ha2 hi)) hnT, ?_, ?_⟩
      · rcases hmax with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption
      · rcases hmin with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> assumption

private lemma dagF_ranks_le {restrict : Bool} {c d a x nT nF nR nS nP conclP : V}
    (hv : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP) :
    ∀ i < nF, dagF c d (dagOffF nT) i 5 ≤ i + 1 ∧ dagF c d (dagOffF nT) i 6 ≤ i + 1 := by
  set offF := dagOffF nT
  intro i
  induction i using ISigma1.sigma1_order_induction with
  | hP => dsimp only [dagF]; definability
  | ind i ih =>
    intro hi
    have hfs := (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).1
    rcases hfs with ⟨_, _, hcases⟩
    rcases hcases with ⟨_, _, _, hsr, hpr⟩ | ⟨_, _, _, hsr, hpr, _⟩ |
        ⟨_, h1, h2, _, _, hmax1, hmax2⟩ | ⟨_, h1, _, _, hq⟩ | ⟨_, h1, _, _, hq⟩
    · rw [hsr, hpr]; exact ⟨Arithmetic.zero_le _, Arithmetic.zero_le _⟩
    · rw [hsr, hpr]; exact ⟨Arithmetic.zero_le _, Arithmetic.zero_le _⟩
    · obtain ⟨hs1, hp1⟩ := ih _ h1 (lt_trans h1 hi)
      obtain ⟨hs2, hp2⟩ := ih _ h2 (lt_trans h2 hi)
      have hi1 : dagF c d (dagOffF nT) i 1 + 1 ≤ i := lt_iff_succ_le.mp h1
      have hi2 : dagF c d (dagOffF nT) i 2 + 1 ≤ i := lt_iff_succ_le.mp h2
      refine ⟨?_, ?_⟩
      · rcases hmax1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
        · exact le_trans hs1 (le_trans hi1 le_self_add)
        · exact le_trans hs2 (le_trans hi2 le_self_add)
      · rcases hmax2 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
        · exact le_trans hp1 (le_trans hi1 le_self_add)
        · exact le_trans hp2 (le_trans hi2 le_self_add)
    · obtain ⟨hs1, hp1⟩ := ih _ h1 (lt_trans h1 hi)
      have hi1 : dagF c d (dagOffF nT) i 1 + 1 ≤ i := lt_iff_succ_le.mp h1
      rcases hq with ⟨_, hsr, hpr⟩ | ⟨_, hmax, hsr⟩
      · rw [hsr, hpr]; exact ⟨Arithmetic.zero_le _, Arithmetic.zero_le _⟩
      · have hpr_le : dagF c d (dagOffF nT) i 6 ≤ i := by
          rcases hmax with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; exact pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) h1)
          · rw [h]; exact le_trans hp1 hi1
        exact ⟨by rw [hsr]; exact add_le_add hpr_le (le_refl 1), le_trans hpr_le le_self_add⟩
    · obtain ⟨hs1, hp1⟩ := ih _ h1 (lt_trans h1 hi)
      have hi1 : dagF c d (dagOffF nT) i 1 + 1 ≤ i := lt_iff_succ_le.mp h1
      rcases hq with ⟨_, hsr, hpr⟩ | ⟨_, hmax, hpr⟩
      · rw [hsr, hpr]; exact ⟨Arithmetic.zero_le _, Arithmetic.zero_le _⟩
      · have hsr_le : dagF c d (dagOffF nT) i 5 ≤ i := by
          rcases hmax with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; exact pos_iff_one_le.mp (lt_of_le_of_lt (Arithmetic.zero_le _) h1)
          · rw [h]; exact le_trans hs1 hi1
        exact ⟨le_trans hsr_le le_self_add, by rw [hpr]; exact add_le_add hsr_le (le_refl 1)⟩

private lemma validDAGVAt_entry_le {restrict : Bool} {c d a x nT nF nR nS nP conclP : V}
    (hv : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP) :
    ∀ idx < totalLenV nT nF nR nS nP, beta c d idx ≤ a + 26 + Exp.exp (5 * a) := by
  have hnT : nT ≤ a := hv.1
  have hnF : nF ≤ a := hv.2.1
  have hnR : nR ≤ a := hv.2.2.1
  have hnS : nS ≤ a := hv.2.2.2.1
  have hnP : nP ≤ a := hv.2.2.2.2.1
  have hC := dagC_le_budget hv
  have hT := dagT_fields_le hv
  have hFranks := dagF_ranks_le hv
  have hPow := dagP32_eq_exp hv
  have hHD := dagH_dagDH_lt_exp hv
  have hleM_a : ∀ z : V, z ≤ a → z ≤ a + 26 + Exp.exp (5 * a) := fun z hz =>
    le_trans hz (le_trans le_self_add le_self_add)
  have hleM_26 : ∀ z : V, z ≤ 26 → z ≤ a + 26 + Exp.exp (5 * a) := fun z hz =>
    le_trans hz (le_trans le_add_self le_self_add)
  have hleM_exp : ∀ z : V, z ≤ Exp.exp (5 * nP) → z ≤ a + 26 + Exp.exp (5 * a) := fun z hz =>
    le_trans hz (le_trans (exp_monotone_le.mpr (mul_le_mul_left hnP)) le_add_self)
  intro idx hidx
  by_cases h1 : idx < 5 * nT
  · have hi : idx / 5 < nT := div_lt_of_lt_mul (by norm_num) h1
    have hf : idx % 5 < 5 := mod_lt idx (by norm_num)
    have heq : 5 * (idx / 5) + idx % 5 = idx := by rw [div_add_mod]
    rw [← heq]
    obtain ⟨f0, f1, f2, f3, f4⟩ := hT (idx / 5) hi
    obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
    have hmlt : m < 5 := by exact_mod_cast (hm ▸ hf)
    rw [hm]
    match m, hmlt with
    | 0, _ => simp only [Nat.cast_zero]; exact hleM_26 _ (le_trans f0 (by norm_num))
    | 1, _ => simp only [Nat.cast_one]; exact hleM_a _ f1
    | 2, _ => simp only [Nat.cast_ofNat]; exact hleM_a _ f2
    | 3, _ => simp only [Nat.cast_ofNat]; exact hleM_a _ f3
    | 4, _ => simp only [Nat.cast_ofNat]; exact hleM_26 _ (le_trans f4 (by norm_num))
  · have hge1 : 5 * nT ≤ idx := not_lt.mp h1
    by_cases h2 : idx < dagOffF nT
    · set k : V := idx - 5 * nT
      have hk_eq : 5 * nT + k = idx := add_tsub_self_of_le hge1
      have hk_le : k ≤ nT := by
        have hlt : 5 * nT + k < 5 * nT + (nT + 1) := by
          rw [hk_eq, dagOffC_add_le_dagOffF]; exact h2
        exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
      rw [← hk_eq]; exact hleM_a _ (hC k hk_le)
    · have hge2 : dagOffF nT ≤ idx := not_lt.mp h2
      by_cases h3 : idx < dagOffR nT nF
      · set r : V := idx - dagOffF nT
        have hr_eq : dagOffF nT + r = idx := add_tsub_self_of_le hge2
        have hr_lt : r < 7 * nF := by
          apply lt_of_add_lt_add_left (a := dagOffF nT); rw [hr_eq]; exact h3
        have hi : r / 7 < nF := div_lt_of_lt_mul (by norm_num) hr_lt
        have hf : r % 7 < 7 := mod_lt r (by norm_num)
        have hidx_eq : dagOffF nT + 7 * (r / 7) + r % 7 = idx := by
          rw [add_assoc, div_add_mod, hr_eq]
        rw [← hidx_eq]
        have hfs := (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r / 7) hi).1
        obtain ⟨hsr, hpr⟩ := hFranks (r / 7) hi
        have hi1 : r / 7 + 1 ≤ a := le_trans (lt_iff_succ_le.mp hi) hnF
        obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
        have hmlt : m < 7 := by exact_mod_cast (hm ▸ hf)
        rw [hm]
        match m, hmlt with
        | 0, _ =>
          simp only [Nat.cast_zero]
          apply hleM_26
          change dagF c d (dagOffF nT) (r / 7) 0 ≤ 26
          rcases hfs.2.2 with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
          · rcases ht with h | h <;> rw [h] <;> norm_num
          · rcases ht with h | h | h | h <;> rw [h] <;> norm_num
          · rcases ht with h | h <;> rw [h] <;> norm_num
          · rw [ht]; norm_num
          · rw [ht]; norm_num
        | 1, _ =>
          simp only [Nat.cast_one]
          apply hleM_a
          change dagF c d (dagOffF nT) (r / 7) 1 ≤ a
          rcases hfs.2.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · rw [h]; simp
          · exact le_trans (le_of_lt h) hnT
          · exact le_trans (le_of_lt (lt_trans h hi)) hnF
          · exact le_trans (le_of_lt (lt_trans h hi)) hnF
          · exact le_trans (le_of_lt (lt_trans h hi)) hnF
        | 2, _ =>
          simp only [Nat.cast_ofNat]
          apply hleM_a
          change dagF c d (dagOffF nT) (r / 7) 2 ≤ a
          rcases hfs.2.2 with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
          · rw [h]; simp
          · exact le_trans (le_of_lt h) hnT
          · exact le_trans (le_of_lt (lt_trans h hi)) hnF
          · rw [h]; simp
          · rw [h]; simp
        | 3, _ => simp only [Nat.cast_ofNat]; exact hleM_a _ (le_trans hfs.1 hnF)
        | 4, _ => simp only [Nat.cast_ofNat]; exact hleM_a _ (le_trans (le_of_lt hfs.2.1) hnF)
        | 5, _ => simp only [Nat.cast_ofNat]; exact hleM_a _ (le_trans hsr hi1)
        | 6, _ => simp only [Nat.cast_ofNat]; exact hleM_a _ (le_trans hpr hi1)
      · have hge3 : dagOffR nT nF ≤ idx := not_lt.mp h3
        by_cases h4 : idx < dagOffS nT nF nR
        · set r : V := idx - dagOffR nT nF
          have hr_eq : dagOffR nT nF + r = idx := add_tsub_self_of_le hge3
          have hr_lt : r < 8 * nR := by
            apply lt_of_add_lt_add_left (a := dagOffR nT nF); rw [hr_eq]; exact h4
          have he : r / 8 < nR := div_lt_of_lt_mul (by norm_num) hr_lt
          have hf : r % 8 < 8 := mod_lt r (by norm_num)
          have hidx_eq : dagOffR nT nF + 8 * (r / 8) + r % 8 = idx := by
            rw [add_assoc, div_add_mod, hr_eq]
          rw [← hidx_eq]
          have hrw := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r / 8) he
          obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
          have hmlt : m < 8 := by exact_mod_cast (hm ▸ hf)
          rw [hm]
          match m, hmlt with
          | 0, _ =>
            simp only [Nat.cast_zero]
            apply hleM_26
            change dagR c d (dagOffR nT nF) (r / 8) 0 ≤ 26
            rcases hrw.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
          | 1, _ => simp only [Nat.cast_one]; exact hleM_26 _ (le_trans (le_of_lt hrw.1) (by norm_num))
          | 2, _ =>
            simp only [Nat.cast_ofNat]
            apply hleM_a
            change dagR c d (dagOffR nT nF) (r / 8) 2 ≤ a
            rcases hrw.2.2.1 with ⟨_, h, _⟩ | ⟨_, h⟩
            · exact le_trans (le_of_lt h) hnT
            · rw [h]; simp
          | 3, _ => simp only [Nat.cast_ofNat]; exact hleM_a _ (le_trans hrw.2.1 hnF)
          | 4, _ =>
            simp only [Nat.cast_ofNat]
            apply hleM_a
            change dagR c d (dagOffR nT nF) (r / 8) 4 ≤ a
            rcases hrw.2.2.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩
            · exact le_trans (le_of_lt h) hnT
            · exact le_trans (le_of_lt h) hnF
          | 5, _ =>
            simp only [Nat.cast_ofNat]
            apply hleM_a
            change dagR c d (dagOffR nT nF) (r / 8) 5 ≤ a
            rcases hrw.2.2.2 with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
            · exact le_trans (le_of_lt h) hnT
            · exact le_trans (le_of_lt h) hnF
          | 6, _ =>
            simp only [Nat.cast_ofNat]
            apply hleM_a
            change dagR c d (dagOffR nT nF) (r / 8) 6 ≤ a
            rcases hrw.2.2.2 with ⟨_, _, _, hbody⟩ | ⟨_, _, _, _, _, hbody⟩
            · rcases hbody with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · exact le_trans (le_of_lt (lt_trans h he)) hnR
            · rcases hbody with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
              · rw [h]; simp
              · exact le_trans (le_of_lt (lt_trans h he)) hnR
              · exact le_trans (le_of_lt (lt_trans h he)) hnR
              · exact le_trans (le_of_lt (lt_trans h he)) hnR
          | 7, _ =>
            simp only [Nat.cast_ofNat]
            apply hleM_a
            change dagR c d (dagOffR nT nF) (r / 8) 7 ≤ a
            rcases hrw.2.2.2 with ⟨_, _, _, hbody⟩ | ⟨_, _, _, _, _, hbody⟩
            · rcases hbody with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · exact le_trans (le_of_lt (lt_trans h he)) hnR
            · rcases hbody with ⟨_, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
              · rw [h]; simp
              · exact le_trans (le_of_lt (lt_trans h he)) hnR
              · exact le_trans (le_of_lt (lt_trans h he)) hnR
              · rw [h]; simp
        · have hge4 : dagOffS nT nF nR ≤ idx := not_lt.mp h4
          by_cases h5 : idx < dagOffP nT nF nR nS
          · set r : V := idx - dagOffS nT nF nR
            have hr_eq : dagOffS nT nF nR + r = idx := add_tsub_self_of_le hge4
            have hr_lt : r < 6 * nS := by
              apply lt_of_add_lt_add_left (a := dagOffS nT nF nR); rw [hr_eq]; exact h5
            have hi : r / 6 < nS := div_lt_of_lt_mul (by norm_num) hr_lt
            have hf : r % 6 < 6 := mod_lt r (by norm_num)
            have hidx_eq : dagOffS nT nF nR + 6 * (r / 6) + r % 6 = idx := by
              rw [add_assoc, div_add_mod, hr_eq]
            rw [← hidx_eq]
            have hst := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r / 6) hi
            obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
            have hmlt : m < 6 := by exact_mod_cast (hm ▸ hf)
            rw [hm]
            match m, hmlt with
            | 0, _ => simp only [Nat.cast_zero]; exact hleM_a _ (le_trans (le_of_lt hst.1) hnF)
            | 1, _ =>
              simp only [Nat.cast_one]
              apply hleM_26
              change dagS c d (dagOffS nT nF nR) (r / 6) 1 ≤ 26
              rcases hst.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
            | 2, _ =>
              simp only [Nat.cast_ofNat]
              change dagS c d (dagOffS nT nF nR) (r / 6) 2 ≤ a + 26 + Exp.exp (5 * a)
              rcases hst.2.2.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ |
                ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, ⟨m', hm'⟩, h, _⟩ | ⟨_, h, _⟩ |
                ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
              · exact hleM_a _ (by rw [h]; simp)
              · exact hleM_a _ (by rw [h]; simp)
              · exact hleM_a _ (by rw [h]; simp)
              · exact hleM_a _ (by rw [h]; simp)
              · exact hleM_a _ (le_trans (le_of_lt h) hnR)
              · exact hleM_a _ (by rw [h]; simp)
              · exact hleM_a _ (le_trans (le_of_lt h) hnR)
              · apply hleM_26; rw [h]; exact le_of_lt (by exact_mod_cast hm')
              · exact hleM_a _ (le_trans (le_of_lt h) hnR)
              · exact hleM_a _ (le_trans (le_of_lt (lt_trans h hi)) hnS)
              · exact hleM_a _ (le_trans (le_of_lt (lt_trans h hi)) hnS)
              · exact hleM_a _ (le_trans (le_of_lt (lt_trans h hi)) hnS)
            | 3, _ =>
              simp only [Nat.cast_ofNat]
              apply hleM_a
              change dagS c d (dagOffS nT nF nR) (r / 6) 3 ≤ a
              rcases hst.2.2.2 with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ |
                ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ |
                ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · exact le_trans (le_of_lt h) hnP
              · exact le_trans (le_of_lt h) hnR
              · exact le_trans (le_of_lt (lt_trans h hi)) hnS
              · exact le_trans (le_of_lt h) hnR
              · exact le_trans (le_of_lt (lt_trans h hi)) hnS
            | 4, _ =>
              simp only [Nat.cast_ofNat]
              apply hleM_a
              change dagS c d (dagOffS nT nF nR) (r / 6) 4 ≤ a
              rcases hst.2.2.1 with hr11 | ⟨h, _⟩
              · rcases hst.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                  ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩
                all_goals first | (rw [hr11] at h; exact absurd h (by norm_num))
                                | exact le_trans (le_of_lt h) hnP
              · rw [h]; simp
            | 5, _ =>
              simp only [Nat.cast_ofNat]
              apply hleM_a
              change dagS c d (dagOffS nT nF nR) (r / 6) 5 ≤ a
              rcases hst.2.2.1 with hr11 | ⟨_, h⟩
              · rcases hst.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                  ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h, _⟩
                all_goals first | (rw [hr11] at h; exact absurd h (by norm_num))
                                | exact le_trans (le_of_lt h) hnP
              · rw [h]; simp
          · have hge5 : dagOffP nT nF nR nS ≤ idx := not_lt.mp h5
            by_cases h6 : idx < dagOffH nT nF nR nS nP
            · set r : V := idx - dagOffP nT nF nR nS
              have hr_eq : dagOffP nT nF nR nS + r = idx := add_tsub_self_of_le hge5
              have hr_lt : r < 4 * nP := by
                apply lt_of_add_lt_add_left (a := dagOffP nT nF nR nS); rw [hr_eq]; exact h6
              have hj : r / 4 < nP := div_lt_of_lt_mul (by norm_num) hr_lt
              have hf : r % 4 < 4 := mod_lt r (by norm_num)
              have hidx_eq : dagOffP nT nF nR nS + 4 * (r / 4) + r % 4 = idx := by
                rw [add_assoc, div_add_mod, hr_eq]
              rw [← hidx_eq]
              have hp := (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r / 4) hj).1
              obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
              have hmlt : m < 4 := by exact_mod_cast (hm ▸ hf)
              rw [hm]
              match m, hmlt with
              | 0, _ => simp only [Nat.cast_zero]; exact hleM_26 _ (le_trans (parseRecOkV_tok_le_16 hp) (by norm_num))
              | 1, _ => simp only [Nat.cast_one]; exact hleM_a _ (le_trans hp.2.1 hnP)
              | 2, _ =>
                simp only [Nat.cast_ofNat]
                apply hleM_a
                change dagP c d (dagOffP nT nF nR nS) (r / 4) 2 ≤ a
                rcases hp.2.2 with ⟨_, h, _⟩ | ⟨_, h, _⟩
                · exact le_trans (le_of_lt h) hnT
                · exact le_trans (le_of_lt h) hnF
              | 3, _ =>
                simp only [Nat.cast_ofNat]
                apply hleM_26
                change dagP c d (dagOffP nT nF nR nS) (r / 4) 3 ≤ 26
                rcases hp.2.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
            · have hge6 : dagOffH nT nF nR nS nP ≤ idx := not_lt.mp h6
              by_cases h7 : idx < dagOffD nT nF nR nS nP
              · set j : V := idx - dagOffH nT nF nR nS nP
                have hj_eq : dagOffH nT nF nR nS nP + j = idx := add_tsub_self_of_le hge6
                have hj_le : j ≤ nP := by
                  have hlt : dagOffH nT nF nR nS nP + j < dagOffH nT nF nR nS nP + (nP + 1) := by
                    rw [hj_eq, ← add_assoc]; exact h7
                  exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
                have hsub_eq : nP - (nP - j) = j := by
                  have h1 : (nP - (nP - j)) + (nP - j) = j + (nP - j) := by
                    rw [sub_add_self_of_le (sub_le_self nP j), add_comm j, sub_add_self_of_le hj_le]
                  exact add_right_cancel h1
                rw [← hj_eq, ← hsub_eq]
                have hlt := (hHD (nP - j) (sub_le_self nP j)).1
                exact hleM_exp _ (le_trans (le_of_lt hlt)
                  (exp_monotone_le.mpr (mul_le_mul_left (sub_le_self nP j))))
              · have hge7 : dagOffD nT nF nR nS nP ≤ idx := not_lt.mp h7
                by_cases h8 : idx < dagOffPow nT nF nR nS nP
                · set j : V := idx - dagOffD nT nF nR nS nP
                  have hj_eq : dagOffD nT nF nR nS nP + j = idx := add_tsub_self_of_le hge7
                  have hj_le : j ≤ nP := by
                    have hlt : dagOffD nT nF nR nS nP + j < dagOffD nT nF nR nS nP + (nP + 1) := by
                      rw [hj_eq, ← add_assoc]; exact h8
                    exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
                  have hsub_eq : nP - (nP - j) = j := by
                    have h1 : (nP - (nP - j)) + (nP - j) = j + (nP - j) := by
                      rw [sub_add_self_of_le (sub_le_self nP j), add_comm j, sub_add_self_of_le hj_le]
                    exact add_right_cancel h1
                  rw [← hj_eq, ← hsub_eq]
                  have hlt := (hHD (nP - j) (sub_le_self nP j)).2
                  exact hleM_exp _ (le_trans (le_of_lt hlt)
                    (exp_monotone_le.mpr (mul_le_mul_left (sub_le_self nP j))))
                · have hge8 : dagOffPow nT nF nR nS nP ≤ idx := not_lt.mp h8
                  set k : V := idx - dagOffPow nT nF nR nS nP
                  have hk_eq : dagOffPow nT nF nR nS nP + k = idx := add_tsub_self_of_le hge8
                  have hk_le : k ≤ nP := by
                    have hlt : dagOffPow nT nF nR nS nP + k < dagOffPow nT nF nR nS nP + (nP + 1) := by
                      rw [hk_eq, ← add_assoc]; exact hidx
                    exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
                  rw [← hk_eq]
                  change dagP32 c d (dagOffPow nT nF nR nS nP) k ≤ a + 26 + Exp.exp (5 * a)
                  rw [hPow k hk_le]
                  exact hleM_exp _ (exp_monotone_le.mpr (mul_le_mul_left hk_le))

/-- Small-bit-length witness re-packing in `𝗜𝚺₁`: every `BoxCoreV restrict a x` admits a Gödel-`β`
witness `(c, d)` whose binary lengths are explicitly polynomial in `a` (`‖d‖ = O(a log a)`,
`‖c‖ = O(a (log a + ‖d‖))`). -/
theorem boxCoreV_small_witness {restrict : Bool} {a x : V}
    (h : BoxCoreV restrict a x) :
    ∃ c d : V,
      ValidDAGV restrict c d a x ∧
      ‖d‖ ≤ 250 * (a + 1) * (‖a‖ + 1) + 20 ∧
      ‖c‖ ≤ 340 * (a + 1) * (‖a‖ + ‖d‖ + 1) + 1 := by
  rcases h with ⟨c₀, d₀, nT, hnT, nF, hnF, nR, hnR, nS, hnS, nP, hnP, conclP, hconcl, hv⟩
  set L : V := totalLenV nT nF nR nS nP
  set M : V := a + 26 + Exp.exp (5 * a)
  have hR : 𝚺ᴬ₁-Relation (fun idx y : V => y = beta c₀ d₀ idx) := by definability
  obtain ⟨s, hs, hlh, hmem⟩ := sigmaOne_skolem_seq hR (l := L) (fun idx _ => ⟨beta c₀ d₀ idx, rfl⟩)
  have hzn : ∀ idx < L, znth s idx = beta c₀ d₀ idx := fun idx hidx =>
    hmem idx (znth s idx) (hs.znth (by rw [hlh]; exact hidx))
  have hbound : ∀ idx < L, znth s idx ≤ M := fun idx hidx => by
    rw [hzn idx hidx]
    exact validDAGVAt_entry_le hv idx hidx
  obtain ⟨c, d, hbeta, hlen_d, hlen_c⟩ := crt_beta_exists hs hlh hbound
  have hagree : ∀ idx < L, beta c₀ d₀ idx = beta c d idx := fun idx hidx => by
    rw [hbeta idx hidx, hzn idx hidx]
  have hv' : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP :=
    ValidDAGVAt_congr hagree hv
  have hL_le : L ≤ 34 * (a + 1) := by
    rw [show L = totalLenV nT nF nR nS nP from rfl, totalLenV_expand]
    calc 6 * nT + 7 * nF + 8 * nR + 6 * nS + 7 * nP + 4
        ≤ 6 * a + 7 * a + 8 * a + 6 * a + 7 * a + 4 := by
          gcongr
      _ = 34 * a + 4 := by ring
      _ ≤ 34 * a + 34 := by gcongr; norm_num
      _ = 34 * (a + 1) := by ring
  have hlen34 : ‖(34 : V)‖ ≤ 6 := by
    have hlt : (34 : V) < Exp.exp 6 := by
      rw [show (6 : V) = 5 + 1 by norm_num, exp_succ, exp_five_eq_32]; norm_num
    exact (exponential_exp 6).lt_iff_len_le.mp hlt
  have hlen26 : ‖(26 : V)‖ ≤ 5 := by
    have hlt : (26 : V) < Exp.exp 5 := by rw [exp_five_eq_32]; norm_num
    exact (exponential_exp 5).lt_iff_len_le.mp hlt
  have hlenL : ‖L‖ ≤ ‖a‖ + 7 := calc
    ‖L‖ ≤ ‖34 * (a + 1)‖ := length_monotone hL_le
    _ ≤ ‖(34 : V)‖ + ‖a + 1‖ := length_mul_le 34 (a + 1)
    _ ≤ 6 + (‖a‖ + 1) := add_le_add hlen34 (length_add_one_le a)
    _ = ‖a‖ + 7 := by ring
  have hlenM : ‖M‖ ≤ 5 * a + ‖a‖ + 8 := calc
    ‖a + 26 + Exp.exp (5 * a)‖
        ≤ ‖a + 26‖ + ‖Exp.exp (5 * a)‖ + 1 := length_add_le (a + 26) (Exp.exp (5 * a))
    _ ≤ (‖a‖ + ‖(26 : V)‖ + 1) + (5 * a + 1) + 1 := by
        rw [length_exponential]
        exact add_le_add (add_le_add (length_add_le a 26) (le_refl _)) (le_refl 1)
    _ ≤ (‖a‖ + 5 + 1) + (5 * a + 1) + 1 := by gcongr
    _ = 5 * a + ‖a‖ + 8 := by ring
  have h1_le_la1 : (1 : V) ≤ ‖a‖ + 1 := le_add_self
  have h1_le_a1 : (1 : V) ≤ a + 1 := le_add_self
  have ha_le_prod : a + 1 ≤ (a + 1) * (‖a‖ + 1) := by
    calc a + 1 = (a + 1) * 1 := (mul_one _).symm
      _ ≤ (a + 1) * (‖a‖ + 1) := mul_le_mul_left h1_le_la1
  have hla_le_prod : ‖a‖ + 1 ≤ (a + 1) * (‖a‖ + 1) := by
    calc ‖a‖ + 1 = 1 * (‖a‖ + 1) := (one_mul _).symm
      _ ≤ (a + 1) * (‖a‖ + 1) := mul_le_mul_right h1_le_a1
  have hbd_d : ‖d‖ ≤ 250 * (a + 1) * (‖a‖ + 1) + 20 := calc
    ‖d‖ ≤ L * ‖L‖ + ‖M‖ + 3 := hlen_d
    _ ≤ (34 * (a + 1)) * (‖a‖ + 7) + (5 * a + ‖a‖ + 8) + 3 := by gcongr
    _ = 34 * (a + 1) * (‖a‖ + 1) + 204 * (a + 1) + 5 * a + ‖a‖ + 11 := by ring
    _ ≤ 34 * (a + 1) * (‖a‖ + 1) + 204 * ((a + 1) * (‖a‖ + 1)) +
        5 * ((a + 1) * (‖a‖ + 1)) + ((a + 1) * (‖a‖ + 1)) + 20 := by
          have ha_le : a ≤ (a + 1) * (‖a‖ + 1) := le_trans le_self_add ha_le_prod
          have hla_le : ‖a‖ ≤ (a + 1) * (‖a‖ + 1) := le_trans le_self_add hla_le_prod
          gcongr; norm_num
    _ = 244 * (a + 1) * (‖a‖ + 1) + 20 := by ring
    _ ≤ 250 * (a + 1) * (‖a‖ + 1) + 20 := by gcongr; norm_num
  have hbd_c : ‖c‖ ≤ 340 * (a + 1) * (‖a‖ + ‖d‖ + 1) + 1 := by
    have hinner : ‖L‖ + ‖d‖ + 3 ≤ 10 * (‖a‖ + ‖d‖ + 1) := calc
      ‖L‖ + ‖d‖ + 3 ≤ (‖a‖ + 7) + ‖d‖ + 3 := by gcongr
      _ = ‖a‖ + ‖d‖ + 10 := by ring
      _ ≤ 10 * ‖a‖ + 10 * ‖d‖ + 10 := by
        have h1 : ‖a‖ ≤ 10 * ‖a‖ := by
          calc ‖a‖ = 1 * ‖a‖ := (one_mul _).symm
            _ ≤ 10 * ‖a‖ := mul_le_mul_right (by norm_num)
        have h2 : ‖d‖ ≤ 10 * ‖d‖ := by
          calc ‖d‖ = 1 * ‖d‖ := (one_mul _).symm
            _ ≤ 10 * ‖d‖ := mul_le_mul_right (by norm_num)
        gcongr
      _ = 10 * (‖a‖ + ‖d‖ + 1) := by ring
    calc ‖c‖ ≤ L * (‖L‖ + ‖d‖ + 3) + 1 := hlen_c
      _ ≤ (34 * (a + 1)) * (10 * (‖a‖ + ‖d‖ + 1)) + 1 := by gcongr
      _ = 340 * (a + 1) * (‖a‖ + ‖d‖ + 1) + 1 := by ring
  exact ⟨c, d, ⟨nT, hnT, nF, hnF, nR, hnR, nS, hnS, nP, hnP, conclP, hconcl, hv'⟩, hbd_d, hbd_c⟩

end SmallWitnessISigma1

end SmallWitness

/-! ### 8. Internalized Implication Code (`codeImpV`) and Additive Modus Ponens (`boxCoreV_dist`) -/

section InternalBase32

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

/-! #### 8.1 Token Polarity Flip `flipTokV` and Base-32 Dual/Power Recursion in `𝗜𝚺₁` -/

open scoped Classical in
/-- Polarity-flip function on tokens (`7↔8`, `9↔10`, `11↔12`, `13↔14`, `15↔16`, identity elsewhere)
in any model of `𝗣𝗔⁻`. -/
noncomputable def flipTokV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (t : V) : V :=
  if t = 7 then 8 else if t = 8 then 7
  else if t = 9 then 10 else if t = 10 then 9
  else if t = 11 then 12 else if t = 12 then 11
  else if t = 13 then 14 else if t = 14 then 13
  else if t = 15 then 16 else if t = 16 then 15
  else t

/-- `𝚺ᴬ₀`-semisentence defining the graph of `flipTokV`. -/
def flipTokVDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y t.
    (t < 7 ∧ y = t) ∨
    (t = 7 ∧ y = 8) ∨ (t = 8 ∧ y = 7) ∨
    (t = 9 ∧ y = 10) ∨ (t = 10 ∧ y = 9) ∨
    (t = 11 ∧ y = 12) ∨ (t = 12 ∧ y = 11) ∨
    (t = 13 ∧ y = 14) ∨ (t = 14 ∧ y = 13) ∨
    (t = 15 ∧ y = 16) ∨ (t = 16 ∧ y = 15) ∨
    (16 < t ∧ y = t)”

lemma flipTokV_graph [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (y t : V) :
    y = flipTokV t ↔ FlipTokRelV t y := by
  simp only [FlipTokRelV]
  by_cases hlt : t < 17
  · obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hlt
    have hm : m < 17 := by exact_mod_cast hlt
    have hlt_cast : ∀ a b : ℕ, ((a : V) < (b : V)) ↔ a < b := fun _ _ => coe_coe_lt
    have heq_cast : ∀ a b : ℕ, ((a : V) = (b : V)) ↔ a = b := fun _ _ => nat_cast_inj
    have h7 : (7 : V) = ((7 : ℕ) : V) := rfl; have h8 : (8 : V) = ((8 : ℕ) : V) := rfl
    have h9 : (9 : V) = ((9 : ℕ) : V) := rfl; have h10 : (10 : V) = ((10 : ℕ) : V) := rfl
    have h11 : (11 : V) = ((11 : ℕ) : V) := rfl; have h12 : (12 : V) = ((12 : ℕ) : V) := rfl
    have h13 : (13 : V) = ((13 : ℕ) : V) := rfl; have h14 : (14 : V) = ((14 : ℕ) : V) := rfl
    have h15 : (15 : V) = ((15 : ℕ) : V) := rfl; have h16 : (16 : V) = ((16 : ℕ) : V) := rfl
    simp only [flipTokV, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlt_cast, heq_cast]
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp
  · have hgt : (16 : V) < t :=
      lt_iff_succ_le.mpr (by rw [show (16 : V) + 1 = 17 by norm_num]; exact not_lt.mp hlt)
    have hnot7 : ¬t < 7 :=
      not_lt.mpr (le_trans (show (7 : V) ≤ 16 by exact_mod_cast (by decide : 7 ≤ 16)) (le_of_lt hgt))
    have hne : ∀ k : ℕ, k ≤ 16 → t ≠ (k : V) := fun k hk h =>
      not_lt_of_ge (show (k : V) ≤ 16 by exact_mod_cast hk) (h ▸ hgt)
    have h7 := hne 7 (by decide); have h8 := hne 8 (by decide)
    have h9 := hne 9 (by decide); have h10 := hne 10 (by decide)
    have h11 := hne 11 (by decide); have h12 := hne 12 (by decide)
    have h13 := hne 13 (by decide); have h14 := hne 14 (by decide)
    have h15 := hne 15 (by decide); have h16 := hne 16 (by decide)
    norm_cast at h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    simp [flipTokV, hgt, hnot7, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

instance flipTokV_defined [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] :
    𝚺ᴬ₀-Function₁ (flipTokV : V → V) via flipTokVDef :=
  .mk fun v => by
    have hg := (flipTokV_graph (v 0) (v 1)).symm
    simp only [FlipTokRelV] at hg
    simpa [flipTokVDef, numeral_eq_natCast_app] using hg

@[definability, simp] instance flipTokV_definable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] :
    𝚺ᴬ₀-Function₁ (flipTokV : V → V) :=
  flipTokV_defined.to_definable

@[definability, simp] instance flipTokV_definable' [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (flipTokV : V → V) :=
  flipTokV_definable.of_zero

attribute [irreducible] flipTokVDef

lemma flipTokV_eq_of_FlipTokRelV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {t ft : V} (h : FlipTokRelV t ft) :
    ft = flipTokV t :=
  (flipTokV_graph ft t).mpr h

lemma FlipTokRelV_flipTokV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (t : V) : FlipTokRelV t (flipTokV t) :=
  (flipTokV_graph (flipTokV t) t).mp rfl

lemma flipTokV_le_16 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {t : V} (ht : t ≤ 16) : flipTokV t ≤ 16 := by
  have hlt : t < 17 := by rw [show (17 : V) = 16 + 1 by norm_num]; exact le_iff_lt_succ.mp ht
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hlt
  have hm : m < 17 := by exact_mod_cast hlt
  have heq : ∀ a b : ℕ, ((a : V) = (b : V)) ↔ a = b := fun _ _ => nat_cast_inj
  have h7 : (7 : V) = ((7 : ℕ) : V) := rfl; have h8 : (8 : V) = ((8 : ℕ) : V) := rfl
  have h9 : (9 : V) = ((9 : ℕ) : V) := rfl; have h10 : (10 : V) = ((10 : ℕ) : V) := rfl
  have h11 : (11 : V) = ((11 : ℕ) : V) := rfl; have h12 : (12 : V) = ((12 : ℕ) : V) := rfl
  have h13 : (13 : V) = ((13 : ℕ) : V) := rfl; have h14 : (14 : V) = ((14 : ℕ) : V) := rfl
  have h15 : (15 : V) = ((15 : ℕ) : V) := rfl; have h16 : (16 : V) = ((16 : ℕ) : V) := rfl
  simp only [flipTokV, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, heq]
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | omega | (simp; done) | (simp; norm_num)

lemma flipTokV_lt_32 [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {t : V} (ht : t ≤ 16) : flipTokV t < 32 :=
  lt_of_le_of_lt (flipTokV_le_16 ht) (by norm_num)

lemma flipTokV_pos [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {t : V} (ht : 0 < t) : 0 < flipTokV t := by
  by_cases hlt : t < 17
  · obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hlt
    have hm : m < 17 := by exact_mod_cast hlt
    have hm0 : 0 < m := by exact_mod_cast ht
    have heq : ∀ a b : ℕ, ((a : V) = (b : V)) ↔ a = b := fun _ _ => nat_cast_inj
    have h7 : (7 : V) = ((7 : ℕ) : V) := rfl; have h8 : (8 : V) = ((8 : ℕ) : V) := rfl
    have h9 : (9 : V) = ((9 : ℕ) : V) := rfl; have h10 : (10 : V) = ((10 : ℕ) : V) := rfl
    have h11 : (11 : V) = ((11 : ℕ) : V) := rfl; have h12 : (12 : V) = ((12 : ℕ) : V) := rfl
    have h13 : (13 : V) = ((13 : ℕ) : V) := rfl; have h14 : (14 : V) = ((14 : ℕ) : V) := rfl
    have h15 : (15 : V) = ((15 : ℕ) : V) := rfl; have h16 : (16 : V) = ((16 : ℕ) : V) := rfl
    simp only [flipTokV, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, heq]
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | omega | simp
  · have hgt : (16 : V) < t :=
      lt_iff_succ_le.mpr (by rw [show (16 : V) + 1 = 17 by norm_num]; exact not_lt.mp hlt)
    have hrel := FlipTokRelV_flipTokV t
    rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, heq⟩
    · exact (not_lt_of_ge (le_trans (show (7 : V) ≤ 16 by exact_mod_cast (by decide : 7 ≤ 16))
        (le_of_lt hgt)) h).elim
    all_goals first
    | (rw [h] at hgt; exact (not_lt_of_ge (by exact_mod_cast (by decide : _ ≤ 16)) hgt).elim)
    | (rw [heq]; exact ht)

/-- Primitive-recursive blueprint computing `(cur, dual, pow)` step-by-step in base 32. -/
def base32State.blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. ∃ p, !pairDef.val p 0 1 ∧ !pairDef.val y x p”
  succ := .mkSigma
    “y ih k x.
      ∃ cur, !pi₁Def.val cur ih ∧
      ((cur = 0 ∧ y = ih) ∨
       (0 < cur ∧
        ∃ dp, !pi₂Def.val dp ih ∧
        ∃ dual, !pi₁Def.val dual dp ∧
        ∃ pow, !pi₂Def.val pow dp ∧
        ∃ q, !divDef.val q cur 32 ∧
        ∃ r, !remDef.val r cur 32 ∧
        ∃ ft, !flipTokVDef.val ft r ∧
        ∃ dp2, !pairDef.val dp2 (dual + ft * pow) (32 * pow) ∧
        !pairDef.val y q dp2))”

section Base32ISigma1

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open scoped Classical in
/-- Primitive-recursive construction for the base-32 state machine in `𝗜𝚺₁`. -/
noncomputable def base32State.construction : PR.Construction V base32State.blueprint where
  zero := fun v => ⟪v 0, ⟪0, 1⟫⟫
  succ := fun _ _ ih =>
    if π₁ ih = 0 then ih
    else ⟪π₁ ih / 32, ⟪π₁ (π₂ ih) + flipTokV (π₁ ih % 32) * π₂ (π₂ ih), 32 * π₂ (π₂ ih)⟫⟫
  zero_defined := .mk fun v => by simp [base32State.blueprint]
  succ_defined := .mk fun v => by
    simp [base32State.blueprint, numeral_eq_natCast_app]
    by_cases h0 : π₁ (v 1) = 0
    · simp [h0]
    · simp [h0, pos_iff_ne_zero.mpr h0]

/-- State of the base-32 dual/power scanner after `k` steps starting from `x`. -/
noncomputable def base32StateAux (k x : V) : V :=
  base32State.construction.result ![x] k

/-- `𝚺ᴬ₁`-semisentence defining the graph of `base32StateAux`. -/
def base32StateAuxDef : 𝚺ᴬ₁.Semisentence 3 := base32State.blueprint.resultDef

instance base32StateAux_defined :
    𝚺ᴬ₁-Function₂ (base32StateAux : V → V → V) via base32StateAuxDef :=
  .mk fun v => by
    have h := base32State.construction.result_defined_iff (V := V) v
    have hv : (fun i : Fin 1 => v i.succ.succ) = ![v 2] := by
      funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
    rw [hv] at h
    simpa [base32StateAux, base32StateAuxDef] using h

@[definability, simp] instance base32StateAux_definable :
    𝚺ᴬ₁-Function₂ (base32StateAux : V → V → V) :=
  base32StateAux_defined.to_definable

@[definability, simp] instance base32StateAux_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (base32StateAux : V → V → V) :=
  base32StateAux_definable.of_sigmaOne

attribute [irreducible] base32State.blueprint base32StateAuxDef

@[simp] lemma base32StateAux_zero (x : V) : base32StateAux 0 x = ⟪x, ⟪0, 1⟫⟫ := by
  simp [base32StateAux, base32State.construction]

open scoped Classical in
lemma base32StateAux_succ (k x : V) :
    base32StateAux (k + 1) x =
      if π₁ (base32StateAux k x) = 0 then base32StateAux k x
      else ⟪π₁ (base32StateAux k x) / 32,
            ⟪π₁ (π₂ (base32StateAux k x)) +
              flipTokV (π₁ (base32StateAux k x) % 32) * π₂ (π₂ (base32StateAux k x)),
             32 * π₂ (π₂ (base32StateAux k x))⟫⟫ := by
  simp [base32StateAux, base32State.construction]

/-- Internalized base-32 polarity-flipped token code in `𝗜𝚺₁`. -/
noncomputable def base32DualV (x : V) : V := π₁ (π₂ (base32StateAux ‖x‖ x))

/-- Internalized base-32 length power (`32^(tokLen x)`) in `𝗜𝚺₁`. -/
noncomputable def base32PowV (x : V) : V := π₂ (π₂ (base32StateAux ‖x‖ x))

/-- Internalized Gödel number of the implication `φ 🡒 ψ` (`∼φ ⋎ ψ`) in `𝗜𝚺₁`. -/
noncomputable def codeImpV (x y : V) : V :=
  14 + 32 * (base32DualV x + base32PowV x * y)

@[definability, simp] instance base32DualV_definable : 𝚺ᴬ₁-Function₁ (base32DualV : V → V) := by
  unfold base32DualV; definability

@[definability, simp] instance base32DualV_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (base32DualV : V → V) :=
  base32DualV_definable.of_sigmaOne

@[definability, simp] instance base32PowV_definable : 𝚺ᴬ₁-Function₁ (base32PowV : V → V) := by
  unfold base32PowV; definability

@[definability, simp] instance base32PowV_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (base32PowV : V → V) :=
  base32PowV_definable.of_sigmaOne

@[definability, simp] instance codeImpV_definable : 𝚺ᴬ₁-Function₂ (codeImpV : V → V → V) := by
  unfold codeImpV; definability

@[definability, simp] instance codeImpV_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (codeImpV : V → V → V) :=
  codeImpV_definable.of_sigmaOne

private lemma base32StateAux_stable {k x : V} (h : π₁ (base32StateAux k x) = 0) (m : V) :
    base32StateAux (k + m) x = base32StateAux k x := by
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, base32StateAux_succ, ih, h]; simp

private lemma base32StateAux_cur_mul_exp_le (x k : V) :
    π₁ (base32StateAux k x) * Exp.exp k ≤ x := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih =>
    rw [base32StateAux_succ, exp_succ]
    by_cases h0 : π₁ (base32StateAux k x) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, pi₁_pair]
      have h2_32 : (2 : V) ≤ 32 := by exact_mod_cast (by decide : 2 ≤ 32)
      calc (π₁ (base32StateAux k x) / 32) * (2 * Exp.exp k)
          ≤ (π₁ (base32StateAux k x) / 32) * (32 * Exp.exp k) :=
              mul_le_mul_left (mul_le_mul_right h2_32)
        _ = (32 * (π₁ (base32StateAux k x) / 32)) * Exp.exp k := by ring
        _ ≤ π₁ (base32StateAux k x) * Exp.exp k :=
              mul_le_mul_right (mul_div_le (π₁ (base32StateAux k x)) 32)
        _ ≤ x := ih

private lemma base32StateAux_cur_len_eq_zero (x : V) :
    π₁ (base32StateAux ‖x‖ x) = 0 := by
  by_contra hne
  have h1 : (1 : V) ≤ π₁ (base32StateAux ‖x‖ x) := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hne)
  have hle : Exp.exp ‖x‖ ≤ x := calc
    Exp.exp ‖x‖ = 1 * Exp.exp ‖x‖ := (one_mul _).symm
    _ ≤ π₁ (base32StateAux ‖x‖ x) * Exp.exp ‖x‖ := mul_le_mul_right h1
    _ ≤ x := base32StateAux_cur_mul_exp_le x ‖x‖
  exact not_lt_of_ge hle (lt_exp_len_self (exponential_exp ‖x‖))

private lemma base32StateAux_step_cons {d q : V} (hd : d < 32) (hpos : 0 < d + 32 * q) (k : V) :
    π₁ (base32StateAux (k + 1) (d + 32 * q)) = π₁ (base32StateAux k q) ∧
    π₁ (π₂ (base32StateAux (k + 1) (d + 32 * q))) =
      flipTokV d + 32 * π₁ (π₂ (base32StateAux k q)) ∧
    π₂ (π₂ (base32StateAux (k + 1) (d + 32 * q))) =
      32 * π₂ (π₂ (base32StateAux k q)) := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    rw [base32StateAux_succ 0 (d + 32 * q), base32StateAux_zero, base32StateAux_zero,
      pi₁_pair, pi₂_pair, pi₁_pair, pi₂_pair]
    have hne : d + 32 * q ≠ 0 := ne_of_gt hpos
    simp only [hne, ↓reduceIte, pi₁_pair, pi₂_pair, zero_add, mul_one]
    have hdiv : (d + 32 * q) / 32 = q := by
      rw [add_comm, mul_comm]; exact div_mul_add q 32 hd
    have hmod : (d + 32 * q) % 32 = d := by
      rw [mul_comm (32 : V) q, mod_add_mul d q (by norm_num), mod_eq_self_of_lt hd]
    rw [hdiv, hmod]
    exact ⟨rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨ihC, ihD, ihP⟩ := ih
    rw [base32StateAux_succ (k + 1) (d + 32 * q), base32StateAux_succ k q, ihC]
    by_cases h0 : π₁ (base32StateAux k q) = 0
    · simp only [h0, ↓reduceIte, ihC, ihD, ihP, and_self]
    · simp only [h0, ↓reduceIte, pi₁_pair, pi₂_pair, ihD, ihP]
      exact ⟨trivial, by ring, trivial⟩

@[simp] lemma base32DualV_zero : base32DualV (0 : V) = 0 := by
  simp [base32DualV]

@[simp] lemma base32PowV_zero : base32PowV (0 : V) = 1 := by
  simp [base32PowV]

lemma base32DualV_cons {d q : V} (hd : d < 32) (hpos : 0 < d + 32 * q) :
    base32DualV (d + 32 * q) = flipTokV d + 32 * base32DualV q := by
  set x : V := d + 32 * q
  have hqx : q ≤ x := calc
    q = 1 * q := (one_mul q).symm
    _ ≤ 32 * q := mul_le_mul_right (by norm_num)
    _ ≤ d + 32 * q := le_add_self
  have hlen_le : ‖q‖ ≤ ‖x‖ := length_monotone hqx
  have hst_x : base32StateAux (‖x‖ + 1) x = base32StateAux ‖x‖ x :=
    base32StateAux_stable (base32StateAux_cur_len_eq_zero x) 1
  have hst_q : base32StateAux ‖x‖ q = base32StateAux ‖q‖ q := by
    have heq : ‖q‖ + (‖x‖ - ‖q‖) = ‖x‖ := add_tsub_self_of_le hlen_le
    rw [← heq]
    exact base32StateAux_stable (base32StateAux_cur_len_eq_zero q) (‖x‖ - ‖q‖)
  have hstep := (base32StateAux_step_cons hd hpos ‖x‖).2.1
  simp only [base32DualV]
  rw [← hst_x, hstep, hst_q]

lemma base32PowV_cons {d q : V} (hd : d < 32) (hpos : 0 < d + 32 * q) :
    base32PowV (d + 32 * q) = 32 * base32PowV q := by
  set x : V := d + 32 * q
  have hqx : q ≤ x := calc
    q = 1 * q := (one_mul q).symm
    _ ≤ 32 * q := mul_le_mul_right (by norm_num)
    _ ≤ d + 32 * q := le_add_self
  have hlen_le : ‖q‖ ≤ ‖x‖ := length_monotone hqx
  have hst_x : base32StateAux (‖x‖ + 1) x = base32StateAux ‖x‖ x :=
    base32StateAux_stable (base32StateAux_cur_len_eq_zero x) 1
  have hst_q : base32StateAux ‖x‖ q = base32StateAux ‖q‖ q := by
    have heq : ‖q‖ + (‖x‖ - ‖q‖) = ‖x‖ := add_tsub_self_of_le hlen_le
    rw [← heq]
    exact base32StateAux_stable (base32StateAux_cur_len_eq_zero q) (‖x‖ - ‖q‖)
  have hstep := (base32StateAux_step_cons hd hpos ‖x‖).2.2
  simp only [base32PowV]
  rw [← hst_x, hstep, hst_q]

/-! #### 8.2 Horner Segment Correspondence & Polish Parse Prefix-Freeness in `𝗜𝚺₁` -/

private lemma div_mul_shift {d q P : V} (hd : d < 32) (hP : 0 < P) :
    (d + 32 * q) / (32 * P) = q / P := by
  apply div_eq_of
  · calc 32 * P * (q / P) = 32 * (P * (q / P)) := by ring
      _ ≤ 32 * q := mul_le_mul_left (mul_div_le q P)
      _ ≤ d + 32 * q := le_add_self
  · have hq : q + 1 ≤ P * (q / P + 1) := lt_iff_succ_le.mp (lt_mul_div_succ q hP)
    calc d + 32 * q < 32 + 32 * q := by simpa using hd
      _ = 32 * (q + 1) := by ring
      _ ≤ 32 * (P * (q / P + 1)) := mul_le_mul_left hq
      _ = 32 * P * (q / P + 1) := by ring

private lemma div_add_mul_32_mod {A B P : V} (hP : 0 < P) :
    ((A + 32 * P * B) / P) % 32 = (A / P) % 32 := by
  have hdiv : (A + 32 * P * B) / P = A / P + 32 * B := by
    apply div_eq_of
    · calc P * (A / P + 32 * B) = P * (A / P) + 32 * P * B := by ring
        _ ≤ A + 32 * P * B := add_le_add (mul_div_le A P) (le_refl _)
    · calc A + 32 * P * B < P * (A / P + 1) + 32 * P * B :=
            add_lt_add_of_lt_of_le (lt_mul_div_succ A hP) (le_refl _)
        _ = P * (A / P + 32 * B + 1) := by ring
  rw [hdiv, mul_comm (32 : V) B, mod_add_mul _ _ (by norm_num)]

private lemma parseRecOkV_tok_pos {c d nT nF nP offF offP j : V}
    (hp : ParseRecOkV c d nT nF nP offF offP j) :
    0 < dagP c d offP j 0 := by
  rcases hp with ⟨_, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
  · rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht | ht, _⟩ <;> rw [ht] <;> norm_num
  · rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht | ht | ht | ht, _⟩ | ⟨ht | ht, _⟩ | ⟨ht | ht, _⟩ <;>
      rw [ht] <;> norm_num

/-- Every parse segment `[j, j + len)` in a valid DAG proof has a unique code `< 32^len`
satisfying the Horner, dual-Horner, `base32PowV`, and base-32 digit extraction identities. -/
private lemma horner_seg_props {restrict : Bool} {c d a x nT nF nR nS nP conclP : V}
    (hv : ValidDAGVAt restrict c d a x nT nF nR nS nP conclP) :
    ∀ len ≤ nP, ∀ j ≤ nP, j + len ≤ nP →
      ∃ code < Exp.exp (5 * len),
        dagH c d (dagOffH nT nF nR nS nP) j =
          code + Exp.exp (5 * len) * dagH c d (dagOffH nT nF nR nS nP) (j + len) ∧
        dagDH c d (dagOffD nT nF nR nS nP) j =
          base32DualV code + Exp.exp (5 * len) * dagDH c d (dagOffD nT nF nR nS nP) (j + len) ∧
        base32PowV code = Exp.exp (5 * len) ∧
        base32DualV code < Exp.exp (5 * len) ∧
        (∀ k < len, (code / Exp.exp (5 * k)) % 32 = dagP c d (dagOffP nT nF nR nS) (j + k) 0) ∧
        (∀ k < len, (base32DualV code / Exp.exp (5 * k)) % 32 =
          flipTokV (dagP c d (dagOffP nT nF nR nS) (j + k) 0)) := by
  set offP := dagOffP nT nF nR nS
  set offH := dagOffH nT nF nR nS nP
  set offD := dagOffD nT nF nR nS nP
  intro len
  induction len using ISigma1.sigma1_succ_induction with
  | hP => dsimp only [dagH, dagDH, dagP]; definability
  | zero =>
    intro _ j _ _
    refine ⟨0, by simp, by simp, by simp, by simp, by simp,
      fun _ hk => (not_lt_zero hk).elim, fun _ hk => (not_lt_zero hk).elim⟩
  | succ len ih =>
    intro hlen1 j _ hjlen1
    have hlen : len ≤ nP := le_trans le_self_add hlen1
    have hj_lt : j < nP := lt_iff_succ_le.mpr (calc
      j + 1 ≤ j + (len + 1) := add_le_add (le_refl j) le_add_self
      _ ≤ nP := hjlen1)
    have hj1_le : j + 1 ≤ nP := lt_iff_succ_le.mp hj_lt
    have hj1_len : (j + 1) + len ≤ nP := by rw [add_right_comm, add_assoc]; exact hjlen1
    obtain ⟨code', hlt', hH', hD', hPow', hDualLt', hdig', hddig'⟩ := ih hlen (j + 1) hj1_le hj1_len
    have hp := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj_lt
    have htok_le : dagP c d offP j 0 ≤ 16 := parseRecOkV_tok_le_16 hp.1
    have htok_lt : dagP c d offP j 0 < 32 := parseRecOkV_tok_lt_32 hp.1
    have htok_pos : 0 < dagP c d offP j 0 := parseRecOkV_tok_pos hp.1
    obtain ⟨hHstep, ⟨ft, _, hftrel, hDstep⟩, _⟩ := hp.2
    have hft_eq : ft = flipTokV (dagP c d offP j 0) := flipTokV_eq_of_FlipTokRelV hftrel
    have hft_lt : flipTokV (dagP c d offP j 0) < 32 := flipTokV_lt_32 htok_le
    set code : V := dagP c d offP j 0 + 32 * code'
    have hcode_pos : 0 < code := lt_of_lt_of_le htok_pos le_self_add
    have hexp_step : Exp.exp (5 * (len + 1)) = 32 * Exp.exp (5 * len) := by
      rw [mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * len)), exp_five_eq_32]
    have hcode_lt : code < Exp.exp (5 * (len + 1)) := by
      rw [hexp_step]
      calc dagP c d offP j 0 + 32 * code'
          < 32 + 32 * code' := by simpa using htok_lt
        _ = 32 * (code' + 1) := by ring
        _ ≤ 32 * Exp.exp (5 * len) := mul_le_mul_left (lt_iff_succ_le.mp hlt')
    have hdual_eq : base32DualV code = flipTokV (dagP c d offP j 0) + 32 * base32DualV code' :=
      base32DualV_cons htok_lt hcode_pos
    have hpow_eq : base32PowV code = Exp.exp (5 * (len + 1)) := by
      rw [base32PowV_cons htok_lt hcode_pos, hPow', hexp_step]
    have hdual_lt : base32DualV code < Exp.exp (5 * (len + 1)) := by
      rw [hdual_eq, hexp_step]
      calc flipTokV (dagP c d offP j 0) + 32 * base32DualV code'
          < 32 + 32 * base32DualV code' := by simpa using hft_lt
        _ = 32 * (base32DualV code' + 1) := by ring
        _ ≤ 32 * Exp.exp (5 * len) := mul_le_mul_left (lt_iff_succ_le.mp hDualLt')
    have hj_eq : j + 1 + len = j + (len + 1) := by ring
    refine ⟨code, hcode_lt, ?_, ?_, hpow_eq, hdual_lt, ?_, ?_⟩
    · rw [hHstep, hH', hj_eq, hexp_step]; ring
    · rw [hDstep, hft_eq, hD', hj_eq, hdual_eq, hexp_step]; ring
    · intro k hk
      rcases eq_zero_or_pos k with rfl | hk_pos
      · simp only [mul_zero, exp_zero, Arithmetic.div_one, add_zero]
        show (dagP c d offP j 0 + 32 * code') % 32 = dagP c d offP j 0
        rw [mul_comm (32 : V), mod_add_mul _ _ (by norm_num), mod_eq_self_of_lt htok_lt]
      · obtain ⟨k', rfl⟩ := eq_succ_of_pos hk_pos
        have hk' : k' < len := lt_of_add_lt_add_right hk
        have hexp_k : Exp.exp (5 * (k' + 1)) = 32 * Exp.exp (5 * k') := by
          rw [mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * k')), exp_five_eq_32]
        rw [hexp_k, div_mul_shift htok_lt (exp_pos _), hdig' k' hk',
          show j + 1 + k' = j + (k' + 1) by ring]
    · intro k hk
      rcases eq_zero_or_pos k with rfl | hk_pos
      · simp only [mul_zero, exp_zero, Arithmetic.div_one, add_zero, hdual_eq]
        rw [mul_comm (32 : V), mod_add_mul _ _ (by norm_num), mod_eq_self_of_lt hft_lt]
      · obtain ⟨k', rfl⟩ := eq_succ_of_pos hk_pos
        have hk' : k' < len := lt_of_add_lt_add_right hk
        have hexp_k : Exp.exp (5 * (k' + 1)) = 32 * Exp.exp (5 * k') := by
          rw [mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * k')), exp_five_eq_32]
        rw [hdual_eq, hexp_k, div_mul_shift hft_lt (exp_pos _), hddig' k' hk',
          show j + 1 + k' = j + (k' + 1) by ring]

/-- Helper for arity classification of Polish parse records under `flipTokV`. -/
private lemma flipTokV_val_cases (t : V) :
    (t = 1 → flipTokV t = 1) ∧ (t = 2 → flipTokV t = 2) ∧
    (t = 3 → flipTokV t = 3) ∧ (t = 4 → flipTokV t = 4) ∧
    (t = 5 → flipTokV t = 5) ∧ (t = 6 → flipTokV t = 6) ∧
    (t = 7 → flipTokV t = 8) ∧ (t = 8 → flipTokV t = 7) ∧
    (t = 9 → flipTokV t = 10) ∧ (t = 10 → flipTokV t = 9) ∧
    (t = 11 → flipTokV t = 12) ∧ (t = 12 → flipTokV t = 11) ∧
    (t = 13 → flipTokV t = 14) ∧ (t = 14 → flipTokV t = 13) ∧
    (t = 15 → flipTokV t = 16) ∧ (t = 16 → flipTokV t = 15) := by
  have heq : ∀ a b : ℕ, ((a : V) = (b : V)) ↔ a = b := fun _ _ => nat_cast_inj
  have h1 : (1 : V) = ((1 : ℕ) : V) := Nat.cast_one.symm; have h2 : (2 : V) = ((2 : ℕ) : V) := rfl
  have h3 : (3 : V) = ((3 : ℕ) : V) := rfl; have h4 : (4 : V) = ((4 : ℕ) : V) := rfl
  have h5 : (5 : V) = ((5 : ℕ) : V) := rfl; have h6 : (6 : V) = ((6 : ℕ) : V) := rfl
  have h7 : (7 : V) = ((7 : ℕ) : V) := rfl; have h8 : (8 : V) = ((8 : ℕ) : V) := rfl
  have h9 : (9 : V) = ((9 : ℕ) : V) := rfl; have h10 : (10 : V) = ((10 : ℕ) : V) := rfl
  have h11 : (11 : V) = ((11 : ℕ) : V) := rfl; have h12 : (12 : V) = ((12 : ℕ) : V) := rfl
  have h13 : (13 : V) = ((13 : ℕ) : V) := rfl; have h14 : (14 : V) = ((14 : ℕ) : V) := rfl
  have h15 : (15 : V) = ((15 : ℕ) : V) := rfl; have h16 : (16 : V) = ((16 : ℕ) : V) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rintro rfl; simp only [flipTokV, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, heq]; norm_num)

/-- Polish parse prefix-freeness in `𝗜𝚺₁`: if two valid parse segments have the same `isForm`
flag and agree pointwise up to `flipTokV` on their common prefix, then they have equal length. -/
private lemma parse_prefix_free
    {c₁ d₁ nT₁ nF₁ nP₁ offF₁ offP₁ c₂ d₂ nT₂ nF₂ nP₂ offF₂ offP₂ : V}
    (hp₁ : ∀ j < nP₁, ParseRecOkV c₁ d₁ nT₁ nF₁ nP₁ offF₁ offP₁ j)
    (hp₂ : ∀ j < nP₂, ParseRecOkV c₂ d₂ nT₂ nF₂ nP₂ offF₂ offP₂ j) :
    ∀ len₁ : V, ∀ j₁ < nP₁, ∀ j₂ < nP₂,
      dagP c₁ d₁ offP₁ j₁ 1 = j₁ + len₁ →
      dagP c₁ d₁ offP₁ j₁ 3 = dagP c₂ d₂ offP₂ j₂ 3 →
      (∀ k < len₁, j₂ + k < dagP c₂ d₂ offP₂ j₂ 1 →
        dagP c₁ d₁ offP₁ (j₁ + k) 0 = flipTokV (dagP c₂ d₂ offP₂ (j₂ + k) 0)) →
      dagP c₂ d₂ offP₂ j₂ 1 = j₂ + len₁ := by
  intro len₁
  induction len₁ using ISigma1.sigma1_order_induction with
  | hP => dsimp only [dagP]; definability
  | ind len₁ ih =>
    intro j₁ hj₁ j₂ hj₂ hend₁ hisf hagree
    have hok₁ := hp₁ j₁ hj₁
    have hok₂ := hp₂ j₂ hj₂
    have hlen₁_pos : 0 < len₁ := by
      rcases eq_zero_or_pos len₁ with rfl | hpos
      · rw [add_zero] at hend₁; exact (ne_of_lt hok₁.1 hend₁.symm).elim
      · exact hpos
    have htok0 : dagP c₁ d₁ offP₁ j₁ 0 = flipTokV (dagP c₂ d₂ offP₂ j₂ 0) := by
      have h := hagree 0 hlen₁_pos (by simpa using hok₂.1)
      simpa using h
    have hfc := flipTokV_val_cases (dagP c₂ d₂ offP₂ j₂ 0)
    -- Helper: given unary children at j₁+1 and j₂+1 with same isForm, apply IH
    have hunary :
        ∀ (hj₁1 : j₁ + 1 < nP₁) (hj₂1 : j₂ + 1 < nP₂),
          dagP c₁ d₁ offP₁ j₁ 1 = dagP c₁ d₁ offP₁ (j₁ + 1) 1 →
          dagP c₂ d₂ offP₂ j₂ 1 = dagP c₂ d₂ offP₂ (j₂ + 1) 1 →
          dagP c₁ d₁ offP₁ (j₁ + 1) 3 = dagP c₂ d₂ offP₂ (j₂ + 1) 3 →
          dagP c₂ d₂ offP₂ j₂ 1 = j₂ + len₁ := by
      intro hj₁1 hj₂1 he₁ he₂ hcf
      obtain ⟨len', rfl⟩ := eq_succ_of_pos hlen₁_pos
      have hend₁' : dagP c₁ d₁ offP₁ (j₁ + 1) 1 = (j₁ + 1) + len' := by
        rw [← he₁, hend₁]; ring
      have hsub := ih len' (lt_add_one len') (j₁ + 1) hj₁1 (j₂ + 1) hj₂1 hend₁' hcf fun k hk hk2 => by
        have h1 : k + 1 < len' + 1 := by simpa using hk
        have h2 : j₂ + (k + 1) < dagP c₂ d₂ offP₂ j₂ 1 := by
          rw [he₂, show j₂ + (k + 1) = j₂ + 1 + k by ring]; exact hk2
        simpa [show j₁ + (k + 1) = j₁ + 1 + k by ring,
               show j₂ + (k + 1) = j₂ + 1 + k by ring] using hagree (k + 1) h1 h2
      rw [he₂, hsub]; ring
    -- Helper: given binary children (j₁+1, eL₁) and (j₂+1, eL₂) with matching isForm flags, apply IH twice
    have hbinary :
        ∀ (hj₁1 : j₁ + 1 < nP₁) (hj₂1 : j₂ + 1 < nP₂)
          (heL₁ : dagP c₁ d₁ offP₁ (j₁ + 1) 1 < nP₁) (heL₂ : dagP c₂ d₂ offP₂ (j₂ + 1) 1 < nP₂),
          dagP c₁ d₁ offP₁ j₁ 1 = dagP c₁ d₁ offP₁ (dagP c₁ d₁ offP₁ (j₁ + 1) 1) 1 →
          dagP c₂ d₂ offP₂ j₂ 1 = dagP c₂ d₂ offP₂ (dagP c₂ d₂ offP₂ (j₂ + 1) 1) 1 →
          dagP c₁ d₁ offP₁ (j₁ + 1) 3 = dagP c₂ d₂ offP₂ (j₂ + 1) 3 →
          dagP c₁ d₁ offP₁ (dagP c₁ d₁ offP₁ (j₁ + 1) 1) 3 =
            dagP c₂ d₂ offP₂ (dagP c₂ d₂ offP₂ (j₂ + 1) 1) 3 →
          dagP c₂ d₂ offP₂ j₂ 1 = j₂ + len₁ := by
      intro hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ hcfL hcfR
      set eL₁ := dagP c₁ d₁ offP₁ (j₁ + 1) 1
      set eL₂ := dagP c₂ d₂ offP₂ (j₂ + 1) 1
      have hokL₁ := hp₁ (j₁ + 1) hj₁1
      have hokR₁ := hp₁ eL₁ heL₁
      have hokL₂ := hp₂ (j₂ + 1) hj₂1
      have hokR₂ := hp₂ eL₂ heL₂
      set lenL := eL₁ - (j₁ + 1)
      have heL₁_eq : eL₁ = (j₁ + 1) + lenL := (add_tsub_self_of_le (le_of_lt hokL₁.1)).symm
      set lenR := dagP c₁ d₁ offP₁ eL₁ 1 - eL₁
      have heR₁_eq : dagP c₁ d₁ offP₁ eL₁ 1 = eL₁ + lenR :=
        (add_tsub_self_of_le (le_of_lt hokR₁.1)).symm
      have hlenL_pos : 0 < lenL := pos_sub_iff_lt.mpr hokL₁.1
      have hlenR_pos : 0 < lenR := pos_sub_iff_lt.mpr hokR₁.1
      have hsum_len : len₁ = 1 + lenL + lenR := by
        have h1 : j₁ + len₁ = j₁ + (1 + lenL + lenR) := calc
          j₁ + len₁ = dagP c₁ d₁ offP₁ j₁ 1 := hend₁.symm
          _ = dagP c₁ d₁ offP₁ eL₁ 1 := he₁
          _ = eL₁ + lenR := heR₁_eq
          _ = (j₁ + 1 + lenL) + lenR := by rw [heL₁_eq]
          _ = j₁ + (1 + lenL + lenR) := by ring
        exact add_left_cancel h1
      have hlenL_lt : lenL < len₁ := by
        rw [hsum_len]
        have hpos : (0 : V) < 1 + lenR := lt_of_lt_of_le one_pos le_self_add
        calc lenL < lenL + (1 + lenR) := lt_add_of_pos_right lenL hpos
          _ = 1 + lenL + lenR := by ring
      have hlenR_lt : lenR < len₁ := by
        rw [hsum_len]
        have hpos : (0 : V) < 1 + lenL := lt_of_lt_of_le one_pos le_self_add
        calc lenR < (1 + lenL) + lenR := lt_add_of_pos_left lenR hpos
          _ = 1 + lenL + lenR := rfl
      have heL₂_le_end : eL₂ < dagP c₂ d₂ offP₂ j₂ 1 := by
        rw [he₂]; exact hokR₂.1
      have hL_eq : eL₂ = (j₂ + 1) + lenL :=
        ih lenL hlenL_lt (j₁ + 1) hj₁1 (j₂ + 1) hj₂1 heL₁_eq hcfL fun k hk hk2 => by
          have hk1 : 1 + k < len₁ := by
            rw [hsum_len]
            calc 1 + k < 1 + lenL := by simpa using hk
              _ ≤ 1 + lenL + lenR := le_self_add
          have hk2' : j₂ + (1 + k) < dagP c₂ d₂ offP₂ j₂ 1 :=
            lt_trans (by rw [← add_assoc]; exact hk2) heL₂_le_end
          simpa [add_assoc] using hagree (1 + k) hk1 hk2'
      have hR_eq : dagP c₂ d₂ offP₂ eL₂ 1 = eL₂ + lenR :=
        ih lenR hlenR_lt eL₁ heL₁ eL₂ heL₂ heR₁_eq hcfR fun k hk hk2 => by
          have hk1 : (1 + lenL) + k < len₁ := by
            rw [hsum_len]; simpa [add_assoc] using hk
          have hk2' : j₂ + ((1 + lenL) + k) < dagP c₂ d₂ offP₂ j₂ 1 := by
            rw [he₂, show j₂ + ((1 + lenL) + k) = eL₂ + k by rw [hL_eq]; ring]; exact hk2
          have h1eq : j₁ + ((1 + lenL) + k) = eL₁ + k := by rw [heL₁_eq]; ring
          have h2eq : j₂ + ((1 + lenL) + k) = eL₂ + k := by rw [hL_eq]; ring
          simpa [h1eq, h2eq] using hagree ((1 + lenL) + k) hk1 hk2'
      rw [he₂, hR_eq, hL_eq, hsum_len]; ring
    -- Case split on isForm = 0 vs isForm = 1
    rcases hok₁.2.2 with ⟨his₁, _, hc₁⟩ | ⟨his₁, _, hc₁⟩ <;>
    rcases hok₂.2.2 with ⟨his₂, _, hc₂⟩ | ⟨his₂, _, hc₂⟩
    · -- Both terms (`isForm = 0`): tokens in `{1..6}`, `flipTokV` is identity
      rcases hc₂ with ⟨ht₂, he₂, _⟩ | ⟨ht₂, he₂, _⟩ | ⟨ht₂, he₂, _⟩ |
          ⟨ht₂, hj₂1, h2f, he₂, _⟩ | ⟨ht₂ | ht₂, hj₂1, h2f, heL₂, h2f2, he₂, _⟩
      · rw [hfc.1 ht₂] at htok0
        rcases hc₁ with ⟨_, he₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · have hl1 : len₁ = 1 := add_left_cancel (hend₁.symm.trans he₁); rw [hl1]; exact he₂
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨_, he₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · have hl1 : len₁ = 1 := add_left_cancel (hend₁.symm.trans he₁); rw [hl1]; exact he₂
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, he₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · have hl1 : len₁ = 1 := add_left_cancel (hend₁.symm.trans he₁); rw [hl1]; exact he₂
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, hj₁1, h1f, he₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hunary hj₁1 hj₂1 he₁ he₂ (h1f.trans h2f.symm)
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
      · rw [hfc.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
    · rw [his₁, his₂] at hisf; exact absurd hisf (by norm_num)
    · rw [his₁, his₂] at hisf; exact absurd hisf (by norm_num)
    · -- Both formulas (`isForm = 1`): tokens in `{7..16}`, `flipTokV` preserves arity & child `isForm`
      rcases hc₂ with ⟨ht₂, he₂, _⟩ | ⟨ht₂, he₂, _⟩ |
          ⟨ht₂ | ht₂ | ht₂ | ht₂, hj₂1, h2f, heL₂, h2f2, he₂, _⟩ |
          ⟨ht₂ | ht₂, hj₂1, h2f, heL₂, h2f2, he₂, _⟩ |
          ⟨ht₂ | ht₂, hj₂1, h2f, he₂, _⟩
      · rw [hfc.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨_, he₁, _⟩ | ⟨ht₁ | ht₁ | ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · have hl1 : len₁ = 1 := add_left_cancel (hend₁.symm.trans he₁); rw [hl1]; exact he₂
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨_, he₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁ | ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · have hl1 : len₁ = 1 := add_left_cancel (hend₁.symm.trans he₁); rw [hl1]; exact he₂
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁ | ht₁ | ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁ | ht₁ | ht₁, _⟩ | ⟨_, hj₁1, h1f, heL₁, h1f2, he₁, _⟩ | ⟨ht₁ | ht₁, _⟩
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
        · exact hbinary hj₁1 hj₂1 heL₁ heL₂ he₁ he₂ (h1f.trans h2f.symm) (h1f2.trans h2f2.symm)
        all_goals rw [htok0] at ht₁; exact absurd ht₁ (by norm_num)
      · rw [hfc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁ | ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨_, hj₁1, h1f, he₁, _⟩
        all_goals first
        | (rw [htok0] at ht₁; exact absurd ht₁ (by norm_num))
        | exact hunary hj₁1 hj₂1 he₁ he₂ (h1f.trans h2f.symm)
      · rw [hfc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht₂] at htok0
        rcases hc₁ with ⟨ht₁, _⟩ | ⟨ht₁, _⟩ | ⟨ht₁ | ht₁ | ht₁ | ht₁, _⟩ | ⟨ht₁ | ht₁, _⟩ | ⟨_, hj₁1, h1f, he₁, _⟩
        all_goals first
        | (rw [htok0] at ht₁; exact absurd ht₁ (by norm_num))
        | exact hunary hj₁1 hj₂1 he₁ he₂ (h1f.trans h2f.symm)

end Base32ISigma1

end InternalBase32

section CodeImpNat

private lemma flipTokV_nat (t : ℕ) : flipTokV (V := ℕ) t = flipTok t := by
  have h := (flipTokV_graph (V := ℕ) (flipTokV (V := ℕ) t) t).mp rfl
  simp only [FlipTokRelV, foundation_ofNat_nat] at h
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
    simp [flipTok] at h ⊢ <;> omega

private lemma base32_encodeTokens_nat :
    ∀ xs : List ℕ, (∀ t ∈ xs, 1 ≤ t ∧ t ≤ 16) →
      base32DualV (V := ℕ) (encodeTokens xs) = encodeTokens (xs.map flipTok) ∧
      base32PowV (V := ℕ) (encodeTokens xs) = 32 ^ xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simp [encodeTokens, base32DualV_zero, base32PowV_zero]
  | cons t ts ih =>
    intro hmem
    have ht := hmem t (List.mem_cons_self ..)
    obtain ⟨ihD, ihP⟩ := ih fun u hu => hmem u (List.mem_cons_of_mem t hu)
    have hlt32 : t < 32 := by omega
    have hpos : 0 < t + 32 * encodeTokens ts := by omega
    have hD := base32DualV_cons (V := ℕ) (d := t) (q := encodeTokens ts) (by simpa [foundation_ofNat_nat] using hlt32)
      (by simpa [foundation_ofNat_nat] using hpos)
    have hP := base32PowV_cons (V := ℕ) (d := t) (q := encodeTokens ts) (by simpa [foundation_ofNat_nat] using hlt32)
      (by simpa [foundation_ofNat_nat] using hpos)
    simp only [foundation_ofNat_nat, flipTokV_nat, ihD, ihP] at hD hP
    refine ⟨?_, ?_⟩
    · simp only [encodeTokens, TOK_BASE, List.map_cons]; exact hD
    · simp only [encodeTokens, TOK_BASE, List.length_cons, pow_succ']; exact hP

/-- On the standard model `ℕ`, `codeImpV` computes the exact Gödel number of `φ 🡒 ψ`. -/
theorem codeImpV_nat (φ ψ : ArithmeticSentence) :
    codeImpV (V := ℕ) (sentCode φ) (sentCode ψ) = sentCode (φ 🡒 ψ) := by
  obtain ⟨hD, hP⟩ := base32_encodeTokens_nat (toksOfForm φ) (fun t ht => toksOfForm_mem φ ht)
  simp only [codeImpV, foundation_ofNat_nat, sentCode, hD, hP]
  have himp : toksOfForm (φ 🡒 ψ) = TOK_OR :: ((toksOfForm φ).map flipTok ++ toksOfForm ψ) := by
    change toksOfForm (∼φ ⋎ ψ) = _
    simp [toksOfForm, toksOfForm_neg]
  rw [himp, encodeTokens, encodeTokens_append, List.length_map]
  rfl

end CodeImpNat

/-! #### 8.3 Additive Modus Ponens (`boxCoreV_dist`) in `𝗜𝚺₁` -/

section InternalDist

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma add_sub_cancel_l (x y : V) : (x + y) - x = y :=
  add_left_cancel (add_tsub_self_of_le (le_self_add : x ≤ x + y))

private lemma div_K_mul_add {K i f : V} (hf : f < K) : (K * i + f) / K = i := by
  rw [mul_comm K i]; exact div_mul_add i K hf

private lemma mod_K_mul_add {K i f : V} (hf : f < K) : (K * i + f) % K = f := by
  have hK : 0 < K := lt_of_le_of_lt (Arithmetic.zero_le f) hf
  rw [add_comm, mul_comm K i, mod_add_mul f i hK, mod_eq_self_of_lt hf]

private lemma exp_five_mul_sub_add {j e nP : V} (hje : j ≤ e) (he : e ≤ nP) :
    Exp.exp (5 * (e - j)) * Exp.exp (5 * (nP - e)) = Exp.exp (5 * (nP - j)) := by
  rw [← exp_add, ← mul_add]
  congr 2
  have h1 : j + ((e - j) + (nP - e)) = j + (nP - j) := by
    calc j + ((e - j) + (nP - e)) = (j + (e - j)) + (nP - e) := by ring
      _ = e + (nP - e) := by rw [add_tsub_self_of_le hje]
      _ = nP := add_tsub_self_of_le he
      _ = j + (nP - j) := (add_tsub_self_of_le (le_trans hje he)).symm
  exact add_left_cancel h1

private lemma exp_five_mul_len_sub {j len e nP : V} (hj : j + len = e) (he : e ≤ nP) :
    Exp.exp (5 * len) * Exp.exp (5 * (nP - e)) = Exp.exp (5 * (nP - j)) := by
  have hje : j ≤ e := hj ▸ le_self_add
  have hlen : len = e - j := by rw [← hj, add_sub_cancel_l]
  rw [hlen]
  exact exp_five_mul_sub_add hje he

private lemma euclidean_eq_of_add_mul {P r₁ q₁ r₂ q₂ : V}
    (hr₁ : r₁ < P) (hr₂ : r₂ < P) (heq : r₁ + P * q₁ = r₂ + P * q₂) :
    r₁ = r₂ ∧ q₁ = q₂ := by
  have hq₁ : (r₁ + P * q₁) / P = q₁ := by rw [add_comm, mul_comm]; exact div_mul_add q₁ P hr₁
  have hq₂ : (r₂ + P * q₂) / P = q₂ := by rw [add_comm, mul_comm]; exact div_mul_add q₂ P hr₂
  have hq : q₁ = q₂ := by rw [← hq₁, heq, hq₂]
  subst hq
  exact ⟨add_right_cancel heq, rfl⟩

private lemma horner_digit_of_add_mul {code len tail k : V} (hk : k < len) :
    ((code + Exp.exp (5 * len) * tail) / Exp.exp (5 * k)) % 32 =
      (code / Exp.exp (5 * k)) % 32 := by
  have hk1 : k + 1 ≤ len := lt_iff_succ_le.mp hk
  have hlen : len = k + 1 + (len - (k + 1)) := (add_tsub_self_of_le hk1).symm
  have hexp : Exp.exp (5 * len) = 32 * Exp.exp (5 * k) * Exp.exp (5 * (len - (k + 1))) := by
    conv_lhs => rw [hlen]
    rw [mul_add, mul_add, mul_one, exp_add, exp_add, exp_five_eq_32]
    ring
  rw [hexp, mul_assoc]
  exact div_add_mul_32_mod (exp_pos (5 * k))

/-- Normal-case parse analysis for `boxCoreV_dist`: given a non-EFQ proof of `codeImpV x y`
and a non-EFQ proof of `x`, decomposes Proof 1's root `⋎` parse record into its left
antecedent segment (encoding `base32DualV x`, with exact length matching Proof 2's conclusion)
and its right consequent segment `eL` (encoding `y`, with `bv = 0`). -/
private lemma parse_imp_decomp {restrict : Bool}
    {c₁ d₁ a nT₁ nF₁ nR₁ nS₁ nP₁ conclP₁ lastIdx₁ c₂ d₂ b nT₂ nF₂ nR₂ nS₂ nP₂ conclP₂ lastIdx₂ x y : V}
    (hv₁ : ValidDAGVAt restrict c₁ d₁ a (codeImpV x y) nT₁ nF₁ nR₁ nS₁ nP₁ conclP₁)
    (hv₂ : ValidDAGVAt restrict c₂ d₂ b x nT₂ nF₂ nR₂ nS₂ nP₂ conclP₂)
    (hlast₁ : lastIdx₁ < nS₁)
    (hnorm₁ :
      dagP c₁ d₁ (dagOffP nT₁ nF₁ nR₁ nS₁) conclP₁ 3 = 1 ∧
      dagP c₁ d₁ (dagOffP nT₁ nF₁ nR₁ nS₁) conclP₁ 2 = dagS c₁ d₁ (dagOffS nT₁ nF₁ nR₁) lastIdx₁ 0 ∧
      ∃ len₁ < nP₁ + 1,
        conclP₁ + len₁ = dagP c₁ d₁ (dagOffP nT₁ nF₁ nR₁ nS₁) conclP₁ 1 ∧
        dagH c₁ d₁ (dagOffH nT₁ nF₁ nR₁ nS₁ nP₁) conclP₁ =
          codeImpV x y +
            dagP32 c₁ d₁ (dagOffPow nT₁ nF₁ nR₁ nS₁ nP₁) len₁ *
              dagH c₁ d₁ (dagOffH nT₁ nF₁ nR₁ nS₁ nP₁) (dagP c₁ d₁ (dagOffP nT₁ nF₁ nR₁ nS₁) conclP₁ 1))
    (hnorm₂ :
      dagP c₂ d₂ (dagOffP nT₂ nF₂ nR₂ nS₂) conclP₂ 3 = 1 ∧
      dagP c₂ d₂ (dagOffP nT₂ nF₂ nR₂ nS₂) conclP₂ 2 = dagS c₂ d₂ (dagOffS nT₂ nF₂ nR₂) lastIdx₂ 0 ∧
      ∃ len₂ < nP₂ + 1,
        conclP₂ + len₂ = dagP c₂ d₂ (dagOffP nT₂ nF₂ nR₂ nS₂) conclP₂ 1 ∧
        dagH c₂ d₂ (dagOffH nT₂ nF₂ nR₂ nS₂ nP₂) conclP₂ =
          x +
            dagP32 c₂ d₂ (dagOffPow nT₂ nF₂ nR₂ nS₂ nP₂) len₂ *
              dagH c₂ d₂ (dagOffH nT₂ nF₂ nR₂ nS₂ nP₂) (dagP c₂ d₂ (dagOffP nT₂ nF₂ nR₂ nS₂) conclP₂ 1)) :
    let offF₁ := dagOffF nT₁
    let offP₁ := dagOffP nT₁ nF₁ nR₁ nS₁
    let offH₁ := dagOffH nT₁ nF₁ nR₁ nS₁ nP₁
    let offP₂ := dagOffP nT₂ nF₂ nR₂ nS₂
    let offD₂ := dagOffD nT₂ nF₂ nR₂ nS₂ nP₂
    let eL := dagP c₁ d₁ offP₁ (conclP₁ + 1) 1
    conclP₁ + 1 < nP₁ ∧
    eL < nP₁ ∧
    dagP c₁ d₁ offP₁ conclP₁ 0 = 14 ∧
    dagP c₁ d₁ offP₁ eL 3 = 1 ∧
    dagP c₁ d₁ offP₁ eL 2 < nF₁ ∧
    dagF c₁ d₁ offF₁ (dagP c₁ d₁ offP₁ eL 2) 3 = 0 ∧
    ∃ lenL ≤ nP₁, ∃ lenR ≤ nP₁,
      (conclP₁ + 1) + lenL = eL ∧
      conclP₂ + lenL = dagP c₂ d₂ offP₂ conclP₂ 1 ∧
      eL + lenR = dagP c₁ d₁ offP₁ eL 1 ∧
      dagH c₁ d₁ offH₁ (conclP₁ + 1) = base32DualV x + Exp.exp (5 * lenL) * dagH c₁ d₁ offH₁ eL ∧
      dagDH c₂ d₂ offD₂ conclP₂ =
        base32DualV x + Exp.exp (5 * lenL) * dagDH c₂ d₂ offD₂ (dagP c₂ d₂ offP₂ conclP₂ 1) ∧
      dagH c₁ d₁ offH₁ eL = y + Exp.exp (5 * lenR) * dagH c₁ d₁ offH₁ (dagP c₁ d₁ offP₁ eL 1) := by
  set offF₁ := dagOffF nT₁
  set offS₁ := dagOffS nT₁ nF₁ nR₁
  set offP₁ := dagOffP nT₁ nF₁ nR₁ nS₁
  set offH₁ := dagOffH nT₁ nF₁ nR₁ nS₁ nP₁
  set offPow₁ := dagOffPow nT₁ nF₁ nR₁ nS₁ nP₁
  set offP₂ := dagOffP nT₂ nF₂ nR₂ nS₂
  set offH₂ := dagOffH nT₂ nF₂ nR₂ nS₂ nP₂
  set offD₂ := dagOffD nT₂ nF₂ nR₂ nS₂ nP₂
  set offPow₂ := dagOffPow nT₂ nF₂ nR₂ nS₂ nP₂
  rcases hnorm₁ with ⟨hpf₁, hpn₁, len₁, hlen₁, hend₁, hhor₁⟩
  rcases hnorm₂ with ⟨hpf₂, _, len₂, hlen₂, hend₂, hhor₂⟩
  have hcP₁ : conclP₁ < nP₁ := hv₁.2.2.2.2.2.2.1
  have hcP₂ : conclP₂ < nP₂ := hv₂.2.2.2.2.2.2.1
  have hp₁_root := (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 conclP₁ hcP₁).1
  have hh₁_root := (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 conclP₁ hcP₁).2
  have hp₂_root := (hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 conclP₂ hcP₂).1
  have hlen₁_le : len₁ ≤ nP₁ := le_iff_lt_succ.mpr hlen₁
  have hlen₂_le : len₂ ≤ nP₂ := le_iff_lt_succ.mpr hlen₂
  have hlen₁_pos : 0 < len₁ := by
    rcases eq_zero_or_pos len₁ with rfl | hpos
    · rw [add_zero] at hend₁; exact (ne_of_lt hp₁_root.1 hend₁).elim
    · exact hpos
  obtain ⟨len₁', rfl⟩ := eq_succ_of_pos hlen₁_pos
  have hP32₁ : dagP32 c₁ d₁ offPow₁ (len₁' + 1) = 32 * Exp.exp (5 * len₁') := by
    rw [dagP32_eq_exp hv₁ (len₁' + 1) hlen₁_le, mul_add, mul_one, exp_add,
      mul_comm (Exp.exp (5 * len₁')), exp_five_eq_32]
  have hcode_eq :
      dagP c₁ d₁ offP₁ conclP₁ 0 + 32 * dagH c₁ d₁ offH₁ (conclP₁ + 1) =
        14 + 32 * (base32DualV x + base32PowV x * y +
          Exp.exp (5 * len₁') * dagH c₁ d₁ offH₁ (dagP c₁ d₁ offP₁ conclP₁ 1)) := by
    rw [← hh₁_root.1, hhor₁, hP32₁, codeImpV]; ring
  obtain ⟨htok₁, hH₁_next⟩ :=
    euclidean_eq_of_add_mul (parseRecOkV_tok_lt_32 hp₁_root) (by norm_num) hcode_eq
  -- Unpack `ParseRecOkV` at `conclP₁` with `isForm = 1` and `tok = 14`
  have hroot_struct :
      conclP₁ + 1 < nP₁ ∧
      dagP c₁ d₁ offP₁ (conclP₁ + 1) 3 = 1 ∧
      dagP c₁ d₁ offP₁ (conclP₁ + 1) 1 < nP₁ ∧
      dagP c₁ d₁ offP₁ (dagP c₁ d₁ offP₁ (conclP₁ + 1) 1) 3 = 1 ∧
      dagP c₁ d₁ offP₁ conclP₁ 1 = dagP c₁ d₁ offP₁ (dagP c₁ d₁ offP₁ (conclP₁ + 1) 1) 1 ∧
      dagF c₁ d₁ offF₁ (dagP c₁ d₁ offP₁ conclP₁ 2) 0 = 7 ∧
      dagF c₁ d₁ offF₁ (dagP c₁ d₁ offP₁ conclP₁ 2) 2 =
        dagP c₁ d₁ offP₁ (dagP c₁ d₁ offP₁ (conclP₁ + 1) 1) 2 := by
    rcases hp₁_root.2.2 with ⟨his0, _⟩ | ⟨_, _, hcases⟩
    · rw [hpf₁] at his0; exact absurd his0 (by norm_num)
    · rw [htok₁] at hcases
      rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ |
          ⟨_, hc1, h1f, heL, hRf, heR, htag, _, ha2⟩ | ⟨h | h, _⟩
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · refine ⟨hc1, h1f, heL, hRf, heR, ?_, ha2⟩
        have h7 : dagF c₁ d₁ offF₁ (dagP c₁ d₁ offP₁ conclP₁ 2) 0 + 7 = 7 + 7 := by
          rw [htag]; norm_num
        exact add_right_cancel h7
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
  obtain ⟨hc1_lt, h1f, heL_lt, hRf, heR_eq, hroot_tag, hroot_a2⟩ := hroot_struct
  set eL := dagP c₁ d₁ offP₁ (conclP₁ + 1) 1
  set e₁ := dagP c₁ d₁ offP₁ conclP₁ 1
  have hp₁_L := (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (conclP₁ + 1) hc1_lt).1
  have hp₁_R := (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 eL heL_lt).1
  have hR_node_lt : dagP c₁ d₁ offP₁ eL 2 < nF₁ := by
    rcases hp₁_R.2.2 with ⟨his0, _⟩ | ⟨_, hlt, _⟩
    · rw [hRf] at his0; exact absurd his0 (by norm_num)
    · exact hlt
  -- Right child formula has `bv = 0` because `lastIdx₁`'s formula has `bv = 0` and `tag = 7`
  have hR_bv0 : dagF c₁ d₁ offF₁ (dagP c₁ d₁ offP₁ eL 2) 3 = 0 := by
    have hstep₁ := hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 lastIdx₁ hlast₁
    have hfm_lt : dagP c₁ d₁ offP₁ conclP₁ 2 < nF₁ := by rw [hpn₁]; exact hstep₁.1
    have hfm_bv0 : dagF c₁ d₁ offF₁ (dagP c₁ d₁ offP₁ conclP₁ 2) 3 = 0 := by
      rw [hpn₁]; exact hstep₁.2.1
    have hfs := (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hfm_lt).1
    rcases hfs.2.2 with ⟨ht | ht, _⟩ | ⟨ht | ht | ht | ht, _⟩ |
        ⟨_, _, _, _, hbv2, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
    all_goals first
    | (rw [hroot_tag] at ht; exact absurd ht (by norm_num))
    | (rw [← hroot_a2, hbv2, hfm_bv0])
  -- Define segment lengths `lenL` and `lenR`
  set lenL := eL - (conclP₁ + 1)
  have heL_eq : (conclP₁ + 1) + lenL = eL := add_tsub_self_of_le (le_of_lt hp₁_L.1)
  have hlenL_le : lenL ≤ nP₁ := le_trans (sub_le_self _ _) (le_of_lt heL_lt)
  set lenR := e₁ - eL
  have heR_lt : eL < e₁ := by rw [heR_eq]; exact hp₁_R.1
  have heR_le : e₁ ≤ nP₁ := hp₁_root.2.1
  have he₁_eq : eL + lenR = e₁ := add_tsub_self_of_le (le_of_lt heR_lt)
  have hlenR_le : lenR ≤ nP₁ := le_trans (sub_le_self _ _) heR_le
  have hlen₁'_eq : len₁' = lenL + lenR := by
    have h1 : (conclP₁ + 1) + len₁' = (conclP₁ + 1) + (lenL + lenR) := calc
      (conclP₁ + 1) + len₁' = conclP₁ + (len₁' + 1) := by ring
      _ = e₁ := hend₁
      _ = eL + lenR := he₁_eq.symm
      _ = ((conclP₁ + 1) + lenL) + lenR := by rw [← heL_eq]
      _ = (conclP₁ + 1) + (lenL + lenR) := by ring
    exact add_left_cancel h1
  -- Apply `horner_seg_props` to Proof 1's left and right segments
  obtain ⟨codeL, hcodeL_lt, hHL, _, _, _, hdigL, _⟩ :=
    horner_seg_props hv₁ lenL hlenL_le (conclP₁ + 1) (le_of_lt hc1_lt)
      (by rw [heL_eq]; exact le_of_lt heL_lt)
  rw [heL_eq] at hHL
  obtain ⟨codeR, _, hHR, _, _, _, _, _⟩ :=
    horner_seg_props hv₁ lenR hlenR_le eL (le_of_lt heL_lt) (by rw [he₁_eq]; exact heR_le)
  rw [he₁_eq] at hHR
  -- Combine `hHL` and `hHR` and cancel the `H₁[e₁]` tail
  have hcomb : codeL + Exp.exp (5 * lenL) * codeR = base32DualV x + base32PowV x * y := by
    have h1 : codeL + Exp.exp (5 * lenL) * codeR + Exp.exp (5 * len₁') * dagH c₁ d₁ offH₁ e₁ =
        base32DualV x + base32PowV x * y + Exp.exp (5 * len₁') * dagH c₁ d₁ offH₁ e₁ := by
      calc codeL + Exp.exp (5 * lenL) * codeR + Exp.exp (5 * len₁') * dagH c₁ d₁ offH₁ e₁
          = codeL + Exp.exp (5 * lenL) * (codeR + Exp.exp (5 * lenR) * dagH c₁ d₁ offH₁ e₁) := by
              rw [hlen₁'_eq, mul_add, exp_add]; ring
        _ = codeL + Exp.exp (5 * lenL) * dagH c₁ d₁ offH₁ eL := by rw [← hHR]
        _ = dagH c₁ d₁ offH₁ (conclP₁ + 1) := hHL.symm
        _ = base32DualV x + base32PowV x * y + Exp.exp (5 * len₁') * dagH c₁ d₁ offH₁ e₁ := hH₁_next
    exact add_right_cancel h1
  -- Apply `horner_seg_props` to Proof 2's conclusion segment `[conclP₂, e₂)`
  set e₂ := dagP c₂ d₂ offP₂ conclP₂ 1
  obtain ⟨code₂, _, hH₂, hD₂, hPow₂, hDualLt₂, _, hddig₂⟩ :=
    horner_seg_props hv₂ len₂ hlen₂_le conclP₂ (le_of_lt hcP₂) (by rw [hend₂]; exact hp₂_root.2.1)
  rw [hend₂] at hH₂ hD₂
  have hcode₂_eq_x : code₂ = x := by
    have h1 : code₂ + Exp.exp (5 * len₂) * dagH c₂ d₂ offH₂ e₂ =
        x + Exp.exp (5 * len₂) * dagH c₂ d₂ offH₂ e₂ := by
      rw [← hH₂, hhor₂, dagP32_eq_exp hv₂ len₂ hlen₂_le]
    exact add_right_cancel h1
  rw [hcode₂_eq_x] at hD₂ hPow₂ hDualLt₂ hddig₂
  rw [hPow₂] at hcomb
  -- Deduce pointwise token agreement `tok₁[conclP₁ + 1 + k] = flipTokV (tok₂[conclP₂ + k])`
  have hagree : ∀ k < lenL, conclP₂ + k < e₂ →
      dagP c₁ d₁ offP₁ ((conclP₁ + 1) + k) 0 = flipTokV (dagP c₂ d₂ offP₂ (conclP₂ + k) 0) := by
    intro k hkL hk2
    have hk₂ : k < len₂ := by
      apply lt_of_add_lt_add_left (a := conclP₂); rw [hend₂]; exact hk2
    calc dagP c₁ d₁ offP₁ ((conclP₁ + 1) + k) 0
        = (codeL / Exp.exp (5 * k)) % 32 := (hdigL k hkL).symm
      _ = ((codeL + Exp.exp (5 * lenL) * codeR) / Exp.exp (5 * k)) % 32 :=
            (horner_digit_of_add_mul hkL).symm
      _ = ((base32DualV x + Exp.exp (5 * len₂) * y) / Exp.exp (5 * k)) % 32 := by rw [hcomb]
      _ = (base32DualV x / Exp.exp (5 * k)) % 32 := horner_digit_of_add_mul hk₂
      _ = flipTokV (dagP c₂ d₂ offP₂ (conclP₂ + k) 0) := hddig₂ k hk₂
  -- Apply Polish parse prefix-freeness to obtain `len₂ = lenL`
  have he₂_eq : e₂ = conclP₂ + lenL :=
    parse_prefix_free
      (fun j hj => (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1)
      (fun j hj => (hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1)
      lenL (conclP₁ + 1) hc1_lt conclP₂ hcP₂ heL_eq.symm (h1f.trans hpf₂.symm) hagree
  have hlen_eq : len₂ = lenL := add_left_cancel (hend₂.trans he₂_eq)
  subst hlen_eq
  -- Deduce `codeL = base32DualV x` and `codeR = y` by Euclidean division uniqueness
  obtain ⟨hcodeL_eq, hcodeR_eq⟩ := euclidean_eq_of_add_mul hcodeL_lt hDualLt₂ hcomb
  refine ⟨hc1_lt, heL_lt, htok₁, hRf, hR_node_lt, hR_bv0, lenL, hlenL_le, lenR, hlenR_le,
    heL_eq, he₂_eq.symm, by rw [← heR_eq]; exact he₁_eq, ?_, hD₂, ?_⟩
  · rw [← hcodeL_eq]; exact hHL
  · rw [← heR_eq, ← hcodeR_eq]; exact hHR

/-! ##### Concatenated Segment Relations & CRT Packing (`concat_witness_exists`) -/

private def segTRel (c₁ d₁ c₂ d₂ nT₁ r y : V) : Prop :=
  let i := r / 5; let f := r % 5
  (i < nT₁ ∧ y = dagT c₁ d₁ i f) ∨
  (nT₁ ≤ i ∧
    let i' := i - nT₁; let tag := dagT c₂ d₂ i' 0
    (((tag = 4 ∨ tag = 5) ∧ (f = 1 ∨ f = 2) ∧ y = nT₁ + dagT c₂ d₂ i' f) ∨
     ((f = 0 ∨ f = 3 ∨ f = 4 ∨ (tag ≠ 4 ∧ tag ≠ 5)) ∧ y = dagT c₂ d₂ i' f)))

private lemma segTRel_def (c₁ d₁ c₂ d₂ nT₁ : V) :
    𝚺ᴬ₁-Relation (segTRel c₁ d₁ c₂ d₂ nT₁) := by
  unfold segTRel; dsimp only [dagT]; definability

private def segCRel (c₁ d₁ c₂ d₂ nT₁ nT₂ k y : V) : Prop :=
  (k ≤ nT₁ ∧ y = dagC c₁ d₁ nT₁ k) ∨
  (nT₁ < k ∧ y = dagC c₁ d₁ nT₁ nT₁ + dagC c₂ d₂ nT₂ (k - nT₁))

private lemma segCRel_def (c₁ d₁ c₂ d₂ nT₁ nT₂ : V) :
    𝚺ᴬ₁-Relation (segCRel c₁ d₁ c₂ d₂ nT₁ nT₂) := by
  unfold segCRel; dsimp only [dagC]; definability

private def segFRel (c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ r y : V) : Prop :=
  let i := r / 7; let f := r % 7
  (i < nF₁ ∧ y = dagF c₁ d₁ offF₁ i f) ∨
  (nF₁ ≤ i ∧
    let i' := i - nF₁; let tag := dagF c₂ d₂ offF₂ i' 0
    let v := dagF c₂ d₂ offF₂ i' f
    ((f = 0 ∨ f = 3 ∨ f = 5 ∨ f = 6) ∧ y = v) ∨
    (f = 4 ∧ y = nF₁ + v) ∨
    (f = 1 ∧
      (((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) ∧ y = nT₁ + v) ∨
       ((tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9) ∧ y = nF₁ + v) ∨
       ((tag = 0 ∨ tag = 1 ∨ 9 < tag) ∧ y = v))) ∨
    (f = 2 ∧
      (((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) ∧ y = nT₁ + v) ∨
       ((tag = 6 ∨ tag = 7) ∧ y = nF₁ + v) ∨
       ((tag = 0 ∨ tag = 1 ∨ tag = 8 ∨ tag = 9 ∨ 9 < tag) ∧ y = v))))

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private def DefFn1 (f : V → V) : Prop :=
  𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → V => f (v 0))

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma rel_comp_l {Q : V → V → Prop} (hQ : 𝚺ᴬ₁-Relation Q)
    {f : V → V} (hf : DefFn1 f) :
    𝚺ᴬ₁-Relation (fun r y : V => Q (f r) y) :=
  hQ.comp hf (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → V => v 1))

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma rel_or {P Q : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P) (hQ : 𝚺ᴬ₁-Relation Q) :
    𝚺ᴬ₁-Relation (fun r y : V => P r y ∨ Q r y) :=
  .of_iff (hP.or hQ) (fun _ => Iff.rfl)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma rel_and {P Q : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P) (hQ : 𝚺ᴬ₁-Relation Q) :
    𝚺ᴬ₁-Relation (fun r y : V => P r y ∧ Q r y) :=
  .of_iff (hP.and hQ) (fun _ => Iff.rfl)

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma def_eq_c (k : V) : 𝚺ᴬ₁-Relation (fun t (_ : V) => t = k) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma def_ne_c (k : V) : 𝚺ᴬ₁-Relation (fun t (_ : V) => t ≠ k) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma def_gt_c (k : V) : 𝚺ᴬ₁-Relation (fun t (_ : V) => k < t) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma def_y_eq_c (k : V) : 𝚺ᴬ₁-Relation (fun (_ : V) y => y = k) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma def_y_eq_fn {f : V → V} (hf : DefFn1 f) :
    𝚺ᴬ₁-Relation (fun r y : V => y = f r) :=
  rel_comp_l (by definability : 𝚺ᴬ₁-Relation (fun x y : V => y = x)) hf

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma def_y_eq_add_fn (sh : V) {f : V → V} (hf : DefFn1 f) :
    𝚺ᴬ₁-Relation (fun r y : V => y = sh + f r) :=
  rel_comp_l (by definability : 𝚺ᴬ₁-Relation (fun x y : V => y = sh + x)) hf

private lemma def_div_lt (m n : V) : 𝚺ᴬ₁-Relation (fun r (_ : V) => r / m < n) := by definability
private lemma def_div_ge (m n : V) : 𝚺ᴬ₁-Relation (fun r (_ : V) => n ≤ r / m) := by definability
private lemma def_div_eq (m n : V) : 𝚺ᴬ₁-Relation (fun r (_ : V) => r / m = n) := by definability
private lemma def_mod_fn (m : V) : DefFn1 (fun r : V => r % m) := by
  unfold DefFn1; definability

private lemma def_beta_grid0 (c d off m : V) :
    DefFn1 (fun r : V => beta c d (off + m * (r / m) + r % m)) := by
  unfold DefFn1; definability

private lemma def_beta_grid (c d off m n : V) :
    DefFn1 (fun r : V => beta c d (off + m * (r / m - n) + r % m)) := by
  unfold DefFn1; definability

private lemma def_beta_col (c d off m n col : V) :
    DefFn1 (fun r : V => beta c d (off + m * (r / m - n) + col)) := by
  unfold DefFn1; definability

private lemma def_y_eq_grid0 (c d off m : V) :
    𝚺ᴬ₁-Relation (fun r y : V => y = beta c d (off + m * (r / m) + r % m)) :=
  def_y_eq_fn (def_beta_grid0 c d off m)

private lemma def_y_eq_grid (c d off m n : V) :
    𝚺ᴬ₁-Relation (fun r y : V => y = beta c d (off + m * (r / m - n) + r % m)) :=
  def_y_eq_fn (def_beta_grid c d off m n)

private lemma def_y_eq_add_grid (sh c d off m n : V) :
    𝚺ᴬ₁-Relation (fun r y : V => y = sh + beta c d (off + m * (r / m - n) + r % m)) :=
  def_y_eq_add_fn sh (def_beta_grid c d off m n)

private lemma def_rw_ts (c d offR nR : V) :
    DefFn1 (fun r : V => dagT c d (dagR c d offR (r / 8 - nR) 4) 0) := by
  unfold DefFn1; dsimp only [dagT, dagR]; definability

private lemma def_rw_fs (c d offF offR nR : V) :
    DefFn1 (fun r : V => dagF c d offF (dagR c d offR (r / 8 - nR) 4) 0) := by
  unfold DefFn1; dsimp only [dagF, dagR]; definability

private lemma segFRel_def (c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ : V) :
    𝚺ᴬ₁-Relation (segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂) := by
  let eqC (k : V) := def_eq_c k
  let gtC (k : V) := def_gt_c k
  have htag := def_beta_col c₂ d₂ offF₂ 7 nF₁ 0
  have hL := (def_div_lt 7 nF₁).and (def_y_eq_grid0 c₁ d₁ offF₁ 7)
  have hge := def_div_ge 7 nF₁
  have hv0 := def_y_eq_grid c₂ d₂ offF₂ 7 nF₁
  have hvT := def_y_eq_add_grid nT₁ c₂ d₂ offF₂ 7 nF₁
  have hvF := def_y_eq_add_grid nF₁ c₂ d₂ offF₂ 7 nF₁
  have hmod := def_mod_fn (7 : V)
  have hf0356 := rel_comp_l (rel_or (eqC 0) (rel_or (eqC 3) (rel_or (eqC 5) (eqC 6)))) hmod
  have hf4 := rel_comp_l (eqC 4) hmod
  have hf1 := rel_comp_l (eqC 1) hmod
  have hf2 := rel_comp_l (eqC 2) hmod
  have ht25 := rel_comp_l (rel_or (eqC 2) (rel_or (eqC 3) (rel_or (eqC 4) (eqC 5)))) htag
  have ht69 := rel_comp_l (rel_or (eqC 6) (rel_or (eqC 7) (rel_or (eqC 8) (eqC 9)))) htag
  have ht01g := rel_comp_l (rel_or (eqC 0) (rel_or (eqC 1) (gtC 9))) htag
  have ht67 := rel_comp_l (rel_or (eqC 6) (eqC 7)) htag
  have ht0189 := rel_comp_l (rel_or (eqC 0) (rel_or (eqC 1) (rel_or (eqC 8) (rel_or (eqC 9) (gtC 9))))) htag
  have hR := hge.and ((hf0356.and hv0).or ((hf4.and hvF).or
    ((hf1.and ((ht25.and hvT).or ((ht69.and hvF).or (ht01g.and hv0)))).or
     (hf2.and ((ht25.and hvT).or ((ht67.and hvF).or (ht0189.and hv0)))))))
  exact .of_iff (hL.or hR) (fun _ => Iff.rfl)

private def segRRel (c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ r y : V) : Prop :=
  let e := r / 8; let f := r % 8
  (e < nR₁ ∧ y = dagR c₁ d₁ offR₁ e f) ∨
  (nR₁ ≤ e ∧
    let e' := e - nR₁
    let isF := dagR c₂ d₂ offR₂ e' 0
    let kd := dagR c₂ d₂ offR₂ e' 1
    let src := dagR c₂ d₂ offR₂ e' 4
    let v := dagR c₂ d₂ offR₂ e' f
    ((f = 0 ∨ f = 1 ∨ f = 3) ∧ y = v) ∨
    (f = 2 ∧ ((kd = 0 ∧ y = nT₁ + v) ∨ (kd ≠ 0 ∧ y = v))) ∨
    ((f = 4 ∨ f = 5) ∧ ((isF = 0 ∧ y = nT₁ + v) ∨ (isF ≠ 0 ∧ y = nF₁ + v))) ∨
    (f = 6 ∧
      let ts := dagT c₂ d₂ src 0
      let fs := dagF c₂ d₂ offF₂ src 0
      (((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨ (isF ≠ 0 ∧ fs ≠ 0 ∧ fs ≠ 1)) ∧ y = nR₁ + v) ∨
      (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨ (isF ≠ 0 ∧ (fs = 0 ∨ fs = 1))) ∧ y = v)) ∨
    (f = 7 ∧
      let ts := dagT c₂ d₂ src 0
      let fs := dagF c₂ d₂ offF₂ src 0
      (((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨
        (isF ≠ 0 ∧ (fs = 2 ∨ fs = 3 ∨ fs = 4 ∨ fs = 5 ∨ fs = 6 ∨ fs = 7))) ∧ y = nR₁ + v) ∨
      (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨
        (isF ≠ 0 ∧ fs ≠ 2 ∧ fs ≠ 3 ∧ fs ≠ 4 ∧ fs ≠ 5 ∧ fs ≠ 6 ∧ fs ≠ 7)) ∧ y = v)))

private lemma segRRel_def (c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ : V) :
    𝚺ᴬ₁-Relation (segRRel c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂) := by
  let eqC (k : V) := def_eq_c k
  let neC (k : V) := def_ne_c k
  have hisF := def_beta_col c₂ d₂ offR₂ 8 nR₁ 0
  have hkd := def_beta_col c₂ d₂ offR₂ 8 nR₁ 1
  have hts := def_rw_ts c₂ d₂ offR₂ nR₁
  have hfs := def_rw_fs c₂ d₂ offF₂ offR₂ nR₁
  have hL := (def_div_lt 8 nR₁).and (def_y_eq_grid0 c₁ d₁ offR₁ 8)
  have hge := def_div_ge 8 nR₁
  have hv0 := def_y_eq_grid c₂ d₂ offR₂ 8 nR₁
  have hvT := def_y_eq_add_grid nT₁ c₂ d₂ offR₂ 8 nR₁
  have hvF := def_y_eq_add_grid nF₁ c₂ d₂ offR₂ 8 nR₁
  have hvR := def_y_eq_add_grid nR₁ c₂ d₂ offR₂ 8 nR₁
  have hmod := def_mod_fn (8 : V)
  have hf013 := rel_comp_l (rel_or (eqC 0) (rel_or (eqC 1) (eqC 3))) hmod
  have hf2 := rel_comp_l (eqC 2) hmod
  have hf45 := rel_comp_l (rel_or (eqC 4) (eqC 5)) hmod
  have hf6 := rel_comp_l (eqC 6) hmod
  have hf7 := rel_comp_l (eqC 7) hmod
  have hk0 := rel_comp_l (eqC 0) hkd
  have hkn := rel_comp_l (neC 0) hkd
  have hi0 := rel_comp_l (eqC 0) hisF
  have hin := rel_comp_l (neC 0) hisF
  have ht45 := rel_comp_l (rel_or (eqC 4) (eqC 5)) hts
  have htn45 := rel_comp_l (rel_and (neC 4) (neC 5)) hts
  have hfs01 := rel_comp_l (rel_or (eqC 0) (eqC 1)) hfs
  have hfsn01 := rel_comp_l (rel_and (neC 0) (neC 1)) hfs
  have hfs27 := rel_comp_l (rel_or (eqC 2) (rel_or (eqC 3) (rel_or (eqC 4) (rel_or (eqC 5) (rel_or (eqC 6) (eqC 7)))))) hfs
  have hfsn27 := rel_comp_l (rel_and (neC 2) (rel_and (neC 3) (rel_and (neC 4) (rel_and (neC 5) (rel_and (neC 6) (neC 7)))))) hfs
  have hR := hge.and ((hf013.and hv0).or
    ((hf2.and ((hk0.and hvT).or (hkn.and hv0))).or
    ((hf45.and ((hi0.and hvT).or (hin.and hvF))).or
    ((hf6.and ((((hi0.and ht45).or (hin.and hfsn01)).and hvR).or
               (((hi0.and htn45).or (hin.and hfs01)).and hv0))).or
     (hf7.and ((((hi0.and ht45).or (hin.and hfs27)).and hvR).or
               (((hi0.and htn45).or (hin.and hfsn27)).and hv0)))))))
  exact .of_iff (hL.or hR) (fun _ => Iff.rfl)

private def segSRel (c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
    newForm lastS₁ lastS₂ conclP₁ conclP₂ r y : V) : Prop :=
  let i := r / 6; let f := r % 6
  (i < nS₁ ∧ y = dagS c₁ d₁ offS₁ i f) ∨
  (nS₁ ≤ i ∧ i < nS₁ + nS₂ ∧
    let i' := i - nS₁; let ru := dagS c₂ d₂ offS₂ i' 1; let v := dagS c₂ d₂ offS₂ i' f
    (f = 0 ∧ y = nF₁ + v) ∨
    (f = 1 ∧ y = v) ∨
    (f = 2 ∧
      (((ru = 4 ∨ ru = 6 ∨ ru = 8) ∧ y = nR₁ + v) ∨
       ((ru = 9 ∨ ru = 10 ∨ ru = 11) ∧ y = nS₁ + v) ∨
       ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 5 ∨ ru = 7 ∨ 11 < ru) ∧ y = v))) ∨
    (f = 3 ∧
      ((ru = 7 ∧ y = nP₁ + v) ∨
       ((ru = 8 ∨ ru = 10) ∧ y = nR₁ + v) ∨
       ((ru = 9 ∨ ru = 11) ∧ y = nS₁ + v) ∨
       ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5 ∨ ru = 6 ∨ 11 < ru) ∧ y = v))) ∨
    ((f = 4 ∨ f = 5) ∧ ((ru = 11 ∧ y = nP₁ + v) ∨ (ru ≠ 11 ∧ y = v)))) ∨
  (i = nS₁ + nS₂ ∧
    ((f = 0 ∧ y = newForm) ∨ (f = 1 ∧ y = 11) ∨ (f = 2 ∧ y = lastS₁) ∨
     (f = 3 ∧ y = nS₁ + lastS₂) ∨ (f = 4 ∧ y = conclP₁) ∨ (f = 5 ∧ y = nP₁ + conclP₂)))

private lemma segSRel_def (c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
    newForm lastS₁ lastS₂ conclP₁ conclP₂ : V) :
    𝚺ᴬ₁-Relation (segSRel c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
      newForm lastS₁ lastS₂ conclP₁ conclP₂) := by
  let eqC (k : V) := def_eq_c k
  let neC (k : V) := def_ne_c k
  let gtC (k : V) := def_gt_c k
  have hru := def_beta_col c₂ d₂ offS₂ 6 nS₁ 1
  have hL := (def_div_lt 6 nS₁).and (def_y_eq_grid0 c₁ d₁ offS₁ 6)
  have hge := def_div_ge 6 nS₁
  have hlt := def_div_lt 6 (nS₁ + nS₂)
  have hv0 := def_y_eq_grid c₂ d₂ offS₂ 6 nS₁
  have hvF := def_y_eq_add_grid nF₁ c₂ d₂ offS₂ 6 nS₁
  have hvR := def_y_eq_add_grid nR₁ c₂ d₂ offS₂ 6 nS₁
  have hvS := def_y_eq_add_grid nS₁ c₂ d₂ offS₂ 6 nS₁
  have hvP := def_y_eq_add_grid nP₁ c₂ d₂ offS₂ 6 nS₁
  have hmod := def_mod_fn (6 : V)
  have hf0 := rel_comp_l (eqC 0) hmod
  have hf1 := rel_comp_l (eqC 1) hmod
  have hf2 := rel_comp_l (eqC 2) hmod
  have hf3 := rel_comp_l (eqC 3) hmod
  have hf4 := rel_comp_l (eqC 4) hmod
  have hf5 := rel_comp_l (eqC 5) hmod
  have hf45 := rel_comp_l (rel_or (eqC 4) (eqC 5)) hmod
  have h468 := rel_comp_l (rel_or (eqC 4) (rel_or (eqC 6) (eqC 8))) hru
  have h91011 := rel_comp_l (rel_or (eqC 9) (rel_or (eqC 10) (eqC 11))) hru
  have ha10 := rel_comp_l (rel_or (eqC 0) (rel_or (eqC 1) (rel_or (eqC 2) (rel_or (eqC 3) (rel_or (eqC 5) (rel_or (eqC 7) (gtC 11))))))) hru
  have h7 := rel_comp_l (eqC 7) hru
  have h810 := rel_comp_l (rel_or (eqC 8) (eqC 10)) hru
  have h911 := rel_comp_l (rel_or (eqC 9) (eqC 11)) hru
  have ha20 := rel_comp_l (rel_or (eqC 0) (rel_or (eqC 1) (rel_or (eqC 2) (rel_or (eqC 3) (rel_or (eqC 4) (rel_or (eqC 5) (rel_or (eqC 6) (gtC 11)))))))) hru
  have h11 := rel_comp_l (eqC 11) hru
  have hn11 := rel_comp_l (neC 11) hru
  have hR := hge.and (hlt.and
    ((hf0.and hvF).or ((hf1.and hv0).or
    ((hf2.and ((h468.and hvR).or ((h91011.and hvS).or (ha10.and hv0)))).or
    ((hf3.and ((h7.and hvP).or ((h810.and hvR).or ((h911.and hvS).or (ha20.and hv0))))).or
     (hf45.and ((h11.and hvP).or (hn11.and hv0))))))))
  have hLast := (def_div_eq 6 (nS₁ + nS₂)).and
    ((hf0.and (def_y_eq_c newForm)).or ((hf1.and (def_y_eq_c (11 : V))).or
    ((hf2.and (def_y_eq_c lastS₁)).or ((hf3.and (def_y_eq_c (nS₁ + lastS₂))).or
    ((hf4.and (def_y_eq_c conclP₁)).or (hf5.and (def_y_eq_c (nP₁ + conclP₂))))))))
  exact .of_iff (hL.or (hR.or hLast)) (fun _ => Iff.rfl)

private def segPRel (c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ r y : V) : Prop :=
  let j := r / 4; let f := r % 4
  (j < nP₁ ∧ y = dagP c₁ d₁ offP₁ j f) ∨
  (nP₁ ≤ j ∧
    let j' := j - nP₁; let isF := dagP c₂ d₂ offP₂ j' 3; let v := dagP c₂ d₂ offP₂ j' f
    ((f = 0 ∨ f = 3) ∧ y = v) ∨
    (f = 1 ∧ y = nP₁ + v) ∨
    (f = 2 ∧ ((isF = 0 ∧ y = nT₁ + v) ∨ (isF ≠ 0 ∧ y = nF₁ + v))))

private lemma segPRel_def (c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ : V) :
    𝚺ᴬ₁-Relation (segPRel c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂) := by
  unfold segPRel; dsimp only [dagP]; definability

private def segHRel (c₁ d₁ c₂ d₂ nP₁ offH₁ offH₂ j y : V) : Prop :=
  (j < nP₁ ∧ y = dagH c₁ d₁ offH₁ j + Exp.exp (5 * (nP₁ - j)) * dagH c₂ d₂ offH₂ 0) ∨
  (nP₁ ≤ j ∧ y = dagH c₂ d₂ offH₂ (j - nP₁))

private lemma segHRel_def (c₁ d₁ c₂ d₂ nP₁ offH₁ offH₂ : V) :
    𝚺ᴬ₁-Relation (segHRel c₁ d₁ c₂ d₂ nP₁ offH₁ offH₂) := by
  unfold segHRel; dsimp only [dagH]; definability

private def segDRel (c₁ d₁ c₂ d₂ nP₁ offD₁ offD₂ j y : V) : Prop :=
  (j < nP₁ ∧ y = dagDH c₁ d₁ offD₁ j + Exp.exp (5 * (nP₁ - j)) * dagDH c₂ d₂ offD₂ 0) ∨
  (nP₁ ≤ j ∧ y = dagDH c₂ d₂ offD₂ (j - nP₁))

private lemma segDRel_def (c₁ d₁ c₂ d₂ nP₁ offD₁ offD₂ : V) :
    𝚺ᴬ₁-Relation (segDRel c₁ d₁ c₂ d₂ nP₁ offD₁ offD₂) := by
  unfold segDRel; dsimp only [dagDH]; definability

private def segPowRel (k y : V) : Prop := y = Exp.exp (5 * k)

private lemma segPowRel_def : 𝚺ᴬ₁-Relation (segPowRel : V → V → Prop) := by
  unfold segPowRel; definability

private lemma shift_band_def {P : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P) (lo hi : V) :
    𝚺ᴬ₁-Relation (fun idx y : V => lo ≤ idx ∧ idx < hi ∧ P (idx - lo) y) := by
  have h1 : 𝚺ᴬ₁-Relation (fun idx _ : V => lo ≤ idx ∧ idx < hi) := by definability
  have h2 : 𝚺ᴬ₁-Relation (fun idx y : V => P (idx - lo) y) :=
    hP.comp (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → V => v 0 - lo))
      (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → V => v 1))
  exact .of_iff (h1.and h2) (fun _ => and_assoc.symm)

private lemma shift_tail_def {P : V → V → Prop} (hP : 𝚺ᴬ₁-Relation P) (lo : V) :
    𝚺ᴬ₁-Relation (fun idx y : V => lo ≤ idx ∧ P (idx - lo) y) := by
  have h1 : 𝚺ᴬ₁-Relation (fun idx _ : V => lo ≤ idx) := by definability
  have h2 : 𝚺ᴬ₁-Relation (fun idx y : V => P (idx - lo) y) :=
    hP.comp (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → V => v 0 - lo))
      (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → V => v 1))
  exact .of_iff (h1.and h2) (fun _ => Iff.rfl)

/-- Pack the concatenated Gödel-`β` array of two valid DAG proofs plus one final `ParseMP` step
via `sigmaOne_skolem_seq` and `crt_beta_exists`. -/
private lemma concat_witness_exists {restrict : Bool}
    {c₁ d₁ a x₁ nT₁ nF₁ nR₁ nS₁ nP₁ conclP₁ c₂ d₂ b x₂ nT₂ nF₂ nR₂ nS₂ nP₂ conclP₂
      newForm lastS₁ lastS₂ : V}
    (hv₁ : ValidDAGVAt restrict c₁ d₁ a x₁ nT₁ nF₁ nR₁ nS₁ nP₁ conclP₁)
    (hv₂ : ValidDAGVAt restrict c₂ d₂ b x₂ nT₂ nF₂ nR₂ nS₂ nP₂ conclP₂)
    (hnew : newForm < nF₁) (hlast₁ : lastS₁ < nS₁) (hlast₂ : lastS₂ < nS₂) :
    let nT := nT₁ + nT₂; let nF := nF₁ + nF₂; let nR := nR₁ + nR₂
    let nS := nS₁ + nS₂ + 1; let nP := nP₁ + nP₂
    let offF := dagOffF nT; let offR := dagOffR nT nF; let offS := dagOffS nT nF nR
    let offP := dagOffP nT nF nR nS; let offH := dagOffH nT nF nR nS nP
    let offD := dagOffD nT nF nR nS nP; let offPow := dagOffPow nT nF nR nS nP
    let offF₁ := dagOffF nT₁; let offR₁ := dagOffR nT₁ nF₁; let offS₁ := dagOffS nT₁ nF₁ nR₁
    let offP₁ := dagOffP nT₁ nF₁ nR₁ nS₁; let offH₁ := dagOffH nT₁ nF₁ nR₁ nS₁ nP₁
    let offD₁ := dagOffD nT₁ nF₁ nR₁ nS₁ nP₁
    let offF₂ := dagOffF nT₂; let offR₂ := dagOffR nT₂ nF₂; let offS₂ := dagOffS nT₂ nF₂ nR₂
    let offP₂ := dagOffP nT₂ nF₂ nR₂ nS₂; let offH₂ := dagOffH nT₂ nF₂ nR₂ nS₂ nP₂
    let offD₂ := dagOffD nT₂ nF₂ nR₂ nS₂ nP₂
    ∃ c d : V,
      (∀ i < nT₁, ∀ f < 5, dagT c d i f = dagT c₁ d₁ i f) ∧
      (∀ i' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + i') + f) (dagT c d (nT₁ + i') f)) ∧
      (∀ k ≤ nT₁, dagC c d nT k = dagC c₁ d₁ nT₁ k) ∧
      (∀ k' ≤ nT₂, dagC c d nT (nT₁ + k') = dagC c₁ d₁ nT₁ nT₁ + dagC c₂ d₂ nT₂ k') ∧
      (∀ i < nF₁, ∀ f < 7, dagF c d offF i f = dagF c₁ d₁ offF₁ i f) ∧
      (∀ i' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + i') + f) (dagF c d offF (nF₁ + i') f)) ∧
      (∀ e < nR₁, ∀ f < 8, dagR c d offR e f = dagR c₁ d₁ offR₁ e f) ∧
      (∀ e' < nR₂, ∀ f < 8, segRRel c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ (8 * (nR₁ + e') + f) (dagR c d offR (nR₁ + e') f)) ∧
      (∀ i < nS₁, ∀ f < 6, dagS c d offS i f = dagS c₁ d₁ offS₁ i f) ∧
      (∀ i' < nS₂, ∀ f < 6, segSRel c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
        newForm lastS₁ lastS₂ conclP₁ conclP₂ (6 * (nS₁ + i') + f) (dagS c d offS (nS₁ + i') f)) ∧
      (dagS c d offS (nS₁ + nS₂) 0 = newForm ∧ dagS c d offS (nS₁ + nS₂) 1 = 11 ∧
       dagS c d offS (nS₁ + nS₂) 2 = lastS₁ ∧ dagS c d offS (nS₁ + nS₂) 3 = nS₁ + lastS₂ ∧
       dagS c d offS (nS₁ + nS₂) 4 = conclP₁ ∧ dagS c d offS (nS₁ + nS₂) 5 = nP₁ + conclP₂) ∧
      (∀ j < nP₁, ∀ f < 4, dagP c d offP j f = dagP c₁ d₁ offP₁ j f) ∧
      (∀ j' < nP₂, ∀ f < 4, segPRel c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ (4 * (nP₁ + j') + f) (dagP c d offP (nP₁ + j') f)) ∧
      (∀ j ≤ nP₁, dagH c d offH j = dagH c₁ d₁ offH₁ j + Exp.exp (5 * (nP₁ - j)) * dagH c₂ d₂ offH₂ 0) ∧
      (∀ j' ≤ nP₂, dagH c d offH (nP₁ + j') = dagH c₂ d₂ offH₂ j') ∧
      (∀ j ≤ nP₁, dagDH c d offD j = dagDH c₁ d₁ offD₁ j + Exp.exp (5 * (nP₁ - j)) * dagDH c₂ d₂ offD₂ 0) ∧
      (∀ j' ≤ nP₂, dagDH c d offD (nP₁ + j') = dagDH c₂ d₂ offD₂ j') ∧
      (∀ k ≤ nP, dagP32 c d offPow k = Exp.exp (5 * k)) := by
  set nT := nT₁ + nT₂; set nF := nF₁ + nF₂; set nR := nR₁ + nR₂
  set nS := nS₁ + nS₂ + 1; set nP := nP₁ + nP₂
  set o1 := 5 * nT
  set o2 := dagOffF nT; set o3 := dagOffR nT nF; set o4 := dagOffS nT nF nR
  set o5 := dagOffP nT nF nR nS; set o6 := dagOffH nT nF nR nS nP
  set o7 := dagOffD nT nF nR nS nP; set o8 := dagOffPow nT nF nR nS nP
  set L := totalLenV nT nF nR nS nP
  set offF₁ := dagOffF nT₁; set offR₁ := dagOffR nT₁ nF₁; set offS₁ := dagOffS nT₁ nF₁ nR₁
  set offP₁ := dagOffP nT₁ nF₁ nR₁ nS₁; set offH₁ := dagOffH nT₁ nF₁ nR₁ nS₁ nP₁
  set offD₁ := dagOffD nT₁ nF₁ nR₁ nS₁ nP₁
  set offF₂ := dagOffF nT₂; set offR₂ := dagOffR nT₂ nF₂; set offS₂ := dagOffS nT₂ nF₂ nR₂
  set offP₂ := dagOffP nT₂ nF₂ nR₂ nS₂; set offH₂ := dagOffH nT₂ nF₂ nR₂ nS₂ nP₂
  set offD₂ := dagOffD nT₂ nF₂ nR₂ nS₂ nP₂
  have hch := dagOff_chain nT nF nR nS nP
  -- Combined `𝚺ᴬ₁` relation over the 9 disjoint bands of `[0, L)`
  let R : V → V → Prop := fun idx y =>
    (idx < o1 ∧ segTRel c₁ d₁ c₂ d₂ nT₁ idx y) ∨
    (o1 ≤ idx ∧ idx < o2 ∧ segCRel c₁ d₁ c₂ d₂ nT₁ nT₂ (idx - o1) y) ∨
    (o2 ≤ idx ∧ idx < o3 ∧ segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (idx - o2) y) ∨
    (o3 ≤ idx ∧ idx < o4 ∧ segRRel c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ (idx - o3) y) ∨
    (o4 ≤ idx ∧ idx < o5 ∧ segSRel c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
      newForm lastS₁ lastS₂ conclP₁ conclP₂ (idx - o4) y) ∨
    (o5 ≤ idx ∧ idx < o6 ∧ segPRel c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ (idx - o5) y) ∨
    (o6 ≤ idx ∧ idx < o7 ∧ segHRel c₁ d₁ c₂ d₂ nP₁ offH₁ offH₂ (idx - o6) y) ∨
    (o7 ≤ idx ∧ idx < o8 ∧ segDRel c₁ d₁ c₂ d₂ nP₁ offD₁ offD₂ (idx - o7) y) ∨
    (o8 ≤ idx ∧ segPowRel (idx - o8) y)
  have hR_def : 𝚺ᴬ₁-Relation R := by
    have h1 : 𝚺ᴬ₁-Relation (fun idx y : V => idx < o1 ∧ segTRel c₁ d₁ c₂ d₂ nT₁ idx y) :=
      .of_iff ((by definability : 𝚺ᴬ₁-Relation (fun idx _ : V => idx < o1)).and
        (segTRel_def c₁ d₁ c₂ d₂ nT₁)) (fun _ => Iff.rfl)
    have h2 := shift_band_def (segCRel_def c₁ d₁ c₂ d₂ nT₁ nT₂) o1 o2
    have h3 := shift_band_def (segFRel_def c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂) o2 o3
    have h4 := shift_band_def (segRRel_def c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂) o3 o4
    have h5 := shift_band_def (segSRel_def c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
      newForm lastS₁ lastS₂ conclP₁ conclP₂) o4 o5
    have h6 := shift_band_def (segPRel_def c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂) o5 o6
    have h7 := shift_band_def (segHRel_def c₁ d₁ c₂ d₂ nP₁ offH₁ offH₂) o6 o7
    have h8 := shift_band_def (segDRel_def c₁ d₁ c₂ d₂ nP₁ offD₁ offD₂) o7 o8
    have h9 := shift_tail_def segPowRel_def o8
    exact .of_iff (h1.or (h2.or (h3.or (h4.or (h5.or (h6.or (h7.or (h8.or h9)))))))) (fun _ => Iff.rfl)
  -- Totality of `R` on `[0, L)`
  have htot : ∀ idx < L, ∃ y, R idx y := by
    intro idx hidx
    by_cases b1 : idx < o1
    · by_cases hi : idx / 5 < nT₁
      · exact ⟨_, Or.inl ⟨b1, Or.inl ⟨hi, rfl⟩⟩⟩
      · have hge : nT₁ ≤ idx / 5 := not_lt.mp hi
        set f := idx % 5
        have hf : f < 5 := mod_lt idx (by norm_num)
        obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
        have hmlt : m < 5 := by exact_mod_cast (hm ▸ hf)
        set tag := dagT c₂ d₂ (idx / 5 - nT₁) 0
        by_cases ht45 : tag = 4 ∨ tag = 5
        · by_cases hf12 : f = 1 ∨ f = 2
          · exact ⟨_, Or.inl ⟨b1, Or.inr ⟨hge, Or.inl ⟨ht45, hf12, rfl⟩⟩⟩⟩
          · refine ⟨_, Or.inl ⟨b1, Or.inr ⟨hge, Or.inr ⟨?_, rfl⟩⟩⟩⟩
            match m, hmlt with
            | 0, _ => left; exact hm
            | 1, _ => rw [Nat.cast_one] at hm; exact (hf12 (Or.inl hm)).elim
            | 2, _ => exact (hf12 (Or.inr hm)).elim
            | 3, _ => right; left; exact hm
            | 4, _ => right; right; left; exact hm
        · exact ⟨_, Or.inl ⟨b1, Or.inr ⟨hge, Or.inr ⟨Or.inr (Or.inr (Or.inr (not_or.mp ht45))), rfl⟩⟩⟩⟩
    · have g1 : o1 ≤ idx := not_lt.mp b1
      by_cases b2 : idx < o2
      · by_cases hk : idx - o1 ≤ nT₁
        · exact ⟨_, Or.inr (Or.inl ⟨g1, b2, Or.inl ⟨hk, rfl⟩⟩)⟩
        · exact ⟨_, Or.inr (Or.inl ⟨g1, b2, Or.inr ⟨not_le.mp hk, rfl⟩⟩)⟩
      · have g2 : o2 ≤ idx := not_lt.mp b2
        by_cases b3 : idx < o3
        · set r := idx - o2
          by_cases hi : r / 7 < nF₁
          · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inl ⟨hi, rfl⟩⟩))⟩
          · have hge : nF₁ ≤ r / 7 := not_lt.mp hi
            have hf : r % 7 < 7 := mod_lt r (by norm_num)
            obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
            have hmlt : m < 7 := by exact_mod_cast (hm ▸ hf)
            set tag := dagF c₂ d₂ offF₂ (r / 7 - nF₁) 0
            match m, hmlt with
            | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inl ⟨Or.inl hm, rfl⟩⟩⟩))⟩
            | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inl ⟨Or.inr (Or.inl hm), rfl⟩⟩⟩))⟩
            | 5, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inl ⟨Or.inr (Or.inr (Or.inl hm)), rfl⟩⟩⟩))⟩
            | 6, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inl ⟨Or.inr (Or.inr (Or.inr hm)), rfl⟩⟩⟩))⟩
            | 4, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inl ⟨hm, rfl⟩)⟩⟩))⟩
            | 1, _ =>
              rw [Nat.cast_one] at hm
              by_cases ht10 : tag < 10
              · obtain ⟨k, hk⟩ := eq_nat_of_lt_nat ht10
                have hklt : k < 10 := by exact_mod_cast (hk ▸ ht10)
                match k, hklt with
                | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inl hk, rfl⟩)⟩))⟩⟩))⟩
                | 1, _ => rw [Nat.cast_one] at hk; exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inl hk), rfl⟩)⟩))⟩⟩))⟩
                | 2, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨Or.inl hk, rfl⟩⟩))⟩⟩))⟩
                | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨Or.inr (Or.inl hk), rfl⟩⟩))⟩⟩))⟩
                | 4, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨Or.inr (Or.inr (Or.inl hk)), rfl⟩⟩))⟩⟩))⟩
                | 5, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨Or.inr (Or.inr (Or.inr hk)), rfl⟩⟩))⟩⟩))⟩
                | 6, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inl hk, rfl⟩)⟩))⟩⟩))⟩
                | 7, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inr (Or.inl hk), rfl⟩)⟩))⟩⟩))⟩
                | 8, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl hk)), rfl⟩)⟩))⟩⟩))⟩
                | 9, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr hk)), rfl⟩)⟩))⟩⟩))⟩
              · have hgt : (9 : V) < tag := lt_iff_succ_le.mpr (by rw [show (9 : V) + 1 = 10 by norm_num]; exact not_lt.mp ht10)
                exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr hgt), rfl⟩)⟩))⟩⟩))⟩
            | 2, _ =>
              by_cases ht10 : tag < 10
              · obtain ⟨k, hk⟩ := eq_nat_of_lt_nat ht10
                have hklt : k < 10 := by exact_mod_cast (hk ▸ ht10)
                match k, hklt with
                | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inr (Or.inr ⟨Or.inl hk, rfl⟩)⟩))⟩⟩))⟩
                | 1, _ => rw [Nat.cast_one] at hk; exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inl hk), rfl⟩)⟩))⟩⟩))⟩
                | 2, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inl ⟨Or.inl hk, rfl⟩⟩))⟩⟩))⟩
                | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inl ⟨Or.inr (Or.inl hk), rfl⟩⟩))⟩⟩))⟩
                | 4, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inl ⟨Or.inr (Or.inr (Or.inl hk)), rfl⟩⟩))⟩⟩))⟩
                | 5, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inl ⟨Or.inr (Or.inr (Or.inr hk)), rfl⟩⟩))⟩⟩))⟩
                | 6, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inr (Or.inl ⟨Or.inl hk, rfl⟩)⟩))⟩⟩))⟩
                | 7, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inr (Or.inl ⟨Or.inr hk, rfl⟩)⟩))⟩⟩))⟩
                | 8, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl hk)), rfl⟩)⟩))⟩⟩))⟩
                | 9, _ => exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl hk))), rfl⟩)⟩))⟩⟩))⟩
              · have hgt : (9 : V) < tag := lt_iff_succ_le.mpr (by rw [show (9 : V) + 1 = 10 by norm_num]; exact not_lt.mp ht10)
                exact ⟨_, Or.inr (Or.inr (Or.inl ⟨g2, b3, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr hgt))), rfl⟩)⟩))⟩⟩))⟩
        · have g3 : o3 ≤ idx := not_lt.mp b3
          by_cases b4 : idx < o4
          · set r := idx - o3
            by_cases he : r / 8 < nR₁
            · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inl ⟨he, rfl⟩⟩)))⟩
            · have hge : nR₁ ≤ r / 8 := not_lt.mp he
              have hf : r % 8 < 8 := mod_lt r (by norm_num)
              obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
              have hmlt : m < 8 := by exact_mod_cast (hm ▸ hf)
              set e' := r / 8 - nR₁
              set isF := dagR c₂ d₂ offR₂ e' 0
              set kd := dagR c₂ d₂ offR₂ e' 1
              set src := dagR c₂ d₂ offR₂ e' 4
              match m, hmlt with
              | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inl ⟨Or.inl hm, rfl⟩⟩⟩)))⟩
              | 1, _ => rw [Nat.cast_one] at hm; exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inl ⟨Or.inr (Or.inl hm), rfl⟩⟩⟩)))⟩
              | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inl ⟨Or.inr (Or.inr hm), rfl⟩⟩⟩)))⟩
              | 2, _ =>
                by_cases hkd : kd = 0
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inl ⟨hm, Or.inl ⟨hkd, rfl⟩⟩)⟩⟩)))⟩
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inl ⟨hm, Or.inr ⟨hkd, rfl⟩⟩)⟩⟩)))⟩
              | 4, _ =>
                by_cases his : isF = 0
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨Or.inl hm, Or.inl ⟨his, rfl⟩⟩))⟩⟩)))⟩
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨Or.inl hm, Or.inr ⟨his, rfl⟩⟩))⟩⟩)))⟩
              | 5, _ =>
                by_cases his : isF = 0
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨Or.inr hm, Or.inl ⟨his, rfl⟩⟩))⟩⟩)))⟩
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inl ⟨Or.inr hm, Or.inr ⟨his, rfl⟩⟩))⟩⟩)))⟩
              | 6, _ =>
                set ts := dagT c₂ d₂ src 0; set fs := dagF c₂ d₂ offF₂ src 0
                by_cases hc : (isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨ (isF ≠ 0 ∧ fs ≠ 0 ∧ fs ≠ 1)
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨hc, rfl⟩⟩)))⟩⟩)))⟩
                · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr ⟨?_, rfl⟩⟩)))⟩⟩)))⟩
                  by_cases his : isF = 0
                  · left; exact ⟨his, fun h4 => hc (Or.inl ⟨his, Or.inl h4⟩), fun h5 => hc (Or.inl ⟨his, Or.inr h5⟩)⟩
                  · right; exact ⟨his, by by_contra h; exact hc (Or.inr ⟨his, not_or.mp h⟩)⟩
              | 7, _ =>
                set ts := dagT c₂ d₂ src 0; set fs := dagF c₂ d₂ offF₂ src 0
                by_cases hc : (isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨
                    (isF ≠ 0 ∧ (fs = 2 ∨ fs = 3 ∨ fs = 4 ∨ fs = 5 ∨ fs = 6 ∨ fs = 7))
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, Or.inl ⟨hc, rfl⟩⟩)))⟩⟩)))⟩
                · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, b4, Or.inr ⟨hge, Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, Or.inr ⟨?_, rfl⟩⟩)))⟩⟩)))⟩
                  by_cases his : isF = 0
                  · left; exact ⟨his, fun h4 => hc (Or.inl ⟨his, Or.inl h4⟩), fun h5 => hc (Or.inl ⟨his, Or.inr h5⟩)⟩
                  · right
                    refine ⟨his, fun h2 => hc (Or.inr ⟨his, Or.inl h2⟩),
                      fun h3 => hc (Or.inr ⟨his, Or.inr (Or.inl h3)⟩),
                      fun h4 => hc (Or.inr ⟨his, Or.inr (Or.inr (Or.inl h4))⟩),
                      fun h5 => hc (Or.inr ⟨his, Or.inr (Or.inr (Or.inr (Or.inl h5)))⟩),
                      fun h6 => hc (Or.inr ⟨his, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))⟩),
                      fun h7 => hc (Or.inr ⟨his, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))⟩)⟩
          · have g4 : o4 ≤ idx := not_lt.mp b4
            by_cases b5 : idx < o5
            · set r := idx - o4
              have hr_lt : r < 6 * nS := by
                apply lt_of_add_lt_add_left (a := o4)
                rw [add_tsub_self_of_le g4]; exact b5
              have hi_lt : r / 6 < nS := div_lt_of_lt_mul (by norm_num) hr_lt
              have hf : r % 6 < 6 := mod_lt r (by norm_num)
              obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
              have hmlt : m < 6 := by exact_mod_cast (hm ▸ hf)
              by_cases hi1 : r / 6 < nS₁
              · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inl ⟨hi1, rfl⟩⟩))))⟩
              · have hge1 : nS₁ ≤ r / 6 := not_lt.mp hi1
                by_cases hi2 : r / 6 < nS₁ + nS₂
                · set ru := dagS c₂ d₂ offS₂ (r / 6 - nS₁) 1
                  match m, hmlt with
                  | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inl ⟨hm, rfl⟩⟩)⟩))))⟩
                  | 1, _ => rw [Nat.cast_one] at hm; exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inl ⟨hm, rfl⟩)⟩)⟩))))⟩
                  | 4, _ =>
                    by_cases hr11 : ru = 11
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl hm, Or.inl ⟨hr11, rfl⟩⟩)))⟩)⟩))))⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl hm, Or.inr ⟨hr11, rfl⟩⟩)))⟩)⟩))))⟩
                  | 5, _ =>
                    by_cases hr11 : ru = 11
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr hm, Or.inl ⟨hr11, rfl⟩⟩)))⟩)⟩))))⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr hm, Or.inr ⟨hr11, rfl⟩⟩)))⟩)⟩))))⟩
                  | 2, _ =>
                    by_cases hr12 : ru < 12
                    · obtain ⟨k, hk⟩ := eq_nat_of_lt_nat hr12
                      have hklt : k < 12 := by exact_mod_cast (hk ▸ hr12)
                      match k, hklt with
                      | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inl hk, rfl⟩)⟩))⟩)⟩))))⟩
                      | 1, _ => rw [Nat.cast_one] at hk; exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inl hk), rfl⟩)⟩))⟩)⟩))))⟩
                      | 2, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl hk)), rfl⟩)⟩))⟩)⟩))))⟩
                      | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl hk))), rfl⟩)⟩))⟩)⟩))))⟩
                      | 4, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨Or.inl hk, rfl⟩⟩))⟩)⟩))))⟩
                      | 5, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))), rfl⟩)⟩))⟩)⟩))))⟩
                      | 6, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨Or.inr (Or.inl hk), rfl⟩⟩))⟩)⟩))))⟩
                      | 7, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))), rfl⟩)⟩))⟩)⟩))))⟩
                      | 8, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨Or.inr (Or.inr hk), rfl⟩⟩))⟩)⟩))))⟩
                      | 9, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inl hk, rfl⟩)⟩))⟩)⟩))))⟩
                      | 10, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inr (Or.inl hk), rfl⟩)⟩))⟩)⟩))))⟩
                      | 11, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inr (Or.inr hk), rfl⟩)⟩))⟩)⟩))))⟩
                    · have hgt : (11 : V) < ru := lt_iff_succ_le.mpr (by rw [show (11 : V) + 1 = 12 by norm_num]; exact not_lt.mp hr12)
                      exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hgt))))), rfl⟩)⟩))⟩)⟩))))⟩
                  | 3, _ =>
                    by_cases hr12 : ru < 12
                    · obtain ⟨k, hk⟩ := eq_nat_of_lt_nat hr12
                      have hklt : k < 12 := by exact_mod_cast (hk ▸ hr12)
                      match k, hklt with
                      | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inl hk, rfl⟩))⟩)))⟩)⟩))))⟩
                      | 1, _ => rw [Nat.cast_one] at hk; exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl hk), rfl⟩))⟩)))⟩)⟩))))⟩
                      | 2, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl hk)), rfl⟩))⟩)))⟩)⟩))))⟩
                      | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl hk))), rfl⟩))⟩)))⟩)⟩))))⟩
                      | 4, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))), rfl⟩))⟩)))⟩)⟩))))⟩
                      | 5, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))), rfl⟩))⟩)))⟩)⟩))))⟩
                      | 6, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))), rfl⟩))⟩)))⟩)⟩))))⟩
                      | 7, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨hk, rfl⟩⟩)))⟩)⟩))))⟩
                      | 8, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inl hk, rfl⟩)⟩)))⟩)⟩))))⟩
                      | 9, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inl ⟨Or.inl hk, rfl⟩))⟩)))⟩)⟩))))⟩
                      | 10, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ⟨Or.inr hk, rfl⟩)⟩)))⟩)⟩))))⟩
                      | 11, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inl ⟨Or.inr hk, rfl⟩))⟩)))⟩)⟩))))⟩
                    · have hgt : (11 : V) < ru := lt_iff_succ_le.mpr (by rw [show (11 : V) + 1 = 12 by norm_num]; exact not_lt.mp hr12)
                      exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inl ⟨hge1, hi2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hgt)))))), rfl⟩))⟩)))⟩)⟩))))⟩
                · have heq_last : r / 6 = nS₁ + nS₂ := le_antisymm (le_iff_lt_succ.mpr hi_lt) (not_lt.mp hi2)
                  match m, hmlt with
                  | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inr ⟨heq_last, Or.inl ⟨hm, rfl⟩⟩)⟩))))⟩
                  | 1, _ => rw [Nat.cast_one] at hm; exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inr ⟨heq_last, Or.inr (Or.inl ⟨hm, rfl⟩)⟩)⟩))))⟩
                  | 2, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inr ⟨heq_last, Or.inr (Or.inr (Or.inl ⟨hm, rfl⟩))⟩)⟩))))⟩
                  | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inr ⟨heq_last, Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, rfl⟩)))⟩)⟩))))⟩
                  | 4, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inr ⟨heq_last, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm, rfl⟩))))⟩)⟩))))⟩
                  | 5, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g4, b5, Or.inr (Or.inr ⟨heq_last, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, rfl⟩))))⟩)⟩))))⟩
            · have g5 : o5 ≤ idx := not_lt.mp b5
              by_cases b6 : idx < o6
              · set r := idx - o5
                by_cases hj : r / 4 < nP₁
                · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g5, b6, Or.inl ⟨hj, rfl⟩⟩)))))⟩
                · have hge : nP₁ ≤ r / 4 := not_lt.mp hj
                  have hf : r % 4 < 4 := mod_lt r (by norm_num)
                  obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hf
                  have hmlt : m < 4 := by exact_mod_cast (hm ▸ hf)
                  match m, hmlt with
                  | 0, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g5, b6, Or.inr ⟨hge, Or.inl ⟨Or.inl hm, rfl⟩⟩⟩)))))⟩
                  | 3, _ => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g5, b6, Or.inr ⟨hge, Or.inl ⟨Or.inr hm, rfl⟩⟩⟩)))))⟩
                  | 1, _ => rw [Nat.cast_one] at hm; exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g5, b6, Or.inr ⟨hge, Or.inr (Or.inl ⟨hm, rfl⟩)⟩⟩)))))⟩
                  | 2, _ =>
                    by_cases his : dagP c₂ d₂ offP₂ (r / 4 - nP₁) 3 = 0
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g5, b6, Or.inr ⟨hge, Or.inr (Or.inr ⟨hm, Or.inl ⟨his, rfl⟩⟩)⟩⟩)))))⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g5, b6, Or.inr ⟨hge, Or.inr (Or.inr ⟨hm, Or.inr ⟨his, rfl⟩⟩)⟩⟩)))))⟩
              · have g6 : o6 ≤ idx := not_lt.mp b6
                by_cases b7 : idx < o7
                · by_cases hj : idx - o6 < nP₁
                  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g6, b7, Or.inl ⟨hj, rfl⟩⟩))))))⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g6, b7, Or.inr ⟨not_lt.mp hj, rfl⟩⟩))))))⟩
                · have g7 : o7 ≤ idx := not_lt.mp b7
                  by_cases b8 : idx < o8
                  · by_cases hj : idx - o7 < nP₁
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g7, b8, Or.inl ⟨hj, rfl⟩⟩)))))))⟩
                    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g7, b8, Or.inr ⟨not_lt.mp hj, rfl⟩⟩)))))))⟩
                  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨not_lt.mp b8, rfl⟩)))))))⟩
  -- Skolemize `R` into a finite sequence `s` of length `L`
  obtain ⟨s, hs, hlh, hmem⟩ := sigmaOne_skolem_seq hR_def (l := L) htot
  have hrel : ∀ idx < L, R idx (znth s idx) := fun idx hidx =>
    hmem idx (znth s idx) (hs.znth (by rw [hlh]; exact hidx))
  -- Uniform upper bound `M_cat` on every entry of `s`
  set M_cat : V := (a + b + 1) + 26 + Exp.exp (5 * (a + b))
  have hle1 : ∀ idx < totalLenV nT₁ nF₁ nR₁ nS₁ nP₁, beta c₁ d₁ idx ≤ M_cat := fun idx hidx => by
    have h := validDAGVAt_entry_le hv₁ idx hidx
    calc beta c₁ d₁ idx ≤ a + 26 + Exp.exp (5 * a) := h
      _ ≤ (a + b + 1) + 26 + Exp.exp (5 * (a + b)) := by
          have ha : a ≤ a + b + 1 := le_trans le_self_add le_self_add
          have hex : Exp.exp (5 * a) ≤ Exp.exp (5 * (a + b)) :=
            exp_monotone_le.mpr (mul_le_mul_left le_self_add)
          gcongr
  have hle2 : ∀ idx < totalLenV nT₂ nF₂ nR₂ nS₂ nP₂, beta c₂ d₂ idx ≤ M_cat := fun idx hidx => by
    have h := validDAGVAt_entry_le hv₂ idx hidx
    calc beta c₂ d₂ idx ≤ b + 26 + Exp.exp (5 * b) := h
      _ ≤ (a + b + 1) + 26 + Exp.exp (5 * (a + b)) := by
          have hb : b ≤ a + b + 1 := le_trans le_add_self le_self_add
          have hex : Exp.exp (5 * b) ≤ Exp.exp (5 * (a + b)) :=
            exp_monotone_le.mpr (mul_le_mul_left le_add_self)
          gcongr
  have hle_shift : ∀ (sh : V), sh ≤ a → ∀ idx < totalLenV nT₂ nF₂ nR₂ nS₂ nP₂,
      sh + beta c₂ d₂ idx ≤ M_cat := fun sh hsh idx hidx => by
    have h := validDAGVAt_entry_le hv₂ idx hidx
    calc sh + beta c₂ d₂ idx ≤ a + (b + 26 + Exp.exp (5 * b)) := add_le_add hsh h
      _ = (a + b) + 26 + Exp.exp (5 * b) := by ring
      _ ≤ (a + b + 1) + 26 + Exp.exp (5 * (a + b)) := by
          have hex : Exp.exp (5 * b) ≤ Exp.exp (5 * (a + b)) :=
            exp_monotone_le.mpr (mul_le_mul_left le_add_self)
          exact add_le_add (add_le_add le_self_add (le_refl 26)) hex
  have hle_ab : ∀ z : V, z ≤ a + b → z ≤ M_cat := fun z hz =>
    le_trans hz (le_trans (le_trans le_self_add le_self_add) le_self_add)
  have hle_exp : ∀ z : V, z ≤ Exp.exp (5 * (a + b)) → z ≤ M_cat := fun z hz =>
    le_trans hz le_add_self
  have hHD₁ := dagH_dagDH_lt_exp hv₁
  have hHD₂ := dagH_dagDH_lt_exp hv₂
  have hT_bd1 : ∀ i < nT₁, ∀ f < 5, 5 * i + f < totalLenV nT₁ nF₁ nR₁ nS₁ nP₁ := fun i hi f hf =>
    lt_of_lt_of_le (mul_add_lt_mul hi hf)
      (le_trans (dagOff_chain nT₁ nF₁ nR₁ nS₁ nP₁).1 (dagOffF_le_totalLenV nT₁ nF₁ nR₁ nS₁ nP₁))
  have hT_bd2 : ∀ i < nT₂, ∀ f < 5, 5 * i + f < totalLenV nT₂ nF₂ nR₂ nS₂ nP₂ := fun i hi f hf =>
    lt_of_lt_of_le (mul_add_lt_mul hi hf)
      (le_trans (dagOff_chain nT₂ nF₂ nR₂ nS₂ nP₂).1 (dagOffF_le_totalLenV nT₂ nF₂ nR₂ nS₂ nP₂))
  have hF_bd1 : ∀ i < nF₁, ∀ f < 7, offF₁ + 7 * i + f < totalLenV nT₁ nF₁ nR₁ nS₁ nP₁ := fun i hi f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offF₁, dagOffR]; simpa using mul_add_lt_mul hi hf : offF₁ + (7 * i + f) < dagOffR nT₁ nF₁)
      (dagOffR_le_totalLenV nT₁ nF₁ nR₁ nS₁ nP₁)
  have hF_bd2 : ∀ i < nF₂, ∀ f < 7, offF₂ + 7 * i + f < totalLenV nT₂ nF₂ nR₂ nS₂ nP₂ := fun i hi f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offF₂, dagOffR]; simpa using mul_add_lt_mul hi hf : offF₂ + (7 * i + f) < dagOffR nT₂ nF₂)
      (dagOffR_le_totalLenV nT₂ nF₂ nR₂ nS₂ nP₂)
  have hR_bd1 : ∀ e < nR₁, ∀ f < 8, offR₁ + 8 * e + f < totalLenV nT₁ nF₁ nR₁ nS₁ nP₁ := fun e he f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offR₁, dagOffS]; simpa using mul_add_lt_mul he hf : offR₁ + (8 * e + f) < dagOffS nT₁ nF₁ nR₁)
      (dagOffS_le_totalLenV nT₁ nF₁ nR₁ nS₁ nP₁)
  have hR_bd2 : ∀ e < nR₂, ∀ f < 8, offR₂ + 8 * e + f < totalLenV nT₂ nF₂ nR₂ nS₂ nP₂ := fun e he f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offR₂, dagOffS]; simpa using mul_add_lt_mul he hf : offR₂ + (8 * e + f) < dagOffS nT₂ nF₂ nR₂)
      (dagOffS_le_totalLenV nT₂ nF₂ nR₂ nS₂ nP₂)
  have hS_bd1 : ∀ i < nS₁, ∀ f < 6, offS₁ + 6 * i + f < totalLenV nT₁ nF₁ nR₁ nS₁ nP₁ := fun i hi f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offS₁, dagOffP]; simpa using mul_add_lt_mul hi hf : offS₁ + (6 * i + f) < dagOffP nT₁ nF₁ nR₁ nS₁)
      (dagOffP_le_totalLenV nT₁ nF₁ nR₁ nS₁ nP₁)
  have hS_bd2 : ∀ i < nS₂, ∀ f < 6, offS₂ + 6 * i + f < totalLenV nT₂ nF₂ nR₂ nS₂ nP₂ := fun i hi f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offS₂, dagOffP]; simpa using mul_add_lt_mul hi hf : offS₂ + (6 * i + f) < dagOffP nT₂ nF₂ nR₂ nS₂)
      (dagOffP_le_totalLenV nT₂ nF₂ nR₂ nS₂ nP₂)
  have hP_bd1 : ∀ j < nP₁, ∀ f < 4, offP₁ + 4 * j + f < totalLenV nT₁ nF₁ nR₁ nS₁ nP₁ := fun j hj f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offP₁, dagOffH]; simpa using mul_add_lt_mul hj hf : offP₁ + (4 * j + f) < dagOffH nT₁ nF₁ nR₁ nS₁ nP₁)
      (dagOffH_le_totalLenV nT₁ nF₁ nR₁ nS₁ nP₁)
  have hP_bd2 : ∀ j < nP₂, ∀ f < 4, offP₂ + 4 * j + f < totalLenV nT₂ nF₂ nR₂ nS₂ nP₂ := fun j hj f hf => by
    rw [add_assoc]
    exact lt_of_lt_of_le (by simp only [offP₂, dagOffH]; simpa using mul_add_lt_mul hj hf : offP₂ + (4 * j + f) < dagOffH nT₂ nF₂ nR₂ nS₂ nP₂)
      (dagOffH_le_totalLenV nT₂ nF₂ nR₂ nS₂ nP₂)
  have hbound : ∀ idx < L, znth s idx ≤ M_cat := by
    intro idx hidx
    have hr := hrel idx hidx
    rcases hr with ⟨b1, h⟩ | ⟨g1, b2, h⟩ | ⟨g2, b3, h⟩ | ⟨g3, b4, h⟩ | ⟨g4, b5, h⟩ |
        ⟨g5, b6, h⟩ | ⟨g6, b7, h⟩ | ⟨g7, b8, h⟩ | ⟨g8, h⟩
    · have hi : idx / 5 < nT := div_lt_of_lt_mul (by norm_num) b1
      have hf : idx % 5 < 5 := mod_lt idx (by norm_num)
      rcases h with ⟨h1, hy⟩ | ⟨hge, hbody⟩
      · rw [hy]; exact hle1 _ (hT_bd1 _ h1 _ hf)
      · have hi' : idx / 5 - nT₁ < nT₂ := by
          apply lt_of_add_lt_add_left (a := nT₁); rw [add_tsub_self_of_le hge]; exact hi
        rcases hbody with ⟨_, _, hy⟩ | ⟨_, hy⟩
        · rw [hy]; exact hle_shift nT₁ hv₁.1 _ (hT_bd2 _ hi' _ hf)
        · rw [hy]; exact hle2 _ (hT_bd2 _ hi' _ hf)
    · have hk_le : idx - o1 ≤ nT := by
        have hlt : o1 + (idx - o1) < o1 + (nT + 1) := by
          rw [add_tsub_self_of_le g1]; simp only [o1, dagOffC_add_le_dagOffF]; exact b2
        exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
      rcases h with ⟨hk1, hy⟩ | ⟨hk1, hy⟩
      · rw [hy]; exact hle_ab _ (le_trans (dagC_le_budget hv₁ _ hk1) le_self_add)
      · have hk2 : idx - o1 - nT₁ ≤ nT₂ := by
          apply le_of_add_le_add_left (a := nT₁); rw [add_tsub_self_of_le (le_of_lt hk1)]; exact hk_le
        rw [hy]
        exact hle_ab _ (add_le_add (dagC_le_budget hv₁ nT₁ (le_refl _)) (dagC_le_budget hv₂ _ hk2))
    · have hr_lt : idx - o2 < 7 * nF := by
        apply lt_of_add_lt_add_left (a := o2); rw [add_tsub_self_of_le g2]; exact b3
      have hi : (idx - o2) / 7 < nF := div_lt_of_lt_mul (by norm_num) hr_lt
      have hf : (idx - o2) % 7 < 7 := mod_lt _ (by norm_num)
      rcases h with ⟨h1, hy⟩ | ⟨hge, hbody⟩
      · rw [hy]; exact hle1 _ (hF_bd1 _ h1 _ hf)
      · have hi' : (idx - o2) / 7 - nF₁ < nF₂ := by
          apply lt_of_add_lt_add_left (a := nF₁); rw [add_tsub_self_of_le hge]; exact hi
        rcases hbody with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩⟩
        · rw [hy]; exact hle2 _ (hF_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nF₁ hv₁.2.1 _ (hF_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nT₁ hv₁.1 _ (hF_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nF₁ hv₁.2.1 _ (hF_bd2 _ hi' _ hf)
        · rw [hy]; exact hle2 _ (hF_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nT₁ hv₁.1 _ (hF_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nF₁ hv₁.2.1 _ (hF_bd2 _ hi' _ hf)
        · rw [hy]; exact hle2 _ (hF_bd2 _ hi' _ hf)
    · have hr_lt : idx - o3 < 8 * nR := by
        apply lt_of_add_lt_add_left (a := o3); rw [add_tsub_self_of_le g3]; exact b4
      have he : (idx - o3) / 8 < nR := div_lt_of_lt_mul (by norm_num) hr_lt
      have hf : (idx - o3) % 8 < 8 := mod_lt _ (by norm_num)
      rcases h with ⟨h1, hy⟩ | ⟨hge, hbody⟩
      · rw [hy]; exact hle1 _ (hR_bd1 _ h1 _ hf)
      · have he' : (idx - o3) / 8 - nR₁ < nR₂ := by
          apply lt_of_add_lt_add_left (a := nR₁); rw [add_tsub_self_of_le hge]; exact he
        rcases hbody with ⟨_, hy⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩⟩ |
            ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩⟩
        · rw [hy]; exact hle2 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle_shift nT₁ hv₁.1 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle2 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle_shift nT₁ hv₁.1 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle_shift nF₁ hv₁.2.1 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle_shift nR₁ hv₁.2.2.1 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle2 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle_shift nR₁ hv₁.2.2.1 _ (hR_bd2 _ he' _ hf)
        · rw [hy]; exact hle2 _ (hR_bd2 _ he' _ hf)
    · have hr_lt : idx - o4 < 6 * nS := by
        apply lt_of_add_lt_add_left (a := o4); rw [add_tsub_self_of_le g4]; exact b5
      have hf : (idx - o4) % 6 < 6 := mod_lt _ (by norm_num)
      rcases h with ⟨h1, hy⟩ | ⟨hge, hi2, hbody⟩ | ⟨_, hbody⟩
      · rw [hy]; exact hle1 _ (hS_bd1 _ h1 _ hf)
      · have hi' : (idx - o4) / 6 - nS₁ < nS₂ := by
          apply lt_of_add_lt_add_left (a := nS₁); rw [add_tsub_self_of_le hge]; exact hi2
        rcases hbody with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩⟩ |
            ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩⟩
        · rw [hy]; exact hle_shift nF₁ hv₁.2.1 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle2 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nR₁ hv₁.2.2.1 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nS₁ hv₁.2.2.2.1 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle2 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nP₁ hv₁.2.2.2.2.1 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nR₁ hv₁.2.2.1 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nS₁ hv₁.2.2.2.1 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle2 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle_shift nP₁ hv₁.2.2.2.2.1 _ (hS_bd2 _ hi' _ hf)
        · rw [hy]; exact hle2 _ (hS_bd2 _ hi' _ hf)
      · rcases hbody with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
        · rw [hy]; exact hle_ab _ (le_trans (le_trans (le_of_lt hnew) hv₁.2.1) le_self_add)
        · rw [hy]; exact le_trans (by norm_num : (11 : V) ≤ 26) (le_trans le_add_self le_self_add)
        · rw [hy]; exact hle_ab _ (le_trans (le_trans (le_of_lt hlast₁) hv₁.2.2.2.1) le_self_add)
        · rw [hy]; exact hle_ab _ (add_le_add hv₁.2.2.2.1 (le_trans (le_of_lt hlast₂) hv₂.2.2.2.1))
        · rw [hy]; exact hle_ab _ (le_trans (le_trans (le_of_lt hv₁.2.2.2.2.2.2.1) hv₁.2.2.2.2.1) le_self_add)
        · rw [hy]; exact hle_ab _ (add_le_add hv₁.2.2.2.2.1 (le_trans (le_of_lt hv₂.2.2.2.2.2.2.1) hv₂.2.2.2.2.1))
    · have hr_lt : idx - o5 < 4 * nP := by
        apply lt_of_add_lt_add_left (a := o5); rw [add_tsub_self_of_le g5]; exact b6
      have hj : (idx - o5) / 4 < nP := div_lt_of_lt_mul (by norm_num) hr_lt
      have hf : (idx - o5) % 4 < 4 := mod_lt _ (by norm_num)
      rcases h with ⟨h1, hy⟩ | ⟨hge, hbody⟩
      · rw [hy]; exact hle1 _ (hP_bd1 _ h1 _ hf)
      · have hj' : (idx - o5) / 4 - nP₁ < nP₂ := by
          apply lt_of_add_lt_add_left (a := nP₁); rw [add_tsub_self_of_le hge]; exact hj
        rcases hbody with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩⟩
        · rw [hy]; exact hle2 _ (hP_bd2 _ hj' _ hf)
        · rw [hy]; exact hle_shift nP₁ hv₁.2.2.2.2.1 _ (hP_bd2 _ hj' _ hf)
        · rw [hy]; exact hle_shift nT₁ hv₁.1 _ (hP_bd2 _ hj' _ hf)
        · rw [hy]; exact hle_shift nF₁ hv₁.2.1 _ (hP_bd2 _ hj' _ hf)
    · have hj_le : idx - o6 ≤ nP := by
        have hlt : o6 + (idx - o6) < o6 + (nP + 1) := by
          rw [add_tsub_self_of_le g6, ← add_assoc]; exact b7
        exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
      rcases h with ⟨hj1, hy⟩ | ⟨hge, hy⟩
      · rw [hy]; apply hle_exp
        have hsub : nP₁ - (nP₁ - (idx - o6)) = idx - o6 :=
          add_right_cancel (by rw [sub_add_self_of_le (sub_le_self nP₁ _), add_comm (idx - o6), sub_add_self_of_le (le_of_lt hj1)])
        have h1 : dagH c₁ d₁ offH₁ (idx - o6) < Exp.exp (5 * (nP₁ - (idx - o6))) := by
          conv_lhs => rw [← hsub]
          exact (hHD₁ (nP₁ - (idx - o6)) (sub_le_self _ _)).1
        have h2 : dagH c₂ d₂ offH₂ 0 < Exp.exp (5 * nP₂) := by
          have := (hHD₂ nP₂ (le_refl nP₂)).1; simpa using this
        have hlt : dagH c₁ d₁ offH₁ (idx - o6) + Exp.exp (5 * (nP₁ - (idx - o6))) * dagH c₂ d₂ offH₂ 0 <
            Exp.exp (5 * ((nP₁ - (idx - o6)) + nP₂)) := by
          rw [mul_add, exp_add]
          calc dagH c₁ d₁ offH₁ (idx - o6) + Exp.exp (5 * (nP₁ - (idx - o6))) * dagH c₂ d₂ offH₂ 0
              < Exp.exp (5 * (nP₁ - (idx - o6))) + Exp.exp (5 * (nP₁ - (idx - o6))) * dagH c₂ d₂ offH₂ 0 := by simpa using h1
            _ = Exp.exp (5 * (nP₁ - (idx - o6))) * (dagH c₂ d₂ offH₂ 0 + 1) := by ring
            _ ≤ Exp.exp (5 * (nP₁ - (idx - o6))) * Exp.exp (5 * nP₂) := mul_le_mul_left (lt_iff_succ_le.mp h2)
        exact le_trans (le_of_lt hlt)
          (exp_monotone_le.mpr (mul_le_mul_left (add_le_add (le_trans (sub_le_self _ _) hv₁.2.2.2.2.1) hv₂.2.2.2.2.1)))
      · have hj' : idx - o6 - nP₁ ≤ nP₂ := by
          apply le_of_add_le_add_left (a := nP₁); rw [add_tsub_self_of_le hge]; exact hj_le
        rw [hy]; apply hle_exp
        have hsub : nP₂ - (nP₂ - (idx - o6 - nP₁)) = idx - o6 - nP₁ :=
          add_right_cancel (by rw [sub_add_self_of_le (sub_le_self nP₂ _), add_comm (idx - o6 - nP₁), sub_add_self_of_le hj'])
        have h2 : dagH c₂ d₂ offH₂ (idx - o6 - nP₁) < Exp.exp (5 * (nP₂ - (idx - o6 - nP₁))) := by
          conv_lhs => rw [← hsub]
          exact (hHD₂ (nP₂ - (idx - o6 - nP₁)) (sub_le_self _ _)).1
        exact le_trans (le_of_lt h2)
          (exp_monotone_le.mpr (mul_le_mul_left (le_trans (le_trans (sub_le_self _ _) hv₂.2.2.2.2.1) le_add_self)))
    · have hj_le : idx - o7 ≤ nP := by
        have hlt : o7 + (idx - o7) < o7 + (nP + 1) := by
          rw [add_tsub_self_of_le g7, ← add_assoc]; exact b8
        exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
      rcases h with ⟨hj1, hy⟩ | ⟨hge, hy⟩
      · rw [hy]; apply hle_exp
        have hsub : nP₁ - (nP₁ - (idx - o7)) = idx - o7 :=
          add_right_cancel (by rw [sub_add_self_of_le (sub_le_self nP₁ _), add_comm (idx - o7), sub_add_self_of_le (le_of_lt hj1)])
        have h1 : dagDH c₁ d₁ offD₁ (idx - o7) < Exp.exp (5 * (nP₁ - (idx - o7))) := by
          conv_lhs => rw [← hsub]
          exact (hHD₁ (nP₁ - (idx - o7)) (sub_le_self _ _)).2
        have h2 : dagDH c₂ d₂ offD₂ 0 < Exp.exp (5 * nP₂) := by
          have := (hHD₂ nP₂ (le_refl nP₂)).2; simpa using this
        have hlt : dagDH c₁ d₁ offD₁ (idx - o7) + Exp.exp (5 * (nP₁ - (idx - o7))) * dagDH c₂ d₂ offD₂ 0 <
            Exp.exp (5 * ((nP₁ - (idx - o7)) + nP₂)) := by
          rw [mul_add, exp_add]
          calc dagDH c₁ d₁ offD₁ (idx - o7) + Exp.exp (5 * (nP₁ - (idx - o7))) * dagDH c₂ d₂ offD₂ 0
              < Exp.exp (5 * (nP₁ - (idx - o7))) + Exp.exp (5 * (nP₁ - (idx - o7))) * dagDH c₂ d₂ offD₂ 0 := by simpa using h1
            _ = Exp.exp (5 * (nP₁ - (idx - o7))) * (dagDH c₂ d₂ offD₂ 0 + 1) := by ring
            _ ≤ Exp.exp (5 * (nP₁ - (idx - o7))) * Exp.exp (5 * nP₂) := mul_le_mul_left (lt_iff_succ_le.mp h2)
        exact le_trans (le_of_lt hlt)
          (exp_monotone_le.mpr (mul_le_mul_left (add_le_add (le_trans (sub_le_self _ _) hv₁.2.2.2.2.1) hv₂.2.2.2.2.1)))
      · have hj' : idx - o7 - nP₁ ≤ nP₂ := by
          apply le_of_add_le_add_left (a := nP₁); rw [add_tsub_self_of_le hge]; exact hj_le
        rw [hy]; apply hle_exp
        have hsub : nP₂ - (nP₂ - (idx - o7 - nP₁)) = idx - o7 - nP₁ :=
          add_right_cancel (by rw [sub_add_self_of_le (sub_le_self nP₂ _), add_comm (idx - o7 - nP₁), sub_add_self_of_le hj'])
        have h2 : dagDH c₂ d₂ offD₂ (idx - o7 - nP₁) < Exp.exp (5 * (nP₂ - (idx - o7 - nP₁))) := by
          conv_lhs => rw [← hsub]
          exact (hHD₂ (nP₂ - (idx - o7 - nP₁)) (sub_le_self _ _)).2
        exact le_trans (le_of_lt h2)
          (exp_monotone_le.mpr (mul_le_mul_left (le_trans (le_trans (sub_le_self _ _) hv₂.2.2.2.2.1) le_add_self)))
    · have hk_le : idx - o8 ≤ nP := by
        have hlt : o8 + (idx - o8) < o8 + (nP + 1) := by
          rw [add_tsub_self_of_le g8, ← add_assoc]; exact hidx
        exact le_iff_lt_succ.mpr (lt_of_add_lt_add_left hlt)
      rw [h]; apply hle_exp
      exact exp_monotone_le.mpr (mul_le_mul_left (le_trans hk_le (add_le_add hv₁.2.2.2.2.1 hv₂.2.2.2.2.1)))
  -- Pack `s` into Gödel-`β` witness `(c, d)` via `crt_beta_exists`
  obtain ⟨c, d, hbeta, _, _⟩ := crt_beta_exists hs hlh hbound
  have hR_beta : ∀ idx < L, R idx (beta c d idx) := fun idx hidx => by
    rw [hbeta idx hidx]; exact hrel idx hidx
  -- Band extractors
  have hB1 : ∀ idx < o1, segTRel c₁ d₁ c₂ d₂ nT₁ idx (beta c d idx) := fun idx h => by
    have hr := hR_beta idx (lt_of_lt_of_le h (le_trans hch.1 (dagOffF_le_totalLenV nT nF nR nS nP)))
    rcases hr with ⟨_, hr⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · exact hr
    all_goals exact (not_lt_of_ge (by
      first | exact g
            | exact le_trans hch.1 g
            | exact le_trans hch.1 (le_trans hch.2.1 g)
            | exact le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 g))
            | exact le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 g)))
            | exact le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 g))))
            | exact le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 g)))))
            | exact le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 g))))))) h).elim
  have hB2 : ∀ k ≤ nT, segCRel c₁ d₁ c₂ d₂ nT₁ nT₂ k (beta c d (o1 + k)) := fun k hk => by
    have hlt : o1 + k < o2 := by simp only [o1, o2, ← dagOffC_add_le_dagOffF]; simpa using le_iff_lt_succ.mp hk
    have hr := hR_beta (o1 + k) (lt_of_lt_of_le hlt (dagOffF_le_totalLenV nT nF nR nS nP))
    rcases hr with ⟨b, _⟩ | ⟨_, _, hr⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
    all_goals exact (not_lt_of_ge (by
      first | exact g
            | exact le_trans hch.2.1 g
            | exact le_trans hch.2.1 (le_trans hch.2.2.1 g)
            | exact le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 g))
            | exact le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 g)))
            | exact le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 g))))
            | exact le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 g)))))) hlt).elim
  have hB3 : ∀ r < 7 * nF, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ r (beta c d (o2 + r)) := fun r hrlt => by
    have hlt : o2 + r < o3 := by simp only [o2, o3, dagOffR]; simpa using hrlt
    have hr := hR_beta (o2 + r) (lt_of_lt_of_le hlt (dagOffR_le_totalLenV nT nF nR nS nP))
    rcases hr with ⟨b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, hr⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · exact (not_lt_of_ge (le_trans hch.1 le_self_add) b).elim
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
    all_goals exact (not_lt_of_ge (by
      first | exact g
            | exact le_trans hch.2.2.1 g
            | exact le_trans hch.2.2.1 (le_trans hch.2.2.2.1 g)
            | exact le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 g))
            | exact le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 g)))
            | exact le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 g))))) hlt).elim
  have hB4 : ∀ r < 8 * nR, segRRel c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ r (beta c d (o3 + r)) := fun r hrlt => by
    have hlt : o3 + r < o4 := by simp only [o3, o4, dagOffS]; simpa using hrlt
    have hr := hR_beta (o3 + r) (lt_of_lt_of_le hlt (dagOffS_le_totalLenV nT nF nR nS nP))
    rcases hr with ⟨b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, hr⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · exact (not_lt_of_ge (le_trans hch.1 (le_trans hch.2.1 le_self_add)) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.1 le_self_add) b).elim
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
    all_goals exact (not_lt_of_ge (by
      first | exact g
            | exact le_trans hch.2.2.2.1 g
            | exact le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 g)
            | exact le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 g))
            | exact le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 g)))) hlt).elim
  have hB5 : ∀ r < 6 * nS, segSRel c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
      newForm lastS₁ lastS₂ conclP₁ conclP₂ r (beta c d (o4 + r)) := fun r hrlt => by
    have hlt : o4 + r < o5 := by simp only [o4, o5, dagOffP]; simpa using hrlt
    have hr := hR_beta (o4 + r) (lt_of_lt_of_le hlt (dagOffP_le_totalLenV nT nF nR nS nP))
    rcases hr with ⟨b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, hr⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · exact (not_lt_of_ge (le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 le_self_add))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.1 (le_trans hch.2.2.1 le_self_add)) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.1 le_self_add) b).elim
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
    all_goals exact (not_lt_of_ge (by
      first | exact g
            | exact le_trans hch.2.2.2.2.1 g
            | exact le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 g)
            | exact le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 g))) hlt).elim
  have hB6 : ∀ r < 4 * nP, segPRel c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ r (beta c d (o5 + r)) := fun r hrlt => by
    have hlt : o5 + r < o6 := by simp only [o5, o6, dagOffH]; simpa using hrlt
    have hr := hR_beta (o5 + r) (lt_of_lt_of_le hlt (dagOffH_le_totalLenV nT nF nR nS nP))
    rcases hr with ⟨b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, hr⟩ | ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · exact (not_lt_of_ge (le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 le_self_add)))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 le_self_add))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 le_self_add)) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.1 le_self_add) b).elim
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
    all_goals exact (not_lt_of_ge (by
      first | exact g
            | exact le_trans hch.2.2.2.2.2.1 g
            | exact le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 g)) hlt).elim
  have hB7 : ∀ j ≤ nP, segHRel c₁ d₁ c₂ d₂ nP₁ offH₁ offH₂ j (beta c d (o6 + j)) := fun j hj => by
    have hlt : o6 + j < o7 := by simp only [o6, o7, dagOffD, add_assoc]; simpa using le_iff_lt_succ.mp hj
    have hr := hR_beta (o6 + j) (lt_of_lt_of_le hlt (dagOffD_le_totalLenV nT nF nR nS nP))
    rcases hr with ⟨b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, hr⟩ | ⟨g, _⟩ | ⟨g, _⟩
    · exact (not_lt_of_ge (le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 le_self_add))))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 le_self_add)))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 le_self_add))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 le_self_add)) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.2.1 le_self_add) b).elim
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
    · exact (not_lt_of_ge g hlt).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.2.2.2.1 g) hlt).elim
  have hB8 : ∀ j ≤ nP, segDRel c₁ d₁ c₂ d₂ nP₁ offD₁ offD₂ j (beta c d (o7 + j)) := fun j hj => by
    have hlt : o7 + j < o8 := by simp only [o7, o8, dagOffPow, add_assoc]; simpa using le_iff_lt_succ.mp hj
    have hr := hR_beta (o7 + j) (lt_of_lt_of_le hlt (dagOffPow_le_totalLenV nT nF nR nS nP))
    rcases hr with ⟨b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, _, hr⟩ | ⟨g, _⟩
    · exact (not_lt_of_ge (le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 le_self_add)))))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 le_self_add))))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 le_self_add)))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 le_self_add))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 le_self_add)) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.2.2.1 le_self_add) b).elim
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
    · exact (not_lt_of_ge g hlt).elim
  have hB9 : ∀ k ≤ nP, segPowRel k (beta c d (o8 + k)) := fun k hk => by
    have hlt : o8 + k < L := by simp only [o8, L, totalLenV, add_assoc]; simpa using le_iff_lt_succ.mp hk
    have hr := hR_beta (o8 + k) hlt
    rcases hr with ⟨b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨_, hr⟩
    · exact (not_lt_of_ge (le_trans hch.1 (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 le_self_add))))))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.1 (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 le_self_add)))))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.1 (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 le_self_add))))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.1 (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 le_self_add)))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.2.1 (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 le_self_add))) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.2.2.1 (le_trans hch.2.2.2.2.2.2.1 le_self_add)) b).elim
    · exact (not_lt_of_ge (le_trans hch.2.2.2.2.2.2.1 le_self_add) b).elim
    · exact (not_lt_of_ge le_self_add b).elim
    · rwa [add_sub_cancel_l] at hr
  refine ⟨c, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi f hf
    have h := hB1 (5 * i + f) (mul_add_lt_mul (lt_of_lt_of_le hi le_self_add) hf)
    simp only [segTRel, div_K_mul_add hf, mod_K_mul_add hf] at h
    rcases h with ⟨_, hy⟩ | ⟨hge, _⟩
    · exact hy
    · exact (not_lt_of_ge hge hi).elim
  · intro i' hi' f hf
    exact hB1 (5 * (nT₁ + i') + f) (mul_add_lt_mul (by simpa [nT] using hi') hf)
  · intro k hk
    have h := hB2 k (le_trans hk le_self_add)
    rcases h with ⟨_, hy⟩ | ⟨hgt, _⟩
    · exact hy
    · exact (not_lt_of_ge hk hgt).elim
  · intro k' hk'
    have h := hB2 (nT₁ + k') (add_le_add (le_refl nT₁) hk')
    rcases h with ⟨hle, hy⟩ | ⟨_, hy⟩
    · have hk0 : k' = 0 := by
        have : nT₁ + k' ≤ nT₁ + 0 := by simpa using hle
        exact le_antisymm (le_of_add_le_add_left this) (Arithmetic.zero_le k')
      subst hk0
      simpa [hv₂.2.2.2.2.2.2.2.1] using hy
    · rwa [add_sub_cancel_l] at hy
  · intro i hi f hf
    have h := hB3 (7 * i + f) (mul_add_lt_mul (lt_of_lt_of_le hi le_self_add) hf)
    simp only [segFRel, div_K_mul_add hf, mod_K_mul_add hf] at h
    rcases h with ⟨_, hy⟩ | ⟨hge, _⟩
    · rw [dagF, add_assoc]; exact hy
    · exact (not_lt_of_ge hge hi).elim
  · intro i' hi' f hf
    have h := hB3 (7 * (nF₁ + i') + f) (mul_add_lt_mul (by simpa [nF] using hi') hf)
    rw [dagF, add_assoc]; exact h
  · intro e he f hf
    have h := hB4 (8 * e + f) (mul_add_lt_mul (lt_of_lt_of_le he le_self_add) hf)
    simp only [segRRel, div_K_mul_add hf, mod_K_mul_add hf] at h
    rcases h with ⟨_, hy⟩ | ⟨hge, _⟩
    · rw [dagR, add_assoc]; exact hy
    · exact (not_lt_of_ge hge he).elim
  · intro e' he' f hf
    have h := hB4 (8 * (nR₁ + e') + f) (mul_add_lt_mul (by simpa [nR] using he') hf)
    rw [dagR, add_assoc]; exact h
  · intro i hi f hf
    have h := hB5 (6 * i + f) (mul_add_lt_mul (lt_of_lt_of_le hi (le_trans le_self_add le_self_add)) hf)
    simp only [segSRel, div_K_mul_add hf, mod_K_mul_add hf] at h
    rcases h with ⟨_, hy⟩ | ⟨hge, _⟩ | ⟨heq, _⟩
    · rw [dagS, add_assoc]; exact hy
    · exact (not_lt_of_ge hge hi).elim
    · exact (not_lt_of_ge (heq ▸ le_self_add) hi).elim
  · intro i' hi' f hf
    have h := hB5 (6 * (nS₁ + i') + f) (mul_add_lt_mul (lt_of_lt_of_le (by simpa using hi') le_self_add) hf)
    rw [dagS, add_assoc]; exact h
  · have hlast : ∀ f < 6, segSRel c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
        newForm lastS₁ lastS₂ conclP₁ conclP₂ (6 * (nS₁ + nS₂) + f) (dagS c d o4 (nS₁ + nS₂) f) :=
      fun f hf => by
        have h := hB5 (6 * (nS₁ + nS₂) + f) (mul_add_lt_mul (lt_add_one (nS₁ + nS₂)) hf)
        rw [dagS, add_assoc]; exact h
    have hlast_f : ∀ f < 6,
        (f = 0 ∧ dagS c d o4 (nS₁ + nS₂) f = newForm) ∨
        (f = 1 ∧ dagS c d o4 (nS₁ + nS₂) f = 11) ∨
        (f = 2 ∧ dagS c d o4 (nS₁ + nS₂) f = lastS₁) ∨
        (f = 3 ∧ dagS c d o4 (nS₁ + nS₂) f = nS₁ + lastS₂) ∨
        (f = 4 ∧ dagS c d o4 (nS₁ + nS₂) f = conclP₁) ∨
        (f = 5 ∧ dagS c d o4 (nS₁ + nS₂) f = nP₁ + conclP₂) := fun f hf => by
      have h := hlast f hf
      simp only [segSRel, div_K_mul_add hf, mod_K_mul_add hf] at h
      rcases h with ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hbody⟩
      · exact (not_lt_of_ge le_self_add hlt).elim
      · exact (Arithmetic.lt_irrefl _ hlt).elim
      · exact hbody
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hlast_f 0 (by norm_num) with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      all_goals exact absurd h (by norm_num)
    · rcases hlast_f 1 (by norm_num) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by norm_num)
      · exact h
      all_goals exact absurd h (by norm_num)
    · rcases hlast_f 2 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact h
      all_goals exact absurd h (by norm_num)
    · rcases hlast_f 3 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact h
      all_goals exact absurd h (by norm_num)
    · rcases hlast_f 4 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact h
      · exact absurd h (by norm_num)
    · rcases hlast_f 5 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact absurd h (by norm_num)
      · exact h
  · intro j hj f hf
    have h := hB6 (4 * j + f) (mul_add_lt_mul (lt_of_lt_of_le hj le_self_add) hf)
    simp only [segPRel, div_K_mul_add hf, mod_K_mul_add hf] at h
    rcases h with ⟨_, hy⟩ | ⟨hge, _⟩
    · rw [dagP, add_assoc]; exact hy
    · exact (not_lt_of_ge hge hj).elim
  · intro j' hj' f hf
    have h := hB6 (4 * (nP₁ + j') + f) (mul_add_lt_mul (by simpa [nP] using hj') hf)
    rw [dagP, add_assoc]; exact h
  · intro j hj
    have h := hB7 j (le_trans hj le_self_add)
    rcases h with ⟨_, hy⟩ | ⟨hge, hy⟩
    · exact hy
    · have hjeq : j = nP₁ := le_antisymm hj hge
      rw [hjeq] at hy ⊢
      simp only [offH₁, hv₁.2.2.2.2.2.2.2.2.2.1, tsub_self] at hy ⊢
      simpa using hy
  · intro j' hj'
    have h := hB7 (nP₁ + j') (add_le_add (le_refl nP₁) hj')
    rcases h with ⟨hlt, _⟩ | ⟨_, hy⟩
    · exact (not_lt_of_ge le_self_add hlt).elim
    · rwa [add_sub_cancel_l] at hy
  · intro j hj
    have h := hB8 j (le_trans hj le_self_add)
    rcases h with ⟨_, hy⟩ | ⟨hge, hy⟩
    · exact hy
    · have hjeq : j = nP₁ := le_antisymm hj hge
      rw [hjeq] at hy ⊢
      simp only [offD₁, hv₁.2.2.2.2.2.2.2.2.2.2.1, tsub_self] at hy ⊢
      simpa using hy
  · intro j' hj'
    have h := hB8 (nP₁ + j') (add_le_add (le_refl nP₁) hj')
    rcases h with ⟨hlt, _⟩ | ⟨_, hy⟩
    · exact (not_lt_of_ge le_self_add hlt).elim
    · rwa [add_sub_cancel_l] at hy
  · intro k hk
    exact hB9 k hk

/-! ##### Right-Segment Field Extractors -/

private lemma segTRel_right {c₁ d₁ c₂ d₂ nT₁ i' : V} {y : V → V}
    (h : ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + i') + f) (y f)) :
    y 0 = dagT c₂ d₂ i' 0 ∧
    y 3 = dagT c₂ d₂ i' 3 ∧
    y 4 = dagT c₂ d₂ i' 4 ∧
    ((dagT c₂ d₂ i' 0 = 4 ∨ dagT c₂ d₂ i' 0 = 5) →
      y 1 = nT₁ + dagT c₂ d₂ i' 1 ∧ y 2 = nT₁ + dagT c₂ d₂ i' 2) ∧
    ((dagT c₂ d₂ i' 0 ≠ 4 ∧ dagT c₂ d₂ i' 0 ≠ 5) →
      y 1 = dagT c₂ d₂ i' 1 ∧ y 2 = dagT c₂ d₂ i' 2) := by
  have hf : ∀ f < 5,
      ((dagT c₂ d₂ i' 0 = 4 ∨ dagT c₂ d₂ i' 0 = 5) ∧ (f = 1 ∨ f = 2) ∧ y f = nT₁ + dagT c₂ d₂ i' f) ∨
      ((f = 0 ∨ f = 3 ∨ f = 4 ∨ (dagT c₂ d₂ i' 0 ≠ 4 ∧ dagT c₂ d₂ i' 0 ≠ 5)) ∧ y f = dagT c₂ d₂ i' f) :=
    fun f hflt => by
      have hr := h f hflt
      simp only [segTRel, div_K_mul_add hflt, mod_K_mul_add hflt, add_sub_cancel_l] at hr
      rcases hr with ⟨hlt, _⟩ | ⟨_, hbody⟩
      · exact (not_lt_of_ge le_self_add hlt).elim
      · exact hbody
  refine ⟨?_, ?_, ?_, fun ht => ⟨?_, ?_⟩, fun ht => ⟨?_, ?_⟩⟩
  · rcases hf 0 (by norm_num) with ⟨_, h1 | h1, _⟩ | ⟨_, hy⟩
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact hy
  · rcases hf 3 (by norm_num) with ⟨_, h1 | h1, _⟩ | ⟨_, hy⟩
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact hy
  · rcases hf 4 (by norm_num) with ⟨_, h1 | h1, _⟩ | ⟨_, hy⟩
    · exact absurd h1 (by norm_num)
    · exact absurd h1 (by norm_num)
    · exact hy
  · rcases hf 1 (by norm_num) with ⟨_, _, hy⟩ | ⟨h0 | h3 | h4 | ⟨hn4, hn5⟩, _⟩
    · exact hy
    · exact absurd h0 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h4 (by norm_num)
    · rcases ht with h4 | h5
      · exact (hn4 h4).elim
      · exact (hn5 h5).elim
  · rcases hf 2 (by norm_num) with ⟨_, _, hy⟩ | ⟨h0 | h3 | h4 | ⟨hn4, hn5⟩, _⟩
    · exact hy
    · exact absurd h0 (by norm_num)
    · exact absurd h3 (by norm_num)
    · exact absurd h4 (by norm_num)
    · rcases ht with h4 | h5
      · exact (hn4 h4).elim
      · exact (hn5 h5).elim
  · rcases hf 1 (by norm_num) with ⟨h4 | h5, _, _⟩ | ⟨_, hy⟩
    · exact (ht.1 h4).elim
    · exact (ht.2 h5).elim
    · exact hy
  · rcases hf 2 (by norm_num) with ⟨h4 | h5, _, _⟩ | ⟨_, hy⟩
    · exact (ht.1 h4).elim
    · exact (ht.2 h5).elim
    · exact hy

private lemma segFRel_right {c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ i' : V} {y : V → V}
    (h : ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + i') + f) (y f)) :
    let tag := dagF c₂ d₂ offF₂ i' 0
    y 0 = tag ∧ y 3 = dagF c₂ d₂ offF₂ i' 3 ∧ y 4 = nF₁ + dagF c₂ d₂ offF₂ i' 4 ∧
    y 5 = dagF c₂ d₂ offF₂ i' 5 ∧ y 6 = dagF c₂ d₂ offF₂ i' 6 ∧
    ((tag = 0 ∨ tag = 1) → y 1 = dagF c₂ d₂ offF₂ i' 1 ∧ y 2 = dagF c₂ d₂ offF₂ i' 2) ∧
    ((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) →
      y 1 = nT₁ + dagF c₂ d₂ offF₂ i' 1 ∧ y 2 = nT₁ + dagF c₂ d₂ offF₂ i' 2) ∧
    ((tag = 6 ∨ tag = 7) →
      y 1 = nF₁ + dagF c₂ d₂ offF₂ i' 1 ∧ y 2 = nF₁ + dagF c₂ d₂ offF₂ i' 2) ∧
    ((tag = 8 ∨ tag = 9) →
      y 1 = nF₁ + dagF c₂ d₂ offF₂ i' 1 ∧ y 2 = dagF c₂ d₂ offF₂ i' 2) := by
  set tag := dagF c₂ d₂ offF₂ i' 0
  have hf : ∀ f < 7,
      ((f = 0 ∨ f = 3 ∨ f = 5 ∨ f = 6) ∧ y f = dagF c₂ d₂ offF₂ i' f) ∨
      (f = 4 ∧ y f = nF₁ + dagF c₂ d₂ offF₂ i' f) ∨
      (f = 1 ∧
        (((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) ∧ y f = nT₁ + dagF c₂ d₂ offF₂ i' f) ∨
         ((tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9) ∧ y f = nF₁ + dagF c₂ d₂ offF₂ i' f) ∨
         ((tag = 0 ∨ tag = 1 ∨ 9 < tag) ∧ y f = dagF c₂ d₂ offF₂ i' f))) ∨
      (f = 2 ∧
        (((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) ∧ y f = nT₁ + dagF c₂ d₂ offF₂ i' f) ∨
         ((tag = 6 ∨ tag = 7) ∧ y f = nF₁ + dagF c₂ d₂ offF₂ i' f) ∨
         ((tag = 0 ∨ tag = 1 ∨ tag = 8 ∨ tag = 9 ∨ 9 < tag) ∧ y f = dagF c₂ d₂ offF₂ i' f))) :=
    fun f hflt => by
      have hr := h f hflt
      simp only [segFRel, div_K_mul_add hflt, mod_K_mul_add hflt, add_sub_cancel_l] at hr
      rcases hr with ⟨hlt, _⟩ | ⟨_, hbody⟩
      · exact (not_lt_of_ge le_self_add hlt).elim
      · exact hbody
  have hf1 :
      ((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) ∧ y 1 = nT₁ + dagF c₂ d₂ offF₂ i' 1) ∨
      ((tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9) ∧ y 1 = nF₁ + dagF c₂ d₂ offF₂ i' 1) ∨
      ((tag = 0 ∨ tag = 1 ∨ 9 < tag) ∧ y 1 = dagF c₂ d₂ offF₂ i' 1) := by
    rcases hf 1 (by norm_num) with ⟨h | h | h | h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    · exact absurd h (by norm_num)
  have hf2 :
      ((tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5) ∧ y 2 = nT₁ + dagF c₂ d₂ offF₂ i' 2) ∨
      ((tag = 6 ∨ tag = 7) ∧ y 2 = nF₁ + dagF c₂ d₂ offF₂ i' 2) ∨
      ((tag = 0 ∨ tag = 1 ∨ tag = 8 ∨ tag = 9 ∨ 9 < tag) ∧ y 2 = dagF c₂ d₂ offF₂ i' 2) := by
    rcases hf 2 (by norm_num) with ⟨h | h | h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, fun ht => ⟨?_, ?_⟩, fun ht => ⟨?_, ?_⟩, fun ht => ⟨?_, ?_⟩, fun ht => ⟨?_, ?_⟩⟩
  · rcases hf 0 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 3 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 4 (by norm_num) with ⟨h | h | h | h, _⟩ | ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 5 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 6 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf1 with ⟨h | h | h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, hy⟩
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · exact hy
  · rcases hf2 with ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨_, hy⟩
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · exact hy
  · rcases hf1 with ⟨_, hy⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h | h, _⟩
    · exact hy
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact (not_lt_of_ge (by norm_num) h).elim)
  · rcases hf2 with ⟨_, hy⟩ | ⟨h | h, _⟩ | ⟨h | h | h | h | h, _⟩
    · exact hy
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t | t | t <;> (rw [t] at h; exact (not_lt_of_ge (by norm_num) h).elim)
  · rcases hf1 with ⟨h | h | h | h, _⟩ | ⟨_, hy⟩ | ⟨h | h | h, _⟩
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · exact hy
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact (not_lt_of_ge (by norm_num) h).elim)
  · rcases hf2 with ⟨h | h | h | h, _⟩ | ⟨_, hy⟩ | ⟨h | h | h | h | h, _⟩
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · exact hy
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact (not_lt_of_ge (by norm_num) h).elim)
  · rcases hf1 with ⟨h | h | h | h, _⟩ | ⟨_, hy⟩ | ⟨h | h | h, _⟩
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · exact hy
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact (not_lt_of_ge (by norm_num) h).elim)
  · rcases hf2 with ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨_, hy⟩
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · rcases ht with t | t <;> (rw [t] at h; exact absurd h (by norm_num))
    · exact hy

private lemma segRRel_right {c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ e' : V} {y : V → V}
    (h : ∀ f < 8, segRRel c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ (8 * (nR₁ + e') + f) (y f)) :
    let isF := dagR c₂ d₂ offR₂ e' 0
    let kd := dagR c₂ d₂ offR₂ e' 1
    let src := dagR c₂ d₂ offR₂ e' 4
    let ts := dagT c₂ d₂ src 0
    let fs := dagF c₂ d₂ offF₂ src 0
    y 0 = isF ∧ y 1 = kd ∧ y 3 = dagR c₂ d₂ offR₂ e' 3 ∧
    (kd = 0 → y 2 = nT₁ + dagR c₂ d₂ offR₂ e' 2) ∧
    (kd ≠ 0 → y 2 = dagR c₂ d₂ offR₂ e' 2) ∧
    (isF = 0 → y 4 = nT₁ + src ∧ y 5 = nT₁ + dagR c₂ d₂ offR₂ e' 5) ∧
    (isF ≠ 0 → y 4 = nF₁ + src ∧ y 5 = nF₁ + dagR c₂ d₂ offR₂ e' 5) ∧
    (((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨ (isF ≠ 0 ∧ fs ≠ 0 ∧ fs ≠ 1)) →
      y 6 = nR₁ + dagR c₂ d₂ offR₂ e' 6) ∧
    (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨ (isF ≠ 0 ∧ (fs = 0 ∨ fs = 1))) →
      y 6 = dagR c₂ d₂ offR₂ e' 6) ∧
    (((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨
      (isF ≠ 0 ∧ (fs = 2 ∨ fs = 3 ∨ fs = 4 ∨ fs = 5 ∨ fs = 6 ∨ fs = 7))) →
      y 7 = nR₁ + dagR c₂ d₂ offR₂ e' 7) ∧
    (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨
      (isF ≠ 0 ∧ fs ≠ 2 ∧ fs ≠ 3 ∧ fs ≠ 4 ∧ fs ≠ 5 ∧ fs ≠ 6 ∧ fs ≠ 7)) →
      y 7 = dagR c₂ d₂ offR₂ e' 7) := by
  set isF := dagR c₂ d₂ offR₂ e' 0
  set kd := dagR c₂ d₂ offR₂ e' 1
  set src := dagR c₂ d₂ offR₂ e' 4
  set ts := dagT c₂ d₂ src 0
  set fs := dagF c₂ d₂ offF₂ src 0
  have hf : ∀ f < 8,
      ((f = 0 ∨ f = 1 ∨ f = 3) ∧ y f = dagR c₂ d₂ offR₂ e' f) ∨
      (f = 2 ∧ ((kd = 0 ∧ y f = nT₁ + dagR c₂ d₂ offR₂ e' f) ∨ (kd ≠ 0 ∧ y f = dagR c₂ d₂ offR₂ e' f))) ∨
      ((f = 4 ∨ f = 5) ∧ ((isF = 0 ∧ y f = nT₁ + dagR c₂ d₂ offR₂ e' f) ∨ (isF ≠ 0 ∧ y f = nF₁ + dagR c₂ d₂ offR₂ e' f))) ∨
      (f = 6 ∧
        ((((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨ (isF ≠ 0 ∧ fs ≠ 0 ∧ fs ≠ 1)) ∧ y f = nR₁ + dagR c₂ d₂ offR₂ e' f) ∨
         (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨ (isF ≠ 0 ∧ (fs = 0 ∨ fs = 1))) ∧ y f = dagR c₂ d₂ offR₂ e' f))) ∨
      (f = 7 ∧
        ((((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨
           (isF ≠ 0 ∧ (fs = 2 ∨ fs = 3 ∨ fs = 4 ∨ fs = 5 ∨ fs = 6 ∨ fs = 7))) ∧ y f = nR₁ + dagR c₂ d₂ offR₂ e' f) ∨
         (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨
           (isF ≠ 0 ∧ fs ≠ 2 ∧ fs ≠ 3 ∧ fs ≠ 4 ∧ fs ≠ 5 ∧ fs ≠ 6 ∧ fs ≠ 7)) ∧ y f = dagR c₂ d₂ offR₂ e' f))) :=
    fun f hflt => by
      have hr := h f hflt
      simp only [segRRel, div_K_mul_add hflt, mod_K_mul_add hflt, add_sub_cancel_l] at hr
      rcases hr with ⟨hlt, _⟩ | ⟨_, hbody⟩
      · exact (not_lt_of_ge le_self_add hlt).elim
      · exact hbody
  have hf2 : (kd = 0 ∧ y 2 = nT₁ + dagR c₂ d₂ offR₂ e' 2) ∨ (kd ≠ 0 ∧ y 2 = dagR c₂ d₂ offR₂ e' 2) := by
    rcases hf 2 (by norm_num) with ⟨h | h | h, _⟩ | ⟨_, h⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    all_goals exact absurd h (by norm_num)
  have hf4 : (isF = 0 ∧ y 4 = nT₁ + src) ∨ (isF ≠ 0 ∧ y 4 = nF₁ + src) := by
    rcases hf 4 (by norm_num) with ⟨h | h | h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    all_goals exact absurd h (by norm_num)
  have hf5 : (isF = 0 ∧ y 5 = nT₁ + dagR c₂ d₂ offR₂ e' 5) ∨ (isF ≠ 0 ∧ y 5 = nF₁ + dagR c₂ d₂ offR₂ e' 5) := by
    rcases hf 5 (by norm_num) with ⟨h | h | h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    all_goals exact absurd h (by norm_num)
  have hf6 :
      (((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨ (isF ≠ 0 ∧ fs ≠ 0 ∧ fs ≠ 1)) ∧ y 6 = nR₁ + dagR c₂ d₂ offR₂ e' 6) ∨
      (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨ (isF ≠ 0 ∧ (fs = 0 ∨ fs = 1))) ∧ y 6 = dagR c₂ d₂ offR₂ e' 6) := by
    rcases hf 6 (by norm_num) with ⟨h | h | h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    · exact absurd h (by norm_num)
  have hf7 :
      (((isF = 0 ∧ (ts = 4 ∨ ts = 5)) ∨
        (isF ≠ 0 ∧ (fs = 2 ∨ fs = 3 ∨ fs = 4 ∨ fs = 5 ∨ fs = 6 ∨ fs = 7))) ∧ y 7 = nR₁ + dagR c₂ d₂ offR₂ e' 7) ∨
      (((isF = 0 ∧ ts ≠ 4 ∧ ts ≠ 5) ∨
        (isF ≠ 0 ∧ fs ≠ 2 ∧ fs ≠ 3 ∧ fs ≠ 4 ∧ fs ≠ 5 ∧ fs ≠ 6 ∧ fs ≠ 7)) ∧ y 7 = dagR c₂ d₂ offR₂ e' 7) := by
    rcases hf 7 (by norm_num) with ⟨h | h | h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
  refine ⟨?_, ?_, ?_,
    fun h0 => by rcases hf2 with ⟨_, hy⟩ | ⟨hn, _⟩; exact hy; exact (hn h0).elim,
    fun hn => by rcases hf2 with ⟨h0, _⟩ | ⟨_, hy⟩; exact (hn h0).elim; exact hy,
    fun h0 => ⟨by rcases hf4 with ⟨_, hy⟩ | ⟨hn, _⟩; exact hy; exact (hn h0).elim,
               by rcases hf5 with ⟨_, hy⟩ | ⟨hn, _⟩; exact hy; exact (hn h0).elim⟩,
    fun hn => ⟨by rcases hf4 with ⟨h0, _⟩ | ⟨_, hy⟩; exact (hn h0).elim; exact hy,
               by rcases hf5 with ⟨h0, _⟩ | ⟨_, hy⟩; exact (hn h0).elim; exact hy⟩,
    fun hc => by
      rcases hf6 with ⟨_, hy⟩ | ⟨hc', _⟩
      · exact hy
      · exfalso
        rcases hc with ⟨h0, h4 | h5⟩ | ⟨hn, h0, h1⟩ <;> rcases hc' with ⟨h0', hn4, hn5⟩ | ⟨hn', h0' | h1'⟩
        all_goals first | exact hn4 h4 | exact hn5 h5 | exact hn' h0 | exact hn h0' | exact h0 h0' | exact h1 h1',
    fun hc => by
      rcases hf6 with ⟨hc', _⟩ | ⟨_, hy⟩
      · exfalso
        rcases hc' with ⟨h0, h4 | h5⟩ | ⟨hn, h0, h1⟩ <;> rcases hc with ⟨h0', hn4, hn5⟩ | ⟨hn', h0' | h1'⟩
        all_goals first | exact hn4 h4 | exact hn5 h5 | exact hn' h0 | exact hn h0' | exact h0 h0' | exact h1 h1'
      · exact hy,
    fun hc => by
      rcases hf7 with ⟨_, hy⟩ | ⟨hc', _⟩
      · exact hy
      · exfalso
        rcases hc with ⟨h0, h4 | h5⟩ | ⟨hn, hf_c⟩ <;> rcases hc' with ⟨h0', hn4, hn5⟩ | ⟨hn', hn2, hn3, hn4, hn5, hn6, hn7⟩
        · exact hn4 h4
        · exact hn' h0
        · exact hn5 h5
        · exact hn' h0
        · exact hn h0'
        · rcases hf_c with h2 | h3 | h4 | h5 | h6 | h7
          · exact hn2 h2
          · exact hn3 h3
          · exact hn4 h4
          · exact hn5 h5
          · exact hn6 h6
          · exact hn7 h7,
    fun hc => by
      rcases hf7 with ⟨hc', _⟩ | ⟨_, hy⟩
      · exfalso
        rcases hc' with ⟨h0, h4 | h5⟩ | ⟨hn, hf_c⟩ <;> rcases hc with ⟨h0', hn4, hn5⟩ | ⟨hn', hn2, hn3, hn4, hn5, hn6, hn7⟩
        · exact hn4 h4
        · exact hn' h0
        · exact hn5 h5
        · exact hn' h0
        · exact hn h0'
        · rcases hf_c with h2 | h3 | h4 | h5 | h6 | h7
          · exact hn2 h2
          · exact hn3 h3
          · exact hn4 h4
          · exact hn5 h5
          · exact hn6 h6
          · exact hn7 h7
      · exact hy⟩
  · rcases hf 0 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 1 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 3 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)

private lemma segPRel_right {c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ j' : V} {y : V → V}
    (h : ∀ f < 4, segPRel c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ (4 * (nP₁ + j') + f) (y f)) :
    y 0 = dagP c₂ d₂ offP₂ j' 0 ∧
    y 1 = nP₁ + dagP c₂ d₂ offP₂ j' 1 ∧
    y 3 = dagP c₂ d₂ offP₂ j' 3 ∧
    (dagP c₂ d₂ offP₂ j' 3 = 0 → y 2 = nT₁ + dagP c₂ d₂ offP₂ j' 2) ∧
    (dagP c₂ d₂ offP₂ j' 3 ≠ 0 → y 2 = nF₁ + dagP c₂ d₂ offP₂ j' 2) := by
  have hf : ∀ f < 4,
      ((f = 0 ∨ f = 3) ∧ y f = dagP c₂ d₂ offP₂ j' f) ∨
      (f = 1 ∧ y f = nP₁ + dagP c₂ d₂ offP₂ j' f) ∨
      (f = 2 ∧ ((dagP c₂ d₂ offP₂ j' 3 = 0 ∧ y f = nT₁ + dagP c₂ d₂ offP₂ j' f) ∨
                (dagP c₂ d₂ offP₂ j' 3 ≠ 0 ∧ y f = nF₁ + dagP c₂ d₂ offP₂ j' f))) :=
    fun f hflt => by
      have hr := h f hflt
      simp only [segPRel, div_K_mul_add hflt, mod_K_mul_add hflt, add_sub_cancel_l] at hr
      rcases hr with ⟨hlt, _⟩ | ⟨_, hbody⟩
      · exact (not_lt_of_ge le_self_add hlt).elim
      · exact hbody
  have hf2 :
      (dagP c₂ d₂ offP₂ j' 3 = 0 ∧ y 2 = nT₁ + dagP c₂ d₂ offP₂ j' 2) ∨
      (dagP c₂ d₂ offP₂ j' 3 ≠ 0 ∧ y 2 = nF₁ + dagP c₂ d₂ offP₂ j' 2) := by
    rcases hf 2 (by norm_num) with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
  refine ⟨?_, ?_, ?_,
    fun h0 => by rcases hf2 with ⟨_, hy⟩ | ⟨hn, _⟩; exact hy; exact (hn h0).elim,
    fun hn => by rcases hf2 with ⟨h0, _⟩ | ⟨_, hy⟩; exact (hn h0).elim; exact hy⟩
  · rcases hf 0 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 1 (by norm_num) with ⟨h | h, _⟩ | ⟨_, hy⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact hy
    · exact absurd h (by norm_num)
  · rcases hf 3 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)

private lemma segSRel_right {c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
    newForm lastS₁ lastS₂ conclP₁ conclP₂ i' : V} {y : V → V}
    (hi' : i' < nS₂)
    (h : ∀ f < 6, segSRel c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
      newForm lastS₁ lastS₂ conclP₁ conclP₂ (6 * (nS₁ + i') + f) (y f)) :
    let ru := dagS c₂ d₂ offS₂ i' 1
    y 0 = nF₁ + dagS c₂ d₂ offS₂ i' 0 ∧
    y 1 = ru ∧
    ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 5 ∨ ru = 7) → y 2 = dagS c₂ d₂ offS₂ i' 2) ∧
    ((ru = 4 ∨ ru = 6 ∨ ru = 8) → y 2 = nR₁ + dagS c₂ d₂ offS₂ i' 2) ∧
    ((ru = 9 ∨ ru = 10 ∨ ru = 11) → y 2 = nS₁ + dagS c₂ d₂ offS₂ i' 2) ∧
    ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5 ∨ ru = 6) → y 3 = dagS c₂ d₂ offS₂ i' 3) ∧
    (ru = 7 → y 3 = nP₁ + dagS c₂ d₂ offS₂ i' 3) ∧
    ((ru = 8 ∨ ru = 10) → y 3 = nR₁ + dagS c₂ d₂ offS₂ i' 3) ∧
    ((ru = 9 ∨ ru = 11) → y 3 = nS₁ + dagS c₂ d₂ offS₂ i' 3) ∧
    (ru = 11 → y 4 = nP₁ + dagS c₂ d₂ offS₂ i' 4 ∧ y 5 = nP₁ + dagS c₂ d₂ offS₂ i' 5) ∧
    (ru ≠ 11 → y 4 = dagS c₂ d₂ offS₂ i' 4 ∧ y 5 = dagS c₂ d₂ offS₂ i' 5) := by
  set ru := dagS c₂ d₂ offS₂ i' 1
  have hf : ∀ f < 6,
      (f = 0 ∧ y f = nF₁ + dagS c₂ d₂ offS₂ i' f) ∨
      (f = 1 ∧ y f = dagS c₂ d₂ offS₂ i' f) ∨
      (f = 2 ∧
        (((ru = 4 ∨ ru = 6 ∨ ru = 8) ∧ y f = nR₁ + dagS c₂ d₂ offS₂ i' f) ∨
         ((ru = 9 ∨ ru = 10 ∨ ru = 11) ∧ y f = nS₁ + dagS c₂ d₂ offS₂ i' f) ∨
         ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 5 ∨ ru = 7 ∨ 11 < ru) ∧ y f = dagS c₂ d₂ offS₂ i' f))) ∨
      (f = 3 ∧
        ((ru = 7 ∧ y f = nP₁ + dagS c₂ d₂ offS₂ i' f) ∨
         ((ru = 8 ∨ ru = 10) ∧ y f = nR₁ + dagS c₂ d₂ offS₂ i' f) ∨
         ((ru = 9 ∨ ru = 11) ∧ y f = nS₁ + dagS c₂ d₂ offS₂ i' f) ∨
         ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5 ∨ ru = 6 ∨ 11 < ru) ∧ y f = dagS c₂ d₂ offS₂ i' f))) ∨
      ((f = 4 ∨ f = 5) ∧ ((ru = 11 ∧ y f = nP₁ + dagS c₂ d₂ offS₂ i' f) ∨ (ru ≠ 11 ∧ y f = dagS c₂ d₂ offS₂ i' f))) :=
    fun f hflt => by
      have hr := h f hflt
      simp only [segSRel, div_K_mul_add hflt, mod_K_mul_add hflt, add_sub_cancel_l] at hr
      rcases hr with ⟨hlt, _⟩ | ⟨_, _, hbody⟩ | ⟨heq, _⟩
      · exact (not_lt_of_ge le_self_add hlt).elim
      · exact hbody
      · exact (ne_of_lt (by simpa using hi' : nS₁ + i' < nS₁ + nS₂) heq).elim
  have hf2 :
      ((ru = 4 ∨ ru = 6 ∨ ru = 8) ∧ y 2 = nR₁ + dagS c₂ d₂ offS₂ i' 2) ∨
      ((ru = 9 ∨ ru = 10 ∨ ru = 11) ∧ y 2 = nS₁ + dagS c₂ d₂ offS₂ i' 2) ∨
      ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 5 ∨ ru = 7 ∨ 11 < ru) ∧ y 2 = dagS c₂ d₂ offS₂ i' 2) := by
    rcases hf 2 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h | h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    all_goals exact absurd h (by norm_num)
  have hf3 :
      (ru = 7 ∧ y 3 = nP₁ + dagS c₂ d₂ offS₂ i' 3) ∨
      ((ru = 8 ∨ ru = 10) ∧ y 3 = nR₁ + dagS c₂ d₂ offS₂ i' 3) ∨
      ((ru = 9 ∨ ru = 11) ∧ y 3 = nS₁ + dagS c₂ d₂ offS₂ i' 3) ∨
      ((ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3 ∨ ru = 4 ∨ ru = 5 ∨ ru = 6 ∨ 11 < ru) ∧ y 3 = dagS c₂ d₂ offS₂ i' 3) := by
    rcases hf 3 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h | h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    all_goals exact absurd h (by norm_num)
  have hf4 : (ru = 11 ∧ y 4 = nP₁ + dagS c₂ d₂ offS₂ i' 4) ∨ (ru ≠ 11 ∧ y 4 = dagS c₂ d₂ offS₂ i' 4) := by
    rcases hf 4 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
  have hf5 : (ru = 11 ∧ y 5 = nP₁ + dagS c₂ d₂ offS₂ i' 5) ∨ (ru ≠ 11 ∧ y 5 = dagS c₂ d₂ offS₂ i' 5) := by
    rcases hf 5 (by norm_num) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h11 => ⟨by rcases hf4 with ⟨_, hy⟩ | ⟨hn, _⟩; exact hy; exact (hn h11).elim,
                by rcases hf5 with ⟨_, hy⟩ | ⟨hn, _⟩; exact hy; exact (hn h11).elim⟩,
    fun hn => ⟨by rcases hf4 with ⟨h11, _⟩ | ⟨_, hy⟩; exact (hn h11).elim; exact hy,
               by rcases hf5 with ⟨h11, _⟩ | ⟨_, hy⟩; exact (hn h11).elim; exact hy⟩⟩
  · rcases hf 0 (by norm_num) with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩
    · exact hy
    all_goals exact absurd h (by norm_num)
  · rcases hf 1 (by norm_num) with ⟨h, _⟩ | ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩
    · exact absurd h (by norm_num)
    · exact hy
    all_goals exact absurd h (by norm_num)
  · intro hru
    rcases hf2 with ⟨h | h | h, _⟩ | ⟨h | h | h, _⟩ | ⟨_, hy⟩
    · rcases hru with r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · exact hy
  · intro hru
    rcases hf2 with ⟨_, hy⟩ | ⟨h | h | h, _⟩ | ⟨h | h | h | h | h | h | h, _⟩
    · exact hy
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact (not_lt_of_ge (by norm_num) h).elim)
  · intro hru
    rcases hf2 with ⟨h | h | h, _⟩ | ⟨_, hy⟩ | ⟨h | h | h | h | h | h | h, _⟩
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · exact hy
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r <;> (rw [r] at h; exact (not_lt_of_ge (by norm_num) h).elim)
  · intro hru
    rcases hf3 with ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨_, hy⟩
    · rcases hru with r | r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r | r | r | r | r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · exact hy
  · intro hru
    rcases hf3 with ⟨_, hy⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h | h | h | h | h | h | h, _⟩
    · exact hy
    all_goals rw [hru] at h; exact absurd h (by norm_num)
  · intro hru
    rcases hf3 with ⟨h, _⟩ | ⟨_, hy⟩ | ⟨h | h, _⟩ | ⟨h | h | h | h | h | h | h | h, _⟩
    · rcases hru with r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · exact hy
    all_goals rcases hru with r | r <;> (rw [r] at h; exact absurd h (by norm_num))
  · intro hru
    rcases hf3 with ⟨h, _⟩ | ⟨h | h, _⟩ | ⟨_, hy⟩ | ⟨h | h | h | h | h | h | h | h, _⟩
    · rcases hru with r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · rcases hru with r | r <;> (rw [r] at h; exact absurd h (by norm_num))
    · exact hy
    all_goals rcases hru with r | r <;> (rw [r] at h; exact absurd h (by norm_num))

/-! ##### Left-Inclusion Preservation Lemmas -/

private lemma isBallBodyV_left {c₁ d₁ c d nT₁ nF₁ nT nF offF₁ offF body : V}
    (hb : body < nF₁) (hnT : nT₁ ≤ nT) (hnF : nF₁ ≤ nF)
    (hT : ∀ i < nT₁, ∀ f < 5, dagT c d i f = dagT c₁ d₁ i f)
    (hF : ∀ i < nF₁, ∀ f < 7, dagF c d offF i f = dagF c₁ d₁ offF₁ i f)
    (hFS : ∀ i < nF₁, FormStructOkV c₁ d₁ nT₁ nF₁ offF₁ i) :
    IsBallBodyV c₁ d₁ nT₁ nF₁ offF₁ body ↔ IsBallBodyV c d nT nF offF body := by
  constructor
  · rintro ⟨ht7, ha1, ha2, hfl5, hsr, hpr, ht1, ht2, htt, hta, htp⟩
    refine ⟨by rw [hF body hb 0 (by norm_num)]; exact ht7,
      by rw [hF body hb 1 (by norm_num)]; exact lt_of_lt_of_le ha1 hnF,
      by rw [hF body hb 2 (by norm_num)]; exact lt_of_lt_of_le ha2 hnF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hF body hb 1 (by norm_num), hF _ ha1 0 (by norm_num)]; exact hfl5
    · rw [hF body hb 2 (by norm_num), hF _ ha2 5 (by norm_num)]; exact hsr
    · rw [hF body hb 2 (by norm_num), hF _ ha2 6 (by norm_num)]; exact hpr
    · rw [hF body hb 1 (by norm_num), hF _ ha1 1 (by norm_num)]; exact lt_of_lt_of_le ht1 hnT
    · rw [hF body hb 1 (by norm_num), hF _ ha1 2 (by norm_num)]; exact lt_of_lt_of_le ht2 hnT
    · rw [hF body hb 1 (by norm_num), hF _ ha1 1 (by norm_num), hT _ ht1 0 (by norm_num)]; exact htt
    · rw [hF body hb 1 (by norm_num), hF _ ha1 1 (by norm_num), hT _ ht1 1 (by norm_num)]; exact hta
    · rw [hF body hb 1 (by norm_num), hF _ ha1 2 (by norm_num), hT _ ht2 4 (by norm_num)]; exact htp
  · rintro ⟨ht7, _, _, hfl5, hsr, hpr, _, _, htt, hta, htp⟩
    rw [hF body hb 0 (by norm_num)] at ht7
    have hbody := hFS body hb
    have h12 : dagF c₁ d₁ offF₁ body 1 < nF₁ ∧ dagF c₁ d₁ offF₁ body 2 < nF₁ := by
      rcases hbody.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [ht7] at h; exact absurd h (by norm_num))
                      | exact ⟨lt_trans h1 hb, lt_trans h2 hb⟩
    rw [hF body hb 1 (by norm_num), hF _ h12.1 0 (by norm_num)] at hfl5
    have hfl := hFS _ h12.1
    have ht12 : dagF c₁ d₁ offF₁ (dagF c₁ d₁ offF₁ body 1) 1 < nT₁ ∧
        dagF c₁ d₁ offF₁ (dagF c₁ d₁ offF₁ body 1) 2 < nT₁ := by
      rcases hfl.2.2 with ⟨h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [hfl5] at h; exact absurd h (by norm_num)) | exact ⟨h1, h2⟩
    rw [hF body hb 2 (by norm_num), hF _ h12.2 5 (by norm_num)] at hsr
    rw [hF body hb 2 (by norm_num), hF _ h12.2 6 (by norm_num)] at hpr
    rw [hF body hb 1 (by norm_num), hF _ h12.1 1 (by norm_num), hT _ ht12.1 0 (by norm_num)] at htt
    rw [hF body hb 1 (by norm_num), hF _ h12.1 1 (by norm_num), hT _ ht12.1 1 (by norm_num)] at hta
    rw [hF body hb 1 (by norm_num), hF _ h12.1 2 (by norm_num), hT _ ht12.2 4 (by norm_num)] at htp
    exact ⟨ht7, h12.1, h12.2, hfl5, hsr, hpr, ht12.1, ht12.2, htt, hta, htp⟩

private lemma isBexBodyV_left {c₁ d₁ c d nT₁ nF₁ nT nF offF₁ offF body : V}
    (hb : body < nF₁) (hnT : nT₁ ≤ nT) (hnF : nF₁ ≤ nF)
    (hT : ∀ i < nT₁, ∀ f < 5, dagT c d i f = dagT c₁ d₁ i f)
    (hF : ∀ i < nF₁, ∀ f < 7, dagF c d offF i f = dagF c₁ d₁ offF₁ i f)
    (hFS : ∀ i < nF₁, FormStructOkV c₁ d₁ nT₁ nF₁ offF₁ i) :
    IsBexBodyV c₁ d₁ nT₁ nF₁ offF₁ body ↔ IsBexBodyV c d nT nF offF body := by
  constructor
  · rintro ⟨ht6, ha1, ha2, hfl4, hsr, hpr, ht1, ht2, htt, hta, htp⟩
    refine ⟨by rw [hF body hb 0 (by norm_num)]; exact ht6,
      by rw [hF body hb 1 (by norm_num)]; exact lt_of_lt_of_le ha1 hnF,
      by rw [hF body hb 2 (by norm_num)]; exact lt_of_lt_of_le ha2 hnF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hF body hb 1 (by norm_num), hF _ ha1 0 (by norm_num)]; exact hfl4
    · rw [hF body hb 2 (by norm_num), hF _ ha2 5 (by norm_num)]; exact hsr
    · rw [hF body hb 2 (by norm_num), hF _ ha2 6 (by norm_num)]; exact hpr
    · rw [hF body hb 1 (by norm_num), hF _ ha1 1 (by norm_num)]; exact lt_of_lt_of_le ht1 hnT
    · rw [hF body hb 1 (by norm_num), hF _ ha1 2 (by norm_num)]; exact lt_of_lt_of_le ht2 hnT
    · rw [hF body hb 1 (by norm_num), hF _ ha1 1 (by norm_num), hT _ ht1 0 (by norm_num)]; exact htt
    · rw [hF body hb 1 (by norm_num), hF _ ha1 1 (by norm_num), hT _ ht1 1 (by norm_num)]; exact hta
    · rw [hF body hb 1 (by norm_num), hF _ ha1 2 (by norm_num), hT _ ht2 4 (by norm_num)]; exact htp
  · rintro ⟨ht6, _, _, hfl4, hsr, hpr, _, _, htt, hta, htp⟩
    rw [hF body hb 0 (by norm_num)] at ht6
    have hbody := hFS body hb
    have h12 : dagF c₁ d₁ offF₁ body 1 < nF₁ ∧ dagF c₁ d₁ offF₁ body 2 < nF₁ := by
      rcases hbody.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [ht6] at h; exact absurd h (by norm_num))
                      | exact ⟨lt_trans h1 hb, lt_trans h2 hb⟩
    rw [hF body hb 1 (by norm_num), hF _ h12.1 0 (by norm_num)] at hfl4
    have hfl := hFS _ h12.1
    have ht12 : dagF c₁ d₁ offF₁ (dagF c₁ d₁ offF₁ body 1) 1 < nT₁ ∧
        dagF c₁ d₁ offF₁ (dagF c₁ d₁ offF₁ body 1) 2 < nT₁ := by
      rcases hfl.2.2 with ⟨h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [hfl4] at h; exact absurd h (by norm_num)) | exact ⟨h1, h2⟩
    rw [hF body hb 2 (by norm_num), hF _ h12.2 5 (by norm_num)] at hsr
    rw [hF body hb 2 (by norm_num), hF _ h12.2 6 (by norm_num)] at hpr
    rw [hF body hb 1 (by norm_num), hF _ h12.1 1 (by norm_num), hT _ ht12.1 0 (by norm_num)] at htt
    rw [hF body hb 1 (by norm_num), hF _ h12.1 1 (by norm_num), hT _ ht12.1 1 (by norm_num)] at hta
    rw [hF body hb 1 (by norm_num), hF _ h12.1 2 (by norm_num), hT _ ht12.2 4 (by norm_num)] at htp
    exact ⟨ht6, h12.1, h12.2, hfl4, hsr, hpr, ht12.1, ht12.2, htt, hta, htp⟩

private lemma formStructOkV_left {c₁ d₁ c d nT₁ nF₁ nT nF offF₁ offF i : V}
    (hi : i < nF₁) (hnT : nT₁ ≤ nT) (hnF : nF₁ ≤ nF)
    (hT : ∀ j < nT₁, ∀ f < 5, dagT c d j f = dagT c₁ d₁ j f)
    (hF : ∀ j < nF₁, ∀ f < 7, dagF c d offF j f = dagF c₁ d₁ offF₁ j f)
    (hFS : ∀ j < nF₁, FormStructOkV c₁ d₁ nT₁ nF₁ offF₁ j) :
    FormStructOkV c d nT nF offF i := by
  have h := hFS i hi
  simp only [FormStructOkV, hF i hi 0 (by norm_num), hF i hi 1 (by norm_num),
    hF i hi 2 (by norm_num), hF i hi 3 (by norm_num), hF i hi 4 (by norm_num),
    hF i hi 5 (by norm_num), hF i hi 6 (by norm_num)]
  refine ⟨le_trans h.1 hnF, lt_of_lt_of_le h.2.1 hnF, ?_⟩
  rcases h.2.2 with h0 | ⟨ht, h1, h2, hsr, hpr, hm1, hm2⟩ |
      ⟨ht, h1, h2, hb1, hb2, hm1, hm2⟩ | ⟨ht, h1, ha2, hb1, hq⟩ | ⟨ht, h1, ha2, hb1, hq⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨ht, lt_of_lt_of_le h1 hnT, lt_of_lt_of_le h2 hnT, hsr, hpr,
      by rw [hT _ h1 3 (by norm_num)]; exact hm1, by rw [hT _ h2 3 (by norm_num)]; exact hm2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ht, h1, h2,
      by rw [hF _ (lt_trans h1 hi) 3 (by norm_num)]; exact hb1,
      by rw [hF _ (lt_trans h2 hi) 3 (by norm_num)]; exact hb2,
      by rw [hF _ (lt_trans h1 hi) 5 (by norm_num), hF _ (lt_trans h2 hi) 5 (by norm_num)]; exact hm1,
      by rw [hF _ (lt_trans h1 hi) 6 (by norm_num), hF _ (lt_trans h2 hi) 6 (by norm_num)]; exact hm2⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, h1, ha2,
      by rw [hF _ (lt_trans h1 hi) 3 (by norm_num)]; exact hb1, ?_⟩)))
    rw [← isBallBodyV_left (lt_trans h1 hi) hnT hnF hT hF hFS,
      hF _ (lt_trans h1 hi) 6 (by norm_num)]
    exact hq
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, h1, ha2,
      by rw [hF _ (lt_trans h1 hi) 3 (by norm_num)]; exact hb1, ?_⟩)))
    rw [← isBexBodyV_left (lt_trans h1 hi) hnT hnF hT hF hFS,
      hF _ (lt_trans h1 hi) 5 (by norm_num)]
    exact hq

private lemma formNegOkV_left {c₁ d₁ c d nF₁ nF offF₁ offF i : V}
    (hi : i < nF₁) (hnF : nF₁ ≤ nF)
    (hF : ∀ j < nF₁, ∀ f < 7, dagF c d offF j f = dagF c₁ d₁ offF₁ j f)
    (h : FormNegOkV c₁ d₁ nF₁ offF₁ i) :
    FormNegOkV c d nF offF i := by
  simp only [FormNegOkV, hF i hi 0 (by norm_num), hF i hi 1 (by norm_num),
    hF i hi 2 (by norm_num), hF i hi 3 (by norm_num), hF i hi 4 (by norm_num),
    hF i hi 5 (by norm_num), hF i hi 6 (by norm_num)]
  have hn := h.1
  rw [hF _ hn 4 (by norm_num), hF _ hn 3 (by norm_num), hF _ hn 5 (by norm_num),
    hF _ hn 6 (by norm_num), hF _ hn 0 (by norm_num), hF _ hn 1 (by norm_num),
    hF _ hn 2 (by norm_num)]
  refine ⟨lt_of_lt_of_le hn hnF, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  rcases h.2.2.2.2.2 with h0 | h1 | h2 | h3 | h4 | h5 |
      ⟨ht, hnt, h1, h2, ha1, ha2⟩ | ⟨ht, hnt, h1, h2, ha1, ha2⟩ |
      ⟨ht, hnt, h1, ha1⟩ | ⟨ht, hnt, h1, ha1⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt,
      lt_of_lt_of_le h1 hnF, lt_of_lt_of_le h2 hnF,
      by rw [hF _ h1 4 (by norm_num)]; exact ha1,
      by rw [hF _ h2 4 (by norm_num)]; exact ha2⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt,
      lt_of_lt_of_le h1 hnF, lt_of_lt_of_le h2 hnF,
      by rw [hF _ h1 4 (by norm_num)]; exact ha1,
      by rw [hF _ h2 4 (by norm_num)]; exact ha2⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt,
      lt_of_lt_of_le h1 hnF, by rw [hF _ h1 4 (by norm_num)]; exact ha1⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hnt,
      lt_of_lt_of_le h1 hnF, by rw [hF _ h1 4 (by norm_num)]; exact ha1⟩))))))))

private lemma rwRecOkV_left {c₁ d₁ c d nT₁ nF₁ nR₁ nT nF offF₁ offR₁ offF offR e : V}
    (he : e < nR₁) (hnT : nT₁ ≤ nT) (hnF : nF₁ ≤ nF)
    (hT : ∀ j < nT₁, ∀ f < 5, dagT c d j f = dagT c₁ d₁ j f)
    (hF : ∀ j < nF₁, ∀ f < 7, dagF c d offF j f = dagF c₁ d₁ offF₁ j f)
    (hR : ∀ j < nR₁, ∀ f < 8, dagR c d offR j f = dagR c₁ d₁ offR₁ j f)
    (h : RwRecOkV c₁ d₁ nT₁ nF₁ offF₁ offR₁ e) :
    RwRecOkV c d nT nF offF offR e := by
  have hrc : ∀ {w k ti dep s dt ch}, ch < e →
      RwChildMatchV c₁ d₁ offR₁ w k ti dep s dt ch → RwChildMatchV c d offR w k ti dep s dt ch :=
    fun hch hm => by
      simp only [RwChildMatchV, hR _ (lt_trans hch he) 0 (by norm_num),
        hR _ (lt_trans hch he) 1 (by norm_num), hR _ (lt_trans hch he) 2 (by norm_num),
        hR _ (lt_trans hch he) 3 (by norm_num), hR _ (lt_trans hch he) 4 (by norm_num),
        hR _ (lt_trans hch he) 5 (by norm_num)]
      exact hm
  simp only [RwRecOkV, hR e he 0 (by norm_num), hR e he 1 (by norm_num),
    hR e he 2 (by norm_num), hR e he 3 (by norm_num), hR e he 4 (by norm_num),
    hR e he 5 (by norm_num), hR e he 6 (by norm_num), hR e he 7 (by norm_num)]
  refine ⟨h.1, le_trans h.2.1 hnF, ?_, ?_⟩
  · rcases h.2.2.1 with ⟨hk, ht, hmb⟩ | hne
    · exact Or.inl ⟨hk, lt_of_lt_of_le ht hnT, by rw [hT _ ht 3 (by norm_num)]; exact hmb⟩
    · exact Or.inr hne
  · rcases h.2.2.2 with ⟨his, hs, hd, hbody⟩ | ⟨his, hs, hd, hkd, htag, hbody⟩
    · left
      refine ⟨his, lt_of_lt_of_le hs hnT, lt_of_lt_of_le hd hnT, ?_⟩
      rw [hT _ hs 0 (by norm_num), hT _ hs 1 (by norm_num), hT _ hs 2 (by norm_num),
        hT _ hd 0 (by norm_num), hT _ hd 1 (by norm_num), hT _ hd 2 (by norm_num)]
      rcases hbody with h0 | ⟨ht2, hc1, hc2, h0 | ⟨hk1, ⟨heq, htd, h1, h2, ht10, ht11, ht20⟩ | hne⟩ | h23⟩ |
          h3 | ⟨ht45, htd, hc1, hc2, hm1, hm2⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨ht2, hc1, hc2, Or.inl h0⟩)
      · exact Or.inr (Or.inl ⟨ht2, hc1, hc2, Or.inr (Or.inl ⟨hk1, Or.inl ⟨heq, htd,
          lt_of_lt_of_le h1 hnT, lt_of_lt_of_le h2 hnT,
          by rw [hT _ h1 0 (by norm_num)]; exact ht10,
          by rw [hT _ h1 1 (by norm_num)]; exact ht11,
          by rw [hT _ h2 0 (by norm_num)]; exact ht20⟩⟩)⟩)
      · exact Or.inr (Or.inl ⟨ht2, hc1, hc2, Or.inr (Or.inl ⟨hk1, Or.inr hne⟩)⟩)
      · exact Or.inr (Or.inl ⟨ht2, hc1, hc2, Or.inr (Or.inr h23)⟩)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨ht45, htd, hc1, hc2, hrc hc1 hm1, hrc hc2 hm2⟩))
    · right
      refine ⟨his, lt_of_lt_of_le hs hnF, lt_of_lt_of_le hd hnF, ?_⟩
      rw [hF _ hs 0 (by norm_num), hF _ hs 1 (by norm_num), hF _ hs 2 (by norm_num),
        hF _ hs 3 (by norm_num), hF _ hd 0 (by norm_num), hF _ hd 1 (by norm_num),
        hF _ hd 2 (by norm_num), hF _ hd 3 (by norm_num)]
      refine ⟨hkd, htag, ?_⟩
      rcases hbody with h0 | ⟨ht, hc1, hc2, hm1, hm2⟩ | ⟨ht, hc1, hc2, hm1, hm2⟩ | ⟨ht, hc1, hc2, hm1⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨ht, hc1, hc2, hrc hc1 hm1, hrc hc2 hm2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨ht, hc1, hc2, hrc hc1 hm1, hrc hc2 hm2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ht, hc1, hc2, hrc hc1 hm1⟩))

private lemma parseRecOkV_left {c₁ d₁ c d nT₁ nF₁ nP₁ nT nF nP offF₁ offP₁ offF offP j : V}
    (hj : j < nP₁) (hnT : nT₁ ≤ nT) (hnF : nF₁ ≤ nF) (hnP : nP₁ ≤ nP)
    (hT : ∀ k < nT₁, ∀ f < 5, dagT c d k f = dagT c₁ d₁ k f)
    (hF : ∀ k < nF₁, ∀ f < 7, dagF c d offF k f = dagF c₁ d₁ offF₁ k f)
    (hP : ∀ k < nP₁, ∀ f < 4, dagP c d offP k f = dagP c₁ d₁ offP₁ k f)
    (h : ParseRecOkV c₁ d₁ nT₁ nF₁ nP₁ offF₁ offP₁ j) :
    ParseRecOkV c d nT nF nP offF offP j := by
  simp only [ParseRecOkV, hP j hj 0 (by norm_num), hP j hj 1 (by norm_num),
    hP j hj 2 (by norm_num), hP j hj 3 (by norm_num)]
  refine ⟨h.1, le_trans h.2.1 hnP, ?_⟩
  rcases h.2.2 with ⟨his, hn, hbody⟩ | ⟨his, hn, hbody⟩
  · left
    refine ⟨his, lt_of_lt_of_le hn hnT, ?_⟩
    rw [hT _ hn 0 (by norm_num), hT _ hn 1 (by norm_num), hT _ hn 2 (by norm_num)]
    rcases hbody with h1 | h2 | h5 | ⟨ht6, hj1, hf1, he1, htn, hn1, h10, h11⟩ |
        ⟨ht34, hj1, hf1, he1lt, hf2, he2, htn, ha1, ha2⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht6, lt_of_lt_of_le hj1 hnP,
        by rw [hP _ hj1 3 (by norm_num)]; exact hf1,
        by rw [hP _ hj1 1 (by norm_num)]; exact he1,
        htn,
        by rw [hP _ hj1 2 (by norm_num)]; exact lt_of_lt_of_le hn1 hnT,
        by rw [hP _ hj1 2 (by norm_num), hT _ hn1 0 (by norm_num)]; exact h10,
        by rw [hP _ hj1 2 (by norm_num), hT _ hn1 1 (by norm_num)]; exact h11⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ht34, lt_of_lt_of_le hj1 hnP, ?_, ?_, ?_, ?_, htn, ?_, ?_⟩)))
      · rw [hP _ hj1 3 (by norm_num)]; exact hf1
      · rw [hP _ hj1 1 (by norm_num)]; exact lt_of_lt_of_le he1lt hnP
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 3 (by norm_num)]; exact hf2
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 1 (by norm_num)]; exact he2
      · rw [hP _ hj1 2 (by norm_num)]; exact ha1
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 2 (by norm_num)]; exact ha2
  · right
    refine ⟨his, lt_of_lt_of_le hn hnF, ?_⟩
    rw [hF _ hn 0 (by norm_num), hF _ hn 1 (by norm_num), hF _ hn 2 (by norm_num)]
    rcases hbody with h7 | h8 | ⟨ht, hj1, hf1, he1lt, hf2, he2, hfn, ha1, ha2⟩ |
        ⟨ht, hj1, hf1, he1lt, hf2, he2, hfn, ha1, ha2⟩ | ⟨ht, hj1, hf1, he1, hfn, ha1⟩
    · exact Or.inl h7
    · exact Or.inr (Or.inl h8)
    · refine Or.inr (Or.inr (Or.inl ⟨ht, lt_of_lt_of_le hj1 hnP, ?_, ?_, ?_, ?_, hfn, ?_, ?_⟩))
      · rw [hP _ hj1 3 (by norm_num)]; exact hf1
      · rw [hP _ hj1 1 (by norm_num)]; exact lt_of_lt_of_le he1lt hnP
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 3 (by norm_num)]; exact hf2
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 1 (by norm_num)]; exact he2
      · rw [hP _ hj1 2 (by norm_num)]; exact ha1
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 2 (by norm_num)]; exact ha2
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, lt_of_lt_of_le hj1 hnP, ?_, ?_, ?_, ?_, hfn, ?_, ?_⟩)))
      · rw [hP _ hj1 3 (by norm_num)]; exact hf1
      · rw [hP _ hj1 1 (by norm_num)]; exact lt_of_lt_of_le he1lt hnP
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 3 (by norm_num)]; exact hf2
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 1 (by norm_num)]; exact he2
      · rw [hP _ hj1 2 (by norm_num)]; exact ha1
      · rw [hP _ hj1 1 (by norm_num), hP _ he1lt 2 (by norm_num)]; exact ha2
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, lt_of_lt_of_le hj1 hnP, ?_, ?_, hfn, ?_⟩)))
      · rw [hP _ hj1 3 (by norm_num)]; exact hf1
      · rw [hP _ hj1 1 (by norm_num)]; exact he1
      · rw [hP _ hj1 2 (by norm_num)]; exact ha1

private lemma unwrapImpV_left {c₁ d₁ c d nF₁ nF offF₁ offF idx p q : V}
    (hnF : nF₁ ≤ nF)
    (hF : ∀ k < nF₁, ∀ f < 7, dagF c d offF k f = dagF c₁ d₁ offF₁ k f)
    (h : UnwrapImpV c₁ d₁ nF₁ offF₁ idx p q) :
    UnwrapImpV c d nF offF idx p q := by
  rcases h with ⟨hidx, ht7, ha1, hp, hq⟩
  refine ⟨lt_of_lt_of_le hidx hnF, by rw [hF _ hidx 0 (by norm_num)]; exact ht7,
    by rw [hF _ hidx 1 (by norm_num)]; exact lt_of_lt_of_le ha1 hnF,
    by rw [hF _ hidx 1 (by norm_num), hF _ ha1 4 (by norm_num)]; exact hp,
    by rw [hF _ hidx 2 (by norm_num)]; exact hq⟩

private lemma stepRecOkV_left {restrict : Bool}
    {c₁ d₁ c d nT₁ nF₁ nR₁ nS₁ nP₁ nT nF nR nP offF₁ offR₁ offS₁ offP₁ offH₁ offD₁ offPow₁
      offF offR offS offP offH offD offPow H₂0 D₂0 i : V}
    (hi : i < nS₁) (hnT : nT₁ ≤ nT) (hnF : nF₁ ≤ nF) (hnR : nR₁ ≤ nR) (hnP : nP₁ ≤ nP)
    (hT : ∀ k < nT₁, ∀ f < 5, dagT c d k f = dagT c₁ d₁ k f)
    (hF : ∀ k < nF₁, ∀ f < 7, dagF c d offF k f = dagF c₁ d₁ offF₁ k f)
    (hR : ∀ k < nR₁, ∀ f < 8, dagR c d offR k f = dagR c₁ d₁ offR₁ k f)
    (hS : ∀ k < nS₁, ∀ f < 6, dagS c d offS k f = dagS c₁ d₁ offS₁ k f)
    (hP : ∀ k < nP₁, ∀ f < 4, dagP c d offP k f = dagP c₁ d₁ offP₁ k f)
    (hH : ∀ j ≤ nP₁, dagH c d offH j = dagH c₁ d₁ offH₁ j + Exp.exp (5 * (nP₁ - j)) * H₂0)
    (hD : ∀ j ≤ nP₁, dagDH c d offD j = dagDH c₁ d₁ offD₁ j + Exp.exp (5 * (nP₁ - j)) * D₂0)
    (hPow₁ : ∀ k ≤ nP₁, dagP32 c₁ d₁ offPow₁ k = Exp.exp (5 * k))
    (hPow : ∀ k ≤ nP, dagP32 c d offPow k = Exp.exp (5 * k))
    (hPend₁ : ∀ j < nP₁, dagP c₁ d₁ offP₁ j 1 ≤ nP₁)
    (h : StepRecOkV restrict c₁ d₁ nT₁ nF₁ nR₁ nP₁ offF₁ offR₁ offS₁ offP₁ offH₁ offD₁ offPow₁ i) :
    StepRecOkV restrict c d nT nF nR nP offF offR offS offP offH offD offPow i := by
  have hu := fun {idx p q} => unwrapImpV_left hnF hF (idx := idx) (p := p) (q := q)
  simp only [StepRecOkV, hS i hi 0 (by norm_num), hS i hi 1 (by norm_num),
    hS i hi 2 (by norm_num), hS i hi 3 (by norm_num), hS i hi 4 (by norm_num),
    hS i hi 5 (by norm_num)]
  have hfm := h.1
  rw [hF _ hfm 3 (by norm_num), hF _ hfm 0 (by norm_num), hF _ hfm 1 (by norm_num)]
  refine ⟨lt_of_lt_of_le hfm hnF, h.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2 with h0 |
      ⟨hr1, ha1, ha2, p, rhs, q, p', u1, u2, hp⟩ |
      ⟨hr2, ha1, ha2, lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2, u1, u2, u3, u4, u5, u6, heqs⟩ |
      ⟨hr3, ha1, ha2, lhs, rhs, np, nq, q, p, u1, u2, u3, hp, hq, hnp, hnq⟩ |
      ⟨hr4, ha2, ha1, lhs, rhs, u1, hll, hlt, hr0, hr1, hr3, hr4', hr5⟩ |
      ⟨hr5, ha1, ha2, lhs, rhs, ap, aq, p1, q1, u1, hll, u2, hlt, u3, hap, haq, ht1, ht2, ha1', ha2'⟩ |
      ⟨hr6, ha2, ha1, lhs, rhs, u1, hrl, hrt, hr0, hr1, hr3, hr4', hr5⟩ |
      ⟨hr7, ha2, hpf, hpn, m, ha1m, hend, hhor⟩ |
      ⟨hr8, ha1, ha2, phi0, rhs, sa, ca, phi1, phiS, u1, u2, hsa, hca, hst, hct, u3,
        htz, hca1, hphi, r0, r1, r2, r3, r4, r5, s0, s1, s3, s4, s5, hrest⟩ |
      ⟨hr9, ha1, ha2, p, q, u1, hp, hq⟩ |
      ⟨hr10, ha1, ha2, hft8, hr0, hr1, hr3, hr4', hr5⟩ |
      ⟨hr11, ha1, ha2, ha3, ha4, ha31, h3f, h3n, h3t, h4f, h4n, hpl, hprn, len, hlen, he1, he2, hhor⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hr1, ha1, ha2, p, rhs, q, p', hu u1, hu u2, hp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hr2, ha1, ha2, lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2,
      hu u1, hu u2, hu u3, hu u4, hu u5, hu u6, heqs⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr3, ha1, ha2, lhs, rhs, np, nq, q, p,
      hu u1, hu u2, hu u3, lt_of_lt_of_le hp hnF, lt_of_lt_of_le hq hnF,
      by rw [hF _ hp 4 (by norm_num)]; exact hnp, by rw [hF _ hq 4 (by norm_num)]; exact hnq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr4, ha2, lt_of_lt_of_le ha1 hnR, lhs, rhs,
      hu u1, lt_of_lt_of_le hll hnF,
      by rw [hF _ hll 0 (by norm_num)]; exact hlt,
      by rw [hR _ ha1 0 (by norm_num)]; exact hr0,
      by rw [hR _ ha1 1 (by norm_num)]; exact hr1,
      by rw [hR _ ha1 3 (by norm_num)]; exact hr3,
      by rw [hR _ ha1 4 (by norm_num), hF _ hll 1 (by norm_num)]; exact hr4',
      by rw [hR _ ha1 5 (by norm_num)]; exact hr5⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr5, ha1, ha2, lhs, rhs, ap, aq, p1, q1,
      hu u1, lt_of_lt_of_le hll hnF, hu u2,
      by rw [hF _ hll 0 (by norm_num)]; exact hlt,
      by rw [hF _ hll 1 (by norm_num)]; exact hu u3,
      lt_of_lt_of_le hap hnF, lt_of_lt_of_le haq hnF,
      by rw [hF _ hap 0 (by norm_num)]; exact ht1,
      by rw [hF _ haq 0 (by norm_num)]; exact ht2,
      by rw [hF _ hap 1 (by norm_num)]; exact ha1',
      by rw [hF _ haq 1 (by norm_num)]; exact ha2'⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr6, ha2, lt_of_lt_of_le ha1 hnR,
      lhs, rhs, hu u1, lt_of_lt_of_le hrl hnF,
      by rw [hF _ hrl 0 (by norm_num)]; exact hrt,
      by rw [hR _ ha1 0 (by norm_num)]; exact hr0,
      by rw [hR _ ha1 1 (by norm_num)]; exact hr1,
      by rw [hR _ ha1 3 (by norm_num)]; exact hr3,
      by rw [hR _ ha1 4 (by norm_num)]; exact hr4',
      by rw [hR _ ha1 5 (by norm_num), hF _ hrl 1 (by norm_num)]; exact hr5⟩))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,
      lt_of_lt_of_le ha2 hnP,
      by rw [hP _ ha2 3 (by norm_num)]; exact hpf,
      by rw [hP _ ha2 2 (by norm_num)]; exact hpn, m, ha1m,
      by rw [hP _ ha2 1 (by norm_num)]; exact hend, ?_⟩)))))))
    have he_le : dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 3) 1 ≤ nP₁ := hPend₁ _ ha2
    have hlen_le : ((toksOfForm paMinusAxioms[m.val]).length : V) ≤ nP₁ := by
      calc ((toksOfForm paMinusAxioms[m.val]).length : V)
          ≤ dagS c₁ d₁ offS₁ i 3 + ((toksOfForm paMinusAxioms[m.val]).length : V) := le_add_self
        _ = dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 3) 1 := hend.symm
        _ ≤ nP₁ := he_le
    rw [hP _ ha2 1 (by norm_num), hH _ (le_of_lt ha2), hH _ he_le,
      hPow _ (le_trans hlen_le hnP)]
    rw [hPow₁ _ hlen_le] at hhor
    rw [hhor, mul_add, ← mul_assoc, exp_five_mul_len_sub hend.symm he_le]
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hr8, lt_of_lt_of_le ha1 hnR, lt_of_lt_of_le ha2 hnR,
       phi0, rhs, sa, ca, phi1, phiS, hu u1, hu u2,
       lt_of_lt_of_le hsa hnF, lt_of_lt_of_le hca hnF,
       by rw [hF _ hsa 0 (by norm_num)]; exact hst,
       by rw [hF _ hca 0 (by norm_num)]; exact hct,
       by rw [hF _ hsa 1 (by norm_num)]; exact hu u3,
       by rw [hR _ ha1 2 (by norm_num)]; exact lt_of_lt_of_le htz hnT,
       by rw [hF _ hca 1 (by norm_num)]; exact lt_of_lt_of_le hca1 hnF,
       by rw [hF _ hca 1 (by norm_num)]; exact hphi,
       by rw [hR _ ha1 0 (by norm_num)]; exact r0,
       by rw [hR _ ha1 1 (by norm_num)]; exact r1,
       by rw [hR _ ha1 2 (by norm_num), hT _ htz 0 (by norm_num)]; exact r2,
       by rw [hR _ ha1 3 (by norm_num)]; exact r3,
       by rw [hR _ ha1 4 (by norm_num)]; exact r4,
       by rw [hR _ ha1 5 (by norm_num)]; exact r5,
       by rw [hR _ ha2 0 (by norm_num)]; exact s0,
       by rw [hR _ ha2 1 (by norm_num)]; exact s1,
       by rw [hR _ ha2 3 (by norm_num)]; exact s3,
       by rw [hR _ ha2 4 (by norm_num)]; exact s4,
       by rw [hR _ ha2 5 (by norm_num)]; exact s5, ?_⟩))))))))
    cases restrict
    · trivial
    · rw [hF _ hca 1 (by norm_num), hF _ hca1 5 (by norm_num)]; exact hrest
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hr9, ha1, ha2, p, q, by rw [hS _ (lt_trans ha1 hi) 0 (by norm_num)]; exact hu u1,
       by rw [hS _ (lt_trans ha2 hi) 0 (by norm_num)]; exact hp, hq⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hr10, ha1, lt_of_lt_of_le ha2 hnR, hft8,
       by rw [hR _ ha2 0 (by norm_num)]; exact hr0,
       by rw [hR _ ha2 1 (by norm_num)]; exact hr1,
       by rw [hR _ ha2 3 (by norm_num)]; exact hr3,
       by rw [hR _ ha2 4 (by norm_num), hS _ (lt_trans ha1 hi) 0 (by norm_num)]; exact hr4',
       by rw [hR _ ha2 5 (by norm_num)]; exact hr5⟩))))))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hr11, ha1, ha2, lt_of_lt_of_le ha3 hnP, lt_of_lt_of_le ha4 hnP, lt_of_lt_of_le ha31 hnP,
       by rw [hP _ ha3 3 (by norm_num)]; exact h3f,
       by rw [hP _ ha3 2 (by norm_num), hS _ (lt_trans ha1 hi) 0 (by norm_num)]; exact h3n,
       by rw [hP _ ha3 0 (by norm_num)]; exact h3t,
       by rw [hP _ ha4 3 (by norm_num)]; exact h4f,
       by rw [hP _ ha4 2 (by norm_num), hS _ (lt_trans ha2 hi) 0 (by norm_num)]; exact h4n,
       by rw [hP _ ha31 1 (by norm_num)]; exact lt_of_lt_of_le hpl hnP,
       by rw [hP _ ha31 1 (by norm_num), hP _ hpl 2 (by norm_num)]; exact hprn,
       len, lt_of_lt_of_le hlen (add_le_add hnP (le_refl 1)),
       by rw [hP _ ha31 1 (by norm_num)]; exact he1,
       by rw [hP _ ha4 1 (by norm_num)]; exact he2, ?_⟩))))))))))
    have hlen_le : len ≤ nP₁ := le_iff_lt_succ.mpr hlen
    have hpL_le : dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 4 + 1) 1 ≤ nP₁ := hPend₁ _ ha31
    have hpA_le : dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 5) 1 ≤ nP₁ := hPend₁ _ ha4
    rw [hP _ ha31 1 (by norm_num), hP _ ha4 1 (by norm_num),
      hH _ (le_of_lt ha31), hH _ hpL_le, hD _ (le_of_lt ha4), hD _ hpA_le,
      hPow _ (le_trans hlen_le hnP)]
    rw [hPow₁ _ hlen_le] at hhor
    have hex1 := exp_five_mul_len_sub he1 hpL_le
    have hex2 := exp_five_mul_len_sub he2 hpA_le
    calc dagH c₁ d₁ offH₁ (dagS c₁ d₁ offS₁ i 4 + 1) +
            Exp.exp (5 * (nP₁ - (dagS c₁ d₁ offS₁ i 4 + 1))) * H₂0 +
          Exp.exp (5 * len) *
            (dagDH c₁ d₁ offD₁ (dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 5) 1) +
              Exp.exp (5 * (nP₁ - dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 5) 1)) * D₂0)
        = (dagH c₁ d₁ offH₁ (dagS c₁ d₁ offS₁ i 4 + 1) +
            Exp.exp (5 * len) * dagDH c₁ d₁ offD₁ (dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 5) 1)) +
          Exp.exp (5 * (nP₁ - (dagS c₁ d₁ offS₁ i 4 + 1))) * H₂0 +
          (Exp.exp (5 * len) * Exp.exp (5 * (nP₁ - dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 5) 1))) * D₂0 := by ring
      _ = (dagDH c₁ d₁ offD₁ (dagS c₁ d₁ offS₁ i 5) +
            Exp.exp (5 * len) * dagH c₁ d₁ offH₁ (dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 4 + 1) 1)) +
          (Exp.exp (5 * len) * Exp.exp (5 * (nP₁ - dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 4 + 1) 1))) * H₂0 +
          Exp.exp (5 * (nP₁ - dagS c₁ d₁ offS₁ i 5)) * D₂0 := by rw [hhor, hex1, hex2]
      _ = dagDH c₁ d₁ offD₁ (dagS c₁ d₁ offS₁ i 5) + Exp.exp (5 * (nP₁ - dagS c₁ d₁ offS₁ i 5)) * D₂0 +
          Exp.exp (5 * len) *
            (dagH c₁ d₁ offH₁ (dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 4 + 1) 1) +
              Exp.exp (5 * (nP₁ - dagP c₁ d₁ offP₁ (dagS c₁ d₁ offS₁ i 4 + 1) 1)) * H₂0) := by ring

/-! ##### Right-Shift Preservation Lemmas -/

private lemma termRecOkV_right {c₁ d₁ c₂ d₂ c d nT₁ nT₂ i' : V}
    (hi' : i' < nT₂)
    (hT : ∀ j' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + j') + f) (dagT c d (nT₁ + j') f))
    (h : TermRecOkV c₂ d₂ i') :
    TermRecOkV c d (nT₁ + i') := by
  obtain ⟨h0, h3, h4, h45, hn45⟩ := segTRel_right (hT i' hi')
  simp only [TermRecOkV, h0, h3, h4]
  rcases h with ⟨ht, ha1, ha2, hmb, hp⟩ | ⟨ht, ha2, hmb, hp⟩ | ⟨ht, ha2, hmb, hp⟩ |
      ⟨ht, ha1, ha2, hmax, hmin⟩
  · have hne : dagT c₂ d₂ i' 0 ≠ 4 ∧ dagT c₂ d₂ i' 0 ≠ 5 := by
      rcases ht with h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := hn45 hne
    exact Or.inl ⟨ht, by rw [h1]; exact ha1, by rw [h2]; exact ha2, hmb, hp⟩
  · obtain ⟨h1, h2⟩ := hn45 (by rw [ht]; exact ⟨by norm_num, by norm_num⟩)
    exact Or.inr (Or.inl ⟨ht, by rw [h2]; exact ha2, by rw [h1]; exact hmb, by rw [h1]; exact hp⟩)
  · obtain ⟨_, h2⟩ := hn45 (by rw [ht]; exact ⟨by norm_num, by norm_num⟩)
    exact Or.inr (Or.inr (Or.inl ⟨ht, by rw [h2]; exact ha2, hmb, hp⟩))
  · obtain ⟨h1, h2⟩ := h45 ht
    obtain ⟨_, h3a, h4a, _, _⟩ := segTRel_right (hT _ (lt_trans ha1 hi'))
    obtain ⟨_, h3b, h4b, _, _⟩ := segTRel_right (hT _ (lt_trans ha2 hi'))
    exact Or.inr (Or.inr (Or.inr ⟨ht, by rw [h1]; simpa using ha1, by rw [h2]; simpa using ha2,
      by rw [h1, h2, h3a, h3b]; exact hmax, by rw [h1, h2, h4a, h4b]; exact hmin⟩))

private lemma isBallBodyV_right {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nT₂ nF₂ offF₁ offF₂ offF body' : V}
    (hb : body' < nF₂)
    (hT : ∀ j' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + j') + f) (dagT c d (nT₁ + j') f))
    (hF : ∀ j' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + j') + f) (dagF c d offF (nF₁ + j') f))
    (hFS₂ : ∀ j' < nF₂, FormStructOkV c₂ d₂ nT₂ nF₂ offF₂ j') :
    IsBallBodyV c₂ d₂ nT₂ nF₂ offF₂ body' ↔
      IsBallBodyV c d (nT₁ + nT₂) (nF₁ + nF₂) offF (nF₁ + body') := by
  obtain ⟨hb0, _, _, _, _, _, _, hb67, _⟩ := segFRel_right (hF body' hb)
  constructor
  · rintro ⟨ht7, ha1, ha2, hfl5, hsr, hpr, ht1, ht2, htt, hta, htp⟩
    obtain ⟨hba1, hba2⟩ := hb67 (Or.inr ht7)
    obtain ⟨hfl0, _, _, _, _, _, hfl25, _, _⟩ := segFRel_right (hF _ ha1)
    obtain ⟨hfla1, hfla2⟩ := hfl25 (Or.inr (Or.inr (Or.inr hfl5)))
    obtain ⟨_, _, _, hfr5, hfr6, _, _, _, _⟩ := segFRel_right (hF _ ha2)
    obtain ⟨ht10, _, _, _, ht1n45⟩ := segTRel_right (hT _ ht1)
    obtain ⟨ht1a1, _⟩ := ht1n45 (by rw [htt]; exact ⟨by norm_num, by norm_num⟩)
    obtain ⟨_, _, ht24, _, _⟩ := segTRel_right (hT _ ht2)
    refine ⟨by rw [hb0]; exact ht7, by rw [hba1]; simpa using ha1, by rw [hba2]; simpa using ha2,
      by rw [hba1, hfl0]; exact hfl5, by rw [hba2, hfr5]; exact hsr, by rw [hba2, hfr6]; exact hpr,
      by rw [hba1, hfla1]; simpa using ht1, by rw [hba1, hfla2]; simpa using ht2,
      by rw [hba1, hfla1, ht10]; exact htt, by rw [hba1, hfla1, ht1a1]; exact hta,
      by rw [hba1, hfla2, ht24]; exact htp⟩
  · rintro ⟨ht7, _, _, hfl5, hsr, hpr, _, _, htt, hta, htp⟩
    rw [hb0] at ht7
    have hbody := hFS₂ body' hb
    have h12 : dagF c₂ d₂ offF₂ body' 1 < nF₂ ∧ dagF c₂ d₂ offF₂ body' 2 < nF₂ := by
      rcases hbody.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [ht7] at h; exact absurd h (by norm_num))
                      | exact ⟨lt_trans h1 hb, lt_trans h2 hb⟩
    obtain ⟨hba1, hba2⟩ := hb67 (Or.inr ht7)
    obtain ⟨hfl0, _, _, _, _, _, hfl25, _, _⟩ := segFRel_right (hF _ h12.1)
    rw [hba1, hfl0] at hfl5
    have hfl := hFS₂ _ h12.1
    have ht12 : dagF c₂ d₂ offF₂ (dagF c₂ d₂ offF₂ body' 1) 1 < nT₂ ∧
        dagF c₂ d₂ offF₂ (dagF c₂ d₂ offF₂ body' 1) 2 < nT₂ := by
      rcases hfl.2.2 with ⟨h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [hfl5] at h; exact absurd h (by norm_num)) | exact ⟨h1, h2⟩
    obtain ⟨hfla1, hfla2⟩ := hfl25 (Or.inr (Or.inr (Or.inr hfl5)))
    obtain ⟨_, _, _, hfr5, hfr6, _, _, _, _⟩ := segFRel_right (hF _ h12.2)
    obtain ⟨ht10, _, _, _, ht1n45⟩ := segTRel_right (hT _ ht12.1)
    obtain ⟨_, _, ht24, _, _⟩ := segTRel_right (hT _ ht12.2)
    rw [hba2, hfr5] at hsr; rw [hba2, hfr6] at hpr
    rw [hba1, hfla1, ht10] at htt
    obtain ⟨ht1a1, _⟩ := ht1n45 (by rw [htt]; exact ⟨by norm_num, by norm_num⟩)
    rw [hba1, hfla1, ht1a1] at hta
    rw [hba1, hfla2, ht24] at htp
    exact ⟨ht7, h12.1, h12.2, hfl5, hsr, hpr, ht12.1, ht12.2, htt, hta, htp⟩

private lemma isBexBodyV_right {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nT₂ nF₂ offF₁ offF₂ offF body' : V}
    (hb : body' < nF₂)
    (hT : ∀ j' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + j') + f) (dagT c d (nT₁ + j') f))
    (hF : ∀ j' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + j') + f) (dagF c d offF (nF₁ + j') f))
    (hFS₂ : ∀ j' < nF₂, FormStructOkV c₂ d₂ nT₂ nF₂ offF₂ j') :
    IsBexBodyV c₂ d₂ nT₂ nF₂ offF₂ body' ↔
      IsBexBodyV c d (nT₁ + nT₂) (nF₁ + nF₂) offF (nF₁ + body') := by
  obtain ⟨hb0, _, _, _, _, _, _, hb67, _⟩ := segFRel_right (hF body' hb)
  constructor
  · rintro ⟨ht6, ha1, ha2, hfl4, hsr, hpr, ht1, ht2, htt, hta, htp⟩
    obtain ⟨hba1, hba2⟩ := hb67 (Or.inl ht6)
    obtain ⟨hfl0, _, _, _, _, _, hfl25, _, _⟩ := segFRel_right (hF _ ha1)
    obtain ⟨hfla1, hfla2⟩ := hfl25 (Or.inr (Or.inr (Or.inl hfl4)))
    obtain ⟨_, _, _, hfr5, hfr6, _, _, _, _⟩ := segFRel_right (hF _ ha2)
    obtain ⟨ht10, _, _, _, ht1n45⟩ := segTRel_right (hT _ ht1)
    obtain ⟨ht1a1, _⟩ := ht1n45 (by rw [htt]; exact ⟨by norm_num, by norm_num⟩)
    obtain ⟨_, _, ht24, _, _⟩ := segTRel_right (hT _ ht2)
    refine ⟨by rw [hb0]; exact ht6, by rw [hba1]; simpa using ha1, by rw [hba2]; simpa using ha2,
      by rw [hba1, hfl0]; exact hfl4, by rw [hba2, hfr5]; exact hsr, by rw [hba2, hfr6]; exact hpr,
      by rw [hba1, hfla1]; simpa using ht1, by rw [hba1, hfla2]; simpa using ht2,
      by rw [hba1, hfla1, ht10]; exact htt, by rw [hba1, hfla1, ht1a1]; exact hta,
      by rw [hba1, hfla2, ht24]; exact htp⟩
  · rintro ⟨ht6, _, _, hfl4, hsr, hpr, _, _, htt, hta, htp⟩
    rw [hb0] at ht6
    have hbody := hFS₂ body' hb
    have h12 : dagF c₂ d₂ offF₂ body' 1 < nF₂ ∧ dagF c₂ d₂ offF₂ body' 2 < nF₂ := by
      rcases hbody.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [ht6] at h; exact absurd h (by norm_num))
                      | exact ⟨lt_trans h1 hb, lt_trans h2 hb⟩
    obtain ⟨hba1, hba2⟩ := hb67 (Or.inl ht6)
    obtain ⟨hfl0, _, _, _, _, _, hfl25, _, _⟩ := segFRel_right (hF _ h12.1)
    rw [hba1, hfl0] at hfl4
    have hfl := hFS₂ _ h12.1
    have ht12 : dagF c₂ d₂ offF₂ (dagF c₂ d₂ offF₂ body' 1) 1 < nT₂ ∧
        dagF c₂ d₂ offF₂ (dagF c₂ d₂ offF₂ body' 1) 2 < nT₂ := by
      rcases hfl.2.2 with ⟨h | h, _⟩ | ⟨_, h1, h2, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals first | (rw [hfl4] at h; exact absurd h (by norm_num)) | exact ⟨h1, h2⟩
    obtain ⟨hfla1, hfla2⟩ := hfl25 (Or.inr (Or.inr (Or.inl hfl4)))
    obtain ⟨_, _, _, hfr5, hfr6, _, _, _, _⟩ := segFRel_right (hF _ h12.2)
    obtain ⟨ht10, _, _, _, ht1n45⟩ := segTRel_right (hT _ ht12.1)
    obtain ⟨_, _, ht24, _, _⟩ := segTRel_right (hT _ ht12.2)
    rw [hba2, hfr5] at hsr; rw [hba2, hfr6] at hpr
    rw [hba1, hfla1, ht10] at htt
    obtain ⟨ht1a1, _⟩ := ht1n45 (by rw [htt]; exact ⟨by norm_num, by norm_num⟩)
    rw [hba1, hfla1, ht1a1] at hta
    rw [hba1, hfla2, ht24] at htp
    exact ⟨ht6, h12.1, h12.2, hfl4, hsr, hpr, ht12.1, ht12.2, htt, hta, htp⟩

private lemma formStructOkV_right {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nT₂ nF₂ offF₁ offF₂ offF i' : V}
    (hi' : i' < nF₂)
    (hT : ∀ j' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + j') + f) (dagT c d (nT₁ + j') f))
    (hF : ∀ j' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + j') + f) (dagF c d offF (nF₁ + j') f))
    (hFS₂ : ∀ j' < nF₂, FormStructOkV c₂ d₂ nT₂ nF₂ offF₂ j') :
    FormStructOkV c d (nT₁ + nT₂) (nF₁ + nF₂) offF (nF₁ + i') := by
  have h := hFS₂ i' hi'
  obtain ⟨hf0, hf3, hf4, hf5, hf6, h01, h25, h67, h89⟩ := segFRel_right (hF i' hi')
  simp only [FormStructOkV, hf0, hf3, hf4, hf5, hf6]
  refine ⟨le_trans h.1 le_add_self, by simpa using h.2.1, ?_⟩
  rcases h.2.2 with ⟨ht, ha1, ha2, hsr, hpr⟩ | ⟨ht, h1, h2, hsr, hpr, hm1, hm2⟩ |
      ⟨ht, h1, h2, hb1, hb2, hm1, hm2⟩ | ⟨ht, h1, ha2, hb1, hq⟩ | ⟨ht, h1, ha2, hb1, hq⟩
  · obtain ⟨fa1, fa2⟩ := h01 ht
    exact Or.inl ⟨ht, by rw [fa1]; exact ha1, by rw [fa2]; exact ha2, hsr, hpr⟩
  · obtain ⟨fa1, fa2⟩ := h25 ht
    obtain ⟨_, ht13, _, _, _⟩ := segTRel_right (hT _ h1)
    obtain ⟨_, ht23, _, _, _⟩ := segTRel_right (hT _ h2)
    exact Or.inr (Or.inl ⟨ht, by rw [fa1]; simpa using h1, by rw [fa2]; simpa using h2, hsr, hpr,
      by rw [fa1, ht13]; exact hm1, by rw [fa2, ht23]; exact hm2⟩)
  · obtain ⟨fa1, fa2⟩ := h67 ht
    obtain ⟨_, h13, _, h15, h16, _, _, _, _⟩ := segFRel_right (hF _ (lt_trans h1 hi'))
    obtain ⟨_, h23, _, h25', h26, _, _, _, _⟩ := segFRel_right (hF _ (lt_trans h2 hi'))
    exact Or.inr (Or.inr (Or.inl ⟨ht, by rw [fa1]; simpa using h1, by rw [fa2]; simpa using h2,
      by rw [fa1, h13]; exact hb1, by rw [fa2, h23]; exact hb2,
      by rw [fa1, fa2, h15, h25']; exact hm1, by rw [fa1, fa2, h16, h26]; exact hm2⟩))
  · obtain ⟨fa1, fa2⟩ := h89 (Or.inl ht)
    obtain ⟨_, h13, _, _, h16, _, _, _, _⟩ := segFRel_right (hF _ (lt_trans h1 hi'))
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, by rw [fa1]; simpa using h1, by rw [fa2]; exact ha2,
      by rw [fa1, h13]; exact hb1, ?_⟩)))
    rw [fa1, ← isBallBodyV_right (lt_trans h1 hi') hT hF hFS₂, h16]
    exact hq
  · obtain ⟨fa1, fa2⟩ := h89 (Or.inr ht)
    obtain ⟨_, h13, _, h15, _, _, _, _, _⟩ := segFRel_right (hF _ (lt_trans h1 hi'))
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, by rw [fa1]; simpa using h1, by rw [fa2]; exact ha2,
      by rw [fa1, h13]; exact hb1, ?_⟩)))
    rw [fa1, ← isBexBodyV_right (lt_trans h1 hi') hT hF hFS₂, h15]
    exact hq

private lemma formNegOkV_right {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nF₂ offF₁ offF₂ offF i' : V}
    (hi' : i' < nF₂)
    (hF : ∀ j' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + j') + f) (dagF c d offF (nF₁ + j') f))
    (h : FormNegOkV c₂ d₂ nF₂ offF₂ i') :
    FormNegOkV c d (nF₁ + nF₂) offF (nF₁ + i') := by
  obtain ⟨hf0, hf3, hf4, hf5, hf6, h01, h25, h67, h89⟩ := segFRel_right (hF i' hi')
  have hn := h.1
  obtain ⟨hn0, hn3, hn4, hn5, hn6, _, hn25, hn67, hn89⟩ := segFRel_right (hF _ hn)
  simp only [FormNegOkV, hf0, hf3, hf4, hf5, hf6, hn0, hn3, hn4, hn5, hn6]
  refine ⟨by simpa using hn, by rw [h.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  rcases h.2.2.2.2.2 with h0 | h1 | ⟨ht, hnt, ha1, ha2⟩ | ⟨ht, hnt, ha1, ha2⟩ |
      ⟨ht, hnt, ha1, ha2⟩ | ⟨ht, hnt, ha1, ha2⟩ |
      ⟨ht, hnt, h1, h2, ha1, ha2⟩ | ⟨ht, hnt, h1, h2, ha1, ha2⟩ |
      ⟨ht, hnt, h1, ha1⟩ | ⟨ht, hnt, h1, ha1⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · obtain ⟨fa1, fa2⟩ := h25 (Or.inl ht); obtain ⟨na1, na2⟩ := hn25 (Or.inr (Or.inl hnt))
    exact Or.inr (Or.inr (Or.inl ⟨ht, hnt, by rw [na1, fa1, ha1], by rw [na2, fa2, ha2]⟩))
  · obtain ⟨fa1, fa2⟩ := h25 (Or.inr (Or.inl ht)); obtain ⟨na1, na2⟩ := hn25 (Or.inl hnt)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt, by rw [na1, fa1, ha1], by rw [na2, fa2, ha2]⟩)))
  · obtain ⟨fa1, fa2⟩ := h25 (Or.inr (Or.inr (Or.inl ht))); obtain ⟨na1, na2⟩ := hn25 (Or.inr (Or.inr (Or.inr hnt)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt, by rw [na1, fa1, ha1], by rw [na2, fa2, ha2]⟩))))
  · obtain ⟨fa1, fa2⟩ := h25 (Or.inr (Or.inr (Or.inr ht))); obtain ⟨na1, na2⟩ := hn25 (Or.inr (Or.inr (Or.inl hnt)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt, by rw [na1, fa1, ha1], by rw [na2, fa2, ha2]⟩)))))
  · obtain ⟨fa1, fa2⟩ := h67 (Or.inl ht); obtain ⟨na1, na2⟩ := hn67 (Or.inr hnt)
    obtain ⟨_, _, h1n, _, _, _, _, _, _⟩ := segFRel_right (hF _ h1)
    obtain ⟨_, _, h2n, _, _, _, _, _, _⟩ := segFRel_right (hF _ h2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt,
      by rw [fa1]; simpa using h1, by rw [fa2]; simpa using h2,
      by rw [na1, fa1, h1n, ha1], by rw [na2, fa2, h2n, ha2]⟩))))))
  · obtain ⟨fa1, fa2⟩ := h67 (Or.inr ht); obtain ⟨na1, na2⟩ := hn67 (Or.inl hnt)
    obtain ⟨_, _, h1n, _, _, _, _, _, _⟩ := segFRel_right (hF _ h1)
    obtain ⟨_, _, h2n, _, _, _, _, _, _⟩ := segFRel_right (hF _ h2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt,
      by rw [fa1]; simpa using h1, by rw [fa2]; simpa using h2,
      by rw [na1, fa1, h1n, ha1], by rw [na2, fa2, h2n, ha2]⟩)))))))
  · obtain ⟨fa1, _⟩ := h89 (Or.inl ht); obtain ⟨na1, _⟩ := hn89 (Or.inr hnt)
    obtain ⟨_, _, h1n, _, _, _, _, _, _⟩ := segFRel_right (hF _ h1)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hnt,
      by rw [fa1]; simpa using h1, by rw [na1, fa1, h1n, ha1]⟩))))))))
  · obtain ⟨fa1, _⟩ := h89 (Or.inr ht); obtain ⟨na1, _⟩ := hn89 (Or.inl hnt)
    obtain ⟨_, _, h1n, _, _, _, _, _, _⟩ := segFRel_right (hF _ h1)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hnt,
      by rw [fa1]; simpa using h1, by rw [na1, fa1, h1n, ha1]⟩))))))))

private lemma rwRecOkV_right {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nR₁ nT₂ nF₂ nR₂ offF₁ offF₂ offR₁ offR₂ offF offR e' : V}
    (he' : e' < nR₂)
    (hT : ∀ j' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + j') + f) (dagT c d (nT₁ + j') f))
    (hF : ∀ j' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + j') + f) (dagF c d offF (nF₁ + j') f))
    (hR : ∀ j' < nR₂, ∀ f < 8, segRRel c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ (8 * (nR₁ + j') + f) (dagR c d offR (nR₁ + j') f))
    (h : RwRecOkV c₂ d₂ nT₂ nF₂ offF₂ offR₂ e') :
    RwRecOkV c d (nT₁ + nT₂) (nF₁ + nF₂) offF offR (nR₁ + e') := by
  obtain ⟨hr0, hr1, hr3, hr2_0, hr2_ne, hr45_0, hr45_ne, hr6_sh, hr6_no, hr7_sh, hr7_no⟩ :=
    segRRel_right (hR e' he')
  have hrc0 : ∀ {s dt ch}, ch < e' →
      RwChildMatchV c₂ d₂ offR₂ 0 (dagR c₂ d₂ offR₂ e' 1) (dagR c₂ d₂ offR₂ e' 2)
        (dagR c₂ d₂ offR₂ e' 3) s dt ch →
      RwChildMatchV c d offR 0 (dagR c₂ d₂ offR₂ e' 1) (dagR c d offR (nR₁ + e') 2)
        (dagR c₂ d₂ offR₂ e' 3) (nT₁ + s) (nT₁ + dt) (nR₁ + ch) := by
    intro s dt ch hch hm
    obtain ⟨c0, c1, c3, c2_0, c2_ne, c45_0, _, _, _, _, _⟩ := segRRel_right (hR ch (lt_trans hch he'))
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hm
    obtain ⟨c4, c5⟩ := c45_0 m0
    refine ⟨by rw [c0]; exact m0, by rw [c1]; exact m1, ?_, by rw [c3]; exact m3,
      by rw [c4, m4], by rw [c5, m5]⟩
    by_cases hk : dagR c₂ d₂ offR₂ e' 1 = 0
    · rw [c2_0 (m1.trans hk), hr2_0 hk, m2]
    · rw [c2_ne (fun h' => hk (m1.symm.trans h')), hr2_ne hk, m2]
  have hrc1 : ∀ {dep s dt ch}, ch < e' →
      RwChildMatchV c₂ d₂ offR₂ 1 (dagR c₂ d₂ offR₂ e' 1) (dagR c₂ d₂ offR₂ e' 2) dep s dt ch →
      RwChildMatchV c d offR 1 (dagR c₂ d₂ offR₂ e' 1) (dagR c d offR (nR₁ + e') 2)
        dep (nF₁ + s) (nF₁ + dt) (nR₁ + ch) := by
    intro dep s dt ch hch hm
    obtain ⟨c0, c1, c3, c2_0, c2_ne, _, c45_ne, _, _, _, _⟩ := segRRel_right (hR ch (lt_trans hch he'))
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hm
    obtain ⟨c4, c5⟩ := c45_ne (by rw [m0]; norm_num)
    refine ⟨by rw [c0]; exact m0, by rw [c1]; exact m1, ?_, by rw [c3]; exact m3,
      by rw [c4, m4], by rw [c5, m5]⟩
    by_cases hk : dagR c₂ d₂ offR₂ e' 1 = 0
    · rw [c2_0 (m1.trans hk), hr2_0 hk, m2]
    · rw [c2_ne (fun h' => hk (m1.symm.trans h')), hr2_ne hk, m2]
  simp only [RwRecOkV, hr0, hr1, hr3]
  refine ⟨h.1, le_trans h.2.1 le_add_self, ?_, ?_⟩
  · rcases h.2.2.1 with ⟨hk, ht, hmb⟩ | ⟨hne, ht0⟩
    · obtain ⟨_, ht3, _, _, _⟩ := segTRel_right (hT _ ht)
      exact Or.inl ⟨hk, by rw [hr2_0 hk]; simpa using ht, by rw [hr2_0 hk, ht3]; exact hmb⟩
    · exact Or.inr ⟨hne, by rw [hr2_ne hne]; exact ht0⟩
  · rcases h.2.2.2 with ⟨his, hs, hd, hbody⟩ | ⟨his, hs, hd, hkd, htag, hbody⟩
    · obtain ⟨h4, h5⟩ := hr45_0 his
      obtain ⟨ts0, _, _, ts45, tsn45⟩ := segTRel_right (hT _ hs)
      obtain ⟨td0, _, _, td45, tdn45⟩ := segTRel_right (hT _ hd)
      left
      refine ⟨his, by rw [h4]; simpa using hs, by rw [h5]; simpa using hd, ?_⟩
      rw [h4, h5, ts0, td0]
      rcases hbody with ⟨ht01, hc1, hc2, htd⟩ | ⟨ht2, hc1, hc2, hcases⟩ |
          ⟨ht3, hc1, hc2, hcases⟩ | ⟨ht45, htd, hc1, hc2, hm1, hm2⟩
      · have hne : dagT c₂ d₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 4 ∧ dagT c₂ d₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 5 := by
          rcases ht01 with h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
        exact Or.inl ⟨ht01, by rw [hr6_no (Or.inl ⟨his, hne⟩)]; exact hc1,
          by rw [hr7_no (Or.inl ⟨his, hne⟩)]; exact hc2, htd⟩
      · have hne : dagT c₂ d₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 4 ∧ dagT c₂ d₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 5 := by
          rw [ht2]; exact ⟨by norm_num, by norm_num⟩
        obtain ⟨tsa1, _⟩ := tsn45 hne
        refine Or.inr (Or.inl ⟨ht2, by rw [hr6_no (Or.inl ⟨his, hne⟩)]; exact hc1,
          by rw [hr7_no (Or.inl ⟨his, hne⟩)]; exact hc2, ?_⟩)
        rw [tsa1]
        rcases hcases with ⟨hk0, ⟨hlt, htd2, hda1⟩ | ⟨heq, hdst⟩ | ⟨hgt, htd2, hda1⟩⟩ |
            ⟨hk1, ⟨heq, htd4, h1, h2, ht10, ht11, ht20⟩ | ⟨hne', htd2, hda1⟩⟩ | ⟨hk23, hlt, htd2, hda1⟩
        · obtain ⟨tda1, _⟩ := tdn45 (by rw [htd2]; exact ⟨by norm_num, by norm_num⟩)
          exact Or.inl ⟨hk0, Or.inl ⟨hlt, htd2, by rw [tda1]; exact hda1⟩⟩
        · exact Or.inl ⟨hk0, Or.inr (Or.inl ⟨heq, by rw [hr2_0 hk0, hdst]⟩)⟩
        · obtain ⟨tda1, _⟩ := tdn45 (by rw [htd2]; exact ⟨by norm_num, by norm_num⟩)
          exact Or.inl ⟨hk0, Or.inr (Or.inr ⟨hgt, htd2, by rw [tda1]; exact hda1⟩)⟩
        · obtain ⟨tda1, tda2⟩ := td45 (Or.inl htd4)
          obtain ⟨t10, _, _, _, t1n45⟩ := segTRel_right (hT _ h1)
          obtain ⟨t1a1, _⟩ := t1n45 (by rw [ht10]; exact ⟨by norm_num, by norm_num⟩)
          obtain ⟨t20, _, _, _, _⟩ := segTRel_right (hT _ h2)
          exact Or.inr (Or.inl ⟨hk1, Or.inl ⟨heq, htd4, by rw [tda1]; simpa using h1,
            by rw [tda2]; simpa using h2, by rw [tda1, t10]; exact ht10,
            by rw [tda1, t1a1]; exact ht11, by rw [tda2, t20]; exact ht20⟩⟩)
        · obtain ⟨tda1, _⟩ := tdn45 (by rw [htd2]; exact ⟨by norm_num, by norm_num⟩)
          exact Or.inr (Or.inl ⟨hk1, Or.inr ⟨hne', htd2, by rw [tda1]; exact hda1⟩⟩)
        · obtain ⟨tda1, _⟩ := tdn45 (by rw [htd2]; exact ⟨by norm_num, by norm_num⟩)
          exact Or.inr (Or.inr ⟨hk23, hlt, htd2, by rw [tda1]; exact hda1⟩)
      · have hne : dagT c₂ d₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 4 ∧ dagT c₂ d₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 5 := by
          rw [ht3]; exact ⟨by norm_num, by norm_num⟩
        obtain ⟨tsa1, _⟩ := tsn45 hne
        refine Or.inr (Or.inr (Or.inl ⟨ht3, by rw [hr6_no (Or.inl ⟨his, hne⟩)]; exact hc1,
          by rw [hr7_no (Or.inl ⟨his, hne⟩)]; exact hc2, ?_⟩))
        rw [tsa1]
        rcases hcases with ⟨hk2, ⟨h0, htd2, hda1⟩ | ⟨hn0, htd3, hda1⟩⟩ | ⟨hn2, htd3, hda1⟩
        · obtain ⟨tda1, _⟩ := tdn45 (by rw [htd2]; exact ⟨by norm_num, by norm_num⟩)
          exact Or.inl ⟨hk2, Or.inl ⟨h0, htd2, by rw [tda1]; exact hda1⟩⟩
        · obtain ⟨tda1, _⟩ := tdn45 (by rw [htd3]; exact ⟨by norm_num, by norm_num⟩)
          exact Or.inl ⟨hk2, Or.inr ⟨hn0, htd3, by rw [tda1]; exact hda1⟩⟩
        · obtain ⟨tda1, _⟩ := tdn45 (by rw [htd3]; exact ⟨by norm_num, by norm_num⟩)
          exact Or.inr ⟨hn2, htd3, by rw [tda1]; exact hda1⟩
      · obtain ⟨tsa1, tsa2⟩ := ts45 ht45
        obtain ⟨tda1, tda2⟩ := td45 (htd.symm ▸ ht45)
        refine Or.inr (Or.inr (Or.inr ⟨ht45, htd,
          by rw [hr6_sh (Or.inl ⟨his, ht45⟩)]; simpa using hc1,
          by rw [hr7_sh (Or.inl ⟨his, ht45⟩)]; simpa using hc2, ?_, ?_⟩))
        · rw [hr6_sh (Or.inl ⟨his, ht45⟩), tsa1, tda1]; exact hrc0 hc1 hm1
        · rw [hr7_sh (Or.inl ⟨his, ht45⟩), tsa2, tda2]; exact hrc0 hc2 hm2
    · have his_ne : dagR c₂ d₂ offR₂ e' 0 ≠ 0 := by rw [his]; norm_num
      obtain ⟨h4, h5⟩ := hr45_ne his_ne
      obtain ⟨fs0, fs3, _, _, _, _, fs25, fs67, fs89⟩ := segFRel_right (hF _ hs)
      obtain ⟨fd0, fd3, _, _, _, _, fd25, fd67, fd89⟩ := segFRel_right (hF _ hd)
      right
      refine ⟨his, by rw [h4]; simpa using hs, by rw [h5]; simpa using hd, ?_⟩
      rw [h4, h5, fs0, fs3, fd0, fd3]
      refine ⟨hkd, htag, ?_⟩
      rcases hbody with ⟨ht01, hc1, hc2⟩ | ⟨ht25, hc1, hc2, hm1, hm2⟩ |
          ⟨ht67, hc1, hc2, hm1, hm2⟩ | ⟨ht89, hc1, hc2, hm1⟩
      · have hne27 : dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 2 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 3 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 4 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 5 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 6 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 7 := by
          rcases ht01 with h | h <;> rw [h] <;> refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
        exact Or.inl ⟨ht01, by rw [hr6_no (Or.inr ⟨his_ne, ht01⟩)]; exact hc1,
          by rw [hr7_no (Or.inr ⟨his_ne, hne27⟩)]; exact hc2⟩
      · have hne01 : dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 0 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 1 := by
          rcases ht25 with h | h | h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
        have h27 : dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 2 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 3 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 4 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 5 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 6 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 7 := by
          rcases ht25 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        obtain ⟨fsa1, fsa2⟩ := fs25 ht25; obtain ⟨fda1, fda2⟩ := fd25 (htag.symm ▸ ht25)
        refine Or.inr (Or.inl ⟨ht25, by rw [hr6_sh (Or.inr ⟨his_ne, hne01⟩)]; simpa using hc1,
          by rw [hr7_sh (Or.inr ⟨his_ne, h27⟩)]; simpa using hc2, ?_, ?_⟩)
        · rw [hr6_sh (Or.inr ⟨his_ne, hne01⟩), fsa1, fda1]; exact hrc0 hc1 hm1
        · rw [hr7_sh (Or.inr ⟨his_ne, h27⟩), fsa2, fda2]; exact hrc0 hc2 hm2
      · have hne01 : dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 0 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 1 := by
          rcases ht67 with h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
        have h27 : dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 2 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 3 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 4 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 5 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 6 ∨
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 = 7 := by
          rcases ht67 with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        obtain ⟨fsa1, fsa2⟩ := fs67 ht67; obtain ⟨fda1, fda2⟩ := fd67 (htag.symm ▸ ht67)
        refine Or.inr (Or.inr (Or.inl ⟨ht67, by rw [hr6_sh (Or.inr ⟨his_ne, hne01⟩)]; simpa using hc1,
          by rw [hr7_sh (Or.inr ⟨his_ne, h27⟩)]; simpa using hc2, ?_, ?_⟩))
        · rw [hr6_sh (Or.inr ⟨his_ne, hne01⟩), fsa1, fda1]; exact hrc1 hc1 hm1
        · rw [hr7_sh (Or.inr ⟨his_ne, h27⟩), fsa2, fda2]; exact hrc1 hc2 hm2
      · have hne01 : dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 0 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 1 := by
          rcases ht89 with h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
        have hne27 : dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 2 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 3 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 4 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 5 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 6 ∧
            dagF c₂ d₂ offF₂ (dagR c₂ d₂ offR₂ e' 4) 0 ≠ 7 := by
          rcases ht89 with h | h <;> rw [h] <;> refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
        obtain ⟨fsa1, _⟩ := fs89 ht89; obtain ⟨fda1, _⟩ := fd89 (htag.symm ▸ ht89)
        refine Or.inr (Or.inr (Or.inr ⟨ht89, by rw [hr6_sh (Or.inr ⟨his_ne, hne01⟩)]; simpa using hc1,
          by rw [hr7_no (Or.inr ⟨his_ne, hne27⟩)]; exact hc2, ?_⟩))
        rw [hr6_sh (Or.inr ⟨his_ne, hne01⟩), fsa1, fda1]; exact hrc1 hc1 hm1

private lemma parseRecOkV_right {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nP₁ nT₂ nF₂ nP₂ offF₁ offF₂ offP₁ offP₂ offF offP j' : V}
    (hj' : j' < nP₂)
    (hT : ∀ k' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + k') + f) (dagT c d (nT₁ + k') f))
    (hF : ∀ k' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + k') + f) (dagF c d offF (nF₁ + k') f))
    (hP : ∀ k' < nP₂, ∀ f < 4, segPRel c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ (4 * (nP₁ + k') + f) (dagP c d offP (nP₁ + k') f))
    (h : ParseRecOkV c₂ d₂ nT₂ nF₂ nP₂ offF₂ offP₂ j') :
    ParseRecOkV c d (nT₁ + nT₂) (nF₁ + nF₂) (nP₁ + nP₂) offF offP (nP₁ + j') := by
  obtain ⟨hp0, hp1, hp3, hp2_0, hp2_ne⟩ := segPRel_right (hP j' hj')
  simp only [ParseRecOkV, hp0, hp1, hp3]
  refine ⟨by simpa using h.1, add_le_add (le_refl nP₁) h.2.1, ?_⟩
  rcases h.2.2 with ⟨his, hn, hbody⟩ | ⟨his, hn, hbody⟩
  · have hp2 := hp2_0 his
    obtain ⟨ht0, _, _, ht45, htn45⟩ := segTRel_right (hT _ hn)
    left
    refine ⟨his, by rw [hp2]; simpa using hn, ?_⟩
    rw [hp2, ht0]
    rcases hbody with ⟨ht1, he, htn⟩ | ⟨ht2, he, htn⟩ | ⟨ht5, he, htn, ha1⟩ |
        ⟨ht6, hj1, hf1, he1, htn, hn1, h10, h11⟩ |
        ⟨ht34, hj1, hf1, he1lt, hf2, he2, htn, ha1, ha2⟩
    · exact Or.inl ⟨ht1, by rw [he]; ring, htn⟩
    · exact Or.inr (Or.inl ⟨ht2, by rw [he]; ring, htn⟩)
    · obtain ⟨tna1, _⟩ := htn45 (by rw [htn]; exact ⟨by norm_num, by norm_num⟩)
      exact Or.inr (Or.inr (Or.inl ⟨ht5, by rw [he]; ring, htn, by rw [tna1]; exact ha1⟩))
    · obtain ⟨tna1, _⟩ := htn45 (by rw [htn]; exact ⟨by norm_num, by norm_num⟩)
      obtain ⟨_, q1, q3, q2_0, _⟩ := segPRel_right (hP (j' + 1) hj1)
      have hq2 := q2_0 hf1
      obtain ⟨n10, _, _, _, n1n45⟩ := segTRel_right (hT _ hn1)
      obtain ⟨n1a1, _⟩ := n1n45 (by rw [h10]; exact ⟨by norm_num, by norm_num⟩)
      have hidx1 : nP₁ + j' + 1 = nP₁ + (j' + 1) := by ring
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht6, by rw [hidx1]; simpa using hj1,
        by rw [hidx1, q3]; exact hf1, by rw [hidx1, q1, he1], htn,
        by rw [hidx1, hq2]; simpa using hn1,
        by rw [hidx1, hq2, n10]; exact h10,
        by rw [tna1, hidx1, hq2, n1a1]; exact h11⟩)))
    · have htn45 : dagT c₂ d₂ (dagP c₂ d₂ offP₂ j' 2) 0 = 4 ∨ dagT c₂ d₂ (dagP c₂ d₂ offP₂ j' 2) 0 = 5 := by
        rcases ht34 with h3 | h4
        · left; rw [htn, h3]; norm_num
        · right; rw [htn, h4]; norm_num
      obtain ⟨tna1, tna2⟩ := ht45 htn45
      obtain ⟨_, q1, q3, q2_0, _⟩ := segPRel_right (hP (j' + 1) hj1)
      have hq2 := q2_0 hf1
      obtain ⟨_, r1, r3, r2_0, _⟩ := segPRel_right (hP _ he1lt)
      have hr2 := r2_0 hf2
      have hidx1 : nP₁ + j' + 1 = nP₁ + (j' + 1) := by ring
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht34, by rw [hidx1]; simpa using hj1,
        by rw [hidx1, q3]; exact hf1, by rw [hidx1, q1]; simpa using he1lt,
        by rw [hidx1, q1, r3]; exact hf2, by rw [hidx1, q1, r1, he2],
        htn, by rw [tna1, hidx1, hq2, ha1], by rw [tna2, hidx1, q1, hr2, ha2]⟩)))
  · have hp2 := hp2_ne (by rw [his]; norm_num)
    obtain ⟨hf0, _, _, _, _, _, hf25, hf67, hf89⟩ := segFRel_right (hF _ hn)
    right
    refine ⟨his, by rw [hp2]; simpa using hn, ?_⟩
    rw [hp2, hf0]
    have hidx1 : nP₁ + j' + 1 = nP₁ + (j' + 1) := by ring
    set fn0 := dagF c₂ d₂ offF₂ (dagP c₂ d₂ offP₂ j' 2) 0
    rcases hbody with ⟨ht7, he, hfn⟩ | ⟨ht8, he, hfn⟩ |
        ⟨ht, hj1, hf1, he1lt, hf2, he2, hfn, ha1, ha2⟩ |
        ⟨ht, hj1, hf1, he1lt, hf2, he2, hfn, ha1, ha2⟩ |
        ⟨ht, hj1, hf1, he1, hfn, ha1⟩
    · exact Or.inl ⟨ht7, by rw [he]; ring, hfn⟩
    · exact Or.inr (Or.inl ⟨ht8, by rw [he]; ring, hfn⟩)
    · have hfn25 : fn0 = 2 ∨ fn0 = 3 ∨ fn0 = 4 ∨ fn0 = 5 := by
        rcases ht with h9 | h10 | h11 | h12
        · left; exact add_right_cancel (show fn0 + 7 = 2 + 7 by rw [hfn, h9]; norm_num)
        · right; left; exact add_right_cancel (show fn0 + 7 = 3 + 7 by rw [hfn, h10]; norm_num)
        · right; right; left; exact add_right_cancel (show fn0 + 7 = 4 + 7 by rw [hfn, h11]; norm_num)
        · right; right; right; exact add_right_cancel (show fn0 + 7 = 5 + 7 by rw [hfn, h12]; norm_num)
      obtain ⟨fna1, fna2⟩ := hf25 hfn25
      obtain ⟨_, q1, q3, q2_0, _⟩ := segPRel_right (hP (j' + 1) hj1)
      obtain ⟨_, r1, r3, r2_0, _⟩ := segPRel_right (hP _ he1lt)
      exact Or.inr (Or.inr (Or.inl ⟨ht, by rw [hidx1]; simpa using hj1,
        by rw [hidx1, q3]; exact hf1, by rw [hidx1, q1]; simpa using he1lt,
        by rw [hidx1, q1, r3]; exact hf2, by rw [hidx1, q1, r1, he2], hfn,
        by rw [fna1, hidx1, q2_0 hf1, ha1], by rw [fna2, hidx1, q1, r2_0 hf2, ha2]⟩))
    · have hfn67 : fn0 = 6 ∨ fn0 = 7 := by
        rcases ht with h13 | h14
        · left; exact add_right_cancel (show fn0 + 7 = 6 + 7 by rw [hfn, h13]; norm_num)
        · right; exact add_right_cancel (show fn0 + 7 = 7 + 7 by rw [hfn, h14]; norm_num)
      obtain ⟨fna1, fna2⟩ := hf67 hfn67
      obtain ⟨_, q1, q3, _, q2_ne⟩ := segPRel_right (hP (j' + 1) hj1)
      obtain ⟨_, r1, r3, _, r2_ne⟩ := segPRel_right (hP _ he1lt)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, by rw [hidx1]; simpa using hj1,
        by rw [hidx1, q3]; exact hf1, by rw [hidx1, q1]; simpa using he1lt,
        by rw [hidx1, q1, r3]; exact hf2, by rw [hidx1, q1, r1, he2], hfn,
        by rw [fna1, hidx1, q2_ne (by rw [hf1]; norm_num), ha1],
        by rw [fna2, hidx1, q1, r2_ne (by rw [hf2]; norm_num), ha2]⟩)))
    · have hfn89 : fn0 = 8 ∨ fn0 = 9 := by
        rcases ht with h15 | h16
        · left; exact add_right_cancel (show fn0 + 7 = 8 + 7 by rw [hfn, h15]; norm_num)
        · right; exact add_right_cancel (show fn0 + 7 = 9 + 7 by rw [hfn, h16]; norm_num)
      obtain ⟨fna1, _⟩ := hf89 hfn89
      obtain ⟨_, q1, q3, _, q2_ne⟩ := segPRel_right (hP (j' + 1) hj1)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, by rw [hidx1]; simpa using hj1,
        by rw [hidx1, q3]; exact hf1, by rw [hidx1, q1, he1], hfn,
        by rw [fna1, hidx1, q2_ne (by rw [hf1]; norm_num), ha1]⟩)))

private lemma unwrapImpV_right {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nF₂ offF₁ offF₂ offF idx p q : V}
    (hF : ∀ k' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + k') + f) (dagF c d offF (nF₁ + k') f))
    (h : UnwrapImpV c₂ d₂ nF₂ offF₂ idx p q) :
    UnwrapImpV c d (nF₁ + nF₂) offF (nF₁ + idx) (nF₁ + p) (nF₁ + q) := by
  rcases h with ⟨hidx, ht7, ha1, hp, hq⟩
  obtain ⟨f0, _, _, _, _, _, _, f67, _⟩ := segFRel_right (hF idx hidx)
  obtain ⟨fa1, fa2⟩ := f67 (Or.inr ht7)
  obtain ⟨_, _, f1n, _, _, _, _, _, _⟩ := segFRel_right (hF _ ha1)
  refine ⟨by simpa using hidx, by rw [f0]; exact ht7, by rw [fa1]; simpa using ha1,
    by rw [fa1, f1n, hp], by rw [fa2, hq]⟩

private lemma stepRecOkV_right {restrict : Bool}
    {c₁ d₁ c₂ d₂ c d nT₁ nF₁ nR₁ nS₁ nP₁ nT₂ nF₂ nR₂ nS₂ nP₂
      offF₁ offF₂ offR₁ offR₂ offS₁ offS₂ offP₁ offP₂ offH₂ offD₂ offPow₂
      offF offR offS offP offH offD offPow newForm lastS₁ lastS₂ conclP₁ conclP₂ i' : V}
    (hi' : i' < nS₂)
    (hT : ∀ k' < nT₂, ∀ f < 5, segTRel c₁ d₁ c₂ d₂ nT₁ (5 * (nT₁ + k') + f) (dagT c d (nT₁ + k') f))
    (hF : ∀ k' < nF₂, ∀ f < 7, segFRel c₁ d₁ c₂ d₂ nT₁ nF₁ offF₁ offF₂ (7 * (nF₁ + k') + f) (dagF c d offF (nF₁ + k') f))
    (hR : ∀ k' < nR₂, ∀ f < 8, segRRel c₁ d₁ c₂ d₂ nT₁ nF₁ nR₁ offF₂ offR₁ offR₂ (8 * (nR₁ + k') + f) (dagR c d offR (nR₁ + k') f))
    (hS : ∀ k' < nS₂, ∀ f < 6, segSRel c₁ d₁ c₂ d₂ nF₁ nR₁ nS₁ nS₂ nP₁ offS₁ offS₂
      newForm lastS₁ lastS₂ conclP₁ conclP₂ (6 * (nS₁ + k') + f) (dagS c d offS (nS₁ + k') f))
    (hP : ∀ k' < nP₂, ∀ f < 4, segPRel c₁ d₁ c₂ d₂ nT₁ nF₁ nP₁ offP₁ offP₂ (4 * (nP₁ + k') + f) (dagP c d offP (nP₁ + k') f))
    (hH : ∀ j' ≤ nP₂, dagH c d offH (nP₁ + j') = dagH c₂ d₂ offH₂ j')
    (hD : ∀ j' ≤ nP₂, dagDH c d offD (nP₁ + j') = dagDH c₂ d₂ offD₂ j')
    (hPow₂ : ∀ k ≤ nP₂, dagP32 c₂ d₂ offPow₂ k = Exp.exp (5 * k))
    (hPow : ∀ k ≤ nP₁ + nP₂, dagP32 c d offPow k = Exp.exp (5 * k))
    (hPok₂ : ∀ j' < nP₂, ParseRecOkV c₂ d₂ nT₂ nF₂ nP₂ offF₂ offP₂ j')
    (h : StepRecOkV restrict c₂ d₂ nT₂ nF₂ nR₂ nP₂ offF₂ offR₂ offS₂ offP₂ offH₂ offD₂ offPow₂ i') :
    StepRecOkV restrict c d (nT₁ + nT₂) (nF₁ + nF₂) (nR₁ + nR₂) (nP₁ + nP₂)
      offF offR offS offP offH offD offPow (nS₁ + i') := by
  have hu := fun {idx p q} => unwrapImpV_right hF (idx := idx) (p := p) (q := q)
  obtain ⟨hs0, hs1, ha1_0, ha1_R, ha1_S, ha2_0, ha2_P, ha2_R, ha2_S, ha34_11, ha34_ne⟩ :=
    segSRel_right hi' (hS i' hi')
  have hfm := h.1
  obtain ⟨fm0, fm3, _, _, _, _, _, _, fm89⟩ := segFRel_right (hF _ hfm)
  simp only [StepRecOkV, hs0, hs1, fm0, fm3]
  refine ⟨by simpa using hfm, h.2.1, ?_, ?_⟩
  · rcases h.2.2.1 with hr11 | ⟨ha3, ha4⟩
    · exact Or.inl hr11
    · by_cases h11 : dagS c₂ d₂ offS₂ i' 1 = 11
      · exact Or.inl h11
      · obtain ⟨h4, h5⟩ := ha34_ne h11
        exact Or.inr ⟨by rw [h4]; exact ha3, by rw [h5]; exact ha4⟩
  · rcases h.2.2.2 with ⟨hr0, a1z, a2z, hft0⟩ |
      ⟨hr1, a1z, a2z, p, rhs, q, p', u1, u2, hp⟩ |
      ⟨hr2, a1z, a2z, lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2, u1, u2, u3, u4, u5, u6, heqs⟩ |
      ⟨hr3, a1z, a2z, lhs, rhs, np, nq, q, p, u1, u2, u3, hp, hq, hnp, hnq⟩ |
      ⟨hr4, a2z, ha1, lhs, rhs, u1, hll, hlt, r0, r1, r3, r4, r5⟩ |
      ⟨hr5, a1z, a2z, lhs, rhs, ap, aq, p1, q1, u1, hll, u2, hlt, u3, hap, haq, ht1, ht2, ha1', ha2'⟩ |
      ⟨hr6, a2z, ha1, lhs, rhs, u1, hrl, hrt, r0, r1, r3, r4, r5⟩ |
      ⟨hr7, ha2, hpf, hpn, m, ha1m, hend, hhor⟩ |
      ⟨hr8, ha1, ha2, phi0, rhs, sa, ca, phi1, phiS, u1, u2, hsa, hca, hst, hct, u3,
        htz, hca1, hphi, r0, r1, r2, r3, r4, r5, s0, s1, s3, s4, s5, hrest⟩ |
      ⟨hr9, ha1, ha2, p, q, u1, hp, hq⟩ |
      ⟨hr10, ha1, ha2, hft8, r0, r1, r3, r4, r5⟩ |
      ⟨hr11, ha1, ha2, ha3, ha4, ha31, h3f, h3n, h3t, h4f, h4n, hpl, hprn, len, hlen, he1, he2, hhor⟩
    · exact Or.inl ⟨hr0, by rw [ha1_0 (Or.inl hr0)]; exact a1z,
        by rw [ha2_0 (Or.inl hr0)]; exact a2z, hft0⟩
    · exact Or.inr (Or.inl ⟨hr1, by rw [ha1_0 (Or.inr (Or.inl hr1))]; exact a1z,
        by rw [ha2_0 (Or.inr (Or.inl hr1))]; exact a2z,
        nF₁ + p, nF₁ + rhs, nF₁ + q, nF₁ + p', hu u1, hu u2, by rw [hp]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr2, by rw [ha1_0 (Or.inr (Or.inr (Or.inl hr2)))]; exact a1z,
        by rw [ha2_0 (Or.inr (Or.inr (Or.inl hr2)))]; exact a2z,
        nF₁ + lhs, nF₁ + rhs, nF₁ + p1, nF₁ + qr, nF₁ + pq, nF₁ + pr, nF₁ + q1, nF₁ + r1,
        nF₁ + p2, nF₁ + q2, nF₁ + p3, nF₁ + r2,
        hu u1, hu u2, hu u3, hu u4, hu u5, hu u6,
        by rw [heqs.1], by rw [heqs.2.1], by rw [heqs.2.2.1], by rw [heqs.2.2.2]⟩))
    · obtain ⟨_, _, hpn, _, _, _, _, _, _⟩ := segFRel_right (hF _ hp)
      obtain ⟨_, _, hqn, _, _, _, _, _, _⟩ := segFRel_right (hF _ hq)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr3,
        by rw [ha1_0 (Or.inr (Or.inr (Or.inr (Or.inl hr3))))]; exact a1z,
        by rw [ha2_0 (Or.inr (Or.inr (Or.inr (Or.inl hr3))))]; exact a2z,
        nF₁ + lhs, nF₁ + rhs, nF₁ + np, nF₁ + nq, nF₁ + q, nF₁ + p,
        hu u1, hu u2, hu u3, by simpa using hp, by simpa using hq,
        by rw [hpn, hnp], by rw [hqn, hnq]⟩)))
    · obtain ⟨hl0, _, _, _, _, _, _, _, hl89⟩ := segFRel_right (hF _ hll)
      obtain ⟨hla1, _⟩ := hl89 (Or.inl hlt)
      obtain ⟨rr0, rr1, rr3, _, _, _, rr45_ne, _, _, _, _⟩ := segRRel_right (hR _ ha1)
      obtain ⟨rr4, rr5⟩ := rr45_ne (by rw [r0]; norm_num)
      have ha1_eq := ha1_R (Or.inl hr4)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr4,
        by rw [ha2_0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr4)))))]; exact a2z,
        by rw [ha1_eq]; simpa using ha1, nF₁ + lhs, nF₁ + rhs, hu u1, by simpa using hll,
        by rw [hl0]; exact hlt,
        by rw [ha1_eq, rr0]; exact r0, by rw [ha1_eq, rr1]; exact r1,
        by rw [ha1_eq, rr3]; exact r3, by rw [ha1_eq, rr4, hla1, r4],
        by rw [ha1_eq, rr5, r5]⟩))))
    · obtain ⟨hl0, _, _, _, _, _, _, _, hl89⟩ := segFRel_right (hF _ hll)
      obtain ⟨hla1, _⟩ := hl89 (Or.inl hlt)
      obtain ⟨ap0, _, _, _, _, _, _, _, ap89⟩ := segFRel_right (hF _ hap)
      obtain ⟨apa1, _⟩ := ap89 (Or.inl ht1)
      obtain ⟨aq0, _, _, _, _, _, _, _, aq89⟩ := segFRel_right (hF _ haq)
      obtain ⟨aqa1, _⟩ := aq89 (Or.inl ht2)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr5,
        by rw [ha1_0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr5)))))]; exact a1z,
        by rw [ha2_0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr5))))))]; exact a2z,
        nF₁ + lhs, nF₁ + rhs, nF₁ + ap, nF₁ + aq, nF₁ + p1, nF₁ + q1,
        hu u1, by simpa using hll, hu u2, by rw [hl0]; exact hlt,
        by rw [hla1]; exact hu u3, by simpa using hap, by simpa using haq,
        by rw [ap0]; exact ht1, by rw [aq0]; exact ht2,
        by rw [apa1, ha1'], by rw [aqa1, ha2']⟩)))))
    · obtain ⟨hrf0, _, _, _, _, _, _, _, hrf89⟩ := segFRel_right (hF _ hrl)
      obtain ⟨hrfa1, _⟩ := hrf89 (Or.inl hrt)
      obtain ⟨rr0, rr1, rr3, _, _, _, rr45_ne, _, _, _, _⟩ := segRRel_right (hR _ ha1)
      obtain ⟨rr4, rr5⟩ := rr45_ne (by rw [r0]; norm_num)
      have ha1_eq := ha1_R (Or.inr (Or.inl hr6))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr6,
        by rw [ha2_0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr6))))))]; exact a2z,
        by rw [ha1_eq]; simpa using ha1, nF₁ + lhs, nF₁ + rhs, hu u1, by simpa using hrl,
        by rw [hrf0]; exact hrt,
        by rw [ha1_eq, rr0]; exact r0, by rw [ha1_eq, rr1]; exact r1,
        by rw [ha1_eq, rr3]; exact r3, by rw [ha1_eq, rr4, r4],
        by rw [ha1_eq, rr5, hrfa1, r5]⟩))))))
    · have ha1_eq := ha1_0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr7)))))
      have ha2_eq := ha2_P hr7
      obtain ⟨_, p1, p3, _, p2_ne⟩ := segPRel_right (hP _ ha2)
      have hp2 := p2_ne (by rw [hpf]; norm_num)
      have he_le : dagP c₂ d₂ offP₂ (dagS c₂ d₂ offS₂ i' 3) 1 ≤ nP₂ := (hPok₂ _ ha2).2.1
      have hlen_le : ((toksOfForm paMinusAxioms[m.val]).length : V) ≤ nP₂ := by
        calc ((toksOfForm paMinusAxioms[m.val]).length : V)
            ≤ dagS c₂ d₂ offS₂ i' 3 + ((toksOfForm paMinusAxioms[m.val]).length : V) := le_add_self
          _ = dagP c₂ d₂ offP₂ (dagS c₂ d₂ offS₂ i' 3) 1 := hend.symm
          _ ≤ nP₂ := he_le
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hr7,
        by rw [ha2_eq]; simpa using ha2, by rw [ha2_eq, p3]; exact hpf,
        by rw [ha2_eq, hp2, hpn], m, by rw [ha1_eq]; exact ha1m,
        by rw [ha2_eq, p1, hend]; ring, ?_⟩)))))))
      rw [ha2_eq, p1, hH _ (le_of_lt ha2), hH _ he_le,
        hPow _ (le_trans hlen_le le_add_self)]
      rw [hPow₂ _ hlen_le] at hhor
      exact hhor
    · have ha1_eq := ha1_R (Or.inr (Or.inr hr8))
      have ha2_eq := ha2_R (Or.inl hr8)
      obtain ⟨sa0, _, _, _, _, _, _, _, sa89⟩ := segFRel_right (hF _ hsa)
      obtain ⟨saa1, _⟩ := sa89 (Or.inl hst)
      obtain ⟨ca0, _, _, _, _, _, _, _, ca89⟩ := segFRel_right (hF _ hca)
      obtain ⟨caa1, _⟩ := ca89 (Or.inl hct)
      obtain ⟨_, _, _, phi5, _, _, _, _, _⟩ := segFRel_right (hF _ hca1)
      obtain ⟨r1_0, r1_1, r1_3, r1_2_0, _, _, r1_45, _, _, _, _⟩ := segRRel_right (hR _ ha1)
      obtain ⟨r1_4, r1_5⟩ := r1_45 (by rw [r0]; norm_num)
      obtain ⟨tz0, _, _, _, _⟩ := segTRel_right (hT _ htz)
      obtain ⟨r2_0, r2_1, r2_3, _, _, _, r2_45, _, _, _, _⟩ := segRRel_right (hR _ ha2)
      obtain ⟨r2_4, r2_5⟩ := r2_45 (by rw [s0]; norm_num)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hr8, by rw [ha1_eq]; simpa using ha1, by rw [ha2_eq]; simpa using ha2,
         nF₁ + phi0, nF₁ + rhs, nF₁ + sa, nF₁ + ca, nF₁ + phi1, nF₁ + phiS,
         hu u1, hu u2, by simpa using hsa, by simpa using hca,
         by rw [sa0]; exact hst, by rw [ca0]; exact hct,
         by rw [saa1]; exact hu u3,
         by rw [ha1_eq, r1_2_0 r1]; simpa using htz,
         by rw [caa1]; simpa using hca1,
         by rw [caa1, hphi],
         by rw [ha1_eq, r1_0]; exact r0, by rw [ha1_eq, r1_1]; exact r1,
         by rw [ha1_eq, r1_2_0 r1, tz0]; exact r2,
         by rw [ha1_eq, r1_3]; exact r3, by rw [ha1_eq, r1_4, r4], by rw [ha1_eq, r1_5, r5],
         by rw [ha2_eq, r2_0]; exact s0, by rw [ha2_eq, r2_1]; exact s1,
         by rw [ha2_eq, r2_3]; exact s3, by rw [ha2_eq, r2_4, s4], by rw [ha2_eq, r2_5, s5],
         ?_⟩))))))))
      cases restrict
      · trivial
      · rw [caa1, phi5]; exact hrest
    · have ha1_eq := ha1_S (Or.inl hr9)
      have ha2_eq := ha2_S (Or.inl hr9)
      obtain ⟨s1_0, _⟩ := segSRel_right (lt_trans ha1 hi') (hS _ (lt_trans ha1 hi'))
      obtain ⟨s2_0, _⟩ := segSRel_right (lt_trans ha2 hi') (hS _ (lt_trans ha2 hi'))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hr9, by rw [ha1_eq]; simpa using ha1, by rw [ha2_eq]; simpa using ha2,
         nF₁ + p, nF₁ + q, by rw [ha1_eq, s1_0]; exact hu u1,
         by rw [ha2_eq, s2_0, hp], by rw [hq]⟩)))))))))
    · have ha1_eq := ha1_S (Or.inr (Or.inl hr10))
      have ha2_eq := ha2_R (Or.inr hr10)
      obtain ⟨s1_0, _⟩ := segSRel_right (lt_trans ha1 hi') (hS _ (lt_trans ha1 hi'))
      obtain ⟨fma1, _⟩ := fm89 (Or.inl hft8)
      obtain ⟨rr0, rr1, rr3, _, _, _, rr45_ne, _, _, _, _⟩ := segRRel_right (hR _ ha2)
      obtain ⟨rr4, rr5⟩ := rr45_ne (by rw [r0]; norm_num)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hr10, by rw [ha1_eq]; simpa using ha1, by rw [ha2_eq]; simpa using ha2, hft8,
         by rw [ha2_eq, rr0]; exact r0, by rw [ha2_eq, rr1]; exact r1,
         by rw [ha2_eq, rr3]; exact r3, by rw [ha2_eq, rr4, ha1_eq, s1_0, r4],
         by rw [ha2_eq, rr5, fma1, r5]⟩))))))))))
    · have ha1_eq := ha1_S (Or.inr (Or.inr hr11))
      have ha2_eq := ha2_S (Or.inr hr11)
      obtain ⟨ha3_eq, ha4_eq⟩ := ha34_11 hr11
      obtain ⟨s1_0, _⟩ := segSRel_right (lt_trans ha1 hi') (hS _ (lt_trans ha1 hi'))
      obtain ⟨s2_0, _⟩ := segSRel_right (lt_trans ha2 hi') (hS _ (lt_trans ha2 hi'))
      obtain ⟨p30, _, p33, _, p32_ne⟩ := segPRel_right (hP _ ha3)
      obtain ⟨_, p41, p43, _, p42_ne⟩ := segPRel_right (hP _ ha4)
      obtain ⟨_, pL1, _, _, _⟩ := segPRel_right (hP _ ha31)
      obtain ⟨_, _, pR3, pR2_0, pR2_ne⟩ := segPRel_right (hP _ hpl)
      have ha31_eq : nP₁ + dagS c₂ d₂ offS₂ i' 4 + 1 = nP₁ + (dagS c₂ d₂ offS₂ i' 4 + 1) := by ring
      -- Note `parse[pL_end]` is a formula because `parse[a3]` has `tok = 14` and `isForm = 1`?
      -- Wait: `hprn : dagP c₂ d₂ offP₂ pL_end 2 = dagS c₂ d₂ offS₂ i' 0`!
      -- Does `parse[pL_end]` have `isForm = 1`? Check! Wait: `pR2_ne` needs `isForm ≠ 0`!
      have hpR_isF : dagP c₂ d₂ offP₂ (dagP c₂ d₂ offP₂ (dagS c₂ d₂ offS₂ i' 4 + 1) 1) 3 ≠ 0 := by
        have hp3 := hPok₂ _ ha3
        rcases hp3.2.2 with ⟨his0, _⟩ | ⟨_, _, hcases⟩
        · rw [h3f] at his0; exact absurd his0 (by norm_num)
        · rw [h3t] at hcases
          rcases hcases with ⟨ht', _⟩ | ⟨ht', _⟩ | ⟨ht' | ht' | ht' | ht', _⟩ | ⟨_, _, _, _, hRf, _⟩ | ⟨ht' | ht', _⟩
          all_goals first | exact absurd ht' (by norm_num) | (rw [hRf]; norm_num)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hr11, by rw [ha1_eq]; simpa using ha1, by rw [ha2_eq]; simpa using ha2,
         by rw [ha3_eq]; simpa using ha3, by rw [ha4_eq]; simpa using ha4,
         by rw [ha3_eq, ha31_eq]; simpa using ha31,
         by rw [ha3_eq, p33]; exact h3f,
         by rw [ha3_eq, p32_ne (by rw [h3f]; norm_num), ha1_eq, s1_0, h3n],
         by rw [ha3_eq, p30]; exact h3t,
         by rw [ha4_eq, p43]; exact h4f,
         by rw [ha4_eq, p42_ne (by rw [h4f]; norm_num), ha2_eq, s2_0, h4n],
         by rw [ha3_eq, ha31_eq, pL1]; simpa using hpl,
         by rw [ha3_eq, ha31_eq, pL1, pR2_ne hpR_isF, hprn],
         len, lt_of_lt_of_le hlen (add_le_add le_add_self (le_refl 1)),
         by rw [ha3_eq, ha31_eq, pL1, ← he1]; ring,
         by rw [ha4_eq, p41, ← he2]; ring, ?_⟩))))))))))
      have hlen_le : len ≤ nP₂ := le_iff_lt_succ.mpr hlen
      rw [ha3_eq, ha31_eq, pL1, ha4_eq, p41, hH _ (le_of_lt ha31), hH _ (hPok₂ _ ha31).2.1,
        hD _ (le_of_lt ha4), hD _ (hPok₂ _ ha4).2.1, hPow _ (le_trans hlen_le le_add_self)]
      rw [hPow₂ _ hlen_le] at hhor
      exact hhor

/-- Additive internalized Modus Ponens (`boxCoreV_dist`) in `𝗜𝚺₁`:
given a length-`≤ a` DAG proof of `φ 🡒 ψ` (coded as `codeImpV x y`) and a length-`≤ b` DAG proof
of `φ` (coded as `x`), concatenating the two proofs with one `ParseMP` step yields a
length-`≤ a + b + 1` DAG proof of `ψ` (coded as `y`). -/
theorem boxCoreV_dist {restrict : Bool} {a b x y : V}
    (h1 : BoxCoreV restrict a (codeImpV x y)) (h2 : BoxCoreV restrict b x) :
    BoxCoreV restrict (a + b + 1) y := by
  rcases h1 with ⟨c₁, d₁, nT₁, hnT₁, nF₁, hnF₁, nR₁, hnR₁, nS₁, hnS₁, nP₁, hnP₁, conclP₁, hcP₁, hv₁⟩
  rcases h2 with ⟨c₂, d₂, nT₂, hnT₂, nF₂, hnF₂, nR₂, hnR₂, nS₂, hnS₂, nP₂, hnP₂, conclP₂, hcP₂, hv₂⟩
  -- Check EFQ fast paths first
  rcases hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨lastIdx₁, hlast₁, hlastEq₁, hbot₁ | hnorm₁⟩
  · have h1y : BoxCoreV restrict a y :=
      ⟨c₁, d₁, nT₁, hnT₁, nF₁, hnF₁, nR₁, hnR₁, nS₁, hnS₁, nP₁, hnP₁, conclP₁, hcP₁,
        hv₁.1, hv₁.2.1, hv₁.2.2.1, hv₁.2.2.2.1, hv₁.2.2.2.2.1, hv₁.2.2.2.2.2.1,
        hv₁.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.2.1,
        hv₁.2.2.2.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.2.2.2.2.1,
        hv₁.2.2.2.2.2.2.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ⟨lastIdx₁, hlast₁, hlastEq₁, Or.inl hbot₁⟩⟩
    exact boxCoreV_mono (le_trans le_self_add le_self_add) h1y
  rcases hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨lastIdx₂, hlast₂, hlastEq₂, hbot₂ | hnorm₂⟩
  · have h2y : BoxCoreV restrict b y :=
      ⟨c₂, d₂, nT₂, hnT₂, nF₂, hnF₂, nR₂, hnR₂, nS₂, hnS₂, nP₂, hnP₂, conclP₂, hcP₂,
        hv₂.1, hv₂.2.1, hv₂.2.2.1, hv₂.2.2.2.1, hv₂.2.2.2.2.1, hv₂.2.2.2.2.2.1,
        hv₂.2.2.2.2.2.2.1, hv₂.2.2.2.2.2.2.2.1, hv₂.2.2.2.2.2.2.2.2.1,
        hv₂.2.2.2.2.2.2.2.2.2.1, hv₂.2.2.2.2.2.2.2.2.2.2.1, hv₂.2.2.2.2.2.2.2.2.2.2.2.1,
        hv₂.2.2.2.2.2.2.2.2.2.2.2.2.1, hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ⟨lastIdx₂, hlast₂, hlastEq₂, Or.inl hbot₂⟩⟩
    exact boxCoreV_mono (le_trans le_add_self le_self_add) h2y
  -- Normal case: decompose Proof 1's `⋎` conclusion and match Proof 2's antecedent
  obtain ⟨hc1_lt, heL_lt, htok₁, hRf, hR_node_lt, hR_bv0, lenL, hlenL_le, lenR, hlenR_le,
    heL_eq, he₂_eq, heR_eq, hHL_eq, hD₂_eq, hHR_eq⟩ :=
    parse_imp_decomp hv₁ hv₂ hlast₁ hnorm₁ hnorm₂
  set offF₁ := dagOffF nT₁; set offR₁ := dagOffR nT₁ nF₁; set offS₁ := dagOffS nT₁ nF₁ nR₁
  set offP₁ := dagOffP nT₁ nF₁ nR₁ nS₁; set offH₁ := dagOffH nT₁ nF₁ nR₁ nS₁ nP₁
  set offD₁ := dagOffD nT₁ nF₁ nR₁ nS₁ nP₁; set offPow₁ := dagOffPow nT₁ nF₁ nR₁ nS₁ nP₁
  set offF₂ := dagOffF nT₂; set offR₂ := dagOffR nT₂ nF₂; set offS₂ := dagOffS nT₂ nF₂ nR₂
  set offP₂ := dagOffP nT₂ nF₂ nR₂ nS₂; set offH₂ := dagOffH nT₂ nF₂ nR₂ nS₂ nP₂
  set offD₂ := dagOffD nT₂ nF₂ nR₂ nS₂ nP₂; set offPow₂ := dagOffPow nT₂ nF₂ nR₂ nS₂ nP₂
  set eL := dagP c₁ d₁ offP₁ (conclP₁ + 1) 1
  set newForm := dagP c₁ d₁ offP₁ eL 2
  set nT := nT₁ + nT₂; set nF := nF₁ + nF₂; set nR := nR₁ + nR₂
  set nS := nS₁ + nS₂ + 1; set nP := nP₁ + nP₂
  set offF := dagOffF nT; set offR := dagOffR nT nF; set offS := dagOffS nT nF nR
  set offP := dagOffP nT nF nR nS; set offH := dagOffH nT nF nR nS nP
  set offD := dagOffD nT nF nR nS nP; set offPow := dagOffPow nT nF nR nS nP
  -- Construct concatenated Gödel-`β` witness `(c, d)`
  obtain ⟨c, d, hT_L, hT_R, hC_L, hC_R, hF_L, hF_R, hR_L, hR_R, hS_L, hS_R, hS_last,
    hP_L, hP_R, hH_L, hH_R, hD_L, hD_R, hPow_all⟩ :=
    concat_witness_exists hv₁ hv₂ hR_node_lt hlast₁ hlast₂
  have hnT_bd : nT ≤ a + b + 1 := le_trans (add_le_add hnT₁ hnT₂) le_self_add
  have hnF_bd : nF ≤ a + b + 1 := le_trans (add_le_add hnF₁ hnF₂) le_self_add
  have hnR_bd : nR ≤ a + b + 1 := le_trans (add_le_add hnR₁ hnR₂) le_self_add
  have hnS_bd : nS ≤ a + b + 1 := add_le_add (add_le_add hnS₁ hnS₂) (le_refl 1)
  have hnP_bd : nP ≤ a + b + 1 := le_trans (add_le_add hnP₁ hnP₂) le_self_add
  have heL_cat : eL < nP := lt_of_lt_of_le heL_lt le_self_add
  have hT_L' : ∀ i < nT₁, ∀ f < 5, dagT c₁ d₁ i f = dagT c d i f := fun i hi f hf => (hT_L i hi f hf).symm
  refine ⟨c, d, nT, hnT_bd, nF, hnF_bd, nR, hnR_bd, nS, hnS_bd, nP, hnP_bd, eL, heL_cat,
    hnT_bd, hnF_bd, hnR_bd, hnS_bd, hnP_bd,
    lt_of_lt_of_le one_pos le_add_self, heL_cat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC_L 0 (Arithmetic.zero_le nT₁)]; exact hv₁.2.2.2.2.2.2.2.1
  · rw [hC_R nT₂ (le_refl nT₂)]
    have hb₁ := hv₁.2.2.2.2.2.2.2.2.1
    have hb₂ := hv₂.2.2.2.2.2.2.2.2.1
    calc dagC c₁ d₁ nT₁ nT₁ + dagC c₂ d₂ nT₂ nT₂ + nF + nR + nS + nP
        = (dagC c₁ d₁ nT₁ nT₁ + nF₁ + nR₁ + nS₁ + nP₁) +
          (dagC c₂ d₂ nT₂ nT₂ + nF₂ + nR₂ + nS₂ + nP₂) + 1 := by simp only [nF, nR, nS, nP]; ring
      _ ≤ a + b + 1 := add_le_add (add_le_add hb₁ hb₂) (le_refl 1)
  · rw [hH_R nP₂ (le_refl nP₂)]; exact hv₂.2.2.2.2.2.2.2.2.2.1
  · rw [hD_R nP₂ (le_refl nP₂)]; exact hv₂.2.2.2.2.2.2.2.2.2.2.1
  · rw [hPow_all 0 (Arithmetic.zero_le nP), mul_zero, exp_zero]
  · -- Terms & cost steps
    intro i hi
    by_cases hi1 : i < nT₁
    · have ht1 := hv₁.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi1
      refine ⟨(termRecOkV_congr hi1 hT_L').mp ht1.1, ?_⟩
      simp only [TermCostStepV, nT, hT_L i hi1 0 (by norm_num), hT_L i hi1 1 (by norm_num),
        hC_L i (le_of_lt hi1), hC_L (i + 1) (lt_iff_succ_le.mp hi1)]
      exact ht1.2
    · have hge : nT₁ ≤ i := not_lt.mp hi1
      set i' := i - nT₁
      have hi_eq : nT₁ + i' = i := add_tsub_self_of_le hge
      have hi' : i' < nT₂ := by apply lt_of_add_lt_add_left (a := nT₁); rw [hi_eq]; exact hi
      have ht2 := hv₂.2.2.2.2.2.2.2.2.2.2.2.2.1 i' hi'
      rw [← hi_eq]
      refine ⟨termRecOkV_right hi' hT_R ht2.1, ?_⟩
      obtain ⟨h0, _, _, _, hn45⟩ := segTRel_right (hT_R i' hi')
      have hsucc : nT₁ + i' + 1 = nT₁ + (i' + 1) := by ring
      simp only [TermCostStepV, nT, h0, hsucc, hC_R i' (le_of_lt hi'), hC_R (i' + 1) (lt_iff_succ_le.mp hi')]
      rcases ht2.2 with ⟨ht23, hcs⟩ | ⟨hn2, hn3, hcs⟩
      · have hne45 : dagT c₂ d₂ i' 0 ≠ 4 ∧ dagT c₂ d₂ i' 0 ≠ 5 := by
          rcases ht23 with h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
        obtain ⟨h1, _⟩ := hn45 hne45
        left; refine ⟨ht23, ?_⟩; rw [h1, hcs]; ring
      · right; refine ⟨hn2, hn3, ?_⟩; rw [hcs]; ring
  · -- Forms & negations & rank bound
    intro i hi
    by_cases hi1 : i < nF₁
    · have hf1 := hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi1
      refine ⟨formStructOkV_left hi1 le_self_add le_self_add hT_L hF_L
          (fun j hj => (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1),
        formNegOkV_left hi1 le_self_add hF_L hf1.2.1, ?_⟩
      cases restrict
      · trivial
      · rw [hF_L i hi1 5 (by norm_num), hF_L i hi1 6 (by norm_num)]; exact hf1.2.2
    · have hge : nF₁ ≤ i := not_lt.mp hi1
      set i' := i - nF₁
      have hi_eq : nF₁ + i' = i := add_tsub_self_of_le hge
      have hi' : i' < nF₂ := by apply lt_of_add_lt_add_left (a := nF₁); rw [hi_eq]; exact hi
      have hf2 := hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i' hi'
      rw [← hi_eq]
      refine ⟨formStructOkV_right hi' hT_R hF_R
          (fun j' hj' => (hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').1),
        formNegOkV_right hi' hF_R hf2.2.1, ?_⟩
      cases restrict
      · trivial
      · obtain ⟨_, _, _, h5, h6, _, _, _, _⟩ := segFRel_right (hF_R i' hi')
        rw [h5, h6]; exact hf2.2.2
  · -- Rws
    intro e he
    by_cases he1 : e < nR₁
    · exact rwRecOkV_left he1 le_self_add le_self_add hT_L hF_L hR_L
        (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e he1)
    · have hge : nR₁ ≤ e := not_lt.mp he1
      set e' := e - nR₁
      have he_eq : nR₁ + e' = e := add_tsub_self_of_le hge
      have he' : e' < nR₂ := by apply lt_of_add_lt_add_left (a := nR₁); rw [he_eq]; exact he
      rw [← he_eq]
      exact rwRecOkV_right he' hT_R hF_R hR_R (hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e' he')
  · -- Parse & Horner
    intro j hj
    by_cases hj1 : j < nP₁
    · have hp1 := hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj1
      refine ⟨parseRecOkV_left hj1 le_self_add le_self_add le_self_add hT_L hF_L hP_L hp1.1, ?_⟩
      obtain ⟨hHs, ⟨ft, hft17, hftrel, hDs⟩, _⟩ := hp1.2
      have hsub1 : (nP₁ - (j + 1)) + 1 = nP₁ - j := by
        have h1 : (j + 1) + (nP₁ - (j + 1)) = j + (nP₁ - j) := by
          rw [add_tsub_self_of_le (lt_iff_succ_le.mp hj1), add_tsub_self_of_le (le_of_lt hj1)]
        have h2 : j + ((nP₁ - (j + 1)) + 1) = j + (nP₁ - j) := by rw [← h1]; ring
        exact add_left_cancel h2
      have hexp_s : Exp.exp (5 * (nP₁ - j)) = 32 * Exp.exp (5 * (nP₁ - (j + 1))) := by
        rw [← hsub1, mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * (nP₁ - (j + 1)))), exp_five_eq_32]
      refine ⟨?_, ⟨ft, hft17, by rw [hP_L j hj1 0 (by norm_num)]; exact hftrel, ?_⟩, ?_⟩
      · rw [hP_L j hj1 0 (by norm_num), hH_L j (le_of_lt hj1), hH_L (j + 1) (lt_iff_succ_le.mp hj1),
          hHs, hexp_s]; ring
      · rw [hD_L j (le_of_lt hj1), hD_L (j + 1) (lt_iff_succ_le.mp hj1), hDs, hexp_s]; ring
      · rw [hPow_all (j + 1) (lt_iff_succ_le.mp hj), hPow_all j (le_of_lt hj),
          mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * j)), exp_five_eq_32]
    · have hge : nP₁ ≤ j := not_lt.mp hj1
      set j' := j - nP₁
      have hj_eq : nP₁ + j' = j := add_tsub_self_of_le hge
      have hj' : j' < nP₂ := by apply lt_of_add_lt_add_left (a := nP₁); rw [hj_eq]; exact hj
      have hp2 := hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j' hj'
      rw [← hj_eq]
      refine ⟨parseRecOkV_right hj' hT_R hF_R hP_R hp2.1, ?_⟩
      obtain ⟨p0, _, _, _, _⟩ := segPRel_right (hP_R j' hj')
      obtain ⟨hHs, ⟨ft, hft17, hftrel, hDs⟩, _⟩ := hp2.2
      have hsucc : nP₁ + j' + 1 = nP₁ + (j' + 1) := by ring
      refine ⟨?_, ⟨ft, hft17, by rw [p0]; exact hftrel, ?_⟩, ?_⟩
      · rw [p0, hsucc, hH_R j' (le_of_lt hj'), hH_R (j' + 1) (lt_iff_succ_le.mp hj')]; exact hHs
      · rw [hsucc, hD_R j' (le_of_lt hj'), hD_R (j' + 1) (lt_iff_succ_le.mp hj')]; exact hDs
      · rw [hPow_all (nP₁ + j' + 1) (by rw [hj_eq]; exact lt_iff_succ_le.mp hj),
          hPow_all (nP₁ + j') (by rw [hj_eq]; exact le_of_lt hj),
          mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * (nP₁ + j'))), exp_five_eq_32]
  · -- Steps
    intro i hi
    by_cases hi1 : i < nS₁
    · exact stepRecOkV_left hi1 le_self_add le_self_add le_self_add le_self_add
        hT_L hF_L hR_L hS_L hP_L hH_L hD_L (dagP32_eq_exp hv₁) hPow_all
        (fun j hj => (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1.2.1)
        (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi1)
    · have hge1 : nS₁ ≤ i := not_lt.mp hi1
      by_cases hi2 : i < nS₁ + nS₂
      · set i' := i - nS₁
        have hi_eq : nS₁ + i' = i := add_tsub_self_of_le hge1
        have hi' : i' < nS₂ := by apply lt_of_add_lt_add_left (a := nS₁); rw [hi_eq]; exact hi2
        rw [← hi_eq]
        exact stepRecOkV_right hi' hT_R hF_R hR_R hS_R hP_R hH_R hD_R (dagP32_eq_exp hv₂) hPow_all
          (fun j' hj' => (hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').1)
          (hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i' hi')
      · have hi_last : i = nS₁ + nS₂ := le_antisymm (le_iff_lt_succ.mpr hi) (not_lt.mp hi2)
        subst hi_last
        obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := hS_last
        obtain ⟨s2_0, _⟩ := segSRel_right hlast₂ (hS_R lastIdx₂ hlast₂)
        obtain ⟨_, pc2_1, pc2_3, _, pc2_2⟩ := segPRel_right (hP_R conclP₂ hcP₂)
        simp only [StepRecOkV, nT, nF, nR, nS, nP, hs0, hs1, hs2, hs3, hs4, hs5]
        refine ⟨lt_of_lt_of_le hR_node_lt le_self_add,
          by rw [hF_L _ hR_node_lt 3 (by norm_num)]; exact hR_bv0, Or.inl trivial, ?_⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨trivial, lt_of_lt_of_le hlast₁ le_self_add, by simpa using hlast₂,
           lt_of_lt_of_le hcP₁ le_self_add, by simpa [nP] using hcP₂, lt_of_lt_of_le hc1_lt le_self_add,
           by rw [hP_L conclP₁ hcP₁ 3 (by norm_num)]; exact hnorm₁.1,
           by rw [hP_L conclP₁ hcP₁ 2 (by norm_num), hS_L lastIdx₁ hlast₁ 0 (by norm_num)]; exact hnorm₁.2.1,
           by rw [hP_L conclP₁ hcP₁ 0 (by norm_num)]; exact htok₁,
           by rw [pc2_3]; exact hnorm₂.1,
           by rw [pc2_2 (by rw [hnorm₂.1]; norm_num), s2_0, hnorm₂.2.1],
           by rw [hP_L (conclP₁ + 1) hc1_lt 1 (by norm_num)]; exact heL_cat,
           by rw [hP_L (conclP₁ + 1) hc1_lt 1 (by norm_num), hP_L eL heL_lt 2 (by norm_num)],
           lenL, le_iff_lt_succ.mp (le_trans hlenL_le le_self_add),
           by rw [hP_L (conclP₁ + 1) hc1_lt 1 (by norm_num)]; exact heL_eq,
           by rw [pc2_1, ← he₂_eq]; ring, ?_⟩))))))))))
        rw [hP_L (conclP₁ + 1) hc1_lt 1 (by norm_num), pc2_1,
          hH_L (conclP₁ + 1) (le_of_lt hc1_lt), hH_L eL (le_of_lt heL_lt),
          hD_R conclP₂ (le_of_lt hcP₂), hD_R _ (hv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 conclP₂ hcP₂).1.2.1,
          hPow_all lenL (le_trans hlenL_le le_self_add)]
        have hex := exp_five_mul_len_sub heL_eq (le_of_lt heL_lt)
        calc dagH c₁ d₁ offH₁ (conclP₁ + 1) + Exp.exp (5 * (nP₁ - (conclP₁ + 1))) * dagH c₂ d₂ offH₂ 0 +
              Exp.exp (5 * lenL) * dagDH c₂ d₂ offD₂ (dagP c₂ d₂ offP₂ conclP₂ 1)
            = (base32DualV x + Exp.exp (5 * lenL) * dagH c₁ d₁ offH₁ eL) +
              (Exp.exp (5 * lenL) * Exp.exp (5 * (nP₁ - eL))) * dagH c₂ d₂ offH₂ 0 +
              Exp.exp (5 * lenL) * dagDH c₂ d₂ offD₂ (dagP c₂ d₂ offP₂ conclP₂ 1) := by rw [hHL_eq, hex]
          _ = (base32DualV x + Exp.exp (5 * lenL) * dagDH c₂ d₂ offD₂ (dagP c₂ d₂ offP₂ conclP₂ 1)) +
              Exp.exp (5 * lenL) * (dagH c₁ d₁ offH₁ eL + Exp.exp (5 * (nP₁ - eL)) * dagH c₂ d₂ offH₂ 0) := by ring
          _ = dagDH c₂ d₂ offD₂ conclP₂ +
              Exp.exp (5 * lenL) * (dagH c₁ d₁ offH₁ eL + Exp.exp (5 * (nP₁ - eL)) * dagH c₂ d₂ offH₂ 0) := by rw [← hD₂_eq]
  · -- Final `ConclOkV`
    refine ⟨nS₁ + nS₂, lt_add_one (nS₁ + nS₂), rfl, Or.inr ?_⟩
    have heR_le : dagP c₁ d₁ offP₁ eL 1 ≤ nP₁ :=
      (hv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 eL heL_lt).1.2.1
    refine ⟨by rw [hP_L eL heL_lt 3 (by norm_num)]; exact hRf,
      by rw [hP_L eL heL_lt 2 (by norm_num), hS_last.1],
      lenR, le_iff_lt_succ.mp (le_trans hlenR_le le_self_add),
      by rw [hP_L eL heL_lt 1 (by norm_num)]; exact heR_eq, ?_⟩
    rw [hP_L eL heL_lt 1 (by norm_num), hH_L eL (le_of_lt heL_lt), hH_L _ heR_le,
      hPow_all lenR (le_trans hlenR_le le_self_add), hHR_eq, mul_add, ← mul_assoc,
      exp_five_mul_len_sub heR_eq heR_le]
    ring

end InternalDist

end SOA.Logic.ArithPA
