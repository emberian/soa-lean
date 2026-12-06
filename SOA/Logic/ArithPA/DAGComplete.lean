import SOA.Logic.ArithPA.DAGProof

set_option autoImplicit false

/-!
# Completeness, Universal Instantiation, and Propositional Combinators for `PADAGProof`

Completes the concrete Hilbert-DAG proof system for raw first-order Peano Arithmetic (`𝗣𝗔`)
and rank-bounded `𝗜𝚺₁`:

1. **Syntax & Rank Bounds (`maxBvar`, `bpRanks_rew_le`, `sentTokLen_subst_bnum*`):**
   bound-variable depth tracking (invariant under binary numeral substitution), subformula
   monotonicity and rewrite invariance of `bpRanks`, and linear token-length growth under
   multi-arity binary numeral substitution.
2. **Incremental DAG Builder (`DAGBuilder`):**
   monotonic backward-referencing builder for terms, dual formula pairs, rewrite witnesses
   (`kind ∈ 0..3`), Polish parse segments, and Hilbert steps (`rule ∈ 0..11`), with optional
   canonical hash-consing (`DAGBuilder.Canon`) and rank ceiling tracking for `𝗜𝚺₁`.
3. **Propositional Hilbert Combinators:**
   explicit sharp (`O(sentTokLen + maxBvar²)`) and pure quadratic (`O(sentTokLen²)`) bounds
   for `K`, `S`, `DNE`, `Contra`, `∼φ 🡒 (φ 🡒 ⊥)`, and `(φ 🡒 ⊥) 🡒 ∼φ` in both `𝗣𝗔` and
   rank-bounded `𝗜𝚺₁`.
4. **Universal Instantiation with `O(log₂ n)` Cost (`checkDAGCore_all_elim_bnum`):**
   sharply bounded instantiation with zero new `bvar` nodes and additive multi-arity
   corollaries (`proofSearchISigma1_univ_inst_1..4`) with no cross-terms.
5. **Cut-Free `LK` Completeness (`pa_complete_dag`, `isigma1_complete_dag`):**
   full completeness for `𝗣𝗔` and rank-bounded (`bpRank σ ≤ 8`) completeness for `𝗜𝚺₁`
   via `Foundation`'s `LK.Derivation.Canonical.hauptsatz`.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### 1. Bound-Variable Depth (`maxBvar`), Token Substitution Bounds, and `bpRanks` Algebra -/

/-- Maximum de Bruijn bound-variable index occurring in an `ℒₒᵣ`-semiterm (`0` if none). -/
def maxBvarTerm {ξ : Type*} {n : ℕ} : Semiterm ℒₒᵣ ξ n → ℕ
  | #x => x.val
  | &_ => 0
  | .func (arity := 0) .zero _ => 0
  | .func (arity := 0) .one _ => 0
  | .func (arity := 2) .add v => max (maxBvarTerm (v 0)) (maxBvarTerm (v 1))
  | .func (arity := 2) .mul v => max (maxBvarTerm (v 0)) (maxBvarTerm (v 1))

/-- Maximum de Bruijn bound-variable index occurring in an `ℒₒᵣ`-semiformula (`0` if none). -/
def maxBvar {ξ : Type*} : {n : ℕ} → ArithmeticSemiformula ξ n → ℕ
  | _, ⊤ => 0
  | _, ⊥ => 0
  | _, .rel (arity := 2) _ v => max (maxBvarTerm (v 0)) (maxBvarTerm (v 1))
  | _, .nrel (arity := 2) _ v => max (maxBvarTerm (v 0)) (maxBvarTerm (v 1))
  | _, φ ⋏ ψ => max (maxBvar φ) (maxBvar ψ)
  | _, φ ⋎ ψ => max (maxBvar φ) (maxBvar ψ)
  | _, ∀¹ φ => maxBvar φ
  | _, ∃¹ φ => maxBvar φ

lemma toksOfBvar_length (k : ℕ) : (toksOfBvar k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toksOfBvar, ih]

lemma maxBvarTerm_lt_tokLen {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) :
    maxBvarTerm t < (toksOfTerm t).length := by
  induction t with
  | bvar x => simp [maxBvarTerm, toksOfTerm, toksOfBvar_length]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => simp [maxBvarTerm, toksOfTerm]
    | 0, .one => simp [maxBvarTerm, toksOfTerm]
    | 2, .add =>
      have h0 := ih 0; have h1 := ih 1
      simp only [maxBvarTerm, toksOfTerm, List.length_cons, List.length_append]
      omega
    | 2, .mul =>
      have h0 := ih 0; have h1 := ih 1
      simp only [maxBvarTerm, toksOfTerm, List.length_cons, List.length_append]
      omega

lemma maxBvar_lt_tokLen {n : ℕ} (φ : ArithmeticSemisentence n) :
    maxBvar φ < (toksOfForm φ).length := by
  induction φ with
  | verum => simp [maxBvar, toksOfForm]
  | falsum => simp [maxBvar, toksOfForm]
  | @rel n ar r v =>
    match ar, r with
    | 2, .eq =>
      have h0 := maxBvarTerm_lt_tokLen (v 0)
      have h1 := maxBvarTerm_lt_tokLen (v 1)
      simp only [maxBvar, toksOfForm, List.length_cons, List.length_append]; omega
    | 2, .lt =>
      have h0 := maxBvarTerm_lt_tokLen (v 0)
      have h1 := maxBvarTerm_lt_tokLen (v 1)
      simp only [maxBvar, toksOfForm, List.length_cons, List.length_append]; omega
  | @nrel n ar r v =>
    match ar, r with
    | 2, .eq =>
      have h0 := maxBvarTerm_lt_tokLen (v 0)
      have h1 := maxBvarTerm_lt_tokLen (v 1)
      simp only [maxBvar, toksOfForm, List.length_cons, List.length_append]; omega
    | 2, .lt =>
      have h0 := maxBvarTerm_lt_tokLen (v 0)
      have h1 := maxBvarTerm_lt_tokLen (v 1)
      simp only [maxBvar, toksOfForm, List.length_cons, List.length_append]; omega
  | and φ ψ ihφ ihψ =>
    simp only [maxBvar, toksOfForm, List.length_cons, List.length_append]; omega
  | or φ ψ ihφ ihψ =>
    simp only [maxBvar, toksOfForm, List.length_cons, List.length_append]; omega
  | all φ ih =>
    simp only [maxBvar, toksOfForm, List.length_cons]; omega
  | exs φ ih =>
    simp only [maxBvar, toksOfForm, List.length_cons]; omega

theorem maxBvar_le_sentTokLen (φ : ArithmeticSentence) : maxBvar φ ≤ sentTokLen φ :=
  Nat.le_of_lt (maxBvar_lt_tokLen φ)

lemma maxBvar_neg {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    maxBvar (∼φ) = maxBvar φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | @rel n ar r v => cases r <;> rfl
  | @nrel n ar r v => cases r <;> rfl
  | and φ ψ ihφ ihψ =>
    change max (maxBvar (∼φ)) (maxBvar (∼ψ)) = max (maxBvar φ) (maxBvar ψ)
    rw [ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    change max (maxBvar (∼φ)) (maxBvar (∼ψ)) = max (maxBvar φ) (maxBvar ψ)
    rw [ihφ, ihψ]
  | all φ ih => change maxBvar (∼φ) = maxBvar φ; exact ih
  | exs φ ih => change maxBvar (∼φ) = maxBvar φ; exact ih

lemma maxBvar_imp {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    maxBvar (φ 🡒 ψ) = max (maxBvar φ) (maxBvar ψ) := by
  change max (maxBvar (∼φ)) (maxBvar ψ) = max (maxBvar φ) (maxBvar ψ)
  rw [maxBvar_neg]

lemma maxBvarTerm_bnumAux {ξ : Type*} {n : ℕ} (k : ℕ) :
    maxBvarTerm (bnumAux k : Semiterm ℒₒᵣ ξ n) = 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [bnumAux_zero, maxBvarTerm]
    | 1 => simp [bnumAux_one, maxBvarTerm]
    | k + 2 =>
      have ihq := ih (k / 2 + 1) (by omega)
      rw [bnumAux]
      split_ifs
      · simp [maxBvarTerm, ihq]
      · simp [maxBvarTerm, ihq]

lemma maxBvarTerm_emb {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) :
    maxBvarTerm (Rew.emb t : ArithmeticSemiterm ℕ n) = maxBvarTerm t := by
  induction t with
  | bvar x => rfl
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => rfl
    | 0, .one => rfl
    | 2, .add => simp [Rew.func, maxBvarTerm, ih 0, ih 1]
    | 2, .mul => simp [Rew.func, maxBvarTerm, ih 0, ih 1]

lemma maxBvar_emb {n : ℕ} (φ : ArithmeticSemisentence n) :
    maxBvar (Rewriting.emb φ : ArithmeticSemiformula ℕ n) = maxBvar φ := by
  induction φ using Semiformula.rec' with
  | hverum => rfl
  | hfalsum => rfl
  | hrel r v => cases r <;> simp [maxBvar, maxBvarTerm_emb]
  | hnrel r v => cases r <;> simp [maxBvar, maxBvarTerm_emb]
  | hand φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_and, maxBvar, ihφ, ihψ]
  | hor φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_or, maxBvar, ihφ, ihψ]
  | hall φ ih =>
    simp only [Rewriting.app_all, Rew.q_emb, maxBvar]; exact ih
  | hexs φ ih =>
    simp only [Rewriting.app_exs, Rew.q_emb, maxBvar]; exact ih

/-- A substitution vector whose entries are either identity bound variables `#i` or closed
`bnum`-like terms of token length `≤ B` (invariant under `bShift`, zero `maxBvar`). -/
def IsBnumSubst {n k : ℕ} (B : ℕ) (v : Fin n → ClosedSemiterm ℒₒᵣ k) : Prop :=
  ∀ i : Fin n,
    (∃ h : i.val < k, v i = #⟨i.val, h⟩) ∨
    (∃ m : ℕ, v i = bnumAux m ∧ (toksOfTerm (bnum m)).length ≤ B)

private lemma tokLen_bnumAux_eq (k n : ℕ) :
    (toksOfTerm (bnumAux k : ClosedSemiterm ℒₒᵣ n)).length =
      (toksOfTerm (bnum k)).length := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp [bnum, bnumAux_zero, toksOfTerm]
    | 1 => simp [bnum, bnumAux_one, toksOfTerm]
    | k + 2 =>
      have ihq := ih (k / 2 + 1) (by omega)
      simp only [bnum]
      conv_lhs => rw [bnumAux]
      conv_rhs => rw [bnumAux]
      split_ifs <;> simp [toksOfTerm, bnum] at ihq ⊢ <;> omega

lemma isBnumSubst_lift {n k B : ℕ} {v : Fin n → ClosedSemiterm ℒₒᵣ k}
    (hv : IsBnumSubst B v) :
    IsBnumSubst B (#0 :> (Rew.bShift ∘ v)) := by
  intro i
  cases i using Fin.cases with
  | zero => left; exact ⟨Nat.zero_lt_succ k, rfl⟩
  | succ j =>
    simp only [Matrix.cons_val_succ, Function.comp_apply]
    rcases hv j with ⟨hj, hveq⟩ | ⟨m, hveq, hlen⟩
    · left
      refine ⟨Nat.succ_lt_succ hj, ?_⟩
      rw [hveq]; rfl
    · right
      refine ⟨m, ?_, hlen⟩
      rw [hveq, rew_bnumAux]

private lemma maxBvarTerm_subst_of_isBnumSubst {n k B : ℕ} {v : Fin n → ClosedSemiterm ℒₒᵣ k}
    (hv : IsBnumSubst B v) (t : ClosedSemiterm ℒₒᵣ n) :
    maxBvarTerm (Rew.subst v t) ≤ maxBvarTerm t := by
  induction t with
  | bvar x =>
    simp only [Rew.subst_bvar]
    rcases hv x with ⟨_, hveq⟩ | ⟨m, hveq, _⟩
    · rw [hveq]; simp [maxBvarTerm]
    · rw [hveq, maxBvarTerm_bnumAux]; exact Nat.zero_le _
  | fvar x => exact Empty.elim x
  | @func ar f args ih =>
    match ar, f with
    | 0, .zero => simp [Rew.func, maxBvarTerm]
    | 0, .one => simp [Rew.func, maxBvarTerm]
    | 2, .add =>
      have h0 := ih 0; have h1 := ih 1
      simp only [Rew.func, maxBvarTerm, Function.comp_apply]
      exact max_le_max h0 h1
    | 2, .mul =>
      have h0 := ih 0; have h1 := ih 1
      simp only [Rew.func, maxBvarTerm, Function.comp_apply]
      exact max_le_max h0 h1

private lemma maxBvar_subst_of_isBnumSubst {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∀ {k B : ℕ} {v : Fin n → ClosedSemiterm ℒₒᵣ k}, IsBnumSubst B v →
      maxBvar (Rew.subst v ▹ φ) ≤ maxBvar φ := by
  induction φ using Semiformula.rec' with
  | hverum => intro _ _ _ _; simp [maxBvar]
  | hfalsum => intro _ _ _ _; simp [maxBvar]
  | hrel r args =>
    intro _ _ _ hv
    cases r <;> simp only [Semiformula.rew_rel, maxBvar] <;>
      exact max_le_max (maxBvarTerm_subst_of_isBnumSubst hv (args 0))
        (maxBvarTerm_subst_of_isBnumSubst hv (args 1))
  | hnrel r args =>
    intro _ _ _ hv
    cases r <;> simp only [Semiformula.rew_nrel, maxBvar] <;>
      exact max_le_max (maxBvarTerm_subst_of_isBnumSubst hv (args 0))
        (maxBvarTerm_subst_of_isBnumSubst hv (args 1))
  | hand φ ψ ihφ ihψ =>
    intro _ _ _ hv
    simp only [LogicalConnective.HomClass.map_and, maxBvar]
    exact max_le_max (ihφ hv) (ihψ hv)
  | hor φ ψ ihφ ihψ =>
    intro _ _ _ hv
    simp only [LogicalConnective.HomClass.map_or, maxBvar]
    exact max_le_max (ihφ hv) (ihψ hv)
  | hall φ ih =>
    intro _ _ _ hv
    simp only [Rewriting.app_all, Rew.q_subst, maxBvar]
    exact ih (isBnumSubst_lift hv)
  | hexs φ ih =>
    intro _ _ _ hv
    simp only [Rewriting.app_exs, Rew.q_subst, maxBvar]
    exact ih (isBnumSubst_lift hv)

private lemma tokLen_term_subst_of_isBnumSubst {n k B : ℕ} (hB : 1 ≤ B)
    {v : Fin n → ClosedSemiterm ℒₒᵣ k} (hv : IsBnumSubst B v) (t : ClosedSemiterm ℒₒᵣ n) :
    (toksOfTerm (Rew.subst v t)).length ≤ (toksOfTerm t).length * B := by
  induction t with
  | bvar x =>
    simp only [Rew.subst_bvar]
    rcases hv x with ⟨_, hveq⟩ | ⟨m, hveq, hlen⟩
    · rw [hveq]
      simp only [toksOfTerm, toksOfBvar_length]
      have : (x.val + 1) * 1 ≤ (x.val + 1) * B := Nat.mul_le_mul_left _ hB
      omega
    · rw [hveq, tokLen_bnumAux_eq]
      simp only [toksOfTerm, toksOfBvar_length]
      have : 1 * B ≤ (x.val + 1) * B := Nat.mul_le_mul_right _ (by omega)
      omega
  | fvar x => exact Empty.elim x
  | @func ar f args ih =>
    match ar, f with
    | 0, .zero => simp [Rew.func, toksOfTerm]; exact hB
    | 0, .one => simp [Rew.func, toksOfTerm]; exact hB
    | 2, .add =>
      have h0 := ih 0; have h1 := ih 1
      simp only [Rew.func, toksOfTerm, List.length_cons, List.length_append, Function.comp_apply]
      have hexp : ((toksOfTerm (args 0)).length + (toksOfTerm (args 1)).length + 1) * B =
          (toksOfTerm (args 0)).length * B + (toksOfTerm (args 1)).length * B + B := by ring
      omega
    | 2, .mul =>
      have h0 := ih 0; have h1 := ih 1
      simp only [Rew.func, toksOfTerm, List.length_cons, List.length_append, Function.comp_apply]
      have hexp : ((toksOfTerm (args 0)).length + (toksOfTerm (args 1)).length + 1) * B =
          (toksOfTerm (args 0)).length * B + (toksOfTerm (args 1)).length * B + B := by ring
      omega

lemma tokLen_form_subst_of_isBnumSubst {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∀ {k B : ℕ}, 1 ≤ B → ∀ {v : Fin n → ClosedSemiterm ℒₒᵣ k}, IsBnumSubst B v →
      (toksOfForm (Rew.subst v ▹ φ)).length ≤ (toksOfForm φ).length * B := by
  induction φ using Semiformula.rec' with
  | hverum => intro _ _ hB _ _; simp [toksOfForm]; exact hB
  | hfalsum => intro _ _ hB _ _; simp [toksOfForm]; exact hB
  | hrel r args =>
    intro _ B hB _ hv
    cases r
    · have h0 := tokLen_term_subst_of_isBnumSubst hB hv (args 0)
      have h1 := tokLen_term_subst_of_isBnumSubst hB hv (args 1)
      simp only [Semiformula.rew_rel, toksOfForm, List.length_cons, List.length_append]
      have hexp : ((toksOfTerm (args 0)).length + (toksOfTerm (args 1)).length + 1) * B =
          (toksOfTerm (args 0)).length * B + (toksOfTerm (args 1)).length * B + B := by ring
      omega
    · have h0 := tokLen_term_subst_of_isBnumSubst hB hv (args 0)
      have h1 := tokLen_term_subst_of_isBnumSubst hB hv (args 1)
      simp only [Semiformula.rew_rel, toksOfForm, List.length_cons, List.length_append]
      have hexp : ((toksOfTerm (args 0)).length + (toksOfTerm (args 1)).length + 1) * B =
          (toksOfTerm (args 0)).length * B + (toksOfTerm (args 1)).length * B + B := by ring
      omega
  | hnrel r args =>
    intro _ B hB _ hv
    cases r
    · have h0 := tokLen_term_subst_of_isBnumSubst hB hv (args 0)
      have h1 := tokLen_term_subst_of_isBnumSubst hB hv (args 1)
      simp only [Semiformula.rew_nrel, toksOfForm, List.length_cons, List.length_append]
      have hexp : ((toksOfTerm (args 0)).length + (toksOfTerm (args 1)).length + 1) * B =
          (toksOfTerm (args 0)).length * B + (toksOfTerm (args 1)).length * B + B := by ring
      omega
    · have h0 := tokLen_term_subst_of_isBnumSubst hB hv (args 0)
      have h1 := tokLen_term_subst_of_isBnumSubst hB hv (args 1)
      simp only [Semiformula.rew_nrel, toksOfForm, List.length_cons, List.length_append]
      have hexp : ((toksOfTerm (args 0)).length + (toksOfTerm (args 1)).length + 1) * B =
          (toksOfTerm (args 0)).length * B + (toksOfTerm (args 1)).length * B + B := by ring
      omega
  | hand φ ψ ihφ ihψ =>
    intro _ B hB _ hv
    have h0 := ihφ hB hv; have h1 := ihψ hB hv
    simp only [LogicalConnective.HomClass.map_and, toksOfForm, List.length_cons, List.length_append]
    have hexp : ((toksOfForm φ).length + (toksOfForm ψ).length + 1) * B =
        (toksOfForm φ).length * B + (toksOfForm ψ).length * B + B := by ring
    omega
  | hor φ ψ ihφ ihψ =>
    intro _ B hB _ hv
    have h0 := ihφ hB hv; have h1 := ihψ hB hv
    simp only [LogicalConnective.HomClass.map_or, toksOfForm, List.length_cons, List.length_append]
    have hexp : ((toksOfForm φ).length + (toksOfForm ψ).length + 1) * B =
        (toksOfForm φ).length * B + (toksOfForm ψ).length * B + B := by ring
    omega
  | hall φ ih =>
    intro _ B hB _ hv
    have h0 := ih hB (isBnumSubst_lift hv)
    simp only [Rewriting.app_all, Rew.q_subst, toksOfForm, List.length_cons]
    have hexp : ((toksOfForm φ).length + 1) * B = (toksOfForm φ).length * B + B := by ring
    omega
  | hexs φ ih =>
    intro _ B hB _ hv
    have h0 := ih hB (isBnumSubst_lift hv)
    simp only [Rewriting.app_exs, Rew.q_subst, toksOfForm, List.length_cons]
    have hexp : ((toksOfForm φ).length + 1) * B = (toksOfForm φ).length * B + B := by ring
    omega

theorem maxBvar_subst_bnum_fin {m : ℕ} (φ : ArithmeticSemisentence m) (ns : Fin m → ℕ) :
    maxBvar (Semiformula.subst φ (fun i => bnum (ns i))) ≤ maxBvar φ := by
  let B := ((List.finRange m).map fun j => (toksOfTerm (bnum (ns j))).length).sum
  have hv : IsBnumSubst B (fun i => bnum (ns i)) := fun i =>
    Or.inr ⟨ns i, rfl, List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩
  exact maxBvar_subst_of_isBnumSubst φ hv

theorem maxBvar_subst_bnum (φ : ArithmeticSemisentence 1) (k : ℕ) :
    maxBvar (Semiformula.subst φ ![bnum k]) ≤ maxBvar φ := by
  have hv : IsBnumSubst (6 * Nat.log2 k + 1) ![bnum k] := fun i => by
    fin_cases i; exact Or.inr ⟨k, rfl, bnum_tokLen_le k⟩
  exact maxBvar_subst_of_isBnumSubst φ hv

theorem maxBvar_subst_bnum2 (φ : ArithmeticSemisentence 2) (a b : ℕ) :
    maxBvar (Semiformula.subst φ ![bnum a, bnum b]) ≤ maxBvar φ := by
  have hv : IsBnumSubst (6 * Nat.log2 a + 6 * Nat.log2 b + 2) ![bnum a, bnum b] := fun i => by
    fin_cases i
    · exact Or.inr ⟨a, rfl, (bnum_tokLen_le a).trans (by omega)⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
  exact maxBvar_subst_of_isBnumSubst φ hv

theorem maxBvar_subst_bnum3 (φ : ArithmeticSemisentence 3) (a b c : ℕ) :
    maxBvar (Semiformula.subst φ ![bnum a, bnum b, bnum c]) ≤ maxBvar φ := by
  have hv : IsBnumSubst (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 c + 3)
      ![bnum a, bnum b, bnum c] := fun i => by
    fin_cases i
    · exact Or.inr ⟨a, rfl, (bnum_tokLen_le a).trans (by omega)⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
    · exact Or.inr ⟨c, rfl, (bnum_tokLen_le c).trans (by omega)⟩
  exact maxBvar_subst_of_isBnumSubst φ hv

theorem maxBvar_subst_bnum4 (φ : ArithmeticSemisentence 4) (a b c d : ℕ) :
    maxBvar (Semiformula.subst φ ![bnum a, bnum b, bnum c, bnum d]) ≤ maxBvar φ := by
  have hv : IsBnumSubst (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 c + 6 * Nat.log2 d + 4)
      ![bnum a, bnum b, bnum c, bnum d] := fun i => by
    fin_cases i
    · exact Or.inr ⟨a, rfl, (bnum_tokLen_le a).trans (by omega)⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
    · exact Or.inr ⟨c, rfl, (bnum_tokLen_le c).trans (by omega)⟩
    · exact Or.inr ⟨d, rfl, (bnum_tokLen_le d).trans (by omega)⟩
  exact maxBvar_subst_of_isBnumSubst φ hv

lemma sentTokLen_subst_bnum1 (φ : ArithmeticSemisentence 1) (n : ℕ) :
    sentTokLen (Semiformula.subst φ ![bnum n]) ≤
      (toksOfForm φ).length * (6 * Nat.log2 n + 1) := by
  have hv : IsBnumSubst (6 * Nat.log2 n + 1) ![bnum n] := fun i => by
    fin_cases i; exact Or.inr ⟨n, rfl, bnum_tokLen_le n⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma tokLen_subst_bnum_tail1 (φ : ArithmeticSemisentence 2) (b : ℕ) :
    (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b])).length ≤
      (toksOfForm φ).length * (6 * Nat.log2 b + 1) := by
  have hv : IsBnumSubst (6 * Nat.log2 b + 1) ![#0, bnumAt 1 b] := fun i => by
    fin_cases i
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨b, rfl, bnum_tokLen_le b⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma sentTokLen_subst_bnum2 (φ : ArithmeticSemisentence 2) (a b : ℕ) :
    sentTokLen (Semiformula.subst φ ![bnum a, bnum b]) ≤
      (toksOfForm φ).length * (6 * Nat.log2 a + 6 * Nat.log2 b + 2) := by
  have hv : IsBnumSubst (6 * Nat.log2 a + 6 * Nat.log2 b + 2) ![bnum a, bnum b] := fun i => by
    fin_cases i
    · exact Or.inr ⟨a, rfl, (bnum_tokLen_le a).trans (by omega)⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma tokLen_subst_bnum3_step1 (φ : ArithmeticSemisentence 3) (e : ℕ) :
    (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e])).length ≤
      (toksOfForm φ).length * (6 * Nat.log2 e + 1) := by
  have hv : IsBnumSubst (6 * Nat.log2 e + 1) ![#0, #1, bnumAt 2 e] := fun i => by
    fin_cases i
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨e, rfl, bnum_tokLen_le e⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma tokLen_subst_bnum3_step2 (φ : ArithmeticSemisentence 3) (b e : ℕ) :
    (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e])).length ≤
      (toksOfForm φ).length * (6 * Nat.log2 b + 6 * Nat.log2 e + 2) := by
  have hv : IsBnumSubst (6 * Nat.log2 b + 6 * Nat.log2 e + 2)
      ![#0, bnumAt 1 b, bnumAt 1 e] := fun i => by
    fin_cases i
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
    · exact Or.inr ⟨e, rfl, (bnum_tokLen_le e).trans (by omega)⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma sentTokLen_subst_bnum3 (φ : ArithmeticSemisentence 3) (a b e : ℕ) :
    sentTokLen (Semiformula.subst φ ![bnum a, bnum b, bnum e]) ≤
      (toksOfForm φ).length * (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 3) := by
  have hv : IsBnumSubst (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 3)
      ![bnum a, bnum b, bnum e] := fun i => by
    fin_cases i
    · exact Or.inr ⟨a, rfl, (bnum_tokLen_le a).trans (by omega)⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
    · exact Or.inr ⟨e, rfl, (bnum_tokLen_le e).trans (by omega)⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma tokLen_subst_bnum4_step1 (φ : ArithmeticSemisentence 4) (f : ℕ) :
    (toksOfForm (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f])).length ≤
      (toksOfForm φ).length * (6 * Nat.log2 f + 1) := by
  have hv : IsBnumSubst (6 * Nat.log2 f + 1) ![#0, #1, #2, bnumAt 3 f] := fun i => by
    fin_cases i
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨f, rfl, bnum_tokLen_le f⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma tokLen_subst_bnum4_step2 (φ : ArithmeticSemisentence 4) (e f : ℕ) :
    (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f])).length ≤
      (toksOfForm φ).length * (6 * Nat.log2 e + 6 * Nat.log2 f + 2) := by
  have hv : IsBnumSubst (6 * Nat.log2 e + 6 * Nat.log2 f + 2)
      ![#0, #1, bnumAt 2 e, bnumAt 2 f] := fun i => by
    fin_cases i
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨e, rfl, (bnum_tokLen_le e).trans (by omega)⟩
    · exact Or.inr ⟨f, rfl, (bnum_tokLen_le f).trans (by omega)⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma tokLen_subst_bnum4_step3 (φ : ArithmeticSemisentence 4) (b e f : ℕ) :
    (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f])).length ≤
      (toksOfForm φ).length * (6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 3) := by
  have hv : IsBnumSubst (6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 3)
      ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f] := fun i => by
    fin_cases i
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
    · exact Or.inr ⟨e, rfl, (bnum_tokLen_le e).trans (by omega)⟩
    · exact Or.inr ⟨f, rfl, (bnum_tokLen_le f).trans (by omega)⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

lemma sentTokLen_subst_bnum4 (φ : ArithmeticSemisentence 4) (a b e f : ℕ) :
    sentTokLen (Semiformula.subst φ ![bnum a, bnum b, bnum e, bnum f]) ≤
      (toksOfForm φ).length *
        (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 4) := by
  have hv : IsBnumSubst (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 4)
      ![bnum a, bnum b, bnum e, bnum f] := fun i => by
    fin_cases i
    · exact Or.inr ⟨a, rfl, (bnum_tokLen_le a).trans (by omega)⟩
    · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
    · exact Or.inr ⟨e, rfl, (bnum_tokLen_le e).trans (by omega)⟩
    · exact Or.inr ⟨f, rfl, (bnum_tokLen_le f).trans (by omega)⟩
  exact tokLen_form_subst_of_isBnumSubst φ (by omega) hv

/-! #### `bpRanks` Algebra, Subformula Monotonicity, and Rewrite Preservation -/

lemma bpRanks_diff_le_one {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ n) :
    sigRank φ ≤ piRank φ + 1 ∧ piRank φ ≤ sigRank φ + 1 := by
  induction φ with
  | verum => simp [sigRank, piRank, bpRanks]
  | falsum => simp [sigRank, piRank, bpRanks]
  | rel _ _ => simp [sigRank, piRank, bpRanks]
  | nrel _ _ => simp [sigRank, piRank, bpRanks]
  | and φ ψ ihφ ihψ =>
    simp only [sigRank, piRank, bpRanks] at ihφ ihψ ⊢; omega
  | or φ ψ ihφ ihψ =>
    simp only [sigRank, piRank, bpRanks] at ihφ ihψ ⊢; omega
  | all φ _ =>
    simp only [sigRank, piRank, bpRanks]
    split_ifs <;> omega
  | exs φ _ =>
    simp only [sigRank, piRank, bpRanks]
    split_ifs <;> omega

lemma bpRanks_all_sub {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ (n + 1)) :
    sigRank φ ≤ sigRank (∀¹ φ) ∧ piRank φ ≤ piRank (∀¹ φ) := by
  have hdiff := bpRanks_diff_le_one φ
  simp only [sigRank, piRank, bpRanks]
  split_ifs with hd
  · have hcl : ℬ[<, ℒₒᵣ].Closure (∀¹ φ) := (isDelta0_iff_closure _).mp hd
    have hd0 : isDelta0 φ = true := by
      cases hcl with
      | ball hR _ hψ =>
        obtain rfl := Set.mem_singleton_iff.mp hR
        have hψ' := (isDelta0_iff_closure _).mpr hψ
        exact (isDelta0_iff_closure _).mpr (Bounding.Closure.or (Bounding.Closure.nrel _ _) hψ)
    have h0 := (bpRanks_zero_iff_isDelta0 φ).mpr hd0
    simp [h0]
  · simp only [sigRank, piRank] at hdiff
    omega

lemma bpRanks_exs_sub {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ (n + 1)) :
    sigRank φ ≤ sigRank (∃¹ φ) ∧ piRank φ ≤ piRank (∃¹ φ) := by
  have hdiff := bpRanks_diff_le_one φ
  simp only [sigRank, piRank, bpRanks]
  split_ifs with hd
  · have hcl : ℬ[<, ℒₒᵣ].Closure (∃¹ φ) := (isDelta0_iff_closure _).mp hd
    have hd0 : isDelta0 φ = true := by
      cases hcl with
      | bexs hR _ hψ =>
        obtain rfl := Set.mem_singleton_iff.mp hR
        exact (isDelta0_iff_closure _).mpr (Bounding.Closure.and (Bounding.Closure.rel _ _) hψ)
    have h0 := (bpRanks_zero_iff_isDelta0 φ).mpr hd0
    simp [h0]
  · simp only [sigRank, piRank] at hdiff
    omega

/-- Every `Rew` weakly preserves `sigRank` and `piRank` (in fact exactly, `bpRanks_rew`). -/
theorem bpRanks_rew_le {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (φ : ArithmeticSemiformula ξ₁ n₁) :
    sigRank (ω ▹ φ) ≤ sigRank φ ∧ piRank (ω ▹ φ) ≤ piRank φ := by
  simp only [sigRank, piRank, bpRanks_rew]; exact ⟨le_rfl, le_rfl⟩

lemma bpRank_rew_le {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (φ : ArithmeticSemiformula ξ₁ n₁) :
    bpRank (ω ▹ φ) ≤ bpRank φ := by
  have h := bpRanks_rew_le ω φ
  simp only [bpRank]; omega

/-- A universal closure has ranks at most `(p + 1, p)` when its body does, for `p ≥ 1`. -/
lemma bpRanks_allClosure_le {ξ : Type*} :
    ∀ {k : ℕ} (ψ : ArithmeticSemiformula ξ k) {p : ℕ}, 1 ≤ p →
      sigRank ψ ≤ p + 1 → piRank ψ ≤ p →
      sigRank (∀¹* ψ) ≤ p + 1 ∧ piRank (∀¹* ψ) ≤ p
  | 0, _, _, _, hs, hp => ⟨hs, hp⟩
  | k + 1, ψ, p, h1, _, hp => by
    apply bpRanks_allClosure_le (∀¹ ψ) h1
    · simp only [sigRank, bpRanks]; split_ifs <;> simp only [piRank] at hp <;> omega
    · simp only [piRank, bpRanks]; split_ifs <;> simp only [piRank] at hp <;> omega

lemma bpRank_paMinusAxioms : ∀ ax ∈ paMinusAxioms, bpRank ax ≤ 3 := by
  intro ax hax
  simp only [paMinusAxioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

lemma succInd_eq_explicit {ξ : Type*} (φ : ArithmeticSemiformula ξ 1) :
    succInd φ =
      (Rew.subst ![Semiterm.func Language.Zero.zero ![]] ▹ φ) 🡒
        ((∀¹ (φ 🡒 (Rew.subst ![Semiterm.func Language.Add.add
            ![#0, Semiterm.func Language.One.one ![]]] ▹ φ))) 🡒
          ∀¹ φ) := by
  have h0 : (‘0’ : Semiterm ℒₒᵣ ξ 0) = Semiterm.func Language.Zero.zero ![] := by
    have hid0 : (Rew.subst ![] : Rew ℒₒᵣ ξ 0 ξ 0) = Rew.id := by
      ext x
      · exact Fin.elim0 x
      · rfl
    simp only [Semiterm.numeral, Semiterm.Operator.const, Semiterm.Operator.operator, hid0,
      Rew.id_app]
    change Rew.emb (o := Empty) (Semiterm.func (L := ℒₒᵣ) Language.Zero.zero ![]) = _
    simp [Rew.func, Matrix.empty_eq]
  have h1 : (‘(#0 + 1)’ : Semiterm ℒₒᵣ ξ 1) =
      Semiterm.func Language.Add.add ![#0, Semiterm.func Language.One.one ![]] := by
    change Semiterm.Operator.Add.add.operator ![#0, Semiterm.Operator.One.one.const] = _
    simp only [Semiterm.Operator.Add.add, Semiterm.Operator.One.one, Semiterm.Operator.operator,
      Semiterm.Operator.const, Rew.func, Matrix.empty_eq]
    congr 1
  have hid : (Rew.subst ![#0] : Rew ℒₒᵣ ξ 1 ξ 1) = Rew.id := by
    ext x
    · fin_cases x; simp
    · simp
  unfold succInd
  simp only [Rewriting.subst, hid, ReflectiveRewriting.id_app]
  rw [h0, h1]

lemma bpRanks_succInd_of_prenexSigma1 {φ : ArithmeticSemiformula ℕ 1}
    (h : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 φ) :
    sigRank (succInd φ) ≤ 3 ∧ piRank (succInd φ) ≤ 3 := by
  have ⟨hsφ, hpφ⟩ := bpRanks_of_prenexSigma1 h
  rw [succInd_eq_explicit]
  let φ0 : ArithmeticSemiformula ℕ 0 := Rew.subst ![Semiterm.func Language.Zero.zero ![]] ▹ φ
  let φS : ArithmeticSemiformula ℕ 1 :=
    Rew.subst ![Semiterm.func Language.Add.add ![#0, Semiterm.func Language.One.one ![]]] ▹ φ
  have h0 : sigRank φ0 ≤ sigRank φ ∧ piRank φ0 ≤ piRank φ :=
    bpRanks_rew_le (n₂ := 0) (Rew.subst ![Semiterm.func Language.Zero.zero ![]]) φ
  have hS : sigRank φS ≤ sigRank φ ∧ piRank φS ≤ piRank φ :=
    bpRanks_rew_le (n₂ := 1)
      (Rew.subst ![Semiterm.func Language.Add.add ![#0, Semiterm.func Language.One.one ![]]]) φ
  have hstep_body : sigRank (φ 🡒 φS) ≤ 2 ∧ piRank (φ 🡒 φS) ≤ 2 := by
    change sigRank (∼φ ⋎ φS) ≤ 2 ∧ piRank (∼φ ⋎ φS) ≤ 2
    simp only [sigRank, piRank, bpRanks, bpRanks_neg] at hsφ hpφ hS ⊢
    omega
  have hstep : sigRank (∀¹ (φ 🡒 φS)) ≤ 3 ∧ piRank (∀¹ (φ 🡒 φS)) ≤ 2 := by
    simp only [sigRank, piRank, bpRanks] at hstep_body ⊢
    split_ifs <;> omega
  have hconcl : sigRank (∀¹ φ) ≤ 3 ∧ piRank (∀¹ φ) ≤ 2 := by
    simp only [sigRank, piRank, bpRanks] at hsφ hpφ ⊢
    split_ifs <;> omega
  change sigRank (∼φ0 ⋎ (∼(∀¹ (φ 🡒 φS)) ⋎ (∀¹ φ))) ≤ 3 ∧
    piRank (∼φ0 ⋎ (∼(∀¹ (φ 🡒 φS)) ⋎ (∀¹ φ))) ≤ 3
  simp only [sigRank, piRank, bpRanks, bpRanks_neg] at hsφ hpφ h0 hstep hconcl ⊢
  omega

lemma bpRanks_univCl_succInd_of_prenexSigma1 {φ : ArithmeticSemiformula ℕ 1}
    (h : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 φ) :
    sigRank ((succInd φ).univCl : Proposition ℒₒᵣ) ≤ 4 ∧
      piRank ((succInd φ).univCl : Proposition ℒₒᵣ) ≤ 3 := by
  rw [Semiformula.coe_univCl_eq_univCl']
  unfold Semiformula.univCl'
  have ⟨hs, hp⟩ := bpRanks_succInd_of_prenexSigma1 h
  have hfix := bpRanks_rew_le (Rew.fixitr 0 (succInd φ).fvSup) (succInd φ)
  exact bpRanks_allClosure_le _ (p := 3) (by omega) (by omega) (by omega)

/-! ### 2. Incremental Monotonic DAG Builder (`DAGBuilder`) & Canonical Hash-Consing -/

/-- Local structural + `bpRank` check on `forms[i]`, omitting the global `r.bv ≤ forms.length`
bound so intermediate subformulas at depth `bv > 0` remain valid during incremental construction. -/
def formStructOkRelaxed (terms : List TermRec) (forms : List FormRec) (i : ℕ) : Bool :=
  match forms[i]? with
  | none => false
  | some r =>
    decide (r.neg < forms.length) &&
    match r.tag with
    | 0 | 1 => r.a1 == 0 && r.a2 == 0 && r.sr == 0 && r.pr == 0
    | 2 | 3 | 4 | 5 =>
      decide (r.a1 < terms.length) && decide (r.a2 < terms.length) &&
      r.sr == 0 && r.pr == 0 &&
      match terms[r.a1]?, terms[r.a2]? with
      | some tl, some tr => decide (tl.minBv ≤ r.bv) && decide (tr.minBv ≤ r.bv)
      | _, _ => false
    | 6 | 7 =>
      decide (r.a1 < i) && decide (r.a2 < i) &&
      match forms[r.a1]?, forms[r.a2]? with
      | some fl, some fr =>
        fl.bv == r.bv && fr.bv == r.bv &&
        r.sr == max fl.sr fr.sr && r.pr == max fl.pr fr.pr
      | _, _ => false
    | 8 =>
      decide (r.a1 < i) && r.a2 == 0 &&
      match forms[r.a1]? with
      | some fb =>
        fb.bv == r.bv + 1 &&
        if isBallBody terms forms r.a1 then r.sr == 0 && r.pr == 0
        else r.pr == max 1 fb.pr && r.sr == max 1 fb.pr + 1
      | none => false
    | 9 =>
      decide (r.a1 < i) && r.a2 == 0 &&
      match forms[r.a1]? with
      | some fb =>
        fb.bv == r.bv + 1 &&
        if isBexBody terms forms r.a1 then r.sr == 0 && r.pr == 0
        else r.sr == max 1 fb.sr && r.pr == max 1 fb.sr + 1
      | none => false
    | _ => false

/-- Local rewrite witness check omitting the global `r.depth ≤ forms.length` bound. -/
def rwRecOkRelaxed (terms : List TermRec) (forms : List FormRec) (rws : List RwRec) (e : ℕ) : Bool :=
  match rws[e]? with
  | none => false
  | some r =>
    decide (r.kind < 4) &&
    (match r.kind with
     | 0 =>
       decide (r.tIdx < terms.length) &&
       match terms[r.tIdx]? with | some tt => tt.minBv == 0 | none => false
     | _ => r.tIdx == 0) &&
    match r.isForm with
    | 0 =>
      decide (r.src < terms.length) && decide (r.dst < terms.length) &&
      match terms[r.src]?, terms[r.dst]? with
      | some ts, some td =>
        match ts.tag with
        | 0 | 1 => r.c1 == 0 && r.c2 == 0 && td.tag == ts.tag
        | 2 =>
          r.c1 == 0 && r.c2 == 0 &&
          match r.kind with
          | 0 =>
            if ts.a1 < r.depth then td.tag == 2 && td.a1 == ts.a1
            else if ts.a1 == r.depth then r.dst == r.tIdx
            else td.tag == 2 && td.a1 + 1 == ts.a1
          | 1 =>
            if ts.a1 == r.depth then
              td.tag == 4 &&
              match terms[td.a1]?, terms[td.a2]? with
              | some tl, some tr => tl.tag == 2 && tl.a1 == r.depth && tr.tag == 1
              | _, _ => false
            else td.tag == 2 && td.a1 == ts.a1
          | _ => decide (ts.a1 < r.depth) && td.tag == 2 && td.a1 == ts.a1
        | 3 =>
          r.c1 == 0 && r.c2 == 0 &&
          match r.kind with
          | 2 =>
            if ts.a1 == 0 then td.tag == 2 && td.a1 == r.depth
            else td.tag == 3 && td.a1 + 1 == ts.a1
          | _ => td.tag == 3 && td.a1 == ts.a1
        | 4 | 5 =>
          td.tag == ts.tag && decide (r.c1 < e) && decide (r.c2 < e) &&
          match rws[r.c1]?, rws[r.c2]? with
          | some rc1, some rc2 =>
            rc1.isForm == 0 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
            rc1.depth == r.depth && rc1.src == ts.a1 && rc1.dst == td.a1 &&
            rc2.isForm == 0 && rc2.kind == r.kind && rc2.tIdx == r.tIdx &&
            rc2.depth == r.depth && rc2.src == ts.a2 && rc2.dst == td.a2
          | _, _ => false
        | _ => false
      | _, _ => false
    | 1 =>
      decide (r.src < forms.length) && decide (r.dst < forms.length) &&
      match forms[r.src]?, forms[r.dst]? with
      | some fs, some fd =>
        (match r.kind with
         | 0 => fs.bv == r.depth + 1 && fd.bv == r.depth
         | 1 => fs.bv == r.depth + 1 && fd.bv == r.depth + 1
         | _ => fs.bv == r.depth && fd.bv == r.depth + 1) &&
        fd.tag == fs.tag &&
        match fs.tag with
        | 0 | 1 => r.c1 == 0 && r.c2 == 0
        | 2 | 3 | 4 | 5 =>
          decide (r.c1 < e) && decide (r.c2 < e) &&
          match rws[r.c1]?, rws[r.c2]? with
          | some rc1, some rc2 =>
            rc1.isForm == 0 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
            rc1.depth == r.depth && rc1.src == fs.a1 && rc1.dst == fd.a1 &&
            rc2.isForm == 0 && rc2.kind == r.kind && rc2.tIdx == r.tIdx &&
            rc2.depth == r.depth && rc2.src == fs.a2 && rc2.dst == fd.a2
          | _, _ => false
        | 6 | 7 =>
          decide (r.c1 < e) && decide (r.c2 < e) &&
          match rws[r.c1]?, rws[r.c2]? with
          | some rc1, some rc2 =>
            rc1.isForm == 1 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
            rc1.depth == r.depth && rc1.src == fs.a1 && rc1.dst == fd.a1 &&
            rc2.isForm == 1 && rc2.kind == r.kind && rc2.tIdx == r.tIdx &&
            rc2.depth == r.depth && rc2.src == fs.a2 && rc2.dst == fd.a2
          | _, _ => false
        | 8 | 9 =>
          decide (r.c1 < e) && r.c2 == 0 &&
          match rws[r.c1]? with
          | some rc1 =>
            rc1.isForm == 1 && rc1.kind == r.kind && rc1.tIdx == r.tIdx &&
            rc1.depth == r.depth + 1 && rc1.src == fs.a1 && rc1.dst == fd.a1
          | none => false
        | _ => false
      | _, _ => false
    | _ => false

lemma formStructOk_iff_relaxed {terms : List TermRec} {forms : List FormRec} {i : ℕ}
    (hi : i < forms.length) :
    formStructOk terms forms i = true ↔
      forms[i].bv ≤ forms.length ∧ formStructOkRelaxed terms forms i = true := by
  simp only [formStructOk, formStructOkRelaxed, List.getElem?_eq_getElem hi, Bool.and_eq_true,
    decide_eq_true_eq]
  tauto

lemma rwRecOk_iff_relaxed {terms : List TermRec} {forms : List FormRec} {rws : List RwRec} {e : ℕ}
    (he : e < rws.length) :
    rwRecOk terms forms rws e = true ↔
      rws[e].depth ≤ forms.length ∧ rwRecOkRelaxed terms forms rws e = true := by
  simp only [rwRecOk, rwRecOkRelaxed, List.getElem?_eq_getElem he, Bool.and_eq_true,
    decide_eq_true_eq]
  tauto

/-! #### Prefix Monotonicity Lemmas -/

private lemma getElem?_of_prefix {α : Type*} {l₁ l₂ : List α} (hp : l₁ <+: l₂)
    {i : ℕ} (hi : i < l₁.length) : l₂[i]? = l₁[i]? := by
  obtain ⟨r, rfl⟩ := hp
  exact List.getElem?_append_left hi

private lemma getElem_of_prefix {α : Type*} {l₁ l₂ : List α} (hp : l₁ <+: l₂)
    {i : ℕ} (hi : i < l₁.length) :
    l₂[i]'(lt_of_lt_of_le hi hp.length_le) = l₁[i] := by
  have h := getElem?_of_prefix hp hi
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi hp.length_le), List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private lemma termRecOk_prefix {t₁ t₂ : List TermRec} (ht : t₁ <+: t₂) {i : ℕ}
    (hi : i < t₁.length) (hok : termRecOk t₁ i = true) : termRecOk t₂ i = true := by
  simp only [termRecOk, List.getElem?_eq_getElem hi] at hok
  rw [termRecOk, getElem?_of_prefix ht hi, List.getElem?_eq_getElem hi]
  rcases htag : t₁[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok ⊢
  · exact hok
  · exact hok
  · exact hok
  · exact hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    rw [getElem?_of_prefix ht (lt_trans hok.1.1 hi), getElem?_of_prefix ht (lt_trans hok.1.2 hi)]
    exact hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    rw [getElem?_of_prefix ht (lt_trans hok.1.1 hi), getElem?_of_prefix ht (lt_trans hok.1.2 hi)]
    exact hok
  · cases hok

private lemma isBallBody_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (ht : t₁ <+: t₂) (hf : f₁ <+: f₂)
    (hfok : ∀ i < f₁.length, formStructOkRelaxed t₁ f₁ i = true)
    {b : ℕ} (hb : b < f₁.length) :
    isBallBody t₂ f₂ b = isBallBody t₁ f₁ b := by
  simp only [isBallBody, getElem?_of_prefix hf hb, List.getElem?_eq_getElem hb]
  by_cases ht7 : f₁[b].tag = 7
  · have hok := hfok b hb
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hb, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hl1 : f₁[b].a1 < f₁.length := lt_trans hok.2.1.1 hb
    have hl2 : f₁[b].a2 < f₁.length := lt_trans hok.2.1.2 hb
    simp only [ht7, beq_self_eq_true, Bool.true_and,
      getElem?_of_prefix hf hl1, getElem?_of_prefix hf hl2,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
    by_cases ht5 : f₁[f₁[b].a1].tag = 5
    · have hokl := hfok f₁[b].a1 hl1
      simp only [formStructOkRelaxed, List.getElem?_eq_getElem hl1, ht5, Bool.and_eq_true,
        decide_eq_true_eq] at hokl
      rw [getElem?_of_prefix ht hokl.2.1.1.1.1, getElem?_of_prefix ht hokl.2.1.1.1.2]
    · simp only [beq_false_of_ne ht5, Bool.false_and]
  · simp only [beq_false_of_ne ht7, Bool.false_and]

private lemma isBexBody_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (ht : t₁ <+: t₂) (hf : f₁ <+: f₂)
    (hfok : ∀ i < f₁.length, formStructOkRelaxed t₁ f₁ i = true)
    {b : ℕ} (hb : b < f₁.length) :
    isBexBody t₂ f₂ b = isBexBody t₁ f₁ b := by
  simp only [isBexBody, getElem?_of_prefix hf hb, List.getElem?_eq_getElem hb]
  by_cases ht6 : f₁[b].tag = 6
  · have hok := hfok b hb
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hb, ht6, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hl1 : f₁[b].a1 < f₁.length := lt_trans hok.2.1.1 hb
    have hl2 : f₁[b].a2 < f₁.length := lt_trans hok.2.1.2 hb
    simp only [ht6, beq_self_eq_true, Bool.true_and,
      getElem?_of_prefix hf hl1, getElem?_of_prefix hf hl2,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
    by_cases ht4 : f₁[f₁[b].a1].tag = 4
    · have hokl := hfok f₁[b].a1 hl1
      simp only [formStructOkRelaxed, List.getElem?_eq_getElem hl1, ht4, Bool.and_eq_true,
        decide_eq_true_eq] at hokl
      rw [getElem?_of_prefix ht hokl.2.1.1.1.1, getElem?_of_prefix ht hokl.2.1.1.1.2]
    · simp only [beq_false_of_ne ht4, Bool.false_and]
  · simp only [beq_false_of_ne ht6, Bool.false_and]

private lemma formStructOkRelaxed_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (ht : t₁ <+: t₂) (hf : f₁ <+: f₂)
    (hfok : ∀ i < f₁.length, formStructOkRelaxed t₁ f₁ i = true)
    {i : ℕ} (hi : i < f₁.length) :
    formStructOkRelaxed t₂ f₂ i = true := by
  have hok := hfok i hi
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hok
  rw [formStructOkRelaxed, getElem?_of_prefix hf hi, List.getElem?_eq_getElem hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  refine ⟨lt_of_lt_of_le hok.1 hf.length_le, ?_⟩
  have hr := hok.2
  rcases htag : f₁[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [htag] at hr ⊢
  · exact hr
  · exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    rw [getElem?_of_prefix ht hr.1.1.1.1, getElem?_of_prefix ht hr.1.1.1.2]
    exact ⟨⟨⟨⟨lt_of_lt_of_le hr.1.1.1.1 ht.length_le, lt_of_lt_of_le hr.1.1.1.2 ht.length_le⟩,
      hr.1.1.2⟩, hr.1.2⟩, hr.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    rw [getElem?_of_prefix ht hr.1.1.1.1, getElem?_of_prefix ht hr.1.1.1.2]
    exact ⟨⟨⟨⟨lt_of_lt_of_le hr.1.1.1.1 ht.length_le, lt_of_lt_of_le hr.1.1.1.2 ht.length_le⟩,
      hr.1.1.2⟩, hr.1.2⟩, hr.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    rw [getElem?_of_prefix ht hr.1.1.1.1, getElem?_of_prefix ht hr.1.1.1.2]
    exact ⟨⟨⟨⟨lt_of_lt_of_le hr.1.1.1.1 ht.length_le, lt_of_lt_of_le hr.1.1.1.2 ht.length_le⟩,
      hr.1.1.2⟩, hr.1.2⟩, hr.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    rw [getElem?_of_prefix ht hr.1.1.1.1, getElem?_of_prefix ht hr.1.1.1.2]
    exact ⟨⟨⟨⟨lt_of_lt_of_le hr.1.1.1.1 ht.length_le, lt_of_lt_of_le hr.1.1.1.2 ht.length_le⟩,
      hr.1.1.2⟩, hr.1.2⟩, hr.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    rw [getElem?_of_prefix hf (lt_trans hr.1.1 hi), getElem?_of_prefix hf (lt_trans hr.1.2 hi)]
    exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    rw [getElem?_of_prefix hf (lt_trans hr.1.1 hi), getElem?_of_prefix hf (lt_trans hr.1.2 hi)]
    exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    have hlt := lt_trans hr.1.1 hi
    rw [getElem?_of_prefix hf hlt, List.getElem?_eq_getElem hlt]
    rw [List.getElem?_eq_getElem hlt] at hr
    rw [isBallBody_prefix ht hf hfok hlt]
    exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    have hlt := lt_trans hr.1.1 hi
    rw [getElem?_of_prefix hf hlt, List.getElem?_eq_getElem hlt]
    rw [List.getElem?_eq_getElem hlt] at hr
    rw [isBexBody_prefix ht hf hfok hlt]
    exact hr
  · cases hr

private lemma formNegOk_prefix {t₁ : List TermRec} {f₁ f₂ : List FormRec}
    (hf : f₁ <+: f₂) (hfok : ∀ i < f₁.length, formStructOkRelaxed t₁ f₁ i = true)
    {i : ℕ} (hi : i < f₁.length) (hnok : formNegOk f₁ i = true) :
    formNegOk f₂ i = true := by
  have hfs := hfok i hi
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi, Bool.and_eq_true,
    decide_eq_true_eq] at hfs
  have hneg_lt : f₁[i].neg < f₁.length := hfs.1
  have hfsr := hfs.2
  clear hfs
  simp only [formNegOk, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hneg_lt] at hnok
  rw [formNegOk, getElem?_of_prefix hf hi, List.getElem?_eq_getElem hi]
  dsimp only
  rw [getElem?_of_prefix hf hneg_lt, List.getElem?_eq_getElem hneg_lt]
  simp only [Bool.and_eq_true] at hnok ⊢
  refine ⟨hnok.1, ?_⟩
  have hr := hnok.2
  rcases htag : f₁[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [htag] at hr hfsr ⊢
  · exact hr
  · exact hr
  · exact hr
  · exact hr
  · exact hr
  · exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfsr
    rw [getElem?_of_prefix hf (lt_trans hfsr.1.1 hi), getElem?_of_prefix hf (lt_trans hfsr.1.2 hi)]
    exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfsr
    rw [getElem?_of_prefix hf (lt_trans hfsr.1.1 hi), getElem?_of_prefix hf (lt_trans hfsr.1.2 hi)]
    exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfsr
    rw [getElem?_of_prefix hf (lt_trans hfsr.1.1 hi)]
    exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfsr
    rw [getElem?_of_prefix hf (lt_trans hfsr.1.1 hi)]
    exact hr
  · cases hr

private lemma rwRecOkRelaxed_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    {r₁ r₂ : List RwRec} (ht : t₁ <+: t₂) (hf : f₁ <+: f₂) (hr : r₁ <+: r₂)
    (htok : ∀ i < t₁.length, termRecOk t₁ i = true)
    {e : ℕ} (he : e < r₁.length) (hrok : rwRecOkRelaxed t₁ f₁ r₁ e = true) :
    rwRecOkRelaxed t₂ f₂ r₂ e = true := by
  simp only [rwRecOkRelaxed, List.getElem?_eq_getElem he] at hrok
  rw [rwRecOkRelaxed, getElem?_of_prefix hr he, List.getElem?_eq_getElem he]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrok ⊢
  refine ⟨⟨hrok.1.1, ?_⟩, ?_⟩
  · have hkt := hrok.1.2
    cases hk : r₁[e].kind with
    | zero =>
      simp only [hk, Bool.and_eq_true, decide_eq_true_eq] at hkt ⊢
      rw [getElem?_of_prefix ht hkt.1]
      exact ⟨lt_of_lt_of_le hkt.1 ht.length_le, hkt.2⟩
    | succ _ => simp only [hk] at hkt ⊢; exact hkt
  · have hb := hrok.2
    rcases his : r₁[e].isForm with _ | _ | _ <;> simp only [his] at hb ⊢
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      have hsrc := hb.1.1; have hdst := hb.1.2
      rw [List.getElem?_eq_getElem hsrc, List.getElem?_eq_getElem hdst] at hb
      rw [getElem?_of_prefix ht hsrc, getElem?_of_prefix ht hdst,
        List.getElem?_eq_getElem hsrc, List.getElem?_eq_getElem hdst]
      refine ⟨⟨lt_of_lt_of_le hsrc ht.length_le, lt_of_lt_of_le hdst ht.length_le⟩, ?_⟩
      have hbb := hb.2
      rcases htag : t₁[r₁[e].src].tag with _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htag] at hbb ⊢
      · exact hbb
      · exact hbb
      · simp only [Bool.and_eq_true] at hbb ⊢
        refine ⟨hbb.1, ?_⟩
        have hkb := hbb.2
        rcases hk : r₁[e].kind with _ | _ | _ <;> simp only [hk] at hkb ⊢
        · exact hkb
        · split_ifs at hkb ⊢
          · simp only [Bool.and_eq_true, beq_iff_eq] at hkb ⊢
            have htdok := htok r₁[e].dst hdst
            simp only [termRecOk, List.getElem?_eq_getElem hdst, hkb.1, Bool.and_eq_true,
              decide_eq_true_eq] at htdok
            rw [getElem?_of_prefix ht (lt_trans htdok.1.1 hdst),
              getElem?_of_prefix ht (lt_trans htdok.1.2 hdst)]
            exact hkb
          · exact hkb
        · exact hkb
      · exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1.2 he),
          getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1.2 he),
          getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · cases hbb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      have hsrc := hb.1.1; have hdst := hb.1.2
      rw [List.getElem?_eq_getElem hsrc, List.getElem?_eq_getElem hdst] at hb
      rw [getElem?_of_prefix hf hsrc, getElem?_of_prefix hf hdst,
        List.getElem?_eq_getElem hsrc, List.getElem?_eq_getElem hdst]
      refine ⟨⟨lt_of_lt_of_le hsrc hf.length_le, lt_of_lt_of_le hdst hf.length_le⟩, ?_⟩
      simp only [Bool.and_eq_true] at hb ⊢
      refine ⟨hb.2.1, ?_⟩
      have hbb := hb.2.2
      rcases htag : f₁[r₁[e].src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htag] at hbb ⊢
      · exact hbb
      · exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he), getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he), getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he), getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he), getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he), getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he), getElem?_of_prefix hr (lt_trans hbb.1.2 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he)]
        exact hbb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb ⊢
        rw [getElem?_of_prefix hr (lt_trans hbb.1.1 he)]
        exact hbb
      · cases hbb
    · cases hb

private lemma parseRecOk_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    {p₁ p₂ : List ParseRec} (ht : t₁ <+: t₂) (hf : f₁ <+: f₂) (hp : p₁ <+: p₂)
    (hpok : ∀ j < p₁.length, parseRecOk t₁ f₁ p₁ j = true)
    {j : ℕ} (hj : j < p₁.length) :
    parseRecOk t₂ f₂ p₂ j = true := by
  have hok := hpok j hj
  rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hok
  rw [parseRecOk_some (by rw [getElem?_of_prefix hp hj, List.getElem?_eq_getElem hj])]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  refine ⟨⟨hok.1.1, le_trans hok.1.2 hp.length_le⟩, ?_⟩
  have hb := hok.2
  rcases his : p₁[j].isForm with _ | _ | _ <;> simp only [his] at hb ⊢
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    have hn := hb.1
    refine ⟨lt_of_lt_of_le hn ht.length_le, ?_⟩
    rw [List.getElem?_eq_getElem hn] at hb
    rw [getElem?_of_prefix ht hn, List.getElem?_eq_getElem hn]
    have htok := hb.2
    rcases htk : p₁[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htk] at htok ⊢
    · cases htok
    · exact htok
    · exact htok
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have hj1 := htok.1
      refine ⟨lt_of_lt_of_le hj1 hp.length_le, ?_⟩
      rw [List.getElem?_eq_getElem hj1] at htok
      rw [getElem?_of_prefix hp hj1, List.getElem?_eq_getElem hj1]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have he1 := htok.2.1.2
      rw [getElem?_of_prefix hp he1]
      exact ⟨⟨htok.2.1.1, lt_of_lt_of_le he1 hp.length_le⟩, htok.2.2⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have hj1 := htok.1
      refine ⟨lt_of_lt_of_le hj1 hp.length_le, ?_⟩
      rw [List.getElem?_eq_getElem hj1] at htok
      rw [getElem?_of_prefix hp hj1, List.getElem?_eq_getElem hj1]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have he1 := htok.2.1.2
      rw [getElem?_of_prefix hp he1]
      exact ⟨⟨htok.2.1.1, lt_of_lt_of_le he1 hp.length_le⟩, htok.2.2⟩
    · exact htok
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have hj1 := htok.1
      refine ⟨lt_of_lt_of_le hj1 hp.length_le, ?_⟩
      rw [List.getElem?_eq_getElem hj1] at htok
      rw [getElem?_of_prefix hp hj1, List.getElem?_eq_getElem hj1]
      simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢
      have hp1ok := hpok (j + 1) hj1
      rw [parseRecOk_some (List.getElem?_eq_getElem hj1), htok.2.1.1.1] at hp1ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1ok
      rw [getElem?_of_prefix ht hp1ok.2.1]
      exact htok.2
    · cases htok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    have hn := hb.1
    refine ⟨lt_of_lt_of_le hn hf.length_le, ?_⟩
    rw [List.getElem?_eq_getElem hn] at hb
    rw [getElem?_of_prefix hf hn, List.getElem?_eq_getElem hn]
    have htok := hb.2
    rcases htk : p₁[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htk] at htok ⊢
    all_goals first
      | exact htok
      | cases htok
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
         have hj1 := htok.1
         refine ⟨lt_of_lt_of_le hj1 hp.length_le, ?_⟩
         rw [List.getElem?_eq_getElem hj1] at htok
         rw [getElem?_of_prefix hp hj1, List.getElem?_eq_getElem hj1]
         first
         | exact htok.2
         | (simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
            have he1 := htok.2.1.2
            rw [getElem?_of_prefix hp he1]
            exact ⟨⟨htok.2.1.1, lt_of_lt_of_le he1 hp.length_le⟩, htok.2.2⟩))
  · cases hb

private lemma parseSegTokens_prefix {p₁ p₂ : List ParseRec} (hp : p₁ <+: p₂)
    {j : ℕ} (hj : j < p₁.length) (hend : p₁[j].endPos ≤ p₁.length) :
    parseSegTokens p₂ j = parseSegTokens p₁ j := by
  obtain ⟨r, rfl⟩ := hp
  simp only [parseSegTokens, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rw [List.drop_append_of_le_length (Nat.le_of_lt hj), List.take_append_of_le_length]
  simp only [List.length_drop]; omega

private lemma unwrapImp_prefix {t₁ : List TermRec} {f₁ f₂ : List FormRec} (hf : f₁ <+: f₂)
    (hfok : ∀ i < f₁.length, formStructOkRelaxed t₁ f₁ i = true)
    {idx : ℕ} (hidx : idx < f₁.length) :
    unwrapImp f₂ idx = unwrapImp f₁ idx := by
  simp only [unwrapImp, getElem?_of_prefix hf hidx, List.getElem?_eq_getElem hidx]
  by_cases ht7 : f₁[idx].tag = 7
  · have hok := hfok idx hidx
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hidx, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    simp only [ht7, beq_self_eq_true, ↓reduceIte, getElem?_of_prefix hf (lt_trans hok.2.1.1 hidx)]
  · simp [ht7]

private lemma unwrapImp_lt_relaxed {t : List TermRec} {f : List FormRec}
    (hfok : ∀ i < f.length, formStructOkRelaxed t f i = true)
    {idx p q : ℕ} (hidx : idx < f.length) (hu : unwrapImp f idx = some (p, q)) :
    p < f.length ∧ q < f.length := by
  simp only [unwrapImp, List.getElem?_eq_getElem hidx] at hu
  split_ifs at hu with ht7
  · have hok := hfok idx hidx
    simp only [beq_iff_eq] at ht7
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hidx, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have ha1 : f[idx].a1 < f.length := lt_trans hok.2.1.1 hidx
    have ha2 : f[idx].a2 < f.length := lt_trans hok.2.1.2 hidx
    rw [List.getElem?_eq_getElem ha1] at hu
    have hpair := Option.some.inj hu
    have hfl := hfok f[idx].a1 ha1
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem ha1, Bool.and_eq_true,
      decide_eq_true_eq] at hfl
    have hp : f[f[idx].a1].neg = p := congrArg Prod.fst hpair
    have hq : f[idx].a2 = q := congrArg Prod.snd hpair
    exact ⟨hp ▸ hfl.1, hq ▸ ha2⟩

private lemma decodeTerm_prefix {t₁ t₂ : List TermRec} (ht : t₁ <+: t₂)
    (htok : ∀ i < t₁.length, termRecOk t₁ i = true) (bv : ℕ) :
    ∀ i, i < t₁.length → decodeTerm t₂ bv i = decodeTerm t₁ bv i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hok := htok i hi
    simp only [termRecOk, List.getElem?_eq_getElem hi] at hok
    rw [decodeTerm_some (by rw [getElem?_of_prefix ht hi, List.getElem?_eq_getElem hi]),
      decodeTerm_some (List.getElem?_eq_getElem hi)]
    rcases htag : t₁[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok ⊢
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [hok.1.1, hok.1.2, ↓reduceDIte]
      rw [ih _ hok.1.1 (lt_trans hok.1.1 hi), ih _ hok.1.2 (lt_trans hok.1.2 hi)]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [hok.1.1, hok.1.2, ↓reduceDIte]
      rw [ih _ hok.1.1 (lt_trans hok.1.1 hi), ih _ hok.1.2 (lt_trans hok.1.2 hi)]

private lemma decodeForm_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (ht : t₁ <+: t₂) (hf : f₁ <+: f₂)
    (htok : ∀ i < t₁.length, termRecOk t₁ i = true)
    (hfok : ∀ i < f₁.length, formStructOkRelaxed t₁ f₁ i = true) :
    ∀ i, i < f₁.length → ∀ bv, decodeForm t₂ f₂ i bv = decodeForm t₁ f₁ i bv := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi bv
    have hok := hfok i hi
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    rw [decodeForm_some (by rw [getElem?_of_prefix hf hi, List.getElem?_eq_getElem hi]),
      decodeForm_some (List.getElem?_eq_getElem hi)]
    have hr := hok.2
    rcases htag : f₁[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htag] at hr ⊢
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [decodeTerm_prefix ht htok bv _ hr.1.1.1.1, decodeTerm_prefix ht htok bv _ hr.1.1.1.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [decodeTerm_prefix ht htok bv _ hr.1.1.1.1, decodeTerm_prefix ht htok bv _ hr.1.1.1.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [decodeTerm_prefix ht htok bv _ hr.1.1.1.1, decodeTerm_prefix ht htok bv _ hr.1.1.1.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [decodeTerm_prefix ht htok bv _ hr.1.1.1.1, decodeTerm_prefix ht htok bv _ hr.1.1.1.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      simp only [hr.1.1, hr.1.2, ↓reduceDIte]
      rw [ih _ hr.1.1 (lt_trans hr.1.1 hi) bv, ih _ hr.1.2 (lt_trans hr.1.2 hi) bv]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      simp only [hr.1.1, hr.1.2, ↓reduceDIte]
      rw [ih _ hr.1.1 (lt_trans hr.1.1 hi) bv, ih _ hr.1.2 (lt_trans hr.1.2 hi) bv]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      simp only [hr.1.1, ↓reduceDIte]
      rw [ih _ hr.1.1 (lt_trans hr.1.1 hi) (bv + 1)]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      simp only [hr.1.1, ↓reduceDIte]
      rw [ih _ hr.1.1 (lt_trans hr.1.1 hi) (bv + 1)]

/-! #### `DAGBuilder` Core Structure, Invariant (`Valid`), and Canonical Hash-Consing (`Canon`) -/

/-- Incremental, strictly backward-referencing builder for `PADAGProof`. -/
structure DAGBuilder where
  terms : List TermRec := []
  forms : List FormRec := []
  rws   : List RwRec   := []
  steps : List StepRec := []
  parse : List ParseRec := []
  deriving DecidableEq, Repr, Inhabited

/-- Package a `DAGBuilder` into a `PADAGProof` with conclusion parse index `conclP`. -/
def DAGBuilder.toProof (B : DAGBuilder) (conclP : ℕ) : PADAGProof :=
  ⟨B.terms, B.forms, B.rws, B.steps, B.parse, conclP⟩

/-- Proof length of a `DAGBuilder` (independent of `conclP`). -/
def DAGBuilder.len (B : DAGBuilder) : ℕ :=
  dagProofLen (B.toProof 0)

lemma DAGBuilder.dagProofLen_toProof (B : DAGBuilder) (conclP : ℕ) :
    dagProofLen (B.toProof conclP) = B.len := rfl

/-- Monotonic prefix extension of a `DAGBuilder`. -/
structure DAGBuilder.Extends (B₁ B₂ : DAGBuilder) : Prop where
  terms : B₁.terms <+: B₂.terms
  forms : B₁.forms <+: B₂.forms
  rws   : B₁.rws   <+: B₂.rws
  steps : B₁.steps <+: B₂.steps
  parse : B₁.parse <+: B₂.parse

lemma DAGBuilder.Extends.refl (B : DAGBuilder) : B.Extends B :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

lemma DAGBuilder.Extends.trans {B₁ B₂ B₃ : DAGBuilder}
    (h12 : B₁.Extends B₂) (h23 : B₂.Extends B₃) : B₁.Extends B₃ :=
  ⟨h12.terms.trans h23.terms, h12.forms.trans h23.forms, h12.rws.trans h23.rws,
    h12.steps.trans h23.steps, h12.parse.trans h23.parse⟩

/-- Local validity invariant on a `DAGBuilder` (preserved monotonically under appends). -/
structure DAGBuilder.Valid (restrict : Bool) (B : DAGBuilder) : Prop where
  termOk  : ∀ i < B.terms.length, termRecOk B.terms i = true
  formOk  : ∀ i < B.forms.length, formStructOkRelaxed B.terms B.forms i = true
  negOk   : ∀ i < B.forms.length, formNegOk B.forms i = true
  rankOk  : restrict = true →
    ∀ f ∈ B.forms, f.sr ≤ ISIGMA1_RANK_BOUND ∧ f.pr ≤ ISIGMA1_RANK_BOUND
  rwOk    : ∀ e < B.rws.length, rwRecOkRelaxed B.terms B.forms B.rws e = true
  parseOk : ∀ j < B.parse.length, parseRecOk B.terms B.forms B.parse j = true
  stepOk  : ∀ i < B.steps.length, stepRecOk restrict (B.toProof 0) i = true

lemma DAGBuilder.valid_empty (restrict : Bool) : DAGBuilder.Valid restrict {} where
  termOk := fun _ h => by cases h
  formOk := fun _ h => by cases h
  negOk := fun _ h => by cases h
  rankOk := fun _ _ h => by cases h
  rwOk := fun _ h => by cases h
  parseOk := fun _ h => by cases h
  stepOk := fun _ h => by cases h

private lemma stepRecOk_conclP_indep {restrict : Bool} (P : PADAGProof) (c i : ℕ) :
    stepRecOk restrict { P with conclP := c } i = stepRecOk restrict P i := by
  cases P; rfl

private lemma stepRecOk_prefix_proof {restrict : Bool} {P₁ P₂ : PADAGProof}
    (ht : P₁.terms <+: P₂.terms) (hf : P₁.forms <+: P₂.forms)
    (hrw : P₁.rws <+: P₂.rws) (hs : P₁.steps <+: P₂.steps) (hp : P₁.parse <+: P₂.parse)
    (hfok : ∀ i < P₁.forms.length, formStructOkRelaxed P₁.terms P₁.forms i = true)
    (hpok : ∀ j < P₁.parse.length, parseRecOk P₁.terms P₁.forms P₁.parse j = true)
    (hsok : ∀ i < P₁.steps.length, stepRecOk restrict P₁ i = true)
    {i : ℕ} (hi : i < P₁.steps.length) :
    stepRecOk restrict P₂ i = true := by
  have hok := hsok i hi
  simp only [stepRecOk, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [stepRecOk, getElem?_of_prefix hs hi, List.getElem?_eq_getElem hi]
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hf_lt : P₁.steps[i].form < P₁.forms.length := hok.1
  refine ⟨lt_of_lt_of_le hf_lt hf.length_le, ?_⟩
  rw [List.getElem?_eq_getElem hf_lt] at hok
  rw [getElem?_of_prefix hf hf_lt, List.getElem?_eq_getElem hf_lt]
  simp only [Bool.and_eq_true] at hok ⊢
  refine ⟨hok.2.1, ?_⟩
  have hr := hok.2.2
  rcases hrule : P₁.steps[i].rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [hrule] at hr ⊢
  · exact hr
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_prefix hf hfok hf_lt]
    cases hu1 : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu1] at hr; cases hr.2
    | some pr =>
      rcases pr with ⟨p, rhs⟩
      have ⟨_, hrhs⟩ := unwrapImp_lt_relaxed hfok hf_lt hu1
      simp only [hu1] at hr ⊢
      rw [unwrapImp_prefix hf hfok hrhs]
      exact hr.2
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_prefix hf hfok hf_lt]
    cases hu1 : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu1] at hr; cases hr.2
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      have ⟨hlhs, hrhs⟩ := unwrapImp_lt_relaxed hfok hf_lt hu1
      simp only [hu1] at hr ⊢
      rw [unwrapImp_prefix hf hfok hlhs, unwrapImp_prefix hf hfok hrhs]
      have h2 := hr.2
      cases hul : unwrapImp P₁.forms lhs with
      | none => rw [hul] at h2; cases h2
      | some pqr =>
        cases hur : unwrapImp P₁.forms rhs with
        | none => rw [hul, hur] at h2; cases h2
        | some pqpr =>
          rcases pqr with ⟨_, qr⟩; rcases pqpr with ⟨pq, pr⟩
          have ⟨_, hqr⟩ := unwrapImp_lt_relaxed hfok hlhs hul
          have ⟨hpq, hpr⟩ := unwrapImp_lt_relaxed hfok hrhs hur
          simp only [hul, hur] at h2 ⊢
          rw [unwrapImp_prefix hf hfok hqr,
            unwrapImp_prefix hf hfok hpq,
            unwrapImp_prefix hf hfok hpr]
          exact h2
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_prefix hf hfok hf_lt]
    cases hu1 : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu1] at hr; cases hr.2
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      have ⟨hlhs, hrhs⟩ := unwrapImp_lt_relaxed hfok hf_lt hu1
      simp only [hu1] at hr ⊢
      rw [unwrapImp_prefix hf hfok hlhs, unwrapImp_prefix hf hfok hrhs]
      have h2 := hr.2
      cases hul : unwrapImp P₁.forms lhs with
      | none => rw [hul] at h2; cases h2
      | some npnq =>
        cases hur : unwrapImp P₁.forms rhs with
        | none => rw [hul, hur] at h2; cases h2
        | some qp =>
          rcases qp with ⟨q, p⟩
          have ⟨hq, hp_lt⟩ := unwrapImp_lt_relaxed hfok hrhs hur
          simp only [hul, hur] at h2 ⊢
          rw [getElem?_of_prefix hf hp_lt, getElem?_of_prefix hf hq]
          exact h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    refine ⟨⟨hr.1.1, lt_of_lt_of_le hr.1.2 hrw.length_le⟩, ?_⟩
    rw [unwrapImp_prefix hf hfok hf_lt, getElem?_of_prefix hrw hr.1.2]
    cases hu1 : unwrapImp P₁.forms P₁.steps[i].form with
    | none => simp [hu1] at hr
    | some lr =>
      have ⟨hlhs, _⟩ := unwrapImp_lt_relaxed hfok hf_lt hu1
      rw [List.getElem?_eq_getElem hr.1.2]
      simp only [hu1] at hr ⊢
      rw [getElem?_of_prefix hf hlhs]
      simpa [List.getElem?_eq_getElem hr.1.2] using hr.2
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_prefix hf hfok hf_lt]
    cases hu1 : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu1] at hr; cases hr.2
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      have ⟨hlhs, hrhs⟩ := unwrapImp_lt_relaxed hfok hf_lt hu1
      simp only [hu1] at hr ⊢
      rw [getElem?_of_prefix hf hlhs, unwrapImp_prefix hf hfok hrhs]
      have h2 := hr.2; simp only [List.getElem?_eq_getElem hlhs] at h2 ⊢
      cases hur : unwrapImp P₁.forms rhs with
      | none => rw [hur] at h2; cases h2
      | some apaq =>
        rcases apaq with ⟨ap, aq⟩
        have ⟨hap, haq⟩ := unwrapImp_lt_relaxed hfok hrhs hur
        simp only [hur, Bool.and_eq_true, beq_iff_eq] at h2 ⊢
        have hfl := hfok lhs hlhs
        simp only [formStructOkRelaxed, List.getElem?_eq_getElem hlhs, h2.1, Bool.and_eq_true,
          decide_eq_true_eq] at hfl
        rw [unwrapImp_prefix hf hfok (lt_trans hfl.2.1.1 hlhs),
          getElem?_of_prefix hf hap, getElem?_of_prefix hf haq]
        exact h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    refine ⟨⟨hr.1.1, lt_of_lt_of_le hr.1.2 hrw.length_le⟩, ?_⟩
    rw [unwrapImp_prefix hf hfok hf_lt, getElem?_of_prefix hrw hr.1.2]
    cases hu1 : unwrapImp P₁.forms P₁.steps[i].form with
    | none => simp [hu1] at hr
    | some lr =>
      have ⟨_, hrhs⟩ := unwrapImp_lt_relaxed hfok hf_lt hu1
      rw [List.getElem?_eq_getElem hr.1.2]
      simp only [hu1] at hr ⊢
      rw [getElem?_of_prefix hf hrhs]
      simpa [List.getElem?_eq_getElem hr.1.2] using hr.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    have hax_lt := hr.1.1; have hp_lt := hr.1.2
    refine ⟨⟨hax_lt, lt_of_lt_of_le hp_lt hp.length_le⟩, ?_⟩
    have hpoki := hpok P₁.steps[i].a2 hp_lt
    rw [parseRecOk_some (List.getElem?_eq_getElem hp_lt)] at hpoki
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpoki
    rw [getElem?_of_prefix hp hp_lt, List.getElem?_eq_getElem hax_lt,
      List.getElem?_eq_getElem hp_lt]
    dsimp only
    rw [parseSegTokens_prefix hp hp_lt hpoki.1.2]
    have h2 := hr.2
    rw [List.getElem?_eq_getElem hax_lt, List.getElem?_eq_getElem hp_lt] at h2
    exact h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    have hr1 := hr.1.1; have hr2 := hr.1.2
    refine ⟨⟨lt_of_lt_of_le hr1 hrw.length_le, lt_of_lt_of_le hr2 hrw.length_le⟩, ?_⟩
    rw [unwrapImp_prefix hf hfok hf_lt, getElem?_of_prefix hrw hr1,
      getElem?_of_prefix hrw hr2, List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2]
    have h2 := hr.2; rw [List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2] at h2
    cases hu1 : unwrapImp P₁.forms P₁.steps[i].form with
    | none => simp [hu1] at h2
    | some p0r =>
      rcases p0r with ⟨phi0, rhs⟩
      have ⟨_, hrhs⟩ := unwrapImp_lt_relaxed hfok hf_lt hu1
      simp only [hu1] at h2 ⊢
      rw [unwrapImp_prefix hf hfok hrhs]
      cases hu2 : unwrapImp P₁.forms rhs with
      | none => simp [hu2] at h2
      | some sc =>
        rcases sc with ⟨sa, ca⟩
        have ⟨hsa, hca⟩ := unwrapImp_lt_relaxed hfok hrhs hu2
        simp only [hu2] at h2 ⊢
        rw [getElem?_of_prefix hf hsa, getElem?_of_prefix hf hca,
          List.getElem?_eq_getElem hsa, List.getElem?_eq_getElem hca]
        rw [List.getElem?_eq_getElem hsa, List.getElem?_eq_getElem hca] at h2
        simp only [Bool.and_eq_true, beq_iff_eq] at h2 ⊢
        refine ⟨h2.1, ?_⟩
        have hfsa := hfok sa hsa; have hfca := hfok ca hca
        simp only [formStructOkRelaxed, List.getElem?_eq_getElem hsa, h2.1.1, Bool.and_eq_true,
          decide_eq_true_eq] at hfsa
        simp only [formStructOkRelaxed, List.getElem?_eq_getElem hca, h2.1.2, Bool.and_eq_true,
          decide_eq_true_eq] at hfca
        rw [unwrapImp_prefix hf hfok (lt_trans hfsa.2.1.1 hsa),
          getElem?_of_prefix hf (lt_trans hfca.2.1.1 hca)]
        have h3 := h2.2
        cases htz : P₁.terms[P₁.rws[P₁.steps[i].a1].tIdx]? with
        | none => cases hu3 : unwrapImp P₁.forms P₁.forms[sa].a1 <;> simp [hu3, htz] at h3
        | some tz =>
          have htz_lt : P₁.rws[P₁.steps[i].a1].tIdx < P₁.terms.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at htz; cases htz
          rw [getElem?_of_prefix ht htz_lt, htz]
          simpa [htz] using h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    have ha1 := lt_trans hr.1.1 hi; have ha2 := lt_trans hr.1.2 hi
    rw [getElem?_of_prefix hs ha1, getElem?_of_prefix hs ha2,
      List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
    dsimp only
    have h2 := hr.2; rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2] at h2
    have hst1 := hsok P₁.steps[i].a1 ha1
    simp only [stepRecOk, List.getElem?_eq_getElem ha1, Bool.and_eq_true, decide_eq_true_eq] at hst1
    rw [unwrapImp_prefix hf hfok hst1.1]
    exact ⟨hr.1, h2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    have ha1 := lt_trans hr.1.1 hi; have ha2 := hr.1.2
    rw [getElem?_of_prefix hs ha1, getElem?_of_prefix hrw ha2]
    exact ⟨⟨hr.1.1, lt_of_lt_of_le ha2 hrw.length_le⟩, hr.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha31⟩, hb⟩ := hr
    have ha1' := lt_trans ha1 hi; have ha2' := lt_trans ha2 hi
    rw [getElem?_of_prefix hs ha1', getElem?_of_prefix hs ha2',
      getElem?_of_prefix hp ha3, getElem?_of_prefix hp ha4,
      getElem?_of_prefix hp ha31,
      List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem ha2',
      List.getElem?_eq_getElem ha3, List.getElem?_eq_getElem ha4,
      List.getElem?_eq_getElem ha31]
    rw [List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem ha2',
      List.getElem?_eq_getElem ha3, List.getElem?_eq_getElem ha4,
      List.getElem?_eq_getElem ha31] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    have hpl := hb.1.2
    have hpokL := hpok (P₁.steps[i].a3 + 1) ha31
    have hpokA := hpok P₁.steps[i].a4 ha4
    rw [parseRecOk_some (List.getElem?_eq_getElem ha31)] at hpokL
    rw [parseRecOk_some (List.getElem?_eq_getElem ha4)] at hpokA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpokL hpokA
    rw [getElem?_of_prefix hp hpl,
      parseSegTokens_prefix hp ha31 hpokL.1.2,
      parseSegTokens_prefix hp ha4 hpokA.1.2]
    exact ⟨⟨⟨⟨⟨ha1, ha2⟩, lt_of_lt_of_le ha3 hp.length_le⟩,
      lt_of_lt_of_le ha4 hp.length_le⟩, lt_of_lt_of_le ha31 hp.length_le⟩,
      ⟨hb.1.1, lt_of_lt_of_le hpl hp.length_le⟩, hb.2⟩
  · cases hr

private lemma stepRecOk_prefix {restrict : Bool} {B₁ B₂ : DAGBuilder}
    (hExt : B₁.Extends B₂) (hV : B₁.Valid restrict) {i : ℕ} (hi : i < B₁.steps.length) :
    stepRecOk restrict (B₂.toProof 0) i = true :=
  stepRecOk_prefix_proof (P₁ := B₁.toProof 0) (P₂ := B₂.toProof 0)
    hExt.terms hExt.forms hExt.rws hExt.steps hExt.parse
    hV.formOk hV.parseOk hV.stepOk hi

/-- Convert a valid `DAGBuilder` into a verified `checkDAGCore` proof once the global
`bv ≤ forms.length` and `depth ≤ forms.length` bounds and conclusion match hold. -/
theorem DAGBuilder.toProof_checkDAGCore {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) {conclP : ℕ} {σ : ArithmeticSentence}
    (hsteps : 0 < B.steps.length) (hconcl : conclP < B.parse.length)
    (hbv : ∀ f ∈ B.forms, f.bv ≤ B.forms.length)
    (hdepth : ∀ r ∈ B.rws, r.depth ≤ B.forms.length)
    (hmatch : B.parse[conclP].isForm = 1 ∧
      B.parse[conclP].node = B.steps[B.steps.length - 1].form ∧
      parseSegTokens B.parse conclP = toksOfForm σ) :
    checkDAGCore restrict (B.toProof conclP) σ = true := by
  rw [checkDAGCore]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  dsimp only [DAGBuilder.toProof]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsteps, hconcl⟩, hV.termOk⟩, ?_⟩, hV.negOk⟩, ?_⟩, ?_⟩, hV.parseOk⟩, ?_⟩, ?_⟩
  · intro i hi
    exact (formStructOk_iff_relaxed hi).mpr ⟨hbv _ (List.getElem_mem hi), hV.formOk i hi⟩
  · cases restrict
    · simp
    · simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact hV.rankOk rfl
  · intro e he
    exact (rwRecOk_iff_relaxed he).mpr ⟨hdepth _ (List.getElem_mem he), hV.rwOk e he⟩
  · intro i hi
    have hsi := hV.stepOk i hi
    change stepRecOk restrict { (B.toProof 0) with conclP := conclP } i = true
    rw [stepRecOk_conclP_indep]
    exact hsi
  · have hs_lt : B.steps.length - 1 < B.steps.length := by omega
    rw [List.getElem?_eq_getElem hs_lt, List.getElem?_eq_getElem hconcl]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact Or.inr ⟨⟨hmatch.1, hmatch.2.1⟩, hmatch.2.2⟩

/-- Import an existing verified `PADAGProof` into a `DAGBuilder`. -/
def DAGBuilder.ofProof (P : PADAGProof) : DAGBuilder :=
  ⟨P.terms, P.forms, P.rws, P.steps, P.parse⟩

lemma DAGBuilder.ofProof_valid {restrict : Bool} {P : PADAGProof} {σ : ArithmeticSentence}
    (hP : checkDAGCore restrict P σ = true) :
    (DAGBuilder.ofProof P).Valid restrict ∧
    (∀ f ∈ P.forms, f.bv ≤ P.forms.length) ∧
    (∀ r ∈ P.rws, r.depth ≤ P.forms.length) := by
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hP
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, ht⟩, hf⟩, hn⟩, hr⟩, hrw⟩, hp⟩, hst⟩, _⟩ := hP
  refine ⟨⟨ht, fun i hi => ((formStructOk_iff_relaxed hi).mp (hf i hi)).2, hn, ?_,
    fun e he => ((rwRecOk_iff_relaxed he).mp (hrw e he)).2, hp, ?_⟩, ?_, ?_⟩
  · intro hres f hfmem
    rw [hres] at hr
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hr
    exact hr f hfmem
  · intro i hi
    have heq : (DAGBuilder.ofProof P).toProof 0 = { P with conclP := 0 } := rfl
    rw [heq, stepRecOk_conclP_indep]
    exact hst i hi
  · intro f hfmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfmem
    exact ((formStructOk_iff_relaxed hi).mp (hf i hi)).1
  · intro r hrmem
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hrmem
    exact ((rwRecOk_iff_relaxed he).mp (hrw e he)).1

/-! #### Exact Decoding Lemmas (`decodeForm_neg`, `formRec_ranks_eq_bpRanks`) -/

private lemma decodeTerm_isPos_relaxed {terms : List TermRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true) :
    ∀ i (hi : i < terms.length) (bv : ℕ), terms[i].minBv ≤ bv + 1 →
      (terms[i].pos = 1 ↔ isPosTerm (decodeTerm terms (bv + 1) i) = true) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi bv hmb
    have hok := htok i hi
    simp only [termRecOk, List.getElem?_eq_getElem hi] at hok
    rw [decodeTerm_some (List.getElem?_eq_getElem hi)]
    rcases htag : terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok ⊢
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.2, isPosTerm]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.2, isPosTerm]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have ha1 : terms[i].a1 < bv + 1 := by omega
      simp only [ha1, ↓reduceDIte, isPosTerm, decide_eq_true_eq]
      rw [hok.2]
      by_cases hz : terms[i].a1 = 0
      · simp [hz]
      · simp [hz]; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.2, isPosTerm]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hl := lt_trans hok.1.1 hi; have hr := lt_trans hok.1.2 hi
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      simp only [hok.1.1, hok.1.2, ↓reduceDIte, isPosTerm, Bool.and_eq_true,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpos_le : ∀ j (hj : j < terms.length), terms[j].pos ≤ 1 := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ihj =>
          intro hj
          have hjok := htok j hj
          simp only [termRecOk, List.getElem?_eq_getElem hj] at hjok
          rcases hjt : terms[j].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [hjt] at hjok
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; omega
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; omega
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; split_ifs at hjok <;> omega
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; omega
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hjok
            have hjl := lt_trans hjok.1.1 hj; have hjr := lt_trans hjok.1.2 hj
            rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hjok
            simp only [Bool.and_eq_true, beq_iff_eq] at hjok
            have := ihj _ hjok.1.1 hjl; omega
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hjok
            have hjl := lt_trans hjok.1.1 hj; have hjr := lt_trans hjok.1.2 hj
            rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hjok
            simp only [Bool.and_eq_true, beq_iff_eq] at hjok
            have := ihj _ hjok.1.1 hjl; omega
          · cases hjok
      have hpl := hpos_le _ hl; have hpr := hpos_le _ hr
      have ihl := ih _ hok.1.1 hl bv (by omega)
      have ihr := ih _ hok.1.2 hr bv (by omega)
      rw [hok.2.2, ← ihl, ← ihr]; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hl := lt_trans hok.1.1 hi; have hr := lt_trans hok.1.2 hi
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      simp only [hok.1.1, hok.1.2, ↓reduceDIte, isPosTerm, Bool.and_eq_true,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpos_le : ∀ j (hj : j < terms.length), terms[j].pos ≤ 1 := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ihj =>
          intro hj
          have hjok := htok j hj
          simp only [termRecOk, List.getElem?_eq_getElem hj] at hjok
          rcases hjt : terms[j].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [hjt] at hjok
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; omega
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; omega
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; split_ifs at hjok <;> omega
          · simp only [Bool.and_eq_true, beq_iff_eq] at hjok; omega
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hjok
            have hjl := lt_trans hjok.1.1 hj; have hjr := lt_trans hjok.1.2 hj
            rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hjok
            simp only [Bool.and_eq_true, beq_iff_eq] at hjok
            have := ihj _ hjok.1.1 hjl; omega
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hjok
            have hjl := lt_trans hjok.1.1 hj; have hjr := lt_trans hjok.1.2 hj
            rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hjok
            simp only [Bool.and_eq_true, beq_iff_eq] at hjok
            have := ihj _ hjok.1.1 hjl; omega
          · cases hjok
      have hpl := hpos_le _ hl; have hpr := hpos_le _ hr
      have ihl := ih _ hok.1.1 hl bv (by omega)
      have ihr := ih _ hok.1.2 hr bv (by omega)
      rw [hok.2.2, ← ihl, ← ihr]; omega
    · cases hok

lemma decodeForm_neg_eq {terms : List TermRec} {forms : List FormRec}
    (hfok : ∀ i < forms.length, formStructOkRelaxed terms forms i = true)
    (hnok : ∀ i < forms.length, formNegOk forms i = true) :
    ∀ i (hi : i < forms.length) (bv : ℕ),
      decodeForm terms forms forms[i].neg bv = ∼(decodeForm terms forms i bv) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi bv
    have hfs := hfok i hi
    have hfn := hnok i hi
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi, Bool.and_eq_true,
      decide_eq_true_eq] at hfs
    have hneg_lt : forms[i].neg < forms.length := hfs.1
    have hfn_s := hfok forms[i].neg hneg_lt
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hneg_lt, Bool.and_eq_true,
      decide_eq_true_eq] at hfn_s
    simp only [formNegOk, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hneg_lt,
      Bool.and_eq_true, beq_iff_eq] at hfn
    rw [decodeForm_some (List.getElem?_eq_getElem hneg_lt),
      decodeForm_some (List.getElem?_eq_getElem hi)]
    have hfr := hfs.2; have hnr := hfn.2; have hfnr := hfn_s.2
    rcases htag : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htag] at hfr hnr ⊢
    · simp only [beq_iff_eq] at hnr; rw [hnr]; rfl
    · simp only [beq_iff_eq] at hnr; rw [hnr]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      rw [hnr.1.1, hnr.1.2, hnr.2]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      rw [hnr.1.1, hnr.1.2, hnr.2]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      rw [hnr.1.1, hnr.1.2, hnr.2]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      rw [hnr.1.1, hnr.1.2, hnr.2]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hl := lt_trans hfr.1.1 hi; have hr := lt_trans hfr.1.2 hi
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hnr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      simp only [hnr.1, Bool.and_eq_true, decide_eq_true_eq] at hfnr
      simp only [hnr.1, hfr.1.1, hfr.1.2, hfnr.1.1, hfnr.1.2, ↓reduceDIte]
      rw [hnr.2.1, hnr.2.2, ih _ hfr.1.1 hl bv, ih _ hfr.1.2 hr bv]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hl := lt_trans hfr.1.1 hi; have hr := lt_trans hfr.1.2 hi
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hnr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      simp only [hnr.1, Bool.and_eq_true, decide_eq_true_eq] at hfnr
      simp only [hnr.1, hfr.1.1, hfr.1.2, hfnr.1.1, hfnr.1.2, ↓reduceDIte]
      rw [hnr.2.1, hnr.2.2, ih _ hfr.1.1 hl bv, ih _ hfr.1.2 hr bv]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hl := lt_trans hfr.1.1 hi
      rw [List.getElem?_eq_getElem hl] at hnr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      simp only [hnr.1, Bool.and_eq_true, decide_eq_true_eq] at hfnr
      simp only [hnr.1, hfr.1.1, hfnr.1.1, ↓reduceDIte]
      rw [hnr.2, ih _ hfr.1.1 hl (bv + 1)]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hl := lt_trans hfr.1.1 hi
      rw [List.getElem?_eq_getElem hl] at hnr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnr
      simp only [hnr.1, Bool.and_eq_true, decide_eq_true_eq] at hfnr
      simp only [hnr.1, hfr.1.1, hfnr.1.1, ↓reduceDIte]
      rw [hnr.2, ih _ hfr.1.1 hl (bv + 1)]; rfl
    · cases hfr

lemma formRec_ranks_eq_bpRanks {terms : List TermRec} {forms : List FormRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOkRelaxed terms forms i = true) :
    ∀ i (hi : i < forms.length),
      (forms[i].sr, forms[i].pr) = bpRanks (decodeForm terms forms i forms[i].bv) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hfs := hfok i hi
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi, Bool.and_eq_true,
      decide_eq_true_eq] at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)]
    have hfr := hfs.2
    rcases htag : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htag] at hfr ⊢
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfr; simp [bpRanks, hfr.1.2, hfr.2]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfr; simp [bpRanks, hfr.1.2, hfr.2]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfr; simp [bpRanks, hfr.1.1.2, hfr.1.2]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfr; simp [bpRanks, hfr.1.1.2, hfr.1.2]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfr; simp [bpRanks, hfr.1.1.2, hfr.1.2]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfr; simp [bpRanks, hfr.1.1.2, hfr.1.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hl := lt_trans hfr.1.1 hi; have hr := lt_trans hfr.1.2 hi
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hfr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfr
      simp only [hfr.1.1, hfr.1.2, ↓reduceDIte, bpRanks]
      have ihl := ih _ hfr.1.1 hl; have ihr := ih _ hfr.1.2 hr
      rw [hfr.2.1.1.1] at ihl; rw [hfr.2.1.1.2] at ihr
      rw [← ihl, ← ihr, hfr.2.1.2, hfr.2.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hl := lt_trans hfr.1.1 hi; have hr := lt_trans hfr.1.2 hi
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hfr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfr
      simp only [hfr.1.1, hfr.1.2, ↓reduceDIte, bpRanks]
      have ihl := ih _ hfr.1.1 hl; have ihr := ih _ hfr.1.2 hr
      rw [hfr.2.1.1.1] at ihl; rw [hfr.2.1.1.2] at ihr
      rw [← ihl, ← ihr, hfr.2.1.2, hfr.2.2]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hb := lt_trans hfr.1.1 hi
      rw [List.getElem?_eq_getElem hb] at hfr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfr
      simp only [hfr.1.1, ↓reduceDIte, bpRanks]
      have ihb := ih _ hfr.1.1 hb
      rw [hfr.2.1] at ihb
      have hball : isBallBody terms forms forms[i].a1 =
          isDelta0 (∀¹ (decodeForm terms forms forms[i].a1 (forms[i].bv + 1))) := by
        apply Bool.eq_iff_iff.mpr
        have hfb := hfok forms[i].a1 hb
        simp only [formStructOkRelaxed, List.getElem?_eq_getElem hb, Bool.and_eq_true,
          decide_eq_true_eq] at hfb
        rw [isBallBody, List.getElem?_eq_getElem hb, decodeForm_some (List.getElem?_eq_getElem hb)]
        have hfbr := hfb.2
        rcases hbt : forms[forms[i].a1].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [hbt] at hfbr ⊢
        all_goals try ((try split_ifs) <;> simp [isDelta0]; done)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfbr
        have hbl1 := hfbr.1.1; have hbr1 := hfbr.1.2
        have hbl := lt_trans hbl1 hb; have hbr := lt_trans hbr1 hb
        rw [List.getElem?_eq_getElem hbl, List.getElem?_eq_getElem hbr] at hfbr ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at hfbr
        simp only [hbl1, hbr1, ↓reduceDIte]
        have hfl := hfok _ hbl
        simp only [formStructOkRelaxed, List.getElem?_eq_getElem hbl, Bool.and_eq_true,
          decide_eq_true_eq] at hfl
        rw [decodeForm_some (List.getElem?_eq_getElem hbl)]
        have hflr := hfl.2
        rcases hlt : forms[forms[forms[i].a1].a1].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [hlt] at hflr ⊢
        all_goals try ((try split_ifs) <;> (first | (simp [isDelta0]; done) | (change _ = true ↔ false = true; simp)))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflr
        have ht0 := hflr.1.1.1.1; have ht1 := hflr.1.1.1.2
        rw [List.getElem?_eq_getElem ht0, List.getElem?_eq_getElem ht1] at hflr ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflr
        have ihr := ih _ (lt_trans hfbr.1.2 hfr.1.1) hbr
        rw [hfbr.2.1.1.2, hfr.2.1] at ihr
        have hfr0 : (forms[forms[forms[i].a1].a2].sr = 0 ∧ forms[forms[forms[i].a1].a2].pr = 0) ↔
            isDelta0 (decodeForm terms forms forms[forms[i].a1].a2 (forms[i].bv + 1)) = true := by
          rw [← bpRanks_zero_iff_isDelta0, ← ihr, Prod.mk.injEq]
        have hpos1 : terms[forms[forms[forms[i].a1].a1].a2].pos = 1 ↔
            isPosTerm (decodeTerm terms (forms[i].bv + 1)
              forms[forms[forms[i].a1].a1].a2) = true :=
          decodeTerm_isPos_relaxed htok _ ht1 forms[i].bv (by omega)
        have ht0_eq : (terms[forms[forms[forms[i].a1].a1].a1].tag = 2 ∧
            terms[forms[forms[forms[i].a1].a1].a1].a1 = 0) ↔
            decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a1 = #0 := by
          have ht0ok := htok _ ht0
          simp only [termRecOk, List.getElem?_eq_getElem ht0] at ht0ok
          rw [decodeTerm_some (List.getElem?_eq_getElem ht0)]
          rcases htt : terms[forms[forms[forms[i].a1].a1].a1].tag with _ | _ | _ | _ | _ | _ | _ <;>
            simp only [htt] at ht0ok ⊢
          · simp
          · simp
          · simp only [Bool.and_eq_true, beq_iff_eq] at ht0ok
            have hltbv : terms[forms[forms[forms[i].a1].a1].a1].a1 < forms[i].bv + 1 := by omega
            simp only [hltbv, ↓reduceDIte, Semiterm.bvar.injEq, Fin.ext_iff, Fin.val_zero,
              true_and]
          · simp
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht0ok
            simp [ht0ok.1.1, ht0ok.1.2]
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht0ok
            simp [ht0ok.1.1, ht0ok.1.2]
          · cases ht0ok
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨_, ⟨⟨_, hsr0⟩, hpr0⟩, ⟨ht0t, ht0a⟩, htp1⟩
          have hd0 := ht0_eq.mp ⟨ht0t, ht0a⟩
          rw [hd0]
          change (isPosTerm (decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a2) &&
            isDelta0 (decodeForm terms forms forms[forms[i].a1].a2 (forms[i].bv + 1))) = true
          simp only [Bool.and_eq_true]
          exact ⟨hpos1.mp htp1, hfr0.mp ⟨hsr0, hpr0⟩⟩
        · intro h
          cases hdec : decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a1 with
          | bvar x =>
            cases x with
            | mk val hlt =>
              cases val with
              | zero =>
                rw [hdec] at h
                change (isPosTerm (decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a2) &&
                  isDelta0 (decodeForm terms forms forms[forms[i].a1].a2 (forms[i].bv + 1))) = true at h
                simp only [Bool.and_eq_true] at h
                have ⟨hs0, hp0⟩ := hfr0.mpr h.2
                have ⟨ht0t, ht0a⟩ := ht0_eq.mpr hdec
                exact ⟨trivial, ⟨⟨trivial, hs0⟩, hp0⟩, ⟨ht0t, ht0a⟩, hpos1.mpr h.1⟩
              | succ _ => rw [hdec] at h; cases h
          | fvar _ => rw [hdec] at h; cases h
          | func _ _ => rw [hdec] at h; cases h
      rw [← hball]
      have hrb := hfr.2.2
      split_ifs at hrb ⊢
      · simp only [Bool.and_eq_true, beq_iff_eq] at hrb; exact Prod.ext hrb.1 hrb.2
      · simp only [Bool.and_eq_true, beq_iff_eq] at hrb
        rw [← ihb]; exact Prod.ext hrb.2 hrb.1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
      have hb := lt_trans hfr.1.1 hi
      rw [List.getElem?_eq_getElem hb] at hfr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfr
      simp only [hfr.1.1, ↓reduceDIte, bpRanks]
      have ihb := ih _ hfr.1.1 hb
      rw [hfr.2.1] at ihb
      have hbex : isBexBody terms forms forms[i].a1 =
          isDelta0 (∃¹ (decodeForm terms forms forms[i].a1 (forms[i].bv + 1))) := by
        apply Bool.eq_iff_iff.mpr
        have hfb := hfok forms[i].a1 hb
        simp only [formStructOkRelaxed, List.getElem?_eq_getElem hb, Bool.and_eq_true,
          decide_eq_true_eq] at hfb
        rw [isBexBody, List.getElem?_eq_getElem hb, decodeForm_some (List.getElem?_eq_getElem hb)]
        have hfbr := hfb.2
        rcases hbt : forms[forms[i].a1].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [hbt] at hfbr ⊢
        all_goals try ((try split_ifs) <;> simp [isDelta0]; done)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfbr
        have hbl1 := hfbr.1.1; have hbr1 := hfbr.1.2
        have hbl := lt_trans hbl1 hb; have hbr := lt_trans hbr1 hb
        rw [List.getElem?_eq_getElem hbl, List.getElem?_eq_getElem hbr] at hfbr ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at hfbr
        simp only [hbl1, hbr1, ↓reduceDIte]
        have hfl := hfok _ hbl
        simp only [formStructOkRelaxed, List.getElem?_eq_getElem hbl, Bool.and_eq_true,
          decide_eq_true_eq] at hfl
        rw [decodeForm_some (List.getElem?_eq_getElem hbl)]
        have hflr := hfl.2
        rcases hlt : forms[forms[forms[i].a1].a1].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [hlt] at hflr ⊢
        all_goals try ((try split_ifs) <;> (first | (simp [isDelta0]; done) | (change _ = true ↔ false = true; simp)))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflr
        have ht0 := hflr.1.1.1.1; have ht1 := hflr.1.1.1.2
        rw [List.getElem?_eq_getElem ht0, List.getElem?_eq_getElem ht1] at hflr ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hflr
        have ihr := ih _ (lt_trans hfbr.1.2 hfr.1.1) hbr
        rw [hfbr.2.1.1.2, hfr.2.1] at ihr
        have hfr0 : (forms[forms[forms[i].a1].a2].sr = 0 ∧ forms[forms[forms[i].a1].a2].pr = 0) ↔
            isDelta0 (decodeForm terms forms forms[forms[i].a1].a2 (forms[i].bv + 1)) = true := by
          rw [← bpRanks_zero_iff_isDelta0, ← ihr, Prod.mk.injEq]
        have hpos1 : terms[forms[forms[forms[i].a1].a1].a2].pos = 1 ↔
            isPosTerm (decodeTerm terms (forms[i].bv + 1)
              forms[forms[forms[i].a1].a1].a2) = true :=
          decodeTerm_isPos_relaxed htok _ ht1 forms[i].bv (by omega)
        have ht0_eq : (terms[forms[forms[forms[i].a1].a1].a1].tag = 2 ∧
            terms[forms[forms[forms[i].a1].a1].a1].a1 = 0) ↔
            decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a1 = #0 := by
          have ht0ok := htok _ ht0
          simp only [termRecOk, List.getElem?_eq_getElem ht0] at ht0ok
          rw [decodeTerm_some (List.getElem?_eq_getElem ht0)]
          rcases htt : terms[forms[forms[forms[i].a1].a1].a1].tag with _ | _ | _ | _ | _ | _ | _ <;>
            simp only [htt] at ht0ok ⊢
          · simp
          · simp
          · simp only [Bool.and_eq_true, beq_iff_eq] at ht0ok
            have hltbv : terms[forms[forms[forms[i].a1].a1].a1].a1 < forms[i].bv + 1 := by omega
            simp only [hltbv, ↓reduceDIte, Semiterm.bvar.injEq, Fin.ext_iff, Fin.val_zero,
              true_and]
          · simp
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht0ok
            simp [ht0ok.1.1, ht0ok.1.2]
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht0ok
            simp [ht0ok.1.1, ht0ok.1.2]
          · cases ht0ok
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨_, ⟨⟨_, hsr0⟩, hpr0⟩, ⟨ht0t, ht0a⟩, htp1⟩
          have hd0 := ht0_eq.mp ⟨ht0t, ht0a⟩
          rw [hd0]
          change (isPosTerm (decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a2) &&
            isDelta0 (decodeForm terms forms forms[forms[i].a1].a2 (forms[i].bv + 1))) = true
          simp only [Bool.and_eq_true]
          exact ⟨hpos1.mp htp1, hfr0.mp ⟨hsr0, hpr0⟩⟩
        · intro h
          cases hdec : decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a1 with
          | bvar x =>
            cases x with
            | mk val hlt =>
              cases val with
              | zero =>
                rw [hdec] at h
                change (isPosTerm (decodeTerm terms (forms[i].bv + 1) forms[forms[forms[i].a1].a1].a2) &&
                  isDelta0 (decodeForm terms forms forms[forms[i].a1].a2 (forms[i].bv + 1))) = true at h
                simp only [Bool.and_eq_true] at h
                have ⟨hs0, hp0⟩ := hfr0.mpr h.2
                have ⟨ht0t, ht0a⟩ := ht0_eq.mpr hdec
                exact ⟨trivial, ⟨⟨trivial, hs0⟩, hp0⟩, ⟨ht0t, ht0a⟩, hpos1.mpr h.1⟩
              | succ _ => rw [hdec] at h; cases h
          | fvar _ => rw [hdec] at h; cases h
          | func _ _ => rw [hdec] at h; cases h
      rw [← hbex]
      have hrb := hfr.2.2
      split_ifs at hrb ⊢
      · simp only [Bool.and_eq_true, beq_iff_eq] at hrb; exact Prod.ext hrb.1 hrb.2
      · simp only [Bool.and_eq_true, beq_iff_eq] at hrb
        rw [← ihb]; exact Prod.ext hrb.1 hrb.2
    · cases hfr

lemma isBallBody_eq_isBexBody_neg {terms : List TermRec} {forms : List FormRec}
    (hfok : ∀ i < forms.length, formStructOkRelaxed terms forms i = true)
    (hnok : ∀ i < forms.length, formNegOk forms i = true)
    {b : ℕ} (hb : b < forms.length) :
    isBallBody terms forms b = isBexBody terms forms forms[b].neg := by
  have hfb := hfok b hb
  have hnb := hnok b hb
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hb, Bool.and_eq_true,
    decide_eq_true_eq] at hfb
  have hneg_lt := hfb.1
  simp only [formNegOk, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hneg_lt,
    Bool.and_eq_true, beq_iff_eq] at hnb
  rw [isBallBody, isBexBody, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hneg_lt]
  have hfbr := hfb.2; have hnbr := hnb.2
  rcases hbt : forms[b].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [hbt] at hfbr hnbr ⊢
  all_goals try cases hfbr
  · simp only [beq_iff_eq] at hnbr; simp [hnbr]
  · simp only [beq_iff_eq] at hnbr; simp [hnbr]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hnbr; simp [hnbr.1]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hnbr; simp [hnbr.1]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hnbr; simp [hnbr.1]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hnbr; simp [hnbr.1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfbr
    have hbl := lt_trans hfbr.1.1 hb; have hbr := lt_trans hfbr.1.2 hb
    rw [List.getElem?_eq_getElem hbl, List.getElem?_eq_getElem hbr] at hnbr
    simp only [Bool.and_eq_true, beq_iff_eq] at hnbr
    simp [hnbr.1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfbr
    have hbl := lt_trans hfbr.1.1 hb; have hbr := lt_trans hfbr.1.2 hb
    rw [List.getElem?_eq_getElem hbl, List.getElem?_eq_getElem hbr] at hnbr ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hnbr
    simp only [hnbr.1, beq_self_eq_true, Bool.true_and, hnbr.2.1, hnbr.2.2]
    have hfl := hfok _ hbl; have hnl := hnok _ hbl
    have hfr := hfok _ hbr; have hnr := hnok _ hbr
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hbl, Bool.and_eq_true,
      decide_eq_true_eq] at hfl
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hbr, Bool.and_eq_true,
      decide_eq_true_eq] at hfr
    have hfl_neg : forms[forms[b].a1].neg < forms.length := hfl.1
    have hfr_neg : forms[forms[b].a2].neg < forms.length := hfr.1
    have hflr := hfl.2
    clear hfl hfr
    rw [List.getElem?_eq_getElem hfl_neg, List.getElem?_eq_getElem hfr_neg]
    simp only [formNegOk, List.getElem?_eq_getElem hbl, List.getElem?_eq_getElem hfl_neg,
      Bool.and_eq_true, beq_iff_eq] at hnl
    simp only [formNegOk, List.getElem?_eq_getElem hbr, List.getElem?_eq_getElem hfr_neg,
      Bool.and_eq_true, beq_iff_eq] at hnr
    have hnlr := hnl.2
    clear hnl
    rcases hlt : forms[forms[b].a1].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [hlt] at hnlr hflr ⊢
    all_goals try cases hflr
    · simp only [beq_iff_eq] at hnlr; simp [hnlr]
    · simp only [beq_iff_eq] at hnlr; simp [hnlr]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnlr; simp [hnlr.1]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnlr; simp [hnlr.1]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnlr; simp [hnlr.1]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hnlr
      simp only [hnlr.1.1, hnlr.1.2, hnlr.2, hnr.1.1.2, hnr.1.2, beq_self_eq_true, Bool.true_and]
      cases hsr : forms[forms[b].a2].sr == 0 <;> cases hpr : forms[forms[b].a2].pr == 0 <;> simp
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hflr
      have h1 := lt_trans hflr.1.1 hbl; have h2 := lt_trans hflr.1.2 hbl
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hnlr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnlr; simp [hnlr.1]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hflr
      have h1 := lt_trans hflr.1.1 hbl; have h2 := lt_trans hflr.1.2 hbl
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hnlr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnlr; simp [hnlr.1]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hflr
      rw [List.getElem?_eq_getElem (lt_trans hflr.1.1 hbl)] at hnlr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnlr; simp [hnlr.1]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hflr
      rw [List.getElem?_eq_getElem (lt_trans hflr.1.1 hbl)] at hnlr
      simp only [Bool.and_eq_true, beq_iff_eq] at hnlr; simp [hnlr.1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfbr
    rw [List.getElem?_eq_getElem (lt_trans hfbr.1.1 hb)] at hnbr
    simp only [Bool.and_eq_true, beq_iff_eq] at hnbr; simp [hnbr.1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfbr
    rw [List.getElem?_eq_getElem (lt_trans hfbr.1.1 hb)] at hnbr
    simp only [Bool.and_eq_true, beq_iff_eq] at hnbr; simp [hnbr.1]

/-- Canonical hash-consing invariant: no two term nodes share `(tag, a1, a2)`, and no two
formula nodes share `(tag, a1, a2, bv)`. -/
structure DAGBuilder.Canon (B : DAGBuilder) : Prop where
  termCanon : ∀ i j (hi : i < B.terms.length) (hj : j < B.terms.length),
    B.terms[i].tag = B.terms[j].tag → B.terms[i].a1 = B.terms[j].a1 →
    B.terms[i].a2 = B.terms[j].a2 → i = j
  formCanon : ∀ i j (hi : i < B.forms.length) (hj : j < B.forms.length),
    B.forms[i].tag = B.forms[j].tag → B.forms[i].a1 = B.forms[j].a1 →
    B.forms[i].a2 = B.forms[j].a2 → B.forms[i].bv = B.forms[j].bv → i = j

lemma DAGBuilder.canon_empty : DAGBuilder.Canon {} where
  termCanon := fun _ _ hi => by cases hi
  formCanon := fun _ _ hi => by cases hi

lemma DAGBuilder.decodeTerm_inj {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {bv : ℕ} :
    ∀ {i j : ℕ} (hi : i < B.terms.length) (hj : j < B.terms.length),
      B.terms[i].minBv ≤ bv → B.terms[j].minBv ≤ bv →
      decodeTerm B.terms bv i = decodeTerm B.terms bv j → i = j := by
  intro i j
  induction hsum : i + j using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    intro hi hj hmbi hmbj hdec
    have hti := hV.termOk i hi; have htj := hV.termOk j hj
    simp only [termRecOk, List.getElem?_eq_getElem hi] at hti
    simp only [termRecOk, List.getElem?_eq_getElem hj] at htj
    rw [decodeTerm_some (List.getElem?_eq_getElem hi),
      decodeTerm_some (List.getElem?_eq_getElem hj)] at hdec
    rcases hti_t : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;>
      rcases htj_t : B.terms[j].tag with _ | _ | _ | _ | _ | _ | _ <;>
      simp only [hti_t] at hti hdec <;> simp only [htj_t] at htj hdec
    all_goals try cases hti
    all_goals try cases htj
    all_goals (
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hti htj
      try simp only [show B.terms[i].a1 < bv by omega, ↓reduceDIte] at hdec
      try simp only [show B.terms[j].a1 < bv by omega, ↓reduceDIte] at hdec
      try simp only [hti.1.1, hti.1.2, ↓reduceDIte] at hdec
      try simp only [htj.1.1, htj.1.2, ↓reduceDIte] at hdec
      try (cases hdec; done))
    · exact hC.termCanon i j hi hj (by omega) (by omega) (by omega)
    · exact hC.termCanon i j hi hj (by omega) (by omega) (by omega)
    · simp only [Semiterm.bvar.injEq, Fin.ext_iff] at hdec
      exact hC.termCanon i j hi hj (by omega) hdec (by omega)
    · simp only [Semiterm.fvar.injEq] at hdec
      exact hC.termCanon i j hi hj (by omega) hdec (by omega)
    · have hil := lt_trans hti.1.1 hi; have hir := lt_trans hti.1.2 hi
      have hjl := lt_trans htj.1.1 hj; have hjr := lt_trans htj.1.2 hj
      rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hir] at hti
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at htj
      simp only [Bool.and_eq_true, beq_iff_eq] at hti htj
      simp only [Semiterm.func.injEq, heq_eq_eq, true_and] at hdec
      have h0 : decodeTerm B.terms bv B.terms[i].a1 = decodeTerm B.terms bv B.terms[j].a1 := by
        simpa using congrFun hdec 0
      have h1 : decodeTerm B.terms bv B.terms[i].a2 = decodeTerm B.terms bv B.terms[j].a2 := by
        simpa using congrFun hdec 1
      have ha1 := ih (B.terms[i].a1 + B.terms[j].a1) (by omega) rfl hil hjl (by omega) (by omega) h0
      have ha2 := ih (B.terms[i].a2 + B.terms[j].a2) (by omega) rfl hir hjr (by omega) (by omega) h1
      exact hC.termCanon i j hi hj (by omega) ha1 ha2
    · have hil := lt_trans hti.1.1 hi; have hir := lt_trans hti.1.2 hi
      have hjl := lt_trans htj.1.1 hj; have hjr := lt_trans htj.1.2 hj
      rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hir] at hti
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at htj
      simp only [Bool.and_eq_true, beq_iff_eq] at hti htj
      simp only [Semiterm.func.injEq, heq_eq_eq, true_and] at hdec
      have h0 : decodeTerm B.terms bv B.terms[i].a1 = decodeTerm B.terms bv B.terms[j].a1 := by
        simpa using congrFun hdec 0
      have h1 : decodeTerm B.terms bv B.terms[i].a2 = decodeTerm B.terms bv B.terms[j].a2 := by
        simpa using congrFun hdec 1
      have ha1 := ih (B.terms[i].a1 + B.terms[j].a1) (by omega) rfl hil hjl (by omega) (by omega) h0
      have ha2 := ih (B.terms[i].a2 + B.terms[j].a2) (by omega) rfl hir hjr (by omega) (by omega) h1
      exact hC.termCanon i j hi hj (by omega) ha1 ha2

lemma DAGBuilder.decodeForm_inj {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) :
    ∀ {i j : ℕ} (hi : i < B.forms.length) (hj : j < B.forms.length) (bv : ℕ),
      B.forms[i].bv = bv → B.forms[j].bv = bv →
      decodeForm B.terms B.forms i bv = decodeForm B.terms B.forms j bv → i = j := by
  intro i j
  induction hsum : i + j using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    intro hi hj bv hbvi hbvj hdec
    have hfi := hV.formOk i hi; have hfj := hV.formOk j hj
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi, Bool.and_eq_true,
      decide_eq_true_eq] at hfi
    simp only [formStructOkRelaxed, List.getElem?_eq_getElem hj, Bool.and_eq_true,
      decide_eq_true_eq] at hfj
    rw [decodeForm_some (List.getElem?_eq_getElem hi),
      decodeForm_some (List.getElem?_eq_getElem hj)] at hdec
    have hfir := hfi.2; have hfjr := hfj.2
    rcases hfi_t : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases hfj_t : B.forms[j].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [hfi_t] at hfir hdec <;> simp only [hfj_t] at hfjr hdec
    all_goals try cases hfir
    all_goals try cases hfjr
    all_goals (
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfir hfjr
      try simp only [hfir.1.1, hfir.1.2, ↓reduceDIte] at hdec
      try simp only [hfjr.1.1, hfjr.1.2, ↓reduceDIte] at hdec
      try (cases hdec; done))
    · exact hC.formCanon i j hi hj (by omega) (by omega) (by omega) (by omega)
    · exact hC.formCanon i j hi hj (by omega) (by omega) (by omega) (by omega)
    · have hil := hfir.1.1.1.1; have hir := hfir.1.1.1.2
      have hjl := hfjr.1.1.1.1; have hjr := hfjr.1.1.1.2
      rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hir] at hfir
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hfjr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfir hfjr
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdec
      have ha1 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hil hjl (by omega) (by omega)
        (by simpa using congrFun hdec 0)
      have ha2 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hir hjr (by omega) (by omega)
        (by simpa using congrFun hdec 1)
      exact hC.formCanon i j hi hj (by omega) ha1 ha2 (by omega)
    · have hil := hfir.1.1.1.1; have hir := hfir.1.1.1.2
      have hjl := hfjr.1.1.1.1; have hjr := hfjr.1.1.1.2
      rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hir] at hfir
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hfjr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfir hfjr
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdec
      have ha1 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hil hjl (by omega) (by omega)
        (by simpa using congrFun hdec 0)
      have ha2 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hir hjr (by omega) (by omega)
        (by simpa using congrFun hdec 1)
      exact hC.formCanon i j hi hj (by omega) ha1 ha2 (by omega)
    · have hil := hfir.1.1.1.1; have hir := hfir.1.1.1.2
      have hjl := hfjr.1.1.1.1; have hjr := hfjr.1.1.1.2
      rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hir] at hfir
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hfjr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfir hfjr
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdec
      have ha1 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hil hjl (by omega) (by omega)
        (by simpa using congrFun hdec 0)
      have ha2 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hir hjr (by omega) (by omega)
        (by simpa using congrFun hdec 1)
      exact hC.formCanon i j hi hj (by omega) ha1 ha2 (by omega)
    · have hil := hfir.1.1.1.1; have hir := hfir.1.1.1.2
      have hjl := hfjr.1.1.1.1; have hjr := hfjr.1.1.1.2
      rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hir] at hfir
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjr] at hfjr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfir hfjr
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdec
      have ha1 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hil hjl (by omega) (by omega)
        (by simpa using congrFun hdec 0)
      have ha2 := DAGBuilder.decodeTerm_inj (bv := bv) hV hC hir hjr (by omega) (by omega)
        (by simpa using congrFun hdec 1)
      exact hC.formCanon i j hi hj (by omega) ha1 ha2 (by omega)
    · have hl1 := lt_trans hfir.1.1 hi; have hr1 := lt_trans hfir.1.2 hi
      have hl2 := lt_trans hfjr.1.1 hj; have hr2 := lt_trans hfjr.1.2 hj
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hr1] at hfir
      rw [List.getElem?_eq_getElem hl2, List.getElem?_eq_getElem hr2] at hfjr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfir hfjr
      simp only [Semiformula.and_inj] at hdec
      have ha1 := ih (B.forms[i].a1 + B.forms[j].a1) (by omega) rfl hl1 hl2 bv
        (by omega) (by omega) hdec.1
      have ha2 := ih (B.forms[i].a2 + B.forms[j].a2) (by omega) rfl hr1 hr2 bv
        (by omega) (by omega) hdec.2
      exact hC.formCanon i j hi hj (by omega) ha1 ha2 (by omega)
    · have hl1 := lt_trans hfir.1.1 hi; have hr1 := lt_trans hfir.1.2 hi
      have hl2 := lt_trans hfjr.1.1 hj; have hr2 := lt_trans hfjr.1.2 hj
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hr1] at hfir
      rw [List.getElem?_eq_getElem hl2, List.getElem?_eq_getElem hr2] at hfjr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfir hfjr
      simp only [Semiformula.or_inj] at hdec
      have ha1 := ih (B.forms[i].a1 + B.forms[j].a1) (by omega) rfl hl1 hl2 bv
        (by omega) (by omega) hdec.1
      have ha2 := ih (B.forms[i].a2 + B.forms[j].a2) (by omega) rfl hr1 hr2 bv
        (by omega) (by omega) hdec.2
      exact hC.formCanon i j hi hj (by omega) ha1 ha2 (by omega)
    · have hl1 := lt_trans hfir.1.1 hi; have hl2 := lt_trans hfjr.1.1 hj
      rw [List.getElem?_eq_getElem hl1] at hfir; rw [List.getElem?_eq_getElem hl2] at hfjr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfir hfjr
      simp only [Semiformula.all_inj] at hdec
      have ha1 := ih (B.forms[i].a1 + B.forms[j].a1) (by omega) rfl hl1 hl2 (bv + 1)
        (by omega) (by omega) hdec
      exact hC.formCanon i j hi hj (by omega) ha1 (by omega) (by omega)
    · have hl1 := lt_trans hfir.1.1 hi; have hl2 := lt_trans hfjr.1.1 hj
      rw [List.getElem?_eq_getElem hl1] at hfir; rw [List.getElem?_eq_getElem hl2] at hfjr
      simp only [Bool.and_eq_true, beq_iff_eq] at hfir hfjr
      simp only [Semiformula.exs_inj] at hdec
      have ha1 := ih (B.forms[i].a1 + B.forms[j].a1) (by omega) rfl hl1 hl2 (bv + 1)
        (by omega) (by omega) hdec
      exact hC.formCanon i j hi hj (by omega) ha1 (by omega) (by omega)

/-! #### Primitive Append Operations on `DAGBuilder` -/

/-- Append a single term node `r` to `B.terms`. -/
def DAGBuilder.pushTerm (B : DAGBuilder) (r : TermRec) : DAGBuilder × ℕ :=
  ({ B with terms := B.terms ++ [r] }, B.terms.length)

lemma DAGBuilder.pushTerm_extends (B : DAGBuilder) (r : TermRec) :
    B.Extends (B.pushTerm r).1 :=
  ⟨List.prefix_append _ _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _⟩

lemma DAGBuilder.pushTerm_valid {restrict : Bool} {B : DAGBuilder} (hV : B.Valid restrict)
    {r : TermRec} (hr : termRecOk (B.terms ++ [r]) B.terms.length = true) :
    (B.pushTerm r).1.Valid restrict := by
  have hExt := B.pushTerm_extends r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [DAGBuilder.pushTerm, List.length_append, List.length_singleton] at hi ⊢
    by_cases hlt : i < B.terms.length
    · exact termRecOk_prefix hExt.terms hlt (hV.termOk i hlt)
    · have hi_eq : i = B.terms.length := by omega
      subst hi_eq; exact hr
  · intro i hi
    exact formStructOkRelaxed_prefix hExt.terms hExt.forms hV.formOk hi
  · exact hV.negOk
  · exact hV.rankOk
  · intro e he
    exact rwRecOkRelaxed_prefix hExt.terms hExt.forms hExt.rws hV.termOk he (hV.rwOk e he)
  · intro j hj
    exact parseRecOk_prefix hExt.terms hExt.forms hExt.parse hV.parseOk hj
  · intro i hi
    exact stepRecOk_prefix hExt hV hi

/-- Append a dual pair of formula nodes `[f, fn]` to `B.forms`, returning the index of `f`. -/
def DAGBuilder.pushFormPair (B : DAGBuilder) (f fn : FormRec) : DAGBuilder × ℕ :=
  ({ B with forms := B.forms ++ [f, fn] }, B.forms.length)

lemma DAGBuilder.pushFormPair_extends (B : DAGBuilder) (f fn : FormRec) :
    B.Extends (B.pushFormPair f fn).1 :=
  ⟨List.prefix_refl _, List.prefix_append _ _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_refl _⟩

lemma DAGBuilder.pushFormPair_valid {restrict : Bool} {B : DAGBuilder} (hV : B.Valid restrict)
    {f fn : FormRec}
    (hf1 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) B.forms.length = true)
    (hf2 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) (B.forms.length + 1) = true)
    (hn1 : formNegOk (B.forms ++ [f, fn]) B.forms.length = true)
    (hn2 : formNegOk (B.forms ++ [f, fn]) (B.forms.length + 1) = true)
    (hrank : restrict = true →
      f.sr ≤ ISIGMA1_RANK_BOUND ∧ f.pr ≤ ISIGMA1_RANK_BOUND ∧
      fn.sr ≤ ISIGMA1_RANK_BOUND ∧ fn.pr ≤ ISIGMA1_RANK_BOUND) :
    (B.pushFormPair f fn).1.Valid restrict := by
  have hExt := B.pushFormPair_extends f fn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hV.termOk
  · intro i hi
    simp only [DAGBuilder.pushFormPair, List.length_append, List.length_cons,
      List.length_nil] at hi ⊢
    by_cases hlt : i < B.forms.length
    · exact formStructOkRelaxed_prefix hExt.terms hExt.forms hV.formOk hlt
    · by_cases heq : i = B.forms.length
      · subst heq; exact hf1
      · have hi2 : i = B.forms.length + 1 := by omega
        subst hi2; exact hf2
  · intro i hi
    simp only [DAGBuilder.pushFormPair, List.length_append, List.length_cons,
      List.length_nil] at hi ⊢
    by_cases hlt : i < B.forms.length
    · exact formNegOk_prefix hExt.forms hV.formOk hlt (hV.negOk i hlt)
    · by_cases heq : i = B.forms.length
      · subst heq; exact hn1
      · have hi2 : i = B.forms.length + 1 := by omega
        subst hi2; exact hn2
  · intro hres g hg
    simp only [DAGBuilder.pushFormPair, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with hg | rfl | rfl
    · exact hV.rankOk hres g hg
    · exact ⟨(hrank hres).1, (hrank hres).2.1⟩
    · exact ⟨(hrank hres).2.2.1, (hrank hres).2.2.2⟩
  · intro e he
    exact rwRecOkRelaxed_prefix hExt.terms hExt.forms hExt.rws hV.termOk he (hV.rwOk e he)
  · intro j hj
    exact parseRecOk_prefix hExt.terms hExt.forms hExt.parse hV.parseOk hj
  · intro i hi
    exact stepRecOk_prefix hExt hV hi

/-- Append a single rewrite witness `r` to `B.rws`. -/
def DAGBuilder.pushRw (B : DAGBuilder) (r : RwRec) : DAGBuilder × ℕ :=
  ({ B with rws := B.rws ++ [r] }, B.rws.length)

lemma DAGBuilder.pushRw_extends (B : DAGBuilder) (r : RwRec) :
    B.Extends (B.pushRw r).1 :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_append _ _, List.prefix_refl _,
    List.prefix_refl _⟩

lemma DAGBuilder.pushRw_valid {restrict : Bool} {B : DAGBuilder} (hV : B.Valid restrict)
    {r : RwRec} (hr : rwRecOkRelaxed B.terms B.forms (B.rws ++ [r]) B.rws.length = true) :
    (B.pushRw r).1.Valid restrict := by
  have hExt := B.pushRw_extends r
  refine ⟨hV.termOk, hV.formOk, hV.negOk, hV.rankOk, ?_, hV.parseOk, ?_⟩
  · intro e he
    simp only [DAGBuilder.pushRw, List.length_append, List.length_singleton] at he ⊢
    by_cases hlt : e < B.rws.length
    · exact rwRecOkRelaxed_prefix hExt.terms hExt.forms hExt.rws hV.termOk hlt (hV.rwOk e hlt)
    · have he_eq : e = B.rws.length := by omega
      subst he_eq; exact hr
  · intro i hi
    exact stepRecOk_prefix hExt hV hi

/-- Append a single Hilbert step `s` to `B.steps`. -/
def DAGBuilder.pushStep (B : DAGBuilder) (s : StepRec) : DAGBuilder × ℕ :=
  ({ B with steps := B.steps ++ [s] }, B.steps.length)

lemma DAGBuilder.pushStep_extends (B : DAGBuilder) (s : StepRec) :
    B.Extends (B.pushStep s).1 :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_append _ _,
    List.prefix_refl _⟩

lemma DAGBuilder.pushStep_valid {restrict : Bool} {B : DAGBuilder} (hV : B.Valid restrict)
    {s : StepRec}
    (hs : stepRecOk restrict ((B.pushStep s).1.toProof 0) B.steps.length = true) :
    (B.pushStep s).1.Valid restrict := by
  have hExt := B.pushStep_extends s
  refine ⟨hV.termOk, hV.formOk, hV.negOk, hV.rankOk, hV.rwOk, hV.parseOk, ?_⟩
  intro i hi
  simp only [DAGBuilder.pushStep, List.length_append, List.length_singleton] at hi
  by_cases hlt : i < B.steps.length
  · exact stepRecOk_prefix hExt hV hlt
  · have hi_eq : i = B.steps.length := by omega
    subst hi_eq; exact hs

/-! #### Relative Polish Parse Segments (`shiftParseSeg`, `parseSegOk`, `appendParse`) -/

/-- Shift `endPos` of every entry in a relative parse segment by `dp`. -/
def shiftParseSeg (dp : ℕ) (seg : List ParseRec) : List ParseRec :=
  seg.map fun r => { r with endPos := r.endPos + dp }

lemma shiftParseSeg_length (dp : ℕ) (seg : List ParseRec) :
    (shiftParseSeg dp seg).length = seg.length := by
  simp [shiftParseSeg]

lemma shiftParseSeg_getElem? (dp : ℕ) (seg : List ParseRec) (j : ℕ) :
    GetElem?.getElem? (shiftParseSeg dp seg) j =
      seg[j]?.map fun r => { r with endPos := r.endPos + dp } := by
  simp [shiftParseSeg]

/-- A self-contained relative parse segment valid at offsets `0..seg.length - 1`. -/
def parseSegOk (terms : List TermRec) (forms : List FormRec) (seg : List ParseRec) : Prop :=
  ∀ j < seg.length, parseRecOk terms forms seg j = true

lemma parseSegOk_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (ht : t₁ <+: t₂) (hf : f₁ <+: f₂) {seg : List ParseRec}
    (h : parseSegOk t₁ f₁ seg) : parseSegOk t₂ f₂ seg :=
  fun _ hj => parseRecOk_prefix ht hf (List.prefix_refl _) h hj

lemma parseRecOk_append_shiftSeg {terms : List TermRec} {forms : List FormRec}
    {p₁ seg : List ParseRec} (hseg : parseSegOk terms forms seg)
    {j : ℕ} (hj : j < seg.length) :
    parseRecOk terms forms (p₁ ++ shiftParseSeg p₁.length seg) (p₁.length + j) = true := by
  have hok := hseg j hj
  rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hok
  have hget : ∀ k (hk : k < seg.length),
      GetElem?.getElem? (p₁ ++ shiftParseSeg p₁.length seg) (p₁.length + k) =
        some { seg[k] with endPos := seg[k].endPos + p₁.length } := by
    intro k hk
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      shiftParseSeg_getElem?, List.getElem?_eq_getElem hk, Option.map_some]
  rw [parseRecOk_some (hget j hj)]
  simp only [List.length_append, shiftParseSeg_length, Bool.and_eq_true,
    decide_eq_true_eq] at hok ⊢
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hb := hok.2
  rcases his : seg[j].isForm with _ | _ | _ <;> simp only [his] at hb ⊢
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    have hnode := hb.1; have htok := hb.2; clear hb
    refine ⟨hnode, ?_⟩
    rw [List.getElem?_eq_getElem hnode] at htok ⊢
    dsimp only at htok ⊢
    rcases htk : seg[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htk] at htok ⊢
    · cases htok
    · simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have hj1 := htok.1
      have hadd1 : p₁.length + j + 1 = p₁.length + (j + 1) := by omega
      rw [hadd1, hget (j + 1) hj1]
      rw [List.getElem?_eq_getElem hj1] at htok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have he1 := htok.2.1.2
      rw [Nat.add_comm seg[j + 1].endPos p₁.length, hget _ he1]
      rw [List.getElem?_eq_getElem he1] at htok
      simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢
      exact ⟨by omega, ⟨htok.2.1.1, by omega⟩, ⟨⟨⟨⟨htok.2.2.1.1.1.1, by omega⟩,
        htok.2.2.1.1.2⟩, htok.2.2.1.2⟩, htok.2.2.2⟩⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have hj1 := htok.1
      have hadd1 : p₁.length + j + 1 = p₁.length + (j + 1) := by omega
      rw [hadd1, hget (j + 1) hj1]
      rw [List.getElem?_eq_getElem hj1] at htok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have he1 := htok.2.1.2
      rw [Nat.add_comm seg[j + 1].endPos p₁.length, hget _ he1]
      rw [List.getElem?_eq_getElem he1] at htok
      simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢
      exact ⟨by omega, ⟨htok.2.1.1, by omega⟩, ⟨⟨⟨⟨htok.2.2.1.1.1.1, by omega⟩,
        htok.2.2.1.1.2⟩, htok.2.2.1.2⟩, htok.2.2.2⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
      have hj1 := htok.1
      have hadd1 : p₁.length + j + 1 = p₁.length + (j + 1) := by omega
      rw [hadd1, hget (j + 1) hj1]
      rw [List.getElem?_eq_getElem hj1] at htok
      simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢
      exact ⟨by omega, ⟨⟨htok.2.1.1.1, by omega⟩, htok.2.1.2⟩, htok.2.2⟩
    · cases htok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    have hnode := hb.1; have htok := hb.2; clear hb
    refine ⟨hnode, ?_⟩
    rw [List.getElem?_eq_getElem hnode] at htok ⊢
    dsimp only at htok ⊢
    rcases htk : seg[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htk] at htok ⊢
    all_goals first
      | cases htok
      | (simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢; omega)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
         have hj1 := htok.1
         have hadd1 : p₁.length + j + 1 = p₁.length + (j + 1) := by omega
         rw [hadd1, hget (j + 1) hj1]
         rw [List.getElem?_eq_getElem hj1] at htok
         first
         | (simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢
            exact ⟨by omega, ⟨⟨⟨htok.2.1.1.1, by omega⟩, htok.2.1.2⟩, htok.2.2⟩⟩)
         | (simp only [Bool.and_eq_true, decide_eq_true_eq] at htok ⊢
            have he1 := htok.2.1.2
            rw [Nat.add_comm seg[j + 1].endPos p₁.length, hget _ he1]
            rw [List.getElem?_eq_getElem he1] at htok
            simp only [Bool.and_eq_true, beq_iff_eq] at htok ⊢
            exact ⟨by omega, ⟨htok.2.1.1, by omega⟩, ⟨⟨⟨⟨htok.2.2.1.1.1.1, by omega⟩,
              htok.2.2.1.1.2⟩, htok.2.2.1.2⟩, htok.2.2.2⟩⟩))
  · cases hb

/-- Append a relative parse segment `seg` to `B.parse`, returning its starting index. -/
def DAGBuilder.appendParse (B : DAGBuilder) (seg : List ParseRec) : DAGBuilder × ℕ :=
  ({ B with parse := B.parse ++ shiftParseSeg B.parse.length seg }, B.parse.length)

lemma DAGBuilder.appendParse_extends (B : DAGBuilder) (seg : List ParseRec) :
    B.Extends (B.appendParse seg).1 :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
    List.prefix_append _ _⟩

lemma DAGBuilder.appendParse_valid {restrict : Bool} {B : DAGBuilder} (hV : B.Valid restrict)
    {seg : List ParseRec} (hseg : parseSegOk B.terms B.forms seg) :
    (B.appendParse seg).1.Valid restrict := by
  have hExt := B.appendParse_extends seg
  refine ⟨hV.termOk, hV.formOk, hV.negOk, hV.rankOk, hV.rwOk, ?_, ?_⟩
  · intro j hj
    simp only [DAGBuilder.appendParse, List.length_append, shiftParseSeg_length] at hj ⊢
    by_cases hlt : j < B.parse.length
    · exact parseRecOk_prefix hExt.terms hExt.forms hExt.parse hV.parseOk hlt
    · have hj' : j - B.parse.length < seg.length := by omega
      have heq : B.parse.length + (j - B.parse.length) = j := by omega
      rw [← heq]
      exact parseRecOk_append_shiftSeg hseg hj'
  · intro i hi
    exact stepRecOk_prefix hExt hV hi

lemma parseSegTokens_append_shiftSeg (p₁ seg : List ParseRec) (hne : 0 < seg.length)
    (hend : seg[0].endPos = seg.length) :
    parseSegTokens (p₁ ++ shiftParseSeg p₁.length seg) p₁.length = seg.map ParseRec.tok := by
  have hget : GetElem?.getElem? (p₁ ++ shiftParseSeg p₁.length seg) p₁.length =
      some { seg[0] with endPos := seg[0].endPos + p₁.length } := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, shiftParseSeg_getElem?,
      List.getElem?_eq_getElem hne, Option.map_some]
  rw [parseSegTokens, hget]
  dsimp only
  rw [hend, Nat.add_sub_cancel, List.drop_left, shiftParseSeg,
    List.take_of_length_le (by simp : (List.map _ seg).length ≤ seg.length), List.map_map]
  rfl

lemma parseSegOk_cons_unary {terms : List TermRec} {forms : List FormRec}
    {r : ParseRec} {seg1 : List ParseRec}
    (h1 : parseSegOk terms forms seg1)
    (h0 : parseRecOk terms forms (r :: shiftParseSeg 1 seg1) 0 = true) :
    parseSegOk terms forms (r :: shiftParseSeg 1 seg1) := by
  intro j hj
  cases j with
  | zero => exact h0
  | succ k =>
    have hk : k < seg1.length := by simp [shiftParseSeg_length] at hj; omega
    have hcons : r :: shiftParseSeg 1 seg1 = [r] ++ shiftParseSeg [r].length seg1 := rfl
    rw [hcons, show k + 1 = [r].length + k by simp; omega]
    exact parseRecOk_append_shiftSeg h1 hk

lemma parseSegOk_cons_binary {terms : List TermRec} {forms : List FormRec}
    {r : ParseRec} {seg1 seg2 : List ParseRec}
    (h1 : parseSegOk terms forms seg1) (h2 : parseSegOk terms forms seg2)
    (h0 : parseRecOk terms forms
      (r :: (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true) :
    parseSegOk terms forms
      (r :: (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) := by
  let p1 := [r] ++ shiftParseSeg 1 seg1
  have hp1_len : p1.length = 1 + seg1.length := by simp [p1, shiftParseSeg_length]; omega
  have heq : r :: (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2) =
      p1 ++ shiftParseSeg p1.length seg2 := by
    rw [hp1_len]; simp [p1]
  intro j hj
  rw [heq] at hj ⊢
  by_cases hlt1 : j < p1.length
  · cases j with
    | zero => rw [← heq]; exact h0
    | succ m =>
      have hm : m < seg1.length := by simp [hp1_len] at hlt1; omega
      have hpref : p1 <+: (p1 ++ shiftParseSeg p1.length seg2) :=
        List.prefix_append _ _
      have h1_ext : ∀ k < seg1.length,
          parseRecOk terms forms (p1 ++ shiftParseSeg p1.length seg2) (1 + k) = true := by
        intro k hk
        have hqok : parseRecOk terms forms p1 (1 + k) = true :=
          parseRecOk_append_shiftSeg (p₁ := [r]) h1 hk
        have hk_lt : 1 + k < p1.length := by omega
        rw [parseRecOk_some (List.getElem?_eq_getElem hk_lt)] at hqok
        rw [parseRecOk_some (by rw [getElem?_of_prefix hpref hk_lt, List.getElem?_eq_getElem hk_lt])]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hqok ⊢
        refine ⟨⟨hqok.1.1, le_trans hqok.1.2 hpref.length_le⟩, ?_⟩
        have hb := hqok.2
        rcases his : p1[1 + k].isForm with _ | _ | _ <;> simp only [his] at hb ⊢
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
          have hnode := hb.1; have htk := hb.2; clear hb
          refine ⟨hnode, ?_⟩
          rw [List.getElem?_eq_getElem hnode] at htk ⊢
          dsimp only at htk ⊢
          rcases htok : p1[1 + k].tok with _ | _ | _ | _ | _ | _ | _ | _ <;>
            simp only [htok] at htk ⊢
          · cases htk
          · exact htk
          · exact htk
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at htk ⊢
            have hj1 := htk.1
            refine ⟨lt_of_lt_of_le hj1 hpref.length_le, ?_⟩
            rw [getElem?_of_prefix hpref hj1, List.getElem?_eq_getElem hj1]
            rw [List.getElem?_eq_getElem hj1] at htk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htk ⊢
            rw [getElem?_of_prefix hpref htk.2.1.2]
            exact ⟨⟨htk.2.1.1, lt_of_lt_of_le htk.2.1.2 hpref.length_le⟩, htk.2.2⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at htk ⊢
            have hj1 := htk.1
            refine ⟨lt_of_lt_of_le hj1 hpref.length_le, ?_⟩
            rw [getElem?_of_prefix hpref hj1, List.getElem?_eq_getElem hj1]
            rw [List.getElem?_eq_getElem hj1] at htk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htk ⊢
            rw [getElem?_of_prefix hpref htk.2.1.2]
            exact ⟨⟨htk.2.1.1, lt_of_lt_of_le htk.2.1.2 hpref.length_le⟩, htk.2.2⟩
          · exact htk
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at htk ⊢
            have hj1 := htk.1
            refine ⟨lt_of_lt_of_le hj1 hpref.length_le, ?_⟩
            rw [getElem?_of_prefix hpref hj1, List.getElem?_eq_getElem hj1]
            rw [List.getElem?_eq_getElem hj1] at htk
            exact htk.2
          · cases htk
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
          have hnode := hb.1; have htk := hb.2; clear hb
          refine ⟨hnode, ?_⟩
          rw [List.getElem?_eq_getElem hnode] at htk ⊢
          dsimp only at htk ⊢
          rcases htok : p1[1 + k].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
            simp only [htok] at htk ⊢
          all_goals first
            | cases htk
            | exact htk
            | (simp only [Bool.and_eq_true, decide_eq_true_eq] at htk ⊢
               have hj1 := htk.1
               refine ⟨lt_of_lt_of_le hj1 hpref.length_le, ?_⟩
               rw [getElem?_of_prefix hpref hj1, List.getElem?_eq_getElem hj1]
               rw [List.getElem?_eq_getElem hj1] at htk
               first
               | exact htk.2
               | (simp only [Bool.and_eq_true, decide_eq_true_eq] at htk ⊢
                  rw [getElem?_of_prefix hpref htk.2.1.2]
                  exact ⟨⟨htk.2.1.1, lt_of_lt_of_le htk.2.1.2 hpref.length_le⟩, htk.2.2⟩))
        · cases hb
      rw [show m + 1 = 1 + m by omega]
      exact h1_ext m hm
  · have hj' : j - p1.length < seg2.length := by
      simp only [List.length_append, shiftParseSeg_length] at hj; omega
    rw [show j = p1.length + (j - p1.length) by omega]
    exact parseRecOk_append_shiftSeg h2 hj'

lemma parseRecOk_cons_binary_term {terms : List TermRec} {forms : List FormRec}
    {tok idx tag a1 a2 : ℕ} {seg1 seg2 : List ParseRec}
    (htok_tag : (tok = TOK_ADD ∧ tag = 4) ∨ (tok = TOK_MUL ∧ tag = 5))
    (hi : idx < terms.length) (htg : terms[idx].tag = tag)
    (ha1 : terms[idx].a1 = a1) (ha2 : terms[idx].a2 = a2)
    (hne1 : 0 < seg1.length) (hf01 : seg1[0].isForm = 0)
    (hnode1 : seg1[0].node = a1) (hend1 : seg1[0].endPos = seg1.length)
    (hne2 : 0 < seg2.length) (hf02 : seg2[0].isForm = 0)
    (hnode2 : seg2[0].node = a2) (hend2 : seg2[0].endPos = seg2.length) :
    parseRecOk terms forms
      (⟨tok, 1 + seg1.length + seg2.length, idx, 0⟩ ::
        (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true := by
  let L := ⟨tok, 1 + seg1.length + seg2.length, idx, 0⟩ ::
    (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
  have hlen : L.length = 1 + seg1.length + seg2.length := by
    simp only [L, List.length_cons, List.length_append, shiftParseSeg_length]; omega
  have hp1 : L[1]? = some { seg1[0] with endPos := seg1[0].endPos + 1 } := by
    simp only [L, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [shiftParseSeg_length]; exact hne1),
      shiftParseSeg_getElem?, List.getElem?_eq_getElem hne1, Option.map_some]
  have hp2 : L[seg1[0].endPos + 1]? =
      some { seg2[0] with endPos := seg2[0].endPos + (1 + seg1.length) } := by
    simp only [L, hend1, show seg1.length + 1 = Nat.succ seg1.length from rfl, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp [shiftParseSeg_length]),
      shiftParseSeg_length, Nat.sub_self, shiftParseSeg_getElem?,
      List.getElem?_eq_getElem hne2, Option.map_some]
  change parseRecOk terms forms L 0 = true
  rw [parseRecOk_some (show L[0]? = some ⟨tok, 1 + seg1.length + seg2.length, idx, 0⟩ from rfl)]
  dsimp only
  rw [List.getElem?_eq_getElem hi]
  rcases htok_tag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    dsimp only [TOK_ADD, TOK_MUL]
    rw [Nat.zero_add, hp1]; dsimp only; rw [hp2]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hlen, hf01, hf02, hnode1, hnode2,
      hend1, hend2, htg, ha1, ha2]
    refine ⟨⟨by omega, by omega⟩, hi, by omega, ⟨trivial, by omega⟩,
      ⟨⟨⟨⟨trivial, by omega⟩, trivial⟩, trivial⟩, trivial⟩⟩)

lemma parseRecOk_cons_binary_form {terms : List TermRec} {forms : List FormRec}
    {tok idx tag a1 a2 cIsForm : ℕ} {seg1 seg2 : List ParseRec}
    (htok_tag :
      (tok = TOK_EQ ∧ tag = 2 ∧ cIsForm = 0) ∨
      (tok = TOK_NEQ ∧ tag = 3 ∧ cIsForm = 0) ∨
      (tok = TOK_LT ∧ tag = 4 ∧ cIsForm = 0) ∨
      (tok = TOK_NLT ∧ tag = 5 ∧ cIsForm = 0) ∨
      (tok = TOK_AND ∧ tag = 6 ∧ cIsForm = 1) ∨
      (tok = TOK_OR ∧ tag = 7 ∧ cIsForm = 1))
    (hi : idx < forms.length) (htg : forms[idx].tag = tag)
    (ha1 : forms[idx].a1 = a1) (ha2 : forms[idx].a2 = a2)
    (hne1 : 0 < seg1.length) (hf01 : seg1[0].isForm = cIsForm)
    (hnode1 : seg1[0].node = a1) (hend1 : seg1[0].endPos = seg1.length)
    (hne2 : 0 < seg2.length) (hf02 : seg2[0].isForm = cIsForm)
    (hnode2 : seg2[0].node = a2) (hend2 : seg2[0].endPos = seg2.length) :
    parseRecOk terms forms
      (⟨tok, 1 + seg1.length + seg2.length, idx, 1⟩ ::
        (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true := by
  let L := ⟨tok, 1 + seg1.length + seg2.length, idx, 1⟩ ::
    (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
  have hlen : L.length = 1 + seg1.length + seg2.length := by
    simp only [L, List.length_cons, List.length_append, shiftParseSeg_length]; omega
  have hp1 : L[1]? = some { seg1[0] with endPos := seg1[0].endPos + 1 } := by
    simp only [L, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp [shiftParseSeg_length]; exact hne1),
      shiftParseSeg_getElem?, List.getElem?_eq_getElem hne1, Option.map_some]
  have hp2 : L[seg1[0].endPos + 1]? =
      some { seg2[0] with endPos := seg2[0].endPos + (1 + seg1.length) } := by
    simp only [L, hend1, show seg1.length + 1 = Nat.succ seg1.length from rfl, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp [shiftParseSeg_length]),
      shiftParseSeg_length, Nat.sub_self, shiftParseSeg_getElem?,
      List.getElem?_eq_getElem hne2, Option.map_some]
  change parseRecOk terms forms L 0 = true
  rw [parseRecOk_some (show L[0]? = some ⟨tok, 1 + seg1.length + seg2.length, idx, 1⟩ from rfl)]
  dsimp only
  rw [List.getElem?_eq_getElem hi]
  rcases htok_tag with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
    dsimp only [TOK_EQ, TOK_NEQ, TOK_LT, TOK_NLT, TOK_AND, TOK_OR]
    rw [Nat.zero_add, hp1]; dsimp only; rw [hp2]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hlen, hf01, hf02, hnode1, hnode2,
      hend1, hend2, htg, ha1, ha2]
    refine ⟨⟨by omega, by omega⟩, hi, by omega, ⟨trivial, by omega⟩,
      ⟨⟨⟨⟨trivial, by omega⟩, trivial⟩, trivial⟩, trivial⟩⟩)

/-! #### Canonical Lookup and Interning (`internTermRec`, `internFormPair`, `internTerm`, `internForm`) -/

/-- First index in `xs` satisfying predicate `p`. -/
def findIdxBy {α : Type*} (p : α → Bool) : List α → Option ℕ
  | [] => none
  | x :: xs =>
    if p x then some 0
    else (findIdxBy p xs).map Nat.succ

lemma findIdxBy_some {α : Type*} {p : α → Bool} :
    ∀ {xs : List α} {i : ℕ}, findIdxBy p xs = some i →
      ∃ hi : i < xs.length, p xs[i] = true
  | [], _, h => by simp [findIdxBy] at h
  | x :: xs, i, h => by
    simp only [findIdxBy] at h
    split_ifs at h with hp
    · cases h; exact ⟨Nat.zero_lt_succ _, hp⟩
    · cases hf : findIdxBy p xs with
      | none => rw [hf] at h; cases h
      | some j =>
        rw [hf] at h; cases h
        obtain ⟨hj, hpj⟩ := findIdxBy_some hf
        exact ⟨Nat.succ_lt_succ hj, hpj⟩

lemma findIdxBy_none {α : Type*} {p : α → Bool} :
    ∀ {xs : List α}, findIdxBy p xs = none →
      ∀ i (hi : i < xs.length), p xs[i] = false
  | [], _, _, hi => by cases hi
  | x :: xs, h, i, hi => by
    simp only [findIdxBy] at h
    split_ifs at h with hp
    have hf : findIdxBy p xs = none := by
      cases h' : findIdxBy p xs with
      | none => rfl
      | some j => rw [h'] at h; cases h
    cases i with
    | zero => exact Bool.eq_false_iff.mpr hp
    | succ k => exact findIdxBy_none hf k (Nat.lt_of_succ_lt_succ hi)

/-- Canonical term lookup/intern by `(tag, a1, a2)`. -/
def DAGBuilder.internTermRec (B : DAGBuilder) (r : TermRec) : DAGBuilder × ℕ :=
  match findIdxBy (fun x => x.tag == r.tag && x.a1 == r.a1 && x.a2 == r.a2) B.terms with
  | some i => (B, i)
  | none => B.pushTerm r

lemma DAGBuilder.internTermRec_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {r : TermRec}
    (hr : termRecOk (B.terms ++ [r]) B.terms.length = true) :
    let res := B.internTermRec r
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    ∃ hi : res.2 < res.1.terms.length,
      res.1.terms[res.2].tag = r.tag ∧ res.1.terms[res.2].a1 = r.a1 ∧
      res.1.terms[res.2].a2 = r.a2 := by
  dsimp only [DAGBuilder.internTermRec]
  cases hf : findIdxBy (fun x => x.tag == r.tag && x.a1 == r.a1 && x.a2 == r.a2) B.terms with
  | some i =>
    obtain ⟨hi, hmatch⟩ := findIdxBy_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    exact ⟨DAGBuilder.Extends.refl B, hV, hC, hi, hmatch.1.1, hmatch.1.2, hmatch.2⟩
  | none =>
    have hnone := findIdxBy_none hf
    refine ⟨B.pushTerm_extends r, B.pushTerm_valid hV hr, ?_, ?_⟩
    · refine ⟨?_, hC.formCanon⟩
      intro i j hi hj htag ha1 ha2
      simp only [DAGBuilder.pushTerm, List.length_append, List.length_singleton] at hi hj
      by_cases hi' : i < B.terms.length <;> by_cases hj' : j < B.terms.length
      · have hgi := getElem_of_prefix (B.pushTerm_extends r).terms hi'
        have hgj := getElem_of_prefix (B.pushTerm_extends r).terms hj'
        rw [hgi, hgj] at htag ha1 ha2
        exact hC.termCanon i j hi' hj' htag ha1 ha2
      · have hj_eq : j = B.terms.length := by omega
        subst hj_eq
        have hgi := getElem_of_prefix (B.pushTerm_extends r).terms hi'
        have hgj : (B.pushTerm r).1.terms[B.terms.length] = r := by simp [DAGBuilder.pushTerm]
        rw [hgi, hgj] at htag ha1 ha2
        have hfalse := hnone i hi'
        simp [htag, ha1, ha2] at hfalse
      · have hi_eq : i = B.terms.length := by omega
        subst hi_eq
        have hgj := getElem_of_prefix (B.pushTerm_extends r).terms hj'
        have hgi : (B.pushTerm r).1.terms[B.terms.length] = r := by simp [DAGBuilder.pushTerm]
        rw [hgi, hgj] at htag ha1 ha2
        have hfalse := hnone j hj'
        simp [htag, ha1, ha2] at hfalse
      · omega
    · refine ⟨by simp [DAGBuilder.pushTerm], ?_⟩
      simp [DAGBuilder.pushTerm]

lemma DAGBuilder.internTermRec_cost_le (B : DAGBuilder) (r : TermRec) :
    ((B.internTermRec r).1.terms.map TermRec.cost).sum ≤
      (B.terms.map TermRec.cost).sum + r.cost := by
  unfold DAGBuilder.internTermRec
  cases findIdxBy (fun x => x.tag == r.tag && x.a1 == r.a1 && x.a2 == r.a2) B.terms with
  | some _ => dsimp only; omega
  | none => simp [DAGBuilder.pushTerm]

lemma DAGBuilder.internTermRec_of_exists (B : DAGBuilder) (r : TermRec)
    (hex : ∃ i, ∃ _ : i < B.terms.length,
      B.terms[i].tag = r.tag ∧ B.terms[i].a1 = r.a1 ∧ B.terms[i].a2 = r.a2) :
    (B.internTermRec r).1 = B := by
  unfold DAGBuilder.internTermRec
  cases hf : findIdxBy (fun x => x.tag == r.tag && x.a1 == r.a1 && x.a2 == r.a2) B.terms with
  | some _ => rfl
  | none =>
    obtain ⟨i, hi, h1, h2, h3⟩ := hex
    have hfalse := findIdxBy_none hf i hi
    simp [h1, h2, h3] at hfalse

/-- Pre-populate canonical bound-variable nodes `#0, #1, ..., #m`. -/
def DAGBuilder.internBvarChain (B : DAGBuilder) : ℕ → DAGBuilder
  | 0 => (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1
  | m + 1 => ((B.internBvarChain m).internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1

lemma DAGBuilder.internBvarChain_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (M : ℕ) :
    let B' := B.internBvarChain M
    B.Extends B' ∧ B'.Valid restrict ∧ B'.Canon ∧
    B'.forms = B.forms ∧ B'.rws = B.rws ∧ B'.steps = B.steps ∧ B'.parse = B.parse ∧
    (∀ k ≤ M, ∃ i, ∃ _ : i < B'.terms.length,
      B'.terms[i].tag = 2 ∧ B'.terms[i].a1 = k ∧ B'.terms[i].a2 = 0) ∧
    (B'.terms.map TermRec.cost).sum ≤ (B.terms.map TermRec.cost).sum + (M + 1) ^ 2 := by
  induction M with
  | zero =>
    have hr : termRecOk (B.terms ++ [⟨2, 0, 0, 1, 0⟩]) B.terms.length = true := by
      simp [termRecOk]
    have hs := B.internTermRec_spec hV hC hr
    have hcost := B.internTermRec_cost_le ⟨2, 0, 0, 1, 0⟩
    have hfields : (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.forms = B.forms ∧
        (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.rws = B.rws ∧
        (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.steps = B.steps ∧
        (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.parse = B.parse := by
      unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
    obtain ⟨hi, ht, ha1, ha2⟩ := hs.2.2.2
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨_, hi, ht, ha1, ha2⟩
    · simp only [TermRec.cost] at hcost; simp only [DAGBuilder.internBvarChain]; omega
  | succ m ih =>
    obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, hbvars1, hcost1⟩ := ih
    set B1 := B.internBvarChain m
    have hr : termRecOk (B1.terms ++ [⟨2, m + 1, 0, m + 2, 1⟩]) B1.terms.length = true := by
      simp [termRecOk]
    have hs := B1.internTermRec_spec hV1 hC1 hr
    have hcost2 := B1.internTermRec_cost_le ⟨2, m + 1, 0, m + 2, 1⟩
    have hfields : (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.forms = B1.forms ∧
        (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.rws = B1.rws ∧
        (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.steps = B1.steps ∧
        (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.parse = B1.parse := by
      unfold DAGBuilder.internTermRec; cases findIdxBy _ B1.terms <;> simp [DAGBuilder.pushTerm]
    obtain ⟨hi, ht, ha1, ha2⟩ := hs.2.2.2
    refine ⟨hExt1.trans hs.1, hs.2.1, hs.2.2.1, hfields.1.trans hf1, hfields.2.1.trans hr1,
      hfields.2.2.1.trans hs1, hfields.2.2.2.trans hp1, ?_, ?_⟩
    · intro k hk
      by_cases hkm : k ≤ m
      · obtain ⟨j, hj, hjt, hja1, hja2⟩ := hbvars1 k hkm
        have hj' : j < (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.terms.length :=
          lt_of_lt_of_le hj hs.1.terms.length_le
        refine ⟨j, hj', ?_⟩
        change (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.terms[j].tag = 2 ∧
          (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.terms[j].a1 = k ∧
          (B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.terms[j].a2 = 0
        rw [getElem_of_prefix hs.1.terms hj]
        exact ⟨hjt, hja1, hja2⟩
      · have hkeq : k = m + 1 := by omega
        subst hkeq; exact ⟨_, hi, ht, ha1, ha2⟩
    · simp only [TermRec.cost] at hcost2
      change ((B1.internTermRec ⟨2, m + 1, 0, m + 2, 1⟩).1.terms.map TermRec.cost).sum ≤ _
      have hsq : (m + 1) ^ 2 + (1 + (m + 1)) ≤ (m + 1 + 1) ^ 2 := by nlinarith
      omega

/-- Canonical formula pair lookup/intern by `(f.tag, f.a1, f.a2, f.bv)`.
Note: `f` and `fn` must have `f.neg = B.forms.length + 1`, `fn.neg = B.forms.length`,
and be valid dual partners if appended. -/
def DAGBuilder.internFormPair (B : DAGBuilder) (f fn : FormRec) : DAGBuilder × ℕ :=
  match findIdxBy
      (fun x => x.tag == f.tag && x.a1 == f.a1 && x.a2 == f.a2 && x.bv == f.bv) B.forms with
  | some i => (B, i)
  | none => B.pushFormPair f fn

lemma DAGBuilder.internFormPair_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {f fn : FormRec}
    (hf1 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) B.forms.length = true)
    (hf2 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) (B.forms.length + 1) = true)
    (hn1 : formNegOk (B.forms ++ [f, fn]) B.forms.length = true)
    (hn2 : formNegOk (B.forms ++ [f, fn]) (B.forms.length + 1) = true)
    (hrank : restrict = true →
      f.sr ≤ ISIGMA1_RANK_BOUND ∧ f.pr ≤ ISIGMA1_RANK_BOUND ∧
      fn.sr ≤ ISIGMA1_RANK_BOUND ∧ fn.pr ≤ ISIGMA1_RANK_BOUND)
    (hdisj : f.tag ≠ fn.tag)
    (hdual_absent : (∀ i (hi : i < B.forms.length),
      ¬ (B.forms[i].tag = f.tag ∧ B.forms[i].a1 = f.a1 ∧
         B.forms[i].a2 = f.a2 ∧ B.forms[i].bv = f.bv)) →
      ∀ j (hj : j < B.forms.length),
        ¬ (B.forms[j].tag = fn.tag ∧ B.forms[j].a1 = fn.a1 ∧
           B.forms[j].a2 = fn.a2 ∧ B.forms[j].bv = fn.bv)) :
    let res := B.internFormPair f fn
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 2 ∧
    ∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].tag = f.tag ∧ res.1.forms[res.2].a1 = f.a1 ∧
      res.1.forms[res.2].a2 = f.a2 ∧ res.1.forms[res.2].bv = f.bv := by
  dsimp only [DAGBuilder.internFormPair]
  cases hf : findIdxBy
      (fun x => x.tag == f.tag && x.a1 == f.a1 && x.a2 == f.a2 && x.bv == f.bv) B.forms with
  | some i =>
    dsimp only
    obtain ⟨hi, hmatch⟩ := findIdxBy_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    exact ⟨DAGBuilder.Extends.refl B, hV, hC, rfl, rfl, rfl, rfl, by omega, hi,
      hmatch.1.1.1, hmatch.1.1.2, hmatch.1.2, hmatch.2⟩
  | none =>
    dsimp only
    have hnone := findIdxBy_none hf
    have hf_abs : ∀ i (hi : i < B.forms.length),
        ¬ (B.forms[i].tag = f.tag ∧ B.forms[i].a1 = f.a1 ∧
           B.forms[i].a2 = f.a2 ∧ B.forms[i].bv = f.bv) := by
      intro i hi ⟨h1, h2, h3, h4⟩
      have hfalse := hnone i hi
      simp [h1, h2, h3, h4] at hfalse
    have hfn_abs := hdual_absent hf_abs
    refine ⟨B.pushFormPair_extends f fn, B.pushFormPair_valid hV hf1 hf2 hn1 hn2 hrank,
      ?_, rfl, rfl, rfl, rfl, by simp [DAGBuilder.pushFormPair], ?_⟩
    · refine ⟨hC.termCanon, ?_⟩
      intro i j hi hj htag ha1 ha2 hbv
      simp only [DAGBuilder.pushFormPair, List.length_append, List.length_cons,
        List.length_nil] at hi hj
      have get_f : (B.pushFormPair f fn).1.forms[B.forms.length]'(by simp [DAGBuilder.pushFormPair]) = f := by
        simp [DAGBuilder.pushFormPair]
      have get_fn : (B.pushFormPair f fn).1.forms[B.forms.length + 1]'(by simp [DAGBuilder.pushFormPair]) = fn := by
        simp [DAGBuilder.pushFormPair]
      by_cases hi' : i < B.forms.length <;> by_cases hj' : j < B.forms.length
      · rw [getElem_of_prefix (B.pushFormPair_extends f fn).forms hi',
          getElem_of_prefix (B.pushFormPair_extends f fn).forms hj'] at htag ha1 ha2 hbv
        exact hC.formCanon i j hi' hj' htag ha1 ha2 hbv
      · rw [getElem_of_prefix (B.pushFormPair_extends f fn).forms hi'] at htag ha1 ha2 hbv
        by_cases hj1 : j = B.forms.length
        · subst hj1; rw [get_f] at htag ha1 ha2 hbv
          exact absurd ⟨htag, ha1, ha2, hbv⟩ (hf_abs i hi')
        · have hj2 : j = B.forms.length + 1 := by omega
          subst hj2; rw [get_fn] at htag ha1 ha2 hbv
          exact absurd ⟨htag, ha1, ha2, hbv⟩ (hfn_abs i hi')
      · rw [getElem_of_prefix (B.pushFormPair_extends f fn).forms hj'] at htag ha1 ha2 hbv
        by_cases hi1 : i = B.forms.length
        · subst hi1; rw [get_f] at htag ha1 ha2 hbv
          exact absurd ⟨htag.symm, ha1.symm, ha2.symm, hbv.symm⟩ (hf_abs j hj')
        · have hi2 : i = B.forms.length + 1 := by omega
          subst hi2; rw [get_fn] at htag ha1 ha2 hbv
          exact absurd ⟨htag.symm, ha1.symm, ha2.symm, hbv.symm⟩ (hfn_abs j hj')
      · by_cases hi1 : i = B.forms.length <;> by_cases hj1 : j = B.forms.length
        · omega
        · have hj2 : j = B.forms.length + 1 := by omega
          have hfi : (B.pushFormPair f fn).1.forms[i] = f := by simp [DAGBuilder.pushFormPair, hi1]
          have hfj : (B.pushFormPair f fn).1.forms[j] = fn := by simp [DAGBuilder.pushFormPair, hj2]
          rw [hfi, hfj] at htag; exact absurd htag hdisj
        · have hi2 : i = B.forms.length + 1 := by omega
          have hfi : (B.pushFormPair f fn).1.forms[i] = fn := by simp [DAGBuilder.pushFormPair, hi2]
          have hfj : (B.pushFormPair f fn).1.forms[j] = f := by simp [DAGBuilder.pushFormPair, hj1]
          rw [hfi, hfj] at htag; exact absurd htag.symm hdisj
        · omega
    · refine ⟨by simp [DAGBuilder.pushFormPair], ?_⟩
      simp [DAGBuilder.pushFormPair]

/-! #### Negation Involution and Canonical Form Constructors (`internFormPair` Helpers) -/

lemma formNegOk_props {forms : List FormRec}
    (hnok : ∀ i < forms.length, formNegOk forms i = true)
    {i : ℕ} (hi : i < forms.length) :
    ∃ hk : forms[i].neg < forms.length,
      forms[forms[i].neg].neg = i ∧
      forms[forms[i].neg].bv = forms[i].bv ∧
      forms[forms[i].neg].sr = forms[i].pr ∧
      forms[forms[i].neg].pr = forms[i].sr := by
  have h := hnok i hi
  simp only [formNegOk, List.getElem?_eq_getElem hi] at h
  have hk : forms[i].neg < forms.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  rw [List.getElem?_eq_getElem hk] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨hk, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

lemma formNegOk_dual_fields {terms : List TermRec} {forms : List FormRec}
    (hfok : ∀ i < forms.length, formStructOkRelaxed terms forms i = true)
    (hnok : ∀ i < forms.length, formNegOk forms i = true)
    {i : ℕ} (hi : i < forms.length) :
    let r := forms[i]
    let hk : r.neg < forms.length := (formNegOk_props hnok hi).1
    let rn := forms[r.neg]'hk
    (r.tag = 0 → rn.tag = 1 ∧ rn.a1 = 0 ∧ rn.a2 = 0) ∧
    (r.tag = 1 → rn.tag = 0 ∧ rn.a1 = 0 ∧ rn.a2 = 0) ∧
    (r.tag = 2 → rn.tag = 3 ∧ rn.a1 = r.a1 ∧ rn.a2 = r.a2) ∧
    (r.tag = 3 → rn.tag = 2 ∧ rn.a1 = r.a1 ∧ rn.a2 = r.a2) ∧
    (r.tag = 4 → rn.tag = 5 ∧ rn.a1 = r.a1 ∧ rn.a2 = r.a2) ∧
    (r.tag = 5 → rn.tag = 4 ∧ rn.a1 = r.a1 ∧ rn.a2 = r.a2) ∧
    (r.tag = 6 → rn.tag = 7 ∧ ∃ h1 : r.a1 < forms.length, ∃ h2 : r.a2 < forms.length,
      rn.a1 = forms[r.a1].neg ∧ rn.a2 = forms[r.a2].neg) ∧
    (r.tag = 7 → rn.tag = 6 ∧ ∃ h1 : r.a1 < forms.length, ∃ h2 : r.a2 < forms.length,
      rn.a1 = forms[r.a1].neg ∧ rn.a2 = forms[r.a2].neg) ∧
    (r.tag = 8 → rn.tag = 9 ∧ ∃ h1 : r.a1 < forms.length,
      rn.a1 = forms[r.a1].neg ∧ rn.a2 = 0) ∧
    (r.tag = 9 → rn.tag = 8 ∧ ∃ h1 : r.a1 < forms.length,
      rn.a1 = forms[r.a1].neg ∧ rn.a2 = 0) := by
  have hk : forms[i].neg < forms.length := (formNegOk_props hnok hi).1
  have hn := hnok i hi
  simp only [formNegOk, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk,
    Bool.and_eq_true, beq_iff_eq] at hn
  have htag := hn.2
  have hfsn := hfok forms[i].neg hk
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hk, Bool.and_eq_true,
    decide_eq_true_eq] at hfsn
  have hfs := hfok i hi
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi, Bool.and_eq_true,
    decide_eq_true_eq] at hfs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ht; rw [ht] at htag; simp only [beq_iff_eq] at htag
    have h2 := hfsn.2; rw [htag] at h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨htag, h2.1.1.1, h2.1.1.2⟩
  · intro ht; rw [ht] at htag; simp only [beq_iff_eq] at htag
    have h2 := hfsn.2; rw [htag] at h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨htag, h2.1.1.1, h2.1.1.2⟩
  · intro ht; rw [ht] at htag; simp only [Bool.and_eq_true, beq_iff_eq] at htag
    exact ⟨htag.1.1, htag.1.2, htag.2⟩
  · intro ht; rw [ht] at htag; simp only [Bool.and_eq_true, beq_iff_eq] at htag
    exact ⟨htag.1.1, htag.1.2, htag.2⟩
  · intro ht; rw [ht] at htag; simp only [Bool.and_eq_true, beq_iff_eq] at htag
    exact ⟨htag.1.1, htag.1.2, htag.2⟩
  · intro ht; rw [ht] at htag; simp only [Bool.and_eq_true, beq_iff_eq] at htag
    exact ⟨htag.1.1, htag.1.2, htag.2⟩
  · intro ht; rw [ht] at htag hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 : forms[i].a1 < forms.length := lt_trans hfs.2.1.1 hi
    have h2 : forms[i].a2 < forms.length := lt_trans hfs.2.1.2 hi
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at htag
    simp only [Bool.and_eq_true, beq_iff_eq] at htag
    exact ⟨htag.1, h1, h2, htag.2.1, htag.2.2⟩
  · intro ht; rw [ht] at htag hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 : forms[i].a1 < forms.length := lt_trans hfs.2.1.1 hi
    have h2 : forms[i].a2 < forms.length := lt_trans hfs.2.1.2 hi
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at htag
    simp only [Bool.and_eq_true, beq_iff_eq] at htag
    exact ⟨htag.1, h1, h2, htag.2.1, htag.2.2⟩
  · intro ht; rw [ht] at htag hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 : forms[i].a1 < forms.length := lt_trans hfs.2.1.1 hi
    rw [List.getElem?_eq_getElem h1] at htag
    simp only [Bool.and_eq_true, beq_iff_eq] at htag
    have h2 := hfsn.2; rw [htag.1] at h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨htag.1, h1, htag.2, h2.1.2⟩
  · intro ht; rw [ht] at htag hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 : forms[i].a1 < forms.length := lt_trans hfs.2.1.1 hi
    rw [List.getElem?_eq_getElem h1] at htag
    simp only [Bool.and_eq_true, beq_iff_eq] at htag
    have h2 := hfsn.2; rw [htag.1] at h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨htag.1, h1, htag.2, h2.1.2⟩

/-- Global bound-variable arity invariant: every form node has `bv ≤ forms.length + k`. -/
def DAGBuilder.bvBound (B : DAGBuilder) (k : ℕ) : Prop :=
  ∀ i (hi : i < B.forms.length), B.forms[i].bv ≤ B.forms.length + k

lemma DAGBuilder.bvBound_empty (k : ℕ) : DAGBuilder.bvBound {} k := by
  unfold DAGBuilder.bvBound; intro _ hi; cases hi

lemma DAGBuilder.bvBound_mono {B : DAGBuilder} {k₁ k₂ : ℕ} (h : B.bvBound k₁) (hle : k₁ ≤ k₂) :
    B.bvBound k₂ :=
  fun i hi => le_trans (h i hi) (by omega)

/-- Global rewrite-depth invariant: every rewrite witness has `depth ≤ forms.length`. -/
def DAGBuilder.depthBound (B : DAGBuilder) : Prop :=
  ∀ e (he : e < B.rws.length), B.rws[e].depth ≤ B.forms.length

lemma DAGBuilder.depthBound_empty : DAGBuilder.depthBound {} := by
  unfold DAGBuilder.depthBound; intro _ he; cases he

lemma DAGBuilder.depthBound_of_forms_le {B₁ B₂ : DAGBuilder} (hD : B₁.depthBound)
    (hr : B₂.rws = B₁.rws) (hf : B₁.forms.length ≤ B₂.forms.length) : B₂.depthBound := by
  intro e he
  have he1 : e < B₁.rws.length := by rw [← hr]; exact he
  have hget : B₂.rws[e] = B₁.rws[e] :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem he, ← List.getElem?_eq_getElem he1, hr])
  rw [hget]
  exact le_trans (hD e he1) hf

lemma getElem?_append_pair_0 {α : Type*} (xs : List α) (a b : α) :
    GetElem?.getElem? (xs ++ [a, b]) xs.length = some a := by
  simp

lemma getElem?_append_pair_1 {α : Type*} (xs : List α) (a b : α) :
    GetElem?.getElem? (xs ++ [a, b]) (xs.length + 1) = some b := by
  simp

lemma DAGBuilder.internFormPair_new_bv (B : DAGBuilder) (f fn : FormRec) {bv : ℕ}
    (hf : f.bv = bv) (hfn : fn.bv = bv) :
    ∀ i (hi : i < (B.internFormPair f fn).1.forms.length),
      B.forms.length ≤ i → (B.internFormPair f fn).1.forms[i].bv = bv := by
  intro i hi hge
  unfold DAGBuilder.internFormPair at hi ⊢
  revert hi
  cases findIdxBy _ B.forms with
  | some _ => intro hi; dsimp only at hi; omega
  | none =>
    intro hi
    dsimp only [DAGBuilder.pushFormPair] at hi ⊢
    have hi' : i < (B.forms ++ [f, fn]).length := hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hc1 : i = B.forms.length
    · have hg : GetElem.getElem (B.forms ++ [f, fn]) i hi' = f := by simp [hc1]
      rw [hg]; exact hf
    · have hc2 : i = B.forms.length + 1 := by omega
      have hg : GetElem.getElem (B.forms ++ [f, fn]) i hi' = fn := by simp [hc2]
      rw [hg]; exact hfn

/-- Canonical constructor for `⊤` (`tag = 0`) or `⊥` (`tag = 1`) at arity `bv`. -/
def DAGBuilder.internConstForm (B : DAGBuilder) (isBot : Bool) (bv : ℕ) : DAGBuilder × ℕ :=
  let n := B.forms.length
  if isBot then
    B.internFormPair ⟨1, 0, 0, bv, n + 1, 0, 0⟩ ⟨0, 0, 0, bv, n, 0, 0⟩
  else
    B.internFormPair ⟨0, 0, 0, bv, n + 1, 0, 0⟩ ⟨1, 0, 0, bv, n, 0, 0⟩

/-- Canonical constructor for an atomic relation (`tag ∈ {2, 3, 4, 5}`) at arity `bv`. -/
def DAGBuilder.internAtomForm (B : DAGBuilder) (tag t1 t2 bv : ℕ) : DAGBuilder × ℕ :=
  let n := B.forms.length
  let dtag := match tag with | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
  B.internFormPair ⟨tag, t1, t2, bv, n + 1, 0, 0⟩ ⟨dtag, t1, t2, bv, n, 0, 0⟩

/-- Canonical constructor for conjunction (`isOr = false`, `tag = 6`) or disjunction (`isOr = true`,
`tag = 7`) of existing nodes `i1, i2` of equal arity. -/
def DAGBuilder.internBinForm (B : DAGBuilder) (isOr : Bool) (i1 i2 : ℕ) : DAGBuilder × ℕ :=
  match B.forms[i1]?, B.forms[i2]? with
  | some f1, some f2 =>
    let n := B.forms.length
    let sr := max f1.sr f2.sr
    let pr := max f1.pr f2.pr
    if isOr then
      B.internFormPair ⟨7, i1, i2, f1.bv, n + 1, sr, pr⟩ ⟨6, f1.neg, f2.neg, f1.bv, n, pr, sr⟩
    else
      B.internFormPair ⟨6, i1, i2, f1.bv, n + 1, sr, pr⟩ ⟨7, f1.neg, f2.neg, f1.bv, n, pr, sr⟩
  | _, _ => (B, 0)

/-- Canonical constructor for implication `i1 🡒 i2 := ∼i1 ⋎ i2`. -/
def DAGBuilder.internImp (B : DAGBuilder) (i1 i2 : ℕ) : DAGBuilder × ℕ :=
  match B.forms[i1]? with
  | some f1 => B.internBinForm true f1.neg i2
  | none => (B, 0)

/-- Canonical constructor for quantifier `∀¹` (`isExs = false`, `tag = 8`) or `∃¹` (`isExs = true`,
`tag = 9`) over existing body node `ib` of arity `bv + 1`. -/
def DAGBuilder.internQuantForm (B : DAGBuilder) (isExs : Bool) (ib bv : ℕ) : DAGBuilder × ℕ :=
  match B.forms[ib]? with
  | some fb =>
    let n := B.forms.length
    if isExs then
      let isB := isBexBody B.terms B.forms ib
      let s := max 1 fb.sr
      let sr := if isB then 0 else s
      let pr := if isB then 0 else s + 1
      B.internFormPair ⟨9, ib, 0, bv, n + 1, sr, pr⟩ ⟨8, fb.neg, 0, bv, n, pr, sr⟩
    else
      let isB := isBallBody B.terms B.forms ib
      let p := max 1 fb.pr
      let sr := if isB then 0 else p + 1
      let pr := if isB then 0 else p
      B.internFormPair ⟨8, ib, 0, bv, n + 1, sr, pr⟩ ⟨9, fb.neg, 0, bv, n, pr, sr⟩
  | none => (B, 0)

lemma DAGBuilder.internConstForm_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (isBot : Bool) (bv : ℕ) :
    let res := B.internConstForm isBot bv
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 2 ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = bv) ∧
    ∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].tag = (if isBot then 1 else 0) ∧
      res.1.forms[res.2].a1 = 0 ∧ res.1.forms[res.2].a2 = 0 ∧
      res.1.forms[res.2].bv = bv ∧
      decodeForm res.1.terms res.1.forms res.2 bv = (if isBot then ⊥ else ⊤) := by
  cases isBot with
  | false =>
    simp only [DAGBuilder.internConstForm, Bool.false_eq_true, ↓reduceIte]
    have hs := B.internFormPair_spec hV hC
      (f := ⟨0, 0, 0, bv, B.forms.length + 1, 0, 0⟩)
      (fn := ⟨1, 0, 0, bv, B.forms.length, 0, 0⟩)
      (by simp [formStructOkRelaxed])
      (by simp [formStructOkRelaxed])
      (by simp [formNegOk])
      (by simp [formNegOk])
      (by intro _; simp [ISIGMA1_RANK_BOUND])
      (show (0 : ℕ) ≠ 1 by decide)
      (by
        intro habs j hj ⟨ht, _, _, hbv⟩
        have hnp := formNegOk_props hV.negOk hj
        have hnd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.1 ht
        exact habs B.forms[j].neg hnp.1 ⟨hnd.1, hnd.2.1, hnd.2.2, hnp.2.2.1.trans hbv⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv⟩ := hs
    dsimp only at htg ha1 ha2 hbv
    refine ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv _ _ rfl rfl, hi, htg, ha1, ha2, hbv, ?_⟩
    rw [decodeForm_some (List.getElem?_eq_getElem hi), htg]; rfl
  | true =>
    simp only [DAGBuilder.internConstForm, ↓reduceIte]
    have hs := B.internFormPair_spec hV hC
      (f := ⟨1, 0, 0, bv, B.forms.length + 1, 0, 0⟩)
      (fn := ⟨0, 0, 0, bv, B.forms.length, 0, 0⟩)
      (by simp [formStructOkRelaxed])
      (by simp [formStructOkRelaxed])
      (by simp [formNegOk])
      (by simp [formNegOk])
      (by intro _; simp [ISIGMA1_RANK_BOUND])
      (show (1 : ℕ) ≠ 0 by decide)
      (by
        intro habs j hj ⟨ht, _, _, hbv⟩
        have hnp := formNegOk_props hV.negOk hj
        have hnd := (formNegOk_dual_fields hV.formOk hV.negOk hj).1 ht
        exact habs B.forms[j].neg hnp.1 ⟨hnd.1, hnd.2.1, hnd.2.2, hnp.2.2.1.trans hbv⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv⟩ := hs
    dsimp only at htg ha1 ha2 hbv
    refine ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv _ _ rfl rfl, hi, htg, ha1, ha2, hbv, ?_⟩
    rw [decodeForm_some (List.getElem?_eq_getElem hi), htg]; rfl

lemma DAGBuilder.internAtomForm_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {tag t1 t2 bv : ℕ}
    (htag : tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5)
    (ht1 : t1 < B.terms.length) (ht2 : t2 < B.terms.length)
    (hbv1 : B.terms[t1].minBv ≤ bv) (hbv2 : B.terms[t2].minBv ≤ bv) :
    let res := B.internAtomForm tag t1 t2 bv
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 2 ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = bv) ∧
    ∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].tag = tag ∧ res.1.forms[res.2].a1 = t1 ∧
      res.1.forms[res.2].a2 = t2 ∧ res.1.forms[res.2].bv = bv := by
  rcases htag with rfl | rfl | rfl | rfl
  · dsimp only [DAGBuilder.internAtomForm]
    have hs := B.internFormPair_spec hV hC
      (f := ⟨2, t1, t2, bv, B.forms.length + 1, 0, 0⟩)
      (fn := ⟨3, t1, t2, bv, B.forms.length, 0, 0⟩)
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formNegOk])
      (by simp [formNegOk])
      (by intro _; simp [ISIGMA1_RANK_BOUND])
      (by simp)
      (by
        intro habs j hj ⟨ht, ha1, ha2, hbv⟩
        have hnp := formNegOk_props hV.negOk hj
        have hd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.2.1 ht
        exact habs B.forms[j].neg hnp.1 ⟨hd.1, hd.2.1.trans ha1, hd.2.2.trans ha2, hnp.2.2.1.trans hbv⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv⟩ := hs
    exact ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv _ _ rfl rfl, hi, htg, ha1, ha2, hbv⟩
  · dsimp only [DAGBuilder.internAtomForm]
    have hs := B.internFormPair_spec hV hC
      (f := ⟨3, t1, t2, bv, B.forms.length + 1, 0, 0⟩)
      (fn := ⟨2, t1, t2, bv, B.forms.length, 0, 0⟩)
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formNegOk])
      (by simp [formNegOk])
      (by intro _; simp [ISIGMA1_RANK_BOUND])
      (by simp)
      (by
        intro habs j hj ⟨ht, ha1, ha2, hbv⟩
        have hnp := formNegOk_props hV.negOk hj
        have hd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.1 ht
        exact habs B.forms[j].neg hnp.1 ⟨hd.1, hd.2.1.trans ha1, hd.2.2.trans ha2, hnp.2.2.1.trans hbv⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv⟩ := hs
    exact ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv _ _ rfl rfl, hi, htg, ha1, ha2, hbv⟩
  · dsimp only [DAGBuilder.internAtomForm]
    have hs := B.internFormPair_spec hV hC
      (f := ⟨4, t1, t2, bv, B.forms.length + 1, 0, 0⟩)
      (fn := ⟨5, t1, t2, bv, B.forms.length, 0, 0⟩)
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formNegOk])
      (by simp [formNegOk])
      (by intro _; simp [ISIGMA1_RANK_BOUND])
      (by simp)
      (by
        intro habs j hj ⟨ht, ha1, ha2, hbv⟩
        have hnp := formNegOk_props hV.negOk hj
        have hd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.2.2.2.1 ht
        exact habs B.forms[j].neg hnp.1 ⟨hd.1, hd.2.1.trans ha1, hd.2.2.trans ha2, hnp.2.2.1.trans hbv⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv⟩ := hs
    exact ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv _ _ rfl rfl, hi, htg, ha1, ha2, hbv⟩
  · dsimp only [DAGBuilder.internAtomForm]
    have hs := B.internFormPair_spec hV hC
      (f := ⟨5, t1, t2, bv, B.forms.length + 1, 0, 0⟩)
      (fn := ⟨4, t1, t2, bv, B.forms.length, 0, 0⟩)
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formStructOkRelaxed, ht1, ht2, hbv1, hbv2])
      (by simp [formNegOk])
      (by simp [formNegOk])
      (by intro _; simp [ISIGMA1_RANK_BOUND])
      (by simp)
      (by
        intro habs j hj ⟨ht, ha1, ha2, hbv⟩
        have hnp := formNegOk_props hV.negOk hj
        have hd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.2.2.1 ht
        exact habs B.forms[j].neg hnp.1 ⟨hd.1, hd.2.1.trans ha1, hd.2.2.trans ha2, hnp.2.2.1.trans hbv⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv⟩ := hs
    exact ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv _ _ rfl rfl, hi, htg, ha1, ha2, hbv⟩

lemma DAGBuilder.internBinForm_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (isOr : Bool) {i1 i2 : ℕ}
    (h1 : i1 < B.forms.length) (h2 : i2 < B.forms.length)
    (hbv : B.forms[i1].bv = B.forms[i2].bv) :
    let res := B.internBinForm isOr i1 i2
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 2 ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = B.forms[i1].bv) ∧
    ∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].tag = (if isOr then 7 else 6) ∧
      res.1.forms[res.2].a1 = i1 ∧ res.1.forms[res.2].a2 = i2 ∧
      res.1.forms[res.2].bv = B.forms[i1].bv ∧
      decodeForm res.1.terms res.1.forms res.2 B.forms[i1].bv =
        (if isOr then
          decodeForm B.terms B.forms i1 B.forms[i1].bv ⋎
            decodeForm B.terms B.forms i2 B.forms[i1].bv
        else
          decodeForm B.terms B.forms i1 B.forms[i1].bv ⋏
            decodeForm B.terms B.forms i2 B.forms[i1].bv) := by
  have hnp1 := formNegOk_props hV.negOk h1
  have hnp2 := formNegOk_props hV.negOk h2
  have hpref_add : ∀ a b, B.forms <+: B.forms ++ [a, b] := fun _ _ => List.prefix_append _ _
  have hrank : restrict = true →
      max B.forms[i1].sr B.forms[i2].sr ≤ ISIGMA1_RANK_BOUND ∧
      max B.forms[i1].pr B.forms[i2].pr ≤ ISIGMA1_RANK_BOUND := by
    intro hres
    have hr1 := hV.rankOk hres B.forms[i1] (List.getElem_mem h1)
    have hr2 := hV.rankOk hres B.forms[i2] (List.getElem_mem h2)
    omega
  cases isOr with
  | false =>
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Bool.false_eq_true, ↓reduceIte]
    let f : FormRec := ⟨6, i1, i2, B.forms[i1].bv, B.forms.length + 1,
      max B.forms[i1].sr B.forms[i2].sr, max B.forms[i1].pr B.forms[i2].pr⟩
    let fn : FormRec := ⟨7, B.forms[i1].neg, B.forms[i2].neg, B.forms[i1].bv, B.forms.length,
      max B.forms[i1].pr B.forms[i2].pr, max B.forms[i1].sr B.forms[i2].sr⟩
    have hs := B.internFormPair_spec hV hC (f := f) (fn := fn)
      (by
        simp only [formStructOkRelaxed, getElem?_append_pair_0, List.length_append,
          List.length_cons, List.length_nil]
        dsimp only [f]
        rw [getElem?_of_prefix (hpref_add f fn) h1, getElem?_of_prefix (hpref_add f fn) h2,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
        simp [h1, h2, hbv])
      (by
        simp only [formStructOkRelaxed, getElem?_append_pair_1, List.length_append,
          List.length_cons, List.length_nil]
        dsimp only [fn]
        rw [getElem?_of_prefix (hpref_add f fn) hnp1.1, getElem?_of_prefix (hpref_add f fn) hnp2.1,
          List.getElem?_eq_getElem hnp1.1, List.getElem?_eq_getElem hnp2.1]
        simp [Nat.lt_succ_of_lt hnp1.1, Nat.lt_succ_of_lt hnp2.1,
          hnp1.2.2.1, hnp2.2.2.1, hbv, hnp1.2.2.2.1, hnp2.2.2.2.1, hnp1.2.2.2.2, hnp2.2.2.2.2])
      (by
        simp only [formNegOk, getElem?_append_pair_0]
        dsimp only [f]
        rw [getElem?_append_pair_1, getElem?_of_prefix (hpref_add f fn) h1,
          getElem?_of_prefix (hpref_add f fn) h2, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2]
        simp [fn])
      (by
        simp only [formNegOk, getElem?_append_pair_1]
        dsimp only [fn]
        rw [getElem?_append_pair_0, getElem?_of_prefix (hpref_add f fn) hnp1.1,
          getElem?_of_prefix (hpref_add f fn) hnp2.1, List.getElem?_eq_getElem hnp1.1,
          List.getElem?_eq_getElem hnp2.1]
        simp [f, hnp1.2.1, hnp2.2.1])
      (by intro hres; obtain ⟨hsr, hpr⟩ := hrank hres; exact ⟨hsr, hpr, hpr, hsr⟩)
      (by simp [f, fn])
      (by
        intro habs j hj ⟨ht, ha1, ha2, hbvj⟩
        have hnp := formNegOk_props hV.negOk hj
        have hnd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.2.2.2.2.2.1 ht
        obtain ⟨htn, _, _, hn1, hn2⟩ := hnd
        have ha1' : B.forms[B.forms[j].a1].neg = i1 := by simp only [fn] at ha1; simp only [ha1, hnp1.2.1]
        have ha2' : B.forms[B.forms[j].a2].neg = i2 := by simp only [fn] at ha2; simp only [ha2, hnp2.2.1]
        exact habs B.forms[j].neg hnp.1 ⟨htn, hn1.trans ha1', hn2.trans ha2', hnp.2.2.1.trans hbvj⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv'⟩ := hs
    dsimp only [f] at htg ha1 ha2 hbv'
    refine ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv f fn rfl rfl, hi, htg, ha1, ha2, hbv', ?_⟩
    have hfs := hV'.formOk _ hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [htg, ha1, ha2] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
    simp only [hfs.2.1.1, hfs.2.1.2, ↓reduceDIte]
    rw [decodeForm_prefix hExt.terms hExt.forms hV.termOk hV.formOk i1 h1,
      decodeForm_prefix hExt.terms hExt.forms hV.termOk hV.formOk i2 h2]
  | true =>
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      ↓reduceIte]
    let f : FormRec := ⟨7, i1, i2, B.forms[i1].bv, B.forms.length + 1,
      max B.forms[i1].sr B.forms[i2].sr, max B.forms[i1].pr B.forms[i2].pr⟩
    let fn : FormRec := ⟨6, B.forms[i1].neg, B.forms[i2].neg, B.forms[i1].bv, B.forms.length,
      max B.forms[i1].pr B.forms[i2].pr, max B.forms[i1].sr B.forms[i2].sr⟩
    have hs := B.internFormPair_spec hV hC (f := f) (fn := fn)
      (by
        simp only [formStructOkRelaxed, getElem?_append_pair_0, List.length_append,
          List.length_cons, List.length_nil]
        dsimp only [f]
        rw [getElem?_of_prefix (hpref_add f fn) h1, getElem?_of_prefix (hpref_add f fn) h2,
          List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
        simp [h1, h2, hbv])
      (by
        simp only [formStructOkRelaxed, getElem?_append_pair_1, List.length_append,
          List.length_cons, List.length_nil]
        dsimp only [fn]
        rw [getElem?_of_prefix (hpref_add f fn) hnp1.1, getElem?_of_prefix (hpref_add f fn) hnp2.1,
          List.getElem?_eq_getElem hnp1.1, List.getElem?_eq_getElem hnp2.1]
        simp [Nat.lt_succ_of_lt hnp1.1, Nat.lt_succ_of_lt hnp2.1,
          hnp1.2.2.1, hnp2.2.2.1, hbv, hnp1.2.2.2.1, hnp2.2.2.2.1, hnp1.2.2.2.2, hnp2.2.2.2.2])
      (by
        simp only [formNegOk, getElem?_append_pair_0]
        dsimp only [f]
        rw [getElem?_append_pair_1, getElem?_of_prefix (hpref_add f fn) h1,
          getElem?_of_prefix (hpref_add f fn) h2, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2]
        simp [fn])
      (by
        simp only [formNegOk, getElem?_append_pair_1]
        dsimp only [fn]
        rw [getElem?_append_pair_0, getElem?_of_prefix (hpref_add f fn) hnp1.1,
          getElem?_of_prefix (hpref_add f fn) hnp2.1, List.getElem?_eq_getElem hnp1.1,
          List.getElem?_eq_getElem hnp2.1]
        simp [f, hnp1.2.1, hnp2.2.1])
      (by intro hres; obtain ⟨hsr, hpr⟩ := hrank hres; exact ⟨hsr, hpr, hpr, hsr⟩)
      (by simp [f, fn])
      (by
        intro habs j hj ⟨ht, ha1, ha2, hbvj⟩
        have hnp := formNegOk_props hV.negOk hj
        have hnd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.2.2.2.2.1 ht
        obtain ⟨htn, _, _, hn1, hn2⟩ := hnd
        have ha1' : B.forms[B.forms[j].a1].neg = i1 := by simp only [fn] at ha1; simp only [ha1, hnp1.2.1]
        have ha2' : B.forms[B.forms[j].a2].neg = i2 := by simp only [fn] at ha2; simp only [ha2, hnp2.2.1]
        exact habs B.forms[j].neg hnp.1 ⟨htn, hn1.trans ha1', hn2.trans ha2', hnp.2.2.1.trans hbvj⟩)
    obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hi, htg, ha1, ha2, hbv'⟩ := hs
    dsimp only [f] at htg ha1 ha2 hbv'
    refine ⟨hExt, hV', hC', ht, hr, hst, hp, hlen,
      B.internFormPair_new_bv f fn rfl rfl, hi, htg, ha1, ha2, hbv', ?_⟩
    have hfs := hV'.formOk _ hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [htg, ha1, ha2] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
    simp only [hfs.2.1.1, hfs.2.1.2, ↓reduceDIte]
    rw [decodeForm_prefix hExt.terms hExt.forms hV.termOk hV.formOk i1 h1,
      decodeForm_prefix hExt.terms hExt.forms hV.termOk hV.formOk i2 h2]

lemma DAGBuilder.internImp_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {i1 i2 : ℕ}
    (h1 : i1 < B.forms.length) (h2 : i2 < B.forms.length)
    (hbv : B.forms[i1].bv = B.forms[i2].bv) :
    let res := B.internImp i1 i2
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 2 ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = B.forms[i1].bv) ∧
    ∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].bv = B.forms[i1].bv ∧
      unwrapImp res.1.forms res.2 = some (i1, i2) ∧
      decodeForm res.1.terms res.1.forms res.2 B.forms[i1].bv =
        (decodeForm B.terms B.forms i1 B.forms[i1].bv 🡒
          decodeForm B.terms B.forms i2 B.forms[i1].bv) := by
  have hnp1 := formNegOk_props hV.negOk h1
  dsimp only [DAGBuilder.internImp]
  rw [List.getElem?_eq_getElem h1]
  have hs := B.internBinForm_spec hV hC true hnp1.1 h2 (hnp1.2.2.1.trans hbv)
  obtain ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hnbv, hi, htg, ha1, ha2, hbv', hdec⟩ := hs
  rw [hnp1.2.2.1] at hnbv hbv' hdec
  refine ⟨hExt, hV', hC', ht, hr, hst, hp, hlen, hnbv, hi, hbv', ?_, ?_⟩
  · simp only [unwrapImp, List.getElem?_eq_getElem hi, htg, ha1, ha2,
      beq_self_eq_true, ↓reduceIte]
    rw [getElem?_of_prefix hExt.forms hnp1.1, List.getElem?_eq_getElem hnp1.1]
    simp [hnp1.2.1]
  · rw [hdec, decodeForm_neg_eq hV.formOk hV.negOk i1 h1]
    rfl

lemma DAGBuilder.internQuantForm_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (isExs : Bool) {ib bv : ℕ}
    (hb : ib < B.forms.length) (hbv : B.forms[ib].bv = bv + 1)
    (hr : restrict = true →
      bpRank (if isExs then ∃¹ (decodeForm B.terms B.forms ib (bv + 1))
              else ∀¹ (decodeForm B.terms B.forms ib (bv + 1))) ≤ ISIGMA1_RANK_BOUND) :
    let res := B.internQuantForm isExs ib bv
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 2 ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = bv) ∧
    ∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].tag = (if isExs then 9 else 8) ∧
      res.1.forms[res.2].a1 = ib ∧ res.1.forms[res.2].a2 = 0 ∧
      res.1.forms[res.2].bv = bv ∧
      decodeForm res.1.terms res.1.forms res.2 bv =
        (if isExs then ∃¹ (decodeForm B.terms B.forms ib (bv + 1))
         else ∀¹ (decodeForm B.terms B.forms ib (bv + 1))) := by
  have hnpb := formNegOk_props hV.negOk hb
  have hpref_add : ∀ a b, B.forms <+: B.forms ++ [a, b] := fun _ _ => List.prefix_append _ _
  cases isExs with
  | false =>
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb,
      Bool.false_eq_true, ↓reduceIte] at hr ⊢
    let isB := isBallBody B.terms B.forms ib
    let p := max 1 B.forms[ib].pr
    let sr := if isB then 0 else p + 1
    let pr := if isB then 0 else p
    let f : FormRec := ⟨8, ib, 0, bv, B.forms.length + 1, sr, pr⟩
    let fn : FormRec := ⟨9, B.forms[ib].neg, 0, bv, B.forms.length, pr, sr⟩
    have hf1 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) B.forms.length = true := by
      simp only [formStructOkRelaxed, getElem?_append_pair_0, List.length_append,
        List.length_cons, List.length_nil]
      dsimp only [f]
      rw [getElem?_of_prefix (hpref_add f fn) hb, List.getElem?_eq_getElem hb,
        isBallBody_prefix (List.prefix_refl _) (hpref_add f fn) hV.formOk hb]
      simp only [isB, p, sr, pr, hbv, hb, beq_self_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨by omega, ⟨trivial, trivial⟩, trivial, ?_⟩
      split_ifs <;> simp
    have hf2 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) (B.forms.length + 1) = true := by
      simp only [formStructOkRelaxed, getElem?_append_pair_1, List.length_append,
        List.length_cons, List.length_nil]
      dsimp only [fn]
      rw [getElem?_of_prefix (hpref_add f fn) hnpb.1, List.getElem?_eq_getElem hnpb.1,
        isBexBody_prefix (List.prefix_refl _) (hpref_add f fn) hV.formOk hnpb.1,
        ← isBallBody_eq_isBexBody_neg hV.formOk hV.negOk hb]
      simp only [isB, p, sr, pr, hnpb.2.2.1, hnpb.2.2.2.1, hbv, Nat.lt_succ_of_lt hnpb.1,
        beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ⟨trivial, trivial⟩, trivial, ?_⟩
      split_ifs <;> simp
    have hfok_all : ∀ k < (B.forms ++ [f, fn]).length,
        formStructOkRelaxed B.terms (B.forms ++ [f, fn]) k = true := by
      intro k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases hlt : k < B.forms.length
      · exact formStructOkRelaxed_prefix (List.prefix_refl _) (hpref_add f fn) hV.formOk hlt
      · by_cases hk1 : k = B.forms.length
        · subst hk1; exact hf1
        · have hk2 : k = B.forms.length + 1 := by omega
          subst hk2; exact hf2
    have hranks : (f.sr, f.pr) = bpRanks (∀¹ (decodeForm B.terms B.forms ib (bv + 1))) := by
      have hlenf : B.forms.length < (B.forms ++ [f, fn]).length := by simp
      have heq := formRec_ranks_eq_bpRanks hV.termOk hfok_all B.forms.length hlenf
      have hget : GetElem.getElem (B.forms ++ [f, fn]) B.forms.length hlenf = f := by simp
      rw [hget] at heq
      rw [heq]
      congr 1
      rw [decodeForm_some (getElem?_append_pair_0 B.forms f fn)]
      dsimp only [f]
      simp only [hb, ↓reduceDIte]
      rw [decodeForm_prefix (List.prefix_refl _) (hpref_add f fn) hV.termOk hV.formOk ib hb]
    have hs := B.internFormPair_spec hV hC (f := f) (fn := fn) hf1 hf2
      (by
        simp only [formNegOk, getElem?_append_pair_0]
        dsimp only [f]
        rw [getElem?_append_pair_1, getElem?_of_prefix (hpref_add f fn) hb,
          List.getElem?_eq_getElem hb]
        simp [fn])
      (by
        simp only [formNegOk, getElem?_append_pair_1]
        dsimp only [fn]
        rw [getElem?_append_pair_0, getElem?_of_prefix (hpref_add f fn) hnpb.1,
          List.getElem?_eq_getElem hnpb.1]
        simp [f, hnpb.2.1])
      (by
        intro hres
        have hbp := hr hres
        simp only [bpRank, sigRank, piRank] at hbp
        have hs_eq : f.sr = (bpRanks (∀¹ (decodeForm B.terms B.forms ib (bv + 1)))).1 :=
          congrArg Prod.fst hranks
        have hp_eq : f.pr = (bpRanks (∀¹ (decodeForm B.terms B.forms ib (bv + 1)))).2 :=
          congrArg Prod.snd hranks
        dsimp only [f, fn] at hs_eq hp_eq ⊢
        omega)
      (by simp [f, fn])
      (by
        intro habs j hj ⟨ht, ha1, _, hbvj⟩
        have hnp := formNegOk_props hV.negOk hj
        have hnd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.2.2.2.2.2.2.2 ht
        obtain ⟨htn, _, hn1, hn2⟩ := hnd
        have ha1' : B.forms[B.forms[j].a1].neg = ib := by simp only [fn] at ha1; simp only [ha1, hnpb.2.1]
        exact habs B.forms[j].neg hnp.1 ⟨htn, hn1.trans ha1', hn2, hnp.2.2.1.trans hbvj⟩)
    obtain ⟨hExt, hV', hC', ht, hr', hst, hp, hlen, hi, htg, ha1, ha2, hbv'⟩ := hs
    dsimp only [f] at htg ha1 ha2 hbv'
    refine ⟨hExt, hV', hC', ht, hr', hst, hp, hlen,
      B.internFormPair_new_bv f fn rfl rfl, hi, htg, ha1, ha2, hbv', ?_⟩
    have hfs := hV'.formOk _ hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [htg, ha1] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1]
    simp only [hfs.2.1.1, ↓reduceDIte]
    rw [decodeForm_prefix hExt.terms hExt.forms hV.termOk hV.formOk ib hb]
  | true =>
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb, ↓reduceIte] at hr ⊢
    let isB := isBexBody B.terms B.forms ib
    let s := max 1 B.forms[ib].sr
    let sr := if isB then 0 else s
    let pr := if isB then 0 else s + 1
    let f : FormRec := ⟨9, ib, 0, bv, B.forms.length + 1, sr, pr⟩
    let fn : FormRec := ⟨8, B.forms[ib].neg, 0, bv, B.forms.length, pr, sr⟩
    have hf1 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) B.forms.length = true := by
      simp only [formStructOkRelaxed, getElem?_append_pair_0, List.length_append,
        List.length_cons, List.length_nil]
      dsimp only [f]
      rw [getElem?_of_prefix (hpref_add f fn) hb, List.getElem?_eq_getElem hb,
        isBexBody_prefix (List.prefix_refl _) (hpref_add f fn) hV.formOk hb]
      simp only [isB, s, sr, pr, hbv, hb, beq_self_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨by omega, ⟨trivial, trivial⟩, trivial, ?_⟩
      split_ifs <;> simp
    have hf2 : formStructOkRelaxed B.terms (B.forms ++ [f, fn]) (B.forms.length + 1) = true := by
      simp only [formStructOkRelaxed, getElem?_append_pair_1, List.length_append,
        List.length_cons, List.length_nil]
      dsimp only [fn]
      rw [getElem?_of_prefix (hpref_add f fn) hnpb.1, List.getElem?_eq_getElem hnpb.1,
        isBallBody_prefix (List.prefix_refl _) (hpref_add f fn) hV.formOk hnpb.1,
        isBallBody_eq_isBexBody_neg hV.formOk hV.negOk hnpb.1, hnpb.2.1]
      simp only [isB, s, sr, pr, hnpb.2.2.1, hnpb.2.2.2.2, hbv, Nat.lt_succ_of_lt hnpb.1,
        beq_self_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ⟨trivial, trivial⟩, trivial, ?_⟩
      split_ifs <;> simp
    have hfok_all : ∀ k < (B.forms ++ [f, fn]).length,
        formStructOkRelaxed B.terms (B.forms ++ [f, fn]) k = true := by
      intro k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases hlt : k < B.forms.length
      · exact formStructOkRelaxed_prefix (List.prefix_refl _) (hpref_add f fn) hV.formOk hlt
      · by_cases hk1 : k = B.forms.length
        · subst hk1; exact hf1
        · have hk2 : k = B.forms.length + 1 := by omega
          subst hk2; exact hf2
    have hranks : (f.sr, f.pr) = bpRanks (∃¹ (decodeForm B.terms B.forms ib (bv + 1))) := by
      have hlenf : B.forms.length < (B.forms ++ [f, fn]).length := by simp
      have heq := formRec_ranks_eq_bpRanks hV.termOk hfok_all B.forms.length hlenf
      have hget : GetElem.getElem (B.forms ++ [f, fn]) B.forms.length hlenf = f := by simp
      rw [hget] at heq
      rw [heq]
      congr 1
      rw [decodeForm_some (getElem?_append_pair_0 B.forms f fn)]
      dsimp only [f]
      simp only [hb, ↓reduceDIte]
      rw [decodeForm_prefix (List.prefix_refl _) (hpref_add f fn) hV.termOk hV.formOk ib hb]
    have hs := B.internFormPair_spec hV hC (f := f) (fn := fn) hf1 hf2
      (by
        simp only [formNegOk, getElem?_append_pair_0]
        dsimp only [f]
        rw [getElem?_append_pair_1, getElem?_of_prefix (hpref_add f fn) hb,
          List.getElem?_eq_getElem hb]
        simp [fn])
      (by
        simp only [formNegOk, getElem?_append_pair_1]
        dsimp only [fn]
        rw [getElem?_append_pair_0, getElem?_of_prefix (hpref_add f fn) hnpb.1,
          List.getElem?_eq_getElem hnpb.1]
        simp [f, hnpb.2.1])
      (by
        intro hres
        have hbp := hr hres
        simp only [bpRank, sigRank, piRank] at hbp
        have hs_eq : f.sr = (bpRanks (∃¹ (decodeForm B.terms B.forms ib (bv + 1)))).1 :=
          congrArg Prod.fst hranks
        have hp_eq : f.pr = (bpRanks (∃¹ (decodeForm B.terms B.forms ib (bv + 1)))).2 :=
          congrArg Prod.snd hranks
        dsimp only [f, fn] at hs_eq hp_eq ⊢
        omega)
      (by simp [f, fn])
      (by
        intro habs j hj ⟨ht, ha1, _, hbvj⟩
        have hnp := formNegOk_props hV.negOk hj
        have hnd := (formNegOk_dual_fields hV.formOk hV.negOk hj).2.2.2.2.2.2.2.2.1 ht
        obtain ⟨htn, _, hn1, hn2⟩ := hnd
        have ha1' : B.forms[B.forms[j].a1].neg = ib := by simp only [fn] at ha1; simp only [ha1, hnpb.2.1]
        exact habs B.forms[j].neg hnp.1 ⟨htn, hn1.trans ha1', hn2, hnp.2.2.1.trans hbvj⟩)
    obtain ⟨hExt, hV', hC', ht, hr', hst, hp, hlen, hi, htg, ha1, ha2, hbv'⟩ := hs
    dsimp only [f] at htg ha1 ha2 hbv'
    refine ⟨hExt, hV', hC', ht, hr', hst, hp, hlen,
      B.internFormPair_new_bv f fn rfl rfl, hi, htg, ha1, ha2, hbv', ?_⟩
    have hfs := hV'.formOk _ hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [htg, ha1] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1]
    simp only [hfs.2.1.1, ↓reduceDIte]
    rw [decodeForm_prefix hExt.terms hExt.forms hV.termOk hV.formOk ib hb]

/-! #### Recursive Canonical Term and Formula Interning (`internTerm`, `internForm`) -/

/-- Recursively intern any `ℒₒᵣ` semiterm (with bound and free variables). -/
def DAGBuilder.internTerm {bv : ℕ} (B : DAGBuilder) : Semiterm ℒₒᵣ ℕ bv → DAGBuilder × ℕ
  | #x => B.internTermRec ⟨2, x.val, 0, x.val + 1, if x.val == 0 then 0 else 1⟩
  | &m => B.internTermRec ⟨3, m, 0, 0, 1⟩
  | .func (arity := 0) .zero _ => B.internTermRec ⟨0, 0, 0, 0, 1⟩
  | .func (arity := 0) .one _ => B.internTermRec ⟨1, 0, 0, 0, 1⟩
  | .func (arity := 2) .add v =>
    let (B1, i1) := B.internTerm (v 0)
    let (B2, i2) := B1.internTerm (v 1)
    match B2.terms[i1]?, B2.terms[i2]? with
    | some t1, some t2 =>
      B2.internTermRec ⟨4, i1, i2, max t1.minBv t2.minBv, min t1.pos t2.pos⟩
    | _, _ => (B2, 0)
  | .func (arity := 2) .mul v =>
    let (B1, i1) := B.internTerm (v 0)
    let (B2, i2) := B1.internTerm (v 1)
    match B2.terms[i1]?, B2.terms[i2]? with
    | some t1, some t2 =>
      B2.internTermRec ⟨5, i1, i2, max t1.minBv t2.minBv, min t1.pos t2.pos⟩
    | _, _ => (B2, 0)

lemma DAGBuilder.internTerm_spec {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (t : Semiterm ℒₒᵣ ℕ bv) :
    let res := B.internTerm t
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.forms = B.forms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    ∃ hi : res.2 < res.1.terms.length,
      res.1.terms[res.2].minBv ≤ bv ∧ decodeTerm res.1.terms bv res.2 = t := by
  induction t generalizing B with
  | bvar x =>
    dsimp only [DAGBuilder.internTerm]
    let r : TermRec := ⟨2, x.val, 0, x.val + 1, if x.val == 0 then 0 else 1⟩
    have hrec : termRecOk (B.terms ++ [r]) B.terms.length = true := by
      simp only [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, r, beq_self_eq_true, Bool.and_self]
    have hs := B.internTermRec_spec hV hC hrec
    have hfields : (B.internTermRec r).1.forms = B.forms ∧
        (B.internTermRec r).1.rws = B.rws ∧
        (B.internTermRec r).1.steps = B.steps ∧
        (B.internTermRec r).1.parse = B.parse := by
      unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
    obtain ⟨hExt, hV', hC', hi, htg, ha1, _⟩ := hs
    dsimp only [r] at htg ha1
    have htok := hV'.termOk _ hi
    rw [termRecOk, List.getElem?_eq_getElem hi] at htok
    dsimp only at htok
    rw [htg, ha1] at htok
    simp only [Bool.and_eq_true, beq_iff_eq] at htok
    refine ⟨hExt, hV', hC', hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2, hi, ?_, ?_⟩
    · rw [htok.1.2]; exact x.isLt
    · rw [decodeTerm_some (List.getElem?_eq_getElem hi), htg, ha1]
      simp [x.isLt]
  | fvar m =>
    dsimp only [DAGBuilder.internTerm]
    have hrec : termRecOk (B.terms ++ [⟨3, m, 0, 0, 1⟩]) B.terms.length = true := by
      simp [termRecOk]
    have hs := B.internTermRec_spec hV hC hrec
    have hfields : (B.internTermRec ⟨3, m, 0, 0, 1⟩).1.forms = B.forms ∧
        (B.internTermRec ⟨3, m, 0, 0, 1⟩).1.rws = B.rws ∧
        (B.internTermRec ⟨3, m, 0, 0, 1⟩).1.steps = B.steps ∧
        (B.internTermRec ⟨3, m, 0, 0, 1⟩).1.parse = B.parse := by
      unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
    obtain ⟨hExt, hV', hC', hi, htg, ha1, _⟩ := hs
    dsimp only at htg ha1
    have htok := hV'.termOk _ hi
    rw [termRecOk, List.getElem?_eq_getElem hi] at htok
    dsimp only at htok
    rw [htg] at htok
    simp only [Bool.and_eq_true, beq_iff_eq] at htok
    refine ⟨hExt, hV', hC', hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2, hi, by omega, ?_⟩
    rw [decodeTerm_some (List.getElem?_eq_getElem hi), htg, ha1]
    simp only
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      dsimp only [DAGBuilder.internTerm]
      have hs := B.internTermRec_spec hV hC (r := ⟨0, 0, 0, 0, 1⟩) (by simp [termRecOk])
      have hfields : (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.forms = B.forms ∧
          (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.rws = B.rws ∧
          (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.steps = B.steps ∧
          (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.parse = B.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt, hV', hC', hi, htg, _, _⟩ := hs
      dsimp only at htg
      have htok := hV'.termOk _ hi
      rw [termRecOk, List.getElem?_eq_getElem hi] at htok
      dsimp only at htok
      rw [htg] at htok
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      refine ⟨hExt, hV', hC', hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2, hi, by omega, ?_⟩
      rw [decodeTerm_some (List.getElem?_eq_getElem hi), htg]
      simp only
      congr 1; funext j; exact Fin.elim0 j
    | 0, .one =>
      dsimp only [DAGBuilder.internTerm]
      have hs := B.internTermRec_spec hV hC (r := ⟨1, 0, 0, 0, 1⟩) (by simp [termRecOk])
      have hfields : (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.forms = B.forms ∧
          (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.rws = B.rws ∧
          (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.steps = B.steps ∧
          (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.parse = B.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt, hV', hC', hi, htg, _, _⟩ := hs
      dsimp only at htg
      have htok := hV'.termOk _ hi
      rw [termRecOk, List.getElem?_eq_getElem hi] at htok
      dsimp only at htok
      rw [htg] at htok
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      refine ⟨hExt, hV', hC', hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2, hi, by omega, ?_⟩
      rw [decodeTerm_some (List.getElem?_eq_getElem hi), htg]
      simp only
      congr 1; funext j; exact Fin.elim0 j
    | 2, .add =>
      dsimp only [DAGBuilder.internTerm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, hi1, hbv1, hdec1⟩ := ih 0 hV hC
      set B1 := (B.internTerm (v 0)).1
      set i1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, hi2, hbv2, hdec2⟩ := ih 1 hV1 hC1
      set B2 := (B1.internTerm (v 1)).1
      set i2 := (B1.internTerm (v 1)).2
      have hi1' : i1 < B2.terms.length := lt_of_lt_of_le hi1 hExt2.terms.length_le
      rw [List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
      dsimp only
      let r : TermRec := ⟨4, i1, i2, max B2.terms[i1].minBv B2.terms[i2].minBv,
        min B2.terms[i1].pos B2.terms[i2].pos⟩
      have hrec : termRecOk (B2.terms ++ [r]) B2.terms.length = true := by
        simp only [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero]
        dsimp only [r]
        rw [getElem?_of_prefix (List.prefix_append _ _) hi1',
          getElem?_of_prefix (List.prefix_append _ _) hi2,
          List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
        simp [hi1', hi2]
      have hs := B2.internTermRec_spec hV2 hC2 hrec
      have hfields : (B2.internTermRec r).1.forms = B2.forms ∧
          (B2.internTermRec r).1.rws = B2.rws ∧
          (B2.internTermRec r).1.steps = B2.steps ∧
          (B2.internTermRec r).1.parse = B2.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt3, hV3, hC3, hi3, htg, ha1, ha2⟩ := hs
      dsimp only [r] at htg ha1 ha2
      have htok := hV3.termOk _ hi3
      rw [termRecOk, List.getElem?_eq_getElem hi3] at htok
      dsimp only at htok
      rw [htg, ha1, ha2] at htok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have hlt1 := htok.1.1; have hlt2 := htok.1.2
      have ht_rest := htok.2
      rw [getElem?_of_prefix hExt3.terms hi1', getElem?_of_prefix hExt3.terms hi2,
        List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2] at ht_rest
      simp only [Bool.and_eq_true, beq_iff_eq] at ht_rest
      have hbv1' : B2.terms[i1].minBv ≤ bv := by
        rw [getElem_of_prefix hExt2.terms hi1]; exact hbv1
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hfields.1.trans (hf2.trans hf1), hfields.2.1.trans (hr2.trans hr1),
        hfields.2.2.1.trans (hs2.trans hs1), hfields.2.2.2.trans (hp2.trans hp1),
        hi3, by rw [ht_rest.1]; exact Nat.max_le.mpr ⟨hbv1', hbv2⟩, ?_⟩
      rw [decodeTerm_some (List.getElem?_eq_getElem hi3), htg, ha1, ha2]
      simp only [hlt1, hlt2, ↓reduceDIte]
      have hd1 := decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv i1 hi1
      have hd2 := decodeTerm_prefix hExt3.terms hV2.termOk bv i2 hi2
      rw [hd1, hd2, hdec1, hdec2]
      congr 1; funext j; fin_cases j <;> rfl
    | 2, .mul =>
      dsimp only [DAGBuilder.internTerm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, hi1, hbv1, hdec1⟩ := ih 0 hV hC
      set B1 := (B.internTerm (v 0)).1
      set i1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, hi2, hbv2, hdec2⟩ := ih 1 hV1 hC1
      set B2 := (B1.internTerm (v 1)).1
      set i2 := (B1.internTerm (v 1)).2
      have hi1' : i1 < B2.terms.length := lt_of_lt_of_le hi1 hExt2.terms.length_le
      rw [List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
      dsimp only
      let r : TermRec := ⟨5, i1, i2, max B2.terms[i1].minBv B2.terms[i2].minBv,
        min B2.terms[i1].pos B2.terms[i2].pos⟩
      have hrec : termRecOk (B2.terms ++ [r]) B2.terms.length = true := by
        simp only [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero]
        dsimp only [r]
        rw [getElem?_of_prefix (List.prefix_append _ _) hi1',
          getElem?_of_prefix (List.prefix_append _ _) hi2,
          List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
        simp [hi1', hi2]
      have hs := B2.internTermRec_spec hV2 hC2 hrec
      have hfields : (B2.internTermRec r).1.forms = B2.forms ∧
          (B2.internTermRec r).1.rws = B2.rws ∧
          (B2.internTermRec r).1.steps = B2.steps ∧
          (B2.internTermRec r).1.parse = B2.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt3, hV3, hC3, hi3, htg, ha1, ha2⟩ := hs
      dsimp only [r] at htg ha1 ha2
      have htok := hV3.termOk _ hi3
      rw [termRecOk, List.getElem?_eq_getElem hi3] at htok
      dsimp only at htok
      rw [htg, ha1, ha2] at htok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have hlt1 := htok.1.1; have hlt2 := htok.1.2
      have ht_rest := htok.2
      rw [getElem?_of_prefix hExt3.terms hi1', getElem?_of_prefix hExt3.terms hi2,
        List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2] at ht_rest
      simp only [Bool.and_eq_true, beq_iff_eq] at ht_rest
      have hbv1' : B2.terms[i1].minBv ≤ bv := by
        rw [getElem_of_prefix hExt2.terms hi1]; exact hbv1
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hfields.1.trans (hf2.trans hf1), hfields.2.1.trans (hr2.trans hr1),
        hfields.2.2.1.trans (hs2.trans hs1), hfields.2.2.2.trans (hp2.trans hp1),
        hi3, by rw [ht_rest.1]; exact Nat.max_le.mpr ⟨hbv1', hbv2⟩, ?_⟩
      rw [decodeTerm_some (List.getElem?_eq_getElem hi3), htg, ha1, ha2]
      simp only [hlt1, hlt2, ↓reduceDIte]
      have hd1 := decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv i1 hi1
      have hd2 := decodeTerm_prefix hExt3.terms hV2.termOk bv i2 hi2
      rw [hd1, hd2, hdec1, hdec2]
      congr 1; funext j; fin_cases j <;> rfl

/-- If `t` already exists in `B.terms`, `internTerm` leaves `B` unchanged and returns its index. -/
lemma DAGBuilder.internTerm_of_exists {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {t : Semiterm ℒₒᵣ ℕ bv}
    {i : ℕ} (hi : i < B.terms.length) (hbv : B.terms[i].minBv ≤ bv)
    (hdec : decodeTerm B.terms bv i = t) :
    B.internTerm t = (B, i) := by
  induction t generalizing i with
  | bvar x =>
    have hspec := B.internTerm_spec hV hC (#x : Semiterm ℒₒᵣ ℕ bv)
    obtain ⟨hExt, hV', hC', _, _, _, _, hi', hbv', hdec'⟩ := hspec
    have hi_ext : i < (B.internTerm #x).1.terms.length := lt_of_lt_of_le hi hExt.terms.length_le
    have hbv_ext : (B.internTerm #x).1.terms[i].minBv ≤ bv := by
      rw [getElem_of_prefix hExt.terms hi]; exact hbv
    have hdec_ext : decodeTerm (B.internTerm #x).1.terms bv i = #x := by
      rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec
    have heq_idx : (B.internTerm #x).2 = i :=
      DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)
    have htag_eq : B.terms[i].tag = 2 ∧ B.terms[i].a1 = x.val ∧ B.terms[i].a2 = 0 := by
      have htok := hV.termOk i hi
      simp only [termRecOk, List.getElem?_eq_getElem hi] at htok
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)] at hdec
      rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
      · cases hdec
      · cases hdec
      · simp only [Bool.and_eq_true, beq_iff_eq] at htok
        have hlt : B.terms[i].a1 < bv := by omega
        simp only [hlt, ↓reduceDIte, Semiterm.bvar.injEq, Fin.ext_iff] at hdec
        exact ⟨rfl, hdec, htok.1.1⟩
      · cases hdec
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
        simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
        simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
      · cases htok
    have hB : (B.internTerm #x).1 = B :=
      B.internTermRec_of_exists _ ⟨i, hi, htag_eq.1, htag_eq.2.1, htag_eq.2.2⟩
    exact Prod.ext hB heq_idx
  | fvar m =>
    have hspec := B.internTerm_spec hV hC (&m : Semiterm ℒₒᵣ ℕ bv)
    obtain ⟨hExt, hV', hC', _, _, _, _, hi', hbv', hdec'⟩ := hspec
    have hi_ext : i < (B.internTerm &m).1.terms.length := lt_of_lt_of_le hi hExt.terms.length_le
    have hbv_ext : (B.internTerm &m).1.terms[i].minBv ≤ bv := by
      rw [getElem_of_prefix hExt.terms hi]; exact hbv
    have hdec_ext : decodeTerm (B.internTerm (&m : Semiterm ℒₒᵣ ℕ bv)).1.terms bv i = &m := by
      rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec
    have heq_idx : (B.internTerm &m).2 = i :=
      DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)
    have htag_eq : B.terms[i].tag = 3 ∧ B.terms[i].a1 = m ∧ B.terms[i].a2 = 0 := by
      have htok := hV.termOk i hi
      simp only [termRecOk, List.getElem?_eq_getElem hi] at htok
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)] at hdec
      rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
      · cases hdec
      · cases hdec
      · simp only [Bool.and_eq_true, beq_iff_eq] at htok
        have hlt : B.terms[i].a1 < bv := by omega
        simp only [hlt, ↓reduceDIte] at hdec; cases hdec
      · simp only [Bool.and_eq_true, beq_iff_eq] at htok
        simp only [Semiterm.fvar.injEq] at hdec
        exact ⟨rfl, hdec, htok.1.1⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
        simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
        simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
      · cases htok
    have hB : (B.internTerm (&m : Semiterm ℒₒᵣ ℕ bv)).1 = B :=
      B.internTermRec_of_exists _ ⟨i, hi, htag_eq.1, htag_eq.2.1, htag_eq.2.2⟩
    exact Prod.ext hB heq_idx
  | @func ar f v ih =>
    have htok := hV.termOk i hi
    simp only [termRecOk, List.getElem?_eq_getElem hi] at htok
    have hdec_raw := hdec
    rw [decodeTerm_some (List.getElem?_eq_getElem hi)] at hdec
    match ar, f with
    | 0, .zero =>
      have htag_eq : B.terms[i].tag = 0 ∧ B.terms[i].a1 = 0 ∧ B.terms[i].a2 = 0 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        · simp only [Bool.and_eq_true, beq_iff_eq] at htok; exact ⟨rfl, htok.1.1.1, htok.1.1.2⟩
        · cases hdec
        · simp only [Bool.and_eq_true, beq_iff_eq] at htok
          have hlt : B.terms[i].a1 < bv := by omega
          simp only [hlt, ↓reduceDIte] at hdec; cases hdec
        · cases hdec
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
          simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
          simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
        · cases htok
      have hB : (B.internTerm (.func Language.Zero.zero v)).1 = B :=
        B.internTermRec_of_exists _ ⟨i, hi, htag_eq.1, htag_eq.2.1, htag_eq.2.2⟩
      have hspec := B.internTerm_spec hV hC (.func Language.Zero.zero v)
      obtain ⟨hExt, hV', hC', _, _, _, _, hi', hbv', hdec'⟩ := hspec
      have hi_ext : i < (B.internTerm (.func Language.Zero.zero v)).1.terms.length :=
        lt_of_lt_of_le hi hExt.terms.length_le
      have hbv_ext : (B.internTerm (.func Language.Zero.zero v)).1.terms[i].minBv ≤ bv := by
        rw [getElem_of_prefix hExt.terms hi]; exact hbv
      have hdec_ext : decodeTerm (B.internTerm (.func Language.Zero.zero v)).1.terms bv i =
          .func Language.Zero.zero v := by
        rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec_raw
      have heq_idx : (B.internTerm (.func Language.Zero.zero v)).2 = i :=
        DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)
      exact Prod.ext hB heq_idx
    | 0, .one =>
      have htag_eq : B.terms[i].tag = 1 ∧ B.terms[i].a1 = 0 ∧ B.terms[i].a2 = 0 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        · cases hdec
        · simp only [Bool.and_eq_true, beq_iff_eq] at htok; exact ⟨rfl, htok.1.1.1, htok.1.1.2⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at htok
          have hlt : B.terms[i].a1 < bv := by omega
          simp only [hlt, ↓reduceDIte] at hdec; cases hdec
        · cases hdec
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
          simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
          simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
        · cases htok
      have hB : (B.internTerm (.func Language.One.one v)).1 = B :=
        B.internTermRec_of_exists _ ⟨i, hi, htag_eq.1, htag_eq.2.1, htag_eq.2.2⟩
      have hspec := B.internTerm_spec hV hC (.func Language.One.one v)
      obtain ⟨hExt, hV', hC', _, _, _, _, hi', hbv', hdec'⟩ := hspec
      have hi_ext : i < (B.internTerm (.func Language.One.one v)).1.terms.length :=
        lt_of_lt_of_le hi hExt.terms.length_le
      have hbv_ext : (B.internTerm (.func Language.One.one v)).1.terms[i].minBv ≤ bv := by
        rw [getElem_of_prefix hExt.terms hi]; exact hbv
      have hdec_ext : decodeTerm (B.internTerm (.func Language.One.one v)).1.terms bv i =
          .func Language.One.one v := by
        rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec_raw
      have heq_idx : (B.internTerm (.func Language.One.one v)).2 = i :=
        DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)
      exact Prod.ext hB heq_idx
    | 2, .add =>
      have htag4 : B.terms[i].tag = 4 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        · cases hdec
        · cases hdec
        · simp only [Bool.and_eq_true, beq_iff_eq] at htok
          have hlt : B.terms[i].a1 < bv := by omega
          simp only [hlt, ↓reduceDIte] at hdec; cases hdec
        · cases hdec
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
          simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
        · cases htok
      rw [htag4] at htok hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have ha1 : B.terms[i].a1 < B.terms.length := lt_trans htok.1.1 hi
      have ha2 : B.terms[i].a2 < B.terms.length := lt_trans htok.1.2 hi
      have htok2 := htok.2
      rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2] at htok2
      simp only [Bool.and_eq_true, beq_iff_eq] at htok2
      simp only [htok.1.1, htok.1.2, ↓reduceDIte, Semiterm.func.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.terms[i].a1 = v 0 := by
        simpa using congrFun hdec.2 0
      have hd1 : decodeTerm B.terms bv B.terms[i].a2 = v 1 := by
        simpa using congrFun hdec.2 1
      have hih0 := ih 0 ha1 (by omega) hd0
      have hih1 := ih 1 ha2 (by omega) hd1
      dsimp only [DAGBuilder.internTerm]
      rw [hih0, hih1, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
      dsimp only
      let r : TermRec := ⟨4, B.terms[i].a1, B.terms[i].a2,
        max B.terms[B.terms[i].a1].minBv B.terms[B.terms[i].a2].minBv,
        min B.terms[B.terms[i].a1].pos B.terms[B.terms[i].a2].pos⟩
      have hB := B.internTermRec_of_exists r ⟨i, hi, htag4, rfl, rfl⟩
      have hspec := B.internTermRec_spec hV hC (r := r)
        (by
          simp only [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero]
          dsimp only [r]
          rw [getElem?_of_prefix (List.prefix_append _ _) ha1,
            getElem?_of_prefix (List.prefix_append _ _) ha2,
            List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
          simp [ha1, ha2])
      obtain ⟨_, _, _, hi', ht', h1', h2'⟩ := hspec
      set k := (B.internTermRec r).2
      have hi'' : k < B.terms.length := by rw [← hB]; exact hi'
      have hgetk : (B.internTermRec r).1.terms[k] = B.terms[k] := by
        have := congrArg (fun X : DAGBuilder => X.terms[k]?) hB
        rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi''] at this
        exact Option.some.inj this
      have ht'' : B.terms[k].tag = 4 := by rw [← hgetk]; exact ht'
      have h1'' : B.terms[k].a1 = B.terms[i].a1 := by rw [← hgetk]; exact h1'
      have h2'' : B.terms[k].a2 = B.terms[i].a2 := by rw [← hgetk]; exact h2'
      exact Prod.ext hB (hC.termCanon k i hi'' hi (ht''.trans htag4.symm) h1'' h2'')
    | 2, .mul =>
      have htag5 : B.terms[i].tag = 5 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        · cases hdec
        · cases hdec
        · simp only [Bool.and_eq_true, beq_iff_eq] at htok
          have hlt : B.terms[i].a1 < bv := by omega
          simp only [hlt, ↓reduceDIte] at hdec; cases hdec
        · cases hdec
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
          simp only [htok.1.1, htok.1.2, ↓reduceDIte] at hdec; cases hdec
        · rfl
        · cases htok
      rw [htag5] at htok hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have ha1 : B.terms[i].a1 < B.terms.length := lt_trans htok.1.1 hi
      have ha2 : B.terms[i].a2 < B.terms.length := lt_trans htok.1.2 hi
      have htok2 := htok.2
      rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2] at htok2
      simp only [Bool.and_eq_true, beq_iff_eq] at htok2
      simp only [htok.1.1, htok.1.2, ↓reduceDIte, Semiterm.func.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.terms[i].a1 = v 0 := by
        simpa using congrFun hdec.2 0
      have hd1 : decodeTerm B.terms bv B.terms[i].a2 = v 1 := by
        simpa using congrFun hdec.2 1
      have hih0 := ih 0 ha1 (by omega) hd0
      have hih1 := ih 1 ha2 (by omega) hd1
      dsimp only [DAGBuilder.internTerm]
      rw [hih0, hih1, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
      dsimp only
      let r : TermRec := ⟨5, B.terms[i].a1, B.terms[i].a2,
        max B.terms[B.terms[i].a1].minBv B.terms[B.terms[i].a2].minBv,
        min B.terms[B.terms[i].a1].pos B.terms[B.terms[i].a2].pos⟩
      have hB := B.internTermRec_of_exists r ⟨i, hi, htag5, rfl, rfl⟩
      have hspec := B.internTermRec_spec hV hC (r := r)
        (by
          simp only [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero]
          dsimp only [r]
          rw [getElem?_of_prefix (List.prefix_append _ _) ha1,
            getElem?_of_prefix (List.prefix_append _ _) ha2,
            List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
          simp [ha1, ha2])
      obtain ⟨_, _, _, hi', ht', h1', h2'⟩ := hspec
      set k := (B.internTermRec r).2
      have hi'' : k < B.terms.length := by rw [← hB]; exact hi'
      have hgetk : (B.internTermRec r).1.terms[k] = B.terms[k] := by
        have := congrArg (fun X : DAGBuilder => X.terms[k]?) hB
        rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi''] at this
        exact Option.some.inj this
      have ht'' : B.terms[k].tag = 5 := by rw [← hgetk]; exact ht'
      have h1'' : B.terms[k].a1 = B.terms[i].a1 := by rw [← hgetk]; exact h1'
      have h2'' : B.terms[k].a2 = B.terms[i].a2 := by rw [← hgetk]; exact h2'
      exact Prod.ext hB (hC.termCanon k i hi'' hi (ht''.trans htag5.symm) h1'' h2'')

lemma DAGBuilder.internTerm_cost_closed {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (t : ClosedSemiterm ℒₒᵣ bv)
    (hbvars : ∀ k ≤ maxBvarTerm t, ∃ i, ∃ _ : i < B.terms.length,
      B.terms[i].tag = 2 ∧ B.terms[i].a1 = k ∧ B.terms[i].a2 = 0) :
    ((B.internTerm (Rew.emb t)).1.terms.map TermRec.cost).sum ≤
      (B.terms.map TermRec.cost).sum + (toksOfTerm t).length := by
  induction t generalizing B with
  | bvar x =>
    have hex := hbvars x.val (by simp [maxBvarTerm])
    have hB : (B.internTerm (Rew.emb (#x : ClosedSemiterm ℒₒᵣ bv))).1 = B := by
      change (B.internTerm (#x : Semiterm ℒₒᵣ ℕ bv)).1 = B
      dsimp only [DAGBuilder.internTerm]
      exact B.internTermRec_of_exists _ hex
    rw [hB]; omega
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      simp only [Rew.func, DAGBuilder.internTerm, toksOfTerm, List.length_singleton]
      exact B.internTermRec_cost_le ⟨0, 0, 0, 0, 1⟩
    | 0, .one =>
      simp only [Rew.func, DAGBuilder.internTerm, toksOfTerm, List.length_singleton]
      exact B.internTermRec_cost_le ⟨1, 0, 0, 0, 1⟩
    | 2, .add =>
      have hspec0 := B.internTerm_spec hV hC (Rew.emb (v 0))
      have hcost0 := ih 0 hV hC (fun k hk => hbvars k (le_trans hk (by simp [maxBvarTerm])))
      set B1 := (B.internTerm (Rew.emb (v 0))).1
      set i1 := (B.internTerm (Rew.emb (v 0))).2
      have hbvars1 : ∀ k ≤ maxBvarTerm (v 1), ∃ i, ∃ _ : i < B1.terms.length,
          B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
        intro k hk
        obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvarTerm]))
        have hi' : i < B1.terms.length := lt_of_lt_of_le hi hspec0.1.terms.length_le
        exact ⟨i, hi', by rw [getElem_of_prefix hspec0.1.terms hi]; exact h1,
          by rw [getElem_of_prefix hspec0.1.terms hi]; exact h2,
          by rw [getElem_of_prefix hspec0.1.terms hi]; exact h3⟩
      have hspec1 := B1.internTerm_spec hspec0.2.1 hspec0.2.2.1 (Rew.emb (v 1))
      have hcost1 := ih 1 hspec0.2.1 hspec0.2.2.1 hbvars1
      set B2 := (B1.internTerm (Rew.emb (v 1))).1
      set i2 := (B1.internTerm (Rew.emb (v 1))).2
      have hi1' : i1 < B2.terms.length := lt_of_lt_of_le hspec0.2.2.2.2.2.2.2.1 hspec1.1.terms.length_le
      have hi2 := hspec1.2.2.2.2.2.2.2.1
      simp only [Rew.func, DAGBuilder.internTerm, Function.comp_apply,
        toksOfTerm, List.length_cons, List.length_append]
      change ((match B2.terms[i1]?, B2.terms[i2]? with
        | some t1, some t2 => B2.internTermRec ⟨4, i1, i2, max t1.minBv t2.minBv,
            min t1.pos t2.pos⟩
        | _, _ => (B2, 0)).1.terms.map TermRec.cost).sum ≤ _
      rw [List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
      dsimp only
      let r : TermRec := ⟨4, i1, i2, max B2.terms[i1].minBv B2.terms[i2].minBv,
        min B2.terms[i1].pos B2.terms[i2].pos⟩
      have hcost2 := B2.internTermRec_cost_le r
      simp only [r, TermRec.cost] at hcost2
      have hc0 : (B1.terms.map TermRec.cost).sum ≤ (B.terms.map TermRec.cost).sum + (toksOfTerm (v 0)).length := hcost0
      have hc1 : (B2.terms.map TermRec.cost).sum ≤ (B1.terms.map TermRec.cost).sum + (toksOfTerm (v 1)).length := hcost1
      exact le_trans hcost2 (by omega)
    | 2, .mul =>
      have hspec0 := B.internTerm_spec hV hC (Rew.emb (v 0))
      have hcost0 := ih 0 hV hC (fun k hk => hbvars k (le_trans hk (by simp [maxBvarTerm])))
      set B1 := (B.internTerm (Rew.emb (v 0))).1
      set i1 := (B.internTerm (Rew.emb (v 0))).2
      have hbvars1 : ∀ k ≤ maxBvarTerm (v 1), ∃ i, ∃ _ : i < B1.terms.length,
          B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
        intro k hk
        obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvarTerm]))
        have hi' : i < B1.terms.length := lt_of_lt_of_le hi hspec0.1.terms.length_le
        exact ⟨i, hi', by rw [getElem_of_prefix hspec0.1.terms hi]; exact h1,
          by rw [getElem_of_prefix hspec0.1.terms hi]; exact h2,
          by rw [getElem_of_prefix hspec0.1.terms hi]; exact h3⟩
      have hspec1 := B1.internTerm_spec hspec0.2.1 hspec0.2.2.1 (Rew.emb (v 1))
      have hcost1 := ih 1 hspec0.2.1 hspec0.2.2.1 hbvars1
      set B2 := (B1.internTerm (Rew.emb (v 1))).1
      set i2 := (B1.internTerm (Rew.emb (v 1))).2
      have hi1' : i1 < B2.terms.length := lt_of_lt_of_le hspec0.2.2.2.2.2.2.2.1 hspec1.1.terms.length_le
      have hi2 := hspec1.2.2.2.2.2.2.2.1
      simp only [Rew.func, DAGBuilder.internTerm, Function.comp_apply,
        toksOfTerm, List.length_cons, List.length_append]
      change ((match B2.terms[i1]?, B2.terms[i2]? with
        | some t1, some t2 => B2.internTermRec ⟨5, i1, i2, max t1.minBv t2.minBv,
            min t1.pos t2.pos⟩
        | _, _ => (B2, 0)).1.terms.map TermRec.cost).sum ≤ _
      rw [List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
      dsimp only
      let r : TermRec := ⟨5, i1, i2, max B2.terms[i1].minBv B2.terms[i2].minBv,
        min B2.terms[i1].pos B2.terms[i2].pos⟩
      have hcost2 := B2.internTermRec_cost_le r
      simp only [r, TermRec.cost] at hcost2
      have hc0 : (B1.terms.map TermRec.cost).sum ≤ (B.terms.map TermRec.cost).sum + (toksOfTerm (v 0)).length := hcost0
      have hc1 : (B2.terms.map TermRec.cost).sum ≤ (B1.terms.map TermRec.cost).sum + (toksOfTerm (v 1)).length := hcost1
      exact le_trans hcost2 (by omega)

/-- Recursively intern any `ℒₒᵣ` semiformula (with bound and free variables). -/
def DAGBuilder.internForm (B : DAGBuilder) : {bv : ℕ} → ArithmeticSemiformula ℕ bv → DAGBuilder × ℕ
  | bv, ⊤ => B.internConstForm false bv
  | bv, ⊥ => B.internConstForm true bv
  | bv, .rel (arity := 2) .eq v =>
    let (B1, t1) := B.internTerm (v 0)
    let (B2, t2) := B1.internTerm (v 1)
    B2.internAtomForm 2 t1 t2 bv
  | bv, .nrel (arity := 2) .eq v =>
    let (B1, t1) := B.internTerm (v 0)
    let (B2, t2) := B1.internTerm (v 1)
    B2.internAtomForm 3 t1 t2 bv
  | bv, .rel (arity := 2) .lt v =>
    let (B1, t1) := B.internTerm (v 0)
    let (B2, t2) := B1.internTerm (v 1)
    B2.internAtomForm 4 t1 t2 bv
  | bv, .nrel (arity := 2) .lt v =>
    let (B1, t1) := B.internTerm (v 0)
    let (B2, t2) := B1.internTerm (v 1)
    B2.internAtomForm 5 t1 t2 bv
  | _, φ ⋏ ψ =>
    let (B1, i1) := B.internForm φ
    let (B2, i2) := B1.internForm ψ
    B2.internBinForm false i1 i2
  | _, φ ⋎ ψ =>
    let (B1, i1) := B.internForm φ
    let (B2, i2) := B1.internForm ψ
    B2.internBinForm true i1 i2
  | bv, ∀¹ φ =>
    let (B1, ib) := B.internForm φ
    B1.internQuantForm false ib bv
  | bv, ∃¹ φ =>
    let (B1, ib) := B.internForm φ
    B1.internQuantForm true ib bv

lemma bpRank_all_body_le {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ (n + 1)) :
    bpRank φ ≤ bpRank (∀¹ φ) := by
  have hdiff := bpRanks_diff_le_one φ
  simp only [bpRank, sigRank, piRank, bpRanks] at hdiff ⊢
  split_ifs with hd
  · cases φ using Semiformula.rec' with
    | hor l r =>
      cases l using Semiformula.rec' with
      | @hnrel _ ar relSym v =>
        match ar, relSym with
        | 2, .lt =>
          have hd_match : (match v 0 with
              | #⟨0, _⟩ => isPosTerm (v 1) && isDelta0 r
              | _ => false) = true := hd
          cases hv0 : v 0 with
          | bvar x =>
            cases x with
            | mk val hlt =>
              cases val with
              | zero =>
                rw [hv0] at hd_match
                have hd' := Bool.and_eq_true _ _ |>.mp hd_match
                have hbody : isDelta0 (Semiformula.nrel (arity := 2) Language.ORing.Rel.lt v ⋎ r) = true := by
                  simp [isDelta0, hd'.2]
                have h0 := (bpRanks_zero_iff_isDelta0 _).mpr hbody
                simp [h0]
              | succ _ => rw [hv0] at hd_match; cases hd_match
          | fvar _ => rw [hv0] at hd_match; cases hd_match
          | func _ _ => rw [hv0] at hd_match; cases hd_match
        | 2, .eq => exfalso; exact Bool.noConfusion (show false = true from hd)
      | _ => exfalso; exact Bool.noConfusion (show false = true from hd)
    | _ => exfalso; exact Bool.noConfusion (show false = true from hd)
  · omega

lemma bpRank_exs_body_le {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ (n + 1)) :
    bpRank φ ≤ bpRank (∃¹ φ) := by
  have hdiff := bpRanks_diff_le_one φ
  simp only [bpRank, sigRank, piRank, bpRanks] at hdiff ⊢
  split_ifs with hd
  · cases φ using Semiformula.rec' with
    | hand l r =>
      cases l using Semiformula.rec' with
      | @hrel _ ar relSym v =>
        match ar, relSym with
        | 2, .lt =>
          have hd_match : (match v 0 with
              | #⟨0, _⟩ => isPosTerm (v 1) && isDelta0 r
              | _ => false) = true := hd
          cases hv0 : v 0 with
          | bvar x =>
            cases x with
            | mk val hlt =>
              cases val with
              | zero =>
                rw [hv0] at hd_match
                have hd' := Bool.and_eq_true _ _ |>.mp hd_match
                have hbody : isDelta0 (Semiformula.rel (arity := 2) Language.ORing.Rel.lt v ⋏ r) = true := by
                  simp [isDelta0, hd'.2]
                have h0 := (bpRanks_zero_iff_isDelta0 _).mpr hbody
                simp [h0]
              | succ _ => rw [hv0] at hd_match; cases hd_match
          | fvar _ => rw [hv0] at hd_match; cases hd_match
          | func _ _ => rw [hv0] at hd_match; cases hd_match
        | 2, .eq => exfalso; exact Bool.noConfusion (show false = true from hd)
      | _ => exfalso; exact Bool.noConfusion (show false = true from hd)
    | _ => exfalso; exact Bool.noConfusion (show false = true from hd)
  · omega

lemma bpRank_and_left_le {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    bpRank φ ≤ bpRank (φ ⋏ ψ) := by
  simp only [bpRank, sigRank, piRank, bpRanks]; omega

lemma bpRank_and_right_le {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    bpRank ψ ≤ bpRank (φ ⋏ ψ) := by
  simp only [bpRank, sigRank, piRank, bpRanks]; omega

lemma bpRank_or_left_le {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    bpRank φ ≤ bpRank (φ ⋎ ψ) := by
  simp only [bpRank, sigRank, piRank, bpRanks]; omega

lemma bpRank_or_right_le {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    bpRank ψ ≤ bpRank (φ ⋎ ψ) := by
  simp only [bpRank, sigRank, piRank, bpRanks]; omega

lemma DAGBuilder.internForm_spec {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (φ : ArithmeticSemiformula ℕ bv)
    (hr : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND) :
    let res := B.internForm φ
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → bv ≤ res.1.forms[i].bv) ∧
    ∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].bv = bv ∧ decodeForm res.1.terms res.1.forms res.2 bv = φ := by
  induction φ using Semiformula.rec' generalizing B with
  | @hverum bv =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt, hV', hC', _, hrw, hst, hp, _, hnbv, hi, _, _, _, hbv, hdec⟩ :=
      B.internConstForm_spec hV hC false bv
    exact ⟨hExt, hV', hC', hrw, hst, hp, fun i hi' hge => (hnbv i hi' hge).symm.le,
      hi, hbv, hdec⟩
  | @hfalsum bv =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt, hV', hC', _, hrw, hst, hp, _, hnbv, hi, _, _, _, hbv, hdec⟩ :=
      B.internConstForm_spec hV hC true bv
    exact ⟨hExt, hV', hC', hrw, hst, hp, fun i hi' hge => (hnbv i hi' hge).symm.le,
      hi, hbv, hdec⟩
  | @hrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ht1, hbv1, hdec1⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ht2, hbv2, hdec2⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, ht3, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inl rfl) ht1' ht2 hbv1' hbv2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le, hi, hbv, ?_⟩
      rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
      simp only
      rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
        decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
      congr 1; funext j; fin_cases j <;> rfl
    | 2, .lt =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ht1, hbv1, hdec1⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ht2, hbv2, hdec2⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, ht3, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inl rfl))) ht1' ht2 hbv1' hbv2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le, hi, hbv, ?_⟩
      rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
      simp only
      rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
        decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
      congr 1; funext j; fin_cases j <;> rfl
  | @hnrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ht1, hbv1, hdec1⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ht2, hbv2, hdec2⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, ht3, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inl rfl)) ht1' ht2 hbv1' hbv2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le, hi, hbv, ?_⟩
      rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
      simp only
      rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
        decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
      congr 1; funext j; fin_cases j <;> rfl
    | 2, .lt =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ht1, hbv1, hdec1⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ht2, hbv2, hdec2⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, ht3, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inr rfl))) ht1' ht2 hbv1' hbv2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le, hi, hbv, ?_⟩
      rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
      simp only
      rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
        decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
      congr 1; funext j; fin_cases j <;> rfl
  | @hand n φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, hi1, hbv1, hdec1⟩ :=
      ihφ hV hC (fun h => le_trans (bpRank_and_left_le φ ψ) (hr h))
    set B1 := (B.internForm φ).1; set i1 := (B.internForm φ).2
    obtain ⟨hExt2, hV2, hC2, hr2, hs2, hp2, hnbv2, hi2, hbv2, hdec2⟩ :=
      ihψ hV1 hC1 (fun h => le_trans (bpRank_and_right_le φ ψ) (hr h))
    set B2 := (B1.internForm ψ).1; set i2 := (B1.internForm ψ).2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hi1 hExt2.forms.length_le
    have hbv1' : B2.forms[i1].bv = n := by rw [getElem_of_prefix hExt2.forms hi1]; exact hbv1
    obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv3, hi3, _, _, _, hbv3, hdec3⟩ :=
      B2.internBinForm_spec hV2 hC2 false hi1' hi2 (hbv1'.trans hbv2.symm)
    rw [hbv1'] at hnbv3 hbv3 hdec3
    refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
      hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
      ?_, hi3, hbv3, ?_⟩
    · intro i hi' hge
      by_cases hlt2 : i < B2.forms.length
      · rw [getElem_of_prefix hExt3.forms hlt2]
        by_cases hlt1 : i < B1.forms.length
        · rw [getElem_of_prefix hExt2.forms hlt1]; exact hnbv1 i hlt1 hge
        · exact hnbv2 i hlt2 (by omega)
      · exact (hnbv3 i hi' (by omega)).symm.le
    · rw [hdec3, decodeForm_prefix hExt2.terms hExt2.forms hV1.termOk hV1.formOk i1 hi1, hdec1, hdec2]
      simp
  | @hor n φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, hi1, hbv1, hdec1⟩ :=
      ihφ hV hC (fun h => le_trans (bpRank_or_left_le φ ψ) (hr h))
    set B1 := (B.internForm φ).1; set i1 := (B.internForm φ).2
    obtain ⟨hExt2, hV2, hC2, hr2, hs2, hp2, hnbv2, hi2, hbv2, hdec2⟩ :=
      ihψ hV1 hC1 (fun h => le_trans (bpRank_or_right_le φ ψ) (hr h))
    set B2 := (B1.internForm ψ).1; set i2 := (B1.internForm ψ).2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hi1 hExt2.forms.length_le
    have hbv1' : B2.forms[i1].bv = n := by rw [getElem_of_prefix hExt2.forms hi1]; exact hbv1
    obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv3, hi3, _, _, _, hbv3, hdec3⟩ :=
      B2.internBinForm_spec hV2 hC2 true hi1' hi2 (hbv1'.trans hbv2.symm)
    rw [hbv1'] at hnbv3 hbv3 hdec3
    refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
      hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
      ?_, hi3, hbv3, ?_⟩
    · intro i hi' hge
      by_cases hlt2 : i < B2.forms.length
      · rw [getElem_of_prefix hExt3.forms hlt2]
        by_cases hlt1 : i < B1.forms.length
        · rw [getElem_of_prefix hExt2.forms hlt1]; exact hnbv1 i hlt1 hge
        · exact hnbv2 i hlt2 (by omega)
      · exact (hnbv3 i hi' (by omega)).symm.le
    · rw [hdec3, decodeForm_prefix hExt2.terms hExt2.forms hV1.termOk hV1.formOk i1 hi1, hdec1, hdec2]
      simp
  | hall φ ih =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, hib, hbvb, hdecb⟩ :=
      ih hV hC (fun h => le_trans (bpRank_all_body_le φ) (hr h))
    set B1 := (B.internForm φ).1; set ib := (B.internForm φ).2
    obtain ⟨hExt2, hV2, hC2, _, hr2, hs2, hp2, _, hnbv2, hi, _, _, _, hbv', hdec⟩ :=
      B1.internQuantForm_spec hV1 hC1 false hib hbvb (by simpa [hdecb] using hr)
    refine ⟨hExt1.trans hExt2, hV2, hC2, hr2.trans hr1, hs2.trans hs1, hp2.trans hp1,
      ?_, hi, hbv', ?_⟩
    · intro i hi' hge
      by_cases hlt1 : i < B1.forms.length
      · rw [getElem_of_prefix hExt2.forms hlt1]
        exact le_trans (Nat.le_succ _) (hnbv1 i hlt1 hge)
      · exact (hnbv2 i hi' (by omega)).symm.le
    · simpa [hdecb] using hdec
  | hexs φ ih =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, hib, hbvb, hdecb⟩ :=
      ih hV hC (fun h => le_trans (bpRank_exs_body_le φ) (hr h))
    set B1 := (B.internForm φ).1; set ib := (B.internForm φ).2
    obtain ⟨hExt2, hV2, hC2, _, hr2, hs2, hp2, _, hnbv2, hi, _, _, _, hbv', hdec⟩ :=
      B1.internQuantForm_spec hV1 hC1 true hib hbvb (by simpa [hdecb] using hr)
    refine ⟨hExt1.trans hExt2, hV2, hC2, hr2.trans hr1, hs2.trans hs1, hp2.trans hp1,
      ?_, hi, hbv', ?_⟩
    · intro i hi' hge
      by_cases hlt1 : i < B1.forms.length
      · rw [getElem_of_prefix hExt2.forms hlt1]
        exact le_trans (Nat.le_succ _) (hnbv1 i hlt1 hge)
      · exact (hnbv2 i hi' (by omega)).symm.le
    · simpa [hdecb] using hdec

/-! #### Cache-Hit, `bvBound`, and Closed Cost Lemmas for `internForm` -/

lemma DAGBuilder.internFormPair_eq_of_exists {B : DAGBuilder} (hC : B.Canon) (f fn : FormRec)
    {i : ℕ} (hi : i < B.forms.length)
    (ht : B.forms[i].tag = f.tag) (h1 : B.forms[i].a1 = f.a1)
    (h2 : B.forms[i].a2 = f.a2) (hbv : B.forms[i].bv = f.bv) :
    B.internFormPair f fn = (B, i) := by
  unfold DAGBuilder.internFormPair
  cases hf : findIdxBy
      (fun x => x.tag == f.tag && x.a1 == f.a1 && x.a2 == f.a2 && x.bv == f.bv) B.forms with
  | none =>
    have hfalse := findIdxBy_none hf i hi
    simp [ht, h1, h2, hbv] at hfalse
  | some j =>
    obtain ⟨hj, hm⟩ := findIdxBy_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact congrArg (B, ·) (hC.formCanon j i hj hi (hm.1.1.1.trans ht.symm)
      (hm.1.1.2.trans h1.symm) (hm.1.2.trans h2.symm) (hm.2.trans hbv.symm))

/-- If `φ` already exists in `B.forms` at arity `bv`, `internForm` returns `(B, i)` unchanged. -/
lemma DAGBuilder.internForm_of_exists {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {φ : ArithmeticSemiformula ℕ bv}
    {i : ℕ} (hi : i < B.forms.length) (hbv : B.forms[i].bv = bv)
    (hdec : decodeForm B.terms B.forms i bv = φ) :
    B.internForm φ = (B, i) := by
  induction φ using Semiformula.rec' generalizing i with
  | @hverum bv =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    have htag0 : B.forms[i].tag = 0 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag0] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    dsimp only [DAGBuilder.internForm, DAGBuilder.internConstForm, Bool.false_eq_true, ↓reduceIte]
    exact B.internFormPair_eq_of_exists hC _ _ hi htag0 hfs.2.1.1.1 hfs.2.1.1.2 hbv
  | @hfalsum bv =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    have htag1 : B.forms[i].tag = 1 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first
        | rfl
        | (cases hdec; done)
        | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
           simp only [hfs.2.1.1, ↓reduceDIte] at hdec
           first | cases hdec | (simp only [hfs.2.1.2, ↓reduceDIte] at hdec; cases hdec))
        | (simp at hfs)
    rw [htag1] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    dsimp only [DAGBuilder.internForm, DAGBuilder.internConstForm, ↓reduceIte]
    exact B.internFormPair_eq_of_exists hC _ _ hi htag1 hfs.2.1.1.1 hfs.2.1.1.2 hbv
  | @hrel bv ar r v =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    match ar, r with
    | 2, .eq =>
      have htag2 : B.forms[i].tag = 2 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag2] at hfs hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = v 0 := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = v 1 := by simpa using congrFun hdec 1
      have hi0 := B.internTerm_of_exists hV hC ht1 (by omega) hd0
      have hi1 := B.internTerm_of_exists hV hC ht2 (by omega) hd1
      dsimp only [DAGBuilder.internForm]
      rw [hi0, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      exact B.internFormPair_eq_of_exists hC _ _ hi htag2 rfl rfl hbv
    | 2, .lt =>
      have htag4 : B.forms[i].tag = 4 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag4] at hfs hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = v 0 := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = v 1 := by simpa using congrFun hdec 1
      have hi0 := B.internTerm_of_exists hV hC ht1 (by omega) hd0
      have hi1 := B.internTerm_of_exists hV hC ht2 (by omega) hd1
      dsimp only [DAGBuilder.internForm]
      rw [hi0, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      exact B.internFormPair_eq_of_exists hC _ _ hi htag4 rfl rfl hbv
  | @hnrel bv ar r v =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    match ar, r with
    | 2, .eq =>
      have htag3 : B.forms[i].tag = 3 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag3] at hfs hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = v 0 := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = v 1 := by simpa using congrFun hdec 1
      have hi0 := B.internTerm_of_exists hV hC ht1 (by omega) hd0
      have hi1 := B.internTerm_of_exists hV hC ht2 (by omega) hd1
      dsimp only [DAGBuilder.internForm]
      rw [hi0, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      exact B.internFormPair_eq_of_exists hC _ _ hi htag3 rfl rfl hbv
    | 2, .lt =>
      have htag5 : B.forms[i].tag = 5 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag5] at hfs hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = v 0 := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = v 1 := by simpa using congrFun hdec 1
      have hi0 := B.internTerm_of_exists hV hC ht1 (by omega) hd0
      have hi1 := B.internTerm_of_exists hV hC ht2 (by omega) hd1
      dsimp only [DAGBuilder.internForm]
      rw [hi0, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      exact B.internFormPair_eq_of_exists hC _ _ hi htag5 rfl rfl hbv
  | @hand bv φ ψ ihφ ihψ =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    have htag6 : B.forms[i].tag = 6 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag6] at hfs hdec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 := lt_trans hfs.2.1.1 hi; have h2 := lt_trans hfs.2.1.2 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hfs2
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, hfs.2.1.2, ↓reduceDIte, Semiformula.and_inj] at hdec
    have hih1 := ihφ h1 (hfs2.1.1.1.trans hbv) hdec.1
    have hih2 := ihψ h2 (hfs2.1.1.2.trans hbv) hdec.2
    dsimp only [DAGBuilder.internForm]
    rw [hih1, hih2]
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Bool.false_eq_true, ↓reduceIte]
    exact B.internFormPair_eq_of_exists hC _ _ hi htag6 rfl rfl hfs2.1.1.1.symm
  | @hor bv φ ψ ihφ ihψ =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    have htag7 : B.forms[i].tag = 7 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag7] at hfs hdec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 := lt_trans hfs.2.1.1 hi; have h2 := lt_trans hfs.2.1.2 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hfs2
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, hfs.2.1.2, ↓reduceDIte, Semiformula.or_inj] at hdec
    have hih1 := ihφ h1 (hfs2.1.1.1.trans hbv) hdec.1
    have hih2 := ihψ h2 (hfs2.1.1.2.trans hbv) hdec.2
    dsimp only [DAGBuilder.internForm]
    rw [hih1, hih2]
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      ↓reduceIte]
    exact B.internFormPair_eq_of_exists hC _ _ hi htag7 rfl rfl hfs2.1.1.1.symm
  | @hall bv φ ih =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    have htag8 : B.forms[i].tag = 8 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag8] at hfs hdec
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    have hb := lt_trans hfs.2.1.1 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem hb] at hfs2
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, ↓reduceDIte, Semiformula.all_inj] at hdec
    have hih := ih hb (by omega) hdec
    dsimp only [DAGBuilder.internForm]
    rw [hih]
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb,
      Bool.false_eq_true, ↓reduceIte]
    exact B.internFormPair_eq_of_exists hC _ _ hi htag8 rfl hfs.2.1.2 hbv
  | @hexs bv φ ih =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs
    dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    have htag9 : B.forms[i].tag = 9 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag9] at hfs hdec
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    have hb := lt_trans hfs.2.1.1 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem hb] at hfs2
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, ↓reduceDIte, Semiformula.exs_inj] at hdec
    have hih := ih hb (by omega) hdec
    dsimp only [DAGBuilder.internForm]
    rw [hih]
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb, ↓reduceIte]
    exact B.internFormPair_eq_of_exists hC _ _ hi htag9 rfl hfs.2.1.2 hbv

/-- Adding forms of arity `bv` preserves `bvBound bv`. -/
lemma DAGBuilder.bvBound_of_new_bv_eq {B₁ B₂ : DAGBuilder} {bv : ℕ}
    (hExt : B₁.Extends B₂) (hB : B₁.bvBound bv)
    (hnew : ∀ i (hi : i < B₂.forms.length), B₁.forms.length ≤ i → B₂.forms[i].bv = bv) :
    B₂.bvBound bv := by
  intro i hi
  by_cases hlt : i < B₁.forms.length
  · rw [getElem_of_prefix hExt.forms hlt]
    exact le_trans (hB i hlt) (by have := hExt.forms.length_le; omega)
  · rw [hnew i hi (by omega)]; omega

/-- `internForm` preserves `bvBound bv` (for every quantifier depth!). -/
lemma DAGBuilder.internForm_bvBound {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (hB : B.bvBound bv)
    (φ : ArithmeticSemiformula ℕ bv)
    (hr : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND) :
    (B.internForm φ).1.bvBound bv := by
  induction φ using Semiformula.rec' generalizing B with
  | @hverum bv =>
    dsimp only [DAGBuilder.internForm]
    have hs := B.internConstForm_spec hV hC false bv
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB hs.2.2.2.2.2.2.2.2.1
  | @hfalsum bv =>
    dsimp only [DAGBuilder.internForm]
    have hs := B.internConstForm_spec hV hC true bv
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB hs.2.2.2.2.2.2.2.2.1
  | @hrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ht1, hbv1, _⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ht2, hbv2, _⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inl rfl) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
    | 2, .lt =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ht1, hbv1, _⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ht2, hbv2, _⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inl rfl))) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
  | @hnrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ht1, hbv1, _⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ht2, hbv2, _⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inl rfl)) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
    | 2, .lt =>
      dsimp only [DAGBuilder.internForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ht1, hbv1, _⟩ := B.internTerm_spec hV hC (v 0)
      set B1 := (B.internTerm (v 0)).1; set t1 := (B.internTerm (v 0)).2
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ht2, hbv2, _⟩ := B1.internTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internTerm (v 1)).1; set t2 := (B1.internTerm (v 1)).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inr rfl))) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
  | @hand bv φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internForm]
    have hsp1 := B.internForm_spec hV hC φ (fun h => le_trans (bpRank_and_left_le φ ψ) (hr h))
    have hB1 := ihφ hV hC hB (fun h => le_trans (bpRank_and_left_le φ ψ) (hr h))
    set B1 := (B.internForm φ).1; set i1 := (B.internForm φ).2
    have hsp2 := B1.internForm_spec hsp1.2.1 hsp1.2.2.1 ψ
      (fun h => le_trans (bpRank_and_right_le φ ψ) (hr h))
    have hB2 := ihψ hsp1.2.1 hsp1.2.2.1 hB1 (fun h => le_trans (bpRank_and_right_le φ ψ) (hr h))
    set B2 := (B1.internForm ψ).1; set i2 := (B1.internForm ψ).2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hsp1.2.2.2.2.2.2.2.1 hsp2.1.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by
      rw [getElem_of_prefix hsp2.1.forms hsp1.2.2.2.2.2.2.2.1]; exact hsp1.2.2.2.2.2.2.2.2.1
    have hs := B2.internBinForm_spec hsp2.2.1 hsp2.2.2.1 false hi1' hsp2.2.2.2.2.2.2.2.1
      (hbv1'.trans hsp2.2.2.2.2.2.2.2.2.1.symm)
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 (by rw [hbv1'] at hs; exact hs.2.2.2.2.2.2.2.2.1)
  | @hor bv φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internForm]
    have hsp1 := B.internForm_spec hV hC φ (fun h => le_trans (bpRank_or_left_le φ ψ) (hr h))
    have hB1 := ihφ hV hC hB (fun h => le_trans (bpRank_or_left_le φ ψ) (hr h))
    set B1 := (B.internForm φ).1; set i1 := (B.internForm φ).2
    have hsp2 := B1.internForm_spec hsp1.2.1 hsp1.2.2.1 ψ
      (fun h => le_trans (bpRank_or_right_le φ ψ) (hr h))
    have hB2 := ihψ hsp1.2.1 hsp1.2.2.1 hB1 (fun h => le_trans (bpRank_or_right_le φ ψ) (hr h))
    set B2 := (B1.internForm ψ).1; set i2 := (B1.internForm ψ).2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hsp1.2.2.2.2.2.2.2.1 hsp2.1.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by
      rw [getElem_of_prefix hsp2.1.forms hsp1.2.2.2.2.2.2.2.1]; exact hsp1.2.2.2.2.2.2.2.2.1
    have hs := B2.internBinForm_spec hsp2.2.1 hsp2.2.2.1 true hi1' hsp2.2.2.2.2.2.2.2.1
      (hbv1'.trans hsp2.2.2.2.2.2.2.2.2.1.symm)
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 (by rw [hbv1'] at hs; exact hs.2.2.2.2.2.2.2.2.1)
  | @hall bv φ ih =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt1, hV1, hC1, _, _, _, hnbv1, hib, hbvb, hdecb⟩ :=
      B.internForm_spec hV hC φ (fun h => le_trans (bpRank_all_body_le φ) (hr h))
    have hB1 := ih hV hC (DAGBuilder.bvBound_mono hB (Nat.le_succ bv)) (fun h => le_trans (bpRank_all_body_le φ) (hr h))
    set B1 := (B.internForm φ).1; set ib := (B.internForm φ).2
    have hs := B1.internQuantForm_spec hV1 hC1 false hib hbvb (by simpa [hdecb] using hr)
    by_cases hgrow : B1.forms.length + 1 ≤ (B1.internQuantForm false ib bv).1.forms.length
    · intro i hi
      by_cases hlt : i < B1.forms.length
      · rw [getElem_of_prefix hs.1.forms hlt]
        have := hB1 i hlt; omega
      · rw [hs.2.2.2.2.2.2.2.2.1 i hi (by omega)]; omega
    · have hlen_eq : (B1.internQuantForm false ib bv).1.forms.length = B1.forms.length := by
        have := hs.1.forms.length_le; omega
      obtain ⟨hk, _, _, _, hbvk, hdeck⟩ := hs.2.2.2.2.2.2.2.2.2
      have hk1 : (B1.internQuantForm false ib bv).2 < B1.forms.length := by omega
      have hbvk1 : B1.forms[(B1.internQuantForm false ib bv).2].bv = bv := by
        rw [← getElem_of_prefix hs.1.forms hk1]; exact hbvk
      have hk_old : (B1.internQuantForm false ib bv).2 < B.forms.length := by
        by_contra hge
        have := hnbv1 _ hk1 (by omega)
        omega
      have hB1_eq : B.internForm φ = (B, ib) := by
        have hfs := hV.formOk _ hk_old
        rw [formStructOkRelaxed, List.getElem?_eq_getElem hk_old] at hfs
        dsimp only at hfs
        have htg_eq : B.forms[(B1.internQuantForm false ib bv).2] =
            (B1.internQuantForm false ib bv).1.forms[(B1.internQuantForm false ib bv).2] := by
          rw [getElem_of_prefix (hExt1.forms.trans hs.1.forms) hk_old]
        have htg8 : B.forms[(B1.internQuantForm false ib bv).2].tag = 8 := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.1
        have ha1_eq : B.forms[(B1.internQuantForm false ib bv).2].a1 = ib := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1
        rw [htg8, ha1_eq] at hfs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
        have hib_old : ib < B.forms.length := lt_trans hfs.2.1.1 hk_old
        have hbv_old : B.forms[ib].bv = bv + 1 := by
          rw [← getElem_of_prefix hExt1.forms hib_old]; exact hbvb
        have hdec_old : decodeForm B.terms B.forms ib (bv + 1) = φ := by
          rw [← decodeForm_prefix hExt1.terms hExt1.forms hV.termOk hV.formOk ib hib_old]; exact hdecb
        exact B.internForm_of_exists hV hC hib_old hbv_old hdec_old
      have hB1_forms : B1.forms = B.forms := congrArg (fun p => p.1.forms) hB1_eq
      have hEq_forms : (B1.internQuantForm false ib bv).1.forms = B.forms := by
        have := List.IsPrefix.eq_of_length hs.1.forms hlen_eq.symm
        exact this.symm.trans hB1_forms
      unfold DAGBuilder.bvBound; rw [hEq_forms]; exact hB
  | @hexs bv φ ih =>
    dsimp only [DAGBuilder.internForm]
    obtain ⟨hExt1, hV1, hC1, _, _, _, hnbv1, hib, hbvb, hdecb⟩ :=
      B.internForm_spec hV hC φ (fun h => le_trans (bpRank_exs_body_le φ) (hr h))
    have hB1 := ih hV hC (DAGBuilder.bvBound_mono hB (Nat.le_succ bv)) (fun h => le_trans (bpRank_exs_body_le φ) (hr h))
    set B1 := (B.internForm φ).1; set ib := (B.internForm φ).2
    have hs := B1.internQuantForm_spec hV1 hC1 true hib hbvb (by simpa [hdecb] using hr)
    by_cases hgrow : B1.forms.length + 1 ≤ (B1.internQuantForm true ib bv).1.forms.length
    · intro i hi
      by_cases hlt : i < B1.forms.length
      · rw [getElem_of_prefix hs.1.forms hlt]
        have := hB1 i hlt; omega
      · rw [hs.2.2.2.2.2.2.2.2.1 i hi (by omega)]; omega
    · have hlen_eq : (B1.internQuantForm true ib bv).1.forms.length = B1.forms.length := by
        have := hs.1.forms.length_le; omega
      obtain ⟨hk, _, _, _, hbvk, _⟩ := hs.2.2.2.2.2.2.2.2.2
      have hk1 : (B1.internQuantForm true ib bv).2 < B1.forms.length := by omega
      have hbvk1 : B1.forms[(B1.internQuantForm true ib bv).2].bv = bv := by
        rw [← getElem_of_prefix hs.1.forms hk1]; exact hbvk
      have hk_old : (B1.internQuantForm true ib bv).2 < B.forms.length := by
        by_contra hge
        have := hnbv1 _ hk1 (by omega)
        omega
      have hB1_eq : B.internForm φ = (B, ib) := by
        have hfs := hV.formOk _ hk_old
        rw [formStructOkRelaxed, List.getElem?_eq_getElem hk_old] at hfs
        dsimp only at hfs
        have htg_eq : B.forms[(B1.internQuantForm true ib bv).2] =
            (B1.internQuantForm true ib bv).1.forms[(B1.internQuantForm true ib bv).2] := by
          rw [getElem_of_prefix (hExt1.forms.trans hs.1.forms) hk_old]
        have htg9 : B.forms[(B1.internQuantForm true ib bv).2].tag = 9 := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.1
        have ha1_eq : B.forms[(B1.internQuantForm true ib bv).2].a1 = ib := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1
        rw [htg9, ha1_eq] at hfs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
        have hib_old : ib < B.forms.length := lt_trans hfs.2.1.1 hk_old
        have hbv_old : B.forms[ib].bv = bv + 1 := by
          rw [← getElem_of_prefix hExt1.forms hib_old]; exact hbvb
        have hdec_old : decodeForm B.terms B.forms ib (bv + 1) = φ := by
          rw [← decodeForm_prefix hExt1.terms hExt1.forms hV.termOk hV.formOk ib hib_old]; exact hdecb
        exact B.internForm_of_exists hV hC hib_old hbv_old hdec_old
      have hB1_forms : B1.forms = B.forms := congrArg (fun p => p.1.forms) hB1_eq
      have hEq_forms : (B1.internQuantForm true ib bv).1.forms = B.forms := by
        have := List.IsPrefix.eq_of_length hs.1.forms hlen_eq.symm
        exact this.symm.trans hB1_forms
      unfold DAGBuilder.bvBound; rw [hEq_forms]; exact hB

lemma DAGBuilder.internForm_cost_closed {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (φ : ArithmeticSemisentence bv)
    (hr : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND)
    (hbvars : ∀ k ≤ maxBvar φ, ∃ i, ∃ _ : i < B.terms.length,
      B.terms[i].tag = 2 ∧ B.terms[i].a1 = k ∧ B.terms[i].a2 = 0) :
    let B' := (B.internForm (Rew.emb ▹ φ)).1
    (B'.terms.map TermRec.cost).sum ≤ (B.terms.map TermRec.cost).sum + (toksOfForm φ).length ∧
    B'.forms.length ≤ B.forms.length + 2 * (toksOfForm φ).length := by
  induction φ using Semiformula.rec' generalizing B with
  | @hverum bv =>
    have hs := B.internConstForm_spec hV hC false bv
    change ((B.internConstForm false bv).1.terms.map TermRec.cost).sum ≤ _ ∧
      (B.internConstForm false bv).1.forms.length ≤ _
    rw [hs.2.2.2.1]; simp only [toksOfForm, List.length_singleton]; have := hs.2.2.2.2.2.2.2.1; omega
  | @hfalsum bv =>
    have hs := B.internConstForm_spec hV hC true bv
    change ((B.internConstForm true bv).1.terms.map TermRec.cost).sum ≤ _ ∧
      (B.internConstForm true bv).1.forms.length ≤ _
    rw [hs.2.2.2.1]; simp only [toksOfForm, List.length_singleton]; have := hs.2.2.2.2.2.2.2.1; omega
  | @hrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      have hsp0 := B.internTerm_spec hV hC (Rew.emb (v 0))
      have hc0 := B.internTerm_cost_closed hV hC (v 0) (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      set B1 := (B.internTerm (Rew.emb (v 0))).1; set t1 := (B.internTerm (Rew.emb (v 0))).2
      have hbvars1 : ∀ k ≤ maxBvarTerm (v 1), ∃ i, ∃ _ : i < B1.terms.length,
          B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
        intro k hk
        obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvar]))
        have hi' : i < B1.terms.length := lt_of_lt_of_le hi hsp0.1.terms.length_le
        exact ⟨i, hi', by rw [getElem_of_prefix hsp0.1.terms hi]; exact h1,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h2,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h3⟩
      have hsp1 := B1.internTerm_spec hsp0.2.1 hsp0.2.2.1 (Rew.emb (v 1))
      have hc1 := B1.internTerm_cost_closed hsp0.2.1 hsp0.2.2.1 (v 1) hbvars1
      set B2 := (B1.internTerm (Rew.emb (v 1))).1; set t2 := (B1.internTerm (Rew.emb (v 1))).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le hsp0.2.2.2.2.2.2.2.1 hsp1.1.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by
        rw [getElem_of_prefix hsp1.1.terms hsp0.2.2.2.2.2.2.2.1]; exact hsp0.2.2.2.2.2.2.2.2.1
      have hsp2 := B2.internAtomForm_spec hsp1.2.1 hsp1.2.2.1 (Or.inl rfl) ht1'
        hsp1.2.2.2.2.2.2.2.1 hbv1' hsp1.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, ht2, _, _, _, hlen2, _⟩ := hsp2
      change ((B2.internAtomForm 2 t1 t2 bv).1.terms.map TermRec.cost).sum ≤ _ ∧
        (B2.internAtomForm 2 t1 t2 bv).1.forms.length ≤ _
      rw [ht2]
      have hf2 : B2.forms = B.forms := hsp1.2.2.2.1.trans hsp0.2.2.2.1
      rw [hf2] at hlen2
      dsimp only [B1, t1, B2, t2] at hc0 hc1 hlen2 ⊢
      simp only [toksOfForm, List.length_cons, List.length_append]
      exact ⟨by omega, by omega⟩
    | 2, .lt =>
      have hsp0 := B.internTerm_spec hV hC (Rew.emb (v 0))
      have hc0 := B.internTerm_cost_closed hV hC (v 0) (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      set B1 := (B.internTerm (Rew.emb (v 0))).1; set t1 := (B.internTerm (Rew.emb (v 0))).2
      have hbvars1 : ∀ k ≤ maxBvarTerm (v 1), ∃ i, ∃ _ : i < B1.terms.length,
          B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
        intro k hk
        obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvar]))
        have hi' : i < B1.terms.length := lt_of_lt_of_le hi hsp0.1.terms.length_le
        exact ⟨i, hi', by rw [getElem_of_prefix hsp0.1.terms hi]; exact h1,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h2,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h3⟩
      have hsp1 := B1.internTerm_spec hsp0.2.1 hsp0.2.2.1 (Rew.emb (v 1))
      have hc1 := B1.internTerm_cost_closed hsp0.2.1 hsp0.2.2.1 (v 1) hbvars1
      set B2 := (B1.internTerm (Rew.emb (v 1))).1; set t2 := (B1.internTerm (Rew.emb (v 1))).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le hsp0.2.2.2.2.2.2.2.1 hsp1.1.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by
        rw [getElem_of_prefix hsp1.1.terms hsp0.2.2.2.2.2.2.2.1]; exact hsp0.2.2.2.2.2.2.2.2.1
      have hsp2 := B2.internAtomForm_spec hsp1.2.1 hsp1.2.2.1 (Or.inr (Or.inr (Or.inl rfl))) ht1'
        hsp1.2.2.2.2.2.2.2.1 hbv1' hsp1.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, ht2, _, _, _, hlen2, _⟩ := hsp2
      change ((B2.internAtomForm 4 t1 t2 bv).1.terms.map TermRec.cost).sum ≤ _ ∧
        (B2.internAtomForm 4 t1 t2 bv).1.forms.length ≤ _
      rw [ht2]
      have hf2 : B2.forms = B.forms := hsp1.2.2.2.1.trans hsp0.2.2.2.1
      rw [hf2] at hlen2
      dsimp only [B1, t1, B2, t2] at hc0 hc1 hlen2 ⊢
      simp only [toksOfForm, List.length_cons, List.length_append]
      exact ⟨by omega, by omega⟩
  | @hnrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      have hsp0 := B.internTerm_spec hV hC (Rew.emb (v 0))
      have hc0 := B.internTerm_cost_closed hV hC (v 0) (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      set B1 := (B.internTerm (Rew.emb (v 0))).1; set t1 := (B.internTerm (Rew.emb (v 0))).2
      have hbvars1 : ∀ k ≤ maxBvarTerm (v 1), ∃ i, ∃ _ : i < B1.terms.length,
          B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
        intro k hk
        obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvar]))
        have hi' : i < B1.terms.length := lt_of_lt_of_le hi hsp0.1.terms.length_le
        exact ⟨i, hi', by rw [getElem_of_prefix hsp0.1.terms hi]; exact h1,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h2,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h3⟩
      have hsp1 := B1.internTerm_spec hsp0.2.1 hsp0.2.2.1 (Rew.emb (v 1))
      have hc1 := B1.internTerm_cost_closed hsp0.2.1 hsp0.2.2.1 (v 1) hbvars1
      set B2 := (B1.internTerm (Rew.emb (v 1))).1; set t2 := (B1.internTerm (Rew.emb (v 1))).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le hsp0.2.2.2.2.2.2.2.1 hsp1.1.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by
        rw [getElem_of_prefix hsp1.1.terms hsp0.2.2.2.2.2.2.2.1]; exact hsp0.2.2.2.2.2.2.2.2.1
      have hsp2 := B2.internAtomForm_spec hsp1.2.1 hsp1.2.2.1 (Or.inr (Or.inl rfl)) ht1'
        hsp1.2.2.2.2.2.2.2.1 hbv1' hsp1.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, ht2, _, _, _, hlen2, _⟩ := hsp2
      change ((B2.internAtomForm 3 t1 t2 bv).1.terms.map TermRec.cost).sum ≤ _ ∧
        (B2.internAtomForm 3 t1 t2 bv).1.forms.length ≤ _
      rw [ht2]
      have hf2 : B2.forms = B.forms := hsp1.2.2.2.1.trans hsp0.2.2.2.1
      rw [hf2] at hlen2
      dsimp only [B1, t1, B2, t2] at hc0 hc1 hlen2 ⊢
      simp only [toksOfForm, List.length_cons, List.length_append]
      exact ⟨by omega, by omega⟩
    | 2, .lt =>
      have hsp0 := B.internTerm_spec hV hC (Rew.emb (v 0))
      have hc0 := B.internTerm_cost_closed hV hC (v 0) (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      set B1 := (B.internTerm (Rew.emb (v 0))).1; set t1 := (B.internTerm (Rew.emb (v 0))).2
      have hbvars1 : ∀ k ≤ maxBvarTerm (v 1), ∃ i, ∃ _ : i < B1.terms.length,
          B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
        intro k hk
        obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvar]))
        have hi' : i < B1.terms.length := lt_of_lt_of_le hi hsp0.1.terms.length_le
        exact ⟨i, hi', by rw [getElem_of_prefix hsp0.1.terms hi]; exact h1,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h2,
          by rw [getElem_of_prefix hsp0.1.terms hi]; exact h3⟩
      have hsp1 := B1.internTerm_spec hsp0.2.1 hsp0.2.2.1 (Rew.emb (v 1))
      have hc1 := B1.internTerm_cost_closed hsp0.2.1 hsp0.2.2.1 (v 1) hbvars1
      set B2 := (B1.internTerm (Rew.emb (v 1))).1; set t2 := (B1.internTerm (Rew.emb (v 1))).2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le hsp0.2.2.2.2.2.2.2.1 hsp1.1.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by
        rw [getElem_of_prefix hsp1.1.terms hsp0.2.2.2.2.2.2.2.1]; exact hsp0.2.2.2.2.2.2.2.2.1
      have hsp2 := B2.internAtomForm_spec hsp1.2.1 hsp1.2.2.1 (Or.inr (Or.inr (Or.inr rfl))) ht1'
        hsp1.2.2.2.2.2.2.2.1 hbv1' hsp1.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, ht2, _, _, _, hlen2, _⟩ := hsp2
      change ((B2.internAtomForm 5 t1 t2 bv).1.terms.map TermRec.cost).sum ≤ _ ∧
        (B2.internAtomForm 5 t1 t2 bv).1.forms.length ≤ _
      rw [ht2]
      have hf2 : B2.forms = B.forms := hsp1.2.2.2.1.trans hsp0.2.2.2.1
      rw [hf2] at hlen2
      dsimp only [B1, t1, B2, t2] at hc0 hc1 hlen2 ⊢
      simp only [toksOfForm, List.length_cons, List.length_append]
      exact ⟨by omega, by omega⟩
  | @hand bv φ ψ ihφ ihψ =>
    have hr1 : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_and_left_le φ ψ) (hr h)
    have hr2 : restrict = true → bpRank ψ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_and_right_le φ ψ) (hr h)
    have hsp1 := B.internForm_spec hV hC (Rew.emb ▹ φ)
      (fun h => le_trans (bpRank_rew_le _ φ) (hr1 h))
    have hc1 := ihφ hV hC hr1 (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
    set B1 := (B.internForm (Rew.emb ▹ φ)).1; set i1 := (B.internForm (Rew.emb ▹ φ)).2
    have hbvars1 : ∀ k ≤ maxBvar ψ, ∃ i, ∃ _ : i < B1.terms.length,
        B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
      intro k hk
      obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvar]))
      have hi' : i < B1.terms.length := lt_of_lt_of_le hi hsp1.1.terms.length_le
      exact ⟨i, hi', by rw [getElem_of_prefix hsp1.1.terms hi]; exact h1,
        by rw [getElem_of_prefix hsp1.1.terms hi]; exact h2,
        by rw [getElem_of_prefix hsp1.1.terms hi]; exact h3⟩
    have hsp2 := B1.internForm_spec hsp1.2.1 hsp1.2.2.1 (Rew.emb ▹ ψ)
      (fun h => le_trans (bpRank_rew_le _ ψ) (hr2 h))
    have hc2 := ihψ hsp1.2.1 hsp1.2.2.1 hr2 hbvars1
    set B2 := (B1.internForm (Rew.emb ▹ ψ)).1; set i2 := (B1.internForm (Rew.emb ▹ ψ)).2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hsp1.2.2.2.2.2.2.2.1 hsp2.1.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by
      rw [getElem_of_prefix hsp2.1.forms hsp1.2.2.2.2.2.2.2.1]; exact hsp1.2.2.2.2.2.2.2.2.1
    have hsp3 := B2.internBinForm_spec hsp2.2.1 hsp2.2.2.1 false hi1' hsp2.2.2.2.2.2.2.2.1
      (hbv1'.trans hsp2.2.2.2.2.2.2.2.2.1.symm)
    obtain ⟨_, _, _, ht3, _, _, _, hlen3, _⟩ := hsp3
    change ((B2.internBinForm false i1 i2).1.terms.map TermRec.cost).sum ≤ _ ∧
      (B2.internBinForm false i1 i2).1.forms.length ≤ _
    rw [ht3]
    dsimp only [B1, i1, B2, i2] at hc1 hc2 hlen3 ⊢
    simp only [toksOfForm, List.length_cons, List.length_append]
    exact ⟨by omega, by omega⟩
  | @hor bv φ ψ ihφ ihψ =>
    have hr1 : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_or_left_le φ ψ) (hr h)
    have hr2 : restrict = true → bpRank ψ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_or_right_le φ ψ) (hr h)
    have hsp1 := B.internForm_spec hV hC (Rew.emb ▹ φ)
      (fun h => le_trans (bpRank_rew_le _ φ) (hr1 h))
    have hc1 := ihφ hV hC hr1 (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
    set B1 := (B.internForm (Rew.emb ▹ φ)).1; set i1 := (B.internForm (Rew.emb ▹ φ)).2
    have hbvars1 : ∀ k ≤ maxBvar ψ, ∃ i, ∃ _ : i < B1.terms.length,
        B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
      intro k hk
      obtain ⟨i, hi, h1, h2, h3⟩ := hbvars k (le_trans hk (by simp [maxBvar]))
      have hi' : i < B1.terms.length := lt_of_lt_of_le hi hsp1.1.terms.length_le
      exact ⟨i, hi', by rw [getElem_of_prefix hsp1.1.terms hi]; exact h1,
        by rw [getElem_of_prefix hsp1.1.terms hi]; exact h2,
        by rw [getElem_of_prefix hsp1.1.terms hi]; exact h3⟩
    have hsp2 := B1.internForm_spec hsp1.2.1 hsp1.2.2.1 (Rew.emb ▹ ψ)
      (fun h => le_trans (bpRank_rew_le _ ψ) (hr2 h))
    have hc2 := ihψ hsp1.2.1 hsp1.2.2.1 hr2 hbvars1
    set B2 := (B1.internForm (Rew.emb ▹ ψ)).1; set i2 := (B1.internForm (Rew.emb ▹ ψ)).2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hsp1.2.2.2.2.2.2.2.1 hsp2.1.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by
      rw [getElem_of_prefix hsp2.1.forms hsp1.2.2.2.2.2.2.2.1]; exact hsp1.2.2.2.2.2.2.2.2.1
    have hsp3 := B2.internBinForm_spec hsp2.2.1 hsp2.2.2.1 true hi1' hsp2.2.2.2.2.2.2.2.1
      (hbv1'.trans hsp2.2.2.2.2.2.2.2.2.1.symm)
    obtain ⟨_, _, _, ht3, _, _, _, hlen3, _⟩ := hsp3
    change ((B2.internBinForm true i1 i2).1.terms.map TermRec.cost).sum ≤ _ ∧
      (B2.internBinForm true i1 i2).1.forms.length ≤ _
    rw [ht3]
    dsimp only [B1, i1, B2, i2] at hc1 hc2 hlen3 ⊢
    simp only [toksOfForm, List.length_cons, List.length_append]
    exact ⟨by omega, by omega⟩
  | @hall bv φ ih =>
    have hrb : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_all_body_le φ) (hr h)
    have hsp1 := B.internForm_spec hV hC (Rew.emb ▹ φ)
      (fun h => le_trans (bpRank_rew_le _ φ) (hrb h))
    have hc1 := ih hV hC hrb (fun k hk => hbvars k (by simpa [maxBvar] using hk))
    set B1 := (B.internForm (Rew.emb ▹ φ)).1; set ib := (B.internForm (Rew.emb ▹ φ)).2
    have hsp2 := B1.internQuantForm_spec hsp1.2.1 hsp1.2.2.1 false hsp1.2.2.2.2.2.2.2.1
      hsp1.2.2.2.2.2.2.2.2.1 (by
        intro h; rw [hsp1.2.2.2.2.2.2.2.2.2]
        have h' := le_trans (bpRank_rew_le (Rew.emb : Rew ℒₒᵣ Empty bv ℕ bv) (∀¹ φ)) (hr h)
        simpa [Rewriting.app_all, Rew.q_emb] using h')
    obtain ⟨_, _, _, ht2, _, _, _, hlen2, _⟩ := hsp2
    simp only [Rewriting.app_all, Rew.q_emb]
    change ((B1.internQuantForm false ib bv).1.terms.map TermRec.cost).sum ≤ _ ∧
      (B1.internQuantForm false ib bv).1.forms.length ≤ _
    rw [ht2]
    dsimp only [B1, ib] at hc1 hlen2 ⊢
    simp only [toksOfForm, List.length_cons]
    exact ⟨by omega, by omega⟩
  | @hexs bv φ ih =>
    have hrb : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_exs_body_le φ) (hr h)
    have hsp1 := B.internForm_spec hV hC (Rew.emb ▹ φ)
      (fun h => le_trans (bpRank_rew_le _ φ) (hrb h))
    have hc1 := ih hV hC hrb (fun k hk => hbvars k (by simpa [maxBvar] using hk))
    set B1 := (B.internForm (Rew.emb ▹ φ)).1; set ib := (B.internForm (Rew.emb ▹ φ)).2
    have hsp2 := B1.internQuantForm_spec hsp1.2.1 hsp1.2.2.1 true hsp1.2.2.2.2.2.2.2.1
      hsp1.2.2.2.2.2.2.2.2.1 (by
        intro h; rw [hsp1.2.2.2.2.2.2.2.2.2]
        have h' := le_trans (bpRank_rew_le (Rew.emb : Rew ℒₒᵣ Empty bv ℕ bv) (∃¹ φ)) (hr h)
        simpa [Rewriting.app_exs, Rew.q_emb] using h')
    obtain ⟨_, _, _, ht2, _, _, _, hlen2, _⟩ := hsp2
    simp only [Rewriting.app_exs, Rew.q_emb]
    change ((B1.internQuantForm true ib bv).1.terms.map TermRec.cost).sum ≤ _ ∧
      (B1.internQuantForm true ib bv).1.forms.length ≤ _
    rw [ht2]
    dsimp only [B1, ib] at hc1 hlen2 ⊢
    simp only [toksOfForm, List.length_cons]
    exact ⟨by omega, by omega⟩

/-! #### Canonical Polish Parse Builders (`internParseBvar`, `internParseTerm`, `internParseForm`) -/

/-- Intern bound-variable chain `0..k` and emit its relative Polish parse segment. -/
def DAGBuilder.internParseBvar (B : DAGBuilder) : ℕ → DAGBuilder × ℕ × List ParseRec
  | 0 =>
    let (B1, idx) := B.internTermRec ⟨2, 0, 0, 1, 0⟩
    (B1, idx, [⟨TOK_BVAR0, 1, idx, 0⟩])
  | k + 1 =>
    let (B1, _, seg1) := B.internParseBvar k
    let (B2, idx) := B1.internTermRec ⟨2, k + 1, 0, k + 2, 1⟩
    (B2, idx, ⟨TOK_BVARS, 1 + seg1.length, idx, 0⟩ :: shiftParseSeg 1 seg1)

lemma DAGBuilder.internParseBvar_spec {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (k : ℕ) :
    let res := B.internParseBvar k
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.forms = B.forms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    (∃ hi : res.2.1 < res.1.terms.length,
      res.1.terms[res.2.1].tag = 2 ∧ res.1.terms[res.2.1].a1 = k ∧
      res.1.terms[res.2.1].a2 = 0 ∧ res.1.terms[res.2.1].minBv = k + 1) ∧
    parseSegOk res.1.terms res.1.forms res.2.2 ∧
    (∃ hne : 0 < res.2.2.length,
      res.2.2[0].isForm = 0 ∧ res.2.2[0].node = res.2.1 ∧
      res.2.2[0].endPos = res.2.2.length) ∧
    res.2.2.map ParseRec.tok = toksOfBvar k := by
  induction k generalizing B with
  | zero =>
    dsimp only [DAGBuilder.internParseBvar]
    have hs := B.internTermRec_spec hV hC (r := ⟨2, 0, 0, 1, 0⟩) (by simp [termRecOk])
    have hfields : (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.forms = B.forms ∧
        (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.rws = B.rws ∧
        (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.steps = B.steps ∧
        (B.internTermRec ⟨2, 0, 0, 1, 0⟩).1.parse = B.parse := by
      unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
    obtain ⟨hExt, hV', hC', hi, htg, ha1, ha2⟩ := hs
    dsimp only at htg ha1 ha2
    have htok := hV'.termOk _ hi
    rw [termRecOk, List.getElem?_eq_getElem hi] at htok
    dsimp only at htok
    rw [htg, ha1] at htok
    simp only [Bool.and_eq_true, beq_iff_eq] at htok
    refine ⟨hExt, hV', hC', hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2,
      ⟨hi, htg, ha1, ha2, htok.1.2⟩, ?_, ⟨by simp, rfl, rfl, rfl⟩, rfl⟩
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [parseRecOk, TOK_BVAR0, hi, htg, ha1]
  | succ k ih =>
    dsimp only [DAGBuilder.internParseBvar]
    obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ⟨hi1, htg1, ha11, _, _⟩, hseg1,
      ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ := ih hV hC
    set B1 := (B.internParseBvar k).1
    set prev := (B.internParseBvar k).2.1
    set seg1 := (B.internParseBvar k).2.2
    have hs := B1.internTermRec_spec hV1 hC1 (r := ⟨2, k + 1, 0, k + 2, 1⟩) (by simp [termRecOk])
    have hfields : (B1.internTermRec ⟨2, k + 1, 0, k + 2, 1⟩).1.forms = B1.forms ∧
        (B1.internTermRec ⟨2, k + 1, 0, k + 2, 1⟩).1.rws = B1.rws ∧
        (B1.internTermRec ⟨2, k + 1, 0, k + 2, 1⟩).1.steps = B1.steps ∧
        (B1.internTermRec ⟨2, k + 1, 0, k + 2, 1⟩).1.parse = B1.parse := by
      unfold DAGBuilder.internTermRec; cases findIdxBy _ B1.terms <;> simp [DAGBuilder.pushTerm]
    obtain ⟨hExt2, hV2, hC2, hi2, htg2, ha12, ha22⟩ := hs
    dsimp only at htg2 ha12 ha22
    have htok := hV2.termOk _ hi2
    rw [termRecOk, List.getElem?_eq_getElem hi2] at htok
    dsimp only at htok
    rw [htg2, ha12] at htok
    simp only [Bool.and_eq_true, beq_iff_eq] at htok
    set B2 := (B1.internTermRec ⟨2, k + 1, 0, k + 2, 1⟩).1
    set idx := (B1.internTermRec ⟨2, k + 1, 0, k + 2, 1⟩).2
    have hseg1' : parseSegOk B2.terms B2.forms seg1 :=
      parseSegOk_prefix hExt2.terms hExt2.forms hseg1
    have h0 : parseRecOk B2.terms B2.forms
        (⟨TOK_BVARS, 1 + seg1.length, idx, 0⟩ :: shiftParseSeg 1 seg1) 0 = true := by
      dsimp only [B1, prev, seg1, B2, idx] at *
      rw [parseRecOk_some List.getElem?_cons_zero]
      dsimp only
      simp only [Nat.zero_add, List.length_cons, shiftParseSeg_length, List.getElem?_eq_getElem hi2,
        List.getElem?_cons_succ, shiftParseSeg_getElem?, List.getElem?_eq_getElem hne1,
        Option.map_some, TOK_BVARS]
      rw [hnode1, getElem?_of_prefix hExt2.terms hi1, List.getElem?_eq_getElem hi1]
      simp [hi2, htg2, ha12, hf01, hend1, htg1, ha11, hne1]; omega
    refine ⟨hExt1.trans hExt2, hV2, hC2, hfields.1.trans hf1, hfields.2.1.trans hr1,
      hfields.2.2.1.trans hs1, hfields.2.2.2.trans hp1,
      ⟨hi2, htg2, ha12, ha22, htok.1.2⟩,
      parseSegOk_cons_unary hseg1' h0,
      ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
    simp [toksOfBvar, shiftParseSeg, List.map_map, ← htoks1]

lemma DAGBuilder.internParseBvar_of_exists {B : DAGBuilder} {k : ℕ}
    (hbvars : ∀ j ≤ k, ∃ i, ∃ _ : i < B.terms.length,
      B.terms[i].tag = 2 ∧ B.terms[i].a1 = j ∧ B.terms[i].a2 = 0) :
    (B.internParseBvar k).1 = B := by
  induction k with
  | zero =>
    dsimp only [DAGBuilder.internParseBvar]
    exact B.internTermRec_of_exists _ (hbvars 0 le_rfl)
  | succ k ih =>
    dsimp only [DAGBuilder.internParseBvar]
    have h1 := ih (fun j hj => hbvars j (Nat.le_succ_of_le hj))
    rw [h1]
    exact B.internTermRec_of_exists _ (hbvars (k + 1) le_rfl)

/-- Intern a closed `ℒₒᵣ` semiterm and construct its relative Polish parse segment. -/
def DAGBuilder.internParseTerm {bv : ℕ} (B : DAGBuilder) :
    ClosedSemiterm ℒₒᵣ bv → DAGBuilder × ℕ × List ParseRec
  | #x => B.internParseBvar x.val
  | &x => Empty.elim x
  | .func (arity := 0) .zero _ =>
    let (B1, idx) := B.internTermRec ⟨0, 0, 0, 0, 1⟩
    (B1, idx, [⟨TOK_ZERO, 1, idx, 0⟩])
  | .func (arity := 0) .one _ =>
    let (B1, idx) := B.internTermRec ⟨1, 0, 0, 0, 1⟩
    (B1, idx, [⟨TOK_ONE, 1, idx, 0⟩])
  | .func (arity := 2) .add v =>
    let (B1, i1, seg1) := B.internParseTerm (v 0)
    let (B2, i2, seg2) := B1.internParseTerm (v 1)
    match B2.terms[i1]?, B2.terms[i2]? with
    | some t1, some t2 =>
      let (B3, idx) := B2.internTermRec ⟨4, i1, i2, max t1.minBv t2.minBv, min t1.pos t2.pos⟩
      (B3, idx, ⟨TOK_ADD, 1 + seg1.length + seg2.length, idx, 0⟩ ::
        (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
    | _, _ => (B2, 0, [])
  | .func (arity := 2) .mul v =>
    let (B1, i1, seg1) := B.internParseTerm (v 0)
    let (B2, i2, seg2) := B1.internParseTerm (v 1)
    match B2.terms[i1]?, B2.terms[i2]? with
    | some t1, some t2 =>
      let (B3, idx) := B2.internTermRec ⟨5, i1, i2, max t1.minBv t2.minBv, min t1.pos t2.pos⟩
      (B3, idx, ⟨TOK_MUL, 1 + seg1.length + seg2.length, idx, 0⟩ ::
        (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
    | _, _ => (B2, 0, [])

lemma DAGBuilder.internParseTerm_spec {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (t : ClosedSemiterm ℒₒᵣ bv) :
    let res := B.internParseTerm t
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.forms = B.forms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    (∃ hi : res.2.1 < res.1.terms.length,
      res.1.terms[res.2.1].minBv ≤ bv ∧ decodeTerm res.1.terms bv res.2.1 = Rew.emb t) ∧
    parseSegOk res.1.terms res.1.forms res.2.2 ∧
    (∃ hne : 0 < res.2.2.length,
      res.2.2[0].isForm = 0 ∧ res.2.2[0].node = res.2.1 ∧
      res.2.2[0].endPos = res.2.2.length) ∧
    res.2.2.map ParseRec.tok = toksOfTerm t := by
  induction t generalizing B with
  | bvar x =>
    dsimp only [DAGBuilder.internParseTerm]
    obtain ⟨hExt, hV', hC', hf, hr, hst, hp, ⟨hi, htg, ha1, _, hmbv⟩, hseg, h0, htoks⟩ :=
      B.internParseBvar_spec hV hC x.val
    refine ⟨hExt, hV', hC', hf, hr, hst, hp, ⟨hi, by have := x.isLt; omega, ?_⟩, hseg, h0, htoks⟩
    rw [decodeTerm_some (List.getElem?_eq_getElem hi), htg, ha1]
    simp [x.isLt]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      dsimp only [DAGBuilder.internParseTerm]
      have hs := B.internTermRec_spec hV hC (r := ⟨0, 0, 0, 0, 1⟩) (by simp [termRecOk])
      have hfields : (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.forms = B.forms ∧
          (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.rws = B.rws ∧
          (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.steps = B.steps ∧
          (B.internTermRec ⟨0, 0, 0, 0, 1⟩).1.parse = B.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt, hV', hC', hi, htg, _, _⟩ := hs
      dsimp only at htg
      have htok := hV'.termOk _ hi
      rw [termRecOk, List.getElem?_eq_getElem hi] at htok; dsimp only at htok
      rw [htg] at htok; simp only [Bool.and_eq_true, beq_iff_eq] at htok
      refine ⟨hExt, hV', hC', hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2,
        ⟨hi, by omega, ?_⟩, ?_, ⟨by simp, rfl, rfl, rfl⟩, rfl⟩
      · rw [decodeTerm_some (List.getElem?_eq_getElem hi), htg]
        simp only [Rew.func]; congr 1; funext j; exact Fin.elim0 j
      · intro j hj; have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp [parseRecOk, TOK_ZERO, hi, htg]
    | 0, .one =>
      dsimp only [DAGBuilder.internParseTerm]
      have hs := B.internTermRec_spec hV hC (r := ⟨1, 0, 0, 0, 1⟩) (by simp [termRecOk])
      have hfields : (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.forms = B.forms ∧
          (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.rws = B.rws ∧
          (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.steps = B.steps ∧
          (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.parse = B.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt, hV', hC', hi, htg, _, _⟩ := hs
      dsimp only at htg
      have htok := hV'.termOk _ hi
      rw [termRecOk, List.getElem?_eq_getElem hi] at htok; dsimp only at htok
      rw [htg] at htok; simp only [Bool.and_eq_true, beq_iff_eq] at htok
      refine ⟨hExt, hV', hC', hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2,
        ⟨hi, by omega, ?_⟩, ?_, ⟨by simp, rfl, rfl, rfl⟩, rfl⟩
      · rw [decodeTerm_some (List.getElem?_eq_getElem hi), htg]
        simp only [Rew.func]; congr 1; funext j; exact Fin.elim0 j
      · intro j hj; have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp [parseRecOk, TOK_ONE, hi, htg]
    | 2, .add =>
      dsimp only [DAGBuilder.internParseTerm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ⟨hi1, hbv1, hdec1⟩, hseg1,
        ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ := ih 0 hV hC
      set B1 := (B.internParseTerm (v 0)).1
      set i1 := (B.internParseTerm (v 0)).2.1
      set seg1 := (B.internParseTerm (v 0)).2.2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ⟨hi2, hbv2, hdec2⟩, hseg2,
        ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ := ih 1 hV1 hC1
      set B2 := (B1.internParseTerm (v 1)).1
      set i2 := (B1.internParseTerm (v 1)).2.1
      set seg2 := (B1.internParseTerm (v 1)).2.2
      have hi1' : i1 < B2.terms.length := lt_of_lt_of_le hi1 hExt2.terms.length_le
      rw [List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
      dsimp only
      let r : TermRec := ⟨4, i1, i2, max B2.terms[i1].minBv B2.terms[i2].minBv,
        min B2.terms[i1].pos B2.terms[i2].pos⟩
      have hrec : termRecOk (B2.terms ++ [r]) B2.terms.length = true := by
        simp only [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero]
        dsimp only [r]
        rw [getElem?_of_prefix (List.prefix_append _ _) hi1',
          getElem?_of_prefix (List.prefix_append _ _) hi2,
          List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
        simp [hi1', hi2]
      have hs := B2.internTermRec_spec hV2 hC2 hrec
      have hfields : (B2.internTermRec r).1.forms = B2.forms ∧
          (B2.internTermRec r).1.rws = B2.rws ∧
          (B2.internTermRec r).1.steps = B2.steps ∧
          (B2.internTermRec r).1.parse = B2.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt3, hV3, hC3, hi3, htg, ha1, ha2⟩ := hs
      dsimp only [r] at htg ha1 ha2
      have htok := hV3.termOk _ hi3
      rw [termRecOk, List.getElem?_eq_getElem hi3] at htok; dsimp only at htok
      rw [htg, ha1, ha2] at htok; simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have hlt1 := htok.1.1; have hlt2 := htok.1.2
      have ht_rest := htok.2
      rw [getElem?_of_prefix hExt3.terms hi1', getElem?_of_prefix hExt3.terms hi2,
        List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2] at ht_rest
      simp only [Bool.and_eq_true, beq_iff_eq] at ht_rest
      have hbv1' : B2.terms[i1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms hi1]; exact hbv1
      set B3 := (B2.internTermRec r).1; set idx := (B2.internTermRec r).2
      have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
        parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
      have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
        parseSegOk_prefix hExt3.terms hExt3.forms hseg2
      have h0 : parseRecOk B3.terms B3.forms
          (⟨TOK_ADD, 1 + seg1.length + seg2.length, idx, 0⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
        parseRecOk_cons_binary_term (Or.inl ⟨rfl, rfl⟩) hi3 htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hfields.1.trans (hf2.trans hf1), hfields.2.1.trans (hr2.trans hr1),
        hfields.2.2.1.trans (hs2.trans hs1), hfields.2.2.2.trans (hp2.trans hp1),
        ⟨hi3, by rw [ht_rest.1]; exact Nat.max_le.mpr ⟨hbv1', hbv2⟩, ?_⟩,
        parseSegOk_cons_binary hseg1' hseg2' h0,
        ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
      · rw [decodeTerm_some (List.getElem?_eq_getElem hi3), htg, ha1, ha2]
        simp only [hlt1, hlt2, ↓reduceDIte, Rew.func]
        rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv i1 hi1,
          decodeTerm_prefix hExt3.terms hV2.termOk bv i2 hi2, hdec1, hdec2]
        congr 1; funext j; fin_cases j <;> rfl
      · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
          toksOfTerm, ← htoks1, ← htoks2]; rfl
    | 2, .mul =>
      dsimp only [DAGBuilder.internParseTerm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ⟨hi1, hbv1, hdec1⟩, hseg1,
        ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ := ih 0 hV hC
      set B1 := (B.internParseTerm (v 0)).1
      set i1 := (B.internParseTerm (v 0)).2.1
      set seg1 := (B.internParseTerm (v 0)).2.2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ⟨hi2, hbv2, hdec2⟩, hseg2,
        ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ := ih 1 hV1 hC1
      set B2 := (B1.internParseTerm (v 1)).1
      set i2 := (B1.internParseTerm (v 1)).2.1
      set seg2 := (B1.internParseTerm (v 1)).2.2
      have hi1' : i1 < B2.terms.length := lt_of_lt_of_le hi1 hExt2.terms.length_le
      rw [List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
      dsimp only
      let r : TermRec := ⟨5, i1, i2, max B2.terms[i1].minBv B2.terms[i2].minBv,
        min B2.terms[i1].pos B2.terms[i2].pos⟩
      have hrec : termRecOk (B2.terms ++ [r]) B2.terms.length = true := by
        simp only [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero]
        dsimp only [r]
        rw [getElem?_of_prefix (List.prefix_append _ _) hi1',
          getElem?_of_prefix (List.prefix_append _ _) hi2,
          List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2]
        simp [hi1', hi2]
      have hs := B2.internTermRec_spec hV2 hC2 hrec
      have hfields : (B2.internTermRec r).1.forms = B2.forms ∧
          (B2.internTermRec r).1.rws = B2.rws ∧
          (B2.internTermRec r).1.steps = B2.steps ∧
          (B2.internTermRec r).1.parse = B2.parse := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      obtain ⟨hExt3, hV3, hC3, hi3, htg, ha1, ha2⟩ := hs
      dsimp only [r] at htg ha1 ha2
      have htok := hV3.termOk _ hi3
      rw [termRecOk, List.getElem?_eq_getElem hi3] at htok; dsimp only at htok
      rw [htg, ha1, ha2] at htok; simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have hlt1 := htok.1.1; have hlt2 := htok.1.2
      have ht_rest := htok.2
      rw [getElem?_of_prefix hExt3.terms hi1', getElem?_of_prefix hExt3.terms hi2,
        List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2] at ht_rest
      simp only [Bool.and_eq_true, beq_iff_eq] at ht_rest
      have hbv1' : B2.terms[i1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms hi1]; exact hbv1
      set B3 := (B2.internTermRec r).1; set idx := (B2.internTermRec r).2
      have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
        parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
      have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
        parseSegOk_prefix hExt3.terms hExt3.forms hseg2
      have h0 : parseRecOk B3.terms B3.forms
          (⟨TOK_MUL, 1 + seg1.length + seg2.length, idx, 0⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
        parseRecOk_cons_binary_term (Or.inr ⟨rfl, rfl⟩) hi3 htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hfields.1.trans (hf2.trans hf1), hfields.2.1.trans (hr2.trans hr1),
        hfields.2.2.1.trans (hs2.trans hs1), hfields.2.2.2.trans (hp2.trans hp1),
        ⟨hi3, by rw [ht_rest.1]; exact Nat.max_le.mpr ⟨hbv1', hbv2⟩, ?_⟩,
        parseSegOk_cons_binary hseg1' hseg2' h0,
        ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
      · rw [decodeTerm_some (List.getElem?_eq_getElem hi3), htg, ha1, ha2]
        simp only [hlt1, hlt2, ↓reduceDIte, Rew.func]
        rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv i1 hi1,
          decodeTerm_prefix hExt3.terms hV2.termOk bv i2 hi2, hdec1, hdec2]
        congr 1; funext j; fin_cases j <;> rfl
      · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
          toksOfTerm, ← htoks1, ← htoks2]; rfl

lemma DAGBuilder.internParseTerm_of_exists {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {t : ClosedSemiterm ℒₒᵣ bv}
    (hbvars : ∀ k ≤ maxBvarTerm t, ∃ i, ∃ _ : i < B.terms.length,
      B.terms[i].tag = 2 ∧ B.terms[i].a1 = k ∧ B.terms[i].a2 = 0)
    {i : ℕ} (hi : i < B.terms.length) (hbv : B.terms[i].minBv ≤ bv)
    (hdec : decodeTerm B.terms bv i = Rew.emb t) :
    (B.internParseTerm t).1 = B ∧ (B.internParseTerm t).2.1 = i := by
  induction t generalizing i with
  | bvar x =>
    have hB : (B.internParseBvar x.val).1 = B :=
      B.internParseBvar_of_exists (fun j hj => hbvars j (le_trans hj (by simp [maxBvarTerm])))
    have hsp := B.internParseTerm_spec hV hC (#x : ClosedSemiterm ℒₒᵣ bv)
    obtain ⟨hExt, hV', hC', _, _, _, _, ⟨hi', hbv', hdec'⟩, _, _, _⟩ := hsp
    have hi_ext : i < (B.internParseTerm #x).1.terms.length := lt_of_lt_of_le hi hExt.terms.length_le
    have hbv_ext : (B.internParseTerm #x).1.terms[i].minBv ≤ bv := by
      rw [getElem_of_prefix hExt.terms hi]; exact hbv
    have hdec_ext : decodeTerm (B.internParseTerm (#x : ClosedSemiterm ℒₒᵣ bv)).1.terms bv i =
        Rew.emb (#x : ClosedSemiterm ℒₒᵣ bv) := by
      rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec
    exact ⟨hB, DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)⟩
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    have htok := hV.termOk i hi
    rw [termRecOk, List.getElem?_eq_getElem hi] at htok; dsimp only at htok
    have hdec_raw := hdec
    rw [decodeTerm_some (List.getElem?_eq_getElem hi)] at hdec
    match ar, f with
    | 0, .zero =>
      simp only [Rew.func] at hdec
      have htag0 : B.terms[i].tag = 0 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        all_goals first
          | rfl
          | cases hdec
          | (simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htok;
             split_ifs at hdec <;> first | cases hdec | omega)
          | (simp at htok)
      rw [htag0] at htok; simp only [Bool.and_eq_true, beq_iff_eq] at htok
      have hB : (B.internParseTerm (.func Language.Zero.zero v)).1 = B :=
        B.internTermRec_of_exists _ ⟨i, hi, htag0, htok.1.1.1, htok.1.1.2⟩
      have hsp := B.internParseTerm_spec hV hC (.func Language.Zero.zero v)
      obtain ⟨hExt, hV', hC', _, _, _, _, ⟨hi', hbv', hdec'⟩, _, _, _⟩ := hsp
      have hi_ext : i < (B.internParseTerm (.func Language.Zero.zero v)).1.terms.length :=
        lt_of_lt_of_le hi hExt.terms.length_le
      have hbv_ext : (B.internParseTerm (.func Language.Zero.zero v)).1.terms[i].minBv ≤ bv := by
        rw [getElem_of_prefix hExt.terms hi]; exact hbv
      have hdec_ext : decodeTerm (B.internParseTerm (.func Language.Zero.zero v)).1.terms bv i =
          Rew.emb (.func Language.Zero.zero v) := by
        rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec_raw
      exact ⟨hB, DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)⟩
    | 0, .one =>
      simp only [Rew.func] at hdec
      have htag1 : B.terms[i].tag = 1 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        all_goals first | rfl | cases hdec | (split_ifs at hdec <;> cases hdec)
      rw [htag1] at htok; simp only [Bool.and_eq_true, beq_iff_eq] at htok
      have hB : (B.internParseTerm (.func Language.One.one v)).1 = B :=
        B.internTermRec_of_exists _ ⟨i, hi, htag1, htok.1.1.1, htok.1.1.2⟩
      have hsp := B.internParseTerm_spec hV hC (.func Language.One.one v)
      obtain ⟨hExt, hV', hC', _, _, _, _, ⟨hi', hbv', hdec'⟩, _, _, _⟩ := hsp
      have hi_ext : i < (B.internParseTerm (.func Language.One.one v)).1.terms.length :=
        lt_of_lt_of_le hi hExt.terms.length_le
      have hbv_ext : (B.internParseTerm (.func Language.One.one v)).1.terms[i].minBv ≤ bv := by
        rw [getElem_of_prefix hExt.terms hi]; exact hbv
      have hdec_ext : decodeTerm (B.internParseTerm (.func Language.One.one v)).1.terms bv i =
          Rew.emb (.func Language.One.one v) := by
        rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec_raw
      exact ⟨hB, DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)⟩
    | 2, .add =>
      simp only [Rew.func] at hdec
      have htag4 : B.terms[i].tag = 4 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        all_goals first | rfl | cases hdec | (split_ifs at hdec <;> cases hdec)
      rw [htag4] at htok hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have ha1 := lt_trans htok.1.1 hi; have ha2 := lt_trans htok.1.2 hi
      have htok2 := htok.2
      rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2] at htok2
      simp only [Bool.and_eq_true, beq_iff_eq] at htok2
      simp only [htok.1.1, htok.1.2, ↓reduceDIte, Semiterm.func.injEq, heq_eq_eq,
        true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.terms[i].a1 = Rew.emb (v 0) := by
        simpa using congrFun hdec.2 0
      have hd1 : decodeTerm B.terms bv B.terms[i].a2 = Rew.emb (v 1) := by
        simpa using congrFun hdec.2 1
      obtain ⟨hB0, hi0⟩ := ih 0 (fun k hk => hbvars k (le_trans hk (by simp [maxBvarTerm])))
        ha1 (by omega) hd0
      obtain ⟨hB1, hi1⟩ := ih 1 (fun k hk => hbvars k (le_trans hk (by simp [maxBvarTerm])))
        ha2 (by omega) hd1
      have hsp := B.internParseTerm_spec hV hC (.func Language.Add.add v)
      have hB : (B.internParseTerm (.func Language.Add.add v)).1 = B := by
        dsimp only [DAGBuilder.internParseTerm]
        rw [hB0, hi0, hB1, hi1, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
        dsimp only
        exact B.internTermRec_of_exists _ ⟨i, hi, htag4, rfl, rfl⟩
      obtain ⟨hExt, hV', hC', _, _, _, _, ⟨hi', hbv', hdec'⟩, _, _, _⟩ := hsp
      have hi_ext : i < (B.internParseTerm (.func Language.Add.add v)).1.terms.length :=
        lt_of_lt_of_le hi hExt.terms.length_le
      have hbv_ext : (B.internParseTerm (.func Language.Add.add v)).1.terms[i].minBv ≤ bv := by
        rw [getElem_of_prefix hExt.terms hi]; exact hbv
      have hdec_ext : decodeTerm (B.internParseTerm (.func Language.Add.add v)).1.terms bv i =
          Rew.emb (.func Language.Add.add v) := by
        rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec_raw
      exact ⟨hB, DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)⟩
    | 2, .mul =>
      simp only [Rew.func] at hdec
      have htag5 : B.terms[i].tag = 5 := by
        rcases htg : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok hdec
        all_goals first | rfl | cases hdec | (split_ifs at hdec <;> cases hdec)
      rw [htag5] at htok hdec
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have ha1 := lt_trans htok.1.1 hi; have ha2 := lt_trans htok.1.2 hi
      have htok2 := htok.2
      rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2] at htok2
      simp only [Bool.and_eq_true, beq_iff_eq] at htok2
      simp only [htok.1.1, htok.1.2, ↓reduceDIte, Semiterm.func.injEq, heq_eq_eq,
        true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.terms[i].a1 = Rew.emb (v 0) := by
        simpa using congrFun hdec.2 0
      have hd1 : decodeTerm B.terms bv B.terms[i].a2 = Rew.emb (v 1) := by
        simpa using congrFun hdec.2 1
      obtain ⟨hB0, hi0⟩ := ih 0 (fun k hk => hbvars k (le_trans hk (by simp [maxBvarTerm])))
        ha1 (by omega) hd0
      obtain ⟨hB1, hi1⟩ := ih 1 (fun k hk => hbvars k (le_trans hk (by simp [maxBvarTerm])))
        ha2 (by omega) hd1
      have hsp := B.internParseTerm_spec hV hC (.func Language.Mul.mul v)
      have hB : (B.internParseTerm (.func Language.Mul.mul v)).1 = B := by
        dsimp only [DAGBuilder.internParseTerm]
        rw [hB0, hi0, hB1, hi1, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
        dsimp only
        exact B.internTermRec_of_exists _ ⟨i, hi, htag5, rfl, rfl⟩
      obtain ⟨hExt, hV', hC', _, _, _, _, ⟨hi', hbv', hdec'⟩, _, _, _⟩ := hsp
      have hi_ext : i < (B.internParseTerm (.func Language.Mul.mul v)).1.terms.length :=
        lt_of_lt_of_le hi hExt.terms.length_le
      have hbv_ext : (B.internParseTerm (.func Language.Mul.mul v)).1.terms[i].minBv ≤ bv := by
        rw [getElem_of_prefix hExt.terms hi]; exact hbv
      have hdec_ext : decodeTerm (B.internParseTerm (.func Language.Mul.mul v)).1.terms bv i =
          Rew.emb (.func Language.Mul.mul v) := by
        rw [decodeTerm_prefix hExt.terms hV.termOk bv i hi]; exact hdec_raw
      exact ⟨hB, DAGBuilder.decodeTerm_inj hV' hC' hi' hi_ext hbv' hbv_ext (hdec'.trans hdec_ext.symm)⟩

/-- Intern a closed `ℒₒᵣ` semisentence and construct its relative Polish parse segment. -/
def DAGBuilder.internParseForm (B : DAGBuilder) :
    {bv : ℕ} → ArithmeticSemisentence bv → DAGBuilder × ℕ × List ParseRec
  | bv, ⊤ =>
    let (B1, idx) := B.internConstForm false bv
    (B1, idx, [⟨TOK_VERUM, 1, idx, 1⟩])
  | bv, ⊥ =>
    let (B1, idx) := B.internConstForm true bv
    (B1, idx, [⟨TOK_FALSUM, 1, idx, 1⟩])
  | bv, .rel (arity := 2) .eq v =>
    let (B1, t1, seg1) := B.internParseTerm (v 0)
    let (B2, t2, seg2) := B1.internParseTerm (v 1)
    let (B3, idx) := B2.internAtomForm 2 t1 t2 bv
    (B3, idx, ⟨TOK_EQ, 1 + seg1.length + seg2.length, idx, 1⟩ ::
      (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
  | bv, .nrel (arity := 2) .eq v =>
    let (B1, t1, seg1) := B.internParseTerm (v 0)
    let (B2, t2, seg2) := B1.internParseTerm (v 1)
    let (B3, idx) := B2.internAtomForm 3 t1 t2 bv
    (B3, idx, ⟨TOK_NEQ, 1 + seg1.length + seg2.length, idx, 1⟩ ::
      (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
  | bv, .rel (arity := 2) .lt v =>
    let (B1, t1, seg1) := B.internParseTerm (v 0)
    let (B2, t2, seg2) := B1.internParseTerm (v 1)
    let (B3, idx) := B2.internAtomForm 4 t1 t2 bv
    (B3, idx, ⟨TOK_LT, 1 + seg1.length + seg2.length, idx, 1⟩ ::
      (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
  | bv, .nrel (arity := 2) .lt v =>
    let (B1, t1, seg1) := B.internParseTerm (v 0)
    let (B2, t2, seg2) := B1.internParseTerm (v 1)
    let (B3, idx) := B2.internAtomForm 5 t1 t2 bv
    (B3, idx, ⟨TOK_NLT, 1 + seg1.length + seg2.length, idx, 1⟩ ::
      (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
  | _, φ ⋏ ψ =>
    let (B1, i1, seg1) := B.internParseForm φ
    let (B2, i2, seg2) := B1.internParseForm ψ
    let (B3, idx) := B2.internBinForm false i1 i2
    (B3, idx, ⟨TOK_AND, 1 + seg1.length + seg2.length, idx, 1⟩ ::
      (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
  | _, φ ⋎ ψ =>
    let (B1, i1, seg1) := B.internParseForm φ
    let (B2, i2, seg2) := B1.internParseForm ψ
    let (B3, idx) := B2.internBinForm true i1 i2
    (B3, idx, ⟨TOK_OR, 1 + seg1.length + seg2.length, idx, 1⟩ ::
      (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2))
  | bv, ∀¹ φ =>
    let (B1, ib, seg1) := B.internParseForm φ
    let (B2, idx) := B1.internQuantForm false ib bv
    (B2, idx, ⟨TOK_ALL, 1 + seg1.length, idx, 1⟩ :: shiftParseSeg 1 seg1)
  | bv, ∃¹ φ =>
    let (B1, ib, seg1) := B.internParseForm φ
    let (B2, idx) := B1.internQuantForm true ib bv
    (B2, idx, ⟨TOK_EXS, 1 + seg1.length, idx, 1⟩ :: shiftParseSeg 1 seg1)

lemma DAGBuilder.internParseForm_spec {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (φ : ArithmeticSemisentence bv)
    (hr : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND) :
    let res := B.internParseForm φ
    B.Extends res.1 ∧ res.1.Valid restrict ∧ res.1.Canon ∧
    res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → bv ≤ res.1.forms[i].bv) ∧
    (∃ hi : res.2.1 < res.1.forms.length,
      res.1.forms[res.2.1].bv = bv ∧
      decodeForm res.1.terms res.1.forms res.2.1 bv = Rew.emb ▹ φ) ∧
    parseSegOk res.1.terms res.1.forms res.2.2 ∧
    (∃ hne : 0 < res.2.2.length,
      res.2.2[0].isForm = 1 ∧ res.2.2[0].node = res.2.1 ∧
      res.2.2[0].endPos = res.2.2.length) ∧
    res.2.2.map ParseRec.tok = toksOfForm φ := by
  induction φ using Semiformula.rec' generalizing B with
  | @hverum bv =>
    dsimp only [DAGBuilder.internParseForm]
    obtain ⟨hExt, hV', hC', _, hrw, hst, hp, _, hnbv, hi, htg, _, _, hbv, hdec⟩ :=
      B.internConstForm_spec hV hC false bv
    refine ⟨hExt, hV', hC', hrw, hst, hp, fun i hi' hge => (hnbv i hi' hge).symm.le,
      ⟨hi, hbv, by simpa using hdec⟩, ?_, ⟨by simp, rfl, rfl, rfl⟩, rfl⟩
    intro j hj; have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [parseRecOk, TOK_VERUM, hi, htg]
  | @hfalsum bv =>
    dsimp only [DAGBuilder.internParseForm]
    obtain ⟨hExt, hV', hC', _, hrw, hst, hp, _, hnbv, hi, htg, _, _, hbv, hdec⟩ :=
      B.internConstForm_spec hV hC true bv
    refine ⟨hExt, hV', hC', hrw, hst, hp, fun i hi' hge => (hnbv i hi' hge).symm.le,
      ⟨hi, hbv, by simpa using hdec⟩, ?_, ⟨by simp, rfl, rfl, rfl⟩, rfl⟩
    intro j hj; have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [parseRecOk, TOK_FALSUM, hi, htg]
  | @hrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ⟨ht1, hbv1, hdec1⟩, hseg1,
        ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      set seg1 := (B.internParseTerm (v 0)).2.2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ⟨ht2, hbv2, hdec2⟩, hseg2,
        ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      set seg2 := (B1.internParseTerm (v 1)).2.2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inl rfl) ht1' ht2 hbv1' hbv2
      set B3 := (B2.internAtomForm 2 t1 t2 bv).1; set idx := (B2.internAtomForm 2 t1 t2 bv).2
      have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
        parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
      have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
        parseSegOk_prefix hExt3.terms hExt3.forms hseg2
      have h0 : parseRecOk B3.terms B3.forms
          (⟨TOK_EQ, 1 + seg1.length + seg2.length, idx, 1⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
        parseRecOk_cons_binary_form (Or.inl ⟨rfl, rfl, rfl⟩) hi htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le,
        ⟨hi, hbv, ?_⟩, parseSegOk_cons_binary hseg1' hseg2' h0,
        ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
      · rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
        simp only [Semiformula.rew_rel_eq_comp]
        rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
          decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
        congr 1; funext j; fin_cases j <;> rfl
      · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
          toksOfForm, ← htoks1, ← htoks2]; rfl
    | 2, .lt =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ⟨ht1, hbv1, hdec1⟩, hseg1,
        ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      set seg1 := (B.internParseTerm (v 0)).2.2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ⟨ht2, hbv2, hdec2⟩, hseg2,
        ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      set seg2 := (B1.internParseTerm (v 1)).2.2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inl rfl))) ht1' ht2 hbv1' hbv2
      set B3 := (B2.internAtomForm 4 t1 t2 bv).1; set idx := (B2.internAtomForm 4 t1 t2 bv).2
      have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
        parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
      have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
        parseSegOk_prefix hExt3.terms hExt3.forms hseg2
      have h0 : parseRecOk B3.terms B3.forms
          (⟨TOK_LT, 1 + seg1.length + seg2.length, idx, 1⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
        parseRecOk_cons_binary_form (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hi htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le,
        ⟨hi, hbv, ?_⟩, parseSegOk_cons_binary hseg1' hseg2' h0,
        ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
      · rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
        simp only [Semiformula.rew_rel_eq_comp]
        rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
          decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
        congr 1; funext j; fin_cases j <;> rfl
      · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
          toksOfForm, ← htoks1, ← htoks2]; rfl
  | @hnrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ⟨ht1, hbv1, hdec1⟩, hseg1,
        ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      set seg1 := (B.internParseTerm (v 0)).2.2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ⟨ht2, hbv2, hdec2⟩, hseg2,
        ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      set seg2 := (B1.internParseTerm (v 1)).2.2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inl rfl)) ht1' ht2 hbv1' hbv2
      set B3 := (B2.internAtomForm 3 t1 t2 bv).1; set idx := (B2.internAtomForm 3 t1 t2 bv).2
      have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
        parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
      have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
        parseSegOk_prefix hExt3.terms hExt3.forms hseg2
      have h0 : parseRecOk B3.terms B3.forms
          (⟨TOK_NEQ, 1 + seg1.length + seg2.length, idx, 1⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
        parseRecOk_cons_binary_form (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hi htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le,
        ⟨hi, hbv, ?_⟩, parseSegOk_cons_binary hseg1' hseg2' h0,
        ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
      · rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
        simp only [Semiformula.rew_nrel_eq_comp]
        rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
          decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
        congr 1; funext j; fin_cases j <;> rfl
      · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
          toksOfForm, ← htoks1, ← htoks2]; rfl
    | 2, .lt =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, hr1, hs1, hp1, ⟨ht1, hbv1, hdec1⟩, hseg1,
        ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      set seg1 := (B.internParseTerm (v 0)).2.2
      obtain ⟨hExt2, hV2, hC2, hf2, hr2, hs2, hp2, ⟨ht2, hbv2, hdec2⟩, hseg2,
        ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      set seg2 := (B1.internParseTerm (v 1)).2.2
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv, hi, htg, ha1, ha2, hbv⟩ :=
        B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inr rfl))) ht1' ht2 hbv1' hbv2
      set B3 := (B2.internAtomForm 5 t1 t2 bv).1; set idx := (B2.internAtomForm 5 t1 t2 bv).2
      have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
        parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
      have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
        parseSegOk_prefix hExt3.terms hExt3.forms hseg2
      have h0 : parseRecOk B3.terms B3.forms
          (⟨TOK_NLT, 1 + seg1.length + seg2.length, idx, 1⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
        parseRecOk_cons_binary_form (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) hi htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
      refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
        hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        fun i hi' hge => (hnbv i hi' (by rw [hf2, hf1]; exact hge)).symm.le,
        ⟨hi, hbv, ?_⟩, parseSegOk_cons_binary hseg1' hseg2' h0,
        ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
      · rw [decodeForm_some (List.getElem?_eq_getElem hi), htg, ha1, ha2]
        simp only [Semiformula.rew_nrel_eq_comp]
        rw [decodeTerm_prefix (hExt2.terms.trans hExt3.terms) hV1.termOk bv t1 ht1,
          decodeTerm_prefix hExt3.terms hV2.termOk bv t2 ht2, hdec1, hdec2]
        congr 1; funext j; fin_cases j <;> rfl
      · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
          toksOfForm, ← htoks1, ← htoks2]; rfl
  | @hand bv φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internParseForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, ⟨hi1, hbv1, hdec1⟩, hseg1,
      ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ :=
      ihφ hV hC (fun h => le_trans (bpRank_and_left_le φ ψ) (hr h))
    set B1 := (B.internParseForm φ).1; set i1 := (B.internParseForm φ).2.1
    set seg1 := (B.internParseForm φ).2.2
    obtain ⟨hExt2, hV2, hC2, hr2, hs2, hp2, hnbv2, ⟨hi2, hbv2, hdec2⟩, hseg2,
      ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ :=
      ihψ hV1 hC1 (fun h => le_trans (bpRank_and_right_le φ ψ) (hr h))
    set B2 := (B1.internParseForm ψ).1; set i2 := (B1.internParseForm ψ).2.1
    set seg2 := (B1.internParseForm ψ).2.2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hi1 hExt2.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by rw [getElem_of_prefix hExt2.forms hi1]; exact hbv1
    obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv3, hi3, htg, ha1, ha2, hbv3, hdec3⟩ :=
      B2.internBinForm_spec hV2 hC2 false hi1' hi2 (hbv1'.trans hbv2.symm)
    rw [hbv1'] at hnbv3 hbv3 hdec3
    set B3 := (B2.internBinForm false i1 i2).1; set idx := (B2.internBinForm false i1 i2).2
    have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
      parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
    have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
      parseSegOk_prefix hExt3.terms hExt3.forms hseg2
    have h0 : parseRecOk B3.terms B3.forms
        (⟨TOK_AND, 1 + seg1.length + seg2.length, idx, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
      parseRecOk_cons_binary_form (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) hi3 htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
    refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
      hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
      ?_, ⟨hi3, hbv3, ?_⟩, parseSegOk_cons_binary hseg1' hseg2' h0,
      ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
    · intro i hi' hge
      by_cases hlt2 : i < B2.forms.length
      · rw [getElem_of_prefix hExt3.forms hlt2]
        by_cases hlt1 : i < B1.forms.length
        · rw [getElem_of_prefix hExt2.forms hlt1]; exact hnbv1 i hlt1 hge
        · exact hnbv2 i hlt2 (by omega)
      · exact (hnbv3 i hi' (by omega)).symm.le
    · rw [hdec3, decodeForm_prefix hExt2.terms hExt2.forms hV1.termOk hV1.formOk i1 hi1, hdec1, hdec2]
      simp
    · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
        toksOfForm, ← htoks1, ← htoks2]; rfl
  | @hor bv φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internParseForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, ⟨hi1, hbv1, hdec1⟩, hseg1,
      ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ :=
      ihφ hV hC (fun h => le_trans (bpRank_or_left_le φ ψ) (hr h))
    set B1 := (B.internParseForm φ).1; set i1 := (B.internParseForm φ).2.1
    set seg1 := (B.internParseForm φ).2.2
    obtain ⟨hExt2, hV2, hC2, hr2, hs2, hp2, hnbv2, ⟨hi2, hbv2, hdec2⟩, hseg2,
      ⟨hne2, hf02, hnode2, hend2⟩, htoks2⟩ :=
      ihψ hV1 hC1 (fun h => le_trans (bpRank_or_right_le φ ψ) (hr h))
    set B2 := (B1.internParseForm ψ).1; set i2 := (B1.internParseForm ψ).2.1
    set seg2 := (B1.internParseForm ψ).2.2
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hi1 hExt2.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by rw [getElem_of_prefix hExt2.forms hi1]; exact hbv1
    obtain ⟨hExt3, hV3, hC3, _, hr3, hs3, hp3, _, hnbv3, hi3, htg, ha1, ha2, hbv3, hdec3⟩ :=
      B2.internBinForm_spec hV2 hC2 true hi1' hi2 (hbv1'.trans hbv2.symm)
    rw [hbv1'] at hnbv3 hbv3 hdec3
    set B3 := (B2.internBinForm true i1 i2).1; set idx := (B2.internBinForm true i1 i2).2
    have hseg1' : parseSegOk B3.terms B3.forms seg1 :=
      parseSegOk_prefix (hExt2.terms.trans hExt3.terms) (hExt2.forms.trans hExt3.forms) hseg1
    have hseg2' : parseSegOk B3.terms B3.forms seg2 :=
      parseSegOk_prefix hExt3.terms hExt3.forms hseg2
    have h0 : parseRecOk B3.terms B3.forms
        (⟨TOK_OR, 1 + seg1.length + seg2.length, idx, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) 0 = true :=
      parseRecOk_cons_binary_form (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) hi3 htg ha1 ha2 hne1 hf01 hnode1 hend1 hne2 hf02 hnode2 hend2
    refine ⟨(hExt1.trans hExt2).trans hExt3, hV3, hC3,
      hr3.trans (hr2.trans hr1), hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
      ?_, ⟨hi3, hbv3, ?_⟩, parseSegOk_cons_binary hseg1' hseg2' h0,
      ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
    · intro i hi' hge
      by_cases hlt2 : i < B2.forms.length
      · rw [getElem_of_prefix hExt3.forms hlt2]
        by_cases hlt1 : i < B1.forms.length
        · rw [getElem_of_prefix hExt2.forms hlt1]; exact hnbv1 i hlt1 hge
        · exact hnbv2 i hlt2 (by omega)
      · exact (hnbv3 i hi' (by omega)).symm.le
    · rw [hdec3, decodeForm_prefix hExt2.terms hExt2.forms hV1.termOk hV1.formOk i1 hi1, hdec1, hdec2]
      simp
    · simp only [List.map_cons, List.map_append, shiftParseSeg, List.map_map,
        toksOfForm, ← htoks1, ← htoks2]; rfl
  | @hall bv φ ih =>
    dsimp only [DAGBuilder.internParseForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, ⟨hib, hbvb, hdecb⟩, hseg1,
      ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ :=
      ih hV hC (fun h => le_trans (bpRank_all_body_le φ) (hr h))
    set B1 := (B.internParseForm φ).1; set ib := (B.internParseForm φ).2.1
    set seg1 := (B.internParseForm φ).2.2
    obtain ⟨hExt2, hV2, hC2, _, hr2, hs2, hp2, _, hnbv2, hi, htg, ha1, _, hbv', hdec⟩ :=
      B1.internQuantForm_spec hV1 hC1 false hib hbvb (by
        intro h; rw [hdecb]
        have h' := le_trans (bpRank_rew_le (Rew.emb : Rew ℒₒᵣ Empty bv ℕ bv) (∀¹ φ)) (hr h)
        simpa [Rewriting.app_all, Rew.q_emb] using h')
    set B2 := (B1.internQuantForm false ib bv).1; set idx := (B1.internQuantForm false ib bv).2
    have hseg1' : parseSegOk B2.terms B2.forms seg1 :=
      parseSegOk_prefix hExt2.terms hExt2.forms hseg1
    have h0 : parseRecOk B2.terms B2.forms
        (⟨TOK_ALL, 1 + seg1.length, idx, 1⟩ :: shiftParseSeg 1 seg1) 0 = true := by
      dsimp only [B1, ib, seg1, B2, idx] at *
      rw [parseRecOk_some List.getElem?_cons_zero]
      dsimp only
      simp only [Nat.zero_add, List.length_cons, shiftParseSeg_length, List.getElem?_eq_getElem hi,
        List.getElem?_cons_succ, shiftParseSeg_getElem?, List.getElem?_eq_getElem hne1,
        Option.map_some, TOK_ALL]
      simp [hi, htg, ha1, hf01, hnode1, hend1, hne1]; omega
    refine ⟨hExt1.trans hExt2, hV2, hC2, hr2.trans hr1, hs2.trans hs1, hp2.trans hp1,
      ?_, ⟨hi, hbv', ?_⟩, parseSegOk_cons_unary hseg1' h0,
      ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
    · intro i hi' hge
      by_cases hlt1 : i < B1.forms.length
      · rw [getElem_of_prefix hExt2.forms hlt1]
        exact le_trans (Nat.le_succ _) (hnbv1 i hlt1 hge)
      · exact (hnbv2 i hi' (by omega)).symm.le
    · simpa [hdecb, Rewriting.app_all, Rew.q_emb] using hdec
    · simp only [List.map_cons, shiftParseSeg, List.map_map, toksOfForm, ← htoks1]; rfl
  | @hexs bv φ ih =>
    dsimp only [DAGBuilder.internParseForm]
    obtain ⟨hExt1, hV1, hC1, hr1, hs1, hp1, hnbv1, ⟨hib, hbvb, hdecb⟩, hseg1,
      ⟨hne1, hf01, hnode1, hend1⟩, htoks1⟩ :=
      ih hV hC (fun h => le_trans (bpRank_exs_body_le φ) (hr h))
    set B1 := (B.internParseForm φ).1; set ib := (B.internParseForm φ).2.1
    set seg1 := (B.internParseForm φ).2.2
    obtain ⟨hExt2, hV2, hC2, _, hr2, hs2, hp2, _, hnbv2, hi, htg, ha1, _, hbv', hdec⟩ :=
      B1.internQuantForm_spec hV1 hC1 true hib hbvb (by
        intro h; rw [hdecb]
        have h' := le_trans (bpRank_rew_le (Rew.emb : Rew ℒₒᵣ Empty bv ℕ bv) (∃¹ φ)) (hr h)
        simpa [Rewriting.app_exs, Rew.q_emb] using h')
    set B2 := (B1.internQuantForm true ib bv).1; set idx := (B1.internQuantForm true ib bv).2
    have hseg1' : parseSegOk B2.terms B2.forms seg1 :=
      parseSegOk_prefix hExt2.terms hExt2.forms hseg1
    have h0 : parseRecOk B2.terms B2.forms
        (⟨TOK_EXS, 1 + seg1.length, idx, 1⟩ :: shiftParseSeg 1 seg1) 0 = true := by
      dsimp only [B1, ib, seg1, B2, idx] at *
      rw [parseRecOk_some List.getElem?_cons_zero]
      dsimp only
      simp only [Nat.zero_add, List.length_cons, shiftParseSeg_length, List.getElem?_eq_getElem hi,
        List.getElem?_cons_succ, shiftParseSeg_getElem?, List.getElem?_eq_getElem hne1,
        Option.map_some, TOK_EXS]
      simp [hi, htg, ha1, hf01, hnode1, hend1, hne1]; omega
    refine ⟨hExt1.trans hExt2, hV2, hC2, hr2.trans hr1, hs2.trans hs1, hp2.trans hp1,
      ?_, ⟨hi, hbv', ?_⟩, parseSegOk_cons_unary hseg1' h0,
      ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩, ?_⟩
    · intro i hi' hge
      by_cases hlt1 : i < B1.forms.length
      · rw [getElem_of_prefix hExt2.forms hlt1]
        exact le_trans (Nat.le_succ _) (hnbv1 i hlt1 hge)
      · exact (hnbv2 i hi' (by omega)).symm.le
    · simpa [hdecb, Rewriting.app_exs, Rew.q_emb] using hdec
    · simp only [List.map_cons, shiftParseSeg, List.map_map, toksOfForm, ← htoks1]; rfl

/-- If `φ` and its bound variables `0..maxBvar φ` already exist in `B`, `internParseForm`
leaves `B` completely unchanged (`B' = B`) and returns its existing form index. -/
lemma DAGBuilder.internParseForm_of_exists {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {φ : ArithmeticSemisentence bv}
    (hbvars : ∀ k ≤ maxBvar φ, ∃ i, ∃ _ : i < B.terms.length,
      B.terms[i].tag = 2 ∧ B.terms[i].a1 = k ∧ B.terms[i].a2 = 0)
    {i : ℕ} (hi : i < B.forms.length) (hbv : B.forms[i].bv = bv)
    (hdec : decodeForm B.terms B.forms i bv = Rew.emb ▹ φ) :
    (B.internParseForm φ).1 = B ∧ (B.internParseForm φ).2.1 = i := by
  induction φ using Semiformula.rec' generalizing i with
  | @hverum bv =>
    have h := B.internForm_of_exists hV hC hi hbv (by simpa using hdec)
    simpa [DAGBuilder.internParseForm, DAGBuilder.internForm] using
      And.intro (congrArg Prod.fst h) (congrArg Prod.snd h)
  | @hfalsum bv =>
    have h := B.internForm_of_exists hV hC hi hbv (by simpa using hdec)
    simpa [DAGBuilder.internParseForm, DAGBuilder.internForm] using
      And.intro (congrArg Prod.fst h) (congrArg Prod.snd h)
  | @hrel bv ar r v =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs; dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    simp only [Semiformula.rew_rel_eq_comp] at hdec
    match ar, r with
    | 2, .eq =>
      have htag2 : B.forms[i].tag = 2 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag2] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = Rew.emb (v 0) := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = Rew.emb (v 1) := by simpa using congrFun hdec 1
      obtain ⟨hB0, hi0⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht1 (by omega) hd0
      obtain ⟨hB1, hi1⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht2 (by omega) hd1
      dsimp only [DAGBuilder.internParseForm]
      rw [hB0, hi0, hB1, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      have hEq := B.internFormPair_eq_of_exists hC
        ⟨2, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length + 1, 0, 0⟩
        ⟨3, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length, 0, 0⟩ hi htag2 rfl rfl hbv
      exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
    | 2, .lt =>
      have htag4 : B.forms[i].tag = 4 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag4] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = Rew.emb (v 0) := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = Rew.emb (v 1) := by simpa using congrFun hdec 1
      obtain ⟨hB0, hi0⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht1 (by omega) hd0
      obtain ⟨hB1, hi1⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht2 (by omega) hd1
      dsimp only [DAGBuilder.internParseForm]
      rw [hB0, hi0, hB1, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      have hEq := B.internFormPair_eq_of_exists hC
        ⟨4, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length + 1, 0, 0⟩
        ⟨5, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length, 0, 0⟩ hi htag4 rfl rfl hbv
      exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  | @hnrel bv ar r v =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs; dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    simp only [Semiformula.rew_nrel_eq_comp] at hdec
    match ar, r with
    | 2, .eq =>
      have htag3 : B.forms[i].tag = 3 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag3] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = Rew.emb (v 0) := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = Rew.emb (v 1) := by simpa using congrFun hdec 1
      obtain ⟨hB0, hi0⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht1 (by omega) hd0
      obtain ⟨hB1, hi1⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht2 (by omega) hd1
      dsimp only [DAGBuilder.internParseForm]
      rw [hB0, hi0, hB1, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      have hEq := B.internFormPair_eq_of_exists hC
        ⟨3, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length + 1, 0, 0⟩
        ⟨2, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length, 0, 0⟩ hi htag3 rfl rfl hbv
      exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
    | 2, .lt =>
      have htag5 : B.forms[i].tag = 5 := by
        rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs hdec
        all_goals first | rfl | cases hdec | split_ifs at hdec
      rw [htag5] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
      have ht1 := hfs.2.1.1.1.1; have ht2 := hfs.2.1.1.1.2
      have hfs2 := hfs.2.2
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2] at hfs2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs2
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdec
      have hd0 : decodeTerm B.terms bv B.forms[i].a1 = Rew.emb (v 0) := by simpa using congrFun hdec 0
      have hd1 : decodeTerm B.terms bv B.forms[i].a2 = Rew.emb (v 1) := by simpa using congrFun hdec 1
      obtain ⟨hB0, hi0⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht1 (by omega) hd0
      obtain ⟨hB1, hi1⟩ := B.internParseTerm_of_exists hV hC
        (fun k hk => hbvars k (le_trans hk (by simp [maxBvar]))) ht2 (by omega) hd1
      dsimp only [DAGBuilder.internParseForm]
      rw [hB0, hi0, hB1, hi1]
      dsimp only [DAGBuilder.internAtomForm]
      have hEq := B.internFormPair_eq_of_exists hC
        ⟨5, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length + 1, 0, 0⟩
        ⟨4, B.forms[i].a1, B.forms[i].a2, bv, B.forms.length, 0, 0⟩ hi htag5 rfl rfl hbv
      exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  | @hand bv φ ψ ihφ ihψ =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs; dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    simp only [LogicalConnective.HomClass.map_and] at hdec
    have htag6 : B.forms[i].tag = 6 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag6] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 := lt_trans hfs.2.1.1 hi; have h2 := lt_trans hfs.2.1.2 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hfs2
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, hfs.2.1.2, ↓reduceDIte, Semiformula.and_inj] at hdec
    obtain ⟨hB1, hi1⟩ := ihφ (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      h1 (hfs2.1.1.1.trans hbv) hdec.1
    obtain ⟨hB2, hi2⟩ := ihψ (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      h2 (hfs2.1.1.2.trans hbv) hdec.2
    dsimp only [DAGBuilder.internParseForm]
    rw [hB1, hi1, hB2, hi2]
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Bool.false_eq_true, ↓reduceIte]
    rw [B.internFormPair_eq_of_exists hC _ _ hi (by exact htag6) (by rfl) (by rfl) (by exact hfs2.1.1.1.symm)]
    exact ⟨rfl, rfl⟩
  | @hor bv φ ψ ihφ ihψ =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs; dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    simp only [LogicalConnective.HomClass.map_or] at hdec
    have htag7 : B.forms[i].tag = 7 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag7] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have h1 := lt_trans hfs.2.1.1 hi; have h2 := lt_trans hfs.2.1.2 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hfs2
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, hfs.2.1.2, ↓reduceDIte, Semiformula.or_inj] at hdec
    obtain ⟨hB1, hi1⟩ := ihφ (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      h1 (hfs2.1.1.1.trans hbv) hdec.1
    obtain ⟨hB2, hi2⟩ := ihψ (fun k hk => hbvars k (le_trans hk (by simp [maxBvar])))
      h2 (hfs2.1.1.2.trans hbv) hdec.2
    dsimp only [DAGBuilder.internParseForm]
    rw [hB1, hi1, hB2, hi2]
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      ↓reduceIte]
    rw [B.internFormPair_eq_of_exists hC _ _ hi (by exact htag7) (by rfl) (by rfl) (by exact hfs2.1.1.1.symm)]
    exact ⟨rfl, rfl⟩
  | @hall bv φ ih =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs; dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    simp only [Rewriting.app_all, Rew.q_emb] at hdec
    have htag8 : B.forms[i].tag = 8 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag8] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    have hb := lt_trans hfs.2.1.1 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem hb] at hfs2; simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, ↓reduceDIte, Semiformula.all_inj] at hdec
    obtain ⟨hB1, hi1⟩ := ih (fun k hk => hbvars k (by simpa [maxBvar] using hk)) hb (by omega) hdec
    dsimp only [DAGBuilder.internParseForm]
    rw [hB1, hi1]
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb,
      Bool.false_eq_true, ↓reduceIte]
    rw [B.internFormPair_eq_of_exists hC _ _ hi (by exact htag8) (by rfl) (by exact hfs.2.1.2) (by exact hbv)]
    exact ⟨rfl, rfl⟩
  | @hexs bv φ ih =>
    have hfs := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hfs; dsimp only at hfs
    rw [decodeForm_some (List.getElem?_eq_getElem hi)] at hdec
    simp only [Rewriting.app_exs, Rew.q_emb] at hdec
    have htag9 : B.forms[i].tag = 9 := by
      rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs hdec
      all_goals first | rfl | cases hdec | split_ifs at hdec
    rw [htag9] at hfs hdec; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    have hb := lt_trans hfs.2.1.1 hi
    have hfs2 := hfs.2.2
    rw [List.getElem?_eq_getElem hb] at hfs2; simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
    simp only [hfs.2.1.1, ↓reduceDIte, Semiformula.exs_inj] at hdec
    obtain ⟨hB1, hi1⟩ := ih (fun k hk => hbvars k (by simpa [maxBvar] using hk)) hb (by omega) hdec
    dsimp only [DAGBuilder.internParseForm]
    rw [hB1, hi1]
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb, ↓reduceIte]
    rw [B.internFormPair_eq_of_exists hC _ _ hi (by exact htag9) (by rfl) (by exact hfs.2.1.2) (by exact hbv)]
    exact ⟨rfl, rfl⟩

lemma DAGBuilder.internParseForm_forms_of_exists {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (φ : ArithmeticSemisentence bv)
    (hr : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND)
    {k : ℕ} (hk : k < B.forms.length) (hbvk : B.forms[k].bv = bv)
    (hdeck : decodeForm B.terms B.forms k bv = Rew.emb ▹ φ) :
    (B.internParseForm φ).1.forms = B.forms ∧ (B.internParseForm φ).2.1 = k := by
  induction φ using Semiformula.rec' generalizing B k with
  | @hverum m =>
    have h := B.internForm_of_exists hV hC hk hbvk (by simpa using hdeck)
    exact ⟨by simpa [DAGBuilder.internParseForm, DAGBuilder.internForm] using congrArg (fun p => p.1.forms) h,
      by simpa [DAGBuilder.internParseForm, DAGBuilder.internForm] using congrArg Prod.snd h⟩
  | @hfalsum m =>
    have h := B.internForm_of_exists hV hC hk hbvk (by simpa using hdeck)
    exact ⟨by simpa [DAGBuilder.internParseForm, DAGBuilder.internForm] using congrArg (fun p => p.1.forms) h,
      by simpa [DAGBuilder.internParseForm, DAGBuilder.internForm] using congrArg Prod.snd h⟩
  | @hrel m ar r v =>
    have hfs₀ := hV.formOk k hk
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hk] at hfs₀; dsimp only at hfs₀
    rw [decodeForm_some (List.getElem?_eq_getElem hk)] at hdeck
    simp only [Semiformula.rew_rel_eq_comp] at hdeck
    match ar, r with
    | 2, .eq =>
      have ht2 : B.forms[k].tag = 2 := by
        rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs₀ hdeck
        all_goals first | rfl | cases hdeck | split_ifs at hdeck
      rw [ht2] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₀
      have hta := hfs₀.2.1.1.1.1; have htb := hfs₀.2.1.1.1.2
      have hfs₂ := hfs₀.2.2
      rw [List.getElem?_eq_getElem hta, List.getElem?_eq_getElem htb] at hfs₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₂
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdeck
      have hd0 : decodeTerm B.terms m B.forms[k].a1 = Rew.emb (v 0) := by simpa using congrFun hdeck 0
      have hd1 : decodeTerm B.terms m B.forms[k].a2 = Rew.emb (v 1) := by simpa using congrFun hdeck 1
      obtain ⟨hE1, hV₁, hC₁, hf₁, _, _, _, ⟨hi₁, hbv₁, hdec₁⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B₁ := (B.internParseTerm (v 0)).1
      have hi₁_eq : (B.internParseTerm (v 0)).2.1 = B.forms[k].a1 :=
        DAGBuilder.decodeTerm_inj hV₁ hC₁ hi₁ (lt_of_lt_of_le hta hE1.terms.length_le) hbv₁
          (by rw [getElem_of_prefix hE1.terms hta]; omega)
          (hdec₁.trans (by rw [decodeTerm_prefix hE1.terms hV.termOk m _ hta]; exact hd0.symm))
      obtain ⟨hE2, hV₂, hC₂, hf₂, _, _, _, ⟨hi₂, hbv₂, hdec₂⟩, _, _, _⟩ := B₁.internParseTerm_spec hV₁ hC₁ (v 1)
      set B₂ := (B₁.internParseTerm (v 1)).1
      have hi₂_eq : (B₁.internParseTerm (v 1)).2.1 = B.forms[k].a2 :=
        DAGBuilder.decodeTerm_inj hV₂ hC₂ hi₂ (lt_of_lt_of_le htb (hE1.terms.trans hE2.terms).length_le) hbv₂
          (by rw [getElem_of_prefix (hE1.terms.trans hE2.terms) htb]; omega)
          (hdec₂.trans (by rw [decodeTerm_prefix (hE1.terms.trans hE2.terms) hV.termOk m _ htb]; exact hd1.symm))
      dsimp only [DAGBuilder.internParseForm]
      rw [hi₁_eq, hi₂_eq]
      change ((B₂.internAtomForm 2 B.forms[k].a1 B.forms[k].a2 m).1.forms = B.forms) ∧
        (B₂.internAtomForm 2 B.forms[k].a1 B.forms[k].a2 m).2 = k
      dsimp only [DAGBuilder.internAtomForm]
      rw [B₂.internFormPair_eq_of_exists hC₂ _ _ (by rw [hf₂, hf₁]; exact hk)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact ht2)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact hbvk)]
      exact ⟨hf₂.trans hf₁, rfl⟩
    | 2, .lt =>
      have ht4 : B.forms[k].tag = 4 := by
        rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs₀ hdeck
        all_goals first | rfl | cases hdeck | split_ifs at hdeck
      rw [ht4] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₀
      have hta := hfs₀.2.1.1.1.1; have htb := hfs₀.2.1.1.1.2
      have hfs₂ := hfs₀.2.2
      rw [List.getElem?_eq_getElem hta, List.getElem?_eq_getElem htb] at hfs₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₂
      simp only [Semiformula.rel.injEq, heq_eq_eq, true_and] at hdeck
      have hd0 : decodeTerm B.terms m B.forms[k].a1 = Rew.emb (v 0) := by simpa using congrFun hdeck 0
      have hd1 : decodeTerm B.terms m B.forms[k].a2 = Rew.emb (v 1) := by simpa using congrFun hdeck 1
      obtain ⟨hE1, hV₁, hC₁, hf₁, _, _, _, ⟨hi₁, hbv₁, hdec₁⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B₁ := (B.internParseTerm (v 0)).1
      have hi₁_eq : (B.internParseTerm (v 0)).2.1 = B.forms[k].a1 :=
        DAGBuilder.decodeTerm_inj hV₁ hC₁ hi₁ (lt_of_lt_of_le hta hE1.terms.length_le) hbv₁
          (by rw [getElem_of_prefix hE1.terms hta]; omega)
          (hdec₁.trans (by rw [decodeTerm_prefix hE1.terms hV.termOk m _ hta]; exact hd0.symm))
      obtain ⟨hE2, hV₂, hC₂, hf₂, _, _, _, ⟨hi₂, hbv₂, hdec₂⟩, _, _, _⟩ := B₁.internParseTerm_spec hV₁ hC₁ (v 1)
      set B₂ := (B₁.internParseTerm (v 1)).1
      have hi₂_eq : (B₁.internParseTerm (v 1)).2.1 = B.forms[k].a2 :=
        DAGBuilder.decodeTerm_inj hV₂ hC₂ hi₂ (lt_of_lt_of_le htb (hE1.terms.trans hE2.terms).length_le) hbv₂
          (by rw [getElem_of_prefix (hE1.terms.trans hE2.terms) htb]; omega)
          (hdec₂.trans (by rw [decodeTerm_prefix (hE1.terms.trans hE2.terms) hV.termOk m _ htb]; exact hd1.symm))
      dsimp only [DAGBuilder.internParseForm]
      rw [hi₁_eq, hi₂_eq]
      change ((B₂.internAtomForm 4 B.forms[k].a1 B.forms[k].a2 m).1.forms = B.forms) ∧
        (B₂.internAtomForm 4 B.forms[k].a1 B.forms[k].a2 m).2 = k
      dsimp only [DAGBuilder.internAtomForm]
      rw [B₂.internFormPair_eq_of_exists hC₂ _ _ (by rw [hf₂, hf₁]; exact hk)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact ht4)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact hbvk)]
      exact ⟨hf₂.trans hf₁, rfl⟩
  | @hnrel m ar r v =>
    have hfs₀ := hV.formOk k hk
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hk] at hfs₀; dsimp only at hfs₀
    rw [decodeForm_some (List.getElem?_eq_getElem hk)] at hdeck
    simp only [Semiformula.rew_nrel_eq_comp] at hdeck
    match ar, r with
    | 2, .eq =>
      have ht3 : B.forms[k].tag = 3 := by
        rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs₀ hdeck
        all_goals first | rfl | cases hdeck | split_ifs at hdeck
      rw [ht3] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₀
      have hta := hfs₀.2.1.1.1.1; have htb := hfs₀.2.1.1.1.2
      have hfs₂ := hfs₀.2.2
      rw [List.getElem?_eq_getElem hta, List.getElem?_eq_getElem htb] at hfs₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₂
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdeck
      have hd0 : decodeTerm B.terms m B.forms[k].a1 = Rew.emb (v 0) := by simpa using congrFun hdeck 0
      have hd1 : decodeTerm B.terms m B.forms[k].a2 = Rew.emb (v 1) := by simpa using congrFun hdeck 1
      obtain ⟨hE1, hV₁, hC₁, hf₁, _, _, _, ⟨hi₁, hbv₁, hdec₁⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B₁ := (B.internParseTerm (v 0)).1
      have hi₁_eq : (B.internParseTerm (v 0)).2.1 = B.forms[k].a1 :=
        DAGBuilder.decodeTerm_inj hV₁ hC₁ hi₁ (lt_of_lt_of_le hta hE1.terms.length_le) hbv₁
          (by rw [getElem_of_prefix hE1.terms hta]; omega)
          (hdec₁.trans (by rw [decodeTerm_prefix hE1.terms hV.termOk m _ hta]; exact hd0.symm))
      obtain ⟨hE2, hV₂, hC₂, hf₂, _, _, _, ⟨hi₂, hbv₂, hdec₂⟩, _, _, _⟩ := B₁.internParseTerm_spec hV₁ hC₁ (v 1)
      set B₂ := (B₁.internParseTerm (v 1)).1
      have hi₂_eq : (B₁.internParseTerm (v 1)).2.1 = B.forms[k].a2 :=
        DAGBuilder.decodeTerm_inj hV₂ hC₂ hi₂ (lt_of_lt_of_le htb (hE1.terms.trans hE2.terms).length_le) hbv₂
          (by rw [getElem_of_prefix (hE1.terms.trans hE2.terms) htb]; omega)
          (hdec₂.trans (by rw [decodeTerm_prefix (hE1.terms.trans hE2.terms) hV.termOk m _ htb]; exact hd1.symm))
      dsimp only [DAGBuilder.internParseForm]
      rw [hi₁_eq, hi₂_eq]
      change ((B₂.internAtomForm 3 B.forms[k].a1 B.forms[k].a2 m).1.forms = B.forms) ∧
        (B₂.internAtomForm 3 B.forms[k].a1 B.forms[k].a2 m).2 = k
      dsimp only [DAGBuilder.internAtomForm]
      rw [B₂.internFormPair_eq_of_exists hC₂ _ _ (by rw [hf₂, hf₁]; exact hk)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact ht3)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact hbvk)]
      exact ⟨hf₂.trans hf₁, rfl⟩
    | 2, .lt =>
      have ht5 : B.forms[k].tag = 5 := by
        rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [ht] at hfs₀ hdeck
        all_goals first | rfl | cases hdeck | split_ifs at hdeck
      rw [ht5] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₀
      have hta := hfs₀.2.1.1.1.1; have htb := hfs₀.2.1.1.1.2
      have hfs₂ := hfs₀.2.2
      rw [List.getElem?_eq_getElem hta, List.getElem?_eq_getElem htb] at hfs₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₂
      simp only [Semiformula.nrel.injEq, heq_eq_eq, true_and] at hdeck
      have hd0 : decodeTerm B.terms m B.forms[k].a1 = Rew.emb (v 0) := by simpa using congrFun hdeck 0
      have hd1 : decodeTerm B.terms m B.forms[k].a2 = Rew.emb (v 1) := by simpa using congrFun hdeck 1
      obtain ⟨hE1, hV₁, hC₁, hf₁, _, _, _, ⟨hi₁, hbv₁, hdec₁⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B₁ := (B.internParseTerm (v 0)).1
      have hi₁_eq : (B.internParseTerm (v 0)).2.1 = B.forms[k].a1 :=
        DAGBuilder.decodeTerm_inj hV₁ hC₁ hi₁ (lt_of_lt_of_le hta hE1.terms.length_le) hbv₁
          (by rw [getElem_of_prefix hE1.terms hta]; omega)
          (hdec₁.trans (by rw [decodeTerm_prefix hE1.terms hV.termOk m _ hta]; exact hd0.symm))
      obtain ⟨hE2, hV₂, hC₂, hf₂, _, _, _, ⟨hi₂, hbv₂, hdec₂⟩, _, _, _⟩ := B₁.internParseTerm_spec hV₁ hC₁ (v 1)
      set B₂ := (B₁.internParseTerm (v 1)).1
      have hi₂_eq : (B₁.internParseTerm (v 1)).2.1 = B.forms[k].a2 :=
        DAGBuilder.decodeTerm_inj hV₂ hC₂ hi₂ (lt_of_lt_of_le htb (hE1.terms.trans hE2.terms).length_le) hbv₂
          (by rw [getElem_of_prefix (hE1.terms.trans hE2.terms) htb]; omega)
          (hdec₂.trans (by rw [decodeTerm_prefix (hE1.terms.trans hE2.terms) hV.termOk m _ htb]; exact hd1.symm))
      dsimp only [DAGBuilder.internParseForm]
      rw [hi₁_eq, hi₂_eq]
      change ((B₂.internAtomForm 5 B.forms[k].a1 B.forms[k].a2 m).1.forms = B.forms) ∧
        (B₂.internAtomForm 5 B.forms[k].a1 B.forms[k].a2 m).2 = k
      dsimp only [DAGBuilder.internAtomForm]
      rw [B₂.internFormPair_eq_of_exists hC₂ _ _ (by rw [hf₂, hf₁]; exact hk)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact ht5)
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk])
        (by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hk]; exact hbvk)]
      exact ⟨hf₂.trans hf₁, rfl⟩
  | @hand m ψ₁ ψ₂ ih₁ ih₂ =>
    have hfs₀ := hV.formOk k hk
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hk] at hfs₀; dsimp only at hfs₀
    rw [decodeForm_some (List.getElem?_eq_getElem hk)] at hdeck
    simp only [LogicalConnective.HomClass.map_and] at hdeck
    have ht6 : B.forms[k].tag = 6 := by
      rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs₀ hdeck
      all_goals first | rfl | cases hdeck | split_ifs at hdeck
    rw [ht6] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₀
    have h1 := lt_trans hfs₀.2.1.1 hk; have h2 := lt_trans hfs₀.2.1.2 hk
    have hfs₂ := hfs₀.2.2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hfs₂
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs₂
    simp only [hfs₀.2.1.1, hfs₀.2.1.2, ↓reduceDIte, Semiformula.and_inj] at hdeck
    have hr₁ : restrict = true → bpRank ψ₁ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_and_left_le ψ₁ ψ₂) (hr h)
    have hr₂ : restrict = true → bpRank ψ₂ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_and_right_le ψ₁ ψ₂) (hr h)
    have hsp₁ := B.internParseForm_spec hV hC ψ₁ hr₁
    obtain ⟨hf₁, hi₁⟩ := ih₁ hV hC hr₁ h1 (hfs₂.1.1.1.trans hbvk) hdeck.1
    set B₁ := (B.internParseForm ψ₁).1
    have h2' : B.forms[k].a2 < B₁.forms.length := by rw [hf₁]; exact h2
    obtain ⟨hf₂, hi₂⟩ := ih₂ hsp₁.2.1 hsp₁.2.2.1 hr₂ h2'
      (by rw [getElem_of_prefix hsp₁.1.forms h2]; exact hfs₂.1.1.2.trans hbvk)
      (by rw [decodeForm_prefix hsp₁.1.terms hsp₁.1.forms hV.termOk hV.formOk _ h2]; exact hdeck.2)
    set B₂ := (B₁.internParseForm ψ₂).1
    have hsp₂ := B₁.internParseForm_spec hsp₁.2.1 hsp₁.2.2.1 ψ₂ hr₂
    have h1'' : B.forms[k].a1 < B₂.forms.length := by rw [hf₂, hf₁]; exact h1
    have h2'' : B.forms[k].a2 < B₂.forms.length := by rw [hf₂, hf₁]; exact h2
    have hk'' : k < B₂.forms.length := by rw [hf₂, hf₁]; exact hk
    dsimp only [DAGBuilder.internParseForm]
    rw [hi₁, hi₂]
    change (((B₂.internBinForm false B.forms[k].a1 B.forms[k].a2).1).forms = B.forms) ∧
      (B₂.internBinForm false B.forms[k].a1 B.forms[k].a2).2 = k
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1'',
      List.getElem?_eq_getElem h2'', Bool.false_eq_true, ↓reduceIte]
    rw [B₂.internFormPair_eq_of_exists hsp₂.2.2.1 _ _ hk''
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk]; exact ht6)
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk])
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk])
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk,
        getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) h1]; exact hfs₂.1.1.1.symm)]
    exact ⟨hf₂.trans hf₁, rfl⟩
  | @hor m ψ₁ ψ₂ ih₁ ih₂ =>
    have hfs₀ := hV.formOk k hk
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hk] at hfs₀; dsimp only at hfs₀
    rw [decodeForm_some (List.getElem?_eq_getElem hk)] at hdeck
    simp only [LogicalConnective.HomClass.map_or] at hdeck
    have ht7 : B.forms[k].tag = 7 := by
      rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs₀ hdeck
      all_goals first | rfl | cases hdeck | split_ifs at hdeck
    rw [ht7] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs₀
    have h1 := lt_trans hfs₀.2.1.1 hk; have h2 := lt_trans hfs₀.2.1.2 hk
    have hfs₂ := hfs₀.2.2
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hfs₂
    simp only [Bool.and_eq_true, beq_iff_eq] at hfs₂
    simp only [hfs₀.2.1.1, hfs₀.2.1.2, ↓reduceDIte, Semiformula.or_inj] at hdeck
    have hr₁ : restrict = true → bpRank ψ₁ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_or_left_le ψ₁ ψ₂) (hr h)
    have hr₂ : restrict = true → bpRank ψ₂ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_or_right_le ψ₁ ψ₂) (hr h)
    have hsp₁ := B.internParseForm_spec hV hC ψ₁ hr₁
    obtain ⟨hf₁, hi₁⟩ := ih₁ hV hC hr₁ h1 (hfs₂.1.1.1.trans hbvk) hdeck.1
    set B₁ := (B.internParseForm ψ₁).1
    have h2' : B.forms[k].a2 < B₁.forms.length := by rw [hf₁]; exact h2
    obtain ⟨hf₂, hi₂⟩ := ih₂ hsp₁.2.1 hsp₁.2.2.1 hr₂ h2'
      (by rw [getElem_of_prefix hsp₁.1.forms h2]; exact hfs₂.1.1.2.trans hbvk)
      (by rw [decodeForm_prefix hsp₁.1.terms hsp₁.1.forms hV.termOk hV.formOk _ h2]; exact hdeck.2)
    set B₂ := (B₁.internParseForm ψ₂).1
    have hsp₂ := B₁.internParseForm_spec hsp₁.2.1 hsp₁.2.2.1 ψ₂ hr₂
    have h1'' : B.forms[k].a1 < B₂.forms.length := by rw [hf₂, hf₁]; exact h1
    have h2'' : B.forms[k].a2 < B₂.forms.length := by rw [hf₂, hf₁]; exact h2
    have hk'' : k < B₂.forms.length := by rw [hf₂, hf₁]; exact hk
    dsimp only [DAGBuilder.internParseForm]
    rw [hi₁, hi₂]
    change (((B₂.internBinForm true B.forms[k].a1 B.forms[k].a2).1).forms = B.forms) ∧
      (B₂.internBinForm true B.forms[k].a1 B.forms[k].a2).2 = k
    simp only [DAGBuilder.internBinForm, List.getElem?_eq_getElem h1'',
      List.getElem?_eq_getElem h2'', ↓reduceIte]
    rw [B₂.internFormPair_eq_of_exists hsp₂.2.2.1 _ _ hk''
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk]; exact ht7)
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk])
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk])
      (by rw [getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) hk,
        getElem_of_prefix (hsp₁.1.forms.trans hsp₂.1.forms) h1]; exact hfs₂.1.1.1.symm)]
    exact ⟨hf₂.trans hf₁, rfl⟩
  | @hall m ψ ihψ =>
    have hfs₀ := hV.formOk k hk
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hk] at hfs₀; dsimp only at hfs₀
    rw [decodeForm_some (List.getElem?_eq_getElem hk)] at hdeck
    simp only [Rewriting.app_all, Rew.q_emb] at hdeck
    have ht8 : B.forms[k].tag = 8 := by
      rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs₀ hdeck
      all_goals first | rfl | cases hdeck | split_ifs at hdeck
    rw [ht8] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs₀
    have hb := lt_trans hfs₀.2.1.1 hk
    have hfs₂ := hfs₀.2.2
    rw [List.getElem?_eq_getElem hb] at hfs₂; simp only [Bool.and_eq_true, beq_iff_eq] at hfs₂
    simp only [hfs₀.2.1.1, ↓reduceDIte, Semiformula.all_inj] at hdeck
    have hr₁ : restrict = true → bpRank ψ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_all_body_le ψ) (hr h)
    have hsp₁ := B.internParseForm_spec hV hC ψ hr₁
    obtain ⟨hf₁, hi₁⟩ := ihψ hV hC hr₁ hb (by omega) hdeck
    set B₁ := (B.internParseForm ψ).1
    have hb' : B.forms[k].a1 < B₁.forms.length := by rw [hf₁]; exact hb
    have hk' : k < B₁.forms.length := by rw [hf₁]; exact hk
    dsimp only [DAGBuilder.internParseForm]
    rw [hi₁]
    change (((B₁.internQuantForm false B.forms[k].a1 m).1).forms = B.forms) ∧
      (B₁.internQuantForm false B.forms[k].a1 m).2 = k
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb',
      Bool.false_eq_true, ↓reduceIte]
    rw [B₁.internFormPair_eq_of_exists hsp₁.2.2.1 _ _ hk'
      (by rw [getElem_of_prefix hsp₁.1.forms hk]; exact ht8)
      (by rw [getElem_of_prefix hsp₁.1.forms hk])
      (by rw [getElem_of_prefix hsp₁.1.forms hk]; exact hfs₀.2.1.2)
      (by rw [getElem_of_prefix hsp₁.1.forms hk]; exact hbvk)]
    exact ⟨hf₁, rfl⟩
  | @hexs m ψ ihψ =>
    have hfs₀ := hV.formOk k hk
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hk] at hfs₀; dsimp only at hfs₀
    rw [decodeForm_some (List.getElem?_eq_getElem hk)] at hdeck
    simp only [Rewriting.app_exs, Rew.q_emb] at hdeck
    have ht9 : B.forms[k].tag = 9 := by
      rcases ht : B.forms[k].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs₀ hdeck
      all_goals first | rfl | cases hdeck | split_ifs at hdeck
    rw [ht9] at hfs₀ hdeck; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs₀
    have hb := lt_trans hfs₀.2.1.1 hk
    have hfs₂ := hfs₀.2.2
    rw [List.getElem?_eq_getElem hb] at hfs₂; simp only [Bool.and_eq_true, beq_iff_eq] at hfs₂
    simp only [hfs₀.2.1.1, ↓reduceDIte, Semiformula.exs_inj] at hdeck
    have hr₁ : restrict = true → bpRank ψ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_exs_body_le ψ) (hr h)
    have hsp₁ := B.internParseForm_spec hV hC ψ hr₁
    obtain ⟨hf₁, hi₁⟩ := ihψ hV hC hr₁ hb (by omega) hdeck
    set B₁ := (B.internParseForm ψ).1
    have hb' : B.forms[k].a1 < B₁.forms.length := by rw [hf₁]; exact hb
    have hk' : k < B₁.forms.length := by rw [hf₁]; exact hk
    dsimp only [DAGBuilder.internParseForm]
    rw [hi₁]
    change (((B₁.internQuantForm true B.forms[k].a1 m).1).forms = B.forms) ∧
      (B₁.internQuantForm true B.forms[k].a1 m).2 = k
    simp only [DAGBuilder.internQuantForm, List.getElem?_eq_getElem hb', ↓reduceIte]
    rw [B₁.internFormPair_eq_of_exists hsp₁.2.2.1 _ _ hk'
      (by rw [getElem_of_prefix hsp₁.1.forms hk]; exact ht9)
      (by rw [getElem_of_prefix hsp₁.1.forms hk])
      (by rw [getElem_of_prefix hsp₁.1.forms hk]; exact hfs₀.2.1.2)
      (by rw [getElem_of_prefix hsp₁.1.forms hk]; exact hbvk)]
    exact ⟨hf₁, rfl⟩

lemma DAGBuilder.internParseForm_bvBound {restrict : Bool} {bv : ℕ} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (hB : B.bvBound bv)
    (φ : ArithmeticSemisentence bv)
    (hr : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND) :
    (B.internParseForm φ).1.bvBound bv := by
  induction φ using Semiformula.rec' generalizing B with
  | @hverum bv =>
    dsimp only [DAGBuilder.internParseForm]
    have hs := B.internConstForm_spec hV hC false bv
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB hs.2.2.2.2.2.2.2.2.1
  | @hfalsum bv =>
    dsimp only [DAGBuilder.internParseForm]
    have hs := B.internConstForm_spec hV hC true bv
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB hs.2.2.2.2.2.2.2.2.1
  | @hrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ⟨ht1, hbv1, _⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ⟨ht2, hbv2, _⟩, _, _, _⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inl rfl) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
    | 2, .lt =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ⟨ht1, hbv1, _⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ⟨ht2, hbv2, _⟩, _, _, _⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inl rfl))) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
  | @hnrel bv ar r v =>
    match ar, r with
    | 2, .eq =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ⟨ht1, hbv1, _⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ⟨ht2, hbv2, _⟩, _, _, _⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inl rfl)) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
    | 2, .lt =>
      dsimp only [DAGBuilder.internParseForm]
      obtain ⟨hExt1, hV1, hC1, hf1, _, _, _, ⟨ht1, hbv1, _⟩, _, _, _⟩ := B.internParseTerm_spec hV hC (v 0)
      set B1 := (B.internParseTerm (v 0)).1; set t1 := (B.internParseTerm (v 0)).2.1
      obtain ⟨hExt2, hV2, hC2, hf2, _, _, _, ⟨ht2, hbv2, _⟩, _, _, _⟩ := B1.internParseTerm_spec hV1 hC1 (v 1)
      set B2 := (B1.internParseTerm (v 1)).1; set t2 := (B1.internParseTerm (v 1)).2.1
      have ht1' : t1 < B2.terms.length := lt_of_lt_of_le ht1 hExt2.terms.length_le
      have hbv1' : B2.terms[t1].minBv ≤ bv := by rw [getElem_of_prefix hExt2.terms ht1]; exact hbv1
      have hB2 : B2.bvBound bv := by unfold DAGBuilder.bvBound; rw [hf2, hf1]; exact hB
      have hs := B2.internAtomForm_spec hV2 hC2 (Or.inr (Or.inr (Or.inr rfl))) ht1' ht2 hbv1' hbv2
      exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 hs.2.2.2.2.2.2.2.2.1
  | @hand bv φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internParseForm]
    have hsp1 := B.internParseForm_spec hV hC φ (fun h => le_trans (bpRank_and_left_le φ ψ) (hr h))
    have hB1 := ihφ hV hC hB (fun h => le_trans (bpRank_and_left_le φ ψ) (hr h))
    set B1 := (B.internParseForm φ).1; set i1 := (B.internParseForm φ).2.1
    have hsp2 := B1.internParseForm_spec hsp1.2.1 hsp1.2.2.1 ψ
      (fun h => le_trans (bpRank_and_right_le φ ψ) (hr h))
    have hB2 := ihψ hsp1.2.1 hsp1.2.2.1 hB1 (fun h => le_trans (bpRank_and_right_le φ ψ) (hr h))
    set B2 := (B1.internParseForm ψ).1; set i2 := (B1.internParseForm ψ).2.1
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hsp1.2.2.2.2.2.2.2.1.1 hsp2.1.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by
      rw [getElem_of_prefix hsp2.1.forms hsp1.2.2.2.2.2.2.2.1.1]; exact hsp1.2.2.2.2.2.2.2.1.2.1
    have hs := B2.internBinForm_spec hsp2.2.1 hsp2.2.2.1 false hi1' hsp2.2.2.2.2.2.2.2.1.1
      (hbv1'.trans hsp2.2.2.2.2.2.2.2.1.2.1.symm)
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 (by rw [hbv1'] at hs; exact hs.2.2.2.2.2.2.2.2.1)
  | @hor bv φ ψ ihφ ihψ =>
    dsimp only [DAGBuilder.internParseForm]
    have hsp1 := B.internParseForm_spec hV hC φ (fun h => le_trans (bpRank_or_left_le φ ψ) (hr h))
    have hB1 := ihφ hV hC hB (fun h => le_trans (bpRank_or_left_le φ ψ) (hr h))
    set B1 := (B.internParseForm φ).1; set i1 := (B.internParseForm φ).2.1
    have hsp2 := B1.internParseForm_spec hsp1.2.1 hsp1.2.2.1 ψ
      (fun h => le_trans (bpRank_or_right_le φ ψ) (hr h))
    have hB2 := ihψ hsp1.2.1 hsp1.2.2.1 hB1 (fun h => le_trans (bpRank_or_right_le φ ψ) (hr h))
    set B2 := (B1.internParseForm ψ).1; set i2 := (B1.internParseForm ψ).2.1
    have hi1' : i1 < B2.forms.length := lt_of_lt_of_le hsp1.2.2.2.2.2.2.2.1.1 hsp2.1.forms.length_le
    have hbv1' : B2.forms[i1].bv = bv := by
      rw [getElem_of_prefix hsp2.1.forms hsp1.2.2.2.2.2.2.2.1.1]; exact hsp1.2.2.2.2.2.2.2.1.2.1
    have hs := B2.internBinForm_spec hsp2.2.1 hsp2.2.2.1 true hi1' hsp2.2.2.2.2.2.2.2.1.1
      (hbv1'.trans hsp2.2.2.2.2.2.2.2.1.2.1.symm)
    exact DAGBuilder.bvBound_of_new_bv_eq hs.1 hB2 (by rw [hbv1'] at hs; exact hs.2.2.2.2.2.2.2.2.1)
  | @hall bv φ ih =>
    dsimp only [DAGBuilder.internParseForm]
    have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_all_body_le φ) (hr h)
    obtain ⟨hExt1, hV1, hC1, _, _, _, hnbv1, ⟨hib, hbvb, hdecb⟩, _, _, _⟩ :=
      B.internParseForm_spec hV hC φ hrφ
    have hB1 := ih hV hC (DAGBuilder.bvBound_mono hB (Nat.le_succ bv)) hrφ
    set B1 := (B.internParseForm φ).1; set ib := (B.internParseForm φ).2.1
    have hs := B1.internQuantForm_spec hV1 hC1 false hib hbvb (by
      intro h; rw [hdecb]
      have h' := le_trans (bpRank_rew_le (Rew.emb : Rew ℒₒᵣ Empty bv ℕ bv) (∀¹ φ)) (hr h)
      simpa [Rewriting.app_all, Rew.q_emb] using h')
    by_cases hgrow : B1.forms.length + 1 ≤ (B1.internQuantForm false ib bv).1.forms.length
    · intro i hi
      by_cases hlt : i < B1.forms.length
      · rw [getElem_of_prefix hs.1.forms hlt]; have := hB1 i hlt; omega
      · rw [hs.2.2.2.2.2.2.2.2.1 i hi (by omega)]; omega
    · have hlen_eq : (B1.internQuantForm false ib bv).1.forms.length = B1.forms.length := by
        have := hs.1.forms.length_le; omega
      obtain ⟨hk, _, _, _, hbvk, _⟩ := hs.2.2.2.2.2.2.2.2.2
      have hk1 : (B1.internQuantForm false ib bv).2 < B1.forms.length := by omega
      have hbvk1 : B1.forms[(B1.internQuantForm false ib bv).2].bv = bv := by
        rw [← getElem_of_prefix hs.1.forms hk1]; exact hbvk
      have hk_old : (B1.internQuantForm false ib bv).2 < B.forms.length := by
        by_contra hge; have := hnbv1 _ hk1 (by omega); omega
      have hB1_forms : B1.forms = B.forms := by
        have hfs := hV.formOk _ hk_old
        rw [formStructOkRelaxed, List.getElem?_eq_getElem hk_old] at hfs; dsimp only at hfs
        have htg_eq : B.forms[(B1.internQuantForm false ib bv).2] =
            (B1.internQuantForm false ib bv).1.forms[(B1.internQuantForm false ib bv).2] := by
          rw [getElem_of_prefix (hExt1.forms.trans hs.1.forms) hk_old]
        have htg8 : B.forms[(B1.internQuantForm false ib bv).2].tag = 8 := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.1
        have ha1_eq : B.forms[(B1.internQuantForm false ib bv).2].a1 = ib := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1
        rw [htg8, ha1_eq] at hfs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
        have hib_old : ib < B.forms.length := lt_trans hfs.2.1.1 hk_old
        have hbv_old : B.forms[ib].bv = bv + 1 := by
          rw [← getElem_of_prefix hExt1.forms hib_old]; exact hbvb
        have hdec_old : decodeForm B.terms B.forms ib (bv + 1) = Rew.emb ▹ φ := by
          rw [← decodeForm_prefix hExt1.terms hExt1.forms hV.termOk hV.formOk ib hib_old]; exact hdecb
        exact (B.internParseForm_forms_of_exists hV hC φ hrφ hib_old hbv_old hdec_old).1
      have hEq_forms : (B1.internQuantForm false ib bv).1.forms = B.forms :=
        (List.IsPrefix.eq_of_length hs.1.forms hlen_eq.symm).symm.trans hB1_forms
      unfold DAGBuilder.bvBound; rw [hEq_forms]; exact hB
  | @hexs bv φ ih =>
    dsimp only [DAGBuilder.internParseForm]
    have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND :=
      fun h => le_trans (bpRank_exs_body_le φ) (hr h)
    obtain ⟨hExt1, hV1, hC1, _, _, _, hnbv1, ⟨hib, hbvb, hdecb⟩, _, _, _⟩ :=
      B.internParseForm_spec hV hC φ hrφ
    have hB1 := ih hV hC (DAGBuilder.bvBound_mono hB (Nat.le_succ bv)) hrφ
    set B1 := (B.internParseForm φ).1; set ib := (B.internParseForm φ).2.1
    have hs := B1.internQuantForm_spec hV1 hC1 true hib hbvb (by
      intro h; rw [hdecb]
      have h' := le_trans (bpRank_rew_le (Rew.emb : Rew ℒₒᵣ Empty bv ℕ bv) (∃¹ φ)) (hr h)
      simpa [Rewriting.app_exs, Rew.q_emb] using h')
    by_cases hgrow : B1.forms.length + 1 ≤ (B1.internQuantForm true ib bv).1.forms.length
    · intro i hi
      by_cases hlt : i < B1.forms.length
      · rw [getElem_of_prefix hs.1.forms hlt]; have := hB1 i hlt; omega
      · rw [hs.2.2.2.2.2.2.2.2.1 i hi (by omega)]; omega
    · have hlen_eq : (B1.internQuantForm true ib bv).1.forms.length = B1.forms.length := by
        have := hs.1.forms.length_le; omega
      obtain ⟨hk, _, _, _, hbvk, _⟩ := hs.2.2.2.2.2.2.2.2.2
      have hk1 : (B1.internQuantForm true ib bv).2 < B1.forms.length := by omega
      have hbvk1 : B1.forms[(B1.internQuantForm true ib bv).2].bv = bv := by
        rw [← getElem_of_prefix hs.1.forms hk1]; exact hbvk
      have hk_old : (B1.internQuantForm true ib bv).2 < B.forms.length := by
        by_contra hge; have := hnbv1 _ hk1 (by omega); omega
      have hB1_forms : B1.forms = B.forms := by
        have hfs := hV.formOk _ hk_old
        rw [formStructOkRelaxed, List.getElem?_eq_getElem hk_old] at hfs; dsimp only at hfs
        have htg_eq : B.forms[(B1.internQuantForm true ib bv).2] =
            (B1.internQuantForm true ib bv).1.forms[(B1.internQuantForm true ib bv).2] := by
          rw [getElem_of_prefix (hExt1.forms.trans hs.1.forms) hk_old]
        have htg9 : B.forms[(B1.internQuantForm true ib bv).2].tag = 9 := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.1
        have ha1_eq : B.forms[(B1.internQuantForm true ib bv).2].a1 = ib := by
          rw [htg_eq]; exact hs.2.2.2.2.2.2.2.2.2.2.2.1
        rw [htg9, ha1_eq] at hfs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
        have hib_old : ib < B.forms.length := lt_trans hfs.2.1.1 hk_old
        have hbv_old : B.forms[ib].bv = bv + 1 := by
          rw [← getElem_of_prefix hExt1.forms hib_old]; exact hbvb
        have hdec_old : decodeForm B.terms B.forms ib (bv + 1) = Rew.emb ▹ φ := by
          rw [← decodeForm_prefix hExt1.terms hExt1.forms hV.termOk hV.formOk ib hib_old]; exact hdecb
        exact (B.internParseForm_forms_of_exists hV hC φ hrφ hib_old hbv_old hdec_old).1
      have hEq_forms : (B1.internQuantForm true ib bv).1.forms = B.forms :=
        (List.IsPrefix.eq_of_length hs.1.forms hlen_eq.symm).symm.trans hB1_forms
      unfold DAGBuilder.bvBound; rw [hEq_forms]; exact hB


/-! ### 2D. Bundled `WellFormed` Invariant, `StepAt`, `finishSentence`, and Hilbert Rule Emitters -/

lemma sentTokLen_neg (φ : ArithmeticSentence) : sentTokLen (∼φ) = sentTokLen φ := by
  simp [sentTokLen, toksOfForm_neg]

lemma sentTokLen_imp (φ ψ : ArithmeticSentence) :
    sentTokLen (φ 🡒 ψ) = 1 + sentTokLen φ + sentTokLen ψ := by
  simp only [sentTokLen, toksOfForm_imp, List.length_cons, List.length_append,
    List.length_map]; omega

lemma sentTokLen_bot : sentTokLen (⊥ : ArithmeticSentence) = 1 := rfl

lemma maxBvar_bot {n : ℕ} : maxBvar (⊥ : ArithmeticSemiformula Empty n) = 0 := rfl

lemma bpRank_bot {ξ : Type*} {n : ℕ} : bpRank (⊥ : ArithmeticSemiformula ξ n) = 0 := rfl

lemma bpRank_top {ξ : Type*} {n : ℕ} : bpRank (⊤ : ArithmeticSemiformula ξ n) = 0 := rfl

lemma bpRank_or {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    bpRank (φ ⋎ ψ) = max (bpRank φ) (bpRank ψ) := by
  simp only [bpRank, sigRank, piRank, bpRanks]; omega

lemma bpRank_and {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    bpRank (φ ⋏ ψ) = max (bpRank φ) (bpRank ψ) := by
  simp only [bpRank, sigRank, piRank, bpRanks]; omega

lemma bpRank_imp {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    bpRank (φ 🡒 ψ) = max (bpRank φ) (bpRank ψ) := by
  change bpRank (∼φ ⋎ ψ) = max (bpRank φ) (bpRank ψ)
  rw [bpRank_or, bpRank_neg]

lemma imp_neg_eq_or {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    (∼φ 🡒 ψ) = (φ ⋎ ψ) := by
  change ∼(∼φ) ⋎ ψ = φ ⋎ ψ; simp

lemma and_or_eq_neg_or_imp {ξ : Type*} {n : ℕ} (φ ψ χ : ArithmeticSemiformula ξ n) :
    ((φ ⋏ ψ) ⋎ χ) = ((∼φ ⋎ ∼ψ) 🡒 χ) := by
  change (φ ⋏ ψ) ⋎ χ = ∼(∼φ ⋎ ∼ψ) ⋎ χ; simp

/-- Bundled builder invariant for Hilbert derivations and cut-free `LK` translation. -/
structure DAGBuilder.WellFormed (restrict : Bool) (B : DAGBuilder) : Prop where
  valid : B.Valid restrict
  canon : B.Canon
  bv0   : B.bvBound 0
  depth : B.depthBound

lemma DAGBuilder.wellFormed_empty (restrict : Bool) : DAGBuilder.WellFormed restrict {} :=
  ⟨DAGBuilder.valid_empty restrict, DAGBuilder.canon_empty,
    DAGBuilder.bvBound_empty 0, DAGBuilder.depthBound_empty⟩

/-- `fIdx` is a valid `bv = 0` formula node in `B` decoding to `φ`. -/
def DAGBuilder.FormAt (B : DAGBuilder) (fIdx : ℕ) (φ : Proposition ℒₒᵣ) : Prop :=
  ∃ hf : fIdx < B.forms.length, B.forms[fIdx].bv = 0 ∧ decodeForm B.terms B.forms fIdx 0 = φ

/-- `sIdx` is a valid proof step in `B` concluding `fIdx` (which decodes to `φ` at `bv = 0`). -/
def DAGBuilder.StepAt (B : DAGBuilder) (sIdx fIdx : ℕ) (φ : Proposition ℒₒᵣ) : Prop :=
  ∃ (hs : sIdx < B.steps.length), B.steps[sIdx].form = fIdx ∧ B.FormAt fIdx φ

lemma DAGBuilder.FormAt.extends {restrict : Bool} {B₁ B₂ : DAGBuilder}
    (hExt : B₁.Extends B₂) (hV : B₁.Valid restrict) {fIdx : ℕ} {φ : Proposition ℒₒᵣ}
    (h : B₁.FormAt fIdx φ) : B₂.FormAt fIdx φ := by
  obtain ⟨hf, hbv, hdec⟩ := h
  refine ⟨lt_of_lt_of_le hf hExt.forms.length_le, ?_, ?_⟩
  · rw [getElem_of_prefix hExt.forms hf]; exact hbv
  · rw [decodeForm_prefix hExt.terms hExt.forms hV.termOk hV.formOk fIdx hf]; exact hdec

lemma DAGBuilder.StepAt.extends {restrict : Bool} {B₁ B₂ : DAGBuilder}
    (hExt : B₁.Extends B₂) (hV : B₁.Valid restrict) {sIdx fIdx : ℕ} {φ : Proposition ℒₒᵣ}
    (h : B₁.StepAt sIdx fIdx φ) : B₂.StepAt sIdx fIdx φ := by
  obtain ⟨hs, hsf, hF⟩ := h
  refine ⟨lt_of_lt_of_le hs hExt.steps.length_le, ?_, hF.extends hExt hV⟩
  rw [getElem_of_prefix hExt.steps hs]; exact hsf

lemma DAGBuilder.FormAt.eq_of_canon {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) {i j : ℕ} {φ : Proposition ℒₒᵣ}
    (hi : B.FormAt i φ) (hj : B.FormAt j φ) : i = j :=
  DAGBuilder.decodeForm_inj hV hC hi.1 hj.1 0 hi.2.1 hj.2.1 (hi.2.2.trans hj.2.2.symm)

lemma DAGBuilder.FormAt.neg {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) {i : ℕ} {φ : Proposition ℒₒᵣ} (hi : B.FormAt i φ) :
    B.FormAt (B.forms[i]'hi.1).neg (∼φ) := by
  have hnp := formNegOk_props hV.negOk hi.1
  refine ⟨hnp.1, hnp.2.2.1.trans hi.2.1, ?_⟩
  rw [decodeForm_neg_eq hV.formOk hV.negOk i hi.1 0, hi.2.2]

lemma DAGBuilder.unwrapImp_of_formAt {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) {fImp : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hImp : B.FormAt fImp (φ 🡒 ψ)) :
    ∃ i1 i2, unwrapImp B.forms fImp = some (i1, i2) ∧ B.FormAt i1 φ ∧ B.FormAt i2 ψ := by
  obtain ⟨hf, hbv, hdec⟩ := hImp
  have hfs := hV.formOk fImp hf
  rw [formStructOkRelaxed, List.getElem?_eq_getElem hf] at hfs; dsimp only at hfs
  rw [decodeForm_some (List.getElem?_eq_getElem hf)] at hdec
  change _ = ∼φ ⋎ ψ at hdec
  have htag7 : B.forms[fImp].tag = 7 := by
    rcases ht : B.forms[fImp].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [ht] at hfs hdec
    all_goals first | rfl | cases hdec | split_ifs at hdec
  rw [htag7] at hfs hdec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
  have h1 := lt_trans hfs.2.1.1 hf; have h2 := lt_trans hfs.2.1.2 hf
  have hfs2 := hfs.2.2
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hfs2
  simp only [Bool.and_eq_true, beq_iff_eq] at hfs2
  simp only [hfs.2.1.1, hfs.2.1.2, ↓reduceDIte, Semiformula.or_inj] at hdec
  have hnp1 := formNegOk_props hV.negOk h1
  refine ⟨B.forms[B.forms[fImp].a1].neg, B.forms[fImp].a2, ?_, ?_, ?_⟩
  · simp only [unwrapImp, List.getElem?_eq_getElem hf, htag7, beq_self_eq_true, ↓reduceIte,
      List.getElem?_eq_getElem h1]
  · refine ⟨hnp1.1, hnp1.2.2.1.trans (hfs2.1.1.1.trans hbv), ?_⟩
    rw [decodeForm_neg_eq hV.formOk hV.negOk _ h1 0, hdec.1]; simp
  · exact ⟨h2, hfs2.1.1.2.trans hbv, hdec.2⟩

/-- Finalize a `WellFormed` builder whose last step concludes closed sentence `σ`
into a verified `checkDAGCore` proof. -/
lemma DAGBuilder.finishSentence {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {σ : ArithmeticSentence}
    (hr : restrict = true → bpRank σ ≤ ISIGMA1_RANK_BOUND)
    {fIdx : ℕ} (hsteps : 0 < B.steps.length)
    (hlast : B.steps[B.steps.length - 1].form = fIdx)
    (hF : B.FormAt fIdx (Rew.emb ▹ σ)) :
    let res := B.internParseForm σ
    let pRes := res.1.appendParse res.2.2
    checkDAGCore restrict (pRes.1.toProof pRes.2) σ = true ∧
    ((∀ k ≤ maxBvar σ, ∃ i, ∃ _ : i < B.terms.length,
        B.terms[i].tag = 2 ∧ B.terms[i].a1 = k ∧ B.terms[i].a2 = 0) →
      dagProofLen (pRes.1.toProof pRes.2) = B.len + sentTokLen σ) := by
  have hsp := B.internParseForm_spec hWF.valid hWF.canon σ hr
  have hfeq := B.internParseForm_forms_of_exists hWF.valid hWF.canon σ hr hF.1 hF.2.1 hF.2.2
  rcases hres : B.internParseForm σ with ⟨B1, iσ, seg⟩
  rw [hres] at hsp hfeq; dsimp only at hsp hfeq ⊢
  obtain ⟨_, hV1, _, hrw1, hst1, _, _, _, hseg1, ⟨hne, hf0, hnode, hend⟩, htoks1⟩ := hsp
  obtain ⟨hforms1, hi_eq⟩ := hfeq
  have hV2 : (B1.appendParse seg).1.Valid restrict := B1.appendParse_valid hV1 hseg1
  have hsteps2 : 0 < (B1.appendParse seg).1.steps.length := by
    simp only [DAGBuilder.appendParse, hst1]; exact hsteps
  have hpIdx_lt : (B1.appendParse seg).2 < (B1.appendParse seg).1.parse.length := by
    simp only [DAGBuilder.appendParse, List.length_append, shiftParseSeg_length]; omega
  have hbv2 : ∀ f ∈ (B1.appendParse seg).1.forms, f.bv ≤ (B1.appendParse seg).1.forms.length := by
    intro f hf
    simp only [DAGBuilder.appendParse, hforms1] at hf ⊢
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    have := hWF.bv0 j hj; omega
  have hdepth2 : ∀ r ∈ (B1.appendParse seg).1.rws, r.depth ≤ (B1.appendParse seg).1.forms.length := by
    intro r hr'
    simp only [DAGBuilder.appendParse, hrw1, hforms1] at hr' ⊢
    obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp hr'
    exact hWF.depth e he
  have hgetP : (B1.appendParse seg).1.parse[(B1.appendParse seg).2] =
      { seg[0] with endPos := seg[0].endPos + B1.parse.length } := by
    have hopt : (B1.appendParse seg).1.parse[(B1.appendParse seg).2]? =
        some { seg[0] with endPos := seg[0].endPos + B1.parse.length } := by
      simp only [DAGBuilder.appendParse]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, shiftParseSeg_getElem?,
        List.getElem?_eq_getElem hne, Option.map_some]
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hpIdx_lt]; exact hopt)
  have hlast2 : (B1.appendParse seg).1.steps[(B1.appendParse seg).1.steps.length - 1].form = fIdx := by
    have hlt1 : B.steps.length - 1 < B.steps.length := by omega
    have hlt2 : (B1.appendParse seg).1.steps.length - 1 < (B1.appendParse seg).1.steps.length := by omega
    have hopt : (B1.appendParse seg).1.steps[(B1.appendParse seg).1.steps.length - 1]? =
        B.steps[B.steps.length - 1]? := by
      simp only [DAGBuilder.appendParse, hst1]
    have hstep_eq : (B1.appendParse seg).1.steps[(B1.appendParse seg).1.steps.length - 1] =
        B.steps[B.steps.length - 1] :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hlt2, ← List.getElem?_eq_getElem hlt1]; exact hopt)
    rw [hstep_eq]; exact hlast
  have hmatch : (B1.appendParse seg).1.parse[(B1.appendParse seg).2].isForm = 1 ∧
      (B1.appendParse seg).1.parse[(B1.appendParse seg).2].node =
        (B1.appendParse seg).1.steps[(B1.appendParse seg).1.steps.length - 1].form ∧
      parseSegTokens (B1.appendParse seg).1.parse (B1.appendParse seg).2 = toksOfForm σ := by
    refine ⟨by rw [hgetP]; exact hf0, ?_, ?_⟩
    · rw [hgetP, hlast2]; exact hnode.trans hi_eq
    · simp only [DAGBuilder.appendParse]
      rw [parseSegTokens_append_shiftSeg B1.parse seg hne hend, htoks1]
  refine ⟨(B1.appendParse seg).1.toProof_checkDAGCore hV2 hsteps2 hpIdx_lt hbv2 hdepth2 hmatch, ?_⟩
  intro hbvars
  have hB1_eq : B1 = B := by
    have h := (B.internParseForm_of_exists hWF.valid hWF.canon hbvars hF.1 hF.2.1 hF.2.2).1
    rw [hres] at h; exact h
  have hseg_len : seg.length = sentTokLen σ := by
    rw [sentTokLen, ← htoks1, List.length_map]
  simp only [DAGBuilder.len, dagProofLen, DAGBuilder.toProof,
    DAGBuilder.appendParse, hB1_eq, List.length_append, shiftParseSeg_length, hseg_len]
  omega

private lemma DAGBuilder.pushStep_wellFormed {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (hC : B.Canon) (hbv : B.bvBound 0) (hd : B.depthBound)
    {s : StepRec} (hok : stepRecOk restrict ((B.pushStep s).1.toProof 0) B.steps.length = true) :
    (B.pushStep s).1.WellFormed restrict := by
  have hV' := B.pushStep_valid hV hok
  dsimp only [DAGBuilder.pushStep] at hV' ⊢
  exact ⟨hV', ⟨hC.termCanon, hC.formCanon⟩, hbv, hd⟩

/-! #### Core Hilbert Rule Emitters (`Verum`, `K`, `S`, `Contra`, `MP`, `AllDist`, `PAminus`) -/

/-- Emit rule 0 (`⊤`). -/
def DAGBuilder.deriveVerum (B : DAGBuilder) : DAGBuilder × ℕ × ℕ :=
  let (B1, fTop) := B.internConstForm false 0
  let (B2, sIdx) := B1.pushStep ⟨fTop, 0, 0, 0, 0, 0⟩
  (B2, sIdx, fTop)

lemma DAGBuilder.deriveVerum_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) :
    let res := B.deriveVerum
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 2 ∧
    res.1.steps.length = B.steps.length + 1 ∧ res.2.1 = B.steps.length ∧
    res.1.StepAt res.2.1 res.2.2 ⊤ := by
  dsimp only [DAGBuilder.deriveVerum]
  have hsp1 := B.internConstForm_spec hWF.valid hWF.canon false 0
  rcases h1 : B.internConstForm false 0 with ⟨B1, fTop⟩
  rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hExt1, hV1, hC1, ht1, hr1, hs1, hp1, hlen1, hnbv1, hi1, htg1, _, _, hbv1, hdec1⟩ := hsp1
  simp only [Bool.false_eq_true, ↓reduceIte] at htg1 hdec1
  have hbvB1 : B1.bvBound 0 := DAGBuilder.bvBound_of_new_bv_eq hExt1 hWF.bv0 hnbv1
  have hdB1 : B1.depthBound := DAGBuilder.depthBound_of_forms_le hWF.depth hr1 hExt1.forms.length_le
  have hst_ok : stepRecOk restrict ((B1.pushStep ⟨fTop, 0, 0, 0, 0, 0⟩).1.toProof 0) B1.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    simp only [List.getElem?_eq_getElem hi1, hi1, hbv1, htg1, decide_true, beq_self_eq_true,
      Bool.and_self, Bool.or_true]
  refine ⟨hExt1.trans (B1.pushStep_extends _),
    B1.pushStep_wellFormed hV1 hC1 hbvB1 hdB1 hst_ok, ht1, hr1, hp1, hlen1,
    by simp [DAGBuilder.pushStep, hs1], by simp [DAGBuilder.pushStep, hs1], ?_⟩
  exact ⟨by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hi1, hbv1, hdec1⟩

/-- Emit rule 1 (`K`: `φ 🡒 ψ 🡒 φ`). -/
def DAGBuilder.deriveK (B : DAGBuilder) (iP iQ : ℕ) : DAGBuilder × ℕ × ℕ :=
  let (B1, iQP) := B.internImp iQ iP
  let (B2, iK) := B1.internImp iP iQP
  let (B3, sIdx) := B2.pushStep ⟨iK, 1, 0, 0, 0, 0⟩
  (B3, sIdx, iK)

lemma DAGBuilder.deriveK_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) :
    let res := B.deriveK iP iQ
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 4 ∧
    res.1.steps.length = B.steps.length + 1 ∧ res.2.1 = B.steps.length ∧
    res.1.StepAt res.2.1 res.2.2 (φ 🡒 ψ 🡒 φ) := by
  dsimp only [DAGBuilder.deriveK]
  have hsp1 := B.internImp_spec hWF.valid hWF.canon hQ.1 hP.1 (hQ.2.1.trans hP.2.1.symm)
  rcases h1 : B.internImp iQ iP with ⟨B1, iQP⟩
  rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hExt1, hV1, hC1, ht1, hr1, hs1, hp1, hlen1, hnbv1, hi1, hbv1, hu1, hdec1⟩ := hsp1
  rw [hQ.2.1] at hnbv1 hbv1 hdec1
  have hP1 := hP.extends hExt1 hWF.valid
  have hsp2 := B1.internImp_spec hV1 hC1 hP1.1 hi1 (hP1.2.1.trans hbv1.symm)
  rcases h2 : B1.internImp iP iQP with ⟨B2, iK⟩
  rw [h2] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hExt2, hV2, hC2, ht2, hr2, hs2, hp2, hlen2, hnbv2, hi2, hbv2, hu2, hdec2⟩ := hsp2
  rw [hP1.2.1] at hnbv2 hbv2 hdec2
  have hbvB1 : B1.bvBound 0 := DAGBuilder.bvBound_of_new_bv_eq hExt1 hWF.bv0 hnbv1
  have hbvB2 : B2.bvBound 0 := DAGBuilder.bvBound_of_new_bv_eq hExt2 hbvB1 hnbv2
  have hdB2 : B2.depthBound := DAGBuilder.depthBound_of_forms_le hWF.depth (hr2.trans hr1)
    (hExt1.forms.trans hExt2.forms).length_le
  have hu1' : unwrapImp B2.forms iQP = some (iQ, iP) :=
    (unwrapImp_prefix hExt2.forms hV1.formOk hi1).trans hu1
  have hst_ok : stepRecOk restrict ((B2.pushStep ⟨iK, 1, 0, 0, 0, 0⟩).1.toProof 0) B2.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    simp only [List.getElem?_eq_getElem hi2, hi2, hbv2, hu2, hu1', decide_true,
      beq_self_eq_true, Bool.and_self, Bool.or_true]
  refine ⟨(hExt1.trans hExt2).trans (B2.pushStep_extends _),
    B2.pushStep_wellFormed hV2 hC2 hbvB2 hdB2 hst_ok,
    ht2.trans ht1, hr2.trans hr1, hp2.trans hp1, by dsimp [DAGBuilder.pushStep]; omega,
    by simp [DAGBuilder.pushStep, hs2, hs1], by simp [DAGBuilder.pushStep, hs2, hs1], ?_⟩
  refine ⟨by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hi2, hbv2, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hdec2, hP1.2.2, hdec1, hQ.2.2, hP.2.2]

/-- Emit rule 2 (`S`: `(φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)`). -/
def DAGBuilder.deriveS (B : DAGBuilder) (iP iQ iR : ℕ) : DAGBuilder × ℕ × ℕ :=
  let (B1, iQR) := B.internImp iQ iR
  let (B2, iPQR) := B1.internImp iP iQR
  let (B3, iPQ) := B2.internImp iP iQ
  let (B4, iPR) := B3.internImp iP iR
  let (B5, iRHS) := B4.internImp iPQ iPR
  let (B6, iS) := B5.internImp iPQR iRHS
  let (B7, sIdx) := B6.pushStep ⟨iS, 2, 0, 0, 0, 0⟩
  (B7, sIdx, iS)

lemma DAGBuilder.deriveS_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ iR : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) (hR : B.FormAt iR χ) :
    let res := B.deriveS iP iQ iR
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 12 ∧
    res.1.steps.length = B.steps.length + 1 ∧ res.2.1 = B.steps.length ∧
    res.1.StepAt res.2.1 res.2.2 ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) := by
  dsimp only [DAGBuilder.deriveS]
  have hsp1 := B.internImp_spec hWF.valid hWF.canon hQ.1 hR.1 (hQ.2.1.trans hR.2.1.symm)
  rcases h1 : B.internImp iQ iR with ⟨B1, iQR⟩; rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hE1, hV1, hC1, ht1, hr1, hs1, hp1, hl1, hnb1, hi1, hbv1, hu1, hd1⟩ := hsp1
  rw [hQ.2.1] at hnb1 hbv1 hd1
  have hP1 := hP.extends hE1 hWF.valid; have hQ1 := hQ.extends hE1 hWF.valid; have hR1 := hR.extends hE1 hWF.valid
  have hsp2 := B1.internImp_spec hV1 hC1 hP1.1 hi1 (hP1.2.1.trans hbv1.symm)
  rcases h2 : B1.internImp iP iQR with ⟨B2, iPQR⟩; rw [h2] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hE2, hV2, hC2, ht2, hr2, hs2, hp2, hl2, hnb2, hi2, hbv2, hu2, hd2⟩ := hsp2
  rw [hP1.2.1] at hnb2 hbv2 hd2
  have hP2 := hP1.extends hE2 hV1; have hQ2 := hQ1.extends hE2 hV1; have hR2 := hR1.extends hE2 hV1
  have hsp3 := B2.internImp_spec hV2 hC2 hP2.1 hQ2.1 (hP2.2.1.trans hQ2.2.1.symm)
  rcases h3 : B2.internImp iP iQ with ⟨B3, iPQ⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
  obtain ⟨hE3, hV3, hC3, ht3, hr3, hs3, hp3, hl3, hnb3, hi3, hbv3, hu3, hd3⟩ := hsp3
  rw [hP2.2.1] at hnb3 hbv3 hd3
  have hP3 := hP2.extends hE3 hV2; have hR3 := hR2.extends hE3 hV2
  have hsp4 := B3.internImp_spec hV3 hC3 hP3.1 hR3.1 (hP3.2.1.trans hR3.2.1.symm)
  rcases h4 : B3.internImp iP iR with ⟨B4, iPR⟩; rw [h4] at hsp4; dsimp only at hsp4 ⊢
  obtain ⟨hE4, hV4, hC4, ht4, hr4, hs4, hp4, hl4, hnb4, hi4, hbv4, hu4, hd4⟩ := hsp4
  rw [hP3.2.1] at hnb4 hbv4 hd4
  have hPQ4 : B4.FormAt iPQ (φ 🡒 ψ) :=
    (show B3.FormAt iPQ (φ 🡒 ψ) from ⟨hi3, hbv3, by rw [hd3, hP2.2.2, hQ2.2.2]⟩).extends hE4 hV3
  have hsp5 := B4.internImp_spec hV4 hC4 hPQ4.1 hi4 (hPQ4.2.1.trans hbv4.symm)
  rcases h5 : B4.internImp iPQ iPR with ⟨B5, iRHS⟩; rw [h5] at hsp5; dsimp only at hsp5 ⊢
  obtain ⟨hE5, hV5, hC5, ht5, hr5, hs5, hp5, hl5, hnb5, hi5, hbv5, hu5, hd5⟩ := hsp5
  rw [hPQ4.2.1] at hnb5 hbv5 hd5
  have hPQR5 : B5.FormAt iPQR (φ 🡒 ψ 🡒 χ) :=
    (show B2.FormAt iPQR (φ 🡒 ψ 🡒 χ) from ⟨hi2, hbv2, by rw [hd2, hP1.2.2, hd1, hQ.2.2, hR.2.2]⟩).extends
      ((hE3.trans hE4).trans hE5) hV2
  have hsp6 := B5.internImp_spec hV5 hC5 hPQR5.1 hi5 (hPQR5.2.1.trans hbv5.symm)
  rcases h6 : B5.internImp iPQR iRHS with ⟨B6, iS⟩; rw [h6] at hsp6; dsimp only at hsp6 ⊢
  obtain ⟨hE6, hV6, hC6, ht6, hr6, hs6, hp6, hl6, hnb6, hi6, hbv6, hu6, hd6⟩ := hsp6
  rw [hPQR5.2.1] at hnb6 hbv6 hd6
  have hbv6' : B6.bvBound 0 :=
    DAGBuilder.bvBound_of_new_bv_eq hE6
      (DAGBuilder.bvBound_of_new_bv_eq hE5
        (DAGBuilder.bvBound_of_new_bv_eq hE4
          (DAGBuilder.bvBound_of_new_bv_eq hE3
            (DAGBuilder.bvBound_of_new_bv_eq hE2
              (DAGBuilder.bvBound_of_new_bv_eq hE1 hWF.bv0 hnb1) hnb2) hnb3) hnb4) hnb5) hnb6
  have hE16 : B.Extends B6 := ((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6
  have hdB6 : B6.depthBound := DAGBuilder.depthBound_of_forms_le hWF.depth
    (hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))))) hE16.forms.length_le
  have hu1' : unwrapImp B6.forms iQR = some (iQ, iR) :=
    (unwrapImp_prefix ((((hE2.forms.trans hE3.forms).trans hE4.forms).trans hE5.forms).trans hE6.forms)
      hV1.formOk hi1).trans hu1
  have hu2' : unwrapImp B6.forms iPQR = some (iP, iQR) :=
    (unwrapImp_prefix (((hE3.forms.trans hE4.forms).trans hE5.forms).trans hE6.forms)
      hV2.formOk hi2).trans hu2
  have hu3' : unwrapImp B6.forms iPQ = some (iP, iQ) :=
    (unwrapImp_prefix ((hE4.forms.trans hE5.forms).trans hE6.forms) hV3.formOk hi3).trans hu3
  have hu4' : unwrapImp B6.forms iPR = some (iP, iR) :=
    (unwrapImp_prefix (hE5.forms.trans hE6.forms) hV4.formOk hi4).trans hu4
  have hu5' : unwrapImp B6.forms iRHS = some (iPQ, iPR) :=
    (unwrapImp_prefix hE6.forms hV5.formOk hi5).trans hu5
  have hst_ok : stepRecOk restrict ((B6.pushStep ⟨iS, 2, 0, 0, 0, 0⟩).1.toProof 0) B6.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    simp only [List.getElem?_eq_getElem hi6, hi6, hbv6, hu6, hu2', hu5', hu1', hu3', hu4',
      decide_true, beq_self_eq_true, Bool.and_self, Bool.or_true]
  refine ⟨hE16.trans (B6.pushStep_extends _),
    B6.pushStep_wellFormed hV6 hC6 hbv6' hdB6 hst_ok,
    ht6.trans (ht5.trans (ht4.trans (ht3.trans (ht2.trans ht1)))),
    hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1)))),
    hp6.trans (hp5.trans (hp4.trans (hp3.trans (hp2.trans hp1)))),
    by dsimp [DAGBuilder.pushStep]; omega, by simp [DAGBuilder.pushStep, hs6, hs5, hs4, hs3, hs2, hs1],
    by simp [DAGBuilder.pushStep, hs6, hs5, hs4, hs3, hs2, hs1], ?_⟩
  refine ⟨by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hi6, hbv6, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hd6, hPQR5.2.2, hd5, hPQ4.2.2, hd4, hP3.2.2, hR3.2.2]

/-- Emit rule 3 (`Contra`: `(∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)`). -/
def DAGBuilder.deriveContra (B : DAGBuilder) (iP iQ : ℕ) : DAGBuilder × ℕ × ℕ :=
  match B.forms[iP]?, B.forms[iQ]? with
  | some fp, some fq =>
    let (B1, iLHS) := B.internImp fp.neg fq.neg
    let (B2, iRHS) := B1.internImp iQ iP
    let (B3, iC) := B2.internImp iLHS iRHS
    let (B4, sIdx) := B3.pushStep ⟨iC, 3, 0, 0, 0, 0⟩
    (B4, sIdx, iC)
  | _, _ => (B, 0, 0)

lemma DAGBuilder.deriveContra_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) :
    let res := B.deriveContra iP iQ
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 6 ∧
    res.1.steps.length = B.steps.length + 1 ∧ res.2.1 = B.steps.length ∧
    res.1.StepAt res.2.1 res.2.2 ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) := by
  have hPlt := hP.1; have hQlt := hQ.1
  dsimp only [DAGBuilder.deriveContra]
  rw [List.getElem?_eq_getElem hPlt, List.getElem?_eq_getElem hQlt]
  dsimp only
  have hNP := hP.neg hWF.valid
  have hNQ := hQ.neg hWF.valid
  have hsp1 := B.internImp_spec hWF.valid hWF.canon hNP.1 hNQ.1 (hNP.2.1.trans hNQ.2.1.symm)
  rcases h1 : B.internImp B.forms[iP].neg B.forms[iQ].neg with ⟨B1, iLHS⟩
  rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hE1, hV1, hC1, ht1, hr1, hs1, hp1, hl1, hnb1, hi1, hbv1, hu1, hd1⟩ := hsp1
  rw [hNP.2.1] at hnb1 hbv1 hd1
  have hP1 := hP.extends hE1 hWF.valid; have hQ1 := hQ.extends hE1 hWF.valid
  have hsp2 := B1.internImp_spec hV1 hC1 hQ1.1 hP1.1 (hQ1.2.1.trans hP1.2.1.symm)
  rcases h2 : B1.internImp iQ iP with ⟨B2, iRHS⟩; rw [h2] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hE2, hV2, hC2, ht2, hr2, hs2, hp2, hl2, hnb2, hi2, hbv2, hu2, hd2⟩ := hsp2
  rw [hQ1.2.1] at hnb2 hbv2 hd2
  have hLHS2 : B2.FormAt iLHS (∼φ 🡒 ∼ψ) :=
    (show B1.FormAt iLHS (∼φ 🡒 ∼ψ) from ⟨hi1, hbv1, by rw [hd1, hNP.2.2, hNQ.2.2]⟩).extends hE2 hV1
  have hsp3 := B2.internImp_spec hV2 hC2 hLHS2.1 hi2 (hLHS2.2.1.trans hbv2.symm)
  rcases h3 : B2.internImp iLHS iRHS with ⟨B3, iC⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
  obtain ⟨hE3, hV3, hC3, ht3, hr3, hs3, hp3, hl3, hnb3, hi3, hbv3, hu3, hd3⟩ := hsp3
  rw [hLHS2.2.1] at hnb3 hbv3 hd3
  have hE13 : B.Extends B3 := (hE1.trans hE2).trans hE3
  have hbv3' : B3.bvBound 0 :=
    DAGBuilder.bvBound_of_new_bv_eq hE3
      (DAGBuilder.bvBound_of_new_bv_eq hE2
        (DAGBuilder.bvBound_of_new_bv_eq hE1 hWF.bv0 hnb1) hnb2) hnb3
  have hdB3 : B3.depthBound := DAGBuilder.depthBound_of_forms_le hWF.depth
    (hr3.trans (hr2.trans hr1)) hE13.forms.length_le
  have hu1' : unwrapImp B3.forms iLHS = some (B.forms[iP].neg, B.forms[iQ].neg) :=
    (unwrapImp_prefix (hE2.forms.trans hE3.forms) hV1.formOk hi1).trans hu1
  have hu2' : unwrapImp B3.forms iRHS = some (iQ, iP) :=
    (unwrapImp_prefix hE3.forms hV2.formOk hi2).trans hu2
  have hst_ok : stepRecOk restrict ((B3.pushStep ⟨iC, 3, 0, 0, 0, 0⟩).1.toProof 0) B3.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    simp only [List.getElem?_eq_getElem hi3,
      getElem?_of_prefix hE13.forms hPlt, List.getElem?_eq_getElem hPlt,
      getElem?_of_prefix hE13.forms hQlt, List.getElem?_eq_getElem hQlt,
      hi3, hbv3, hu3, hu1', hu2', decide_true, beq_self_eq_true, Bool.and_self, Bool.or_true]
  refine ⟨hE13.trans (B3.pushStep_extends _),
    B3.pushStep_wellFormed hV3 hC3 hbv3' hdB3 hst_ok,
    ht3.trans (ht2.trans ht1), hr3.trans (hr2.trans hr1), hp3.trans (hp2.trans hp1),
    by dsimp [DAGBuilder.pushStep]; omega, by simp [DAGBuilder.pushStep, hs3, hs2, hs1],
    by simp [DAGBuilder.pushStep, hs3, hs2, hs1], ?_⟩
  refine ⟨by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hi3, hbv3, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hd3, hLHS2.2.2, hd2, hQ1.2.2, hP1.2.2]

/-- Emit rule 9 (`MP`: from `φ 🡒 ψ` at `sImp` and `φ` at `sAnt`, derive `ψ`). -/
def DAGBuilder.deriveMP (B : DAGBuilder) (sImp sAnt : ℕ) : DAGBuilder × ℕ × ℕ :=
  match B.steps[sImp]? with
  | some st1 =>
    match unwrapImp B.forms st1.form with
    | some (_, q) =>
      let (B1, sIdx) := B.pushStep ⟨q, 9, sImp, sAnt, 0, 0⟩
      (B1, sIdx, q)
    | none => (B, 0, 0)
  | none => (B, 0, 0)

lemma DAGBuilder.deriveMP_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {sImp fImp sAnt fAnt : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (h1 : B.StepAt sImp fImp (φ 🡒 ψ)) (h2 : B.StepAt sAnt fAnt φ) :
    let res := B.deriveMP sImp sAnt
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.forms = B.forms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.steps.length = B.steps.length + 1 ∧ res.2.1 = B.steps.length ∧
    res.1.StepAt res.2.1 res.2.2 ψ := by
  obtain ⟨hs1, hsf1, hF1⟩ := h1
  obtain ⟨hs2, hsf2, hF2⟩ := h2
  obtain ⟨i1, i2, hu, hFi1, hFi2⟩ := B.unwrapImp_of_formAt hWF.valid hF1
  have hi1_eq : i1 = fAnt := DAGBuilder.FormAt.eq_of_canon hWF.valid hWF.canon hFi1 hF2
  subst hi1_eq
  dsimp only [DAGBuilder.deriveMP]
  rw [List.getElem?_eq_getElem hs1]; dsimp only
  rw [hsf1, hu]; dsimp only
  have hst_ok : stepRecOk restrict ((B.pushStep ⟨i2, 9, sImp, sAnt, 0, 0⟩).1.toProof 0) B.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    simp only [List.getElem?_eq_getElem hFi2.1,
      getElem?_of_prefix (List.prefix_append B.steps _) hs1, List.getElem?_eq_getElem hs1,
      getElem?_of_prefix (List.prefix_append B.steps _) hs2, List.getElem?_eq_getElem hs2,
      hFi2.1, hFi2.2.1, hsf1, hsf2, hu, hs1, hs2, decide_true, beq_self_eq_true,
      Bool.and_self, Bool.or_true]
  refine ⟨B.pushStep_extends _,
    B.pushStep_wellFormed hWF.valid hWF.canon hWF.bv0 hWF.depth hst_ok, rfl, rfl, rfl, rfl,
    by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], ?_⟩
  exact ⟨by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hFi2⟩

/-- Emit rule 5 (`AllDist`: `∀¹ (φ 🡒 ψ) 🡒 (∀¹ φ 🡒 ∀¹ ψ)`). -/
def DAGBuilder.deriveAllDist (B : DAGBuilder) (iP iQ : ℕ) : DAGBuilder × ℕ × ℕ :=
  let (B1, iPQ) := B.internImp iP iQ
  let (B2, iAllPQ) := B1.internQuantForm false iPQ 0
  let (B3, iAllP) := B2.internQuantForm false iP 0
  let (B4, iAllQ) := B3.internQuantForm false iQ 0
  let (B5, iRHS) := B4.internImp iAllP iAllQ
  let (B6, iAD) := B5.internImp iAllPQ iRHS
  let (B7, sIdx) := B6.pushStep ⟨iAD, 5, 0, 0, 0, 0⟩
  (B7, sIdx, iAD)

lemma DAGBuilder.deriveAllDist_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : ArithmeticSemiformula ℕ 1}
    (hP_lt : iP < B.forms.length) (hP_bv : B.forms[iP].bv = 1)
    (hP_dec : decodeForm B.terms B.forms iP 1 = φ)
    (hQ_lt : iQ < B.forms.length) (hQ_bv : B.forms[iQ].bv = 1)
    (hQ_dec : decodeForm B.terms B.forms iQ 1 = ψ)
    (hrPQ : restrict = true → bpRank (∀¹ (φ 🡒 ψ)) ≤ ISIGMA1_RANK_BOUND)
    (hrP : restrict = true → bpRank (∀¹ φ) ≤ ISIGMA1_RANK_BOUND)
    (hrQ : restrict = true → bpRank (∀¹ ψ) ≤ ISIGMA1_RANK_BOUND) :
    let res := B.deriveAllDist iP iQ
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.steps.length = B.steps.length + 1 ∧ res.2.1 = B.steps.length ∧
    res.1.StepAt res.2.1 res.2.2 (∀¹ (φ 🡒 ψ) 🡒 (∀¹ φ 🡒 ∀¹ ψ)) := by
  dsimp only [DAGBuilder.deriveAllDist]
  have hsp1 := B.internImp_spec hWF.valid hWF.canon hP_lt hQ_lt (hP_bv.trans hQ_bv.symm)
  rcases h1 : B.internImp iP iQ with ⟨B1, iPQ⟩; rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hE1, hV1, hC1, ht1, hr1, hs1, hp1, _, hnb1, hi1, hbv1, hu1, hd1⟩ := hsp1
  rw [hP_bv] at hnb1 hbv1 hd1
  have hbvB1 : B1.bvBound 0 := by
    intro i hi
    by_cases hlt : i < B.forms.length
    · rw [getElem_of_prefix hE1.forms hlt]; have := hWF.bv0 i hlt; have := hE1.forms.length_le; omega
    · rw [hnb1 i hi (by omega)]; have := hE1.forms.length_le; omega
  have hsp2 := B1.internQuantForm_spec hV1 hC1 false hi1 hbv1 (by simpa [hd1, hP_dec, hQ_dec] using hrPQ)
  rcases h2 : B1.internQuantForm false iPQ 0 with ⟨B2, iAllPQ⟩; rw [h2] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hE2, hV2, hC2, ht2, hr2, hs2, hp2, _, hnb2, hi2, htg2, ha12, _, hbv2, hd2⟩ := hsp2
  simp only [Bool.false_eq_true, ↓reduceIte] at htg2 hd2
  have hP2_lt : iP < B2.forms.length := lt_of_lt_of_le hP_lt (hE1.forms.trans hE2.forms).length_le
  have hP2_bv : B2.forms[iP].bv = 1 := by rw [getElem_of_prefix (hE1.forms.trans hE2.forms) hP_lt]; exact hP_bv
  have hP2_dec : decodeForm B2.terms B2.forms iP 1 = φ := by
    rw [decodeForm_prefix (hE1.terms.trans hE2.terms) (hE1.forms.trans hE2.forms)
      hWF.valid.termOk hWF.valid.formOk iP hP_lt]; exact hP_dec
  have hsp3 := B2.internQuantForm_spec hV2 hC2 false hP2_lt hP2_bv (by simpa [hP2_dec] using hrP)
  rcases h3 : B2.internQuantForm false iP 0 with ⟨B3, iAllP⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
  obtain ⟨hE3, hV3, hC3, ht3, hr3, hs3, hp3, _, hnb3, hi3, htg3, ha13, _, hbv3, hd3⟩ := hsp3
  simp only [Bool.false_eq_true, ↓reduceIte] at htg3 hd3
  have hE13 : B.Extends B3 := (hE1.trans hE2).trans hE3
  have hQ3_lt : iQ < B3.forms.length := lt_of_lt_of_le hQ_lt hE13.forms.length_le
  have hQ3_bv : B3.forms[iQ].bv = 1 := by rw [getElem_of_prefix hE13.forms hQ_lt]; exact hQ_bv
  have hQ3_dec : decodeForm B3.terms B3.forms iQ 1 = ψ := by
    rw [decodeForm_prefix hE13.terms hE13.forms hWF.valid.termOk hWF.valid.formOk iQ hQ_lt]; exact hQ_dec
  have hsp4 := B3.internQuantForm_spec hV3 hC3 false hQ3_lt hQ3_bv (by simpa [hQ3_dec] using hrQ)
  rcases h4 : B3.internQuantForm false iQ 0 with ⟨B4, iAllQ⟩; rw [h4] at hsp4; dsimp only at hsp4 ⊢
  obtain ⟨hE4, hV4, hC4, ht4, hr4, hs4, hp4, _, hnb4, hi4, htg4, ha14, _, hbv4, hd4⟩ := hsp4
  simp only [Bool.false_eq_true, ↓reduceIte] at htg4 hd4
  have hAllP4 : B4.FormAt iAllP (∀¹ φ) :=
    (show B3.FormAt iAllP (∀¹ φ) from ⟨hi3, hbv3, by rw [hd3, hP2_dec]⟩).extends hE4 hV3
  have hsp5 := B4.internImp_spec hV4 hC4 hAllP4.1 hi4 (hAllP4.2.1.trans hbv4.symm)
  rcases h5 : B4.internImp iAllP iAllQ with ⟨B5, iRHS⟩; rw [h5] at hsp5; dsimp only at hsp5 ⊢
  obtain ⟨hE5, hV5, hC5, ht5, hr5, hs5, hp5, _, hnb5, hi5, hbv5, hu5, hd5⟩ := hsp5
  rw [hAllP4.2.1] at hnb5 hbv5 hd5
  have hAllPQ5 : B5.FormAt iAllPQ (∀¹ (φ 🡒 ψ)) :=
    (show B2.FormAt iAllPQ (∀¹ (φ 🡒 ψ)) from ⟨hi2, hbv2, by rw [hd2, hd1, hP_dec, hQ_dec]⟩).extends
      ((hE3.trans hE4).trans hE5) hV2
  have hsp6 := B5.internImp_spec hV5 hC5 hAllPQ5.1 hi5 (hAllPQ5.2.1.trans hbv5.symm)
  rcases h6 : B5.internImp iAllPQ iRHS with ⟨B6, iAD⟩; rw [h6] at hsp6; dsimp only at hsp6 ⊢
  obtain ⟨hE6, hV6, hC6, ht6, hr6, hs6, hp6, _, hnb6, hi6, hbv6, hu6, hd6⟩ := hsp6
  rw [hAllPQ5.2.1] at hnb6 hbv6 hd6
  have hE16 : B.Extends B6 := ((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6
  have hbvB6 : B6.bvBound 0 :=
    DAGBuilder.bvBound_of_new_bv_eq hE6
      (DAGBuilder.bvBound_of_new_bv_eq hE5
        (DAGBuilder.bvBound_of_new_bv_eq hE4
          (DAGBuilder.bvBound_of_new_bv_eq hE3
            (DAGBuilder.bvBound_of_new_bv_eq hE2 hbvB1 hnb2) hnb3) hnb4) hnb5) hnb6
  have hdB6 : B6.depthBound := DAGBuilder.depthBound_of_forms_le hWF.depth
    (hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))))) hE16.forms.length_le
  have hu1' : unwrapImp B6.forms iPQ = some (iP, iQ) :=
    (unwrapImp_prefix ((((hE2.forms.trans hE3.forms).trans hE4.forms).trans hE5.forms).trans hE6.forms)
      hV1.formOk hi1).trans hu1
  have hu5' : unwrapImp B6.forms iRHS = some (iAllP, iAllQ) :=
    (unwrapImp_prefix hE6.forms hV5.formOk hi5).trans hu5
  have hst_ok : stepRecOk restrict ((B6.pushStep ⟨iAD, 5, 0, 0, 0, 0⟩).1.toProof 0) B6.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    simp only [List.getElem?_eq_getElem hi6,
      getElem?_of_prefix (((hE3.forms.trans hE4.forms).trans hE5.forms).trans hE6.forms) hi2,
      List.getElem?_eq_getElem hi2,
      getElem?_of_prefix ((hE4.forms.trans hE5.forms).trans hE6.forms) hi3,
      List.getElem?_eq_getElem hi3,
      getElem?_of_prefix (hE5.forms.trans hE6.forms) hi4,
      List.getElem?_eq_getElem hi4,
      hi6, hbv6, hu6, hu5', htg2, ha12, hu1', htg3, ha13, htg4, ha14,
      decide_true, beq_self_eq_true, Bool.and_self, Bool.or_true]
  refine ⟨hE16.trans (B6.pushStep_extends _),
    B6.pushStep_wellFormed hV6 hC6 hbvB6 hdB6 hst_ok,
    ht6.trans (ht5.trans (ht4.trans (ht3.trans (ht2.trans ht1)))),
    hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1)))),
    hp6.trans (hp5.trans (hp4.trans (hp3.trans (hp2.trans hp1)))),
    by simp [DAGBuilder.pushStep, hs6, hs5, hs4, hs3, hs2, hs1],
    by simp [DAGBuilder.pushStep, hs6, hs5, hs4, hs3, hs2, hs1], ?_⟩
  refine ⟨by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hi6, hbv6, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hd6, hAllPQ5.2.2, hd5, hAllP4.2.2, hd4, hQ3_dec]

/-- Emit rule 7 (`PAminus`: axiom `paMinusAxioms[axIdx]`). -/
def DAGBuilder.derivePAminus (B : DAGBuilder) (axIdx : ℕ) : DAGBuilder × ℕ × ℕ :=
  match paMinusAxioms[axIdx]? with
  | some ax =>
    let (B1, iAx, seg) := B.internParseForm ax
    let (B2, pIdx) := B1.appendParse seg
    let (B3, sIdx) := B2.pushStep ⟨iAx, 7, axIdx, pIdx, 0, 0⟩
    (B3, sIdx, iAx)
  | none => (B, 0, 0)

lemma DAGBuilder.derivePAminus_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {axIdx : ℕ} (hax : axIdx < paMinusAxioms.length) :
    let res := B.derivePAminus axIdx
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.rws = B.rws ∧
    res.1.steps.length = B.steps.length + 1 ∧ res.2.1 = B.steps.length ∧
    res.1.StepAt res.2.1 res.2.2 (Rew.emb ▹ paMinusAxioms[axIdx]) := by
  dsimp only [DAGBuilder.derivePAminus]
  rw [List.getElem?_eq_getElem hax]; dsimp only
  have hrank : restrict = true → bpRank paMinusAxioms[axIdx] ≤ ISIGMA1_RANK_BOUND := by
    intro _; have := bpRank_paMinusAxioms _ (List.getElem_mem hax); unfold ISIGMA1_RANK_BOUND; omega
  have hsp1 := B.internParseForm_spec hWF.valid hWF.canon paMinusAxioms[axIdx] hrank
  have hbvB1 := B.internParseForm_bvBound hWF.valid hWF.canon hWF.bv0 paMinusAxioms[axIdx] hrank
  rcases h1 : B.internParseForm paMinusAxioms[axIdx] with ⟨B1, iAx, seg⟩
  rw [h1] at hsp1 hbvB1; dsimp only at hsp1 hbvB1 ⊢
  obtain ⟨hE1, hV1, hC1, hr1, hs1, _, _, ⟨hi1, hbv1, hd1⟩, hseg1, ⟨hne, hf0, hnode, hend⟩, htoks1⟩ := hsp1
  have hdB1 : B1.depthBound := DAGBuilder.depthBound_of_forms_le hWF.depth hr1 hE1.forms.length_le
  have hV2 : (B1.appendParse seg).1.Valid restrict := B1.appendParse_valid hV1 hseg1
  have hpIdx_lt : B1.parse.length < (B1.appendParse seg).1.parse.length := by
    simp only [DAGBuilder.appendParse, List.length_append, shiftParseSeg_length]; omega
  have hgetP : (B1.appendParse seg).1.parse[B1.parse.length]? =
      some { seg[0] with endPos := seg[0].endPos + B1.parse.length } := by
    simp only [DAGBuilder.appendParse]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, shiftParseSeg_getElem?,
      List.getElem?_eq_getElem hne, Option.map_some]
  have hseg_toks : parseSegTokens (B1.appendParse seg).1.parse B1.parse.length =
      toksOfForm paMinusAxioms[axIdx] := by
    simp only [DAGBuilder.appendParse]
    rw [parseSegTokens_append_shiftSeg B1.parse seg hne hend, htoks1]
  have hst_ok : stepRecOk restrict
      (((B1.appendParse seg).1.pushStep ⟨iAx, 7, axIdx, B1.parse.length, 0, 0⟩).1.toProof 0)
      (B1.appendParse seg).1.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    have hi1' : iAx < (B1.appendParse seg).1.forms.length := hi1
    have hgf1 : (B1.appendParse seg).1.forms[iAx]? = some B1.forms[iAx] :=
      List.getElem?_eq_getElem hi1
    rw [hgf1, List.getElem?_eq_getElem hax, hgetP, hseg_toks]
    simp [hi1', hax, hpIdx_lt, hf0, hnode]
    exact hbv1
  have hWF3 : ((B1.appendParse seg).1.pushStep ⟨iAx, 7, axIdx, B1.parse.length, 0, 0⟩).1.WellFormed restrict :=
    (B1.appendParse seg).1.pushStep_wellFormed hV2
      ⟨hC1.termCanon, hC1.formCanon⟩ hbvB1 hdB1 hst_ok
  refine ⟨(hE1.trans (B1.appendParse_extends seg)).trans ((B1.appendParse seg).1.pushStep_extends _),
    hWF3, hr1,
    by simp [DAGBuilder.pushStep, DAGBuilder.appendParse, hs1],
    by simp [DAGBuilder.pushStep, DAGBuilder.appendParse, hs1], ?_⟩
  exact ⟨by simp [DAGBuilder.pushStep, DAGBuilder.appendParse],
    by simp [DAGBuilder.pushStep, DAGBuilder.appendParse], hi1, hbv1, hd1⟩

/-! ### 3. Propositional Hilbert Combinators & Sharp Bounds -/

/-- Derived rule: compose `φ 🡒 ψ` (`sAB`) and `ψ 🡒 χ` (`sBC`) into `φ 🡒 χ` in 5 steps. -/
def DAGBuilder.deriveComp (B : DAGBuilder) (sAB sBC : ℕ) : DAGBuilder × ℕ × ℕ :=
  match B.steps[sAB]?, B.steps[sBC]? with
  | some st1, some st2 =>
    match unwrapImp B.forms st1.form, unwrapImp B.forms st2.form with
    | some (iA, iB), some (_, iC) =>
      let (B1, sK, _) := B.deriveK st2.form iA
      let (B2, sA_BC, _) := B1.deriveMP sK sBC
      let (B3, sS, _) := B2.deriveS iA iB iC
      let (B4, sAB_AC, _) := B3.deriveMP sS sA_BC
      B4.deriveMP sAB_AC sAB
    | _, _ => (B, 0, 0)
  | _, _ => (B, 0, 0)

lemma DAGBuilder.deriveComp_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {sAB fAB sBC fBC : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (h1 : B.StepAt sAB fAB (φ 🡒 ψ)) (h2 : B.StepAt sBC fBC (ψ 🡒 χ)) :
    let res := B.deriveComp sAB sBC
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 16 ∧
    res.1.steps.length = B.steps.length + 5 ∧ res.2.1 = B.steps.length + 4 ∧
    res.1.StepAt res.2.1 res.2.2 (φ 🡒 χ) := by
  obtain ⟨hs1, hsf1, hF1⟩ := h1
  obtain ⟨hs2, hsf2, hF2⟩ := h2
  obtain ⟨iA, iB, hu1, hFA, hFB⟩ := B.unwrapImp_of_formAt hWF.valid hF1
  obtain ⟨_, iC, hu2, _, hFC⟩ := B.unwrapImp_of_formAt hWF.valid hF2
  dsimp only [DAGBuilder.deriveComp]
  rw [List.getElem?_eq_getElem hs1, List.getElem?_eq_getElem hs2]; dsimp only
  rw [hsf1, hsf2, hu1, hu2]; dsimp only
  have hsp1 := B.deriveK_spec hWF hF2 hFA
  rcases h1' : B.deriveK fBC iA with ⟨B1, sK, fK⟩; rw [h1'] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hE1, hWF1, ht1, hr1, hp1, hl1, hst1, _, hStK⟩ := hsp1
  have h2_1 : B1.StepAt sBC fBC (ψ 🡒 χ) :=
    (show B.StepAt sBC fBC (ψ 🡒 χ) from ⟨hs2, hsf2, hF2⟩).extends hE1 hWF.valid
  have hsp2 := B1.deriveMP_spec hWF1 hStK h2_1
  rcases h2' : B1.deriveMP sK sBC with ⟨B2, sA_BC, fA_BC⟩; rw [h2'] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hE2, hWF2, ht2, hf2, hr2, hp2, hst2, _, hStA_BC⟩ := hsp2
  have hE12 := hE1.trans hE2
  have hsp3 := B2.deriveS_spec hWF2 (hFA.extends hE12 hWF.valid) (hFB.extends hE12 hWF.valid) (hFC.extends hE12 hWF.valid)
  rcases h3' : B2.deriveS iA iB iC with ⟨B3, sS, fS⟩; rw [h3'] at hsp3; dsimp only at hsp3 ⊢
  obtain ⟨hE3, hWF3, ht3, hr3, hp3, hl3, hst3, _, hStS⟩ := hsp3
  have hsp4 := B3.deriveMP_spec hWF3 hStS (hStA_BC.extends hE3 hWF2.valid)
  rcases h4' : B3.deriveMP sS sA_BC with ⟨B4, sAB_AC, fAB_AC⟩; rw [h4'] at hsp4; dsimp only at hsp4 ⊢
  obtain ⟨hE4, hWF4, ht4, hf4, hr4, hp4, hst4, _, hStAB_AC⟩ := hsp4
  have hE14 := ((hE1.trans hE2).trans hE3).trans hE4
  have h1_4 : B4.StepAt sAB fAB (φ 🡒 ψ) :=
    (show B.StepAt sAB fAB (φ 🡒 ψ) from ⟨hs1, hsf1, hF1⟩).extends hE14 hWF.valid
  have hsp5 := B4.deriveMP_spec hWF4 hStAB_AC h1_4
  rcases h5' : B4.deriveMP sAB_AC sAB with ⟨B5, sAC, fAC⟩; rw [h5'] at hsp5; dsimp only at hsp5 ⊢
  obtain ⟨hE5, hWF5, ht5, hf5, hr5, hp5, hst5, hsIdx5, hStAC⟩ := hsp5
  refine ⟨hE14.trans hE5, hWF5,
    ht5.trans (ht4.trans (ht3.trans (ht2.trans ht1))),
    hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))),
    hp5.trans (hp4.trans (hp3.trans (hp2.trans hp1))),
    by simp only [hf5, hf4, hf2] at *; omega, by omega, by omega, hStAC⟩

/-- Derived combinator: `∼φ 🡒 (φ 🡒 ⊥)` in 7 steps. -/
def DAGBuilder.deriveNegToImpBot (B : DAGBuilder) (iP : ℕ) : DAGBuilder × ℕ × ℕ :=
  match B.forms[iP]? with
  | some fp =>
    let (B1, iBot) := B.internConstForm true 0
    match B1.forms[iBot]? with
    | some fb =>
      let (B2, sK, _) := B1.deriveK fp.neg fb.neg
      let (B3, sC, _) := B2.deriveContra iBot iP
      B3.deriveComp sK sC
    | none => (B1, 0, 0)
  | none => (B, 0, 0)

lemma DAGBuilder.deriveNegToImpBot_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    let res := B.deriveNegToImpBot iP
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 28 ∧
    res.1.steps.length = B.steps.length + 7 ∧ res.2.1 = B.steps.length + 6 ∧
    res.1.StepAt res.2.1 res.2.2 (∼φ 🡒 (φ 🡒 ⊥)) := by
  have hPlt := hP.1
  dsimp only [DAGBuilder.deriveNegToImpBot]
  rw [List.getElem?_eq_getElem hPlt]; dsimp only
  have hsp1 := B.internConstForm_spec hWF.valid hWF.canon true 0
  rcases h1 : B.internConstForm true 0 with ⟨B1, iBot⟩; rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hE1, hV1, hC1, ht1, hr1, hs1, hp1, hl1, hnb1, hi1, _, _, _, hbv1, hd1⟩ := hsp1
  rw [List.getElem?_eq_getElem hi1]; dsimp only
  have hWF1 : B1.WellFormed restrict :=
    ⟨hV1, hC1, DAGBuilder.bvBound_of_new_bv_eq hE1 hWF.bv0 hnb1,
      DAGBuilder.depthBound_of_forms_le hWF.depth hr1 hE1.forms.length_le⟩
  have hBot1 : B1.FormAt iBot ⊥ := ⟨hi1, hbv1, by simpa using hd1⟩
  have hTop1 : B1.FormAt B1.forms[iBot].neg (∼(⊥ : Proposition ℒₒᵣ)) := hBot1.neg hV1
  have hNP1 : B1.FormAt B.forms[iP].neg (∼φ) := (hP.neg hWF.valid).extends hE1 hWF.valid
  have hsp2 := B1.deriveK_spec hWF1 hNP1 hTop1
  rcases h2 : B1.deriveK B.forms[iP].neg B1.forms[iBot].neg with ⟨B2, sK, fK⟩
  rw [h2] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hE2, hWF2, ht2, hr2, hp2, hl2, hst2, _, hStK⟩ := hsp2
  have hsp3 := B2.deriveContra_spec hWF2 (hBot1.extends hE2 hV1) (hP.extends (hE1.trans hE2) hWF.valid)
  rcases h3 : B2.deriveContra iBot iP with ⟨B3, sC, fC⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
  obtain ⟨hE3, hWF3, ht3, hr3, hp3, hl3, hst3, _, hStC⟩ := hsp3
  have hsp4 := B3.deriveComp_spec hWF3 (hStK.extends hE3 hWF2.valid) hStC
  rcases h4 : B3.deriveComp sK sC with ⟨B4, sOut, fOut⟩; rw [h4] at hsp4; dsimp only at hsp4 ⊢
  obtain ⟨hE4, hWF4, ht4, hr4, hp4, hl4, hst4, hsIdx4, hSt⟩ := hsp4
  refine ⟨((hE1.trans hE2).trans hE3).trans hE4, hWF4,
    ht4.trans (ht3.trans (ht2.trans ht1)),
    hr4.trans (hr3.trans (hr2.trans hr1)),
    hp4.trans (hp3.trans (hp2.trans hp1)),
    by omega, by simp only [hs1] at *; omega, by simp only [hs1] at *; omega, hSt⟩

/-- Derived combinator: `(φ 🡒 ⊥) 🡒 ∼φ` in 7 steps. -/
def DAGBuilder.deriveImpBotToNeg (B : DAGBuilder) (iP : ℕ) : DAGBuilder × ℕ × ℕ :=
  match B.forms[iP]? with
  | some fp =>
    let (B1, sTop, iTop) := B.deriveVerum
    let (B2, sC, fC) := B1.deriveContra fp.neg iTop
    match unwrapImp B2.forms fC with
    | some (iA, _) =>
      let (B3, sK, _) := B2.deriveK iTop iA
      let (B4, sA_Top, _) := B3.deriveMP sK sTop
      let (B5, sS, _) := B4.deriveS iA iTop fp.neg
      let (B6, s1, _) := B5.deriveMP sS sC
      B6.deriveMP s1 sA_Top
    | none => (B2, 0, 0)
  | none => (B, 0, 0)

lemma DAGBuilder.deriveImpBotToNeg_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    let res := B.deriveImpBotToNeg iP
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 24 ∧
    res.1.steps.length = B.steps.length + 7 ∧ res.2.1 = B.steps.length + 6 ∧
    res.1.StepAt res.2.1 res.2.2 ((φ 🡒 ⊥) 🡒 ∼φ) := by
  have hPlt := hP.1
  dsimp only [DAGBuilder.deriveImpBotToNeg]
  rw [List.getElem?_eq_getElem hPlt]; dsimp only
  have hsp1 := B.deriveVerum_spec hWF
  rcases h1 : B.deriveVerum with ⟨B1, sTop, iTop⟩; rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hE1, hWF1, ht1, hr1, hp1, hl1, hst1, _, hStTop⟩ := hsp1
  have hNP1 : B1.FormAt B.forms[iP].neg (∼φ) := (hP.neg hWF.valid).extends hE1 hWF.valid
  have hsp2 := B1.deriveContra_spec hWF1 hNP1 hStTop.2.2
  rcases h2 : B1.deriveContra B.forms[iP].neg iTop with ⟨B2, sC, fC⟩
  rw [h2] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hE2, hWF2, ht2, hr2, hp2, hl2, hst2, _, hStC⟩ := hsp2
  have hStC' : B2.StepAt sC fC ((φ 🡒 ⊥) 🡒 (⊤ 🡒 ∼φ)) := by simpa using hStC
  obtain ⟨iA, _, hu, hFA, _⟩ := B2.unwrapImp_of_formAt hWF2.valid hStC'.2.2
  rw [hu]; dsimp only
  have hTop2 : B2.FormAt iTop ⊤ := hStTop.2.2.extends hE2 hWF1.valid
  have hsp3 := B2.deriveK_spec hWF2 hTop2 hFA
  rcases h3 : B2.deriveK iTop iA with ⟨B3, sK, fK⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
  obtain ⟨hE3, hWF3, ht3, hr3, hp3, hl3, hst3, _, hStK⟩ := hsp3
  have hsp4 := B3.deriveMP_spec hWF3 hStK (hStTop.extends (hE2.trans hE3) hWF1.valid)
  rcases h4 : B3.deriveMP sK sTop with ⟨B4, sA_Top, fA_Top⟩; rw [h4] at hsp4; dsimp only at hsp4 ⊢
  obtain ⟨hE4, hWF4, ht4, hf4, hr4, hp4, hst4, _, hStA_Top⟩ := hsp4
  have hE24 := hE3.trans hE4
  have hsp5 := B4.deriveS_spec hWF4 (hFA.extends hE24 hWF2.valid) (hTop2.extends hE24 hWF2.valid)
    (hNP1.extends (hE2.trans hE24) hWF1.valid)
  rcases h5 : B4.deriveS iA iTop B.forms[iP].neg with ⟨B5, sS, fS⟩; rw [h5] at hsp5; dsimp only at hsp5 ⊢
  obtain ⟨hE5, hWF5, ht5, hr5, hp5, hl5, hst5, _, hStS⟩ := hsp5
  have hsp6 := B5.deriveMP_spec hWF5 hStS (hStC'.extends (hE24.trans hE5) hWF2.valid)
  rcases h6 : B5.deriveMP sS sC with ⟨B6, s1, f1⟩; rw [h6] at hsp6; dsimp only at hsp6 ⊢
  obtain ⟨hE6, hWF6, ht6, hf6, hr6, hp6, hst6, _, hSt1⟩ := hsp6
  have hsp7 := B6.deriveMP_spec hWF6 hSt1 (hStA_Top.extends (hE5.trans hE6) hWF4.valid)
  rcases h7 : B6.deriveMP s1 sA_Top with ⟨B7, sOut, fOut⟩; rw [h7] at hsp7; dsimp only at hsp7 ⊢
  obtain ⟨hE7, hWF7, ht7, hf7, hr7, hp7, hst7, hsIdx7, hSt⟩ := hsp7
  refine ⟨(((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6).trans hE7, hWF7,
    ht7.trans (ht6.trans (ht5.trans (ht4.trans (ht3.trans (ht2.trans ht1))))),
    hr7.trans (hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))))),
    hp7.trans (hp6.trans (hp5.trans (hp4.trans (hp3.trans (hp2.trans hp1))))),
    by simp only [hf7, hf6, hf4] at *; omega, by omega, by omega, hSt⟩

/-- Derived combinator: `((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ` in 21 steps. -/
def DAGBuilder.deriveDNE (B : DAGBuilder) (iP : ℕ) : DAGBuilder × ℕ × ℕ :=
  let (B1, iBot) := B.internConstForm true 0
  let (B2, iA) := B1.internImp iP iBot
  match B2.forms[iA]? with
  | some fa =>
    let (B3, s1, _) := B2.deriveImpBotToNeg iA
    let (B4, s2, _) := B3.deriveNegToImpBot iP
    let (B5, s3, _) := B4.deriveContra iP fa.neg
    let (B6, s4, _) := B5.deriveMP s3 s2
    B6.deriveComp s1 s4
  | none => (B2, 0, 0)

lemma DAGBuilder.deriveDNE_spec {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    let res := B.deriveDNE iP
    B.Extends res.1 ∧ res.1.WellFormed restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.parse = B.parse ∧
    res.1.forms.length ≤ B.forms.length + 78 ∧
    res.1.steps.length = B.steps.length + 21 ∧ res.2.1 = B.steps.length + 20 ∧
    res.1.StepAt res.2.1 res.2.2 (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) := by
  dsimp only [DAGBuilder.deriveDNE]
  have hsp1 := B.internConstForm_spec hWF.valid hWF.canon true 0
  rcases h1 : B.internConstForm true 0 with ⟨B1, iBot⟩; rw [h1] at hsp1; dsimp only at hsp1 ⊢
  obtain ⟨hE1, hV1, hC1, ht1, hr1, hs1, hp1, hl1, hnb1, hi1, _, _, _, hbv1, hd1⟩ := hsp1
  have hP1 := hP.extends hE1 hWF.valid
  have hsp2 := B1.internImp_spec hV1 hC1 hP1.1 hi1 (hP1.2.1.trans hbv1.symm)
  rcases h2 : B1.internImp iP iBot with ⟨B2, iA⟩; rw [h2] at hsp2; dsimp only at hsp2 ⊢
  obtain ⟨hE2, hV2, hC2, ht2, hr2, hs2, hp2, hl2, hnb2, hi2, hbv2, _, hd2⟩ := hsp2
  rw [hP1.2.1] at hnb2 hbv2 hd2
  rw [List.getElem?_eq_getElem hi2]; dsimp only
  have hWF2 : B2.WellFormed restrict :=
    ⟨hV2, hC2, DAGBuilder.bvBound_of_new_bv_eq hE2
        (DAGBuilder.bvBound_of_new_bv_eq hE1 hWF.bv0 hnb1) hnb2,
      DAGBuilder.depthBound_of_forms_le hWF.depth (hr2.trans hr1) (hE1.forms.trans hE2.forms).length_le⟩
  have hA2 : B2.FormAt iA (φ 🡒 ⊥) := ⟨hi2, hbv2, by rw [hd2, hP1.2.2]; simpa using congrArg (φ 🡒 ·) hd1⟩
  have hNA2 : B2.FormAt B2.forms[iA].neg (∼(φ 🡒 ⊥)) := hA2.neg hV2
  have hsp3 := B2.deriveImpBotToNeg_spec hWF2 hA2
  rcases h3 : B2.deriveImpBotToNeg iA with ⟨B3, s1, f1⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
  obtain ⟨hE3, hWF3, ht3, hr3, hp3, hl3, hst3, _, hSt1⟩ := hsp3
  have hP3 : B3.FormAt iP φ := hP1.extends (hE2.trans hE3) hV1
  have hsp4 := B3.deriveNegToImpBot_spec hWF3 hP3
  rcases h4 : B3.deriveNegToImpBot iP with ⟨B4, s2, f2⟩; rw [h4] at hsp4; dsimp only at hsp4 ⊢
  obtain ⟨hE4, hWF4, ht4, hr4, hp4, hl4, hst4, _, hSt2⟩ := hsp4
  have hsp5 := B4.deriveContra_spec hWF4 (hP3.extends hE4 hWF3.valid) (hNA2.extends (hE3.trans hE4) hV2)
  rcases h5 : B4.deriveContra iP B2.forms[iA].neg with ⟨B5, s3, f3⟩; rw [h5] at hsp5; dsimp only at hsp5 ⊢
  obtain ⟨hE5, hWF5, ht5, hr5, hp5, hl5, hst5, _, hSt3⟩ := hsp5
  have hSt3' : B5.StepAt s3 f3 ((∼φ 🡒 (φ 🡒 ⊥)) 🡒 (∼(φ 🡒 ⊥) 🡒 φ)) := by simpa using hSt3
  have hsp6 := B5.deriveMP_spec hWF5 hSt3' (hSt2.extends hE5 hWF4.valid)
  rcases h6 : B5.deriveMP s3 s2 with ⟨B6, s4, f4⟩; rw [h6] at hsp6; dsimp only at hsp6 ⊢
  obtain ⟨hE6, hWF6, ht6, hf6, hr6, hp6, hst6, _, hSt4⟩ := hsp6
  have hsp7 := B6.deriveComp_spec hWF6 (hSt1.extends ((hE4.trans hE5).trans hE6) hWF3.valid) hSt4
  rcases h7 : B6.deriveComp s1 s4 with ⟨B7, sOut, fOut⟩; rw [h7] at hsp7; dsimp only at hsp7 ⊢
  obtain ⟨hE7, hWF7, ht7, hr7, hp7, hl7, hst7, hsIdx7, hSt⟩ := hsp7
  refine ⟨(((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6).trans hE7, hWF7,
    ht7.trans (ht6.trans (ht5.trans (ht4.trans (ht3.trans (ht2.trans ht1))))),
    hr7.trans (hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))))),
    hp7.trans (hp6.trans (hp5.trans (hp4.trans (hp3.trans (hp2.trans hp1))))),
    by simp only [hf6] at *; omega, by simp only [hs2, hs1] at *; omega,
    by simp only [hs2, hs1] at *; omega, hSt⟩

/-- Explicit linear constant for sharp propositional Hilbert combinator proof lengths. -/
def C_ax : ℕ := 120

/-- Explicit quadratic constant for pure `sentTokLen`-bounded propositional combinators. -/
def C_ax_quad : ℕ := C_ax + 1

private lemma checkDAGCore_ax_k (restrict : Bool) (φ ψ : ArithmeticSentence)
    (hφ : restrict = true → bpRank φ ≤ 8) (hψ : restrict = true → bpRank ψ ≤ 8) :
    ∃ P : PADAGProof,
      dagProofLen P ≤ C_ax * (sentTokLen φ + sentTokLen ψ + 1) +
        (max (maxBvar φ) (maxBvar ψ) + 1) ^ 2 ∧
      checkDAGCore restrict P (φ 🡒 ψ 🡒 φ) = true := by
  let M := max (maxBvar φ) (maxBvar ψ)
  have hsp0 := ({} : DAGBuilder).internBvarChain_spec (DAGBuilder.valid_empty restrict) DAGBuilder.canon_empty M
  set B0 := ({} : DAGBuilder).internBvarChain M
  obtain ⟨_, hV0, hC0, hf0, hr0, hs0, hp0, hbvars0, hcost0⟩ := hsp0
  have hWF0 : B0.WellFormed restrict :=
    ⟨hV0, hC0, (by intro i hi; rw [hf0] at hi; cases hi), (by intro e he; rw [hr0] at he; cases he)⟩
  have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hrψ : restrict = true → bpRank ψ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hψ h; unfold ISIGMA1_RANK_BOUND; omega
  have hsp1 := B0.internForm_spec hV0 hC0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  have hc1 := B0.internForm_cost_closed hV0 hC0 φ hrφ (fun k hk => hbvars0 k (le_trans hk (le_max_left _ _)))
  have hbv1 := B0.internForm_bvBound hV0 hC0 hWF0.bv0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  rcases h1 : B0.internForm (Rew.emb ▹ φ) with ⟨B1, iφ⟩
  rw [h1] at hsp1 hc1 hbv1; dsimp only at hsp1 hc1 hbv1
  obtain ⟨hE1, hV1, hC1, hr1, hs1, hp1, _, hFφ1⟩ := hsp1
  have hbvars1 : ∀ k ≤ maxBvar ψ, ∃ i, ∃ _ : i < B1.terms.length,
      B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
    intro k hk
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k (le_trans hk (le_max_right _ _))
    exact ⟨i, lt_of_lt_of_le hi hE1.terms.length_le,
      by rw [getElem_of_prefix hE1.terms hi]; exact ha,
      by rw [getElem_of_prefix hE1.terms hi]; exact hb,
      by rw [getElem_of_prefix hE1.terms hi]; exact hc⟩
  have hsp2 := B1.internForm_spec hV1 hC1 (Rew.emb ▹ ψ) (fun h => le_trans (bpRank_rew_le _ ψ) (hrψ h))
  have hc2 := B1.internForm_cost_closed hV1 hC1 ψ hrψ hbvars1
  have hbv2 := B1.internForm_bvBound hV1 hC1 hbv1 (Rew.emb ▹ ψ) (fun h => le_trans (bpRank_rew_le _ ψ) (hrψ h))
  rcases h2 : B1.internForm (Rew.emb ▹ ψ) with ⟨B2, iψ⟩
  rw [h2] at hsp2 hc2 hbv2; dsimp only at hsp2 hc2 hbv2
  obtain ⟨hE2, hV2, hC2, hr2, hs2, hp2, _, hFψ2⟩ := hsp2
  have hWF2 : B2.WellFormed restrict :=
    ⟨hV2, hC2, hbv2, DAGBuilder.depthBound_of_forms_le hWF0.depth (hr2.trans hr1) (hE1.forms.trans hE2.forms).length_le⟩
  have hFφ2 : B2.FormAt iφ (Rew.emb ▹ φ) := (show B1.FormAt iφ (Rew.emb ▹ φ) from hFφ1).extends hE2 hV1
  have hsp3 := B2.deriveK_spec hWF2 hFφ2 hFψ2
  rcases h3 : B2.deriveK iφ iψ with ⟨B3, sIdx, fIdx⟩; rw [h3] at hsp3; dsimp only at hsp3
  obtain ⟨hE3, hWF3, ht3, hr3, hp3, hl3, hst3, hsIdx3, hSt3⟩ := hsp3
  have hconcl_r : restrict = true → bpRank (φ 🡒 ψ 🡒 φ) ≤ ISIGMA1_RANK_BOUND := by
    intro h; simp only [bpRank_imp]; have := hφ h; have := hψ h; unfold ISIGMA1_RANK_BOUND; omega
  have hF3 : B3.FormAt fIdx (Rew.emb ▹ (φ 🡒 ψ 🡒 φ)) := by simpa using hSt3.2.2
  have hlast3 : B3.steps[B3.steps.length - 1].form = fIdx := by
    have heq : B3.steps.length - 1 = sIdx := by omega
    simp only [heq]; exact hSt3.2.1
  have hfin := B3.finishSentence hWF3 hconcl_r (by omega) hlast3 hF3
  have hbvars3 : ∀ k ≤ maxBvar (φ 🡒 ψ 🡒 φ), ∃ i, ∃ _ : i < B3.terms.length,
      B3.terms[i].tag = 2 ∧ B3.terms[i].a1 = k ∧ B3.terms[i].a2 = 0 := by
    intro k hk
    have hkM : k ≤ M := by simp only [maxBvar_imp, M] at hk ⊢; omega
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k hkM
    have hE03 := (hE1.trans hE2).trans hE3
    exact ⟨i, lt_of_lt_of_le hi hE03.terms.length_le,
      by rw [getElem_of_prefix hE03.terms hi]; exact ha,
      by rw [getElem_of_prefix hE03.terms hi]; exact hb,
      by rw [getElem_of_prefix hE03.terms hi]; exact hc⟩
  refine ⟨_, ?_, hfin.1⟩
  rw [hfin.2 hbvars3]
  have hB3_len : B3.len = (B2.terms.map TermRec.cost).sum + B3.forms.length + 1 := by
    simp only [DAGBuilder.len, dagProofLen, DAGBuilder.toProof, ht3, hr3, hp3,
      hr2, hr1, hr0, hp2, hp1, hp0, hst3, hs2, hs1, hs0]; simp
  have hcost_empty : (({} : DAGBuilder).terms.map TermRec.cost).sum = 0 := rfl
  rw [hcost_empty, Nat.zero_add] at hcost0
  have hforms0 : B0.forms.length = 0 := by rw [hf0]; rfl
  have htok_c : sentTokLen (φ 🡒 ψ 🡒 φ) = 2 + 2 * sentTokLen φ + sentTokLen ψ := by
    simp only [sentTokLen_imp]; omega
  rw [hB3_len, htok_c]
  simp only [sentTokLen, C_ax, M] at *
  omega

private lemma checkDAGCore_ax_s (restrict : Bool) (φ ψ χ : ArithmeticSentence)
    (hφ : restrict = true → bpRank φ ≤ 8) (hψ : restrict = true → bpRank ψ ≤ 8)
    (hχ : restrict = true → bpRank χ ≤ 8) :
    ∃ P : PADAGProof,
      dagProofLen P ≤ C_ax * (sentTokLen φ + sentTokLen ψ + sentTokLen χ + 1) +
        (max (max (maxBvar φ) (maxBvar ψ)) (maxBvar χ) + 1) ^ 2 ∧
      checkDAGCore restrict P ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) = true := by
  let M := max (max (maxBvar φ) (maxBvar ψ)) (maxBvar χ)
  have hsp0 := ({} : DAGBuilder).internBvarChain_spec (DAGBuilder.valid_empty restrict) DAGBuilder.canon_empty M
  set B0 := ({} : DAGBuilder).internBvarChain M
  obtain ⟨_, hV0, hC0, hf0, hr0, hs0, hp0, hbvars0, hcost0⟩ := hsp0
  have hWF0 : B0.WellFormed restrict :=
    ⟨hV0, hC0, (by intro i hi; rw [hf0] at hi; cases hi), (by intro e he; rw [hr0] at he; cases he)⟩
  have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hrψ : restrict = true → bpRank ψ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hψ h; unfold ISIGMA1_RANK_BOUND; omega
  have hrχ : restrict = true → bpRank χ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hχ h; unfold ISIGMA1_RANK_BOUND; omega
  have hsp1 := B0.internForm_spec hV0 hC0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  have hc1 := B0.internForm_cost_closed hV0 hC0 φ hrφ (fun k hk => hbvars0 k (by omega))
  have hbv1 := B0.internForm_bvBound hV0 hC0 hWF0.bv0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  rcases h1 : B0.internForm (Rew.emb ▹ φ) with ⟨B1, iφ⟩
  rw [h1] at hsp1 hc1 hbv1; dsimp only at hsp1 hc1 hbv1
  obtain ⟨hE1, hV1, hC1, hr1, hs1, hp1, _, hFφ1⟩ := hsp1
  have hbvars1 : ∀ k ≤ M, ∃ i, ∃ _ : i < B1.terms.length,
      B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
    intro k hk
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k hk
    exact ⟨i, lt_of_lt_of_le hi hE1.terms.length_le,
      by rw [getElem_of_prefix hE1.terms hi]; exact ha,
      by rw [getElem_of_prefix hE1.terms hi]; exact hb,
      by rw [getElem_of_prefix hE1.terms hi]; exact hc⟩
  have hsp2 := B1.internForm_spec hV1 hC1 (Rew.emb ▹ ψ) (fun h => le_trans (bpRank_rew_le _ ψ) (hrψ h))
  have hc2 := B1.internForm_cost_closed hV1 hC1 ψ hrψ (fun k hk => hbvars1 k (by omega))
  have hbv2 := B1.internForm_bvBound hV1 hC1 hbv1 (Rew.emb ▹ ψ) (fun h => le_trans (bpRank_rew_le _ ψ) (hrψ h))
  rcases h2 : B1.internForm (Rew.emb ▹ ψ) with ⟨B2, iψ⟩
  rw [h2] at hsp2 hc2 hbv2; dsimp only at hsp2 hc2 hbv2
  obtain ⟨hE2, hV2, hC2, hr2, hs2, hp2, _, hFψ2⟩ := hsp2
  have hbvars2 : ∀ k ≤ M, ∃ i, ∃ _ : i < B2.terms.length,
      B2.terms[i].tag = 2 ∧ B2.terms[i].a1 = k ∧ B2.terms[i].a2 = 0 := by
    intro k hk
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars1 k hk
    exact ⟨i, lt_of_lt_of_le hi hE2.terms.length_le,
      by rw [getElem_of_prefix hE2.terms hi]; exact ha,
      by rw [getElem_of_prefix hE2.terms hi]; exact hb,
      by rw [getElem_of_prefix hE2.terms hi]; exact hc⟩
  have hsp3 := B2.internForm_spec hV2 hC2 (Rew.emb ▹ χ) (fun h => le_trans (bpRank_rew_le _ χ) (hrχ h))
  have hc3 := B2.internForm_cost_closed hV2 hC2 χ hrχ (fun k hk => hbvars2 k (by omega))
  have hbv3 := B2.internForm_bvBound hV2 hC2 hbv2 (Rew.emb ▹ χ) (fun h => le_trans (bpRank_rew_le _ χ) (hrχ h))
  rcases h3 : B2.internForm (Rew.emb ▹ χ) with ⟨B3, iχ⟩
  rw [h3] at hsp3 hc3 hbv3; dsimp only at hsp3 hc3 hbv3
  obtain ⟨hE3, hV3, hC3, hr3, hs3, hp3, _, hFχ3⟩ := hsp3
  have hE03 : B0.Extends B3 := (hE1.trans hE2).trans hE3
  have hWF3 : B3.WellFormed restrict :=
    ⟨hV3, hC3, hbv3, DAGBuilder.depthBound_of_forms_le hWF0.depth
      (hr3.trans (hr2.trans hr1)) hE03.forms.length_le⟩
  have hFφ3 : B3.FormAt iφ (Rew.emb ▹ φ) := (show B1.FormAt iφ (Rew.emb ▹ φ) from hFφ1).extends (hE2.trans hE3) hV1
  have hFψ3 : B3.FormAt iψ (Rew.emb ▹ ψ) := (show B2.FormAt iψ (Rew.emb ▹ ψ) from hFψ2).extends hE3 hV2
  have hsp4 := B3.deriveS_spec hWF3 hFφ3 hFψ3 hFχ3
  rcases h4 : B3.deriveS iφ iψ iχ with ⟨B4, sIdx, fIdx⟩; rw [h4] at hsp4; dsimp only at hsp4
  obtain ⟨hE4, hWF4, ht4, hr4, hp4, hl4, hst4, hsIdx4, hSt4⟩ := hsp4
  have hconcl_r : restrict = true → bpRank ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) ≤ ISIGMA1_RANK_BOUND := by
    intro h; simp only [bpRank_imp]; have := hφ h; have := hψ h; have := hχ h; unfold ISIGMA1_RANK_BOUND; omega
  have hF4 : B4.FormAt fIdx (Rew.emb ▹ ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ))) := by simpa using hSt4.2.2
  have hlast4 : B4.steps[B4.steps.length - 1].form = fIdx := by
    have heq : B4.steps.length - 1 = sIdx := by omega
    simp only [heq]; exact hSt4.2.1
  have hfin := B4.finishSentence hWF4 hconcl_r (by omega) hlast4 hF4
  have hbvars4 : ∀ k ≤ maxBvar ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)), ∃ i, ∃ _ : i < B4.terms.length,
      B4.terms[i].tag = 2 ∧ B4.terms[i].a1 = k ∧ B4.terms[i].a2 = 0 := by
    intro k hk
    have hkM : k ≤ M := by simp only [maxBvar_imp, M] at hk ⊢; omega
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k hkM
    have hE04 := hE03.trans hE4
    exact ⟨i, lt_of_lt_of_le hi hE04.terms.length_le,
      by rw [getElem_of_prefix hE04.terms hi]; exact ha,
      by rw [getElem_of_prefix hE04.terms hi]; exact hb,
      by rw [getElem_of_prefix hE04.terms hi]; exact hc⟩
  refine ⟨_, ?_, hfin.1⟩
  rw [hfin.2 hbvars4]
  have hB4_len : B4.len = (B3.terms.map TermRec.cost).sum + B4.forms.length + 1 := by
    simp only [DAGBuilder.len, dagProofLen, DAGBuilder.toProof, ht4, hr4, hp4,
      hr3, hr2, hr1, hr0, hp3, hp2, hp1, hp0, hst4, hs3, hs2, hs1, hs0]; simp
  have hcost_empty : (({} : DAGBuilder).terms.map TermRec.cost).sum = 0 := rfl
  rw [hcost_empty, Nat.zero_add] at hcost0
  have hforms0 : B0.forms.length = 0 := by rw [hf0]; rfl
  have htok_c : sentTokLen ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) =
      6 + 3 * sentTokLen φ + 2 * sentTokLen ψ + 2 * sentTokLen χ := by
    simp only [sentTokLen_imp]; omega
  rw [hB4_len, htok_c]
  simp only [sentTokLen, C_ax, M] at *
  omega

private lemma checkDAGCore_ax_contra (restrict : Bool) (φ ψ : ArithmeticSentence)
    (hφ : restrict = true → bpRank φ ≤ 8) (hψ : restrict = true → bpRank ψ ≤ 8) :
    ∃ P : PADAGProof,
      dagProofLen P ≤ C_ax * (sentTokLen φ + sentTokLen ψ + 1) +
        (max (maxBvar φ) (maxBvar ψ) + 1) ^ 2 ∧
      checkDAGCore restrict P ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) = true := by
  let M := max (maxBvar φ) (maxBvar ψ)
  have hsp0 := ({} : DAGBuilder).internBvarChain_spec (DAGBuilder.valid_empty restrict) DAGBuilder.canon_empty M
  set B0 := ({} : DAGBuilder).internBvarChain M
  obtain ⟨_, hV0, hC0, hf0, hr0, hs0, hp0, hbvars0, hcost0⟩ := hsp0
  have hWF0 : B0.WellFormed restrict :=
    ⟨hV0, hC0, (by intro i hi; rw [hf0] at hi; cases hi), (by intro e he; rw [hr0] at he; cases he)⟩
  have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hrψ : restrict = true → bpRank ψ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hψ h; unfold ISIGMA1_RANK_BOUND; omega
  have hsp1 := B0.internForm_spec hV0 hC0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  have hc1 := B0.internForm_cost_closed hV0 hC0 φ hrφ (fun k hk => hbvars0 k (le_trans hk (le_max_left _ _)))
  have hbv1 := B0.internForm_bvBound hV0 hC0 hWF0.bv0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  rcases h1 : B0.internForm (Rew.emb ▹ φ) with ⟨B1, iφ⟩
  rw [h1] at hsp1 hc1 hbv1; dsimp only at hsp1 hc1 hbv1
  obtain ⟨hE1, hV1, hC1, hr1, hs1, hp1, _, hFφ1⟩ := hsp1
  have hbvars1 : ∀ k ≤ maxBvar ψ, ∃ i, ∃ _ : i < B1.terms.length,
      B1.terms[i].tag = 2 ∧ B1.terms[i].a1 = k ∧ B1.terms[i].a2 = 0 := by
    intro k hk
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k (le_trans hk (le_max_right _ _))
    exact ⟨i, lt_of_lt_of_le hi hE1.terms.length_le,
      by rw [getElem_of_prefix hE1.terms hi]; exact ha,
      by rw [getElem_of_prefix hE1.terms hi]; exact hb,
      by rw [getElem_of_prefix hE1.terms hi]; exact hc⟩
  have hsp2 := B1.internForm_spec hV1 hC1 (Rew.emb ▹ ψ) (fun h => le_trans (bpRank_rew_le _ ψ) (hrψ h))
  have hc2 := B1.internForm_cost_closed hV1 hC1 ψ hrψ hbvars1
  have hbv2 := B1.internForm_bvBound hV1 hC1 hbv1 (Rew.emb ▹ ψ) (fun h => le_trans (bpRank_rew_le _ ψ) (hrψ h))
  rcases h2 : B1.internForm (Rew.emb ▹ ψ) with ⟨B2, iψ⟩
  rw [h2] at hsp2 hc2 hbv2; dsimp only at hsp2 hc2 hbv2
  obtain ⟨hE2, hV2, hC2, hr2, hs2, hp2, _, hFψ2⟩ := hsp2
  have hWF2 : B2.WellFormed restrict :=
    ⟨hV2, hC2, hbv2, DAGBuilder.depthBound_of_forms_le hWF0.depth (hr2.trans hr1) (hE1.forms.trans hE2.forms).length_le⟩
  have hFφ2 : B2.FormAt iφ (Rew.emb ▹ φ) := (show B1.FormAt iφ (Rew.emb ▹ φ) from hFφ1).extends hE2 hV1
  have hsp3 := B2.deriveContra_spec hWF2 hFφ2 hFψ2
  rcases h3 : B2.deriveContra iφ iψ with ⟨B3, sIdx, fIdx⟩; rw [h3] at hsp3; dsimp only at hsp3
  obtain ⟨hE3, hWF3, ht3, hr3, hp3, hl3, hst3, hsIdx3, hSt3⟩ := hsp3
  have hconcl_r : restrict = true → bpRank ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) ≤ ISIGMA1_RANK_BOUND := by
    intro h; simp only [bpRank_imp, bpRank_neg]; have := hφ h; have := hψ h; unfold ISIGMA1_RANK_BOUND; omega
  have hF3 : B3.FormAt fIdx (Rew.emb ▹ ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ))) := by simpa using hSt3.2.2
  have hlast3 : B3.steps[B3.steps.length - 1].form = fIdx := by
    have heq : B3.steps.length - 1 = sIdx := by omega
    simp only [heq]; exact hSt3.2.1
  have hfin := B3.finishSentence hWF3 hconcl_r (by omega) hlast3 hF3
  have hbvars3 : ∀ k ≤ maxBvar ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)), ∃ i, ∃ _ : i < B3.terms.length,
      B3.terms[i].tag = 2 ∧ B3.terms[i].a1 = k ∧ B3.terms[i].a2 = 0 := by
    intro k hk
    have hkM : k ≤ M := by simp only [maxBvar_imp, maxBvar_neg, M] at hk ⊢; omega
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k hkM
    have hE03 := (hE1.trans hE2).trans hE3
    exact ⟨i, lt_of_lt_of_le hi hE03.terms.length_le,
      by rw [getElem_of_prefix hE03.terms hi]; exact ha,
      by rw [getElem_of_prefix hE03.terms hi]; exact hb,
      by rw [getElem_of_prefix hE03.terms hi]; exact hc⟩
  refine ⟨_, ?_, hfin.1⟩
  rw [hfin.2 hbvars3]
  have hB3_len : B3.len = (B2.terms.map TermRec.cost).sum + B3.forms.length + 1 := by
    simp only [DAGBuilder.len, dagProofLen, DAGBuilder.toProof, ht3, hr3, hp3,
      hr2, hr1, hr0, hp2, hp1, hp0, hst3, hs2, hs1, hs0]; simp
  have hcost_empty : (({} : DAGBuilder).terms.map TermRec.cost).sum = 0 := rfl
  rw [hcost_empty, Nat.zero_add] at hcost0
  have hforms0 : B0.forms.length = 0 := by rw [hf0]; rfl
  have htok_c : sentTokLen ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) = 3 + 2 * sentTokLen φ + 2 * sentTokLen ψ := by
    simp only [sentTokLen_imp, sentTokLen_neg]; omega
  rw [hB3_len, htok_c]
  simp only [sentTokLen, C_ax, M] at *
  omega

private lemma checkDAGCore_neg_to_imp_bot (restrict : Bool) (φ : ArithmeticSentence)
    (hφ : restrict = true → bpRank φ ≤ 8) :
    ∃ P : PADAGProof,
      dagProofLen P ≤ C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2 ∧
      checkDAGCore restrict P (∼φ 🡒 (φ 🡒 ⊥)) = true := by
  let M := maxBvar φ
  have hsp0 := ({} : DAGBuilder).internBvarChain_spec (DAGBuilder.valid_empty restrict) DAGBuilder.canon_empty M
  set B0 := ({} : DAGBuilder).internBvarChain M
  obtain ⟨_, hV0, hC0, hf0, hr0, hs0, hp0, hbvars0, hcost0⟩ := hsp0
  have hWF0 : B0.WellFormed restrict :=
    ⟨hV0, hC0, (by intro i hi; rw [hf0] at hi; cases hi), (by intro e he; rw [hr0] at he; cases he)⟩
  have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hsp1 := B0.internForm_spec hV0 hC0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  have hc1 := B0.internForm_cost_closed hV0 hC0 φ hrφ hbvars0
  have hbv1 := B0.internForm_bvBound hV0 hC0 hWF0.bv0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  rcases h1 : B0.internForm (Rew.emb ▹ φ) with ⟨B1, iφ⟩
  rw [h1] at hsp1 hc1 hbv1; dsimp only at hsp1 hc1 hbv1
  obtain ⟨hE1, hV1, hC1, hr1, hs1, hp1, _, hFφ1⟩ := hsp1
  have hWF1 : B1.WellFormed restrict :=
    ⟨hV1, hC1, hbv1, DAGBuilder.depthBound_of_forms_le hWF0.depth hr1 hE1.forms.length_le⟩
  have hsp2 := B1.deriveNegToImpBot_spec hWF1 hFφ1
  rcases h2 : B1.deriveNegToImpBot iφ with ⟨B2, sIdx, fIdx⟩; rw [h2] at hsp2; dsimp only at hsp2
  obtain ⟨hE2, hWF2, ht2, hr2, hp2, hl2, hst2, hsIdx2, hSt2⟩ := hsp2
  have hconcl_r : restrict = true → bpRank (∼φ 🡒 (φ 🡒 ⊥)) ≤ ISIGMA1_RANK_BOUND := by
    intro h; simp only [bpRank_imp, bpRank_neg, bpRank_bot]; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hF2 : B2.FormAt fIdx (Rew.emb ▹ (∼φ 🡒 (φ 🡒 ⊥))) := by simpa using hSt2.2.2
  have hlast2 : B2.steps[B2.steps.length - 1].form = fIdx := by
    have heq : B2.steps.length - 1 = sIdx := by omega
    simp only [heq]; exact hSt2.2.1
  have hfin := B2.finishSentence hWF2 hconcl_r (by omega) hlast2 hF2
  have hbvars2 : ∀ k ≤ maxBvar (∼φ 🡒 (φ 🡒 ⊥)), ∃ i, ∃ _ : i < B2.terms.length,
      B2.terms[i].tag = 2 ∧ B2.terms[i].a1 = k ∧ B2.terms[i].a2 = 0 := by
    intro k hk
    have hkM : k ≤ M := by simp only [maxBvar_imp, maxBvar_neg, maxBvar_bot, M] at hk ⊢; omega
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k hkM
    have hE02 := hE1.trans hE2
    exact ⟨i, lt_of_lt_of_le hi hE02.terms.length_le,
      by rw [getElem_of_prefix hE02.terms hi]; exact ha,
      by rw [getElem_of_prefix hE02.terms hi]; exact hb,
      by rw [getElem_of_prefix hE02.terms hi]; exact hc⟩
  refine ⟨_, ?_, hfin.1⟩
  rw [hfin.2 hbvars2]
  have hB2_len : B2.len = (B1.terms.map TermRec.cost).sum + B2.forms.length + 7 := by
    simp only [DAGBuilder.len, dagProofLen, DAGBuilder.toProof, ht2, hr2, hp2,
      hr1, hr0, hp1, hp0, hst2, hs1, hs0]; simp
  have hcost_empty : (({} : DAGBuilder).terms.map TermRec.cost).sum = 0 := rfl
  rw [hcost_empty, Nat.zero_add] at hcost0
  have hforms0 : B0.forms.length = 0 := by rw [hf0]; rfl
  have htok_c : sentTokLen (∼φ 🡒 (φ 🡒 ⊥)) = 3 + 2 * sentTokLen φ := by
    simp only [sentTokLen_imp, sentTokLen_neg, sentTokLen_bot]; omega
  rw [hB2_len, htok_c]
  simp only [sentTokLen, C_ax, M] at *
  omega

private lemma checkDAGCore_imp_bot_to_neg (restrict : Bool) (φ : ArithmeticSentence)
    (hφ : restrict = true → bpRank φ ≤ 8) :
    ∃ P : PADAGProof,
      dagProofLen P ≤ C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2 ∧
      checkDAGCore restrict P ((φ 🡒 ⊥) 🡒 ∼φ) = true := by
  let M := maxBvar φ
  have hsp0 := ({} : DAGBuilder).internBvarChain_spec (DAGBuilder.valid_empty restrict) DAGBuilder.canon_empty M
  set B0 := ({} : DAGBuilder).internBvarChain M
  obtain ⟨_, hV0, hC0, hf0, hr0, hs0, hp0, hbvars0, hcost0⟩ := hsp0
  have hWF0 : B0.WellFormed restrict :=
    ⟨hV0, hC0, (by intro i hi; rw [hf0] at hi; cases hi), (by intro e he; rw [hr0] at he; cases he)⟩
  have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hsp1 := B0.internForm_spec hV0 hC0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  have hc1 := B0.internForm_cost_closed hV0 hC0 φ hrφ hbvars0
  have hbv1 := B0.internForm_bvBound hV0 hC0 hWF0.bv0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  rcases h1 : B0.internForm (Rew.emb ▹ φ) with ⟨B1, iφ⟩
  rw [h1] at hsp1 hc1 hbv1; dsimp only at hsp1 hc1 hbv1
  obtain ⟨hE1, hV1, hC1, hr1, hs1, hp1, _, hFφ1⟩ := hsp1
  have hWF1 : B1.WellFormed restrict :=
    ⟨hV1, hC1, hbv1, DAGBuilder.depthBound_of_forms_le hWF0.depth hr1 hE1.forms.length_le⟩
  have hsp2 := B1.deriveImpBotToNeg_spec hWF1 hFφ1
  rcases h2 : B1.deriveImpBotToNeg iφ with ⟨B2, sIdx, fIdx⟩; rw [h2] at hsp2; dsimp only at hsp2
  obtain ⟨hE2, hWF2, ht2, hr2, hp2, hl2, hst2, hsIdx2, hSt2⟩ := hsp2
  have hconcl_r : restrict = true → bpRank ((φ 🡒 ⊥) 🡒 ∼φ) ≤ ISIGMA1_RANK_BOUND := by
    intro h; simp only [bpRank_imp, bpRank_neg, bpRank_bot]; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hF2 : B2.FormAt fIdx (Rew.emb ▹ ((φ 🡒 ⊥) 🡒 ∼φ)) := by simpa using hSt2.2.2
  have hlast2 : B2.steps[B2.steps.length - 1].form = fIdx := by
    have heq : B2.steps.length - 1 = sIdx := by omega
    simp only [heq]; exact hSt2.2.1
  have hfin := B2.finishSentence hWF2 hconcl_r (by omega) hlast2 hF2
  have hbvars2 : ∀ k ≤ maxBvar ((φ 🡒 ⊥) 🡒 ∼φ), ∃ i, ∃ _ : i < B2.terms.length,
      B2.terms[i].tag = 2 ∧ B2.terms[i].a1 = k ∧ B2.terms[i].a2 = 0 := by
    intro k hk
    have hkM : k ≤ M := by simp only [maxBvar_imp, maxBvar_neg, maxBvar_bot, M] at hk ⊢; omega
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k hkM
    have hE02 := hE1.trans hE2
    exact ⟨i, lt_of_lt_of_le hi hE02.terms.length_le,
      by rw [getElem_of_prefix hE02.terms hi]; exact ha,
      by rw [getElem_of_prefix hE02.terms hi]; exact hb,
      by rw [getElem_of_prefix hE02.terms hi]; exact hc⟩
  refine ⟨_, ?_, hfin.1⟩
  rw [hfin.2 hbvars2]
  have hB2_len : B2.len = (B1.terms.map TermRec.cost).sum + B2.forms.length + 7 := by
    simp only [DAGBuilder.len, dagProofLen, DAGBuilder.toProof, ht2, hr2, hp2,
      hr1, hr0, hp1, hp0, hst2, hs1, hs0]; simp
  have hcost_empty : (({} : DAGBuilder).terms.map TermRec.cost).sum = 0 := rfl
  rw [hcost_empty, Nat.zero_add] at hcost0
  have hforms0 : B0.forms.length = 0 := by rw [hf0]; rfl
  have htok_c : sentTokLen ((φ 🡒 ⊥) 🡒 ∼φ) = 3 + 2 * sentTokLen φ := by
    simp only [sentTokLen_imp, sentTokLen_neg, sentTokLen_bot]; omega
  rw [hB2_len, htok_c]
  simp only [sentTokLen, C_ax, M] at *
  omega

private lemma checkDAGCore_ax_dne (restrict : Bool) (φ : ArithmeticSentence)
    (hφ : restrict = true → bpRank φ ≤ 8) :
    ∃ P : PADAGProof,
      dagProofLen P ≤ C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2 ∧
      checkDAGCore restrict P (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) = true := by
  let M := maxBvar φ
  have hsp0 := ({} : DAGBuilder).internBvarChain_spec (DAGBuilder.valid_empty restrict) DAGBuilder.canon_empty M
  set B0 := ({} : DAGBuilder).internBvarChain M
  obtain ⟨_, hV0, hC0, hf0, hr0, hs0, hp0, hbvars0, hcost0⟩ := hsp0
  have hWF0 : B0.WellFormed restrict :=
    ⟨hV0, hC0, (by intro i hi; rw [hf0] at hi; cases hi), (by intro e he; rw [hr0] at he; cases he)⟩
  have hrφ : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND := by
    intro h; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hsp1 := B0.internForm_spec hV0 hC0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  have hc1 := B0.internForm_cost_closed hV0 hC0 φ hrφ hbvars0
  have hbv1 := B0.internForm_bvBound hV0 hC0 hWF0.bv0 (Rew.emb ▹ φ) (fun h => le_trans (bpRank_rew_le _ φ) (hrφ h))
  rcases h1 : B0.internForm (Rew.emb ▹ φ) with ⟨B1, iφ⟩
  rw [h1] at hsp1 hc1 hbv1; dsimp only at hsp1 hc1 hbv1
  obtain ⟨hE1, hV1, hC1, hr1, hs1, hp1, _, hFφ1⟩ := hsp1
  have hWF1 : B1.WellFormed restrict :=
    ⟨hV1, hC1, hbv1, DAGBuilder.depthBound_of_forms_le hWF0.depth hr1 hE1.forms.length_le⟩
  have hsp2 := B1.deriveDNE_spec hWF1 hFφ1
  rcases h2 : B1.deriveDNE iφ with ⟨B2, sIdx, fIdx⟩; rw [h2] at hsp2; dsimp only at hsp2
  obtain ⟨hE2, hWF2, ht2, hr2, hp2, hl2, hst2, hsIdx2, hSt2⟩ := hsp2
  have hconcl_r : restrict = true → bpRank (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) ≤ ISIGMA1_RANK_BOUND := by
    intro h; simp only [bpRank_imp, bpRank_bot]; have := hφ h; unfold ISIGMA1_RANK_BOUND; omega
  have hF2 : B2.FormAt fIdx (Rew.emb ▹ (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ)) := by simpa using hSt2.2.2
  have hlast2 : B2.steps[B2.steps.length - 1].form = fIdx := by
    have heq : B2.steps.length - 1 = sIdx := by omega
    simp only [heq]; exact hSt2.2.1
  have hfin := B2.finishSentence hWF2 hconcl_r (by omega) hlast2 hF2
  have hbvars2 : ∀ k ≤ maxBvar (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ), ∃ i, ∃ _ : i < B2.terms.length,
      B2.terms[i].tag = 2 ∧ B2.terms[i].a1 = k ∧ B2.terms[i].a2 = 0 := by
    intro k hk
    have hkM : k ≤ M := by simp only [maxBvar_imp, maxBvar_bot, M] at hk ⊢; omega
    obtain ⟨i, hi, ha, hb, hc⟩ := hbvars0 k hkM
    have hE02 := hE1.trans hE2
    exact ⟨i, lt_of_lt_of_le hi hE02.terms.length_le,
      by rw [getElem_of_prefix hE02.terms hi]; exact ha,
      by rw [getElem_of_prefix hE02.terms hi]; exact hb,
      by rw [getElem_of_prefix hE02.terms hi]; exact hc⟩
  refine ⟨_, ?_, hfin.1⟩
  rw [hfin.2 hbvars2]
  have hB2_len : B2.len = (B1.terms.map TermRec.cost).sum + B2.forms.length + 21 := by
    simp only [DAGBuilder.len, dagProofLen, DAGBuilder.toProof, ht2, hr2, hp2,
      hr1, hr0, hp1, hp0, hst2, hs1, hs0]; simp
  have hcost_empty : (({} : DAGBuilder).terms.map TermRec.cost).sum = 0 := rfl
  rw [hcost_empty, Nat.zero_add] at hcost0
  have hforms0 : B0.forms.length = 0 := by rw [hf0]; rfl
  have htok_c : sentTokLen (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) = 5 + 2 * sentTokLen φ := by
    simp only [sentTokLen_imp, sentTokLen_bot]; omega
  rw [hB2_len, htok_c]
  simp only [sentTokLen, C_ax, M] at *
  omega

private lemma quad_bound_of_sharp {s m : ℕ} (hm : m ≤ s) :
    C_ax * (s + 1) + (m + 1) ^ 2 ≤ C_ax_quad * (s + 1) ^ 2 := by
  have h1 : (m + 1) ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : s + 1 ≤ (s + 1) ^ 2 := by nlinarith
  unfold C_ax_quad
  nlinarith

/-! #### Exported Propositional Hilbert Combinators (Sharp A2 + Quadratic A1 Corollaries) -/

theorem proofSearchPA_ax_k (φ ψ : ArithmeticSentence) :
    proofSearchPA (C_ax * (sentTokLen φ + sentTokLen ψ + 1) +
      (max (maxBvar φ) (maxBvar ψ) + 1) ^ 2) (φ 🡒 ψ 🡒 φ) = true :=
  (proofSearchPA_iff_exists _ _).mpr (checkDAGCore_ax_k false φ ψ (by intro h; cases h) (by intro h; cases h))

theorem proofSearchPA_ax_s (φ ψ χ : ArithmeticSentence) :
    proofSearchPA (C_ax * (sentTokLen φ + sentTokLen ψ + sentTokLen χ + 1) +
      (max (max (maxBvar φ) (maxBvar ψ)) (maxBvar χ) + 1) ^ 2)
      ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) = true :=
  (proofSearchPA_iff_exists _ _).mpr
    (checkDAGCore_ax_s false φ ψ χ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))

theorem proofSearchPA_ax_dne (φ : ArithmeticSentence) :
    proofSearchPA (C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2)
      (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) = true :=
  (proofSearchPA_iff_exists _ _).mpr (checkDAGCore_ax_dne false φ (by intro h; cases h))

theorem proofSearchPA_ax_contra (φ ψ : ArithmeticSentence) :
    proofSearchPA (C_ax * (sentTokLen φ + sentTokLen ψ + 1) +
      (max (maxBvar φ) (maxBvar ψ) + 1) ^ 2) ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) = true :=
  (proofSearchPA_iff_exists _ _).mpr (checkDAGCore_ax_contra false φ ψ (by intro h; cases h) (by intro h; cases h))

theorem proofSearchPA_neg_to_imp_bot (φ : ArithmeticSentence) :
    proofSearchPA (C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2)
      (∼φ 🡒 (φ 🡒 ⊥)) = true :=
  (proofSearchPA_iff_exists _ _).mpr (checkDAGCore_neg_to_imp_bot false φ (by intro h; cases h))

theorem proofSearchPA_imp_bot_to_neg (φ : ArithmeticSentence) :
    proofSearchPA (C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2)
      ((φ 🡒 ⊥) 🡒 ∼φ) = true :=
  (proofSearchPA_iff_exists _ _).mpr (checkDAGCore_imp_bot_to_neg false φ (by intro h; cases h))

theorem proofSearchISigma1_ax_k {φ ψ : ArithmeticSentence}
    (hφ : bpRank φ ≤ 8) (hψ : bpRank ψ ≤ 8) :
    proofSearchISigma1 (C_ax * (sentTokLen φ + sentTokLen ψ + 1) +
      (max (maxBvar φ) (maxBvar ψ) + 1) ^ 2) (φ 🡒 ψ 🡒 φ) = true :=
  (proofSearchISigma1_iff_exists _ _).mpr (checkDAGCore_ax_k true φ ψ (fun _ => hφ) (fun _ => hψ))

theorem proofSearchISigma1_ax_s {φ ψ χ : ArithmeticSentence}
    (hφ : bpRank φ ≤ 8) (hψ : bpRank ψ ≤ 8) (hχ : bpRank χ ≤ 8) :
    proofSearchISigma1 (C_ax * (sentTokLen φ + sentTokLen ψ + sentTokLen χ + 1) +
      (max (max (maxBvar φ) (maxBvar ψ)) (maxBvar χ) + 1) ^ 2)
      ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) = true :=
  (proofSearchISigma1_iff_exists _ _).mpr
    (checkDAGCore_ax_s true φ ψ χ (fun _ => hφ) (fun _ => hψ) (fun _ => hχ))

theorem proofSearchISigma1_ax_dne {φ : ArithmeticSentence} (hφ : bpRank φ ≤ 8) :
    proofSearchISigma1 (C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2)
      (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) = true :=
  (proofSearchISigma1_iff_exists _ _).mpr (checkDAGCore_ax_dne true φ (fun _ => hφ))

theorem proofSearchISigma1_ax_contra {φ ψ : ArithmeticSentence}
    (hφ : bpRank φ ≤ 8) (hψ : bpRank ψ ≤ 8) :
    proofSearchISigma1 (C_ax * (sentTokLen φ + sentTokLen ψ + 1) +
      (max (maxBvar φ) (maxBvar ψ) + 1) ^ 2) ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) = true :=
  (proofSearchISigma1_iff_exists _ _).mpr (checkDAGCore_ax_contra true φ ψ (fun _ => hφ) (fun _ => hψ))

theorem proofSearchISigma1_neg_to_imp_bot {φ : ArithmeticSentence} (hφ : bpRank φ ≤ 8) :
    proofSearchISigma1 (C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2)
      (∼φ 🡒 (φ 🡒 ⊥)) = true :=
  (proofSearchISigma1_iff_exists _ _).mpr (checkDAGCore_neg_to_imp_bot true φ (fun _ => hφ))

theorem proofSearchISigma1_imp_bot_to_neg {φ : ArithmeticSentence} (hφ : bpRank φ ≤ 8) :
    proofSearchISigma1 (C_ax * (sentTokLen φ + 1) + (maxBvar φ + 1) ^ 2)
      ((φ 🡒 ⊥) 🡒 ∼φ) = true :=
  (proofSearchISigma1_iff_exists _ _).mpr (checkDAGCore_imp_bot_to_neg true φ (fun _ => hφ))

theorem proofSearchPA_ax_k_quad (φ ψ : ArithmeticSentence) :
    proofSearchPA (C_ax_quad * (sentTokLen φ + sentTokLen ψ + 1) ^ 2) (φ 🡒 ψ 🡒 φ) = true :=
  proofSearchPA_mono (quad_bound_of_sharp (by have := maxBvar_le_sentTokLen φ; have := maxBvar_le_sentTokLen ψ; omega))
    (proofSearchPA_ax_k φ ψ)

theorem proofSearchPA_ax_s_quad (φ ψ χ : ArithmeticSentence) :
    proofSearchPA (C_ax_quad * (sentTokLen φ + sentTokLen ψ + sentTokLen χ + 1) ^ 2)
      ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) = true :=
  proofSearchPA_mono (quad_bound_of_sharp (by
    have := maxBvar_le_sentTokLen φ; have := maxBvar_le_sentTokLen ψ; have := maxBvar_le_sentTokLen χ; omega))
    (proofSearchPA_ax_s φ ψ χ)

theorem proofSearchPA_ax_dne_quad (φ : ArithmeticSentence) :
    proofSearchPA (C_ax_quad * (sentTokLen φ + 1) ^ 2) (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) = true :=
  proofSearchPA_mono (quad_bound_of_sharp (maxBvar_le_sentTokLen φ)) (proofSearchPA_ax_dne φ)

theorem proofSearchPA_ax_contra_quad (φ ψ : ArithmeticSentence) :
    proofSearchPA (C_ax_quad * (sentTokLen φ + sentTokLen ψ + 1) ^ 2) ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) = true :=
  proofSearchPA_mono (quad_bound_of_sharp (by have := maxBvar_le_sentTokLen φ; have := maxBvar_le_sentTokLen ψ; omega))
    (proofSearchPA_ax_contra φ ψ)

theorem proofSearchPA_neg_to_imp_bot_quad (φ : ArithmeticSentence) :
    proofSearchPA (C_ax_quad * (sentTokLen φ + 1) ^ 2) (∼φ 🡒 (φ 🡒 ⊥)) = true :=
  proofSearchPA_mono (quad_bound_of_sharp (maxBvar_le_sentTokLen φ)) (proofSearchPA_neg_to_imp_bot φ)

theorem proofSearchPA_imp_bot_to_neg_quad (φ : ArithmeticSentence) :
    proofSearchPA (C_ax_quad * (sentTokLen φ + 1) ^ 2) ((φ 🡒 ⊥) 🡒 ∼φ) = true :=
  proofSearchPA_mono (quad_bound_of_sharp (maxBvar_le_sentTokLen φ)) (proofSearchPA_imp_bot_to_neg φ)

theorem proofSearchISigma1_ax_k_quad {φ ψ : ArithmeticSentence}
    (hφ : bpRank φ ≤ 8) (hψ : bpRank ψ ≤ 8) :
    proofSearchISigma1 (C_ax_quad * (sentTokLen φ + sentTokLen ψ + 1) ^ 2) (φ 🡒 ψ 🡒 φ) = true :=
  proofSearchISigma1_mono (quad_bound_of_sharp (by have := maxBvar_le_sentTokLen φ; have := maxBvar_le_sentTokLen ψ; omega))
    (proofSearchISigma1_ax_k hφ hψ)

theorem proofSearchISigma1_ax_s_quad {φ ψ χ : ArithmeticSentence}
    (hφ : bpRank φ ≤ 8) (hψ : bpRank ψ ≤ 8) (hχ : bpRank χ ≤ 8) :
    proofSearchISigma1 (C_ax_quad * (sentTokLen φ + sentTokLen ψ + sentTokLen χ + 1) ^ 2)
      ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) = true :=
  proofSearchISigma1_mono (quad_bound_of_sharp (by
    have := maxBvar_le_sentTokLen φ; have := maxBvar_le_sentTokLen ψ; have := maxBvar_le_sentTokLen χ; omega))
    (proofSearchISigma1_ax_s hφ hψ hχ)

theorem proofSearchISigma1_ax_dne_quad {φ : ArithmeticSentence} (hφ : bpRank φ ≤ 8) :
    proofSearchISigma1 (C_ax_quad * (sentTokLen φ + 1) ^ 2) (((φ 🡒 ⊥) 🡒 ⊥) 🡒 φ) = true :=
  proofSearchISigma1_mono (quad_bound_of_sharp (maxBvar_le_sentTokLen φ)) (proofSearchISigma1_ax_dne hφ)

theorem proofSearchISigma1_ax_contra_quad {φ ψ : ArithmeticSentence}
    (hφ : bpRank φ ≤ 8) (hψ : bpRank ψ ≤ 8) :
    proofSearchISigma1 (C_ax_quad * (sentTokLen φ + sentTokLen ψ + 1) ^ 2) ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) = true :=
  proofSearchISigma1_mono (quad_bound_of_sharp (by have := maxBvar_le_sentTokLen φ; have := maxBvar_le_sentTokLen ψ; omega))
    (proofSearchISigma1_ax_contra hφ hψ)

theorem proofSearchISigma1_neg_to_imp_bot_quad {φ : ArithmeticSentence} (hφ : bpRank φ ≤ 8) :
    proofSearchISigma1 (C_ax_quad * (sentTokLen φ + 1) ^ 2) (∼φ 🡒 (φ 🡒 ⊥)) = true :=
  proofSearchISigma1_mono (quad_bound_of_sharp (maxBvar_le_sentTokLen φ)) (proofSearchISigma1_neg_to_imp_bot hφ)

theorem proofSearchISigma1_imp_bot_to_neg_quad {φ : ArithmeticSentence} (hφ : bpRank φ ≤ 8) :
    proofSearchISigma1 (C_ax_quad * (sentTokLen φ + 1) ^ 2) ((φ 🡒 ⊥) 🡒 ∼φ) = true :=
  proofSearchISigma1_mono (quad_bound_of_sharp (maxBvar_le_sentTokLen φ)) (proofSearchISigma1_imp_bot_to_neg hφ)

/-! ### 3B. Existential Hilbert Propositional Sequent Library -/

private lemma DAGBuilder.exists_internForm {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) (φ : Proposition ℒₒᵣ)
    (hr : restrict = true → bpRank φ ≤ ISIGMA1_RANK_BOUND) :
    ∃ B' i, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.FormAt i φ := by
  have hsp := B.internForm_spec hWF.valid hWF.canon φ hr
  have hbv := B.internForm_bvBound hWF.valid hWF.canon hWF.bv0 φ hr
  rcases h1 : B.internForm φ with ⟨B1, i⟩; rw [h1] at hsp hbv; dsimp only at hsp hbv
  obtain ⟨hE, hV, hC, hrw, _, _, _, hF⟩ := hsp
  exact ⟨B1, i, hE, ⟨hV, hC, hbv, DAGBuilder.depthBound_of_forms_le hWF.depth hrw hE.forms.length_le⟩, hF⟩

private lemma DAGBuilder.exists_deriveVerum {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f ⊤ := by
  have hsp := B.deriveVerum_spec hWF
  rcases h1 : B.deriveVerum with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2.2⟩

private lemma DAGBuilder.exists_deriveK {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (φ 🡒 ψ 🡒 φ) := by
  have hsp := B.deriveK_spec hWF hP hQ
  rcases h1 : B.deriveK iP iQ with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2.2⟩

private lemma DAGBuilder.exists_deriveS {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ iR : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) (hR : B.FormAt iR χ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      B'.StepAt s f ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 (φ 🡒 χ)) := by
  have hsp := B.deriveS_spec hWF hP hQ hR
  rcases h1 : B.deriveS iP iQ iR with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2.2⟩

private lemma DAGBuilder.exists_deriveContra {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      B'.StepAt s f ((∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ)) := by
  have hsp := B.deriveContra_spec hWF hP hQ
  rcases h1 : B.deriveContra iP iQ with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2.2⟩

private lemma DAGBuilder.exists_deriveMP {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {sImp fImp sAnt fAnt : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hImp : B.StepAt sImp fImp (φ 🡒 ψ)) (hAnt : B.StepAt sAnt fAnt φ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      0 < B'.steps.length ∧ s = B'.steps.length - 1 ∧ B'.StepAt s f ψ := by
  have hsp := B.deriveMP_spec hWF hImp hAnt
  rcases h1 : B.deriveMP sImp sAnt with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  obtain ⟨hE, hWF1, _, _, _, _, hlen, hs, hSt⟩ := hsp
  exact ⟨B1, s, f, hE, hWF1, by omega, by omega, hSt⟩

private lemma DAGBuilder.exists_deriveComp {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {sAB fAB sBC fBC : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (h1 : B.StepAt sAB fAB (φ 🡒 ψ)) (h2 : B.StepAt sBC fBC (ψ 🡒 χ)) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (φ 🡒 χ) := by
  have hsp := B.deriveComp_spec hWF h1 h2
  rcases hc : B.deriveComp sAB sBC with ⟨B1, s, f⟩; rw [hc] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2.2⟩

private lemma DAGBuilder.exists_deriveNegToImpBot {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (∼φ 🡒 (φ 🡒 ⊥)) := by
  have hsp := B.deriveNegToImpBot_spec hWF hP
  rcases h1 : B.deriveNegToImpBot iP with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2.2⟩

private lemma DAGBuilder.exists_deriveImpBotToNeg {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f ((φ 🡒 ⊥) 🡒 ∼φ) := by
  have hsp := B.deriveImpBotToNeg_spec hWF hP
  rcases h1 : B.deriveImpBotToNeg iP with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2.2⟩

private lemma DAGBuilder.exists_deriveId {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (φ 🡒 φ) := by
  obtain ⟨B1, sK1, fK1, hE1, hWF1, hStK1⟩ := B.exists_deriveK hWF hP hP
  obtain ⟨_, iPP, _, _, hFPP⟩ := B1.unwrapImp_of_formAt hWF1.valid hStK1.2.2
  have hP1 := hP.extends hE1 hWF.valid
  obtain ⟨B2, sK2, fK2, hE2, hWF2, hStK2⟩ := B1.exists_deriveK hWF1 hP1 hFPP
  have hP2 := hP1.extends hE2 hWF1.valid
  have hFPP2 := hFPP.extends hE2 hWF1.valid
  obtain ⟨B3, sS, fS, hE3, hWF3, hStS⟩ := B2.exists_deriveS hWF2 hP2 hFPP2 hP2
  obtain ⟨B4, s1, f1, hE4, hWF4, _, _, hSt1⟩ := B3.exists_deriveMP hWF3 hStS (hStK2.extends hE3 hWF2.valid)
  obtain ⟨B5, s2, f2, hE5, hWF5, _, _, hSt2⟩ :=
    B4.exists_deriveMP hWF4 hSt1 (hStK1.extends ((hE2.trans hE3).trans hE4) hWF1.valid)
  exact ⟨B5, s2, f2, (((hE1.trans hE2).trans hE3).trans hE4).trans hE5, hWF5, hSt2⟩

private lemma DAGBuilder.exists_bringToEnd {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {s f : ℕ} {φ : Proposition ℒₒᵣ} (hSt : B.StepAt s f φ) :
    ∃ B' s' f', B.Extends B' ∧ B'.WellFormed restrict ∧
      0 < B'.steps.length ∧ s' = B'.steps.length - 1 ∧ B'.StepAt s' f' φ := by
  obtain ⟨B1, sId, fId, hE1, hWF1, hStId⟩ := B.exists_deriveId hWF hSt.2.2
  obtain ⟨B2, s', f', hE2, hWF2, hpos, hs', hSt'⟩ :=
    B1.exists_deriveMP hWF1 hStId (hSt.extends hE1 hWF.valid)
  exact ⟨B2, s', f', hE1.trans hE2, hWF2, hpos, hs', hSt'⟩

private lemma DAGBuilder.exists_deriveBotElim {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (⊥ 🡒 φ) := by
  obtain ⟨B1, sTop, iTop, hE1, hWF1, hStTop⟩ := B.exists_deriveVerum hWF
  have hP1 := hP.extends hE1 hWF.valid
  have hNP1 := hP1.neg hWF1.valid
  have hiTop := hStTop.2.2.1
  have hBot1 : B1.FormAt B1.forms[iTop].neg ⊥ := by simpa using hStTop.2.2.neg hWF1.valid
  obtain ⟨B2, sK, fK, hE2, hWF2, hStK⟩ := B1.exists_deriveK hWF1 hStTop.2.2 hNP1
  obtain ⟨B3, s1, f1, hE3, hWF3, _, _, hSt1⟩ := B2.exists_deriveMP hWF2 hStK (hStTop.extends hE2 hWF1.valid)
  have hSt1' : B3.StepAt s1 f1 (∼φ 🡒 ∼(⊥ : Proposition ℒₒᵣ)) := by simpa using hSt1
  obtain ⟨B4, sC, fC, hE4, hWF4, hStC⟩ :=
    B3.exists_deriveContra hWF3 (hP1.extends (hE2.trans hE3) hWF1.valid) (hBot1.extends (hE2.trans hE3) hWF1.valid)
  obtain ⟨B5, sOut, fOut, hE5, hWF5, _, _, hStOut⟩ := B4.exists_deriveMP hWF4 hStC (hSt1'.extends hE4 hWF3.valid)
  exact ⟨B5, sOut, fOut, (((hE1.trans hE2).trans hE3).trans hE4).trans hE5, hWF5, hStOut⟩

private lemma DAGBuilder.exists_deriveOrSwapImp {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f ((φ ⋎ ψ) 🡒 (ψ ⋎ φ)) := by
  obtain ⟨B1, sC, fC, hE1, hWF1, hStC⟩ := B.exists_deriveContra hWF hP (hQ.neg hWF.valid)
  exact ⟨B1, sC, fC, hE1, hWF1, by simpa [imp_neg_eq_or] using hStC⟩

private lemma DAGBuilder.exists_deriveOrSwap {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {s f : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hSt : B.StepAt s f (φ ⋎ ψ)) :
    ∃ B' s' f', B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s' f' (ψ ⋎ φ) := by
  have hSt' : B.StepAt s f (∼φ 🡒 ψ) := by rwa [imp_neg_eq_or]
  obtain ⟨iNP, iQ, _, hFNP, hFQ⟩ := B.unwrapImp_of_formAt hWF.valid hSt'.2.2
  have hiNP := hFNP.1
  have hFP : B.FormAt B.forms[iNP].neg φ := by simpa using hFNP.neg hWF.valid
  obtain ⟨B1, sSw, fSw, hE1, hWF1, hStSw⟩ := B.exists_deriveOrSwapImp hWF hFP hFQ
  obtain ⟨B2, s', f', hE2, hWF2, _, _, hSt'⟩ := B1.exists_deriveMP hWF1 hStSw (hSt.extends hE1 hWF.valid)
  exact ⟨B2, s', f', hE1.trans hE2, hWF2, hSt'⟩

private lemma DAGBuilder.exists_derivePostComp {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iA sBC fBC : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (hA : B.FormAt iA φ) (hBC : B.StepAt sBC fBC (ψ 🡒 χ)) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      B'.StepAt s f ((φ 🡒 ψ) 🡒 (φ 🡒 χ)) := by
  obtain ⟨iB, iC, _, hFB, hFC⟩ := B.unwrapImp_of_formAt hWF.valid hBC.2.2
  obtain ⟨B1, sK, fK, hE1, hWF1, hStK⟩ := B.exists_deriveK hWF hBC.2.2 hA
  obtain ⟨B2, s1, f1, hE2, hWF2, _, _, hSt1⟩ := B1.exists_deriveMP hWF1 hStK (hBC.extends hE1 hWF.valid)
  have hE12 := hE1.trans hE2
  obtain ⟨B3, sS, fS, hE3, hWF3, hStS⟩ :=
    B2.exists_deriveS hWF2 (hA.extends hE12 hWF.valid) (hFB.extends hE12 hWF.valid) (hFC.extends hE12 hWF.valid)
  obtain ⟨B4, sOut, fOut, hE4, hWF4, _, _, hStOut⟩ := B3.exists_deriveMP hWF3 hStS (hSt1.extends hE3 hWF2.valid)
  exact ⟨B4, sOut, fOut, (hE12.trans hE3).trans hE4, hWF4, hStOut⟩

private lemma DAGBuilder.exists_deriveDisjIntroR {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (ψ 🡒 (φ ⋎ ψ)) := by
  obtain ⟨B1, sK, fK, hE1, hWF1, hStK⟩ := B.exists_deriveK hWF hQ (hP.neg hWF.valid)
  exact ⟨B1, sK, fK, hE1, hWF1, by simpa [imp_neg_eq_or] using hStK⟩

private lemma DAGBuilder.exists_deriveDisjIntroL {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : Proposition ℒₒᵣ}
    (hP : B.FormAt iP φ) (hQ : B.FormAt iQ ψ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (φ 🡒 (φ ⋎ ψ)) := by
  obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := B.exists_deriveDisjIntroR hWF hQ hP
  obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ :=
    B1.exists_deriveOrSwapImp hWF1 (hQ.extends hE1 hWF.valid) (hP.extends hE1 hWF.valid)
  obtain ⟨B3, sOut, fOut, hE3, hWF3, hStOut⟩ := B2.exists_deriveComp hWF2 (hSt1.extends hE2 hWF1.valid) hSt2
  exact ⟨B3, sOut, fOut, (hE1.trans hE2).trans hE3, hWF3, hStOut⟩

private lemma DAGBuilder.exists_derivePeirceBot {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f ((∼φ 🡒 φ) 🡒 φ) := by
  obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := B.exists_deriveNegToImpBot hWF hP
  obtain ⟨iNP, iPB, _, hFNP, hFPB⟩ := B1.unwrapImp_of_formAt hWF1.valid hSt1.2.2
  obtain ⟨_, iBot, _, _, hFBot⟩ := B1.unwrapImp_of_formAt hWF1.valid hFPB
  have hP1 := hP.extends hE1 hWF.valid
  obtain ⟨B2, sS, fS, hE2, hWF2, hStS⟩ := B1.exists_deriveS hWF1 hFNP hP1 hFBot
  obtain ⟨B3, s2, f2, hE3, hWF3, _, _, hSt2⟩ := B2.exists_deriveMP hWF2 hStS (hSt1.extends hE2 hWF1.valid)
  obtain ⟨B4, s3, f3, hE4, hWF4, hSt3⟩ := B3.exists_deriveImpBotToNeg hWF3 (hFNP.extends (hE2.trans hE3) hWF1.valid)
  have hSt3' : B4.StepAt s3 f3 ((∼φ 🡒 ⊥) 🡒 φ) := by simpa using hSt3
  obtain ⟨B5, sOut, fOut, hE5, hWF5, hStOut⟩ := B4.exists_deriveComp hWF4 (hSt2.extends hE4 hWF3.valid) hSt3'
  exact ⟨B5, sOut, fOut, (((hE1.trans hE2).trans hE3).trans hE4).trans hE5, hWF5, hStOut⟩

private lemma DAGBuilder.exists_deriveOrElim {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {sAC fAC sBC fBC : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (hAC : B.StepAt sAC fAC (φ 🡒 χ)) (hBC : B.StepAt sBC fBC (ψ 🡒 χ)) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f ((φ ⋎ ψ) 🡒 χ) := by
  obtain ⟨iP, iC, _, hFP, hFC⟩ := B.unwrapImp_of_formAt hWF.valid hAC.2.2
  obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := B.exists_derivePostComp hWF (hFP.neg hWF.valid) hBC
  have hSt1' : B1.StepAt s1 f1 ((φ ⋎ ψ) 🡒 (φ ⋎ χ)) := by simpa [imp_neg_eq_or] using hSt1
  obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ :=
    B1.exists_deriveOrSwapImp hWF1 (hFP.extends hE1 hWF.valid) (hFC.extends hE1 hWF.valid)
  have hSt2' : B2.StepAt s2 f2 ((φ ⋎ χ) 🡒 (∼χ 🡒 φ)) := by simpa [imp_neg_eq_or] using hSt2
  obtain ⟨B3, s12, f12, hE3, hWF3, hSt12⟩ := B2.exists_deriveComp hWF2 (hSt1'.extends hE2 hWF1.valid) hSt2'
  have hE03 := (hE1.trans hE2).trans hE3
  have hFC3 := hFC.extends hE03 hWF.valid
  obtain ⟨B4, s3, f3, hE4, hWF4, hSt3⟩ :=
    B3.exists_derivePostComp hWF3 (hFC3.neg hWF3.valid) (hAC.extends hE03 hWF.valid)
  obtain ⟨B5, s123, f123, hE5, hWF5, hSt123⟩ := B4.exists_deriveComp hWF4 (hSt12.extends hE4 hWF3.valid) hSt3
  obtain ⟨B6, s4, f4, hE6, hWF6, hSt4⟩ :=
    B5.exists_derivePeirceBot hWF5 (hFC3.extends (hE4.trans hE5) hWF3.valid)
  obtain ⟨B7, sOut, fOut, hE7, hWF7, hStOut⟩ := B6.exists_deriveComp hWF6 (hSt123.extends hE6 hWF5.valid) hSt4
  exact ⟨B7, sOut, fOut, (((hE03.trans hE4).trans hE5).trans hE6).trans hE7, hWF7, hStOut⟩

private lemma DAGBuilder.exists_deriveAndDist {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {s1 f1 s2 f2 : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (h1 : B.StepAt s1 f1 (φ ⋎ χ)) (h2 : B.StepAt s2 f2 (ψ ⋎ χ)) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f ((φ ⋏ ψ) ⋎ χ) := by
  have h1' : B.StepAt s1 f1 (∼φ 🡒 χ) := by rwa [imp_neg_eq_or]
  have h2' : B.StepAt s2 f2 (∼ψ 🡒 χ) := by rwa [imp_neg_eq_or]
  obtain ⟨B1, s, f, hE, hWF1, hSt⟩ := B.exists_deriveOrElim hWF h1' h2'
  exact ⟨B1, s, f, hE, hWF1, by rwa [and_or_eq_neg_or_imp]⟩

private lemma DAGBuilder.exists_deriveOrAssocL {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {s f : ℕ} {φ ψ χ : Proposition ℒₒᵣ}
    (hSt : B.StepAt s f (φ ⋎ (ψ ⋎ χ))) :
    ∃ B' s' f', B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s' f' ((φ ⋎ ψ) ⋎ χ) := by
  have hSt1 : B.StepAt s f (∼φ 🡒 (ψ ⋎ χ)) := by rwa [imp_neg_eq_or]
  obtain ⟨iNP, iQR, _, hFNP, hFQR⟩ := B.unwrapImp_of_formAt hWF.valid hSt1.2.2
  have hiNP := hFNP.1
  have hFP : B.FormAt B.forms[iNP].neg φ := by simpa using hFNP.neg hWF.valid
  have hFQR' : B.FormAt iQR (∼ψ 🡒 χ) := by rwa [imp_neg_eq_or]
  obtain ⟨iNQ, iR, _, hFNQ, hFR⟩ := B.unwrapImp_of_formAt hWF.valid hFQR'
  have hiNQ := hFNQ.1
  have hFQ : B.FormAt B.forms[iNQ].neg ψ := by simpa using hFNQ.neg hWF.valid
  obtain ⟨B1, sPL, fPL, hE1, hWF1, hStPL⟩ := B.exists_deriveDisjIntroL hWF hFP hFQ
  obtain ⟨_, iPQ, _, _, hFPQ⟩ := B1.unwrapImp_of_formAt hWF1.valid hStPL.2.2
  obtain ⟨B2, sQL, fQL, hE2, hWF2, hStQL⟩ :=
    B1.exists_deriveDisjIntroR hWF1 (hFP.extends hE1 hWF.valid) (hFQ.extends hE1 hWF.valid)
  have hFR2 := hFR.extends (hE1.trans hE2) hWF.valid
  have hFPQ2 := hFPQ.extends hE2 hWF1.valid
  obtain ⟨B3, sPQL, fPQL, hE3, hWF3, hStPQL⟩ := B2.exists_deriveDisjIntroL hWF2 hFPQ2 hFR2
  obtain ⟨B4, sR, fR, hE4, hWF4, hStR⟩ :=
    B3.exists_deriveDisjIntroR hWF3 (hFPQ2.extends hE3 hWF2.valid) (hFR2.extends hE3 hWF2.valid)
  obtain ⟨B5, sP, fP, hE5, hWF5, hStP⟩ :=
    B4.exists_deriveComp hWF4 (hStPL.extends ((hE2.trans hE3).trans hE4) hWF1.valid) (hStPQL.extends hE4 hWF3.valid)
  obtain ⟨B6, sQ, fQ, hE6, hWF6, hStQ⟩ :=
    B5.exists_deriveComp hWF5 (hStQL.extends ((hE3.trans hE4).trans hE5) hWF2.valid)
      (hStPQL.extends (hE4.trans hE5) hWF3.valid)
  obtain ⟨B7, sQR, fQR, hE7, hWF7, hStQR⟩ :=
    B6.exists_deriveOrElim hWF6 hStQ (hStR.extends (hE5.trans hE6) hWF4.valid)
  obtain ⟨B8, sImp, fImp, hE8, hWF8, hStImp⟩ :=
    B7.exists_deriveOrElim hWF7 (hStP.extends (hE6.trans hE7) hWF5.valid) hStQR
  have hE08 := ((((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6).trans hE7).trans hE8
  obtain ⟨B9, s', f', hE9, hWF9, _, _, hSt'⟩ := B8.exists_deriveMP hWF8 hStImp (hSt.extends hE08 hWF.valid)
  exact ⟨B9, s', f', hE08.trans hE9, hWF9, hSt'⟩

/-- Right-associated disjunction of a list of propositions (`[] ↦ ⊥`). -/
def disjList : List (Proposition ℒₒᵣ) → Proposition ℒₒᵣ
  | [] => ⊥
  | φ :: L => φ ⋎ disjList L

lemma bpRank_disjList_le {L : List (Proposition ℒₒᵣ)} {R : ℕ}
    (hL : ∀ φ ∈ L, bpRank φ ≤ R) : bpRank (disjList L) ≤ R := by
  induction L with
  | nil => simp [disjList, bpRank_bot]
  | cons a L ih =>
    simp only [disjList, bpRank_or]
    exact max_le (hL a (by simp)) (ih (fun x hx => hL x (by simp [hx])))

lemma DAGBuilder.exists_deriveMemDisj {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {φ : Proposition ℒₒᵣ} {L : List (Proposition ℒₒᵣ)}
    (hmem : φ ∈ L) (hrL : restrict = true → ∀ ψ ∈ L, bpRank ψ ≤ ISIGMA1_RANK_BOUND) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (φ 🡒 disjList L) := by
  induction L generalizing B with
  | nil => cases hmem
  | cons a L ih =>
    simp only [List.mem_cons] at hmem
    have hra : restrict = true → bpRank a ≤ ISIGMA1_RANK_BOUND := fun h => hrL h a (by simp)
    have hrTail : restrict = true → ∀ ψ ∈ L, bpRank ψ ≤ ISIGMA1_RANK_BOUND :=
      fun h ψ hψ => hrL h ψ (by simp [hψ])
    have hrD : restrict = true → bpRank (disjList L) ≤ ISIGMA1_RANK_BOUND :=
      fun h => bpRank_disjList_le (hrTail h)
    rcases hmem with rfl | hmem'
    · obtain ⟨B1, ia, hE1, hWF1, hFa⟩ := B.exists_internForm hWF φ hra
      obtain ⟨B2, iD, hE2, hWF2, hFD⟩ := B1.exists_internForm hWF1 (disjList L) hrD
      obtain ⟨B3, s, f, hE3, hWF3, hSt⟩ :=
        B2.exists_deriveDisjIntroL hWF2 (hFa.extends hE2 hWF1.valid) hFD
      exact ⟨B3, s, f, (hE1.trans hE2).trans hE3, hWF3, hSt⟩
    · obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ih hWF hmem' hrTail
      obtain ⟨_, iD, _, _, hFD⟩ := B1.unwrapImp_of_formAt hWF1.valid hSt1.2.2
      obtain ⟨B2, ia, hE2, hWF2, hFa⟩ := B1.exists_internForm hWF1 a hra
      obtain ⟨B3, s2, f2, hE3, hWF3, hSt2⟩ :=
        B2.exists_deriveDisjIntroR hWF2 hFa (hFD.extends hE2 hWF1.valid)
      obtain ⟨B4, s, f, hE4, hWF4, hSt⟩ :=
        B3.exists_deriveComp hWF3 (hSt1.extends (hE2.trans hE3) hWF1.valid) hSt2
      exact ⟨B4, s, f, ((hE1.trans hE2).trans hE3).trans hE4, hWF4, hSt⟩

lemma DAGBuilder.exists_deriveDisjSubset {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {L₁ L₂ : List (Proposition ℒₒᵣ)}
    (hsub : ∀ φ ∈ L₁, φ ∈ L₂)
    (hrL₂ : restrict = true → ∀ ψ ∈ L₂, bpRank ψ ≤ ISIGMA1_RANK_BOUND) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (disjList L₁ 🡒 disjList L₂) := by
  induction L₁ generalizing B with
  | nil =>
    obtain ⟨B1, iD, hE1, hWF1, hFD⟩ :=
      B.exists_internForm hWF (disjList L₂) (fun h => bpRank_disjList_le (hrL₂ h))
    obtain ⟨B2, s, f, hE2, hWF2, hSt⟩ := B1.exists_deriveBotElim hWF1 hFD
    exact ⟨B2, s, f, hE1.trans hE2, hWF2, hSt⟩
  | cons a L₁ ih =>
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := B.exists_deriveMemDisj hWF (hsub a (by simp)) hrL₂
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := ih hWF1 (fun x hx => hsub x (by simp [hx]))
    obtain ⟨B3, s, f, hE3, hWF3, hSt⟩ :=
      B2.exists_deriveOrElim hWF2 (hSt1.extends hE2 hWF1.valid) hSt2
    exact ⟨B3, s, f, (hE1.trans hE2).trans hE3, hWF3, hSt⟩

/-! ### 4. Universal Instantiation with `O(log₂ n)` Cost (`checkDAGCore_all_elim_bnum`) -/

lemma shiftParseSeg_map_tok (dp : ℕ) (seg : List ParseRec) :
    (shiftParseSeg dp seg).map ParseRec.tok = seg.map ParseRec.tok := by
  simp [shiftParseSeg]

/-- Non-canonical binary numeral emitter: pushes `≤ 4 * Nat.log2 k + 1` cost-1 terms with
`minBv = 0, pos = 1` and builds a matching relative Polish parse segment for `bnumAux k`. -/
def DAGBuilder.pushBnum (B : DAGBuilder) : ℕ → DAGBuilder × ℕ × List ParseRec
  | 0 =>
    let (B1, i0) := B.pushTerm ⟨0, 0, 0, 0, 1⟩
    (B1, i0, [⟨TOK_ZERO, 1, i0, 0⟩])
  | 1 =>
    let (B1, i1) := B.pushTerm ⟨1, 0, 0, 0, 1⟩
    (B1, i1, [⟨TOK_ONE, 1, i1, 0⟩])
  | k + 2 =>
    let q := (k + 2) / 2
    have : q < k + 2 := Nat.div_lt_self (by omega) (by decide)
    let (B1, iQ, segQ) := B.pushBnum q
    let (B2, iOne) := B1.pushTerm ⟨1, 0, 0, 0, 1⟩
    let (B3, iTwo) := B2.pushTerm ⟨4, iOne, iOne, 0, 1⟩
    let segOne : List ParseRec := [⟨TOK_ONE, 1, iOne, 0⟩]
    let segTwo : List ParseRec :=
      ⟨TOK_ADD, 3, iTwo, 0⟩ :: (shiftParseSeg 1 segOne ++ shiftParseSeg 2 segOne)
    let (B4, iBase) := B3.pushTerm ⟨5, iTwo, iQ, 0, 1⟩
    let segBase : List ParseRec :=
      ⟨TOK_MUL, 1 + segTwo.length + segQ.length, iBase, 0⟩ ::
        (shiftParseSeg 1 segTwo ++ shiftParseSeg (1 + segTwo.length) segQ)
    if (k + 2) % 2 = 0 then
      (B4, iBase, segBase)
    else
      let (B5, iOut) := B4.pushTerm ⟨4, iBase, iOne, 0, 1⟩
      let segOut : List ParseRec :=
        ⟨TOK_ADD, 1 + segBase.length + segOne.length, iOut, 0⟩ ::
          (shiftParseSeg 1 segBase ++ shiftParseSeg (1 + segBase.length) segOne)
      (B5, iOut, segOut)
termination_by k => k

lemma parseSegOk_singleton_const_term {terms : List TermRec} {forms : List FormRec}
    {tok tag idx : ℕ} (htok_tag : (tok = TOK_ZERO ∧ tag = 0) ∨ (tok = TOK_ONE ∧ tag = 1))
    (hi : idx < terms.length) (htg : terms[idx].tag = tag) :
    parseSegOk terms forms [⟨tok, 1, idx, 0⟩] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  rw [parseRecOk_some (show GetElem?.getElem? [⟨tok, 1, idx, 0⟩] 0 = some ⟨tok, 1, idx, 0⟩ from rfl)]
  dsimp only
  rw [List.getElem?_eq_getElem hi]
  rcases htok_tag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [TOK_ZERO, TOK_ONE, hi, htg]

lemma DAGBuilder.pushBnum_spec {restrict : Bool} (k : ℕ) :
    ∀ (B : DAGBuilder), B.Valid restrict →
      let res := B.pushBnum k
      B.Extends res.1 ∧ res.1.Valid restrict ∧
      res.1.forms = B.forms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
      (res.1.terms.map TermRec.cost).sum ≤ (B.terms.map TermRec.cost).sum + 4 * Nat.log2 k + 1 ∧
      (∃ hi : res.2.1 < res.1.terms.length,
        res.1.terms[res.2.1].minBv = 0 ∧ res.1.terms[res.2.1].pos = 1) ∧
      parseSegOk res.1.terms res.1.forms res.2.2 ∧
      (0 < res.2.2.length ∧ res.2.2[0]?.map ParseRec.isForm = some 0 ∧
        res.2.2[0]?.map ParseRec.node = some res.2.1 ∧
        res.2.2[0]?.map ParseRec.endPos = some res.2.2.length) ∧
      (∀ d : ℕ, res.2.2.map ParseRec.tok = toksOfTerm (bnumAux k : ClosedSemiterm ℒₒᵣ d)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro B hV
    match k with
    | 0 =>
      rw [DAGBuilder.pushBnum]
      dsimp only
      have hok0 : termRecOk (B.terms ++ [⟨0, 0, 0, 0, 1⟩]) B.terms.length = true := by
        simp [termRecOk]
      have hV1 := B.pushTerm_valid hV hok0
      have hi0 : B.terms.length < (B.pushTerm ⟨0, 0, 0, 0, 1⟩).1.terms.length := by
        simp [DAGBuilder.pushTerm]
      have htg0 : (B.pushTerm ⟨0, 0, 0, 0, 1⟩).1.terms[B.terms.length].tag = 0 := by
        simp [DAGBuilder.pushTerm]
      refine ⟨B.pushTerm_extends _, hV1, rfl, rfl, rfl, rfl, ?_,
        ⟨hi0, by simp [DAGBuilder.pushTerm], by simp [DAGBuilder.pushTerm]⟩,
        parseSegOk_singleton_const_term (Or.inl ⟨rfl, rfl⟩) hi0 htg0,
        ⟨by simp, rfl, rfl, rfl⟩, fun d => by simp [bnumAux_zero, toksOfTerm]⟩
      simp [DAGBuilder.pushTerm, TermRec.cost]
    | 1 =>
      rw [DAGBuilder.pushBnum]
      dsimp only
      have hok1 : termRecOk (B.terms ++ [⟨1, 0, 0, 0, 1⟩]) B.terms.length = true := by
        simp [termRecOk]
      have hV1 := B.pushTerm_valid hV hok1
      have hi1 : B.terms.length < (B.pushTerm ⟨1, 0, 0, 0, 1⟩).1.terms.length := by
        simp [DAGBuilder.pushTerm]
      have htg1 : (B.pushTerm ⟨1, 0, 0, 0, 1⟩).1.terms[B.terms.length].tag = 1 := by
        simp [DAGBuilder.pushTerm]
      refine ⟨B.pushTerm_extends _, hV1, rfl, rfl, rfl, rfl, ?_,
        ⟨hi1, by simp [DAGBuilder.pushTerm], by simp [DAGBuilder.pushTerm]⟩,
        parseSegOk_singleton_const_term (Or.inr ⟨rfl, rfl⟩) hi1 htg1,
        ⟨by simp, rfl, rfl, rfl⟩, fun d => by simp [bnumAux_one, toksOfTerm]⟩
      simp [DAGBuilder.pushTerm, TermRec.cost]
    | k + 2 =>
      have hq_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have hlog : Nat.log2 ((k + 2) / 2) + 1 ≤ Nat.log2 (k + 2) := by
        have hpow : 2 ^ (Nat.log2 ((k + 2) / 2) + 1) ≤ k + 2 := by
          have := Nat.log2_self_le (show (k + 2) / 2 ≠ 0 by omega)
          rw [pow_succ]; omega
        exact (Nat.le_log2 (by omega)).mpr hpow
      have hspQ := ih ((k + 2) / 2) hq_lt B hV
      rw [DAGBuilder.pushBnum]
      dsimp only
      rcases h1 : B.pushBnum ((k + 2) / 2) with ⟨B1, iQ, segQ⟩
      rw [h1] at hspQ; dsimp only [DAGBuilder.pushTerm] at hspQ ⊢
      obtain ⟨hE1, hV1, hf1, hr1, hs1, hp1, hcost1, ⟨hiQ, hQmb, hQpos⟩, hsegQ,
        ⟨hneQ, hQf0, hQnode, hQend⟩, hQtoks⟩ := hspQ
      rw [List.getElem?_eq_getElem hneQ, Option.map_some, Option.some.injEq] at hQf0 hQnode hQend
      have hokOne : termRecOk (B1.terms ++ [⟨1, 0, 0, 0, 1⟩]) B1.terms.length = true := by
        simp [termRecOk]
      have hV2 := B1.pushTerm_valid hV1 hokOne
      set B2 := (B1.pushTerm ⟨1, 0, 0, 0, 1⟩).1
      set iOne := B1.terms.length
      have hE2 : B1.Extends B2 := B1.pushTerm_extends _
      have hiOne2 : iOne < B2.terms.length := by simp [B2, iOne, DAGBuilder.pushTerm]
      have hOne2 : B2.terms[iOne] = ⟨1, 0, 0, 0, 1⟩ := by simp [B2, iOne, DAGBuilder.pushTerm]
      have hokTwo : termRecOk (B2.terms ++ [⟨4, iOne, iOne, 0, 1⟩]) B2.terms.length = true := by
        rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_append_left hiOne2, List.getElem?_eq_getElem hiOne2, hOne2]
        simp [hiOne2]
      have hV3 := B2.pushTerm_valid hV2 hokTwo
      set B3 := (B2.pushTerm ⟨4, iOne, iOne, 0, 1⟩).1
      set iTwo := B2.terms.length
      have hE3 : B2.Extends B3 := B2.pushTerm_extends _
      have hiTwo3 : iTwo < B3.terms.length := by simp [B3, iTwo, DAGBuilder.pushTerm]
      have hTwo3 : B3.terms[iTwo] = ⟨4, iOne, iOne, 0, 1⟩ := by simp [B3, iTwo, DAGBuilder.pushTerm]
      have hiQ3 : iQ < B3.terms.length := lt_of_lt_of_le hiQ (hE2.terms.trans hE3.terms).length_le
      have hQ3 : B3.terms[iQ] = B1.terms[iQ] := getElem_of_prefix (hE2.terms.trans hE3.terms) hiQ
      have hokBase : termRecOk (B3.terms ++ [⟨5, iTwo, iQ, 0, 1⟩]) B3.terms.length = true := by
        rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_append_left hiTwo3, List.getElem?_eq_getElem hiTwo3, hTwo3,
          List.getElem?_append_left hiQ3, List.getElem?_eq_getElem hiQ3, hQ3]
        simp [hiTwo3, hiQ3, hQmb, hQpos]
      have hV4 := B3.pushTerm_valid hV3 hokBase
      set B4 := (B3.pushTerm ⟨5, iTwo, iQ, 0, 1⟩).1
      set iBase := B3.terms.length
      have hE4 : B3.Extends B4 := B3.pushTerm_extends _
      have hiBase4 : iBase < B4.terms.length := by simp [B4, iBase, DAGBuilder.pushTerm]
      have hBase4 : B4.terms[iBase] = ⟨5, iTwo, iQ, 0, 1⟩ := by simp [B4, iBase, DAGBuilder.pushTerm]
      have hiOne4 : iOne < B4.terms.length := lt_of_lt_of_le hiOne2 (hE3.terms.trans hE4.terms).length_le
      have hOne4 : B4.terms[iOne] = ⟨1, 0, 0, 0, 1⟩ := by
        rw [getElem_of_prefix (hE3.terms.trans hE4.terms) hiOne2]; exact hOne2
      have hiTwo4 : iTwo < B4.terms.length := lt_of_lt_of_le hiTwo3 hE4.terms.length_le
      have hTwo4 : B4.terms[iTwo] = ⟨4, iOne, iOne, 0, 1⟩ := by
        rw [getElem_of_prefix hE4.terms hiTwo3]; exact hTwo3
      let segOne : List ParseRec := [⟨TOK_ONE, 1, iOne, 0⟩]
      let segTwo : List ParseRec :=
        ⟨TOK_ADD, 3, iTwo, 0⟩ :: (shiftParseSeg 1 segOne ++ shiftParseSeg 2 segOne)
      let segBase : List ParseRec :=
        ⟨TOK_MUL, 1 + segTwo.length + segQ.length, iBase, 0⟩ ::
          (shiftParseSeg 1 segTwo ++ shiftParseSeg (1 + segTwo.length) segQ)
      have hsegOne4 : parseSegOk B4.terms B4.forms segOne :=
        parseSegOk_singleton_const_term (Or.inr ⟨rfl, rfl⟩) hiOne4 (by rw [hOne4])
      have hsegTwo4 : parseSegOk B4.terms B4.forms segTwo :=
        parseSegOk_cons_binary hsegOne4 hsegOne4
          (by
            have h := parseRecOk_cons_binary_term (forms := B4.forms) (seg1 := segOne) (seg2 := segOne)
              (Or.inl ⟨rfl, rfl⟩) hiTwo4
              (by rw [hTwo4]) (by rw [hTwo4]; rfl) (by rw [hTwo4]; rfl)
              (by simp [segOne]) rfl rfl rfl (by simp [segOne]) rfl rfl rfl
            simpa [segTwo, segOne] using h)
      have hsegQ4 : parseSegOk B4.terms B4.forms segQ :=
        parseSegOk_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms) (List.prefix_refl _) hsegQ
      have hsegBase4 : parseSegOk B4.terms B4.forms segBase :=
        parseSegOk_cons_binary hsegTwo4 hsegQ4
          (parseRecOk_cons_binary_term (forms := B4.forms) (seg1 := segTwo) (seg2 := segQ)
            (Or.inr ⟨rfl, rfl⟩) hiBase4 (by rw [hBase4])
            (by rw [hBase4]; rfl) (by rw [hBase4])
            (by simp [segTwo]) rfl rfl (by simp [segTwo, segOne, shiftParseSeg_length])
            hneQ hQf0 hQnode hQend)
      have hBase_toks : ∀ d : ℕ, segBase.map ParseRec.tok =
          TOK_MUL :: ([TOK_ADD, TOK_ONE, TOK_ONE] ++ toksOfTerm (bnumAux ((k + 2) / 2) : ClosedSemiterm ℒₒᵣ d)) := by
        intro d
        simp [segBase, segTwo, segOne, shiftParseSeg_map_tok, hQtoks d]
      have hcost4 : (B4.terms.map TermRec.cost).sum = (B1.terms.map TermRec.cost).sum + 3 := by
        simp [B4, B3, B2, DAGBuilder.pushTerm, TermRec.cost]
      split_ifs with hmod
      · refine ⟨(((hE1.trans hE2).trans hE3).trans hE4), hV4, hf1, hr1, hs1, hp1,
          by dsimp only [B4, B3, B2, iTwo, iOne, DAGBuilder.pushTerm] at hcost4 ⊢; omega,
          ⟨hiBase4, congrArg TermRec.minBv hBase4, congrArg TermRec.pos hBase4⟩, hsegBase4,
          ⟨by simp only [List.length_cons]; omega, rfl, rfl,
            by simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
              List.length_cons, List.length_append, shiftParseSeg_length]; omega⟩, ?_⟩
        intro d
        change segBase.map ParseRec.tok = _
        rw [hBase_toks d]
        conv_rhs => rw [bnumAux]
        simp only [Nat.add_mod_right] at hmod
        simp [hmod, toksOfTerm]
      · have hokOut : termRecOk (B4.terms ++ [⟨4, iBase, iOne, 0, 1⟩]) B4.terms.length = true := by
          rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only
          rw [List.getElem?_append_left hiBase4, List.getElem?_eq_getElem hiBase4, hBase4,
            List.getElem?_append_left hiOne4, List.getElem?_eq_getElem hiOne4, hOne4]
          simp [hiBase4, hiOne4]
        have hV5 := B4.pushTerm_valid hV4 hokOut
        set B5 := (B4.pushTerm ⟨4, iBase, iOne, 0, 1⟩).1
        set iOut := B4.terms.length
        have hE5 : B4.Extends B5 := B4.pushTerm_extends _
        have hiOut5 : iOut < B5.terms.length := by simp [B5, iOut, DAGBuilder.pushTerm]
        have hOut5 : B5.terms[iOut] = ⟨4, iBase, iOne, 0, 1⟩ := by simp [B5, iOut, DAGBuilder.pushTerm]
        have hsegBase5 : parseSegOk B5.terms B5.forms segBase :=
          parseSegOk_prefix hE5.terms (List.prefix_refl _) hsegBase4
        have hsegOne5 : parseSegOk B5.terms B5.forms segOne :=
          parseSegOk_prefix hE5.terms (List.prefix_refl _) hsegOne4
        let segOut : List ParseRec :=
          ⟨TOK_ADD, 1 + segBase.length + segOne.length, iOut, 0⟩ ::
            (shiftParseSeg 1 segBase ++ shiftParseSeg (1 + segBase.length) segOne)
        have hsegOut5 : parseSegOk B5.terms B5.forms segOut :=
          parseSegOk_cons_binary hsegBase5 hsegOne5
            (parseRecOk_cons_binary_term (forms := B5.forms) (seg1 := segBase) (seg2 := segOne)
              (Or.inl ⟨rfl, rfl⟩) hiOut5 (by rw [hOut5])
              (by rw [hOut5]; rfl) (by rw [hOut5]; rfl)
              (by simp [segBase]) rfl rfl
              (by simp only [segBase, List.getElem_cons_zero,
                    List.length_cons, List.length_append, shiftParseSeg_length]; omega)
              (by simp [segOne]) rfl rfl rfl)
        have hcost5 : (B5.terms.map TermRec.cost).sum = (B4.terms.map TermRec.cost).sum + 1 := by
          simp [B5, DAGBuilder.pushTerm, TermRec.cost]
        refine ⟨((((hE1.trans hE2).trans hE3).trans hE4).trans hE5), hV5, hf1, hr1, hs1, hp1,
          by dsimp only [B5, B4, B3, B2, iBase, iTwo, iOne, DAGBuilder.pushTerm] at hcost5 hcost4 ⊢; omega,
          ⟨hiOut5, congrArg TermRec.minBv hOut5, congrArg TermRec.pos hOut5⟩, hsegOut5,
          ⟨by simp only [List.length_cons]; omega, rfl, rfl,
            by simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
              List.length_cons, List.length_append, shiftParseSeg_length]; omega⟩, ?_⟩
        intro d
        change segOut.map ParseRec.tok = _
        have htok5 : segOut.map ParseRec.tok =
            TOK_ADD :: (segBase.map ParseRec.tok ++ [TOK_ONE]) := by
          simp [segOut, segOne, shiftParseSeg_map_tok]
        rw [htok5, hBase_toks d]
        conv_rhs => rw [bnumAux]
        simp only [Nat.add_mod_right] at hmod
        simp [hmod, toksOfTerm]

/-- Copy an existing unary bound-variable parse chain from `parse[j]` as a self-contained
relative parse segment, creating zero new `TermRec` nodes. -/
def copyBvarParseSeg (parse : List ParseRec) (j : ℕ) : ℕ → List ParseRec
  | 0 =>
    match parse[j]? with
    | some r => [⟨TOK_BVAR0, 1, r.node, 0⟩]
    | none => []
  | k + 1 =>
    match parse[j]? with
    | some r =>
      let seg1 := copyBvarParseSeg parse (j + 1) k
      ⟨TOK_BVARS, 1 + seg1.length, r.node, 0⟩ :: shiftParseSeg 1 seg1
    | none => []

lemma copyBvarParseSeg_spec {terms : List TermRec} {forms : List FormRec}
    {parse : List ParseRec}
    (hpok : ∀ p < parse.length, parseRecOk terms forms parse p = true) :
    ∀ (k j : ℕ) (hj : j < parse.length) {rest : List ℕ},
      parse[j].isForm = 0 →
      (parse.drop j).map ParseRec.tok = toksOfBvar k ++ rest →
      let seg := copyBvarParseSeg parse j k
      parseSegOk terms forms seg ∧
      0 < seg.length ∧ seg[0]?.map ParseRec.isForm = some 0 ∧
      seg[0]?.map ParseRec.node = some parse[j].node ∧
      seg[0]?.map ParseRec.endPos = some seg.length ∧
      seg.map ParseRec.tok = toksOfBvar k := by
  intro k
  induction k with
  | zero =>
    intro j hj rest his0 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his0] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hnode] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    obtain ⟨htok0, _⟩ := List.cons.inj hdrop
    rw [htok0] at hbody
    simp only [TOK_BVAR0, Bool.and_eq_true, beq_iff_eq] at hbody
    dsimp only [copyBvarParseSeg]
    rw [List.getElem?_eq_getElem hj]; dsimp only
    refine ⟨?_, by simp, rfl, rfl, rfl, rfl⟩
    intro p hp
    have hp0 : p = 0 := by simp at hp; omega
    subst hp0
    rw [parseRecOk_some (show GetElem?.getElem? [⟨TOK_BVAR0, 1, parse[j].node, 0⟩] 0 =
      some ⟨TOK_BVAR0, 1, parse[j].node, 0⟩ from rfl)]
    dsimp only
    rw [List.getElem?_eq_getElem hnode]
    simp [TOK_BVAR0, hnode, hbody.1.2, hbody.2]
  | succ k ih =>
    intro j hj rest his0 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his0] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hnode] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody
    simp only [TOK_BVARS, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
    obtain ⟨⟨⟨hp1f, _⟩, htag2⟩, htn1⟩ := hbody2
    have hok1 := hpok (j + 1) hj1
    rw [parseRecOk_some (List.getElem?_eq_getElem hj1), hp1f] at hok1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
    have hnode1 : parse[j + 1].node < terms.length := hok1.2.1
    rw [List.getElem?_eq_getElem hnode1] at htn1; dsimp only at htn1
    simp only [Bool.and_eq_true, beq_iff_eq] at htn1
    set seg1 := copyBvarParseSeg parse (j + 1) k
    have ih1 : parseSegOk terms forms seg1 ∧ 0 < seg1.length ∧
        seg1[0]?.map ParseRec.isForm = some 0 ∧ seg1[0]?.map ParseRec.node = some parse[j + 1].node ∧
        seg1[0]?.map ParseRec.endPos = some seg1.length ∧ seg1.map ParseRec.tok = toksOfBvar k :=
      ih (j + 1) hj1 hp1f hdrop1
    obtain ⟨hseg1, hne1, hf01, hnd1, hend1, htok1⟩ := ih1
    rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1
    dsimp only [copyBvarParseSeg]
    rw [List.getElem?_eq_getElem hj]; dsimp only
    have h0 : parseRecOk terms forms
        (⟨TOK_BVARS, 1 + seg1.length, parse[j].node, 0⟩ :: shiftParseSeg 1 seg1) 0 = true := by
      let L := ⟨TOK_BVARS, 1 + seg1.length, parse[j].node, 0⟩ :: shiftParseSeg 1 seg1
      have hlen : L.length = 1 + seg1.length := by simp [L, shiftParseSeg_length]; omega
      have hp1 : L[1]? = some { seg1[0] with endPos := seg1[0].endPos + 1 } := by
        simp only [L, List.getElem?_cons_succ, shiftParseSeg_getElem?]
        rw [List.getElem?_eq_getElem hne1, Option.map_some]
      change parseRecOk terms forms L 0 = true
      rw [parseRecOk_some (show L[0]? = some ⟨TOK_BVARS, 1 + seg1.length, parse[j].node, 0⟩ from rfl)]
      dsimp only
      rw [List.getElem?_eq_getElem hnode]; dsimp only [TOK_BVARS]
      rw [Nat.zero_add, hp1]; dsimp only
      rw [hnd1, List.getElem?_eq_getElem hnode1]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hlen, hf01, hend1, htag2,
        htn1.1, htn1.2]
      exact ⟨⟨by omega, by omega⟩, hnode, by omega, ⟨⟨trivial, by omega⟩, trivial⟩, trivial, trivial⟩
    refine ⟨parseSegOk_cons_unary hseg1 h0, by simp, rfl, rfl,
      by simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
           List.length_cons, shiftParseSeg_length]
         omega,
      by simp only [List.map_cons, shiftParseSeg_map_tok, toksOfBvar]
         exact congrArg (TOK_BVARS :: ·) htok1⟩

/-- Depth-`d` lifted substitution replacing `#d` by `bnumAux n` and fixing `#0..#(d-1)`. -/
def substAtDepth (n : ℕ) : (d : ℕ) → Rew ℒₒᵣ Empty (d + 1) Empty d
  | 0 => Rew.subst ![bnum n]
  | d + 1 => (substAtDepth n d).q

lemma substAtDepth_bvar (n : ℕ) :
    ∀ (d : ℕ) (x : Fin (d + 1)),
      substAtDepth n d #x =
        if h : x.val < d then #⟨x.val, h⟩ else (bnumAux n : ClosedSemiterm ℒₒᵣ d)
  | 0, x => by
    fin_cases x
    simp [substAtDepth, bnum]
  | d + 1, x => by
    cases x using Fin.cases with
    | zero => simp [substAtDepth]
    | succ y =>
      simp only [substAtDepth, Rew.q_bvar_succ, substAtDepth_bvar n d y, Fin.val_succ]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rw [rew_bnumAux]

/-- Walk a parsed closed semiterm `u` at depth `d`, pushing new `add`/`mul` term nodes and
`kind = 0` rewrite witnesses while reusing existing `#x` (`x < d`) chains and `(tN, segN)` at `#d`. -/
def substWalkTerm (P : PADAGProof) (tN : ℕ) (segN : List ParseRec) {d : ℕ}
    (B : DAGBuilder) : ClosedSemiterm ℒₒᵣ (d + 1) → ℕ →
      DAGBuilder × ℕ × ℕ × List ParseRec
  | #x, j =>
    match P.parse[j]? with
    | some r =>
      if x.val < d then
        let (B1, rwIdx) := B.pushRw ⟨0, 0, tN, d, r.node, r.node, 0, 0⟩
        (B1, r.node, rwIdx, copyBvarParseSeg P.parse j x.val)
      else
        let (B1, rwIdx) := B.pushRw ⟨0, 0, tN, d, r.node, tN, 0, 0⟩
        (B1, tN, rwIdx, segN)
    | none => (B, 0, 0, [])
  | &x, _ => Empty.elim x
  | .func (arity := 0) .zero _, j =>
    match P.parse[j]? with
    | some r =>
      let (B1, rwIdx) := B.pushRw ⟨0, 0, tN, d, r.node, r.node, 0, 0⟩
      (B1, r.node, rwIdx, [⟨TOK_ZERO, 1, r.node, 0⟩])
    | none => (B, 0, 0, [])
  | .func (arity := 0) .one _, j =>
    match P.parse[j]? with
    | some r =>
      let (B1, rwIdx) := B.pushRw ⟨0, 0, tN, d, r.node, r.node, 0, 0⟩
      (B1, r.node, rwIdx, [⟨TOK_ONE, 1, r.node, 0⟩])
    | none => (B, 0, 0, [])
  | .func (arity := 2) .add v, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, t1, rw1, seg1) := substWalkTerm P tN segN B (v 0) (j + 1)
      let (B2, t2, rw2, seg2) := substWalkTerm P tN segN B1 (v 1) p1.endPos
      match B2.terms[t1]?, B2.terms[t2]? with
      | some tr1, some tr2 =>
        let (B3, tDst) := B2.pushTerm ⟨4, t1, t2, max tr1.minBv tr2.minBv, min tr1.pos tr2.pos⟩
        let (B4, rwIdx) := B3.pushRw ⟨0, 0, tN, d, r.node, tDst, rw1, rw2⟩
        let segOut : List ParseRec :=
          ⟨TOK_ADD, 1 + seg1.length + seg2.length, tDst, 0⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
        (B4, tDst, rwIdx, segOut)
      | _, _ => (B2, 0, 0, [])
    | _, _ => (B, 0, 0, [])
  | .func (arity := 2) .mul v, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, t1, rw1, seg1) := substWalkTerm P tN segN B (v 0) (j + 1)
      let (B2, t2, rw2, seg2) := substWalkTerm P tN segN B1 (v 1) p1.endPos
      match B2.terms[t1]?, B2.terms[t2]? with
      | some tr1, some tr2 =>
        let (B3, tDst) := B2.pushTerm ⟨5, t1, t2, max tr1.minBv tr2.minBv, min tr1.pos tr2.pos⟩
        let (B4, rwIdx) := B3.pushRw ⟨0, 0, tN, d, r.node, tDst, rw1, rw2⟩
        let segOut : List ParseRec :=
          ⟨TOK_MUL, 1 + seg1.length + seg2.length, tDst, 0⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
        (B4, tDst, rwIdx, segOut)
      | _, _ => (B2, 0, 0, [])
    | _, _ => (B, 0, 0, [])

lemma termRecOk_pos_le_one {terms : List TermRec}
    (hPt : ∀ i < terms.length, termRecOk terms i = true) :
    ∀ i (hi : i < terms.length), terms[i].pos ≤ 1 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hok := hPt i hi
    rw [termRecOk, List.getElem?_eq_getElem hi] at hok
    rcases ht : terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [ht] at hok
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; split_ifs at hok <;> omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨ha1, ha2⟩, hbody⟩ := hok
      have h1lt : terms[i].a1 < terms.length := lt_trans ha1 hi
      have h2lt : terms[i].a2 < terms.length := lt_trans ha2 hi
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have := ih _ ha1 h1lt
      have := ih _ ha2 h2lt
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨ha1, ha2⟩, hbody⟩ := hok
      have h1lt : terms[i].a1 < terms.length := lt_trans ha1 hi
      have h2lt : terms[i].a2 < terms.length := lt_trans ha2 hi
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have := ih _ ha1 h1lt
      have := ih _ ha2 h2lt
      omega
    · simp at hok

lemma substWalkTerm_spec {restrict : Bool} {P : PADAGProof} {n tN : ℕ}
    {segN : List ParseRec}
    (hPt : ∀ i < P.terms.length, termRecOk P.terms i = true)
    (hPp : ∀ p < P.parse.length, parseRecOk P.terms P.forms P.parse p = true) :
    ∀ {d : ℕ} (u : ClosedSemiterm ℒₒᵣ (d + 1)) (B : DAGBuilder) (j : ℕ) {rest : List ℕ},
      (DAGBuilder.ofProof P).Extends B → B.Valid restrict →
      (∃ htN : tN < B.terms.length, B.terms[tN].minBv = 0 ∧ B.terms[tN].pos = 1) →
      (parseSegOk B.terms B.forms segN ∧ 0 < segN.length ∧
        segN[0]?.map ParseRec.isForm = some 0 ∧ segN[0]?.map ParseRec.node = some tN ∧
        segN[0]?.map ParseRec.endPos = some segN.length ∧
        ∀ m : ℕ, segN.map ParseRec.tok = toksOfTerm (bnumAux n : ClosedSemiterm ℒₒᵣ m)) →
      (hj : j < P.parse.length) → P.parse[j].isForm = 0 →
      (P.parse.drop j).map ParseRec.tok = toksOfTerm u ++ rest →
      let res := substWalkTerm P tN segN B u j
      B.Extends res.1 ∧ res.1.Valid restrict ∧
      res.1.forms = B.forms ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
      (res.1.terms.map TermRec.cost).sum ≤ (B.terms.map TermRec.cost).sum + (toksOfTerm u).length ∧
      res.1.rws.length ≤ B.rws.length + (toksOfTerm u).length ∧
      (∀ e (he : e < res.1.rws.length), B.rws.length ≤ e → res.1.rws[e].depth = d) ∧
      (∃ ht : res.2.1 < res.1.terms.length,
        res.1.terms[res.2.1].minBv ≤ d ∧
        (∀ hs : P.parse[j].node < P.terms.length, P.terms[P.parse[j].node].pos = 1 →
          res.1.terms[res.2.1].pos = 1) ∧
        (∀ hs : P.parse[j].node < P.terms.length, 0 < d →
          P.terms[P.parse[j].node].tag = 2 → P.terms[P.parse[j].node].a1 = 0 →
          res.1.terms[res.2.1].tag = 2 ∧ res.1.terms[res.2.1].a1 = 0)) ∧
      (∃ hrw : res.2.2.1 < res.1.rws.length,
        res.1.rws[res.2.2.1].isForm = 0 ∧ res.1.rws[res.2.2.1].kind = 0 ∧
        res.1.rws[res.2.2.1].tIdx = tN ∧ res.1.rws[res.2.2.1].depth = d ∧
        res.1.rws[res.2.2.1].src = P.parse[j].node ∧ res.1.rws[res.2.2.1].dst = res.2.1) ∧
      parseSegOk res.1.terms res.1.forms res.2.2.2 ∧
      (0 < res.2.2.2.length ∧ res.2.2.2[0]?.map ParseRec.isForm = some 0 ∧
        res.2.2.2[0]?.map ParseRec.node = some res.2.1 ∧
        res.2.2.2[0]?.map ParseRec.endPos = some res.2.2.2.length) ∧
      res.2.2.2.map ParseRec.tok = toksOfTerm (substAtDepth n d u) := by
  intro d u
  induction u with
  | bvar x =>
    intro B j rest hPB hV ⟨htN, htNmb, htNpos⟩ ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj his0 hdrop
    obtain ⟨_, hn_lt, ht2, ha1⟩ := parseSeg_bvar_prefix_sound hPp hj his0 hdrop
    have hnB : P.parse[j].node < B.terms.length := lt_of_lt_of_le hn_lt hPB.terms.length_le
    have htnB : B.terms[P.parse[j].node] = P.terms[P.parse[j].node] := getElem_of_prefix hPB.terms hn_lt
    have htok_s := hPt _ hn_lt
    simp only [termRecOk, List.getElem?_eq_getElem hn_lt, ht2, Bool.and_eq_true, beq_iff_eq] at htok_s
    dsimp only [substWalkTerm]
    rw [List.getElem?_eq_getElem hj]; dsimp only
    split_ifs with hlt
    · have hrw_ok : rwRecOkRelaxed B.terms B.forms
          (B.rws ++ [⟨0, 0, tN, d, P.parse[j].node, P.parse[j].node, 0, 0⟩]) B.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN, List.getElem?_eq_getElem hnB]
        simp [htN, htNmb, hnB, htnB, ht2, ha1, hlt]
      have hV1 := B.pushRw_valid hV hrw_ok
      obtain ⟨hsegC, hneC, hf0C, hndC, hendC, htokC⟩ := copyBvarParseSeg_spec hPp x.val j hj his0 hdrop
      have htokLen_pos : 0 < (toksOfTerm (#x : ClosedSemiterm ℒₒᵣ (d + 1))).length := by
        simp [toksOfTerm, toksOfBvar_length]
      refine ⟨B.pushRw_extends _, hV1, rfl, rfl, rfl, by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw]; omega, ?_,
        ⟨hnB, by dsimp only [DAGBuilder.pushRw]; exact (by rw [htnB]; omega : B.terms[P.parse[j].node].minBv ≤ d),
          fun _ hp => by dsimp only [DAGBuilder.pushRw]; exact (by rw [htnB]; exact hp : B.terms[P.parse[j].node].pos = 1),
          fun _ _ ht ha => by dsimp only [DAGBuilder.pushRw]; exact (by rw [htnB]; exact ⟨ht, ha⟩ : B.terms[P.parse[j].node].tag = 2 ∧ B.terms[P.parse[j].node].a1 = 0)⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw]⟩,
        parseSegOk_prefix hPB.terms hPB.forms hsegC, ⟨hneC, hf0C, hndC, hendC⟩, ?_⟩
      · intro e he hge
        have heq : e = B.rws.length := by simp [DAGBuilder.pushRw] at he; omega
        subst heq; simp [DAGBuilder.pushRw]
      · simp [substAtDepth_bvar, hlt, htokC, toksOfTerm]
    · have hx_eq : x.val = d := by omega
      have hrw_ok : rwRecOkRelaxed B.terms B.forms
          (B.rws ++ [⟨0, 0, tN, d, P.parse[j].node, tN, 0, 0⟩]) B.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN, List.getElem?_eq_getElem hnB]
        simp [htN, htNmb, hnB, htnB, ht2, ha1, hx_eq]
      have hV1 := B.pushRw_valid hV hrw_ok
      have htokLen_pos : 0 < (toksOfTerm (#x : ClosedSemiterm ℒₒᵣ (d + 1))).length := by
        simp [toksOfTerm, toksOfBvar_length]
      refine ⟨B.pushRw_extends _, hV1, rfl, rfl, rfl, by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw]; omega, ?_,
        ⟨htN, by dsimp only [DAGBuilder.pushRw]; omega,
          fun _ _ => by dsimp only [DAGBuilder.pushRw]; exact htNpos,
          fun _ hd _ ha => by omega⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw]⟩,
        hsegN, ⟨hneN, hf0N, hndN, hendN⟩, ?_⟩
      · intro e he hge
        have heq : e = B.rws.length := by simp [DAGBuilder.pushRw] at he; omega
        subst heq; simp [DAGBuilder.pushRw]
      · simp [substAtDepth_bvar, hlt, htoksN d]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    intro B j rest hPB hV ⟨htN, htNmb, htNpos⟩ ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj his0 hdrop
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his0] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hn_lt, hbody⟩ := hok
    have hnB : P.parse[j].node < B.terms.length := lt_of_lt_of_le hn_lt hPB.terms.length_le
    have htnB : B.terms[P.parse[j].node] = P.terms[P.parse[j].node] := getElem_of_prefix hPB.terms hn_lt
    rw [List.getElem?_eq_getElem hn_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    match ar, f with
    | 0, .zero =>
      simp only [toksOfTerm, List.singleton_append] at hdrop
      obtain ⟨htok0, _⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_ZERO, Bool.and_eq_true, beq_iff_eq] at hbody
      have htg0 : P.terms[P.parse[j].node].tag = 0 := hbody.2
      have htok_s := hPt _ hn_lt
      simp only [termRecOk, List.getElem?_eq_getElem hn_lt, htg0, Bool.and_eq_true, beq_iff_eq] at htok_s
      dsimp only [substWalkTerm]
      rw [List.getElem?_eq_getElem hj]; dsimp only
      have hrw_ok : rwRecOkRelaxed B.terms B.forms
          (B.rws ++ [⟨0, 0, tN, d, P.parse[j].node, P.parse[j].node, 0, 0⟩]) B.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN, List.getElem?_eq_getElem hnB]
        simp [htN, htNmb, hnB, htnB, htg0]
      have hV1 := B.pushRw_valid hV hrw_ok
      refine ⟨B.pushRw_extends _, hV1, rfl, rfl, rfl, by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw, toksOfTerm], ?_,
        ⟨hnB, by dsimp only [DAGBuilder.pushRw]; rw [htnB]; omega,
          fun _ _ => by dsimp only [DAGBuilder.pushRw]; rw [htnB]; exact htok_s.2,
          fun _ _ ht _ => by rw [htg0] at ht; omega⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw]⟩,
        parseSegOk_singleton_const_term (Or.inl ⟨rfl, rfl⟩) hnB
          (by dsimp only [DAGBuilder.pushRw]; rw [htnB]; exact htg0),
        ⟨by simp, rfl, rfl, rfl⟩, by simp [Rew.func, toksOfTerm]⟩
      intro e he hge
      have heq : e = B.rws.length := by simp [DAGBuilder.pushRw] at he; omega
      subst heq; simp [DAGBuilder.pushRw]
    | 0, .one =>
      simp only [toksOfTerm, List.singleton_append] at hdrop
      obtain ⟨htok0, _⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_ONE, Bool.and_eq_true, beq_iff_eq] at hbody
      have htg1 : P.terms[P.parse[j].node].tag = 1 := hbody.2
      have htok_s := hPt _ hn_lt
      simp only [termRecOk, List.getElem?_eq_getElem hn_lt, htg1, Bool.and_eq_true, beq_iff_eq] at htok_s
      dsimp only [substWalkTerm]
      rw [List.getElem?_eq_getElem hj]; dsimp only
      have hrw_ok : rwRecOkRelaxed B.terms B.forms
          (B.rws ++ [⟨0, 0, tN, d, P.parse[j].node, P.parse[j].node, 0, 0⟩]) B.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN, List.getElem?_eq_getElem hnB]
        simp [htN, htNmb, hnB, htnB, htg1]
      have hV1 := B.pushRw_valid hV hrw_ok
      refine ⟨B.pushRw_extends _, hV1, rfl, rfl, rfl, by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw, toksOfTerm], ?_,
        ⟨hnB, by dsimp only [DAGBuilder.pushRw]; rw [htnB]; omega,
          fun _ _ => by dsimp only [DAGBuilder.pushRw]; rw [htnB]; exact htok_s.2,
          fun _ _ ht _ => by rw [htg1] at ht; omega⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw]⟩,
        parseSegOk_singleton_const_term (Or.inr ⟨rfl, rfl⟩) hnB
          (by dsimp only [DAGBuilder.pushRw]; rw [htnB]; exact htg1),
        ⟨by simp, rfl, rfl, rfl⟩, by simp [Rew.func, toksOfTerm]⟩
      intro e he hge
      have heq : e = B.rws.length := by simp [DAGBuilder.pushRw] at he; omega
      subst heq; simp [DAGBuilder.pushRw]
    | 2, .add =>
      simp only [toksOfTerm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody
      simp only [TOK_ADD, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp2_lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp2_lt] at hbody3; dsimp only at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, _⟩, htag4⟩, ha1_eq⟩, ha2_eq⟩ := hbody3
      obtain ⟨hend1, hp1_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 0) hj1 hp1f hdrop1
      have hdrop2 : (P.parse.drop P.parse[j + 1].endPos).map ParseRec.tok = toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨_, hp2_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 1) hp2_lt hp2f hdrop2
      have htok_s := hPt _ hn_lt
      simp only [termRecOk, List.getElem?_eq_getElem hn_lt, htag4, ha1_eq, ha2_eq,
        List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htok_s
      dsimp only [substWalkTerm]
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1]; dsimp only
      have hsp1 := ih 0 B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
        ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1
      rcases h1 : substWalkTerm P tN segN B (v 0) (j + 1) with ⟨B1, t1, rw1, seg1⟩
      rw [h1] at hsp1; dsimp only at hsp1 ⊢
      obtain ⟨hE1, hV1, hf1, hs1, hp1, hcost1, hrw1_len, hdep1,
        ⟨ht1_lt, ht1_mb, ht1_pos, _⟩, ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
        hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
      rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
      have htN1 : tN < B1.terms.length := lt_of_lt_of_le htN hE1.terms.length_le
      have hsp2 := ih 1 B1 P.parse[j + 1].endPos (hPB.trans hE1) hV1
        ⟨htN1, by rw [getElem_of_prefix hE1.terms htN]; exact htNmb,
          by rw [getElem_of_prefix hE1.terms htN]; exact htNpos⟩
        ⟨parseSegOk_prefix hE1.terms hE1.forms hsegN, hneN, hf0N, hndN, hendN, htoksN⟩
        hp2_lt hp2f hdrop2
      rcases h2 : substWalkTerm P tN segN B1 (v 1) P.parse[j + 1].endPos with ⟨B2, t2, rw2, seg2⟩
      rw [h2] at hsp2; dsimp only at hsp2 ⊢
      obtain ⟨hE2, hV2, hf2, hs2, hp2, hcost2, hrw2_len, hdep2,
        ⟨ht2_lt, ht2_mb, ht2_pos, _⟩, ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩,
        hseg2, ⟨hne2, hf02, hnd2, hend2'⟩, htok2⟩ := hsp2
      rw [List.getElem?_eq_getElem hne2, Option.map_some, Option.some.injEq] at hf02 hnd2 hend2'
      have ht1_lt2 : t1 < B2.terms.length := lt_of_lt_of_le ht1_lt hE2.terms.length_le
      have ht1_eq2 : B2.terms[t1] = B1.terms[t1] := getElem_of_prefix hE2.terms ht1_lt
      rw [List.getElem?_eq_getElem ht1_lt2, List.getElem?_eq_getElem ht2_lt]; dsimp only
      let trNew : TermRec := ⟨4, t1, t2, max B2.terms[t1].minBv B2.terms[t2].minBv,
        min B2.terms[t1].pos B2.terms[t2].pos⟩
      have hok3 : termRecOk (B2.terms ++ [trNew]) B2.terms.length = true := by
        rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [trNew]
        rw [List.getElem?_append_left ht1_lt2, List.getElem?_eq_getElem ht1_lt2,
          List.getElem?_append_left ht2_lt, List.getElem?_eq_getElem ht2_lt]
        simp [ht1_lt2, ht2_lt]
      have hV3 := B2.pushTerm_valid hV2 hok3
      set B3 := (B2.pushTerm trNew).1
      set tDst := B2.terms.length
      have hE3 : B2.Extends B3 := B2.pushTerm_extends trNew
      have htDst3 : tDst < B3.terms.length := by simp [B3, tDst, DAGBuilder.pushTerm]
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have htN3 : tN < B3.terms.length := lt_of_lt_of_le htN hE03.terms.length_le
      have hn3 : P.parse[j].node < B3.terms.length := lt_of_lt_of_le hnB hE03.terms.length_le
      have hrw1_lt3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_lt3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨0, 0, tN, d, P.parse[j].node, tDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN3, List.getElem?_eq_getElem hn3,
          List.getElem?_eq_getElem htDst3,
          List.getElem?_append_left hrw1_lt3, List.getElem?_eq_getElem hrw1_lt3,
          List.getElem?_append_left hrw2_lt3, List.getElem?_eq_getElem hrw2_lt3]
        simp only [getElem_of_prefix hE03.terms htN, getElem_of_prefix hE03.terms hnB, htnB, htag4,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt,
          show B3.terms[tDst] = trNew by simp [B3, tDst, DAGBuilder.pushTerm], trNew,
          htN3, htNmb, hn3, htDst3, hrw1_lt3, hrw2_lt3, ha1_eq, ha2_eq,
          hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst,
          decide_true, beq_self_eq_true, Bool.and_self]
        rfl
      have hV4 := B3.pushRw_valid hV3 hrw_ok
      set B4 := (B3.pushRw ⟨0, 0, tN, d, P.parse[j].node, tDst, rw1, rw2⟩).1
      have hE4 : B3.Extends B4 := B3.pushRw_extends _
      have hseg1_4 : parseSegOk B4.terms B4.forms seg1 :=
        parseSegOk_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
          ((hE2.forms.trans hE3.forms).trans hE4.forms) hseg1
      have hseg2_4 : parseSegOk B4.terms B4.forms seg2 :=
        parseSegOk_prefix (hE3.terms.trans hE4.terms) (hE3.forms.trans hE4.forms) hseg2
      let segOut : List ParseRec :=
        ⟨TOK_ADD, 1 + seg1.length + seg2.length, tDst, 0⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      have hsegOut4 : parseSegOk B4.terms B4.forms segOut :=
        parseSegOk_cons_binary hseg1_4 hseg2_4
          (parseRecOk_cons_binary_term (forms := B4.forms) (seg1 := seg1) (seg2 := seg2)
            (Or.inl ⟨rfl, rfl⟩) htDst3
            (by simp [B4, B3, tDst, DAGBuilder.pushRw, DAGBuilder.pushTerm, trNew])
            (by simp [B4, B3, tDst, DAGBuilder.pushRw, DAGBuilder.pushTerm, trNew])
            (by simp [B4, B3, tDst, DAGBuilder.pushRw, DAGBuilder.pushTerm, trNew])
            hne1 hf01 hnd1 hend1' hne2 hf02 hnd2 hend2')
      have hcost3 : (B3.terms.map TermRec.cost).sum = (B2.terms.map TermRec.cost).sum + 1 := by
        simp [B3, DAGBuilder.pushTerm, trNew, TermRec.cost]
      have hrw4_len : B4.rws.length = B2.rws.length + 1 := by
        simp [B4, B3, DAGBuilder.pushRw, DAGBuilder.pushTerm]
      have htok_add_len : (toksOfTerm (Semiterm.func Language.ORing.Func.add v)).length =
          1 + (toksOfTerm (v 0)).length + (toksOfTerm (v 1)).length := by
        simp only [toksOfTerm, List.length_cons, List.length_append]; omega
      refine ⟨hE03.trans hE4, hV4, hf2.trans hf1, hs2.trans hs1, hp2.trans hp1,
        by change (B3.terms.map TermRec.cost).sum ≤ _; rw [hcost3, htok_add_len]; omega,
        by change B4.rws.length ≤ _; rw [hrw4_len, htok_add_len]; omega,
        ?_, ⟨htDst3, ?_, ?_, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩,
        hsegOut4, ⟨by simp only [List.length_cons]; omega, rfl, rfl,
          by simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
            List.length_cons, List.length_append, shiftParseSeg_length]; omega⟩, ?_⟩
      · intro e he hge
        change B4.rws[e].depth = d
        by_cases h1lt : e < B1.rws.length
        · exact (congrArg RwRec.depth (getElem_of_prefix ((hE2.rws.trans hE3.rws).trans hE4.rws) h1lt)).trans
            (hdep1 e h1lt hge)
        · by_cases h2lt : e < B2.rws.length
          · exact (congrArg RwRec.depth (getElem_of_prefix (hE3.rws.trans hE4.rws) h2lt)).trans
              (hdep2 e h2lt (by omega))
          · have heq : e = B3.rws.length := by
              simp only [DAGBuilder.pushRw, List.length_append, List.length_singleton] at he
              have : B3.rws.length = B2.rws.length := rfl
              omega
            subst heq; simp [B4, DAGBuilder.pushRw]
      · have htDst_eq : B3.terms[tDst] = trNew := by simp [B3, tDst, DAGBuilder.pushTerm]
        change B3.terms[tDst].minBv ≤ d
        rw [htDst_eq]; dsimp only [trNew]; rw [ht1_eq2]; exact max_le ht1_mb ht2_mb
      · intro _ hpos
        have htDst_eq : B3.terms[tDst] = trNew := by simp [B3, tDst, DAGBuilder.pushTerm]
        change B3.terms[tDst].pos = 1
        rw [htDst_eq]; dsimp only [trNew]; rw [ht1_eq2]
        have hle1 := termRecOk_pos_le_one hPt _ hp1_nlt
        have hle2 := termRecOk_pos_le_one hPt _ hp2_nlt
        have hp1 : P.terms[P.parse[j + 1].node].pos = 1 := by omega
        have hp2 : P.terms[P.parse[P.parse[j + 1].endPos].node].pos = 1 := by omega
        rw [ht1_pos hp1_nlt hp1, ht2_pos hp2_nlt hp2]; rfl
      · intro _ _ ht _; rw [htag4] at ht; omega
      · simp only [List.map_cons, List.map_append, shiftParseSeg_map_tok, htok1, htok2,
          Rew.func, toksOfTerm, Function.comp_apply]
    | 2, .mul =>
      simp only [toksOfTerm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody
      simp only [TOK_MUL, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp2_lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp2_lt] at hbody3; dsimp only at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, _⟩, htag5⟩, ha1_eq⟩, ha2_eq⟩ := hbody3
      obtain ⟨hend1, hp1_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 0) hj1 hp1f hdrop1
      have hdrop2 : (P.parse.drop P.parse[j + 1].endPos).map ParseRec.tok = toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨_, hp2_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 1) hp2_lt hp2f hdrop2
      have htok_s := hPt _ hn_lt
      simp only [termRecOk, List.getElem?_eq_getElem hn_lt, htag5, ha1_eq, ha2_eq,
        List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htok_s
      dsimp only [substWalkTerm]
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1]; dsimp only
      have hsp1 := ih 0 B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
        ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1
      rcases h1 : substWalkTerm P tN segN B (v 0) (j + 1) with ⟨B1, t1, rw1, seg1⟩
      rw [h1] at hsp1; dsimp only at hsp1 ⊢
      obtain ⟨hE1, hV1, hf1, hs1, hp1, hcost1, hrw1_len, hdep1,
        ⟨ht1_lt, ht1_mb, ht1_pos, _⟩, ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
        hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
      rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
      have htN1 : tN < B1.terms.length := lt_of_lt_of_le htN hE1.terms.length_le
      have hsp2 := ih 1 B1 P.parse[j + 1].endPos (hPB.trans hE1) hV1
        ⟨htN1, by rw [getElem_of_prefix hE1.terms htN]; exact htNmb,
          by rw [getElem_of_prefix hE1.terms htN]; exact htNpos⟩
        ⟨parseSegOk_prefix hE1.terms hE1.forms hsegN, hneN, hf0N, hndN, hendN, htoksN⟩
        hp2_lt hp2f hdrop2
      rcases h2 : substWalkTerm P tN segN B1 (v 1) P.parse[j + 1].endPos with ⟨B2, t2, rw2, seg2⟩
      rw [h2] at hsp2; dsimp only at hsp2 ⊢
      obtain ⟨hE2, hV2, hf2, hs2, hp2, hcost2, hrw2_len, hdep2,
        ⟨ht2_lt, ht2_mb, ht2_pos, _⟩, ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩,
        hseg2, ⟨hne2, hf02, hnd2, hend2'⟩, htok2⟩ := hsp2
      rw [List.getElem?_eq_getElem hne2, Option.map_some, Option.some.injEq] at hf02 hnd2 hend2'
      have ht1_lt2 : t1 < B2.terms.length := lt_of_lt_of_le ht1_lt hE2.terms.length_le
      have ht1_eq2 : B2.terms[t1] = B1.terms[t1] := getElem_of_prefix hE2.terms ht1_lt
      rw [List.getElem?_eq_getElem ht1_lt2, List.getElem?_eq_getElem ht2_lt]; dsimp only
      let trNew : TermRec := ⟨5, t1, t2, max B2.terms[t1].minBv B2.terms[t2].minBv,
        min B2.terms[t1].pos B2.terms[t2].pos⟩
      have hok3 : termRecOk (B2.terms ++ [trNew]) B2.terms.length = true := by
        rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [trNew]
        rw [List.getElem?_append_left ht1_lt2, List.getElem?_eq_getElem ht1_lt2,
          List.getElem?_append_left ht2_lt, List.getElem?_eq_getElem ht2_lt]
        simp [ht1_lt2, ht2_lt]
      have hV3 := B2.pushTerm_valid hV2 hok3
      set B3 := (B2.pushTerm trNew).1
      set tDst := B2.terms.length
      have hE3 : B2.Extends B3 := B2.pushTerm_extends trNew
      have htDst3 : tDst < B3.terms.length := by simp [B3, tDst, DAGBuilder.pushTerm]
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have htN3 : tN < B3.terms.length := lt_of_lt_of_le htN hE03.terms.length_le
      have hn3 : P.parse[j].node < B3.terms.length := lt_of_lt_of_le hnB hE03.terms.length_le
      have hrw1_lt3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_lt3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨0, 0, tN, d, P.parse[j].node, tDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN3, List.getElem?_eq_getElem hn3,
          List.getElem?_eq_getElem htDst3,
          List.getElem?_append_left hrw1_lt3, List.getElem?_eq_getElem hrw1_lt3,
          List.getElem?_append_left hrw2_lt3, List.getElem?_eq_getElem hrw2_lt3]
        simp only [getElem_of_prefix hE03.terms htN, getElem_of_prefix hE03.terms hnB, htnB, htag5,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt,
          show B3.terms[tDst] = trNew by simp [B3, tDst, DAGBuilder.pushTerm], trNew,
          htN3, htNmb, hn3, htDst3, hrw1_lt3, hrw2_lt3, ha1_eq, ha2_eq,
          hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst,
          decide_true, beq_self_eq_true, Bool.and_self]
        rfl
      have hV4 := B3.pushRw_valid hV3 hrw_ok
      set B4 := (B3.pushRw ⟨0, 0, tN, d, P.parse[j].node, tDst, rw1, rw2⟩).1
      have hE4 : B3.Extends B4 := B3.pushRw_extends _
      have hseg1_4 : parseSegOk B4.terms B4.forms seg1 :=
        parseSegOk_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
          ((hE2.forms.trans hE3.forms).trans hE4.forms) hseg1
      have hseg2_4 : parseSegOk B4.terms B4.forms seg2 :=
        parseSegOk_prefix (hE3.terms.trans hE4.terms) (hE3.forms.trans hE4.forms) hseg2
      let segOut : List ParseRec :=
        ⟨TOK_MUL, 1 + seg1.length + seg2.length, tDst, 0⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      have hsegOut4 : parseSegOk B4.terms B4.forms segOut :=
        parseSegOk_cons_binary hseg1_4 hseg2_4
          (parseRecOk_cons_binary_term (forms := B4.forms) (seg1 := seg1) (seg2 := seg2)
            (Or.inr ⟨rfl, rfl⟩) htDst3
            (by simp [B4, B3, tDst, DAGBuilder.pushRw, DAGBuilder.pushTerm, trNew])
            (by simp [B4, B3, tDst, DAGBuilder.pushRw, DAGBuilder.pushTerm, trNew])
            (by simp [B4, B3, tDst, DAGBuilder.pushRw, DAGBuilder.pushTerm, trNew])
            hne1 hf01 hnd1 hend1' hne2 hf02 hnd2 hend2')
      have hcost3 : (B3.terms.map TermRec.cost).sum = (B2.terms.map TermRec.cost).sum + 1 := by
        simp [B3, DAGBuilder.pushTerm, trNew, TermRec.cost]
      have hrw4_len : B4.rws.length = B2.rws.length + 1 := by
        simp [B4, B3, DAGBuilder.pushRw, DAGBuilder.pushTerm]
      have htok_mul_len : (toksOfTerm (Semiterm.func Language.ORing.Func.mul v)).length =
          1 + (toksOfTerm (v 0)).length + (toksOfTerm (v 1)).length := by
        simp only [toksOfTerm, List.length_cons, List.length_append]; omega
      refine ⟨hE03.trans hE4, hV4, hf2.trans hf1, hs2.trans hs1, hp2.trans hp1,
        by change (B3.terms.map TermRec.cost).sum ≤ _; rw [hcost3, htok_mul_len]; omega,
        by change B4.rws.length ≤ _; rw [hrw4_len, htok_mul_len]; omega,
        ?_, ⟨htDst3, ?_, ?_, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩,
        hsegOut4, ⟨by simp only [List.length_cons]; omega, rfl, rfl,
          by simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
            List.length_cons, List.length_append, shiftParseSeg_length]; omega⟩, ?_⟩
      · intro e he hge
        change B4.rws[e].depth = d
        by_cases h1lt : e < B1.rws.length
        · exact (congrArg RwRec.depth (getElem_of_prefix ((hE2.rws.trans hE3.rws).trans hE4.rws) h1lt)).trans
            (hdep1 e h1lt hge)
        · by_cases h2lt : e < B2.rws.length
          · exact (congrArg RwRec.depth (getElem_of_prefix (hE3.rws.trans hE4.rws) h2lt)).trans
              (hdep2 e h2lt (by omega))
          · have heq : e = B3.rws.length := by
              simp only [DAGBuilder.pushRw, List.length_append, List.length_singleton] at he
              have : B3.rws.length = B2.rws.length := rfl
              omega
            subst heq; simp [B4, DAGBuilder.pushRw]
      · have htDst_eq : B3.terms[tDst] = trNew := by simp [B3, tDst, DAGBuilder.pushTerm]
        change B3.terms[tDst].minBv ≤ d
        rw [htDst_eq]; dsimp only [trNew]; rw [ht1_eq2]; exact max_le ht1_mb ht2_mb
      · intro _ hpos
        have htDst_eq : B3.terms[tDst] = trNew := by simp [B3, tDst, DAGBuilder.pushTerm]
        change B3.terms[tDst].pos = 1
        rw [htDst_eq]; dsimp only [trNew]; rw [ht1_eq2]
        have hle1 := termRecOk_pos_le_one hPt _ hp1_nlt
        have hle2 := termRecOk_pos_le_one hPt _ hp2_nlt
        have hp1 : P.terms[P.parse[j + 1].node].pos = 1 := by omega
        have hp2 : P.terms[P.parse[P.parse[j + 1].endPos].node].pos = 1 := by omega
        rw [ht1_pos hp1_nlt hp1, ht2_pos hp2_nlt hp2]; rfl
      · intro _ _ ht _; rw [htag5] at ht; omega
      · simp only [List.map_cons, List.map_append, shiftParseSeg_map_tok, htok1, htok2,
          Rew.func, toksOfTerm, Function.comp_apply]

/-! #### Non-Canonical Dual Formula Pair Push Helpers (for Arbitrary `PADAGProof`s) -/

def DAGBuilder.pushConstPair (B : DAGBuilder) (isBot : Bool) (bv : ℕ) : DAGBuilder × ℕ :=
  let n := B.forms.length
  if isBot then B.pushFormPair ⟨1, 0, 0, bv, n + 1, 0, 0⟩ ⟨0, 0, 0, bv, n, 0, 0⟩
  else B.pushFormPair ⟨0, 0, 0, bv, n + 1, 0, 0⟩ ⟨1, 0, 0, bv, n, 0, 0⟩

lemma DAGBuilder.pushConstPair_valid {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (isBot : Bool) (bv : ℕ) :
    let res := B.pushConstPair isBot bv
    B.Extends res.1 ∧ res.1.Valid restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length = B.forms.length + 2 ∧ res.2 = B.forms.length ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = bv) ∧
    (∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2] = ⟨if isBot then 1 else 0, 0, 0, bv, B.forms.length + 1, 0, 0⟩) := by
  cases isBot with
  | false =>
    dsimp only [DAGBuilder.pushConstPair, Bool.false_eq_true, ↓reduceIte]
    let f : FormRec := ⟨0, 0, 0, bv, B.forms.length + 1, 0, 0⟩
    let fn : FormRec := ⟨1, 0, 0, bv, B.forms.length, 0, 0⟩
    have hV1 : (B.pushFormPair f fn).1.Valid restrict := B.pushFormPair_valid hV
      (by simp [formStructOkRelaxed, f])
      (by simp [formStructOkRelaxed, fn])
      (by simp [formNegOk, f, fn])
      (by simp [formNegOk, f, fn])
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
    refine ⟨B.pushFormPair_extends _ _, hV1, rfl, rfl, rfl, rfl,
      by simp [DAGBuilder.pushFormPair], rfl, ?_,
      ⟨by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair]⟩⟩
    intro i hi hge
    simp only [Bool.false_eq_true, ↓reduceIte, DAGBuilder.pushFormPair, List.length_append,
      List.length_cons, List.length_nil] at hi
    by_cases h1 : i = B.forms.length
    · subst h1; simp [DAGBuilder.pushFormPair]
    · have h2 : i = B.forms.length + 1 := by omega
      subst h2; simp [DAGBuilder.pushFormPair]
  | true =>
    dsimp only [DAGBuilder.pushConstPair, ↓reduceIte]
    let f : FormRec := ⟨1, 0, 0, bv, B.forms.length + 1, 0, 0⟩
    let fn : FormRec := ⟨0, 0, 0, bv, B.forms.length, 0, 0⟩
    have hV1 : (B.pushFormPair f fn).1.Valid restrict := B.pushFormPair_valid hV
      (by simp [formStructOkRelaxed, f])
      (by simp [formStructOkRelaxed, fn])
      (by simp [formNegOk, f, fn])
      (by simp [formNegOk, f, fn])
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
    refine ⟨B.pushFormPair_extends _ _, hV1, rfl, rfl, rfl, rfl,
      by simp [DAGBuilder.pushFormPair], rfl, ?_,
      ⟨by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair]⟩⟩
    intro i hi hge
    simp only [↓reduceIte, DAGBuilder.pushFormPair, List.length_append,
      List.length_cons, List.length_nil] at hi
    by_cases h1 : i = B.forms.length
    · subst h1; simp [DAGBuilder.pushFormPair]
    · have h2 : i = B.forms.length + 1 := by omega
      subst h2; simp [DAGBuilder.pushFormPair]

def DAGBuilder.pushAtomPair (B : DAGBuilder) (tag t1 t2 bv : ℕ) : DAGBuilder × ℕ :=
  let n := B.forms.length
  let dualTag := match tag with | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
  B.pushFormPair ⟨tag, t1, t2, bv, n + 1, 0, 0⟩ ⟨dualTag, t1, t2, bv, n, 0, 0⟩

lemma DAGBuilder.pushAtomPair_valid {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) {tag t1 t2 bv : ℕ}
    (htag : tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5)
    (ht1 : t1 < B.terms.length) (ht2 : t2 < B.terms.length)
    (hmb1 : B.terms[t1].minBv ≤ bv) (hmb2 : B.terms[t2].minBv ≤ bv) :
    let res := B.pushAtomPair tag t1 t2 bv
    B.Extends res.1 ∧ res.1.Valid restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length = B.forms.length + 2 ∧ res.2 = B.forms.length ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = bv) ∧
    (∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2] = ⟨tag, t1, t2, bv, B.forms.length + 1, 0, 0⟩) := by
  dsimp only [DAGBuilder.pushAtomPair]
  let dualTag := match tag with | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4
  let f : FormRec := ⟨tag, t1, t2, bv, B.forms.length + 1, 0, 0⟩
  let fn : FormRec := ⟨dualTag, t1, t2, bv, B.forms.length, 0, 0⟩
  rcases htag with rfl | rfl | rfl | rfl <;> (
    have hV1 : (B.pushFormPair f fn).1.Valid restrict := B.pushFormPair_valid hV
      (by simp [formStructOkRelaxed, f, ht1, ht2, hmb1, hmb2])
      (by simp [formStructOkRelaxed, fn, dualTag, ht1, ht2, hmb1, hmb2])
      (by simp [formNegOk, f, fn, dualTag])
      (by simp [formNegOk, f, fn, dualTag])
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
    refine ⟨B.pushFormPair_extends _ _, hV1, rfl, rfl, rfl, rfl,
      by simp [DAGBuilder.pushFormPair], rfl, ?_,
      ⟨by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair]⟩⟩
    intro i hi hge
    dsimp only [DAGBuilder.pushFormPair] at hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases h1 : i = B.forms.length
    · subst h1; simp [DAGBuilder.pushFormPair]
    · have h2 : i = B.forms.length + 1 := by omega
      subst h2; simp [DAGBuilder.pushFormPair])

def DAGBuilder.pushBinPair (B : DAGBuilder) (isOr : Bool) (i1 i2 bv : ℕ) : DAGBuilder × ℕ :=
  match B.forms[i1]?, B.forms[i2]? with
  | some f1, some f2 =>
    let n := B.forms.length
    let sr := max f1.sr f2.sr
    let pr := max f1.pr f2.pr
    if isOr then
      B.pushFormPair ⟨7, i1, i2, bv, n + 1, sr, pr⟩ ⟨6, f1.neg, f2.neg, bv, n, pr, sr⟩
    else
      B.pushFormPair ⟨6, i1, i2, bv, n + 1, sr, pr⟩ ⟨7, f1.neg, f2.neg, bv, n, pr, sr⟩
  | _, _ => (B, 0)

lemma DAGBuilder.pushBinPair_valid {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (isOr : Bool) {i1 i2 bv : ℕ}
    (hi1 : i1 < B.forms.length) (hi2 : i2 < B.forms.length)
    (hbv1 : B.forms[i1].bv = bv) (hbv2 : B.forms[i2].bv = bv) :
    let res := B.pushBinPair isOr i1 i2 bv
    B.Extends res.1 ∧ res.1.Valid restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length = B.forms.length + 2 ∧ res.2 = B.forms.length ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = bv) ∧
    (∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2] = ⟨if isOr then 7 else 6, i1, i2, bv, B.forms.length + 1,
        max B.forms[i1].sr B.forms[i2].sr, max B.forms[i1].pr B.forms[i2].pr⟩) := by
  have hfs1 := hV.formOk i1 hi1
  have hfs2 := hV.formOk i2 hi2
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi1, Bool.and_eq_true,
    decide_eq_true_eq] at hfs1
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hi2, Bool.and_eq_true,
    decide_eq_true_eq] at hfs2
  have hn1 : B.forms[i1].neg < B.forms.length := hfs1.1
  have hn2 : B.forms[i2].neg < B.forms.length := hfs2.1
  have hnok1 := hV.negOk i1 hi1
  have hnok2 := hV.negOk i2 hi2
  simp only [formNegOk, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hn1,
    Bool.and_eq_true, beq_iff_eq] at hnok1
  simp only [formNegOk, List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hn2,
    Bool.and_eq_true, beq_iff_eq] at hnok2
  obtain ⟨⟨⟨⟨hn1_neg, hn1_bv⟩, hn1_sr⟩, hn1_pr⟩, _⟩ := hnok1
  obtain ⟨⟨⟨⟨hn2_neg, hn2_bv⟩, hn2_sr⟩, hn2_pr⟩, _⟩ := hnok2
  have hrank : restrict = true →
      max B.forms[i1].sr B.forms[i2].sr ≤ ISIGMA1_RANK_BOUND ∧
      max B.forms[i1].pr B.forms[i2].pr ≤ ISIGMA1_RANK_BOUND ∧
      max B.forms[i1].pr B.forms[i2].pr ≤ ISIGMA1_RANK_BOUND ∧
      max B.forms[i1].sr B.forms[i2].sr ≤ ISIGMA1_RANK_BOUND := by
    intro hr
    have h1 := hV.rankOk hr _ (List.getElem_mem hi1)
    have h2 := hV.rankOk hr _ (List.getElem_mem hi2)
    exact ⟨max_le h1.1 h2.1, max_le h1.2 h2.2, max_le h1.2 h2.2, max_le h1.1 h2.1⟩
  cases isOr with
  | false =>
    dsimp only [DAGBuilder.pushBinPair]
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    let f : FormRec := ⟨6, i1, i2, bv, B.forms.length + 1,
      max B.forms[i1].sr B.forms[i2].sr, max B.forms[i1].pr B.forms[i2].pr⟩
    let fn : FormRec := ⟨7, B.forms[i1].neg, B.forms[i2].neg, bv, B.forms.length,
      max B.forms[i1].pr B.forms[i2].pr, max B.forms[i1].sr B.forms[i2].sr⟩
    have hV1 : (B.pushFormPair f fn).1.Valid restrict := B.pushFormPair_valid hV
      (by simp [formStructOkRelaxed, f, List.getElem?_append_left hi1, List.getElem?_append_left hi2,
            hi1, hi2, hbv1, hbv2])
      (by simp [formStructOkRelaxed, fn, List.getElem?_append_left hn1, List.getElem?_append_left hn2,
            List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem hn2,
            hn1_bv, hn1_sr, hn1_pr, hn2_bv, hn2_sr, hn2_pr, hbv1, hbv2,
            show B.forms[i1].neg < B.forms.length + 1 by omega,
            show B.forms[i2].neg < B.forms.length + 1 by omega])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hi1, List.getElem?_append_left hi2,
            List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hn1, List.getElem?_append_left hn2,
            List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem hn2, hn1_neg, hn2_neg])
      hrank
    refine ⟨B.pushFormPair_extends _ _, hV1, rfl, rfl, rfl, rfl,
      by simp [DAGBuilder.pushFormPair], rfl, ?_,
      ⟨by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair]⟩⟩
    intro i hi hge
    simp only [Bool.false_eq_true, ↓reduceIte, DAGBuilder.pushFormPair, List.length_append,
      List.length_cons, List.length_nil] at hi
    by_cases h1 : i = B.forms.length
    · subst h1; simp [DAGBuilder.pushFormPair]
    · have h2 : i = B.forms.length + 1 := by omega
      subst h2; simp [DAGBuilder.pushFormPair]
  | true =>
    dsimp only [DAGBuilder.pushBinPair]
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2]
    dsimp only [↓reduceIte]
    let f : FormRec := ⟨7, i1, i2, bv, B.forms.length + 1,
      max B.forms[i1].sr B.forms[i2].sr, max B.forms[i1].pr B.forms[i2].pr⟩
    let fn : FormRec := ⟨6, B.forms[i1].neg, B.forms[i2].neg, bv, B.forms.length,
      max B.forms[i1].pr B.forms[i2].pr, max B.forms[i1].sr B.forms[i2].sr⟩
    have hV1 : (B.pushFormPair f fn).1.Valid restrict := B.pushFormPair_valid hV
      (by simp [formStructOkRelaxed, f, List.getElem?_append_left hi1, List.getElem?_append_left hi2,
            hi1, hi2, hbv1, hbv2])
      (by simp [formStructOkRelaxed, fn, List.getElem?_append_left hn1, List.getElem?_append_left hn2,
            List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem hn2,
            hn1_bv, hn1_sr, hn1_pr, hn2_bv, hn2_sr, hn2_pr, hbv1, hbv2,
            show B.forms[i1].neg < B.forms.length + 1 by omega,
            show B.forms[i2].neg < B.forms.length + 1 by omega])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hi1, List.getElem?_append_left hi2,
            List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hn1, List.getElem?_append_left hn2,
            List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem hn2, hn1_neg, hn2_neg])
      hrank
    refine ⟨B.pushFormPair_extends _ _, hV1, rfl, rfl, rfl, rfl,
      by simp [DAGBuilder.pushFormPair], rfl, ?_,
      ⟨by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair]⟩⟩
    intro i hi hge
    simp only [↓reduceIte, DAGBuilder.pushFormPair, List.length_append,
      List.length_cons, List.length_nil] at hi
    by_cases h1 : i = B.forms.length
    · subst h1; simp [DAGBuilder.pushFormPair]
    · have h2 : i = B.forms.length + 1 := by omega
      subst h2; simp [DAGBuilder.pushFormPair]

def DAGBuilder.pushQuantPair (B : DAGBuilder) (isExs : Bool) (fb bv : ℕ) : DAGBuilder × ℕ :=
  match B.forms[fb]? with
  | some fbody =>
    let n := B.forms.length
    if !isExs then
      let isB := isBallBody B.terms B.forms fb
      let sr := if isB then 0 else max 1 fbody.pr + 1
      let pr := if isB then 0 else max 1 fbody.pr
      B.pushFormPair ⟨8, fb, 0, bv, n + 1, sr, pr⟩ ⟨9, fbody.neg, 0, bv, n, pr, sr⟩
    else
      let isB := isBexBody B.terms B.forms fb
      let sr := if isB then 0 else max 1 fbody.sr
      let pr := if isB then 0 else max 1 fbody.sr + 1
      B.pushFormPair ⟨9, fb, 0, bv, n + 1, sr, pr⟩ ⟨8, fbody.neg, 0, bv, n, pr, sr⟩
  | none => (B, 0)

lemma DAGBuilder.pushQuantPair_valid {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) (isExs : Bool) {fb bv : ℕ}
    (hfb : fb < B.forms.length) (hbvb : B.forms[fb].bv = bv + 1)
    (hrank : restrict = true →
      if !isExs then
        (if isBallBody B.terms B.forms fb then 0 else max 1 B.forms[fb].pr + 1) ≤ ISIGMA1_RANK_BOUND ∧
        (if isBallBody B.terms B.forms fb then 0 else max 1 B.forms[fb].pr) ≤ ISIGMA1_RANK_BOUND
      else
        (if isBexBody B.terms B.forms fb then 0 else max 1 B.forms[fb].sr) ≤ ISIGMA1_RANK_BOUND ∧
        (if isBexBody B.terms B.forms fb then 0 else max 1 B.forms[fb].sr + 1) ≤ ISIGMA1_RANK_BOUND) :
    let res := B.pushQuantPair isExs fb bv
    B.Extends res.1 ∧ res.1.Valid restrict ∧
    res.1.terms = B.terms ∧ res.1.rws = B.rws ∧ res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
    res.1.forms.length = B.forms.length + 2 ∧ res.2 = B.forms.length ∧
    (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv = bv) ∧
    (∃ hi : res.2 < res.1.forms.length,
      res.1.forms[res.2].tag = (if isExs then 9 else 8) ∧
      res.1.forms[res.2].a1 = fb ∧ res.1.forms[res.2].a2 = 0 ∧ res.1.forms[res.2].bv = bv ∧
      res.1.forms[res.2].sr =
        (if !isExs then if isBallBody B.terms B.forms fb then 0 else max 1 B.forms[fb].pr + 1
         else if isBexBody B.terms B.forms fb then 0 else max 1 B.forms[fb].sr) ∧
      res.1.forms[res.2].pr =
        (if !isExs then if isBallBody B.terms B.forms fb then 0 else max 1 B.forms[fb].pr
         else if isBexBody B.terms B.forms fb then 0 else max 1 B.forms[fb].sr + 1)) := by
  have hfs := hV.formOk fb hfb
  simp only [formStructOkRelaxed, List.getElem?_eq_getElem hfb, Bool.and_eq_true,
    decide_eq_true_eq] at hfs
  have hnb : B.forms[fb].neg < B.forms.length := hfs.1
  have hnok := hV.negOk fb hfb
  simp only [formNegOk, List.getElem?_eq_getElem hfb, List.getElem?_eq_getElem hnb,
    Bool.and_eq_true, beq_iff_eq] at hnok
  obtain ⟨⟨⟨⟨hn_neg, hn_bv⟩, hn_sr⟩, hn_pr⟩, _⟩ := hnok
  cases isExs
  · dsimp only [DAGBuilder.pushQuantPair]
    rw [List.getElem?_eq_getElem hfb]
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    let sr := if isBallBody B.terms B.forms fb then 0 else max 1 B.forms[fb].pr + 1
    let pr := if isBallBody B.terms B.forms fb then 0 else max 1 B.forms[fb].pr
    let f : FormRec := ⟨8, fb, 0, bv, B.forms.length + 1, sr, pr⟩
    let fn : FormRec := ⟨9, B.forms[fb].neg, 0, bv, B.forms.length, pr, sr⟩
    have hpref : B.forms <+: (B.forms ++ [f, fn]) := List.prefix_append _ _
    have hball : isBallBody B.terms (B.forms ++ [f, fn]) fb = isBallBody B.terms B.forms fb :=
      isBallBody_prefix (List.prefix_refl _) hpref hV.formOk hfb
    have hbex : isBexBody B.terms (B.forms ++ [f, fn]) B.forms[fb].neg = isBallBody B.terms B.forms fb := by
      rw [isBexBody_prefix (List.prefix_refl _) hpref hV.formOk hnb,
        ← isBallBody_eq_isBexBody_neg hV.formOk hV.negOk hfb]
    have hV1 : (B.pushFormPair f fn).1.Valid restrict := B.pushFormPair_valid hV
      (by rw [formStructOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only [f]
          rw [List.getElem?_append_left hfb, List.getElem?_eq_getElem hfb, hball]
          cases h : isBallBody B.terms B.forms fb <;> simp [sr, pr, h, hfb, hbvb])
      (by rw [formStructOkRelaxed, List.getElem?_append_right (Nat.le_succ _),
            show B.forms.length + 1 - B.forms.length = 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_zero]
          dsimp only [fn]
          rw [List.getElem?_append_left hnb, List.getElem?_eq_getElem hnb, hbex]
          cases h : isBallBody B.terms B.forms fb <;>
            simp [sr, pr, h, hn_bv, hn_sr, hbvb, show B.forms[fb].neg < B.forms.length + 1 by omega])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hfb, List.getElem?_eq_getElem hfb])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hnb, List.getElem?_eq_getElem hnb, hn_neg])
      (fun hr => by
        have h := hrank hr; simp only [Bool.not_false, ↓reduceIte] at h
        exact ⟨h.1, h.2, h.2, h.1⟩)
    refine ⟨B.pushFormPair_extends _ _, hV1, rfl, rfl, rfl, rfl,
      by simp [DAGBuilder.pushFormPair], rfl, ?_,
      ⟨by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair],
        by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair],
        by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair],
        by simp [DAGBuilder.pushFormPair]⟩⟩
    intro i hi hge
    simp only [DAGBuilder.pushFormPair, List.length_append, List.length_cons, List.length_nil] at hi
    by_cases h1 : i = B.forms.length
    · subst h1; simp [DAGBuilder.pushFormPair]
    · have h2 : i = B.forms.length + 1 := by omega
      subst h2; simp [DAGBuilder.pushFormPair]
  · dsimp only [DAGBuilder.pushQuantPair]
    rw [List.getElem?_eq_getElem hfb]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let sr := if isBexBody B.terms B.forms fb then 0 else max 1 B.forms[fb].sr
    let pr := if isBexBody B.terms B.forms fb then 0 else max 1 B.forms[fb].sr + 1
    let f : FormRec := ⟨9, fb, 0, bv, B.forms.length + 1, sr, pr⟩
    let fn : FormRec := ⟨8, B.forms[fb].neg, 0, bv, B.forms.length, pr, sr⟩
    have hpref : B.forms <+: (B.forms ++ [f, fn]) := List.prefix_append _ _
    have hbex : isBexBody B.terms (B.forms ++ [f, fn]) fb = isBexBody B.terms B.forms fb :=
      isBexBody_prefix (List.prefix_refl _) hpref hV.formOk hfb
    have hball : isBallBody B.terms (B.forms ++ [f, fn]) B.forms[fb].neg = isBexBody B.terms B.forms fb := by
      rw [isBallBody_prefix (List.prefix_refl _) hpref hV.formOk hnb,
        isBallBody_eq_isBexBody_neg hV.formOk hV.negOk hnb, hn_neg]
    have hV1 : (B.pushFormPair f fn).1.Valid restrict := B.pushFormPair_valid hV
      (by rw [formStructOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only [f]
          rw [List.getElem?_append_left hfb, List.getElem?_eq_getElem hfb, hbex]
          cases h : isBexBody B.terms B.forms fb <;> simp [sr, pr, h, hfb, hbvb])
      (by rw [formStructOkRelaxed, List.getElem?_append_right (Nat.le_succ _),
            show B.forms.length + 1 - B.forms.length = 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_zero]
          dsimp only [fn]
          rw [List.getElem?_append_left hnb, List.getElem?_eq_getElem hnb, hball]
          cases h : isBexBody B.terms B.forms fb <;>
            simp [sr, pr, h, hn_bv, hn_pr, hbvb, show B.forms[fb].neg < B.forms.length + 1 by omega])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hfb, List.getElem?_eq_getElem hfb])
      (by simp [formNegOk, f, fn, List.getElem?_append_left hnb, List.getElem?_eq_getElem hnb, hn_neg])
      (fun hr => by
        have h := hrank hr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨h.1, h.2, h.2, h.1⟩)
    refine ⟨B.pushFormPair_extends _ _, hV1, rfl, rfl, rfl, rfl,
      by simp [DAGBuilder.pushFormPair], rfl, ?_,
      ⟨by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair],
        by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair],
        by simp [DAGBuilder.pushFormPair], by simp [DAGBuilder.pushFormPair],
        by simp [DAGBuilder.pushFormPair]⟩⟩
    intro i hi hge
    simp only [DAGBuilder.pushFormPair, List.length_append, List.length_cons, List.length_nil] at hi
    by_cases h1 : i = B.forms.length
    · subst h1; simp [DAGBuilder.pushFormPair]
    · have h2 : i = B.forms.length + 1 := by omega
      subst h2; simp [DAGBuilder.pushFormPair]

/-- Helper predicate for preserving bounded-quantifier atoms `#0 < t` / `#0 ≮ t` with `t.pos = 1`. -/
def isLtZeroPos (terms : List TermRec) (forms : List FormRec) (tag idx : ℕ) : Prop :=
  match forms[idx]? with
  | some fl =>
    fl.tag = tag ∧
    match terms[fl.a1]?, terms[fl.a2]? with
    | some t0, some t1 => t0.tag = 2 ∧ t0.a1 = 0 ∧ t1.pos = 1
    | _, _ => False
  | none => False

lemma isLtZeroPos_prefix {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (ht : t₁ <+: t₂) (hf : f₁ <+: f₂) {tag idx : ℕ}
    (h : isLtZeroPos t₁ f₁ tag idx) : isLtZeroPos t₂ f₂ tag idx := by
  unfold isLtZeroPos at h ⊢
  cases hfl : f₁[idx]? with
  | none => rw [hfl] at h; exact False.elim h
  | some fl =>
    rw [hfl] at h
    have hidx : idx < f₁.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hfl; cases hfl
    rw [getElem?_of_prefix hf hidx, hfl]
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    cases ht1 : t₁[fl.a1]? with
    | none => rw [ht1] at h2; exact False.elim h2
    | some u1 =>
      cases ht2 : t₁[fl.a2]? with
      | none => rw [ht1, ht2] at h2; exact False.elim h2
      | some u2 =>
        rw [ht1, ht2] at h2
        have ha1 : fl.a1 < t₁.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at ht1; cases ht1
        have ha2 : fl.a2 < t₁.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at ht2; cases ht2
        rw [getElem?_of_prefix ht ha1, ht1, getElem?_of_prefix ht ha2, ht2]
        exact h2

/-- Walk a parsed closed semiformula `ψ` at depth `d`, building the substituted formula DAG,
`kind = 0` rewrite witness, and matching Polish parse segment while preserving `sr, pr` bounds
unconditionally. -/
def substWalkForm (P : PADAGProof) (tN : ℕ) (segN : List ParseRec) :
    {d : ℕ} → DAGBuilder → ArithmeticSemisentence (d + 1) → ℕ →
      DAGBuilder × ℕ × ℕ × List ParseRec
  | d, B, ⊤, j =>
    match P.parse[j]? with
    | some r =>
      let (B1, fDst) := B.pushConstPair false d
      let (B2, rwIdx) := B1.pushRw ⟨1, 0, tN, d, r.node, fDst, 0, 0⟩
      (B2, fDst, rwIdx, [⟨TOK_VERUM, 1, fDst, 1⟩])
    | none => (B, 0, 0, [])
  | d, B, ⊥, j =>
    match P.parse[j]? with
    | some r =>
      let (B1, fDst) := B.pushConstPair true d
      let (B2, rwIdx) := B1.pushRw ⟨1, 0, tN, d, r.node, fDst, 0, 0⟩
      (B2, fDst, rwIdx, [⟨TOK_FALSUM, 1, fDst, 1⟩])
    | none => (B, 0, 0, [])
  | d, B, .rel (arity := 2) .eq v, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, t1, rw1, seg1) := substWalkTerm P tN segN B (v 0) (j + 1)
      let (B2, t2, rw2, seg2) := substWalkTerm P tN segN B1 (v 1) p1.endPos
      let (B3, fDst) := B2.pushAtomPair 2 t1 t2 d
      let (B4, rwIdx) := B3.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, rw2⟩
      let segOut : List ParseRec :=
        ⟨TOK_EQ, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      (B4, fDst, rwIdx, segOut)
    | _, _ => (B, 0, 0, [])
  | d, B, .nrel (arity := 2) .eq v, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, t1, rw1, seg1) := substWalkTerm P tN segN B (v 0) (j + 1)
      let (B2, t2, rw2, seg2) := substWalkTerm P tN segN B1 (v 1) p1.endPos
      let (B3, fDst) := B2.pushAtomPair 3 t1 t2 d
      let (B4, rwIdx) := B3.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, rw2⟩
      let segOut : List ParseRec :=
        ⟨TOK_NEQ, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      (B4, fDst, rwIdx, segOut)
    | _, _ => (B, 0, 0, [])
  | d, B, .rel (arity := 2) .lt v, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, t1, rw1, seg1) := substWalkTerm P tN segN B (v 0) (j + 1)
      let (B2, t2, rw2, seg2) := substWalkTerm P tN segN B1 (v 1) p1.endPos
      let (B3, fDst) := B2.pushAtomPair 4 t1 t2 d
      let (B4, rwIdx) := B3.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, rw2⟩
      let segOut : List ParseRec :=
        ⟨TOK_LT, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      (B4, fDst, rwIdx, segOut)
    | _, _ => (B, 0, 0, [])
  | d, B, .nrel (arity := 2) .lt v, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, t1, rw1, seg1) := substWalkTerm P tN segN B (v 0) (j + 1)
      let (B2, t2, rw2, seg2) := substWalkTerm P tN segN B1 (v 1) p1.endPos
      let (B3, fDst) := B2.pushAtomPair 5 t1 t2 d
      let (B4, rwIdx) := B3.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, rw2⟩
      let segOut : List ParseRec :=
        ⟨TOK_NLT, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      (B4, fDst, rwIdx, segOut)
    | _, _ => (B, 0, 0, [])
  | d, B, φ₁ ⋏ φ₂, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, f1, rw1, seg1) := substWalkForm P tN segN B φ₁ (j + 1)
      let (B2, f2, rw2, seg2) := substWalkForm P tN segN B1 φ₂ p1.endPos
      let (B3, fDst) := B2.pushBinPair false f1 f2 d
      let (B4, rwIdx) := B3.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, rw2⟩
      let segOut : List ParseRec :=
        ⟨TOK_AND, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      (B4, fDst, rwIdx, segOut)
    | _, _ => (B, 0, 0, [])
  | d, B, φ₁ ⋎ φ₂, j =>
    match P.parse[j]?, P.parse[j + 1]? with
    | some r, some p1 =>
      let (B1, f1, rw1, seg1) := substWalkForm P tN segN B φ₁ (j + 1)
      let (B2, f2, rw2, seg2) := substWalkForm P tN segN B1 φ₂ p1.endPos
      let (B3, fDst) := B2.pushBinPair true f1 f2 d
      let (B4, rwIdx) := B3.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, rw2⟩
      let segOut : List ParseRec :=
        ⟨TOK_OR, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
          (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)
      (B4, fDst, rwIdx, segOut)
    | _, _ => (B, 0, 0, [])
  | d, B, ∀¹ φ₁, j =>
    match P.parse[j]? with
    | some r =>
      let (B1, fb, rw1, seg1) := substWalkForm P tN segN B φ₁ (j + 1)
      let (B2, fDst) := B1.pushQuantPair false fb d
      let (B3, rwIdx) := B2.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, 0⟩
      let segOut : List ParseRec :=
        ⟨TOK_ALL, 1 + seg1.length, fDst, 1⟩ :: shiftParseSeg 1 seg1
      (B3, fDst, rwIdx, segOut)
    | none => (B, 0, 0, [])
  | d, B, ∃¹ φ₁, j =>
    match P.parse[j]? with
    | some r =>
      let (B1, fb, rw1, seg1) := substWalkForm P tN segN B φ₁ (j + 1)
      let (B2, fDst) := B1.pushQuantPair true fb d
      let (B3, rwIdx) := B2.pushRw ⟨1, 0, tN, d, r.node, fDst, rw1, 0⟩
      let segOut : List ParseRec :=
        ⟨TOK_EXS, 1 + seg1.length, fDst, 1⟩ :: shiftParseSeg 1 seg1
      (B3, fDst, rwIdx, segOut)
    | none => (B, 0, 0, [])

lemma parseSegOk_singleton_const_form {terms : List TermRec} {forms : List FormRec}
    {tok tag idx : ℕ} (htok_tag : (tok = TOK_VERUM ∧ tag = 0) ∨ (tok = TOK_FALSUM ∧ tag = 1))
    (hi : idx < forms.length) (htg : forms[idx].tag = tag) :
    parseSegOk terms forms [⟨tok, 1, idx, 1⟩] := by
  intro j hj
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  rw [parseRecOk_some (show GetElem?.getElem? [⟨tok, 1, idx, 1⟩] 0 = some ⟨tok, 1, idx, 1⟩ from rfl)]
  dsimp only
  rw [List.getElem?_eq_getElem hi]
  rcases htok_tag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [TOK_VERUM, TOK_FALSUM, hi, htg]

lemma parseRecOk_cons_quant_form {terms : List TermRec} {forms : List FormRec}
    {tok tag idx body : ℕ} {seg1 : List ParseRec}
    (htok_tag : (tok = TOK_ALL ∧ tag = 8) ∨ (tok = TOK_EXS ∧ tag = 9))
    (hi : idx < forms.length) (htg : forms[idx].tag = tag) (ha1 : forms[idx].a1 = body)
    (hne1 : 0 < seg1.length) (hf01 : seg1[0].isForm = 1)
    (hnode1 : seg1[0].node = body) (hend1 : seg1[0].endPos = seg1.length) :
    parseRecOk terms forms (⟨tok, 1 + seg1.length, idx, 1⟩ :: shiftParseSeg 1 seg1) 0 = true := by
  let L := ⟨tok, 1 + seg1.length, idx, 1⟩ :: shiftParseSeg 1 seg1
  have hlen : L.length = 1 + seg1.length := by simp [L, shiftParseSeg_length]; omega
  have hp1 : L[1]? = some { seg1[0] with endPos := seg1[0].endPos + 1 } := by
    simp only [L, List.getElem?_cons_succ, shiftParseSeg_getElem?,
      List.getElem?_eq_getElem hne1, Option.map_some]
  change parseRecOk terms forms L 0 = true
  rw [parseRecOk_some (show L[0]? = some ⟨tok, 1 + seg1.length, idx, 1⟩ from rfl)]
  dsimp only
  rw [List.getElem?_eq_getElem hi]
  rcases htok_tag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    dsimp only [TOK_ALL, TOK_EXS]
    rw [Nat.zero_add, hp1]; dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hlen, hf01, hnode1, hend1, htg, ha1]
    exact ⟨⟨by omega, by omega⟩, hi, by omega, ⟨⟨⟨trivial, by omega⟩, trivial⟩, trivial⟩⟩)

set_option maxHeartbeats 800000 in
lemma substWalkForm_spec {restrict : Bool} {P : PADAGProof} {n tN : ℕ}
    {segN : List ParseRec}
    (hPt : ∀ i < P.terms.length, termRecOk P.terms i = true)
    (hPf : ∀ i < P.forms.length, formStructOk P.terms P.forms i = true)
    (hPp : ∀ p < P.parse.length, parseRecOk P.terms P.forms P.parse p = true) :
    ∀ {d : ℕ} (ψ : ArithmeticSemisentence (d + 1)) (B : DAGBuilder) (j : ℕ) {rest : List ℕ},
      (DAGBuilder.ofProof P).Extends B → B.Valid restrict →
      (∃ htN : tN < B.terms.length, B.terms[tN].minBv = 0 ∧ B.terms[tN].pos = 1) →
      (parseSegOk B.terms B.forms segN ∧ 0 < segN.length ∧
        segN[0]?.map ParseRec.isForm = some 0 ∧ segN[0]?.map ParseRec.node = some tN ∧
        segN[0]?.map ParseRec.endPos = some segN.length ∧
        ∀ m : ℕ, segN.map ParseRec.tok = toksOfTerm (bnumAux n : ClosedSemiterm ℒₒᵣ m)) →
      (hj : j < P.parse.length) → P.parse[j].isForm = 1 →
      (P.parse.drop j).map ParseRec.tok = toksOfForm ψ ++ rest →
      (∃ hs : P.parse[j].node < P.forms.length, P.forms[P.parse[j].node].bv = d + 1) →
      let res := substWalkForm P tN segN B ψ j
      B.Extends res.1 ∧ res.1.Valid restrict ∧
      res.1.steps = B.steps ∧ res.1.parse = B.parse ∧
      (res.1.terms.map TermRec.cost).sum ≤ (B.terms.map TermRec.cost).sum + (toksOfForm ψ).length ∧
      res.1.forms.length ≤ B.forms.length + 2 * (toksOfForm ψ).length ∧
      res.1.rws.length ≤ B.rws.length + (toksOfForm ψ).length ∧
      (∀ i (hi : i < res.1.forms.length), B.forms.length ≤ i → res.1.forms[i].bv ≤ P.forms.length) ∧
      (∀ e (he : e < res.1.rws.length), B.rws.length ≤ e → res.1.rws[e].depth ≤ P.forms.length) ∧
      (∃ hf : res.2.1 < res.1.forms.length,
        res.1.forms[res.2.1].bv = d ∧
        (∀ hs : P.parse[j].node < P.forms.length,
          res.1.forms[res.2.1].tag = P.forms[P.parse[j].node].tag ∧
          res.1.forms[res.2.1].sr ≤ P.forms[P.parse[j].node].sr ∧
          res.1.forms[res.2.1].pr ≤ P.forms[P.parse[j].node].pr) ∧
        (0 < d → isLtZeroPos P.terms P.forms 5 P.parse[j].node →
          isLtZeroPos res.1.terms res.1.forms 5 res.2.1) ∧
        (0 < d → isLtZeroPos P.terms P.forms 4 P.parse[j].node →
          isLtZeroPos res.1.terms res.1.forms 4 res.2.1) ∧
        (0 < d → isBallBody P.terms P.forms P.parse[j].node = true →
          isBallBody res.1.terms res.1.forms res.2.1 = true) ∧
        (0 < d → isBexBody P.terms P.forms P.parse[j].node = true →
          isBexBody res.1.terms res.1.forms res.2.1 = true)) ∧
      (∃ hrw : res.2.2.1 < res.1.rws.length,
        res.1.rws[res.2.2.1].isForm = 1 ∧ res.1.rws[res.2.2.1].kind = 0 ∧
        res.1.rws[res.2.2.1].tIdx = tN ∧ res.1.rws[res.2.2.1].depth = d ∧
        res.1.rws[res.2.2.1].src = P.parse[j].node ∧ res.1.rws[res.2.2.1].dst = res.2.1) ∧
      parseSegOk res.1.terms res.1.forms res.2.2.2 ∧
      (0 < res.2.2.2.length ∧ res.2.2.2[0]?.map ParseRec.isForm = some 1 ∧
        res.2.2.2[0]?.map ParseRec.node = some res.2.1 ∧
        res.2.2.2[0]?.map ParseRec.endPos = some res.2.2.2.length) ∧
      res.2.2.2.map ParseRec.tok = toksOfForm (substAtDepth n d ▹ ψ)
  | d, ⊤, B, j, rest, hPB, hV, ⟨htN, htNmb, _⟩, _, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    obtain ⟨htok0, _⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_VERUM, Bool.and_eq_true, beq_iff_eq] at hbody
    have htg : P.forms[P.parse[j].node].tag = 0 := hbody.2
    have hd_le : d ≤ P.forms.length := by
      have hfs := hPf _ hs_lt
      simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true,
        decide_eq_true_eq] at hfs; omega
    rw [substWalkForm.eq_def]; dsimp only
    rw [List.getElem?_eq_getElem hj]; dsimp only
    have hsp1 := B.pushConstPair_valid hV false d
    rcases h1 : B.pushConstPair false d with ⟨B1, fDst⟩; rw [h1] at hsp1; dsimp only at hsp1 ⊢
    obtain ⟨hE1, hV1, ht1, hr1, hs1, hp1, hfl1, hfDst_eq, hnbv1, ⟨hfDst1, hfd1⟩⟩ := hsp1
    simp only [Bool.false_eq_true, ↓reduceIte] at hfd1
    have htN1 : tN < B1.terms.length := by rw [ht1]; exact htN
    have hs1_lt : P.parse[j].node < B1.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE1.forms).length_le
    have hfs1_eq : B1.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
      getElem_of_prefix (hPB.forms.trans hE1.forms) hs_lt
    have hrw_ok : rwRecOkRelaxed B1.terms B1.forms
        (B1.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, 0, 0⟩]) B1.rws.length = true := by
      rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      rw [List.getElem?_eq_getElem htN1, List.getElem?_eq_getElem hs1_lt, List.getElem?_eq_getElem hfDst1]
      simp [ht1, htN, htNmb, hs1_lt, hfDst1, hfs1_eq, hfd1, htg, hs_bv]
    have hV2 := B1.pushRw_valid hV1 hrw_ok
    refine ⟨hE1.trans (B1.pushRw_extends _), hV2, hs1, hp1,
      by simp [DAGBuilder.pushRw, ht1], by simp [DAGBuilder.pushRw, hfl1, toksOfForm],
      by simp [DAGBuilder.pushRw, hr1, toksOfForm],
      fun i hi hge => by dsimp only [DAGBuilder.pushRw]; rw [hnbv1 i hi hge]; exact hd_le,
      fun e he hge => by
        have : e = B1.rws.length := by simp [DAGBuilder.pushRw, hr1] at he hge ⊢; omega
        subst this; simp [DAGBuilder.pushRw, hd_le],
      ⟨hfDst1, by simp [DAGBuilder.pushRw, hfd1],
        fun _ => by simp [DAGBuilder.pushRw, hfd1, htg],
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBallBody, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBexBody, List.getElem?_eq_getElem hs_lt, htg] at h⟩,
      ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw]⟩,
      parseSegOk_singleton_const_form (Or.inl ⟨rfl, rfl⟩) hfDst1 (by simp [DAGBuilder.pushRw, hfd1]),
      ⟨by simp, rfl, rfl, rfl⟩, by simp [toksOfForm]⟩
  | d, ⊥, B, j, rest, hPB, hV, ⟨htN, htNmb, _⟩, _, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    obtain ⟨htok0, _⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_FALSUM, Bool.and_eq_true, beq_iff_eq] at hbody
    have htg : P.forms[P.parse[j].node].tag = 1 := hbody.2
    have hd_le : d ≤ P.forms.length := by
      have hfs := hPf _ hs_lt
      simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true,
        decide_eq_true_eq] at hfs; omega
    rw [substWalkForm.eq_def]; dsimp only
    rw [List.getElem?_eq_getElem hj]; dsimp only
    have hsp1 := B.pushConstPair_valid hV true d
    rcases h1 : B.pushConstPair true d with ⟨B1, fDst⟩; rw [h1] at hsp1; dsimp only at hsp1 ⊢
    obtain ⟨hE1, hV1, ht1, hr1, hs1, hp1, hfl1, hfDst_eq, hnbv1, ⟨hfDst1, hfd1⟩⟩ := hsp1
    simp only [↓reduceIte] at hfd1
    have htN1 : tN < B1.terms.length := by rw [ht1]; exact htN
    have hs1_lt : P.parse[j].node < B1.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE1.forms).length_le
    have hfs1_eq : B1.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
      getElem_of_prefix (hPB.forms.trans hE1.forms) hs_lt
    have hrw_ok : rwRecOkRelaxed B1.terms B1.forms
        (B1.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, 0, 0⟩]) B1.rws.length = true := by
      rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      rw [List.getElem?_eq_getElem htN1, List.getElem?_eq_getElem hs1_lt, List.getElem?_eq_getElem hfDst1]
      simp [ht1, htN, htNmb, hs1_lt, hfDst1, hfs1_eq, hfd1, htg, hs_bv]
    have hV2 := B1.pushRw_valid hV1 hrw_ok
    refine ⟨hE1.trans (B1.pushRw_extends _), hV2, hs1, hp1,
      by simp [DAGBuilder.pushRw, ht1], by simp [DAGBuilder.pushRw, hfl1, toksOfForm],
      by simp [DAGBuilder.pushRw, hr1, toksOfForm],
      fun i hi hge => by dsimp only [DAGBuilder.pushRw]; rw [hnbv1 i hi hge]; exact hd_le,
      fun e he hge => by
        have : e = B1.rws.length := by simp [DAGBuilder.pushRw, hr1] at he hge ⊢; omega
        subst this; simp [DAGBuilder.pushRw, hd_le],
      ⟨hfDst1, by simp [DAGBuilder.pushRw, hfd1],
        fun _ => by simp [DAGBuilder.pushRw, hfd1, htg],
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBallBody, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBexBody, List.getElem?_eq_getElem hs_lt, htg] at h⟩,
      ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
        by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw]⟩,
      parseSegOk_singleton_const_form (Or.inr ⟨rfl, rfl⟩) hfDst1 (by simp [DAGBuilder.pushRw, hfd1]),
      ⟨by simp, rfl, rfl, rfl⟩, by simp [toksOfForm]⟩
  | d, .rel (arity := 2) r v, B, j, rest, hPB, hV, ⟨htN, htNmb, htNpos⟩,
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hd_le : d ≤ P.forms.length := by
      have hfs := hPf _ hs_lt
      simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true,
        decide_eq_true_eq] at hfs; omega
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    cases r <;> (
      simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody
      simp only [TOK_EQ, TOK_LT, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp2_lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp2_lt] at hbody3; dsimp only at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, _⟩, htg⟩, ha1_eq⟩, ha2_eq⟩ := hbody3
      obtain ⟨hend1, hp1_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 0) hj1 hp1f hdrop1
      have hdrop2 : (P.parse.drop P.parse[j + 1].endPos).map ParseRec.tok = toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨_, hp2_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 1) hp2_lt hp2f hdrop2
      rw [substWalkForm.eq_def]; dsimp only
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1]; dsimp only
      have hsp1 := substWalkTerm_spec hPt hPp (v 0) B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
        ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1
      rcases h1 : substWalkTerm P tN segN B (v 0) (j + 1) with ⟨B1, t1, rw1, seg1⟩
      rw [h1] at hsp1; dsimp only at hsp1 ⊢
      obtain ⟨hE1, hV1, hf1, hs1, hp1, hcost1, hrw1_len, hdep1,
        ⟨ht1_lt, ht1_mb, _, ht1_b0⟩, ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
        hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
      rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
      have htN1 : tN < B1.terms.length := lt_of_lt_of_le htN hE1.terms.length_le
      have hsp2 := substWalkTerm_spec hPt hPp (v 1) B1 P.parse[j + 1].endPos (hPB.trans hE1) hV1
        ⟨htN1, by rw [getElem_of_prefix hE1.terms htN]; exact htNmb,
          by rw [getElem_of_prefix hE1.terms htN]; exact htNpos⟩
        ⟨parseSegOk_prefix hE1.terms hE1.forms hsegN, hneN, hf0N, hndN, hendN, htoksN⟩
        hp2_lt hp2f hdrop2
      rcases h2 : substWalkTerm P tN segN B1 (v 1) P.parse[j + 1].endPos with ⟨B2, t2, rw2, seg2⟩
      rw [h2] at hsp2; dsimp only at hsp2 ⊢
      obtain ⟨hE2, hV2, hf2, hs2, hp2, hcost2, hrw2_len, hdep2,
        ⟨ht2_lt, ht2_mb, ht2_pos, _⟩, ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩,
        hseg2, ⟨hne2, hf02, hnd2, hend2'⟩, htok2⟩ := hsp2
      rw [List.getElem?_eq_getElem hne2, Option.map_some, Option.some.injEq] at hf02 hnd2 hend2'
      have ht1_lt2 : t1 < B2.terms.length := lt_of_lt_of_le ht1_lt hE2.terms.length_le
      have ht1_eq2 : B2.terms[t1] = B1.terms[t1] := getElem_of_prefix hE2.terms ht1_lt
      have hsp3 := B2.pushAtomPair_valid (tag := P.forms[P.parse[j].node].tag) hV2 (by omega)
        ht1_lt2 ht2_lt (by rw [ht1_eq2]; exact ht1_mb) ht2_mb
      rw [htg] at hsp3
      rcases h3 : B2.pushAtomPair _ t1 t2 d with ⟨B3, fDst⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
      obtain ⟨hE3, hV3, ht3, hr3, hs3, hp3, hfl3, hfDst_eq, hnbv3, ⟨hfDst3, hfd3⟩⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have htN3 : tN < B3.terms.length := lt_of_lt_of_le htN hE03.terms.length_le
      have hs3_lt : P.parse[j].node < B3.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE03.forms).length_le
      have hfs3_eq : B3.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
        getElem_of_prefix (hPB.forms.trans hE03.forms) hs_lt
      have hrw1_lt3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_lt3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN3, List.getElem?_eq_getElem hs3_lt, List.getElem?_eq_getElem hfDst3,
          List.getElem?_append_left hrw1_lt3, List.getElem?_eq_getElem hrw1_lt3,
          List.getElem?_append_left hrw2_lt3, List.getElem?_eq_getElem hrw2_lt3]
        simp only [getElem_of_prefix hE03.terms htN, hfs3_eq, hfd3, htg, hs_bv, ha1_eq, ha2_eq,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt,
          htN3, htNmb, hs3_lt, hfDst3, hrw1_lt3, hrw2_lt3,
          hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst,
          decide_true, beq_self_eq_true, Bool.and_self]
        rfl
      have hV4 := B3.pushRw_valid hV3 hrw_ok
      set B4 := (B3.pushRw ⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩).1
      have hE4 : B3.Extends B4 := B3.pushRw_extends _
      have hseg1_4 : parseSegOk B4.terms B4.forms seg1 :=
        parseSegOk_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
          ((hE2.forms.trans hE3.forms).trans hE4.forms) hseg1
      have hseg2_4 : parseSegOk B4.terms B4.forms seg2 :=
        parseSegOk_prefix (hE3.terms.trans hE4.terms) (hE3.forms.trans hE4.forms) hseg2
      have hsegOut4 : parseSegOk B4.terms B4.forms
          (⟨P.parse[j].tok, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) := by
        rw [htok0]
        exact parseSegOk_cons_binary hseg1_4 hseg2_4
          (parseRecOk_cons_binary_form (by first | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            hfDst3 (by simp [B4, DAGBuilder.pushRw, hfd3]) (by simp [B4, DAGBuilder.pushRw, hfd3])
            (by simp [B4, DAGBuilder.pushRw, hfd3]) hne1 hf01 hnd1 hend1' hne2 hf02 hnd2 hend2')
      rw [htok0] at hsegOut4
      refine ⟨hE03.trans hE4, hV4, hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        by simp only [B4, DAGBuilder.pushRw, ht3, toksOfForm, List.length_cons, List.length_append] at *; omega,
        by simp only [B4, DAGBuilder.pushRw, hfl3, hf2, hf1, toksOfForm, List.length_cons, List.length_append] at *; omega,
        by simp only [B4, DAGBuilder.pushRw, hr3, toksOfForm, List.length_cons, List.length_append, List.length_nil] at *; omega,
        fun i hi hge => by dsimp only [B4, DAGBuilder.pushRw]; rw [hnbv3 i hi (by rw [hf2, hf1]; exact hge)]; exact hd_le,
        ?_,
        ⟨hfDst3, by simp [B4, DAGBuilder.pushRw, hfd3],
          fun _ => by simp [B4, DAGBuilder.pushRw, hfd3, htg],
          fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
          ?_,
          fun _ h => by simp [isBallBody, List.getElem?_eq_getElem hs_lt, htg] at h,
          fun _ h => by simp [isBexBody, List.getElem?_eq_getElem hs_lt, htg] at h⟩,
        ⟨by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
          by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
          by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
          by simp [B4, DAGBuilder.pushRw]⟩,
        hsegOut4, ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩,
        by simp [toksOfForm, shiftParseSeg_map_tok, htok1, htok2]⟩
      · intro e he hge
        by_cases h1lt : e < B1.rws.length
        · rw [congrArg RwRec.depth (getElem_of_prefix ((hE2.rws.trans hE3.rws).trans hE4.rws) h1lt),
            hdep1 e h1lt hge]; exact hd_le
        · by_cases h2lt : e < B2.rws.length
          · rw [congrArg RwRec.depth (getElem_of_prefix (hE3.rws.trans hE4.rws) h2lt),
              hdep2 e h2lt (by omega)]; exact hd_le
          · have heq : e = B3.rws.length := by
              simp [B4, DAGBuilder.pushRw, hr3] at he h2lt ⊢; omega
            subst heq; simp [B4, DAGBuilder.pushRw, hd_le]
      · intro hd0 hltz
        simp only [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg, ha1_eq, ha2_eq,
          List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt] at hltz
        first
        | exact absurd hltz.1 (by decide)
        | (unfold isLtZeroPos
           have ht1_4 : t1 < B4.terms.length := by simp [B4, DAGBuilder.pushRw, ht3]; exact ht1_lt2
           have ht2_4 : t2 < B4.terms.length := by simp [B4, DAGBuilder.pushRw, ht3]; exact ht2_lt
           rw [show B4.forms[fDst]? = some B3.forms[fDst] from List.getElem?_eq_getElem hfDst3, hfd3]
           dsimp only
           rw [List.getElem?_eq_getElem ht1_4, List.getElem?_eq_getElem ht2_4]
           have heq1 : B4.terms[t1] = B1.terms[t1] := by
             simp only [B4, DAGBuilder.pushRw, ht3]; exact ht1_eq2
           have heq2 : B4.terms[t2] = B2.terms[t2] := by simp only [B4, DAGBuilder.pushRw, ht3]
           rw [heq1, heq2]
           have hb0 := ht1_b0 hp1_nlt hd0 hltz.2.1 hltz.2.2.1
           exact ⟨rfl, hb0.1, hb0.2, ht2_pos hp2_nlt hltz.2.2.2⟩))
  | d, .nrel (arity := 2) r v, B, j, rest, hPB, hV, ⟨htN, htNmb, htNpos⟩,
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hd_le : d ≤ P.forms.length := by
      have hfs := hPf _ hs_lt
      simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true,
        decide_eq_true_eq] at hfs; omega
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    cases r <;> (
      simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody
      simp only [TOK_NEQ, TOK_NLT, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp2_lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp2_lt] at hbody3; dsimp only at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, _⟩, htg⟩, ha1_eq⟩, ha2_eq⟩ := hbody3
      obtain ⟨hend1, hp1_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 0) hj1 hp1f hdrop1
      have hdrop2 : (P.parse.drop P.parse[j + 1].endPos).map ParseRec.tok = toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨_, hp2_nlt, _⟩ := parseSeg_term_prefix_sound (V := ℕ) hPt hPp (v 1) hp2_lt hp2f hdrop2
      rw [substWalkForm.eq_def]; dsimp only
      rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1]; dsimp only
      have hsp1 := substWalkTerm_spec hPt hPp (v 0) B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
        ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1
      rcases h1 : substWalkTerm P tN segN B (v 0) (j + 1) with ⟨B1, t1, rw1, seg1⟩
      rw [h1] at hsp1; dsimp only at hsp1 ⊢
      obtain ⟨hE1, hV1, hf1, hs1, hp1, hcost1, hrw1_len, hdep1,
        ⟨ht1_lt, ht1_mb, _, ht1_b0⟩, ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
        hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
      rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
      have htN1 : tN < B1.terms.length := lt_of_lt_of_le htN hE1.terms.length_le
      have hsp2 := substWalkTerm_spec hPt hPp (v 1) B1 P.parse[j + 1].endPos (hPB.trans hE1) hV1
        ⟨htN1, by rw [getElem_of_prefix hE1.terms htN]; exact htNmb,
          by rw [getElem_of_prefix hE1.terms htN]; exact htNpos⟩
        ⟨parseSegOk_prefix hE1.terms hE1.forms hsegN, hneN, hf0N, hndN, hendN, htoksN⟩
        hp2_lt hp2f hdrop2
      rcases h2 : substWalkTerm P tN segN B1 (v 1) P.parse[j + 1].endPos with ⟨B2, t2, rw2, seg2⟩
      rw [h2] at hsp2; dsimp only at hsp2 ⊢
      obtain ⟨hE2, hV2, hf2, hs2, hp2, hcost2, hrw2_len, hdep2,
        ⟨ht2_lt, ht2_mb, ht2_pos, _⟩, ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩,
        hseg2, ⟨hne2, hf02, hnd2, hend2'⟩, htok2⟩ := hsp2
      rw [List.getElem?_eq_getElem hne2, Option.map_some, Option.some.injEq] at hf02 hnd2 hend2'
      have ht1_lt2 : t1 < B2.terms.length := lt_of_lt_of_le ht1_lt hE2.terms.length_le
      have ht1_eq2 : B2.terms[t1] = B1.terms[t1] := getElem_of_prefix hE2.terms ht1_lt
      have hsp3 := B2.pushAtomPair_valid (tag := P.forms[P.parse[j].node].tag) hV2 (by omega)
        ht1_lt2 ht2_lt (by rw [ht1_eq2]; exact ht1_mb) ht2_mb
      rw [htg] at hsp3
      rcases h3 : B2.pushAtomPair _ t1 t2 d with ⟨B3, fDst⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
      obtain ⟨hE3, hV3, ht3, hr3, hs3, hp3, hfl3, hfDst_eq, hnbv3, ⟨hfDst3, hfd3⟩⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have htN3 : tN < B3.terms.length := lt_of_lt_of_le htN hE03.terms.length_le
      have hs3_lt : P.parse[j].node < B3.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE03.forms).length_le
      have hfs3_eq : B3.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
        getElem_of_prefix (hPB.forms.trans hE03.forms) hs_lt
      have hrw1_lt3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_lt3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [List.getElem?_eq_getElem htN3, List.getElem?_eq_getElem hs3_lt, List.getElem?_eq_getElem hfDst3,
          List.getElem?_append_left hrw1_lt3, List.getElem?_eq_getElem hrw1_lt3,
          List.getElem?_append_left hrw2_lt3, List.getElem?_eq_getElem hrw2_lt3]
        simp only [getElem_of_prefix hE03.terms htN, hfs3_eq, hfd3, htg, hs_bv, ha1_eq, ha2_eq,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt,
          htN3, htNmb, hs3_lt, hfDst3, hrw1_lt3, hrw2_lt3,
          hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst,
          decide_true, beq_self_eq_true, Bool.and_self]
        rfl
      have hV4 := B3.pushRw_valid hV3 hrw_ok
      set B4 := (B3.pushRw ⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩).1
      have hE4 : B3.Extends B4 := B3.pushRw_extends _
      have hseg1_4 : parseSegOk B4.terms B4.forms seg1 :=
        parseSegOk_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
          ((hE2.forms.trans hE3.forms).trans hE4.forms) hseg1
      have hseg2_4 : parseSegOk B4.terms B4.forms seg2 :=
        parseSegOk_prefix (hE3.terms.trans hE4.terms) (hE3.forms.trans hE4.forms) hseg2
      have hsegOut4 : parseSegOk B4.terms B4.forms
          (⟨P.parse[j].tok, 1 + seg1.length + seg2.length, fDst, 1⟩ ::
            (shiftParseSeg 1 seg1 ++ shiftParseSeg (1 + seg1.length) seg2)) := by
        rw [htok0]
        exact parseSegOk_cons_binary hseg1_4 hseg2_4
          (parseRecOk_cons_binary_form (by first | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            hfDst3 (by simp [B4, DAGBuilder.pushRw, hfd3]) (by simp [B4, DAGBuilder.pushRw, hfd3])
            (by simp [B4, DAGBuilder.pushRw, hfd3]) hne1 hf01 hnd1 hend1' hne2 hf02 hnd2 hend2')
      rw [htok0] at hsegOut4
      refine ⟨hE03.trans hE4, hV4, hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
        by simp only [B4, DAGBuilder.pushRw, ht3, toksOfForm, List.length_cons, List.length_append] at *; omega,
        by simp only [B4, DAGBuilder.pushRw, hfl3, hf2, hf1, toksOfForm, List.length_cons, List.length_append] at *; omega,
        by simp only [B4, DAGBuilder.pushRw, hr3, toksOfForm, List.length_cons, List.length_append, List.length_nil] at *; omega,
        fun i hi hge => by dsimp only [B4, DAGBuilder.pushRw]; rw [hnbv3 i hi (by rw [hf2, hf1]; exact hge)]; exact hd_le,
        ?_,
        ⟨hfDst3, by simp [B4, DAGBuilder.pushRw, hfd3],
          fun _ => by simp [B4, DAGBuilder.pushRw, hfd3, htg],
          ?_,
          fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
          fun _ h => by simp [isBallBody, List.getElem?_eq_getElem hs_lt, htg] at h,
          fun _ h => by simp [isBexBody, List.getElem?_eq_getElem hs_lt, htg] at h⟩,
        ⟨by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
          by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
          by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
          by simp [B4, DAGBuilder.pushRw]⟩,
        hsegOut4, ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩,
        by simp [toksOfForm, shiftParseSeg_map_tok, htok1, htok2]⟩
      · intro e he hge
        by_cases h1lt : e < B1.rws.length
        · rw [congrArg RwRec.depth (getElem_of_prefix ((hE2.rws.trans hE3.rws).trans hE4.rws) h1lt),
            hdep1 e h1lt hge]; exact hd_le
        · by_cases h2lt : e < B2.rws.length
          · rw [congrArg RwRec.depth (getElem_of_prefix (hE3.rws.trans hE4.rws) h2lt),
              hdep2 e h2lt (by omega)]; exact hd_le
          · have heq : e = B3.rws.length := by
              simp [B4, DAGBuilder.pushRw, hr3] at he h2lt ⊢; omega
            subst heq; simp [B4, DAGBuilder.pushRw, hd_le]
      · intro hd0 hltz
        simp only [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg, ha1_eq, ha2_eq,
          List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt] at hltz
        first
        | exact absurd hltz.1 (by decide)
        | (unfold isLtZeroPos
           have ht1_4 : t1 < B4.terms.length := by simp [B4, DAGBuilder.pushRw, ht3]; exact ht1_lt2
           have ht2_4 : t2 < B4.terms.length := by simp [B4, DAGBuilder.pushRw, ht3]; exact ht2_lt
           rw [show B4.forms[fDst]? = some B3.forms[fDst] from List.getElem?_eq_getElem hfDst3, hfd3]
           dsimp only
           rw [List.getElem?_eq_getElem ht1_4, List.getElem?_eq_getElem ht2_4]
           have heq1 : B4.terms[t1] = B1.terms[t1] := by
             simp only [B4, DAGBuilder.pushRw, ht3]; exact ht1_eq2
           have heq2 : B4.terms[t2] = B2.terms[t2] := by simp only [B4, DAGBuilder.pushRw, ht3]
           rw [heq1, heq2]
           have hb0 := ht1_b0 hp1_nlt hd0 hltz.2.1 hltz.2.2.1
           exact ⟨rfl, hb0.1, hb0.2, ht2_pos hp2_nlt hltz.2.2.2⟩))
  | d, φ₁ ⋏ φ₂, B, j, rest, hPB, hV, ⟨htN, htNmb, htNpos⟩,
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hfs := hPf _ hs_lt
    simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true, decide_eq_true_eq] at hfs
    have hd_le : d ≤ P.forms.length := by omega
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody
    simp only [TOK_AND, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
    obtain ⟨⟨hp1f, hp2_lt⟩, hbody3⟩ := hbody2
    rw [List.getElem?_eq_getElem hp2_lt] at hbody3; dsimp only at hbody3
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
    obtain ⟨⟨⟨⟨hp2f, _⟩, htg⟩, ha1_eq⟩, ha2_eq⟩ := hbody3
    obtain ⟨hend1, hp1_nlt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) hPt hPf hPp φ₁ hj1 hp1f hdrop1
    have hdrop2 : (P.parse.drop P.parse[j + 1].endPos).map ParseRec.tok = toksOfForm φ₂ ++ rest := by
      rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
    obtain ⟨_, hp2_nlt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) hPt hPf hPp φ₂ hp2_lt hp2f hdrop2
    simp only [htg, ha1_eq, ha2_eq, List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    rw [substWalkForm.eq_def]; dsimp only
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1]; dsimp only
    have hsp1 := substWalkForm_spec hPt hPf hPp φ₁ B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1 ⟨hp1_nlt, by omega⟩
    rcases h1 : substWalkForm P tN segN B φ₁ (j + 1) with ⟨B1, f1, rw1, seg1⟩
    rw [h1] at hsp1; dsimp only at hsp1 ⊢
    obtain ⟨hE1, hV1, hs1, hp1, hcost1, hfl1, hrw1_len, hnbv1, hdep1,
      ⟨hf1_lt, hf1_bv, hf1_rk, _, hf1_lt4, _, _⟩,
      ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
      hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
    rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
    have htN1 : tN < B1.terms.length := lt_of_lt_of_le htN hE1.terms.length_le
    have hsp2 := substWalkForm_spec hPt hPf hPp φ₂ B1 P.parse[j + 1].endPos (hPB.trans hE1) hV1
      ⟨htN1, by rw [getElem_of_prefix hE1.terms htN]; exact htNmb,
        by rw [getElem_of_prefix hE1.terms htN]; exact htNpos⟩
      ⟨parseSegOk_prefix hE1.terms hE1.forms hsegN, hneN, hf0N, hndN, hendN, htoksN⟩
      hp2_lt hp2f hdrop2 ⟨hp2_nlt, by omega⟩
    rcases h2 : substWalkForm P tN segN B1 φ₂ P.parse[j + 1].endPos with ⟨B2, f2, rw2, seg2⟩
    rw [h2] at hsp2; dsimp only at hsp2 ⊢
    obtain ⟨hE2, hV2, hs2, hp2, hcost2, hfl2, hrw2_len, hnbv2, hdep2,
      ⟨hf2_lt, hf2_bv, hf2_rk, _, _, _, _⟩,
      ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩,
      hseg2, ⟨hne2, hf02, hnd2, hend2'⟩, htok2⟩ := hsp2
    rw [List.getElem?_eq_getElem hne2, Option.map_some, Option.some.injEq] at hf02 hnd2 hend2'
    have hf1_lt2 : f1 < B2.forms.length := lt_of_lt_of_le hf1_lt hE2.forms.length_le
    have hf1_eq2 : B2.forms[f1] = B1.forms[f1] := getElem_of_prefix hE2.forms hf1_lt
    have hsp3 := B2.pushBinPair_valid hV2 false hf1_lt2 hf2_lt (by rw [hf1_eq2]; exact hf1_bv) hf2_bv
    rcases h3 : B2.pushBinPair false f1 f2 d with ⟨B3, fDst⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
    obtain ⟨hE3, hV3, ht3, hr3, hs3, hp3, hfl3, hfDst_eq, hnbv3, ⟨hfDst3, hfd3⟩⟩ := hsp3
    simp only [Bool.false_eq_true, ↓reduceIte] at hfd3
    have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
    have htN3 : tN < B3.terms.length := lt_of_lt_of_le htN hE03.terms.length_le
    have hs3_lt : P.parse[j].node < B3.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE03.forms).length_le
    have hfs3_eq : B3.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
      getElem_of_prefix (hPB.forms.trans hE03.forms) hs_lt
    have hrw1_lt3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
    have hrw2_lt3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
    have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
        (B3.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩]) B3.rws.length = true := by
      rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      rw [List.getElem?_eq_getElem htN3, List.getElem?_eq_getElem hs3_lt, List.getElem?_eq_getElem hfDst3,
        List.getElem?_append_left hrw1_lt3, List.getElem?_eq_getElem hrw1_lt3,
        List.getElem?_append_left hrw2_lt3, List.getElem?_eq_getElem hrw2_lt3]
      simp only [getElem_of_prefix hE03.terms htN, hfs3_eq, hfd3, htg, hs_bv, ha1_eq, ha2_eq,
        getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt,
        htN3, htNmb, hs3_lt, hfDst3, hrw1_lt3, hrw2_lt3,
        hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
        hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst,
        decide_true, beq_self_eq_true, Bool.and_self]
      rfl
    have hV4 := B3.pushRw_valid hV3 hrw_ok
    set B4 := (B3.pushRw ⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩).1
    have hE4 : B3.Extends B4 := B3.pushRw_extends _
    have hseg1_4 : parseSegOk B4.terms B4.forms seg1 :=
      parseSegOk_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
        ((hE2.forms.trans hE3.forms).trans hE4.forms) hseg1
    have hseg2_4 : parseSegOk B4.terms B4.forms seg2 :=
      parseSegOk_prefix (hE3.terms.trans hE4.terms) (hE3.forms.trans hE4.forms) hseg2
    have hsegOut4 : parseSegOk B4.terms B4.forms _ :=
      parseSegOk_cons_binary hseg1_4 hseg2_4
        (parseRecOk_cons_binary_form (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
          hfDst3 (by simp [B4, DAGBuilder.pushRw, hfd3]) (by simp [B4, DAGBuilder.pushRw, hfd3])
          (by simp [B4, DAGBuilder.pushRw, hfd3]) hne1 hf01 hnd1 hend1' hne2 hf02 hnd2 hend2')
    have h1rk := hf1_rk hp1_nlt
    have h2rk := hf2_rk hp2_nlt
    have hsr_eq : P.forms[P.parse[j].node].sr =
        max P.forms[P.parse[j + 1].node].sr P.forms[P.parse[P.parse[j + 1].endPos].node].sr :=
      hfs.2.2.1.2
    have hpr_eq : P.forms[P.parse[j].node].pr =
        max P.forms[P.parse[j + 1].node].pr P.forms[P.parse[P.parse[j + 1].endPos].node].pr :=
      hfs.2.2.2
    refine ⟨hE03.trans hE4, hV4, hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
      by simp only [B4, DAGBuilder.pushRw, ht3, toksOfForm, List.length_cons, List.length_append] at *; omega,
      by simp only [B4, DAGBuilder.pushRw, hfl3, toksOfForm, List.length_cons, List.length_append] at *; omega,
      by simp only [B4, DAGBuilder.pushRw, hr3, toksOfForm, List.length_cons, List.length_append, List.length_nil] at *; omega,
      ?_, ?_,
      ⟨hfDst3, by simp [B4, DAGBuilder.pushRw, hfd3],
        fun _ => by
          simp only [B4, DAGBuilder.pushRw, hfd3, htg, hf1_eq2]
          exact ⟨trivial,
            by rw [hsr_eq]; exact max_le (le_trans h1rk.2.1 (le_max_left _ _)) (le_trans h2rk.2.1 (le_max_right _ _)),
            by rw [hpr_eq]; exact max_le (le_trans h1rk.2.2 (le_max_left _ _)) (le_trans h2rk.2.2 (le_max_right _ _))⟩,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBallBody, List.getElem?_eq_getElem hs_lt, htg] at h,
        ?_⟩,
      ⟨by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
        by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
        by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
        by simp [B4, DAGBuilder.pushRw]⟩,
      hsegOut4, ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩,
      by simp [LogicalConnective.HomClass.map_and, toksOfForm, shiftParseSeg_map_tok, htok1, htok2]⟩
    · intro i hi hge
      by_cases h1lt : i < B1.forms.length
      · exact (congrArg FormRec.bv (getElem_of_prefix ((hE2.forms.trans hE3.forms).trans hE4.forms) h1lt)).le.trans
          (hnbv1 i h1lt hge)
      · by_cases h2lt : i < B2.forms.length
        · exact (congrArg FormRec.bv (getElem_of_prefix (hE3.forms.trans hE4.forms) h2lt)).le.trans
            (hnbv2 i h2lt (by omega))
        · rw [show B4.forms[i] = B3.forms[i] from rfl, hnbv3 i hi (by omega)]; exact hd_le
    · intro e he hge
      by_cases h1lt : e < B1.rws.length
      · exact (congrArg RwRec.depth (getElem_of_prefix ((hE2.rws.trans hE3.rws).trans hE4.rws) h1lt)).le.trans
          (hdep1 e h1lt hge)
      · by_cases h2lt : e < B2.rws.length
        · exact (congrArg RwRec.depth (getElem_of_prefix (hE3.rws.trans hE4.rws) h2lt)).le.trans
            (hdep2 e h2lt (by omega))
        · have heq : e = B3.rws.length := by
            simp [B4, DAGBuilder.pushRw, hr3] at he h2lt ⊢; omega
          subst heq; simp [B4, DAGBuilder.pushRw, hd_le]
    · intro hd0 hbex
      simp only [isBexBody, List.getElem?_eq_getElem hs_lt, htg, ha1_eq, ha2_eq,
        List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt,
        Bool.and_eq_true, beq_iff_eq] at hbex
      obtain ⟨_, ⟨⟨hfl_tg, hfr_sr⟩, hfr_pr⟩, hmatch⟩ := hbex
      have hltz4 : isLtZeroPos P.terms P.forms 4 P.parse[j + 1].node := by
        unfold isLtZeroPos
        rw [List.getElem?_eq_getElem hp1_nlt]
        refine ⟨hfl_tg, ?_⟩
        cases ht0 : P.terms[P.forms[P.parse[j + 1].node].a1]? <;>
          cases ht1 : P.terms[P.forms[P.parse[j + 1].node].a2]? <;>
          simp [ht0, ht1] at hmatch
        exact ⟨hmatch.1.1, hmatch.1.2, hmatch.2⟩
      have hltz4' := isLtZeroPos_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
        ((hE2.forms.trans hE3.forms).trans hE4.forms) (hf1_lt4 hd0 hltz4)
      have hf1_4 : f1 < B4.forms.length := lt_of_lt_of_le hf1_lt2 (hE3.forms.trans hE4.forms).length_le
      have hf2_4 : f2 < B4.forms.length := lt_of_lt_of_le hf2_lt (hE3.forms.trans hE4.forms).length_le
      unfold isLtZeroPos at hltz4'
      rw [List.getElem?_eq_getElem hf1_4] at hltz4'
      rw [isBexBody, show B4.forms[fDst]? = some B3.forms[fDst] from List.getElem?_eq_getElem hfDst3, hfd3]
      dsimp only
      rw [List.getElem?_eq_getElem hf1_4, List.getElem?_eq_getElem hf2_4]
      have hf2_eq4 : B4.forms[f2] = B2.forms[f2] := getElem_of_prefix (hE3.forms.trans hE4.forms) hf2_lt
      have hsr0 : B2.forms[f2].sr = 0 := Nat.eq_zero_of_le_zero (h2rk.2.1.trans (le_of_eq hfr_sr))
      have hpr0 : B2.forms[f2].pr = 0 := Nat.eq_zero_of_le_zero (h2rk.2.2.trans (le_of_eq hfr_pr))
      cases hu1 : B4.terms[B4.forms[f1].a1]? <;> cases hu2 : B4.terms[B4.forms[f1].a2]? <;>
        simp only [hu1, hu2] at hltz4'
      · exact False.elim hltz4'.2
      · exact False.elim hltz4'.2
      · exact False.elim hltz4'.2
      · simp [hu1, hu2, hltz4'.1, hltz4'.2.1, hltz4'.2.2.1, hltz4'.2.2.2, hf2_eq4, hsr0, hpr0]
  | d, φ₁ ⋎ φ₂, B, j, rest, hPB, hV, ⟨htN, htNmb, htNpos⟩,
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hfs := hPf _ hs_lt
    simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true, decide_eq_true_eq] at hfs
    have hd_le : d ≤ P.forms.length := by omega
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody
    simp only [TOK_OR, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
    obtain ⟨⟨hp1f, hp2_lt⟩, hbody3⟩ := hbody2
    rw [List.getElem?_eq_getElem hp2_lt] at hbody3; dsimp only at hbody3
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
    obtain ⟨⟨⟨⟨hp2f, _⟩, htg⟩, ha1_eq⟩, ha2_eq⟩ := hbody3
    obtain ⟨hend1, hp1_nlt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) hPt hPf hPp φ₁ hj1 hp1f hdrop1
    have hdrop2 : (P.parse.drop P.parse[j + 1].endPos).map ParseRec.tok = toksOfForm φ₂ ++ rest := by
      rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
    obtain ⟨_, hp2_nlt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) hPt hPf hPp φ₂ hp2_lt hp2f hdrop2
    simp only [htg, ha1_eq, ha2_eq, List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
    rw [substWalkForm.eq_def]; dsimp only
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj1]; dsimp only
    have hsp1 := substWalkForm_spec hPt hPf hPp φ₁ B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1 ⟨hp1_nlt, by omega⟩
    rcases h1 : substWalkForm P tN segN B φ₁ (j + 1) with ⟨B1, f1, rw1, seg1⟩
    rw [h1] at hsp1; dsimp only at hsp1 ⊢
    obtain ⟨hE1, hV1, hs1, hp1, hcost1, hfl1, hrw1_len, hnbv1, hdep1,
      ⟨hf1_lt, hf1_bv, hf1_rk, hf1_lt5, _, _, _⟩,
      ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
      hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
    rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
    have htN1 : tN < B1.terms.length := lt_of_lt_of_le htN hE1.terms.length_le
    have hsp2 := substWalkForm_spec hPt hPf hPp φ₂ B1 P.parse[j + 1].endPos (hPB.trans hE1) hV1
      ⟨htN1, by rw [getElem_of_prefix hE1.terms htN]; exact htNmb,
        by rw [getElem_of_prefix hE1.terms htN]; exact htNpos⟩
      ⟨parseSegOk_prefix hE1.terms hE1.forms hsegN, hneN, hf0N, hndN, hendN, htoksN⟩
      hp2_lt hp2f hdrop2 ⟨hp2_nlt, by omega⟩
    rcases h2 : substWalkForm P tN segN B1 φ₂ P.parse[j + 1].endPos with ⟨B2, f2, rw2, seg2⟩
    rw [h2] at hsp2; dsimp only at hsp2 ⊢
    obtain ⟨hE2, hV2, hs2, hp2, hcost2, hfl2, hrw2_len, hnbv2, hdep2,
      ⟨hf2_lt, hf2_bv, hf2_rk, _, _, _, _⟩,
      ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩,
      hseg2, ⟨hne2, hf02, hnd2, hend2'⟩, htok2⟩ := hsp2
    rw [List.getElem?_eq_getElem hne2, Option.map_some, Option.some.injEq] at hf02 hnd2 hend2'
    have hf1_lt2 : f1 < B2.forms.length := lt_of_lt_of_le hf1_lt hE2.forms.length_le
    have hf1_eq2 : B2.forms[f1] = B1.forms[f1] := getElem_of_prefix hE2.forms hf1_lt
    have hsp3 := B2.pushBinPair_valid hV2 true hf1_lt2 hf2_lt (by rw [hf1_eq2]; exact hf1_bv) hf2_bv
    rcases h3 : B2.pushBinPair true f1 f2 d with ⟨B3, fDst⟩; rw [h3] at hsp3; dsimp only at hsp3 ⊢
    obtain ⟨hE3, hV3, ht3, hr3, hs3, hp3, hfl3, hfDst_eq, hnbv3, ⟨hfDst3, hfd3⟩⟩ := hsp3
    simp only [↓reduceIte] at hfd3
    have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
    have htN3 : tN < B3.terms.length := lt_of_lt_of_le htN hE03.terms.length_le
    have hs3_lt : P.parse[j].node < B3.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE03.forms).length_le
    have hfs3_eq : B3.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
      getElem_of_prefix (hPB.forms.trans hE03.forms) hs_lt
    have hrw1_lt3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
    have hrw2_lt3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
    have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
        (B3.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩]) B3.rws.length = true := by
      rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      rw [List.getElem?_eq_getElem htN3, List.getElem?_eq_getElem hs3_lt, List.getElem?_eq_getElem hfDst3,
        List.getElem?_append_left hrw1_lt3, List.getElem?_eq_getElem hrw1_lt3,
        List.getElem?_append_left hrw2_lt3, List.getElem?_eq_getElem hrw2_lt3]
      simp only [getElem_of_prefix hE03.terms htN, hfs3_eq, hfd3, htg, hs_bv, ha1_eq, ha2_eq,
        getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt,
        htN3, htNmb, hs3_lt, hfDst3, hrw1_lt3, hrw2_lt3,
        hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
        hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst,
        decide_true, beq_self_eq_true, Bool.and_self]
      rfl
    have hV4 := B3.pushRw_valid hV3 hrw_ok
    set B4 := (B3.pushRw ⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, rw2⟩).1
    have hE4 : B3.Extends B4 := B3.pushRw_extends _
    have hseg1_4 : parseSegOk B4.terms B4.forms seg1 :=
      parseSegOk_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
        ((hE2.forms.trans hE3.forms).trans hE4.forms) hseg1
    have hseg2_4 : parseSegOk B4.terms B4.forms seg2 :=
      parseSegOk_prefix (hE3.terms.trans hE4.terms) (hE3.forms.trans hE4.forms) hseg2
    have hsegOut4 : parseSegOk B4.terms B4.forms _ :=
      parseSegOk_cons_binary hseg1_4 hseg2_4
        (parseRecOk_cons_binary_form (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))))
          hfDst3 (by simp [B4, DAGBuilder.pushRw, hfd3]) (by simp [B4, DAGBuilder.pushRw, hfd3])
          (by simp [B4, DAGBuilder.pushRw, hfd3]) hne1 hf01 hnd1 hend1' hne2 hf02 hnd2 hend2')
    have h1rk := hf1_rk hp1_nlt
    have h2rk := hf2_rk hp2_nlt
    have hsr_eq : P.forms[P.parse[j].node].sr =
        max P.forms[P.parse[j + 1].node].sr P.forms[P.parse[P.parse[j + 1].endPos].node].sr :=
      hfs.2.2.1.2
    have hpr_eq : P.forms[P.parse[j].node].pr =
        max P.forms[P.parse[j + 1].node].pr P.forms[P.parse[P.parse[j + 1].endPos].node].pr :=
      hfs.2.2.2
    refine ⟨hE03.trans hE4, hV4, hs3.trans (hs2.trans hs1), hp3.trans (hp2.trans hp1),
      by simp only [B4, DAGBuilder.pushRw, ht3, toksOfForm, List.length_cons, List.length_append] at *; omega,
      by simp only [B4, DAGBuilder.pushRw, hfl3, toksOfForm, List.length_cons, List.length_append] at *; omega,
      by simp only [B4, DAGBuilder.pushRw, hr3, toksOfForm, List.length_cons, List.length_append, List.length_nil] at *; omega,
      ?_, ?_,
      ⟨hfDst3, by simp [B4, DAGBuilder.pushRw, hfd3],
        fun _ => by
          simp only [B4, DAGBuilder.pushRw, hfd3, htg, hf1_eq2]
          exact ⟨trivial,
            by rw [hsr_eq]; exact max_le (le_trans h1rk.2.1 (le_max_left _ _)) (le_trans h2rk.2.1 (le_max_right _ _)),
            by rw [hpr_eq]; exact max_le (le_trans h1rk.2.2 (le_max_left _ _)) (le_trans h2rk.2.2 (le_max_right _ _))⟩,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        ?_,
        fun _ h => by simp [isBexBody, List.getElem?_eq_getElem hs_lt, htg] at h⟩,
      ⟨by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
        by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
        by simp [B4, DAGBuilder.pushRw], by simp [B4, DAGBuilder.pushRw],
        by simp [B4, DAGBuilder.pushRw]⟩,
      hsegOut4, ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩,
      by simp [LogicalConnective.HomClass.map_or, toksOfForm, shiftParseSeg_map_tok, htok1, htok2]⟩
    · intro i hi hge
      by_cases h1lt : i < B1.forms.length
      · exact (congrArg FormRec.bv (getElem_of_prefix ((hE2.forms.trans hE3.forms).trans hE4.forms) h1lt)).le.trans
          (hnbv1 i h1lt hge)
      · by_cases h2lt : i < B2.forms.length
        · exact (congrArg FormRec.bv (getElem_of_prefix (hE3.forms.trans hE4.forms) h2lt)).le.trans
            (hnbv2 i h2lt (by omega))
        · rw [show B4.forms[i] = B3.forms[i] from rfl, hnbv3 i hi (by omega)]; exact hd_le
    · intro e he hge
      by_cases h1lt : e < B1.rws.length
      · exact (congrArg RwRec.depth (getElem_of_prefix ((hE2.rws.trans hE3.rws).trans hE4.rws) h1lt)).le.trans
          (hdep1 e h1lt hge)
      · by_cases h2lt : e < B2.rws.length
        · exact (congrArg RwRec.depth (getElem_of_prefix (hE3.rws.trans hE4.rws) h2lt)).le.trans
            (hdep2 e h2lt (by omega))
        · have heq : e = B3.rws.length := by
            simp [B4, DAGBuilder.pushRw, hr3] at he h2lt ⊢; omega
          subst heq; simp [B4, DAGBuilder.pushRw, hd_le]
    · intro hd0 hball
      simp only [isBallBody, List.getElem?_eq_getElem hs_lt, htg, ha1_eq, ha2_eq,
        List.getElem?_eq_getElem hp1_nlt, List.getElem?_eq_getElem hp2_nlt,
        Bool.and_eq_true, beq_iff_eq] at hball
      obtain ⟨_, ⟨⟨hfl_tg, hfr_sr⟩, hfr_pr⟩, hmatch⟩ := hball
      have hltz5 : isLtZeroPos P.terms P.forms 5 P.parse[j + 1].node := by
        unfold isLtZeroPos
        rw [List.getElem?_eq_getElem hp1_nlt]
        refine ⟨hfl_tg, ?_⟩
        cases ht0 : P.terms[P.forms[P.parse[j + 1].node].a1]? <;>
          cases ht1 : P.terms[P.forms[P.parse[j + 1].node].a2]? <;>
          simp [ht0, ht1] at hmatch
        exact ⟨hmatch.1.1, hmatch.1.2, hmatch.2⟩
      have hltz5' := isLtZeroPos_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
        ((hE2.forms.trans hE3.forms).trans hE4.forms) (hf1_lt5 hd0 hltz5)
      have hf1_4 : f1 < B4.forms.length := lt_of_lt_of_le hf1_lt2 (hE3.forms.trans hE4.forms).length_le
      have hf2_4 : f2 < B4.forms.length := lt_of_lt_of_le hf2_lt (hE3.forms.trans hE4.forms).length_le
      unfold isLtZeroPos at hltz5'
      rw [List.getElem?_eq_getElem hf1_4] at hltz5'
      rw [isBallBody, show B4.forms[fDst]? = some B3.forms[fDst] from List.getElem?_eq_getElem hfDst3, hfd3]
      dsimp only
      rw [List.getElem?_eq_getElem hf1_4, List.getElem?_eq_getElem hf2_4]
      have hf2_eq4 : B4.forms[f2] = B2.forms[f2] := getElem_of_prefix (hE3.forms.trans hE4.forms) hf2_lt
      have hsr0 : B2.forms[f2].sr = 0 := Nat.eq_zero_of_le_zero (h2rk.2.1.trans (le_of_eq hfr_sr))
      have hpr0 : B2.forms[f2].pr = 0 := Nat.eq_zero_of_le_zero (h2rk.2.2.trans (le_of_eq hfr_pr))
      cases hu1 : B4.terms[B4.forms[f1].a1]? <;> cases hu2 : B4.terms[B4.forms[f1].a2]? <;>
        simp only [hu1, hu2] at hltz5'
      · exact False.elim hltz5'.2
      · exact False.elim hltz5'.2
      · exact False.elim hltz5'.2
      · simp [hu1, hu2, hltz5'.1, hltz5'.2.1, hltz5'.2.2.1, hltz5'.2.2.2, hf2_eq4, hsr0, hpr0]
  | d, ∀¹ φ₁, B, j, rest, hPB, hV, ⟨htN, htNmb, htNpos⟩,
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hfs := hPf _ hs_lt
    simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true, decide_eq_true_eq] at hfs
    have hd_le : d ≤ P.forms.length := by omega
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody
    simp only [TOK_ALL, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
    obtain ⟨⟨⟨hp1f, _⟩, htg⟩, ha1_eq⟩ := hbody2
    obtain ⟨_, hp1_nlt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) hPt hPf hPp φ₁ hj1 hp1f hdrop1
    simp only [htg, ha1_eq, List.getElem?_eq_getElem hp1_nlt, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hfs
    rw [substWalkForm.eq_def]; dsimp only
    rw [List.getElem?_eq_getElem hj]; dsimp only
    have hsp1 := substWalkForm_spec hPt hPf hPp φ₁ B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1 ⟨hp1_nlt, by omega⟩
    rcases h1 : substWalkForm P tN segN B φ₁ (j + 1) with ⟨B1, fb, rw1, seg1⟩
    rw [h1] at hsp1; dsimp only at hsp1 ⊢
    obtain ⟨hE1, hV1, hs1, hp1, hcost1, hfl1, hrw1_len, hnbv1, hdep1,
      ⟨hfb_lt, hfb_bv, hfb_rk, _, _, hfb_ball, _⟩,
      ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
      hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
    rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
    have hbrk := hfb_rk hp1_nlt
    have hsr_pr_le :
        (if isBallBody B1.terms B1.forms fb then 0 else max 1 B1.forms[fb].pr + 1) ≤
          P.forms[P.parse[j].node].sr ∧
        (if isBallBody B1.terms B1.forms fb then 0 else max 1 B1.forms[fb].pr) ≤
          P.forms[P.parse[j].node].pr := by
      have hsrc_rk := hfs.2.2.2
      cases hbP : isBallBody P.terms P.forms P.parse[j + 1].node with
      | true =>
        have hb1 := hfb_ball (Nat.zero_lt_succ d) hbP
        rw [hb1]; simp
      | false =>
        rw [hbP] at hsrc_rk
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsrc_rk
        cases hb1 : isBallBody B1.terms B1.forms fb with
        | true => simp
        | false => simp; omega
    have hsp2 := B1.pushQuantPair_valid hV1 false hfb_lt hfb_bv (fun hr => by
      simp only [Bool.not_false, ↓reduceIte]
      have hP_rk := hV.rankOk hr _ (hPB.forms.subset (List.getElem_mem hs_lt))
      exact ⟨le_trans hsr_pr_le.1 hP_rk.1, le_trans hsr_pr_le.2 hP_rk.2⟩)
    rcases h2 : B1.pushQuantPair false fb d with ⟨B2, fDst⟩; rw [h2] at hsp2; dsimp only at hsp2 ⊢
    obtain ⟨hE2, hV2, ht2, hr2, hs2, hp2, hfl2, hfDst_eq, hnbv2,
      ⟨hfDst2, hfd_tg, hfd_a1, hfd_a2, hfd_bv, hfd_sr, hfd_pr⟩⟩ := hsp2
    simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hfd_tg hfd_sr hfd_pr
    have hE02 : B.Extends B2 := hE1.trans hE2
    have htN2 : tN < B2.terms.length := lt_of_lt_of_le htN hE02.terms.length_le
    have hs2_lt : P.parse[j].node < B2.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE02.forms).length_le
    have hfs2_eq : B2.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
      getElem_of_prefix (hPB.forms.trans hE02.forms) hs_lt
    have hrw1_lt2 : rw1 < B2.rws.length := lt_of_lt_of_le hrw1_lt hE2.rws.length_le
    have hrw_ok : rwRecOkRelaxed B2.terms B2.forms
        (B2.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, 0⟩]) B2.rws.length = true := by
      rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      rw [List.getElem?_eq_getElem htN2, List.getElem?_eq_getElem hs2_lt, List.getElem?_eq_getElem hfDst2,
        List.getElem?_append_left hrw1_lt2, List.getElem?_eq_getElem hrw1_lt2]
      simp only [getElem_of_prefix hE02.terms htN, hfs2_eq, htg, hs_bv, ha1_eq,
        getElem_of_prefix hE2.rws hrw1_lt, hfd_tg, hfd_a1, hfd_bv,
        htN2, htNmb, hs2_lt, hfDst2, hrw1_lt2,
        hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
        decide_true, beq_self_eq_true, Bool.and_self]
      rfl
    have hV3 := B2.pushRw_valid hV2 hrw_ok
    set B3 := (B2.pushRw ⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, 0⟩).1
    have hE3 : B2.Extends B3 := B2.pushRw_extends _
    have hseg1_3 : parseSegOk B3.terms B3.forms seg1 :=
      parseSegOk_prefix (hE2.terms.trans hE3.terms) (hE2.forms.trans hE3.forms) hseg1
    have hsegOut3 : parseSegOk B3.terms B3.forms _ :=
      parseSegOk_cons_unary hseg1_3
        (parseRecOk_cons_quant_form (Or.inl ⟨rfl, rfl⟩) hfDst2 hfd_tg hfd_a1 hne1 hf01 hnd1 hend1')
    refine ⟨hE02.trans hE3, hV3, hs2.trans hs1, hp2.trans hp1,
      by simp only [B3, DAGBuilder.pushRw, ht2, toksOfForm, List.length_cons] at *; omega,
      by simp only [B3, DAGBuilder.pushRw, hfl2, toksOfForm, List.length_cons] at *; omega,
      by simp only [B3, DAGBuilder.pushRw, hr2, toksOfForm, List.length_cons, List.length_append, List.length_nil] at *; omega,
      ?_, ?_,
      ⟨hfDst2, hfd_bv,
        fun _ => ⟨by simp [B3, DAGBuilder.pushRw, hfd_tg, htg],
          by simp [B3, DAGBuilder.pushRw, hfd_sr, hsr_pr_le.1],
          by simp [B3, DAGBuilder.pushRw, hfd_pr, hsr_pr_le.2]⟩,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBallBody, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBexBody, List.getElem?_eq_getElem hs_lt, htg] at h⟩,
      ⟨by simp [B3, DAGBuilder.pushRw], by simp [B3, DAGBuilder.pushRw],
        by simp [B3, DAGBuilder.pushRw], by simp [B3, DAGBuilder.pushRw],
        by simp [B3, DAGBuilder.pushRw], by simp [B3, DAGBuilder.pushRw],
        by simp [B3, DAGBuilder.pushRw]⟩,
      hsegOut3, ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩,
      by simp [Rewriting.app_all, substAtDepth, toksOfForm, shiftParseSeg_map_tok, htok1]⟩
    · intro i hi hge
      by_cases h1lt : i < B1.forms.length
      · exact (congrArg FormRec.bv (getElem_of_prefix (hE2.forms.trans hE3.forms) h1lt)).le.trans
          (hnbv1 i h1lt hge)
      · rw [show B3.forms[i] = B2.forms[i] from rfl, hnbv2 i hi (by omega)]; exact hd_le
    · intro e he hge
      by_cases h1lt : e < B1.rws.length
      · exact (congrArg RwRec.depth (getElem_of_prefix (hE2.rws.trans hE3.rws) h1lt)).le.trans
          (hdep1 e h1lt hge)
      · have heq : e = B2.rws.length := by
          simp [B3, DAGBuilder.pushRw, hr2] at he h1lt ⊢; omega
        subst heq; simp [B3, DAGBuilder.pushRw, hd_le]
  | d, ∃¹ φ₁, B, j, rest, hPB, hV, ⟨htN, htNmb, htNpos⟩,
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩, hj, his1, hdrop, ⟨hs_lt, hs_bv⟩ => by
    have hfs := hPf _ hs_lt
    simp only [formStructOk, List.getElem?_eq_getElem hs_lt, Bool.and_eq_true, decide_eq_true_eq] at hfs
    have hd_le : d ≤ P.forms.length := by omega
    have hok := hPp j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, _, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hs_lt] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody
    simp only [TOK_EXS, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2; dsimp only at hbody2
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
    obtain ⟨⟨⟨hp1f, _⟩, htg⟩, ha1_eq⟩ := hbody2
    obtain ⟨_, hp1_nlt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) hPt hPf hPp φ₁ hj1 hp1f hdrop1
    simp only [htg, ha1_eq, List.getElem?_eq_getElem hp1_nlt, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hfs
    rw [substWalkForm.eq_def]; dsimp only
    rw [List.getElem?_eq_getElem hj]; dsimp only
    have hsp1 := substWalkForm_spec hPt hPf hPp φ₁ B (j + 1) hPB hV ⟨htN, htNmb, htNpos⟩
      ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩ hj1 hp1f hdrop1 ⟨hp1_nlt, by omega⟩
    rcases h1 : substWalkForm P tN segN B φ₁ (j + 1) with ⟨B1, fb, rw1, seg1⟩
    rw [h1] at hsp1; dsimp only at hsp1 ⊢
    obtain ⟨hE1, hV1, hs1, hp1, hcost1, hfl1, hrw1_len, hnbv1, hdep1,
      ⟨hfb_lt, hfb_bv, hfb_rk, _, _, _, hfb_bex⟩,
      ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩,
      hseg1, ⟨hne1, hf01, hnd1, hend1'⟩, htok1⟩ := hsp1
    rw [List.getElem?_eq_getElem hne1, Option.map_some, Option.some.injEq] at hf01 hnd1 hend1'
    have hbrk := hfb_rk hp1_nlt
    have hsr_pr_le :
        (if isBexBody B1.terms B1.forms fb then 0 else max 1 B1.forms[fb].sr) ≤
          P.forms[P.parse[j].node].sr ∧
        (if isBexBody B1.terms B1.forms fb then 0 else max 1 B1.forms[fb].sr + 1) ≤
          P.forms[P.parse[j].node].pr := by
      have hsrc_rk := hfs.2.2.2
      cases hbP : isBexBody P.terms P.forms P.parse[j + 1].node with
      | true =>
        have hb1 := hfb_bex (Nat.zero_lt_succ d) hbP
        rw [hb1]; simp
      | false =>
        rw [hbP] at hsrc_rk
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsrc_rk
        cases hb1 : isBexBody B1.terms B1.forms fb with
        | true => simp
        | false => simp; omega
    have hsp2 := B1.pushQuantPair_valid hV1 true hfb_lt hfb_bv (fun hr => by
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hP_rk := hV.rankOk hr _ (hPB.forms.subset (List.getElem_mem hs_lt))
      exact ⟨le_trans hsr_pr_le.1 hP_rk.1, le_trans hsr_pr_le.2 hP_rk.2⟩)
    rcases h2 : B1.pushQuantPair true fb d with ⟨B2, fDst⟩; rw [h2] at hsp2; dsimp only at hsp2 ⊢
    obtain ⟨hE2, hV2, ht2, hr2, hs2, hp2, hfl2, hfDst_eq, hnbv2,
      ⟨hfDst2, hfd_tg, hfd_a1, hfd_a2, hfd_bv, hfd_sr, hfd_pr⟩⟩ := hsp2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfd_tg hfd_sr hfd_pr
    have hE02 : B.Extends B2 := hE1.trans hE2
    have htN2 : tN < B2.terms.length := lt_of_lt_of_le htN hE02.terms.length_le
    have hs2_lt : P.parse[j].node < B2.forms.length := lt_of_lt_of_le hs_lt (hPB.forms.trans hE02.forms).length_le
    have hfs2_eq : B2.forms[P.parse[j].node] = P.forms[P.parse[j].node] :=
      getElem_of_prefix (hPB.forms.trans hE02.forms) hs_lt
    have hrw1_lt2 : rw1 < B2.rws.length := lt_of_lt_of_le hrw1_lt hE2.rws.length_le
    have hrw_ok : rwRecOkRelaxed B2.terms B2.forms
        (B2.rws ++ [⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, 0⟩]) B2.rws.length = true := by
      rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      rw [List.getElem?_eq_getElem htN2, List.getElem?_eq_getElem hs2_lt, List.getElem?_eq_getElem hfDst2,
        List.getElem?_append_left hrw1_lt2, List.getElem?_eq_getElem hrw1_lt2]
      simp only [getElem_of_prefix hE02.terms htN, hfs2_eq, htg, hs_bv, ha1_eq,
        getElem_of_prefix hE2.rws hrw1_lt, hfd_tg, hfd_a1, hfd_bv,
        htN2, htNmb, hs2_lt, hfDst2, hrw1_lt2,
        hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
        decide_true, beq_self_eq_true, Bool.and_self]
      rfl
    have hV3 := B2.pushRw_valid hV2 hrw_ok
    set B3 := (B2.pushRw ⟨1, 0, tN, d, P.parse[j].node, fDst, rw1, 0⟩).1
    have hE3 : B2.Extends B3 := B2.pushRw_extends _
    have hseg1_3 : parseSegOk B3.terms B3.forms seg1 :=
      parseSegOk_prefix (hE2.terms.trans hE3.terms) (hE2.forms.trans hE3.forms) hseg1
    have hsegOut3 : parseSegOk B3.terms B3.forms _ :=
      parseSegOk_cons_unary hseg1_3
        (parseRecOk_cons_quant_form (Or.inr ⟨rfl, rfl⟩) hfDst2 hfd_tg hfd_a1 hne1 hf01 hnd1 hend1')
    refine ⟨hE02.trans hE3, hV3, hs2.trans hs1, hp2.trans hp1,
      by simp only [B3, DAGBuilder.pushRw, ht2, toksOfForm, List.length_cons] at *; omega,
      by simp only [B3, DAGBuilder.pushRw, hfl2, toksOfForm, List.length_cons] at *; omega,
      by simp only [B3, DAGBuilder.pushRw, hr2, toksOfForm, List.length_cons, List.length_append, List.length_nil] at *; omega,
      ?_, ?_,
      ⟨hfDst2, hfd_bv,
        fun _ => ⟨by simp [B3, DAGBuilder.pushRw, hfd_tg, htg],
          by simp [B3, DAGBuilder.pushRw, hfd_sr, hsr_pr_le.1],
          by simp [B3, DAGBuilder.pushRw, hfd_pr, hsr_pr_le.2]⟩,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isLtZeroPos, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBallBody, List.getElem?_eq_getElem hs_lt, htg] at h,
        fun _ h => by simp [isBexBody, List.getElem?_eq_getElem hs_lt, htg] at h⟩,
      ⟨by simp [B3, DAGBuilder.pushRw], by simp [B3, DAGBuilder.pushRw],
        by simp [B3, DAGBuilder.pushRw], by simp [B3, DAGBuilder.pushRw],
        by simp [B3, DAGBuilder.pushRw], by simp [B3, DAGBuilder.pushRw],
        by simp [B3, DAGBuilder.pushRw]⟩,
      hsegOut3, ⟨by simp, rfl, rfl, by simp [shiftParseSeg_length]; omega⟩,
      by simp [Rewriting.app_exs, substAtDepth, toksOfForm, shiftParseSeg_map_tok, htok1]⟩
    · intro i hi hge
      by_cases h1lt : i < B1.forms.length
      · exact (congrArg FormRec.bv (getElem_of_prefix (hE2.forms.trans hE3.forms) h1lt)).le.trans
          (hnbv1 i h1lt hge)
      · rw [show B3.forms[i] = B2.forms[i] from rfl, hnbv2 i hi (by omega)]; exact hd_le
    · intro e he hge
      by_cases h1lt : e < B1.rws.length
      · exact (congrArg RwRec.depth (getElem_of_prefix (hE2.rws.trans hE3.rws) h1lt)).le.trans
          (hdep1 e h1lt hge)
      · have heq : e = B2.rws.length := by
          simp [B3, DAGBuilder.pushRw, hr2] at he h1lt ⊢; omega
        subst heq; simp [B3, DAGBuilder.pushRw, hd_le]

/-- Explicit constant for `O(log₂ n)` universal instantiation in `PADAGProof`. -/
def C_inst : ℕ := 12

/-- Sharp additive universal instantiation bound (zero cross-terms under multi-arity iteration). -/
theorem checkDAGCore_all_elim_bnum_sharp {restrict : Bool} {P : PADAGProof}
    {φ : ArithmeticSemisentence 1} (hP : checkDAGCore restrict P (∀¹ φ) = true) (n : ℕ) :
    ∃ P' : PADAGProof,
      dagProofLen P' ≤ dagProofLen P + 4 * (toksOfForm φ).length +
        sentTokLen (Semiformula.subst φ ![bnum n]) + 4 * Nat.log2 n + 5 ∧
      checkDAGCore restrict P' (Semiformula.subst φ ![bnum n]) = true := by
  have hP' := hP
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hP'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_pos, hc_lt⟩, hPt⟩, hPf⟩, hPn⟩, hPr⟩, hPrw⟩, hPp⟩, hPst⟩, hlast⟩ := hP'
  have hs_last : P.steps.length - 1 < P.steps.length := by omega
  simp only [List.getElem?_eq_getElem hs_last, List.getElem?_eq_getElem hc_lt,
    Bool.or_eq_true] at hlast
  rcases hlast with hbot | hnorm
  · refine ⟨P, by omega, ?_⟩
    simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_pos, hc_lt⟩, hPt⟩, hPf⟩, hPn⟩, hPr⟩, hPrw⟩, hPp⟩, hPst⟩, ?_⟩
    simp only [List.getElem?_eq_getElem hs_last, List.getElem?_eq_getElem hc_lt, Bool.or_eq_true]
    exact Or.inl hbot
  simp only [Bool.and_eq_true, beq_iff_eq] at hnorm
  obtain ⟨⟨hpf, hpnode⟩, hpseg⟩ := hnorm
  have hpok_c := hPp P.conclP hc_lt
  rw [parseRecOk_some (List.getElem?_eq_getElem hc_lt), hpf] at hpok_c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpok_c
  obtain ⟨⟨hp_lt, _⟩, hp_nlt, hpb⟩ := hpok_c
  have hdrop_all : (P.parse.drop P.conclP).map ParseRec.tok =
      (TOK_ALL :: toksOfForm φ) ++ (P.parse.drop P.parse[P.conclP].endPos).map ParseRec.tok := by
    have hsp : P.parse.drop P.conclP =
        (P.parse.drop P.conclP).take (P.parse[P.conclP].endPos - P.conclP) ++
        P.parse.drop P.parse[P.conclP].endPos := by
      conv_lhs => rw [← List.take_append_drop (P.parse[P.conclP].endPos - P.conclP) (P.parse.drop P.conclP)]
      rw [List.drop_drop, show P.conclP + (P.parse[P.conclP].endPos - P.conclP) =
        P.parse[P.conclP].endPos by omega]
    rw [hsp, List.map_append]
    simp only [parseSegTokens, List.getElem?_eq_getElem hc_lt] at hpseg
    rw [hpseg]; rfl
  rw [List.drop_eq_getElem_cons hc_lt, List.map_cons] at hdrop_all
  obtain ⟨htok_all, hdrop_body⟩ := List.cons.inj hdrop_all
  rw [List.getElem?_eq_getElem hp_nlt, htok_all] at hpb
  simp only [TOK_ALL, Bool.and_eq_true, decide_eq_true_eq] at hpb
  obtain ⟨hc1_lt, hpb2⟩ := hpb
  rw [List.getElem?_eq_getElem hc1_lt] at hpb2; dsimp only at hpb2
  simp only [Bool.and_eq_true, beq_iff_eq] at hpb2
  obtain ⟨⟨⟨hc1_f, _⟩, hall_tg⟩, hall_a1⟩ := hpb2
  obtain ⟨_, hbody_lt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) hPt hPf hPp φ hc1_lt hc1_f hdrop_body
  have hst_last := hPst (P.steps.length - 1) hs_last
  simp only [stepRecOk, List.getElem?_eq_getElem hs_last, ← hpnode, List.getElem?_eq_getElem hp_nlt,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst_last
  have hall_bv0 : P.forms[P.parse[P.conclP].node].bv = 0 := hst_last.2.1.1
  have hfs_all := hPf _ hp_nlt
  simp only [formStructOk, List.getElem?_eq_getElem hp_nlt, hall_tg, hall_a1,
    List.getElem?_eq_getElem hbody_lt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs_all
  have hbody_bv1 : P.forms[P.parse[P.conclP + 1].node].bv = 1 := by omega
  have hall_neg_lt : P.forms[P.parse[P.conclP].node].neg < P.forms.length := hfs_all.1.2
  have hnok_all := hPn _ hp_nlt
  simp only [formNegOk, List.getElem?_eq_getElem hp_nlt, List.getElem?_eq_getElem hall_neg_lt,
    Bool.and_eq_true, beq_iff_eq] at hnok_all
  obtain ⟨⟨⟨⟨hnok_neg, hnok_bv⟩, _⟩, _⟩, _⟩ := hnok_all
  obtain ⟨hV0, hbv0, hdep0⟩ := DAGBuilder.ofProof_valid hP
  set B0 := DAGBuilder.ofProof P
  have hsp1 := DAGBuilder.pushBnum_spec (restrict := restrict) n B0 hV0
  rcases h1 : B0.pushBnum n with ⟨B1, tN, segN⟩; rw [h1] at hsp1; dsimp only at hsp1
  obtain ⟨hE1, hV1, hf1, hr1, hs1, hp1, hcost1, ⟨htN, htNmb, htNpos⟩,
    hsegN, ⟨hneN, hf0N, hndN, hendN⟩, htoksN⟩ := hsp1
  have hsp2 := substWalkForm_spec hPt hPf hPp φ B1 (P.conclP + 1) hE1 hV1
    ⟨htN, htNmb, htNpos⟩ ⟨hsegN, hneN, hf0N, hndN, hendN, htoksN⟩
    hc1_lt hc1_f hdrop_body ⟨hbody_lt, hbody_bv1⟩
  rcases h2 : substWalkForm P tN segN B1 φ (P.conclP + 1) with ⟨B2, fDst, rwIdx, segOut⟩
  rw [h2] at hsp2; dsimp only at hsp2
  obtain ⟨hE2, hV2, hs2, hp2, hcost2, hfl2, hrw2, hnbv2, hdep2,
    ⟨hfDst2, hfDst_bv, _, _, _, _, _⟩,
    ⟨hrw2_lt, hrw2_if, hrw2_k, _, hrw2_d, hrw2_s, hrw2_dst⟩,
    hsegOut, ⟨hneO, hf0O, hndO, hendO⟩, htokO⟩ := hsp2
  rw [List.getElem?_eq_getElem hneO, Option.map_some, Option.some.injEq] at hf0O hndO hendO
  have hE02 : B0.Extends B2 := hE1.trans hE2
  have hall_neg2 : P.forms[P.parse[P.conclP].node].neg < B2.forms.length :=
    lt_of_lt_of_le hall_neg_lt hE02.forms.length_le
  have hall_neg_bv2 : B2.forms[P.forms[P.parse[P.conclP].node].neg].bv = 0 := by
    rw [getElem_of_prefix hE02.forms hall_neg_lt]
    change P.forms[P.forms[P.parse[P.conclP].node].neg].bv = 0
    omega
  have hsp3 := B2.pushBinPair_valid hV2 true hall_neg2 hfDst2 hall_neg_bv2 hfDst_bv
  rcases h3 : B2.pushBinPair true P.forms[P.parse[P.conclP].node].neg fDst 0 with ⟨B3, fImp⟩
  rw [h3] at hsp3; dsimp only at hsp3
  obtain ⟨hE3, hV3, ht3, hr3, hs3, hp3, hfl3, hfImp_eq, hnbv3, ⟨hfImp3, hfd3⟩⟩ := hsp3
  simp only [↓reduceIte] at hfd3
  have hE03 : B0.Extends B3 := hE02.trans hE3
  have hall3 : P.parse[P.conclP].node < B3.forms.length := lt_of_lt_of_le hp_nlt hE03.forms.length_le
  have hall_neg3 : P.forms[P.parse[P.conclP].node].neg < B3.forms.length :=
    lt_of_lt_of_le hall_neg_lt hE03.forms.length_le
  have hu3 : unwrapImp B3.forms fImp = some (P.parse[P.conclP].node, fDst) := by
    rw [unwrapImp, List.getElem?_eq_getElem hfImp3, hfd3]
    dsimp only
    rw [List.getElem?_eq_getElem hall_neg3, getElem_of_prefix hE03.forms hall_neg_lt]
    change some (P.forms[P.forms[P.parse[P.conclP].node].neg].neg, fDst) = _
    rw [hnok_neg]
  have hrw3_lt : rwIdx < B3.rws.length := by rw [hr3]; exact hrw2_lt
  have hst4_ok : stepRecOk restrict ((B3.pushStep ⟨fImp, 4, rwIdx, 0, 0, 0⟩).1.toProof 0) B3.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    rw [List.getElem?_eq_getElem hfImp3, hfd3, hu3, List.getElem?_eq_getElem hrw3_lt]
    dsimp only
    rw [List.getElem?_eq_getElem hall3, getElem_of_prefix hE03.forms hp_nlt]
    simp [B0, DAGBuilder.ofProof, hfImp3, hrw2_lt, hall_tg, hr3, hrw2_if, hrw2_k, hrw2_d, hrw2_s,
      hrw2_dst, hall_a1]
  have hV4 := B3.pushStep_valid hV3 hst4_ok
  set B4 := (B3.pushStep ⟨fImp, 4, rwIdx, 0, 0, 0⟩).1
  set sAllElim := B3.steps.length
  have hE4 : B3.Extends B4 := B3.pushStep_extends _
  have hsAllElim4 : sAllElim < B4.steps.length := by simp [B4, sAllElim, DAGBuilder.pushStep]
  have hsLast4 : P.steps.length - 1 < B4.steps.length := by
    simp only [B4, DAGBuilder.pushStep, List.length_append, List.length_singleton, hs3, hs2, hs1]
    change P.steps.length - 1 < P.steps.length + 1; omega
  have hfDst4 : fDst < B4.forms.length := lt_of_lt_of_le hfDst2 (hE3.forms.trans hE4.forms).length_le
  have hst5_ok : stepRecOk restrict
      ((B4.pushStep ⟨fDst, 9, sAllElim, P.steps.length - 1, 0, 0⟩).1.toProof 0) B4.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    rw [List.getElem?_eq_getElem hfDst4,
      List.getElem?_append_left hsAllElim4, List.getElem?_eq_getElem hsAllElim4,
      List.getElem?_append_left hsLast4, List.getElem?_eq_getElem hsLast4]
    have hs4_eq1 : B4.steps[sAllElim] = ⟨fImp, 4, rwIdx, 0, 0, 0⟩ := by
      simp [B4, sAllElim, DAGBuilder.pushStep]
    have hs4_eq2 : B4.steps[P.steps.length - 1] = P.steps[P.steps.length - 1] :=
      getElem_of_prefix (hE03.steps.trans hE4.steps) hs_last
    rw [hs4_eq1, hs4_eq2]
    have hfDst4_bv : B4.forms[fDst].bv = 0 := by
      rw [getElem_of_prefix (hE3.forms.trans hE4.forms) hfDst2]; exact hfDst_bv
    have hu4 : unwrapImp B4.forms fImp = some (P.parse[P.conclP].node, fDst) := hu3
    simp [hfDst4, hfDst4_bv, hsAllElim4, hsLast4, hu4, hpnode]
  have hV5 := B4.pushStep_valid hV4 hst5_ok
  set B5 := (B4.pushStep ⟨fDst, 9, sAllElim, P.steps.length - 1, 0, 0⟩).1
  have hE5 : B4.Extends B5 := B4.pushStep_extends _
  have hsegOut5 : parseSegOk B5.terms B5.forms segOut :=
    parseSegOk_prefix ((hE3.terms.trans hE4.terms).trans hE5.terms)
      ((hE3.forms.trans hE4.forms).trans hE5.forms) hsegOut
  have hV6 := B5.appendParse_valid hV5 hsegOut5
  set B6 := (B5.appendParse segOut).1
  set conclP' := B5.parse.length
  have hE06 : B0.Extends B6 := ((hE03.trans hE4).trans hE5).trans (B5.appendParse_extends segOut)
  have hconcl_lt : conclP' < B6.parse.length := by
    simp only [B6, conclP', DAGBuilder.appendParse, List.length_append, shiftParseSeg_length]; omega
  have hsteps6 : 0 < B6.steps.length := by
    simp only [B6, B5, B4, DAGBuilder.appendParse, DAGBuilder.pushStep, List.length_append,
      List.length_singleton]; omega
  have hbv6 : ∀ f ∈ B6.forms, f.bv ≤ B6.forms.length := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    by_cases h0 : i < P.forms.length
    · rw [getElem_of_prefix hE06.forms h0]
      exact le_trans (hbv0 _ (List.getElem_mem h0)) hE06.forms.length_le
    · by_cases h2lt : i < B2.forms.length
      · rw [getElem_of_prefix (((hE3.forms.trans hE4.forms).trans hE5.forms).trans
          (B5.appendParse_extends segOut).forms) h2lt]
        exact le_trans (hnbv2 i h2lt (by rw [hf1]; exact Nat.le_of_not_lt h0)) hE06.forms.length_le
      · rw [show B6.forms[i] = B3.forms[i] from rfl, hnbv3 i hi (by omega)]
        exact Nat.zero_le _
  have hdep6 : ∀ r ∈ B6.rws, r.depth ≤ B6.forms.length := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hr
    by_cases h0 : e < P.rws.length
    · rw [getElem_of_prefix hE06.rws h0]
      exact le_trans (hdep0 _ (List.getElem_mem h0)) hE06.forms.length_le
    · have he2 : e < B2.rws.length := by
        simp only [B6, B5, B4, DAGBuilder.appendParse, DAGBuilder.pushStep, hr3] at he; exact he
      have hrw_eq : B6.rws[e] = B2.rws[e] := by
        simp only [B6, B5, B4, DAGBuilder.appendParse, DAGBuilder.pushStep, hr3]
      rw [hrw_eq]
      exact le_trans (hdep2 e he2 (by rw [hr1]; exact Nat.le_of_not_lt h0)) hE06.forms.length_le
  have hgetP : B6.parse[conclP'] = { segOut[0] with endPos := segOut[0].endPos + B5.parse.length } := by
    have hopt : B6.parse[conclP']? =
        some { segOut[0] with endPos := segOut[0].endPos + B5.parse.length } := by
      simp only [B6, conclP', DAGBuilder.appendParse]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, shiftParseSeg_getElem?,
        List.getElem?_eq_getElem hneO, Option.map_some]
    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hconcl_lt]; exact hopt)
  have hlast6 : B6.steps[B6.steps.length - 1].form = fDst := by
    have hlt6 : B6.steps.length - 1 < B6.steps.length := by omega
    have hopt : B6.steps[B6.steps.length - 1]? = some ⟨fDst, 9, sAllElim, P.steps.length - 1, 0, 0⟩ := by
      have hlen : B6.steps.length - 1 = B4.steps.length := by
        simp [B6, B5, DAGBuilder.appendParse, DAGBuilder.pushStep]
      rw [hlen]
      simp only [B6, B5, DAGBuilder.appendParse, DAGBuilder.pushStep,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    have hst_eq : B6.steps[B6.steps.length - 1] = ⟨fDst, 9, sAllElim, P.steps.length - 1, 0, 0⟩ :=
      Option.some.inj ((List.getElem?_eq_getElem hlt6).symm.trans hopt)
    rw [hst_eq]
  have hmatch : B6.parse[conclP'].isForm = 1 ∧
      B6.parse[conclP'].node = B6.steps[B6.steps.length - 1].form ∧
      parseSegTokens B6.parse conclP' = toksOfForm (Semiformula.subst φ ![bnum n]) := by
    refine ⟨by rw [hgetP]; exact hf0O, by rw [hgetP, hlast6]; exact hndO, ?_⟩
    simp only [B6, conclP', DAGBuilder.appendParse]
    rw [parseSegTokens_append_shiftSeg B5.parse segOut hneO hendO]
    exact htokO
  have hchk := B6.toProof_checkDAGCore hV6 hsteps6 hconcl_lt hbv6 hdep6 hmatch
  refine ⟨B6.toProof conclP', ?_, hchk⟩
  have hseg_len : segOut.length = sentTokLen (Semiformula.subst φ ![bnum n]) := by
    have h := congrArg List.length htokO
    simp only [List.length_map] at h
    exact h
  simp only [dagProofLen, DAGBuilder.toProof, B6, B5, B4, DAGBuilder.appendParse,
    DAGBuilder.pushStep, ht3, hr3, hfl3, hs3, hs2, hs1, hp3, hp2, hp1,
    List.length_append, List.length_singleton, shiftParseSeg_length, hseg_len]
  have hB0_t : B0.terms = P.terms := rfl
  have hB0_f : B0.forms = P.forms := rfl
  have hB0_r : B0.rws = P.rws := rfl
  have hB0_s : B0.steps.length = P.steps.length := rfl
  have hB0_p : B0.parse.length = P.parse.length := rfl
  rw [hB0_t] at hcost1
  rw [hB0_f] at hf1
  rw [hB0_r] at hr1
  have hf1_len : B1.forms.length = P.forms.length := congrArg List.length hf1
  have hr1_len : B1.rws.length = P.rws.length := congrArg List.length hr1
  rw [hB0_s, hB0_p]
  omega

/-- Universal instantiation with explicit `O(sentTokLen (∀¹ φ) * log₂ n)` proof-length overhead. -/
theorem checkDAGCore_all_elim_bnum {restrict : Bool} {P : PADAGProof}
    {φ : ArithmeticSemisentence 1} (hP : checkDAGCore restrict P (∀¹ φ) = true) (n : ℕ) :
    ∃ P' : PADAGProof,
      dagProofLen P' ≤ dagProofLen P + C_inst * (sentTokLen (∀¹ φ) + 1) * (Nat.log2 n + 1) ∧
      checkDAGCore restrict P' (Semiformula.subst φ ![bnum n]) = true := by
  obtain ⟨P', hlen, hchk⟩ := checkDAGCore_all_elim_bnum_sharp hP n
  refine ⟨P', ?_, hchk⟩
  have hsub := sentTokLen_subst_bnum1 φ n
  have hall : sentTokLen (∀¹ φ) = (toksOfForm φ).length + 1 := by
    simp [sentTokLen, toksOfForm]
  have hmul : (toksOfForm φ).length * (6 * Nat.log2 n + 1) =
      6 * (toksOfForm φ).length * Nat.log2 n + (toksOfForm φ).length := by ring
  have hrhs : C_inst * (sentTokLen (∀¹ φ) + 1) * (Nat.log2 n + 1) =
      12 * (toksOfForm φ).length * Nat.log2 n + 12 * (toksOfForm φ).length +
        24 * Nat.log2 n + 24 := by
    rw [hall, C_inst]; ring
  nlinarith

theorem proofSearchPA_all_elim_bnum {L : ℕ} {φ : ArithmeticSemisentence 1}
    (h : proofSearchPA L (∀¹ φ) = true) (n : ℕ) :
    proofSearchPA (L + C_inst * (sentTokLen (∀¹ φ) + 1) * (Nat.log2 n + 1))
      (Semiformula.subst φ ![bnum n]) = true := by
  obtain ⟨P, hlen, hchk⟩ := (proofSearchPA_iff_exists L (∀¹ φ)).mp h
  obtain ⟨P', hlen', hchk'⟩ := checkDAGCore_all_elim_bnum hchk n
  exact (proofSearchPA_iff_exists _ _).mpr ⟨P', by omega, hchk'⟩

theorem proofSearchISigma1_all_elim_bnum {L : ℕ} {φ : ArithmeticSemisentence 1}
    (h : proofSearchISigma1 L (∀¹ φ) = true) (n : ℕ) :
    proofSearchISigma1 (L + C_inst * (sentTokLen (∀¹ φ) + 1) * (Nat.log2 n + 1))
      (Semiformula.subst φ ![bnum n]) = true := by
  obtain ⟨P, hlen, hchk⟩ := (proofSearchISigma1_iff_exists L (∀¹ φ)).mp h
  obtain ⟨P', hlen', hchk'⟩ := checkDAGCore_all_elim_bnum hchk n
  exact (proofSearchISigma1_iff_exists _ _).mpr ⟨P', by omega, hchk'⟩

/-! ### 5. Cut-Free `LK` Translation, Full Completeness, and Multi-Arity Instantiation -/

/-! #### 5A. Unified Canonical Rewrite Builder (`kind ∈ {0, 1, 2, 3}`) -/

lemma DAGBuilder.bvBound0_of_new_bv_le_succ {B₁ B₂ : DAGBuilder} {bv : ℕ}
    (hExt : B₁.Extends B₂) (hB : B₁.bvBound 0) (hbv : bv ≤ B₁.forms.length + 1)
    (hnew : ∀ i (hi : i < B₂.forms.length), B₁.forms.length ≤ i → B₂.forms[i].bv = bv) :
    B₂.bvBound 0 := by
  intro i hi
  by_cases hlt : i < B₁.forms.length
  · rw [getElem_of_prefix hExt.forms hlt]
    exact le_trans (hB i hlt) (by have := hExt.forms.length_le; omega)
  · rw [hnew i hi (by omega)]; omega

/-- Lift a `bv = 0` term (with free variables only) to arity `d`. -/
def liftClosedTerm (d : ℕ) (t0 : Semiterm ℒₒᵣ ℕ 0) : Semiterm ℒₒᵣ ℕ d :=
  Rew.castLE (Nat.zero_le d) t0

lemma bShift_liftClosedTerm (d : ℕ) (t0 : Semiterm ℒₒᵣ ℕ 0) :
    Rew.bShift (liftClosedTerm d t0) = liftClosedTerm (d + 1) t0 := by
  simp only [liftClosedTerm, ← Rew.comp_app]
  congr 1
  ext x
  · exact Fin.elim0 x
  · simp [Rew.comp_app]

lemma decodeTerm_minBv_zero_eq {terms : List TermRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true) :
    ∀ (tIdx : ℕ) (ht : tIdx < terms.length), terms[tIdx].minBv = 0 →
      ∀ (d : ℕ), decodeTerm terms d tIdx = liftClosedTerm d (decodeTerm terms 0 tIdx) := by
  intro tIdx
  induction tIdx using Nat.strongRecOn with
  | ind tIdx ih =>
    intro ht hmb d
    have hok := htok tIdx ht
    rw [termRecOk, List.getElem?_eq_getElem ht] at hok
    rw [decodeTerm_some (List.getElem?_eq_getElem ht), decodeTerm_some (List.getElem?_eq_getElem ht)]
    rcases htg : terms[tIdx].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at hok ⊢
    · simp [liftClosedTerm, Rew.func, Matrix.empty_eq]
    · simp [liftClosedTerm, Rew.func, Matrix.empty_eq]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; omega
    · simp [liftClosedTerm]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨ha1, ha2⟩, hbody⟩ := hok
      have h1lt : terms[tIdx].a1 < terms.length := lt_trans ha1 ht
      have h2lt : terms[tIdx].a2 < terms.length := lt_trans ha2 ht
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have hmb1 : terms[terms[tIdx].a1].minBv = 0 := by omega
      have hmb2 : terms[terms[tIdx].a2].minBv = 0 := by omega
      simp only [ha1, ha2, ↓reduceDIte, liftClosedTerm, Rew.func]
      congr 1; funext i; fin_cases i
      · exact ih _ ha1 h1lt hmb1 d
      · exact ih _ ha2 h2lt hmb2 d
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨ha1, ha2⟩, hbody⟩ := hok
      have h1lt : terms[tIdx].a1 < terms.length := lt_trans ha1 ht
      have h2lt : terms[tIdx].a2 < terms.length := lt_trans ha2 ht
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have hmb1 : terms[terms[tIdx].a1].minBv = 0 := by omega
      have hmb2 : terms[terms[tIdx].a2].minBv = 0 := by omega
      simp only [ha1, ha2, ↓reduceDIte, liftClosedTerm, Rew.func]
      congr 1; funext i; fin_cases i
      · exact ih _ ha1 h1lt hmb1 d
      · exact ih _ ha2 h2lt hmb2 d
    · simp at hok

def rewSubst0 (t0 : Semiterm ℒₒᵣ ℕ 0) : (d : ℕ) → SyntacticRew ℒₒᵣ (1 + d) (0 + d)
  | 0 => Rew.subst ![t0]
  | d + 1 => (rewSubst0 t0 d).q

def rewSubstSucc : (d : ℕ) → SyntacticRew ℒₒᵣ (1 + d) (1 + d)
  | 0 => Rew.subst ![Semiterm.func Language.ORing.Func.add ![#0, Semiterm.func Language.ORing.Func.one ![]]]
  | d + 1 => (rewSubstSucc d).q

def rewFix : (d : ℕ) → SyntacticRew ℒₒᵣ (0 + d) (1 + d)
  | 0 => Rew.fix
  | d + 1 => (rewFix d).q

def rewBShift0 : (d : ℕ) → SyntacticRew ℒₒᵣ (0 + d) (1 + d)
  | 0 => Rew.bShift
  | d + 1 => (rewBShift0 d).q

lemma rewSubst0_bvar (t0 : Semiterm ℒₒᵣ ℕ 0) :
    ∀ (d : ℕ) (x : Fin (1 + d)),
      rewSubst0 t0 d #x =
        if h : x.val < d then #⟨x.val, by omega⟩ else liftClosedTerm (0 + d) t0
  | 0, x => by
    fin_cases x
    simp [rewSubst0, liftClosedTerm]
  | d + 1, x => by
    cases x using Fin.cases with
    | zero => simp [rewSubst0]
    | succ y =>
      simp only [rewSubst0, Rew.q_bvar_succ, rewSubst0_bvar t0 d y, Fin.val_succ]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · exact bShift_liftClosedTerm (0 + d) t0

lemma rewSubst0_fvar (t0 : Semiterm ℒₒᵣ ℕ 0) :
    ∀ (d y : ℕ), rewSubst0 t0 d &y = &y
  | 0, y => by simp [rewSubst0]
  | d + 1, y => by simp [rewSubst0, Rew.q_fvar, rewSubst0_fvar t0 d y]

lemma rewSubstSucc_bvar :
    ∀ (d : ℕ) (x : Fin (1 + d)),
      rewSubstSucc d #x =
        if x.val = d then
          Semiterm.func Language.ORing.Func.add
            ![#⟨d, by omega⟩, Semiterm.func Language.ORing.Func.one ![]]
        else #x
  | 0, x => by
    fin_cases x
    simp [rewSubstSucc]
  | d + 1, x => by
    cases x using Fin.cases with
    | zero => simp [rewSubstSucc]
    | succ y =>
      simp only [rewSubstSucc, Rew.q_bvar_succ, rewSubstSucc_bvar d y, Fin.val_succ]
      split_ifs with h1 h2
      · simp only [Rew.func]
        congr 1; funext i; fin_cases i
        · simp
        · simp [Rew.func, Matrix.empty_eq]
      · omega
      · omega
      · simp

lemma rewSubstSucc_fvar : ∀ (d y : ℕ), rewSubstSucc d &y = &y
  | 0, y => by simp [rewSubstSucc]
  | d + 1, y => by simp [rewSubstSucc, Rew.q_fvar, rewSubstSucc_fvar d y]

lemma rewFix_bvar :
    ∀ (d : ℕ) (x : Fin (0 + d)), rewFix d #x = #⟨x.val, by omega⟩
  | 0, x => Fin.elim0 x
  | d + 1, x => by
    cases x using Fin.cases with
    | zero => simp [rewFix]
    | succ y => simp [rewFix, Rew.q_bvar_succ, rewFix_bvar d y]

lemma rewFix_fvar :
    ∀ (d y : ℕ), rewFix d &y =
      if y = 0 then #⟨d, by omega⟩ else &(y - 1)
  | 0, y => by
    cases y with
    | zero => simp [rewFix]
    | succ y => simp [rewFix]
  | d + 1, y => by
    simp only [rewFix, Rew.q_fvar, rewFix_fvar d y]
    split_ifs <;> simp

lemma rewBShift0_bvar :
    ∀ (d : ℕ) (x : Fin (0 + d)), rewBShift0 d #x = #⟨x.val, by omega⟩
  | 0, x => Fin.elim0 x
  | d + 1, x => by
    cases x using Fin.cases with
    | zero => simp [rewBShift0]
    | succ y => simp [rewBShift0, Rew.q_bvar_succ, rewBShift0_bvar d y]

lemma rewBShift0_fvar : ∀ (d y : ℕ), rewBShift0 d &y = &y
  | 0, y => by simp [rewBShift0]
  | d + 1, y => by simp [rewBShift0, Rew.q_fvar, rewBShift0_fvar d y]

def rwBvSrc (kind d : ℕ) : ℕ :=
  (if kind < 2 then 1 else 0) + d

def rwBvDst (kind d : ℕ) : ℕ :=
  (if kind == 0 then 0 else 1) + d

def rwSem (t0 : Semiterm ℒₒᵣ ℕ 0) :
    (kind d : ℕ) → SyntacticRew ℒₒᵣ (rwBvSrc kind d) (rwBvDst kind d)
  | 0, d => rewSubst0 t0 d
  | 1, d => rewSubstSucc d
  | 2, d => rewFix d
  | _ + 3, d => rewBShift0 d

lemma rwSem_q_eq (t0 : Semiterm ℒₒᵣ ℕ 0) (kind d : ℕ) :
    (rwSem t0 kind d).q = rwSem t0 kind (d + 1) := by
  rcases kind with _ | _ | _ | k <;> rfl

@[simp] lemma rwBvSrc_zero (d : ℕ) : rwBvSrc 0 d = 1 + d := rfl
@[simp] lemma rwBvSrc_one (d : ℕ) : rwBvSrc 1 d = 1 + d := rfl
@[simp] lemma rwBvSrc_two (d : ℕ) : rwBvSrc 2 d = 0 + d := rfl
@[simp] lemma rwBvSrc_three (d : ℕ) : rwBvSrc 3 d = 0 + d := rfl
@[simp] lemma rwBvDst_zero (d : ℕ) : rwBvDst 0 d = 0 + d := rfl
@[simp] lemma rwBvDst_one (d : ℕ) : rwBvDst 1 d = 1 + d := rfl
@[simp] lemma rwBvDst_two (d : ℕ) : rwBvDst 2 d = 1 + d := rfl
@[simp] lemma rwBvDst_three (d : ℕ) : rwBvDst 3 d = 1 + d := rfl

lemma DAGBuilder.bvBound_of_forms_eq {B B' : DAGBuilder} {k : ℕ}
    (hf : B'.forms = B.forms)
    (hbv : ∀ i (hi : i < B.forms.length), B.forms[i].bv ≤ B.forms.length + k) :
    ∀ i (hi : i < B'.forms.length), B'.forms[i].bv ≤ B'.forms.length + k := by
  intro i hi
  have hi0 : i < B.forms.length := hf ▸ hi
  have hget : B'.forms[i] = B.forms[i] := by
    have hq : B'.forms[i]? = B.forms[i]? := by rw [hf]
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi0] at hq
    exact Option.some.inj hq
  rw [hget, hf]; exact hbv i hi0

lemma htIdx_extends {B B1 : DAGBuilder} {kind tIdx : ℕ} (hE : B.Extends B1)
    (htIdx : if kind == 0 then ∃ ht : tIdx < B.terms.length, B.terms[tIdx].minBv = 0 else tIdx = 0) :
    if kind == 0 then ∃ ht : tIdx < B1.terms.length, B1.terms[tIdx].minBv = 0 else tIdx = 0 := by
  split_ifs at htIdx ⊢
  · exact ⟨lt_of_lt_of_le htIdx.1 hE.terms.length_le,
      by rw [getElem_of_prefix hE.terms htIdx.1]; exact htIdx.2⟩
  · exact htIdx

lemma rwKindOk_true {terms : List TermRec} {kind tIdx : ℕ} :
    (if kind == 0 then ∃ ht : tIdx < terms.length, terms[tIdx].minBv = 0 else tIdx = 0) →
    (match kind with
     | 0 => decide (tIdx < terms.length) &&
         match terms[tIdx]? with | some tt => tt.minBv == 0 | none => false
     | _ => tIdx == 0) = true := by
  intro htIdx
  cases kind with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte] at htIdx
    obtain ⟨ht, hmb0⟩ := htIdx
    rw [List.getElem?_eq_getElem ht]
    simp [ht, hmb0]
  | succ k =>
    have hne : (k + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero k)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at htIdx
    simp [htIdx]

lemma rwBvMatch_true {kind d : ℕ} {fs fd : FormRec} :
    fs.bv = rwBvSrc kind d → fd.bv = rwBvDst kind d →
    (match kind with
     | 0 => fs.bv == d + 1 && fd.bv == d
     | 1 => fs.bv == d + 1 && fd.bv == d + 1
     | _ => fs.bv == d && fd.bv == d + 1) = true := by
  intro h1 h2
  cases kind with
  | zero =>
    rw [rwBvSrc_zero] at h1; rw [rwBvDst_zero] at h2
    simp only [Bool.and_eq_true, beq_iff_eq]; omega
  | succ k =>
    cases k with
    | zero =>
      rw [rwBvSrc_one] at h1; rw [rwBvDst_one] at h2
      simp only [Bool.and_eq_true, beq_iff_eq]; omega
    | succ k =>
      have hlt2 : ¬(k + 2 < 2) := by omega
      have hne0 : (k + 2 == 0) = false := beq_false_of_ne (by omega)
      simp only [rwBvSrc, rwBvDst, hlt2, hne0, Bool.false_eq_true, ↓reduceIte] at h1 h2
      change (fs.bv == d && fd.bv == d + 1) = true
      simp only [Bool.and_eq_true, beq_iff_eq]; omega

lemma bpRank_all_le {ξ : Type*} {n : ℕ} (φ : ArithmeticSemiformula ξ (n + 1)) :
    bpRank (∀¹ φ) ≤ max 2 (bpRank φ + 1) := by
  simp only [bpRank, sigRank, piRank, bpRanks]
  split_ifs <;> omega

lemma multiset_coe_cons_eq_add {α : Type*} (a : α) (L : List α) :
    ((a :: L : List α) : Multiset α) = (L : Multiset α) + ⦃a⦄ := by
  rw [add_comm]
  exact (Multiset.singleton_add a (L : Multiset α)).symm

lemma multiset_coe_cons₂_eq_add {α : Type*} (a b : α) (L : List α) :
    ((a :: b :: L : List α) : Multiset α) = (L : Multiset α) + ⦃a, b⦄ := by
  rw [multiset_coe_cons_eq_add, multiset_coe_cons_eq_add, add_assoc]
  congr 1
  rw [add_comm]

lemma le_foldr_max {α : Type*} (f : α → ℕ) :
    ∀ (xs : List α) {x : α}, x ∈ xs → f x ≤ xs.foldr (fun a m => max (f a) m) 0
  | [], _, h => by cases h
  | a :: xs, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max f xs hx) (le_max_right _ _)

/-- Canonical term rewrite builder handling all four `RwRec` kinds (`0, 1, 2, 3`). -/
lemma DAGBuilder.exists_addRwTerm {restrict : Bool} {kind tIdx d : ℕ}
    (hk : kind < 4) :
    ∀ (src : ℕ) (B : DAGBuilder),
      B.WellFormed restrict →
      d ≤ B.forms.length →
      (if kind == 0 then ∃ ht : tIdx < B.terms.length, B.terms[tIdx].minBv = 0 else tIdx = 0) →
      (hsrc : src < B.terms.length) →
      B.terms[src].minBv ≤ rwBvSrc kind d →
      ∃ B' dst rwIdx,
        B.Extends B' ∧ B'.WellFormed restrict ∧ B'.forms = B.forms ∧
        (∃ hd : dst < B'.terms.length,
          B'.terms[dst].minBv ≤ rwBvDst kind d ∧
          decodeTerm B'.terms (rwBvDst kind d) dst =
            rwSem (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![])
              kind d (decodeTerm B.terms (rwBvSrc kind d) src)) ∧
        (∃ hrw : rwIdx < B'.rws.length,
          B'.rws[rwIdx].isForm = 0 ∧ B'.rws[rwIdx].kind = kind ∧
          B'.rws[rwIdx].tIdx = tIdx ∧ B'.rws[rwIdx].depth = d ∧
          B'.rws[rwIdx].src = src ∧ B'.rws[rwIdx].dst = dst) := by
  intro src
  induction src using Nat.strongRecOn with
  | ind src ih =>
    intro B hWF hd htIdx hsrc hmb
    have htok := hWF.valid.termOk src hsrc
    rw [termRecOk, List.getElem?_eq_getElem hsrc] at htok
    have hpushRw_wf : ∀ (B1 : DAGBuilder) (hWF1 : B1.WellFormed restrict) (hf1 : B1.forms = B.forms)
        (r : RwRec),
        r.depth = d →
        rwRecOkRelaxed B1.terms B1.forms (B1.rws ++ [r]) B1.rws.length = true →
        (B1.pushRw r).1.WellFormed restrict := by
      intro B1 hWF1 hf1 r hrdep hok
      have hV' := B1.pushRw_valid hWF1.valid hok
      refine ⟨hV', ⟨hWF1.canon.termCanon, hWF1.canon.formCanon⟩, hWF1.bv0, ?_⟩
      intro e he
      simp only [DAGBuilder.pushRw, List.length_append, List.length_singleton] at he
      by_cases hlt : e < B1.rws.length
      · have hget : (B1.pushRw r).1.rws[e] = B1.rws[e] := getElem_of_prefix (B1.pushRw_extends r).rws hlt
        rw [hget]; exact hWF1.depth e hlt
      · have heq : e = B1.rws.length := by omega
        subst heq; simp [DAGBuilder.pushRw, hrdep, hf1, hd]
    -- Split on `B.terms[src].tag`
    rcases htg : B.terms[src].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok
    · -- tag 0: `0`
      have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, kind, tIdx, d, src, src, 0, 0⟩]) B.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true htIdx, List.getElem?_eq_getElem hsrc]
        dsimp only; rw [htg]
        simp [hk, hsrc]
      refine ⟨(B.pushRw ⟨0, kind, tIdx, d, src, src, 0, 0⟩).1, src, B.rws.length,
        B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
        ⟨hsrc, by simp only [Bool.and_eq_true, beq_iff_eq] at htok; dsimp only [DAGBuilder.pushRw]; omega, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeTerm_some (List.getElem?_eq_getElem hsrc), decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]
      simp [Rew.func, Matrix.empty_eq]
    · -- tag 1: `1`
      have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, kind, tIdx, d, src, src, 0, 0⟩]) B.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true htIdx, List.getElem?_eq_getElem hsrc]
        dsimp only; rw [htg]
        simp [hk, hsrc]
      refine ⟨(B.pushRw ⟨0, kind, tIdx, d, src, src, 0, 0⟩).1, src, B.rws.length,
        B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
        ⟨hsrc, by simp only [Bool.and_eq_true, beq_iff_eq] at htok; dsimp only [DAGBuilder.pushRw]; omega, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeTerm_some (List.getElem?_eq_getElem hsrc), decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]
      simp [Rew.func, Matrix.empty_eq]
    · -- tag 2: `#a1`
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      have hmb_eq : B.terms[src].minBv = B.terms[src].a1 + 1 := htok.1.2
      have ha1_lt_src : B.terms[src].a1 < rwBvSrc kind d := by omega
      have hdec_src : decodeTerm B.terms (rwBvSrc kind d) src = #⟨B.terms[src].a1, ha1_lt_src⟩ := by
        rw [decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]; simp [ha1_lt_src]
      obtain rfl | rfl | rfl | rfl : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
      · -- kind = 0 (`subst0`)
        simp only [beq_self_eq_true, ↓reduceIte] at htIdx ⊢
        obtain ⟨ht, hmb0⟩ := htIdx
        by_cases hlt : B.terms[src].a1 < d
        · have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 0, tIdx, d, src, src, 0, 0⟩]) B.rws.length = true := by
            rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            dsimp only
            rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hsrc]
            dsimp only; rw [htg]
            simp [ht, hmb0, hsrc, hlt]
          refine ⟨(B.pushRw ⟨0, 0, tIdx, d, src, src, 0, 0⟩).1, src, B.rws.length,
            B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
            ⟨hsrc, by rw [rwBvDst_zero]; dsimp only [DAGBuilder.pushRw]; omega, ?_⟩,
            ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw]⟩⟩
          dsimp only [DAGBuilder.pushRw, rwSem]
          rw [hdec_src]
          change decodeTerm B.terms (0 + d) src =
            rewSubst0 (decodeTerm B.terms 0 tIdx) d #⟨B.terms[src].a1, ha1_lt_src⟩
          rw [rewSubst0_bvar, decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]
          simp [hlt]
        · have heq_d : B.terms[src].a1 = d := by rw [rwBvSrc_zero] at ha1_lt_src; omega
          have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 0, tIdx, d, src, tIdx, 0, 0⟩]) B.rws.length = true := by
            rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            dsimp only
            rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hsrc]
            dsimp only; rw [htg]
            simp [ht, hmb0, hsrc, heq_d]
          refine ⟨(B.pushRw ⟨0, 0, tIdx, d, src, tIdx, 0, 0⟩).1, tIdx, B.rws.length,
            B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
            ⟨ht, by dsimp only [DAGBuilder.pushRw]; omega, ?_⟩,
            ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw]⟩⟩
          dsimp only [DAGBuilder.pushRw, rwSem]
          rw [hdec_src]
          change decodeTerm B.terms (0 + d) tIdx =
            rewSubst0 (decodeTerm B.terms 0 tIdx) d #⟨B.terms[src].a1, ha1_lt_src⟩
          rw [rewSubst0_bvar]; simp only [hlt, ↓reduceDIte]
          exact decodeTerm_minBv_zero_eq hWF.valid.termOk tIdx ht hmb0 (0 + d)
      · -- kind = 1 (`substSucc`)
        have ht0 : tIdx = 0 := by simp at htIdx; exact htIdx
        subst ht0
        by_cases heq_d : B.terms[src].a1 = d
        · have hokOne : termRecOk (B.terms ++ [⟨1, 0, 0, 0, 1⟩]) B.terms.length = true := by
            simp [termRecOk]
          have hsp1 := B.internTermRec_spec hWF.valid hWF.canon hokOne
          have hE1_f : (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.forms = B.forms := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
          have hE1_r : (B.internTermRec ⟨1, 0, 0, 0, 1⟩).1.rws = B.rws := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
          rcases h1 : B.internTermRec ⟨1, 0, 0, 0, 1⟩ with ⟨B1, iOne⟩
          rw [h1] at hsp1 hE1_f hE1_r; dsimp only at hsp1 hE1_f hE1_r
          obtain ⟨hE1, hV1, hC1, hiOne, hOne_tg, _, _⟩ := hsp1
          have hsrc1 : src < B1.terms.length := lt_of_lt_of_le hsrc hE1.terms.length_le
          have hOne_tok := hV1.termOk iOne hiOne
          rw [termRecOk, List.getElem?_eq_getElem hiOne] at hOne_tok
          dsimp only at hOne_tok; rw [hOne_tg] at hOne_tok
          simp only [Bool.and_eq_true, beq_iff_eq] at hOne_tok
          let rAdd : TermRec := ⟨4, src, iOne, max B1.terms[src].minBv B1.terms[iOne].minBv,
            min B1.terms[src].pos B1.terms[iOne].pos⟩
          have hokAdd : termRecOk (B1.terms ++ [rAdd]) B1.terms.length = true := by
            rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            dsimp only [rAdd]
            rw [List.getElem?_append_left hsrc1, List.getElem?_eq_getElem hsrc1,
              List.getElem?_append_left hiOne, List.getElem?_eq_getElem hiOne]
            simp [hsrc1, hiOne]
          have hsp2 := B1.internTermRec_spec hV1 hC1 hokAdd
          have hE2_f : (B1.internTermRec rAdd).1.forms = B1.forms := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B1.terms <;> simp [DAGBuilder.pushTerm]
          have hE2_r : (B1.internTermRec rAdd).1.rws = B1.rws := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B1.terms <;> simp [DAGBuilder.pushTerm]
          rcases h2 : B1.internTermRec rAdd with ⟨B2, iAdd⟩
          rw [h2] at hsp2 hE2_f hE2_r; dsimp only at hsp2 hE2_f hE2_r
          obtain ⟨hE2, hV2, hC2, hiAdd, hAdd_tg, hAdd_a1, hAdd_a2⟩ := hsp2
          have hE02 : B.Extends B2 := hE1.trans hE2
          have hWF2 : B2.WellFormed restrict :=
            ⟨hV2, hC2, DAGBuilder.bvBound_of_forms_eq (hE2_f.trans hE1_f) hWF.bv0,
              DAGBuilder.depthBound_of_forms_le hWF.depth (hE2_r.trans hE1_r) hE02.forms.length_le⟩
          have hsrc2 : src < B2.terms.length := lt_of_lt_of_le hsrc hE02.terms.length_le
          have hiOne2 : iOne < B2.terms.length := lt_of_lt_of_le hiOne hE2.terms.length_le
          have hAdd_tok := hV2.termOk iAdd hiAdd
          rw [termRecOk, List.getElem?_eq_getElem hiAdd] at hAdd_tok
          dsimp only at hAdd_tok; rw [hAdd_tg, hAdd_a1, hAdd_a2] at hAdd_tok
          dsimp only [rAdd] at hAdd_tok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdd_tok
          have hAdd_body := hAdd_tok.2
          rw [List.getElem?_eq_getElem hsrc2, List.getElem?_eq_getElem hiOne2] at hAdd_body
          simp only [Bool.and_eq_true, beq_iff_eq] at hAdd_body
          have hrw_ok : rwRecOkRelaxed B2.terms B2.forms
              (B2.rws ++ [⟨0, 1, 0, d, src, iAdd, 0, 0⟩]) B2.rws.length = true := by
            rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            dsimp only
            rw [List.getElem?_eq_getElem hsrc2, List.getElem?_eq_getElem hiAdd]
            dsimp only
            rw [getElem_of_prefix hE02.terms hsrc, htg, heq_d, hAdd_tg, hAdd_a1, hAdd_a2]
            dsimp only [rAdd]
            rw [List.getElem?_eq_getElem hsrc2, List.getElem?_eq_getElem hiOne2]
            dsimp only
            rw [getElem_of_prefix hE02.terms hsrc, getElem_of_prefix hE2.terms hiOne,
              htg, heq_d, hOne_tg]
            simp [hsrc2, hiAdd]
          refine ⟨(B2.pushRw ⟨0, 1, 0, d, src, iAdd, 0, 0⟩).1, iAdd, B2.rws.length,
            hE02.trans (B2.pushRw_extends _), hpushRw_wf B2 hWF2 (hE2_f.trans hE1_f) _ rfl hrw_ok,
            hE2_f.trans hE1_f,
            ⟨hiAdd, by
              dsimp only [DAGBuilder.pushRw]; rw [rwBvDst_one]
              rw [hAdd_body.1, getElem_of_prefix hE02.terms hsrc, getElem_of_prefix hE2.terms hiOne,
                hmb_eq, heq_d, hOne_tok.1.2]; omega, ?_⟩,
            ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw]⟩⟩
          dsimp only [DAGBuilder.pushRw, rwSem]
          rw [hdec_src]
          change decodeTerm B2.terms (1 + d) iAdd =
            rewSubstSucc d #⟨B.terms[src].a1, ha1_lt_src⟩
          rw [rewSubstSucc_bvar]; simp only [heq_d, ↓reduceIte]
          rw [decodeTerm_some (List.getElem?_eq_getElem hiAdd), hAdd_tg]; dsimp only [rAdd]
          simp only [hAdd_tok.1.1, hAdd_tok.1.2, ↓reduceDIte, hAdd_a1, hAdd_a2, rAdd]
          congr 1; funext i; fin_cases i
          · rw [decodeTerm_prefix hE02.terms hWF.valid.termOk (1 + d) src hsrc]
            change decodeTerm B.terms (rwBvSrc 1 d) src = _
            rw [hdec_src]; simp [heq_d]
          · rw [decodeTerm_some (List.getElem?_eq_getElem hiOne2), getElem_of_prefix hE2.terms hiOne, hOne_tg]
            rfl
        · have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 1, 0, d, src, src, 0, 0⟩]) B.rws.length = true := by
            rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            dsimp only
            rw [List.getElem?_eq_getElem hsrc]
            dsimp only; rw [htg]
            simp [hsrc, heq_d]
          refine ⟨(B.pushRw ⟨0, 1, 0, d, src, src, 0, 0⟩).1, src, B.rws.length,
            B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
            ⟨hsrc, by dsimp only [DAGBuilder.pushRw]; rw [rwBvDst_one]; rw [rwBvSrc_one] at hmb; omega, ?_⟩,
            ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw]⟩⟩
          dsimp only [DAGBuilder.pushRw, rwSem]
          rw [hdec_src]
          change decodeTerm B.terms (1 + d) src =
            rewSubstSucc d #⟨B.terms[src].a1, ha1_lt_src⟩
          rw [rewSubstSucc_bvar]; simp only [heq_d, ↓reduceIte]
          exact hdec_src
      · -- kind = 2 (`fix`)
        have ht0 : tIdx = 0 := by simp at htIdx; exact htIdx
        subst ht0
        have ha1_lt_d : B.terms[src].a1 < d := by rw [rwBvSrc_two] at ha1_lt_src; omega
        have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 2, 0, d, src, src, 0, 0⟩]) B.rws.length = true := by
          rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only
          rw [List.getElem?_eq_getElem hsrc]
          dsimp only; rw [htg]
          simp [hsrc, ha1_lt_d]
        refine ⟨(B.pushRw ⟨0, 2, 0, d, src, src, 0, 0⟩).1, src, B.rws.length,
          B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
          ⟨hsrc, by dsimp only [DAGBuilder.pushRw]; rw [rwBvDst_two]; omega, ?_⟩,
          ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw]⟩⟩
        dsimp only [DAGBuilder.pushRw, rwSem]
        rw [hdec_src]
        change decodeTerm B.terms (1 + d) src = rewFix d #⟨B.terms[src].a1, ha1_lt_src⟩
        rw [rewFix_bvar, decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]
        have hlt' : B.terms[src].a1 < 1 + d := by omega
        simp [hlt']
      · -- kind = 3 (`bShift0`)
        have ht0 : tIdx = 0 := by simp at htIdx; exact htIdx
        subst ht0
        have ha1_lt_d : B.terms[src].a1 < d := by rw [rwBvSrc_three] at ha1_lt_src; omega
        have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 3, 0, d, src, src, 0, 0⟩]) B.rws.length = true := by
          rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only
          rw [List.getElem?_eq_getElem hsrc]
          dsimp only; rw [htg]
          simp [hsrc, ha1_lt_d]
        refine ⟨(B.pushRw ⟨0, 3, 0, d, src, src, 0, 0⟩).1, src, B.rws.length,
          B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
          ⟨hsrc, by dsimp only [DAGBuilder.pushRw]; rw [rwBvDst_three]; omega, ?_⟩,
          ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw]⟩⟩
        dsimp only [DAGBuilder.pushRw, rwSem]
        rw [hdec_src]
        change decodeTerm B.terms (1 + d) src = rewBShift0 d #⟨B.terms[src].a1, ha1_lt_src⟩
        rw [rewBShift0_bvar, decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]
        have hlt' : B.terms[src].a1 < 1 + d := by omega
        simp [hlt']
    · -- tag 3: `&a1`
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      have hdec_src : decodeTerm B.terms (rwBvSrc kind d) src = &B.terms[src].a1 := by
        rw [decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]; rfl
      obtain rfl | rfl | rfl | rfl : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
      · -- kind = 0
        have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 0, tIdx, d, src, src, 0, 0⟩]) B.rws.length = true := by
          rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only
          rw [rwKindOk_true htIdx, List.getElem?_eq_getElem hsrc]
          dsimp only; rw [htg]
          simp [hsrc]
        refine ⟨(B.pushRw ⟨0, 0, tIdx, d, src, src, 0, 0⟩).1, src, B.rws.length,
          B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
          ⟨hsrc, by dsimp only [DAGBuilder.pushRw]; omega, ?_⟩,
          ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw]⟩⟩
        dsimp only [DAGBuilder.pushRw, rwSem]
        rw [hdec_src]
        change decodeTerm B.terms (0 + d) src = rewSubst0 _ d &B.terms[src].a1
        rw [rewSubst0_fvar, decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]; rfl
      · -- kind = 1
        have ht0 : tIdx = 0 := by simp at htIdx; exact htIdx
        subst ht0
        have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 1, 0, d, src, src, 0, 0⟩]) B.rws.length = true := by
          rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only
          rw [List.getElem?_eq_getElem hsrc]
          dsimp only; rw [htg]
          simp [hsrc]
        refine ⟨(B.pushRw ⟨0, 1, 0, d, src, src, 0, 0⟩).1, src, B.rws.length,
          B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
          ⟨hsrc, by dsimp only [DAGBuilder.pushRw]; omega, ?_⟩,
          ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw]⟩⟩
        dsimp only [DAGBuilder.pushRw, rwSem]
        rw [hdec_src]
        change decodeTerm B.terms (1 + d) src = rewSubstSucc d &B.terms[src].a1
        rw [rewSubstSucc_fvar, decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]; rfl
      · -- kind = 2 (`fix`)
        have ht0 : tIdx = 0 := by simp at htIdx; exact htIdx
        subst ht0
        by_cases hy0 : B.terms[src].a1 = 0
        · let rB : TermRec := ⟨2, d, 0, d + 1, if d == 0 then 0 else 1⟩
          have hokB : termRecOk (B.terms ++ [rB]) B.terms.length = true := by
            simp [termRecOk, rB]
          have hsp1 := B.internTermRec_spec hWF.valid hWF.canon hokB
          have hE1_f : (B.internTermRec rB).1.forms = B.forms := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
          have hE1_r : (B.internTermRec rB).1.rws = B.rws := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
          rcases h1 : B.internTermRec rB with ⟨B1, iB⟩
          rw [h1] at hsp1 hE1_f hE1_r; dsimp only at hsp1 hE1_f hE1_r
          obtain ⟨hE1, hV1, hC1, hiB, hB_tg, hB_a1, _⟩ := hsp1
          have hWF1 : B1.WellFormed restrict :=
            ⟨hV1, hC1, DAGBuilder.bvBound_of_forms_eq hE1_f hWF.bv0,
              DAGBuilder.depthBound_of_forms_le hWF.depth hE1_r hE1.forms.length_le⟩
          have hB_tok := hV1.termOk iB hiB
          rw [termRecOk, List.getElem?_eq_getElem hiB] at hB_tok
          dsimp only at hB_tok; rw [hB_tg, hB_a1] at hB_tok
          dsimp only [rB] at hB_tok
          simp only [Bool.and_eq_true, beq_iff_eq] at hB_tok
          have hsrc1 : src < B1.terms.length := lt_of_lt_of_le hsrc hE1.terms.length_le
          have hrw_ok : rwRecOkRelaxed B1.terms B1.forms
              (B1.rws ++ [⟨0, 2, 0, d, src, iB, 0, 0⟩]) B1.rws.length = true := by
            rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            dsimp only
            rw [List.getElem?_eq_getElem hsrc1, List.getElem?_eq_getElem hiB]
            dsimp only
            rw [getElem_of_prefix hE1.terms hsrc, htg, hy0, hB_tg, hB_a1]
            simp [hsrc1, hiB, rB]
          refine ⟨(B1.pushRw ⟨0, 2, 0, d, src, iB, 0, 0⟩).1, iB, B1.rws.length,
            hE1.trans (B1.pushRw_extends _), hpushRw_wf B1 hWF1 hE1_f _ rfl hrw_ok, hE1_f,
            ⟨hiB, by dsimp only [DAGBuilder.pushRw]; rw [rwBvDst_two, hB_tok.1.2]; omega, ?_⟩,
            ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw]⟩⟩
          dsimp only [DAGBuilder.pushRw, rwSem]
          rw [hdec_src]
          change decodeTerm B1.terms (1 + d) iB = rewFix d &B.terms[src].a1
          rw [rewFix_fvar, decodeTerm_some (List.getElem?_eq_getElem hiB), hB_tg, hB_a1]
          dsimp only [rB]
          simp [hy0]
        · let rF : TermRec := ⟨3, B.terms[src].a1 - 1, 0, 0, 1⟩
          have hokF : termRecOk (B.terms ++ [rF]) B.terms.length = true := by
            simp [termRecOk, rF]
          have hsp1 := B.internTermRec_spec hWF.valid hWF.canon hokF
          have hE1_f : (B.internTermRec rF).1.forms = B.forms := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
          have hE1_r : (B.internTermRec rF).1.rws = B.rws := by
            unfold DAGBuilder.internTermRec; cases findIdxBy _ B.terms <;> simp [DAGBuilder.pushTerm]
          rcases h1 : B.internTermRec rF with ⟨B1, iF⟩
          rw [h1] at hsp1 hE1_f hE1_r; dsimp only at hsp1 hE1_f hE1_r
          obtain ⟨hE1, hV1, hC1, hiF, hF_tg, hF_a1, _⟩ := hsp1
          have hWF1 : B1.WellFormed restrict :=
            ⟨hV1, hC1, DAGBuilder.bvBound_of_forms_eq hE1_f hWF.bv0,
              DAGBuilder.depthBound_of_forms_le hWF.depth hE1_r hE1.forms.length_le⟩
          have hF_tok := hV1.termOk iF hiF
          rw [termRecOk, List.getElem?_eq_getElem hiF] at hF_tok
          dsimp only at hF_tok; rw [hF_tg] at hF_tok
          dsimp only [rF] at hF_tok
          simp only [Bool.and_eq_true, beq_iff_eq] at hF_tok
          have hsrc1 : src < B1.terms.length := lt_of_lt_of_le hsrc hE1.terms.length_le
          have hrw_ok : rwRecOkRelaxed B1.terms B1.forms
              (B1.rws ++ [⟨0, 2, 0, d, src, iF, 0, 0⟩]) B1.rws.length = true := by
            rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
            dsimp only
            rw [List.getElem?_eq_getElem hsrc1, List.getElem?_eq_getElem hiF]
            dsimp only
            rw [getElem_of_prefix hE1.terms hsrc, htg, hF_tg, hF_a1,
              show rF.tag = 3 from rfl, show rF.a1 = B.terms[src].a1 - 1 from rfl]
            simp [hsrc1, hiF, hy0]
            omega
          refine ⟨(B1.pushRw ⟨0, 2, 0, d, src, iF, 0, 0⟩).1, iF, B1.rws.length,
            hE1.trans (B1.pushRw_extends _), hpushRw_wf B1 hWF1 hE1_f _ rfl hrw_ok, hE1_f,
            ⟨hiF, by dsimp only [DAGBuilder.pushRw]; rw [hF_tok.1.2]; omega, ?_⟩,
            ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
              by simp [DAGBuilder.pushRw]⟩⟩
          dsimp only [DAGBuilder.pushRw, rwSem]
          rw [hdec_src]
          change decodeTerm B1.terms (1 + d) iF = rewFix d &B.terms[src].a1
          rw [rewFix_fvar, decodeTerm_some (List.getElem?_eq_getElem hiF), hF_tg, hF_a1]
          dsimp only [rF]
          simp [hy0]
      · -- kind = 3
        have ht0 : tIdx = 0 := by simp at htIdx; exact htIdx
        subst ht0
        have hrw_ok : rwRecOkRelaxed B.terms B.forms (B.rws ++ [⟨0, 3, 0, d, src, src, 0, 0⟩]) B.rws.length = true := by
          rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
          dsimp only
          rw [List.getElem?_eq_getElem hsrc]
          dsimp only; rw [htg]
          simp [hsrc]
        refine ⟨(B.pushRw ⟨0, 3, 0, d, src, src, 0, 0⟩).1, src, B.rws.length,
          B.pushRw_extends _, hpushRw_wf B hWF rfl _ rfl hrw_ok, rfl,
          ⟨hsrc, by dsimp only [DAGBuilder.pushRw]; omega, ?_⟩,
          ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
            by simp [DAGBuilder.pushRw]⟩⟩
        dsimp only [DAGBuilder.pushRw, rwSem]
        rw [hdec_src]
        change decodeTerm B.terms (1 + d) src = rewBShift0 d &B.terms[src].a1
        rw [rewBShift0_fvar, decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]; rfl
    · -- tag 4: `add`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      obtain ⟨⟨ha1, ha2⟩, hbody⟩ := htok
      have h1lt : B.terms[src].a1 < B.terms.length := lt_trans ha1 hsrc
      have h2lt : B.terms[src].a2 < B.terms.length := lt_trans ha2 hsrc
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨B1, t1, rw1, hE1, hWF1, hf1, ⟨ht1, ht1_mb, ht1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        ih _ ha1 B hWF hd htIdx h1lt (by omega)
      have h2lt1 : B.terms[src].a2 < B1.terms.length := lt_of_lt_of_le h2lt hE1.terms.length_le
      obtain ⟨B2, t2, rw2, hE2, hWF2, hf2, ⟨ht2, ht2_mb, ht2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        ih _ ha2 B1 hWF1 (by rw [hf1]; exact hd) (htIdx_extends hE1 htIdx) h2lt1
          (by rw [getElem_of_prefix hE1.terms h2lt]; omega)
      have ht1_2 : t1 < B2.terms.length := lt_of_lt_of_le ht1 hE2.terms.length_le
      let rNew : TermRec := ⟨4, t1, t2, max B2.terms[t1].minBv B2.terms[t2].minBv,
        min B2.terms[t1].pos B2.terms[t2].pos⟩
      have hok3 : termRecOk (B2.terms ++ [rNew]) B2.terms.length = true := by
        rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [rNew]
        rw [List.getElem?_append_left ht1_2, List.getElem?_eq_getElem ht1_2,
          List.getElem?_append_left ht2, List.getElem?_eq_getElem ht2]
        simp [ht1_2, ht2]
      have hsp3 := B2.internTermRec_spec hWF2.valid hWF2.canon hok3
      have hE3_f : (B2.internTermRec rNew).1.forms = B2.forms := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      have hE3_r : (B2.internTermRec rNew).1.rws = B2.rws := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      rcases h3 : B2.internTermRec rNew with ⟨B3, tDst⟩
      rw [h3] at hsp3 hE3_f hE3_r; dsimp only at hsp3 hE3_f hE3_r
      obtain ⟨hE3, hV3, hC3, htDst, hDst_tg, hDst_a1, hDst_a2⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hf3 : B3.forms = B.forms := hE3_f.trans (hf2.trans hf1)
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound_of_forms_eq hE3_f hWF2.bv0,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hE3_r hE3.forms.length_le⟩
      have hsrc3 : src < B3.terms.length := lt_of_lt_of_le hsrc hE03.terms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hDst_tok := hV3.termOk tDst htDst
      rw [termRecOk, List.getElem?_eq_getElem htDst] at hDst_tok
      dsimp only at hDst_tok; rw [hDst_tg, hDst_a1, hDst_a2] at hDst_tok
      dsimp only [rNew] at hDst_tok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDst_tok
      have hDst_body := hDst_tok.2
      have ht1_3 : t1 < B3.terms.length := lt_of_lt_of_le ht1_2 hE3.terms.length_le
      have ht2_3 : t2 < B3.terms.length := lt_of_lt_of_le ht2 hE3.terms.length_le
      rw [List.getElem?_eq_getElem ht1_3, List.getElem?_eq_getElem ht2_3] at hDst_body
      simp only [Bool.and_eq_true, beq_iff_eq] at hDst_body
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨0, kind, tIdx, d, src, tDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem htDst]
        dsimp only
        rw [getElem_of_prefix hE03.terms hsrc, htg, hDst_tg, hDst_a1, hDst_a2]
        dsimp only [rNew]
        rw [List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, htDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨0, kind, tIdx, d, src, tDst, rw1, rw2⟩).1, tDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hf3 _ rfl hrw_ok, hf3,
        ⟨htDst, by
          dsimp only [DAGBuilder.pushRw]
          rw [hDst_body.1, getElem_of_prefix (hE2.terms.trans hE3.terms) ht1,
            getElem_of_prefix hE3.terms ht2]
          exact max_le ht1_mb ht2_mb, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeTerm_some (List.getElem?_eq_getElem htDst), hDst_tg]; dsimp only [rNew]
      simp only [hDst_tok.1.1, hDst_tok.1.2, ↓reduceDIte, hDst_a1, hDst_a2, rNew]
      rw [decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [ha1, ha2, ↓reduceDIte, Rew.func]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      congr 1; funext i; fin_cases i
      · rw [decodeTerm_prefix (hE2.terms.trans hE3.terms) hWF1.valid.termOk (rwBvDst kind d) t1 ht1, ht1_dec]; rfl
      · rw [decodeTerm_prefix hE3.terms hWF2.valid.termOk (rwBvDst kind d) t2 ht2, ht2_dec, ht0_eq,
          decodeTerm_prefix hE1.terms hWF.valid.termOk (rwBvSrc kind d) _ h2lt]; rfl
    · -- tag 5: `mul`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      obtain ⟨⟨ha1, ha2⟩, hbody⟩ := htok
      have h1lt : B.terms[src].a1 < B.terms.length := lt_trans ha1 hsrc
      have h2lt : B.terms[src].a2 < B.terms.length := lt_trans ha2 hsrc
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨B1, t1, rw1, hE1, hWF1, hf1, ⟨ht1, ht1_mb, ht1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        ih _ ha1 B hWF hd htIdx h1lt (by omega)
      have h2lt1 : B.terms[src].a2 < B1.terms.length := lt_of_lt_of_le h2lt hE1.terms.length_le
      obtain ⟨B2, t2, rw2, hE2, hWF2, hf2, ⟨ht2, ht2_mb, ht2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        ih _ ha2 B1 hWF1 (by rw [hf1]; exact hd) (htIdx_extends hE1 htIdx) h2lt1
          (by rw [getElem_of_prefix hE1.terms h2lt]; omega)
      have ht1_2 : t1 < B2.terms.length := lt_of_lt_of_le ht1 hE2.terms.length_le
      let rNew : TermRec := ⟨5, t1, t2, max B2.terms[t1].minBv B2.terms[t2].minBv,
        min B2.terms[t1].pos B2.terms[t2].pos⟩
      have hok3 : termRecOk (B2.terms ++ [rNew]) B2.terms.length = true := by
        rw [termRecOk, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [rNew]
        rw [List.getElem?_append_left ht1_2, List.getElem?_eq_getElem ht1_2,
          List.getElem?_append_left ht2, List.getElem?_eq_getElem ht2]
        simp [ht1_2, ht2]
      have hsp3 := B2.internTermRec_spec hWF2.valid hWF2.canon hok3
      have hE3_f : (B2.internTermRec rNew).1.forms = B2.forms := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      have hE3_r : (B2.internTermRec rNew).1.rws = B2.rws := by
        unfold DAGBuilder.internTermRec; cases findIdxBy _ B2.terms <;> simp [DAGBuilder.pushTerm]
      rcases h3 : B2.internTermRec rNew with ⟨B3, tDst⟩
      rw [h3] at hsp3 hE3_f hE3_r; dsimp only at hsp3 hE3_f hE3_r
      obtain ⟨hE3, hV3, hC3, htDst, hDst_tg, hDst_a1, hDst_a2⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hf3 : B3.forms = B.forms := hE3_f.trans (hf2.trans hf1)
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound_of_forms_eq hE3_f hWF2.bv0,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hE3_r hE3.forms.length_le⟩
      have hsrc3 : src < B3.terms.length := lt_of_lt_of_le hsrc hE03.terms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hDst_tok := hV3.termOk tDst htDst
      rw [termRecOk, List.getElem?_eq_getElem htDst] at hDst_tok
      dsimp only at hDst_tok; rw [hDst_tg, hDst_a1, hDst_a2] at hDst_tok
      dsimp only [rNew] at hDst_tok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDst_tok
      have hDst_body := hDst_tok.2
      have ht1_3 : t1 < B3.terms.length := lt_of_lt_of_le ht1_2 hE3.terms.length_le
      have ht2_3 : t2 < B3.terms.length := lt_of_lt_of_le ht2 hE3.terms.length_le
      rw [List.getElem?_eq_getElem ht1_3, List.getElem?_eq_getElem ht2_3] at hDst_body
      simp only [Bool.and_eq_true, beq_iff_eq] at hDst_body
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨0, kind, tIdx, d, src, tDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem htDst]
        dsimp only
        rw [getElem_of_prefix hE03.terms hsrc, htg, hDst_tg, hDst_a1, hDst_a2]
        dsimp only [rNew]
        rw [List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, htDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨0, kind, tIdx, d, src, tDst, rw1, rw2⟩).1, tDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hf3 _ rfl hrw_ok, hf3,
        ⟨htDst, by
          dsimp only [DAGBuilder.pushRw]
          rw [hDst_body.1, getElem_of_prefix (hE2.terms.trans hE3.terms) ht1,
            getElem_of_prefix hE3.terms ht2]
          exact max_le ht1_mb ht2_mb, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeTerm_some (List.getElem?_eq_getElem htDst), hDst_tg]; dsimp only [rNew]
      simp only [hDst_tok.1.1, hDst_tok.1.2, ↓reduceDIte, hDst_a1, hDst_a2, rNew]
      rw [decodeTerm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [ha1, ha2, ↓reduceDIte, Rew.func]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      congr 1; funext i; fin_cases i
      · rw [decodeTerm_prefix (hE2.terms.trans hE3.terms) hWF1.valid.termOk (rwBvDst kind d) t1 ht1, ht1_dec]; rfl
      · rw [decodeTerm_prefix hE3.terms hWF2.valid.termOk (rwBvDst kind d) t2 ht2, ht2_dec, ht0_eq,
          decodeTerm_prefix hE1.terms hWF.valid.termOk (rwBvSrc kind d) _ h2lt]; rfl
    · simp at htok

set_option maxHeartbeats 800000 in
/-- Canonical formula rewrite builder handling all four `RwRec` kinds (`0, 1, 2, 3`),
preserving `WellFormed restrict` (including `ISIGMA1_RANK_BOUND` via `bpRank_rew_le`). -/
lemma DAGBuilder.exists_addRwForm {restrict : Bool} {kind tIdx : ℕ}
    (hk : kind < 4) :
    ∀ (src d : ℕ) (B : DAGBuilder),
      B.WellFormed restrict →
      (if kind == 0 then ∃ ht : tIdx < B.terms.length, B.terms[tIdx].minBv = 0 else tIdx = 0) →
      (hsrc : src < B.forms.length) →
      B.forms[src].bv = rwBvSrc kind d →
      ∃ B' dst rwIdx,
        B.Extends B' ∧ B'.WellFormed restrict ∧
        (∃ hd : dst < B'.forms.length,
          B'.forms[dst].bv = rwBvDst kind d ∧
          decodeForm B'.terms B'.forms dst (rwBvDst kind d) =
            rwSem (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![])
              kind d ▹ decodeForm B.terms B.forms src (rwBvSrc kind d)) ∧
        (∃ hrw : rwIdx < B'.rws.length,
          B'.rws[rwIdx].isForm = 1 ∧ B'.rws[rwIdx].kind = kind ∧
          B'.rws[rwIdx].tIdx = tIdx ∧ B'.rws[rwIdx].depth = d ∧
          B'.rws[rwIdx].src = src ∧ B'.rws[rwIdx].dst = dst) := by
  intro src
  induction src using Nat.strongRecOn with
  | ind src ih =>
    intro d B hWF htIdx hsrc hbv
    have hd_le : d ≤ B.forms.length := by
      have := hWF.bv0 src hsrc
      dsimp only [rwBvSrc] at hbv; split_ifs at hbv <;> omega
    have hbvDst_le : rwBvDst kind d ≤ B.forms.length + 1 := by
      dsimp only [rwBvDst]; split_ifs <;> omega
    have hfs := hWF.valid.formOk src hsrc
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hsrc] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have hpushRw_wf : ∀ (B1 : DAGBuilder) (hWF1 : B1.WellFormed restrict)
        (hE : B.Extends B1) (r : RwRec),
        r.depth = d →
        rwRecOkRelaxed B1.terms B1.forms (B1.rws ++ [r]) B1.rws.length = true →
        (B1.pushRw r).1.WellFormed restrict := by
      intro B1 hWF1 hE r hrdep hok
      have hV' := B1.pushRw_valid hWF1.valid hok
      refine ⟨hV', ⟨hWF1.canon.termCanon, hWF1.canon.formCanon⟩, hWF1.bv0, ?_⟩
      intro e he
      simp only [DAGBuilder.pushRw, List.length_append, List.length_singleton] at he
      by_cases hlt : e < B1.rws.length
      · rw [getElem_of_prefix (B1.pushRw_extends r).rws hlt]; exact hWF1.depth e hlt
      · have heq : e = B1.rws.length := by omega
        subst heq; simp only [DAGBuilder.pushRw, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero, hrdep]
        exact le_trans hd_le hE.forms.length_le
    have hbody := hfs.2
    rcases htg : B.forms[src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htg] at hbody
    · -- tag 0: `⊤`
      have hsp1 := B.internConstForm_spec hWF.valid hWF.canon false (rwBvDst kind d)
      rcases h1 : B.internConstForm false (rwBvDst kind d) with ⟨B1, fDst⟩
      rw [h1] at hsp1; dsimp only at hsp1
      obtain ⟨hE1, hV1, hC1, _, hr1, _, _, _, hnb1, hfDst, hDst_tg, _, _, hDst_bv, hDst_dec⟩ := hsp1
      simp only [Bool.false_eq_true, ↓reduceIte] at hDst_tg hDst_dec
      have hWF1 : B1.WellFormed restrict :=
        ⟨hV1, hC1, DAGBuilder.bvBound0_of_new_bv_le_succ hE1 hWF.bv0 hbvDst_le hnb1,
          DAGBuilder.depthBound_of_forms_le hWF.depth hr1 hE1.forms.length_le⟩
      have hsrc1 : src < B1.forms.length := lt_of_lt_of_le hsrc hE1.forms.length_le
      have hrw_ok : rwRecOkRelaxed B1.terms B1.forms
          (B1.rws ++ [⟨1, kind, tIdx, d, src, fDst, 0, 0⟩]) B1.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE1 htIdx),
          List.getElem?_eq_getElem hsrc1, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE1.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE1.forms hsrc, htg, hDst_tg]
        simp [hk, hsrc1, hfDst]
      refine ⟨(B1.pushRw ⟨1, kind, tIdx, d, src, fDst, 0, 0⟩).1, fDst, B1.rws.length,
        hE1.trans (B1.pushRw_extends _), hpushRw_wf B1 hWF1 hE1 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [hDst_dec, decodeForm_some (List.getElem?_eq_getElem hsrc), htg]; simp
    · -- tag 1: `⊥`
      have hsp1 := B.internConstForm_spec hWF.valid hWF.canon true (rwBvDst kind d)
      rcases h1 : B.internConstForm true (rwBvDst kind d) with ⟨B1, fDst⟩
      rw [h1] at hsp1; dsimp only at hsp1
      obtain ⟨hE1, hV1, hC1, _, hr1, _, _, _, hnb1, hfDst, hDst_tg, _, _, hDst_bv, hDst_dec⟩ := hsp1
      simp only [↓reduceIte] at hDst_tg hDst_dec
      have hWF1 : B1.WellFormed restrict :=
        ⟨hV1, hC1, DAGBuilder.bvBound0_of_new_bv_le_succ hE1 hWF.bv0 hbvDst_le hnb1,
          DAGBuilder.depthBound_of_forms_le hWF.depth hr1 hE1.forms.length_le⟩
      have hsrc1 : src < B1.forms.length := lt_of_lt_of_le hsrc hE1.forms.length_le
      have hrw_ok : rwRecOkRelaxed B1.terms B1.forms
          (B1.rws ++ [⟨1, kind, tIdx, d, src, fDst, 0, 0⟩]) B1.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE1 htIdx),
          List.getElem?_eq_getElem hsrc1, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE1.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE1.forms hsrc, htg, hDst_tg]
        simp [hk, hsrc1, hfDst]
      refine ⟨(B1.pushRw ⟨1, kind, tIdx, d, src, fDst, 0, 0⟩).1, fDst, B1.rws.length,
        hE1.trans (B1.pushRw_extends _), hpushRw_wf B1 hWF1 hE1 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [hDst_dec, decodeForm_some (List.getElem?_eq_getElem hsrc), htg]; simp
    · -- tag 2: `=`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨⟨⟨⟨ht1_lt, ht2_lt⟩, _⟩, _⟩, hmb_t⟩ := hbody
      rw [List.getElem?_eq_getElem ht1_lt, List.getElem?_eq_getElem ht2_lt] at hmb_t
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmb_t
      obtain ⟨B1, t1, rw1, hE1, hWF1, hf1, ⟨ht1, ht1_mb, ht1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a1 B hWF hd_le htIdx ht1_lt (by omega)
      have ht2_1 : B.forms[src].a2 < B1.terms.length := lt_of_lt_of_le ht2_lt hE1.terms.length_le
      obtain ⟨B2, t2, rw2, hE2, hWF2, hf2, ⟨ht2, ht2_mb, ht2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a2 B1 hWF1 (by rw [hf1]; exact hd_le)
          (htIdx_extends hE1 htIdx) ht2_1 (by rw [getElem_of_prefix hE1.terms ht2_lt]; omega)
      have ht1_2 : t1 < B2.terms.length := lt_of_lt_of_le ht1 hE2.terms.length_le
      have hsp3 := B2.internAtomForm_spec hWF2.valid hWF2.canon (tag := 2) (Or.inl rfl) ht1_2 ht2
        (by rw [getElem_of_prefix hE2.terms ht1]; exact ht1_mb) ht2_mb
      rcases h3 : B2.internAtomForm 2 t1 t2 (rwBvDst kind d) with ⟨B3, fDst⟩
      rw [h3] at hsp3; dsimp only at hsp3
      obtain ⟨hE3, hV3, hC3, ht3, hr3, _, _, _, hnb3, hfDst, hDst_tg, hDst_a1, hDst_a2, hDst_bv⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound0_of_new_bv_le_succ hE3 hWF2.bv0 (by rw [hf2, hf1]; exact hbvDst_le) hnb3,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
      have hsrc3 : src < B3.forms.length := lt_of_lt_of_le hsrc hE03.forms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE03.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE03.forms hsrc, htg, hDst_tg, hDst_a1, hDst_a2,
          List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, hfDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩).1, fDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hE03 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeForm_some (List.getElem?_eq_getElem hfDst), hDst_tg, hDst_a1, hDst_a2,
        decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [Semiformula.rew_rel]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      congr 1; funext i; fin_cases i
      · rw [ht3, decodeTerm_prefix hE2.terms hWF1.valid.termOk (rwBvDst kind d) t1 ht1, ht1_dec]; rfl
      · rw [ht3, ht2_dec, ht0_eq, decodeTerm_prefix hE1.terms hWF.valid.termOk (rwBvSrc kind d) _ ht2_lt]; rfl
    · -- tag 3: `≠`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨⟨⟨⟨ht1_lt, ht2_lt⟩, _⟩, _⟩, hmb_t⟩ := hbody
      rw [List.getElem?_eq_getElem ht1_lt, List.getElem?_eq_getElem ht2_lt] at hmb_t
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmb_t
      obtain ⟨B1, t1, rw1, hE1, hWF1, hf1, ⟨ht1, ht1_mb, ht1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a1 B hWF hd_le htIdx ht1_lt (by omega)
      have ht2_1 : B.forms[src].a2 < B1.terms.length := lt_of_lt_of_le ht2_lt hE1.terms.length_le
      obtain ⟨B2, t2, rw2, hE2, hWF2, hf2, ⟨ht2, ht2_mb, ht2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a2 B1 hWF1 (by rw [hf1]; exact hd_le)
          (htIdx_extends hE1 htIdx) ht2_1 (by rw [getElem_of_prefix hE1.terms ht2_lt]; omega)
      have ht1_2 : t1 < B2.terms.length := lt_of_lt_of_le ht1 hE2.terms.length_le
      have hsp3 := B2.internAtomForm_spec hWF2.valid hWF2.canon (tag := 3) (Or.inr (Or.inl rfl)) ht1_2 ht2
        (by rw [getElem_of_prefix hE2.terms ht1]; exact ht1_mb) ht2_mb
      rcases h3 : B2.internAtomForm 3 t1 t2 (rwBvDst kind d) with ⟨B3, fDst⟩
      rw [h3] at hsp3; dsimp only at hsp3
      obtain ⟨hE3, hV3, hC3, ht3, hr3, _, _, _, hnb3, hfDst, hDst_tg, hDst_a1, hDst_a2, hDst_bv⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound0_of_new_bv_le_succ hE3 hWF2.bv0 (by rw [hf2, hf1]; exact hbvDst_le) hnb3,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
      have hsrc3 : src < B3.forms.length := lt_of_lt_of_le hsrc hE03.forms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE03.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE03.forms hsrc, htg, hDst_tg, hDst_a1, hDst_a2,
          List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, hfDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩).1, fDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hE03 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeForm_some (List.getElem?_eq_getElem hfDst), hDst_tg, hDst_a1, hDst_a2,
        decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [Semiformula.rew_nrel]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      congr 1; funext i; fin_cases i
      · rw [ht3, decodeTerm_prefix hE2.terms hWF1.valid.termOk (rwBvDst kind d) t1 ht1, ht1_dec]; rfl
      · rw [ht3, ht2_dec, ht0_eq, decodeTerm_prefix hE1.terms hWF.valid.termOk (rwBvSrc kind d) _ ht2_lt]; rfl
    · -- tag 4: `<`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨⟨⟨⟨ht1_lt, ht2_lt⟩, _⟩, _⟩, hmb_t⟩ := hbody
      rw [List.getElem?_eq_getElem ht1_lt, List.getElem?_eq_getElem ht2_lt] at hmb_t
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmb_t
      obtain ⟨B1, t1, rw1, hE1, hWF1, hf1, ⟨ht1, ht1_mb, ht1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a1 B hWF hd_le htIdx ht1_lt (by omega)
      have ht2_1 : B.forms[src].a2 < B1.terms.length := lt_of_lt_of_le ht2_lt hE1.terms.length_le
      obtain ⟨B2, t2, rw2, hE2, hWF2, hf2, ⟨ht2, ht2_mb, ht2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a2 B1 hWF1 (by rw [hf1]; exact hd_le)
          (htIdx_extends hE1 htIdx) ht2_1 (by rw [getElem_of_prefix hE1.terms ht2_lt]; omega)
      have ht1_2 : t1 < B2.terms.length := lt_of_lt_of_le ht1 hE2.terms.length_le
      have hsp3 := B2.internAtomForm_spec hWF2.valid hWF2.canon (tag := 4) (Or.inr (Or.inr (Or.inl rfl))) ht1_2 ht2
        (by rw [getElem_of_prefix hE2.terms ht1]; exact ht1_mb) ht2_mb
      rcases h3 : B2.internAtomForm 4 t1 t2 (rwBvDst kind d) with ⟨B3, fDst⟩
      rw [h3] at hsp3; dsimp only at hsp3
      obtain ⟨hE3, hV3, hC3, ht3, hr3, _, _, _, hnb3, hfDst, hDst_tg, hDst_a1, hDst_a2, hDst_bv⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound0_of_new_bv_le_succ hE3 hWF2.bv0 (by rw [hf2, hf1]; exact hbvDst_le) hnb3,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
      have hsrc3 : src < B3.forms.length := lt_of_lt_of_le hsrc hE03.forms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE03.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE03.forms hsrc, htg, hDst_tg, hDst_a1, hDst_a2,
          List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, hfDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩).1, fDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hE03 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeForm_some (List.getElem?_eq_getElem hfDst), hDst_tg, hDst_a1, hDst_a2,
        decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [Semiformula.rew_rel]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      congr 1; funext i; fin_cases i
      · rw [ht3, decodeTerm_prefix hE2.terms hWF1.valid.termOk (rwBvDst kind d) t1 ht1, ht1_dec]; rfl
      · rw [ht3, ht2_dec, ht0_eq, decodeTerm_prefix hE1.terms hWF.valid.termOk (rwBvSrc kind d) _ ht2_lt]; rfl
    · -- tag 5: `≮`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨⟨⟨⟨ht1_lt, ht2_lt⟩, _⟩, _⟩, hmb_t⟩ := hbody
      rw [List.getElem?_eq_getElem ht1_lt, List.getElem?_eq_getElem ht2_lt] at hmb_t
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmb_t
      obtain ⟨B1, t1, rw1, hE1, hWF1, hf1, ⟨ht1, ht1_mb, ht1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a1 B hWF hd_le htIdx ht1_lt (by omega)
      have ht2_1 : B.forms[src].a2 < B1.terms.length := lt_of_lt_of_le ht2_lt hE1.terms.length_le
      obtain ⟨B2, t2, rw2, hE2, hWF2, hf2, ⟨ht2, ht2_mb, ht2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        DAGBuilder.exists_addRwTerm (d := d) hk B.forms[src].a2 B1 hWF1 (by rw [hf1]; exact hd_le)
          (htIdx_extends hE1 htIdx) ht2_1 (by rw [getElem_of_prefix hE1.terms ht2_lt]; omega)
      have ht1_2 : t1 < B2.terms.length := lt_of_lt_of_le ht1 hE2.terms.length_le
      have hsp3 := B2.internAtomForm_spec hWF2.valid hWF2.canon (tag := 5) (Or.inr (Or.inr (Or.inr rfl))) ht1_2 ht2
        (by rw [getElem_of_prefix hE2.terms ht1]; exact ht1_mb) ht2_mb
      rcases h3 : B2.internAtomForm 5 t1 t2 (rwBvDst kind d) with ⟨B3, fDst⟩
      rw [h3] at hsp3; dsimp only at hsp3
      obtain ⟨hE3, hV3, hC3, ht3, hr3, _, _, _, hnb3, hfDst, hDst_tg, hDst_a1, hDst_a2, hDst_bv⟩ := hsp3
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound0_of_new_bv_le_succ hE3 hWF2.bv0 (by rw [hf2, hf1]; exact hbvDst_le) hnb3,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
      have hsrc3 : src < B3.forms.length := lt_of_lt_of_le hsrc hE03.forms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE03.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE03.forms hsrc, htg, hDst_tg, hDst_a1, hDst_a2,
          List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, hfDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩).1, fDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hE03 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [decodeForm_some (List.getElem?_eq_getElem hfDst), hDst_tg, hDst_a1, hDst_a2,
        decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [Semiformula.rew_nrel]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      congr 1; funext i; fin_cases i
      · rw [ht3, decodeTerm_prefix hE2.terms hWF1.valid.termOk (rwBvDst kind d) t1 ht1, ht1_dec]; rfl
      · rw [ht3, ht2_dec, ht0_eq, decodeTerm_prefix hE1.terms hWF.valid.termOk (rwBvSrc kind d) _ ht2_lt]; rfl
    · -- tag 6: `⋏`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨⟨ha1, ha2⟩, hch⟩ := hbody
      have h1lt : B.forms[src].a1 < B.forms.length := lt_trans ha1 hsrc
      have h2lt : B.forms[src].a2 < B.forms.length := lt_trans ha2 hsrc
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hch
      simp only [Bool.and_eq_true, beq_iff_eq] at hch
      obtain ⟨B1, f1, rw1, hE1, hWF1, ⟨hf1_lt, hf1_bv, hf1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        ih _ ha1 d B hWF htIdx h1lt (hch.1.1.1.trans hbv)
      have h2lt1 : B.forms[src].a2 < B1.forms.length := lt_of_lt_of_le h2lt hE1.forms.length_le
      obtain ⟨B2, f2, rw2, hE2, hWF2, ⟨hf2_lt, hf2_bv, hf2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        ih _ ha2 d B1 hWF1 (htIdx_extends hE1 htIdx) h2lt1
          (by rw [getElem_of_prefix hE1.forms h2lt]; exact hch.1.1.2.trans hbv)
      have hf1_2 : f1 < B2.forms.length := lt_of_lt_of_le hf1_lt hE2.forms.length_le
      have hf1_bv2 : B2.forms[f1].bv = B2.forms[f2].bv := by
        rw [getElem_of_prefix hE2.forms hf1_lt, hf1_bv, hf2_bv]
      have hsp3 := B2.internBinForm_spec hWF2.valid hWF2.canon false hf1_2 hf2_lt hf1_bv2
      rcases h3 : B2.internBinForm false f1 f2 with ⟨B3, fDst⟩
      rw [h3] at hsp3; dsimp only at hsp3
      obtain ⟨hE3, hV3, hC3, _, hr3, _, _, _, hnb3, hfDst, hDst_tg, hDst_a1, hDst_a2, hDst_bv, hDst_dec⟩ := hsp3
      simp only [Bool.false_eq_true, ↓reduceIte] at hDst_tg hDst_dec
      have hf1_bv2_eq : B2.forms[f1].bv = rwBvDst kind d := by rw [getElem_of_prefix hE2.forms hf1_lt]; exact hf1_bv
      rw [hf1_bv2_eq] at hnb3 hDst_bv hDst_dec
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound0_of_new_bv_le_succ hE3 hWF2.bv0
            (le_trans hbvDst_le (Nat.add_le_add_right (hE1.forms.trans hE2.forms).length_le 1)) hnb3,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
      have hsrc3 : src < B3.forms.length := lt_of_lt_of_le hsrc hE03.forms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE03.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE03.forms hsrc, htg, hDst_tg, hDst_a1, hDst_a2,
          List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, hfDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩).1, fDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hE03 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      rw [hDst_dec, decodeForm_prefix hE2.terms hE2.forms hWF1.valid.termOk hWF1.valid.formOk f1 hf1_lt,
        hf1_dec, hf2_dec, ht0_eq,
        decodeForm_prefix hE1.terms hE1.forms hWF.valid.termOk hWF.valid.formOk _ h2lt,
        decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [ha1, ha2, ↓reduceDIte, LogicalConnective.HomClass.map_and]
    · -- tag 7: `⋎`
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨⟨ha1, ha2⟩, hch⟩ := hbody
      have h1lt : B.forms[src].a1 < B.forms.length := lt_trans ha1 hsrc
      have h2lt : B.forms[src].a2 < B.forms.length := lt_trans ha2 hsrc
      rw [List.getElem?_eq_getElem h1lt, List.getElem?_eq_getElem h2lt] at hch
      simp only [Bool.and_eq_true, beq_iff_eq] at hch
      obtain ⟨B1, f1, rw1, hE1, hWF1, ⟨hf1_lt, hf1_bv, hf1_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        ih _ ha1 d B hWF htIdx h1lt (hch.1.1.1.trans hbv)
      have h2lt1 : B.forms[src].a2 < B1.forms.length := lt_of_lt_of_le h2lt hE1.forms.length_le
      obtain ⟨B2, f2, rw2, hE2, hWF2, ⟨hf2_lt, hf2_bv, hf2_dec⟩,
        ⟨hrw2_lt, hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst⟩⟩ :=
        ih _ ha2 d B1 hWF1 (htIdx_extends hE1 htIdx) h2lt1
          (by rw [getElem_of_prefix hE1.forms h2lt]; exact hch.1.1.2.trans hbv)
      have hf1_2 : f1 < B2.forms.length := lt_of_lt_of_le hf1_lt hE2.forms.length_le
      have hf1_bv2 : B2.forms[f1].bv = B2.forms[f2].bv := by
        rw [getElem_of_prefix hE2.forms hf1_lt, hf1_bv, hf2_bv]
      have hsp3 := B2.internBinForm_spec hWF2.valid hWF2.canon true hf1_2 hf2_lt hf1_bv2
      rcases h3 : B2.internBinForm true f1 f2 with ⟨B3, fDst⟩
      rw [h3] at hsp3; dsimp only at hsp3
      obtain ⟨hE3, hV3, hC3, _, hr3, _, _, _, hnb3, hfDst, hDst_tg, hDst_a1, hDst_a2, hDst_bv, hDst_dec⟩ := hsp3
      simp only [↓reduceIte] at hDst_tg hDst_dec
      have hf1_bv2_eq : B2.forms[f1].bv = rwBvDst kind d := by rw [getElem_of_prefix hE2.forms hf1_lt]; exact hf1_bv
      rw [hf1_bv2_eq] at hnb3 hDst_bv hDst_dec
      have hE03 : B.Extends B3 := (hE1.trans hE2).trans hE3
      have hWF3 : B3.WellFormed restrict :=
        ⟨hV3, hC3, DAGBuilder.bvBound0_of_new_bv_le_succ hE3 hWF2.bv0
            (le_trans hbvDst_le (Nat.add_le_add_right (hE1.forms.trans hE2.forms).length_le 1)) hnb3,
          DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
      have hsrc3 : src < B3.forms.length := lt_of_lt_of_le hsrc hE03.forms.length_le
      have hrw1_3 : rw1 < B3.rws.length := lt_of_lt_of_le hrw1_lt (hE2.rws.trans hE3.rws).length_le
      have hrw2_3 : rw2 < B3.rws.length := lt_of_lt_of_le hrw2_lt hE3.rws.length_le
      have hrw_ok : rwRecOkRelaxed B3.terms B3.forms
          (B3.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩]) B3.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE03 htIdx),
          List.getElem?_eq_getElem hsrc3, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE03.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE03.forms hsrc, htg, hDst_tg, hDst_a1, hDst_a2,
          List.getElem?_append_left hrw1_3, List.getElem?_eq_getElem hrw1_3,
          List.getElem?_append_left hrw2_3, List.getElem?_eq_getElem hrw2_3,
          getElem_of_prefix (hE2.rws.trans hE3.rws) hrw1_lt, getElem_of_prefix hE3.rws hrw2_lt]
        simp [hk, hsrc3, hfDst, hrw1_3, hrw2_3, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst,
          hrw2_if, hrw2_k, hrw2_t, hrw2_d, hrw2_s, hrw2_dst]
      refine ⟨(B3.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, rw2⟩).1, fDst, B3.rws.length,
        hE03.trans (B3.pushRw_extends _), hpushRw_wf B3 hWF3 hE03 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      have ht0_eq : (if kind == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) =
          (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![]) := by
        split_ifs at htIdx ⊢
        · exact decodeTerm_prefix hE1.terms hWF.valid.termOk 0 tIdx htIdx.1
        · rfl
      rw [hDst_dec, decodeForm_prefix hE2.terms hE2.forms hWF1.valid.termOk hWF1.valid.formOk f1 hf1_lt,
        hf1_dec, hf2_dec, ht0_eq,
        decodeForm_prefix hE1.terms hE1.forms hWF.valid.termOk hWF.valid.formOk _ h2lt,
        decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
      simp only [ha1, ha2, ↓reduceDIte, LogicalConnective.HomClass.map_or]
    · -- tag 8: `∀¹`
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
      obtain ⟨⟨ha1, _⟩, hch⟩ := hbody
      have h1lt : B.forms[src].a1 < B.forms.length := lt_trans ha1 hsrc
      rw [List.getElem?_eq_getElem h1lt] at hch
      simp only [Bool.and_eq_true, beq_iff_eq] at hch
      obtain ⟨B1, fb, rw1, hE1, hWF1, ⟨hfb_lt, hfb_bv, hfb_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        ih _ ha1 (d + 1) B hWF htIdx h1lt (by rw [hch.1, hbv]; rfl)
      have hfb_bv' : B1.forms[fb].bv = rwBvDst kind d + 1 := hfb_bv
      have hsrc_dec : decodeForm B.terms B.forms src (rwBvSrc kind d) =
          ∀¹ (decodeForm B.terms B.forms B.forms[src].a1 (rwBvSrc kind d + 1)) := by
        rw [decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
        simp only [ha1, ↓reduceDIte]
      have hrew_all : ∀¹ (decodeForm B1.terms B1.forms fb (rwBvDst kind d + 1)) =
          rwSem (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![])
            kind d ▹ decodeForm B.terms B.forms src (rwBvSrc kind d) := by
        rw [hsrc_dec, Rewriting.app_all, rwSem_q_eq]; exact congrArg (∀¹ ·) hfb_dec
      have hrank : restrict = true →
          bpRank (if false then ∃¹ (decodeForm B1.terms B1.forms fb (rwBvDst kind d + 1))
                  else ∀¹ (decodeForm B1.terms B1.forms fb (rwBvDst kind d + 1))) ≤ ISIGMA1_RANK_BOUND := by
        intro hr
        simp only [Bool.false_eq_true, ↓reduceIte, hrew_all]
        have hrk_src := formRec_ranks_eq_bpRanks hWF.valid.termOk hWF.valid.formOk src hsrc
        rw [hbv] at hrk_src
        have hB_rk := hWF.valid.rankOk hr _ (List.getElem_mem hsrc)
        have hbp : bpRank (decodeForm B.terms B.forms src (rwBvSrc kind d)) ≤ ISIGMA1_RANK_BOUND := by
          simp only [bpRank, sigRank, piRank, ← hrk_src]; omega
        exact le_trans (bpRank_rew_le _ _) hbp
      have hsp2 := B1.internQuantForm_spec hWF1.valid hWF1.canon false hfb_lt hfb_bv' hrank
      rcases h2 : B1.internQuantForm false fb (rwBvDst kind d) with ⟨B2, fDst⟩
      rw [h2] at hsp2; dsimp only at hsp2
      obtain ⟨hE2, hV2, hC2, _, hr2, _, _, _, hnb2, hfDst, hDst_tg, hDst_a1, _, hDst_bv, hDst_dec⟩ := hsp2
      simp only [Bool.false_eq_true, ↓reduceIte] at hDst_tg hDst_dec
      have hE02 : B.Extends B2 := hE1.trans hE2
      have hWF2 : B2.WellFormed restrict :=
        ⟨hV2, hC2, DAGBuilder.bvBound0_of_new_bv_le_succ hE2 hWF1.bv0
            (le_trans hbvDst_le (Nat.add_le_add_right hE1.forms.length_le 1)) hnb2,
          DAGBuilder.depthBound_of_forms_le hWF1.depth hr2 hE2.forms.length_le⟩
      have hsrc2 : src < B2.forms.length := lt_of_lt_of_le hsrc hE02.forms.length_le
      have hrw1_2 : rw1 < B2.rws.length := lt_of_lt_of_le hrw1_lt hE2.rws.length_le
      have hrw_ok : rwRecOkRelaxed B2.terms B2.forms
          (B2.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, 0⟩]) B2.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE02 htIdx),
          List.getElem?_eq_getElem hsrc2, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE02.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE02.forms hsrc, htg, hDst_tg, hDst_a1,
          List.getElem?_append_left hrw1_2, List.getElem?_eq_getElem hrw1_2,
          getElem_of_prefix hE2.rws hrw1_lt]
        simp [hk, hsrc2, hfDst, hrw1_2, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst]
      refine ⟨(B2.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, 0⟩).1, fDst, B2.rws.length,
        hE02.trans (B2.pushRw_extends _), hpushRw_wf B2 hWF2 hE02 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [hDst_dec, hrew_all]
    · -- tag 9: `∃¹`
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody
      obtain ⟨⟨ha1, _⟩, hch⟩ := hbody
      have h1lt : B.forms[src].a1 < B.forms.length := lt_trans ha1 hsrc
      rw [List.getElem?_eq_getElem h1lt] at hch
      simp only [Bool.and_eq_true, beq_iff_eq] at hch
      obtain ⟨B1, fb, rw1, hE1, hWF1, ⟨hfb_lt, hfb_bv, hfb_dec⟩,
        ⟨hrw1_lt, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst⟩⟩ :=
        ih _ ha1 (d + 1) B hWF htIdx h1lt (by rw [hch.1, hbv]; rfl)
      have hfb_bv' : B1.forms[fb].bv = rwBvDst kind d + 1 := hfb_bv
      have hsrc_dec : decodeForm B.terms B.forms src (rwBvSrc kind d) =
          ∃¹ (decodeForm B.terms B.forms B.forms[src].a1 (rwBvSrc kind d + 1)) := by
        rw [decodeForm_some (List.getElem?_eq_getElem hsrc), htg]
        simp only [ha1, ↓reduceDIte]
      have hrew_exs : ∃¹ (decodeForm B1.terms B1.forms fb (rwBvDst kind d + 1)) =
          rwSem (if kind == 0 then decodeTerm B.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![])
            kind d ▹ decodeForm B.terms B.forms src (rwBvSrc kind d) := by
        rw [hsrc_dec, Rewriting.app_exs, rwSem_q_eq]; exact congrArg (∃¹ ·) hfb_dec
      have hrank : restrict = true →
          bpRank (if true then ∃¹ (decodeForm B1.terms B1.forms fb (rwBvDst kind d + 1))
                  else ∀¹ (decodeForm B1.terms B1.forms fb (rwBvDst kind d + 1))) ≤ ISIGMA1_RANK_BOUND := by
        intro hr
        simp only [↓reduceIte, hrew_exs]
        have hrk_src := formRec_ranks_eq_bpRanks hWF.valid.termOk hWF.valid.formOk src hsrc
        rw [hbv] at hrk_src
        have hB_rk := hWF.valid.rankOk hr _ (List.getElem_mem hsrc)
        have hbp : bpRank (decodeForm B.terms B.forms src (rwBvSrc kind d)) ≤ ISIGMA1_RANK_BOUND := by
          simp only [bpRank, sigRank, piRank, ← hrk_src]; omega
        exact le_trans (bpRank_rew_le _ _) hbp
      have hsp2 := B1.internQuantForm_spec hWF1.valid hWF1.canon true hfb_lt hfb_bv' hrank
      rcases h2 : B1.internQuantForm true fb (rwBvDst kind d) with ⟨B2, fDst⟩
      rw [h2] at hsp2; dsimp only at hsp2
      obtain ⟨hE2, hV2, hC2, _, hr2, _, _, _, hnb2, hfDst, hDst_tg, hDst_a1, _, hDst_bv, hDst_dec⟩ := hsp2
      simp only [↓reduceIte] at hDst_tg hDst_dec
      have hE02 : B.Extends B2 := hE1.trans hE2
      have hWF2 : B2.WellFormed restrict :=
        ⟨hV2, hC2, DAGBuilder.bvBound0_of_new_bv_le_succ hE2 hWF1.bv0
            (le_trans hbvDst_le (Nat.add_le_add_right hE1.forms.length_le 1)) hnb2,
          DAGBuilder.depthBound_of_forms_le hWF1.depth hr2 hE2.forms.length_le⟩
      have hsrc2 : src < B2.forms.length := lt_of_lt_of_le hsrc hE02.forms.length_le
      have hrw1_2 : rw1 < B2.rws.length := lt_of_lt_of_le hrw1_lt hE2.rws.length_le
      have hrw_ok : rwRecOkRelaxed B2.terms B2.forms
          (B2.rws ++ [⟨1, kind, tIdx, d, src, fDst, rw1, 0⟩]) B2.rws.length = true := by
        rw [rwRecOkRelaxed, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        dsimp only
        rw [rwKindOk_true (htIdx_extends hE02 htIdx),
          List.getElem?_eq_getElem hsrc2, List.getElem?_eq_getElem hfDst]
        dsimp only
        rw [rwBvMatch_true (by rw [getElem_of_prefix hE02.forms hsrc]; exact hbv) hDst_bv,
          getElem_of_prefix hE02.forms hsrc, htg, hDst_tg, hDst_a1,
          List.getElem?_append_left hrw1_2, List.getElem?_eq_getElem hrw1_2,
          getElem_of_prefix hE2.rws hrw1_lt]
        simp [hk, hsrc2, hfDst, hrw1_2, hrw1_if, hrw1_k, hrw1_t, hrw1_d, hrw1_s, hrw1_dst]
      refine ⟨(B2.pushRw ⟨1, kind, tIdx, d, src, fDst, rw1, 0⟩).1, fDst, B2.rws.length,
        hE02.trans (B2.pushRw_extends _), hpushRw_wf B2 hWF2 hE02 _ rfl hrw_ok,
        ⟨hfDst, hDst_bv, ?_⟩,
        ⟨by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw], by simp [DAGBuilder.pushRw],
          by simp [DAGBuilder.pushRw]⟩⟩
      dsimp only [DAGBuilder.pushRw]
      rw [hDst_dec, hrew_exs]
    · simp at hbody

/-! #### 5B. First-Order Hilbert Rule Emitters (`AllElim`, `AllDist`, `AllVac`, `PAminus`, `Ind`, `Gen`) -/

lemma DAGBuilder.unwrapAll_of_formAt {restrict : Bool} {B : DAGBuilder}
    (hV : B.Valid restrict) {iAll : ℕ} {φ : ArithmeticSemiformula ℕ 1}
    (hAll : B.FormAt iAll (∀¹ φ)) :
    (B.forms[iAll]'hAll.1).tag = 8 ∧
    ∃ hb : (B.forms[iAll]'hAll.1).a1 < B.forms.length,
      (B.forms[(B.forms[iAll]'hAll.1).a1]'hb).bv = 1 ∧
      decodeForm B.terms B.forms (B.forms[iAll]'hAll.1).a1 1 = φ := by
  obtain ⟨hf, hbv, hdec⟩ := hAll
  have hfs := hV.formOk iAll hf
  rw [formStructOkRelaxed, List.getElem?_eq_getElem hf] at hfs; dsimp only at hfs
  rw [decodeForm_some (List.getElem?_eq_getElem hf)] at hdec
  have htag8 : B.forms[iAll].tag = 8 := by
    rcases ht : B.forms[iAll].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [ht] at hfs hdec
    all_goals first | rfl | cases hdec | split_ifs at hdec
  rw [htag8] at hfs hdec
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfs
  have ha1 : B.forms[iAll].a1 < iAll := hfs.2.1.1
  have hb : B.forms[iAll].a1 < B.forms.length := lt_trans ha1 hf
  have hch := hfs.2.2
  rw [List.getElem?_eq_getElem hb] at hch
  simp only [Bool.and_eq_true, beq_iff_eq] at hch
  simp only [ha1, ↓reduceDIte] at hdec
  exact ⟨htag8, hb, by omega, by cases hdec; rfl⟩

lemma DAGBuilder.exists_deriveAllDist {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP iQ : ℕ} {φ ψ : ArithmeticSemiformula ℕ 1}
    (hP_lt : iP < B.forms.length) (hP_bv : B.forms[iP].bv = 1)
    (hP_dec : decodeForm B.terms B.forms iP 1 = φ)
    (hQ_lt : iQ < B.forms.length) (hQ_bv : B.forms[iQ].bv = 1)
    (hQ_dec : decodeForm B.terms B.forms iQ 1 = ψ)
    (hrPQ : restrict = true → bpRank (∀¹ (φ 🡒 ψ)) ≤ ISIGMA1_RANK_BOUND)
    (hrP : restrict = true → bpRank (∀¹ φ) ≤ ISIGMA1_RANK_BOUND)
    (hrQ : restrict = true → bpRank (∀¹ ψ) ≤ ISIGMA1_RANK_BOUND) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      B'.StepAt s f (∀¹ (φ 🡒 ψ) 🡒 (∀¹ φ 🡒 ∀¹ ψ)) := by
  have hsp := B.deriveAllDist_spec hWF hP_lt hP_bv hP_dec hQ_lt hQ_bv hQ_dec hrPQ hrP hrQ
  rcases h1 : B.deriveAllDist iP iQ with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2.2.2⟩

lemma DAGBuilder.exists_derivePAminus {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {axIdx : ℕ} (hax : axIdx < paMinusAxioms.length) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      B'.StepAt s f (Rew.emb ▹ paMinusAxioms[axIdx]) := by
  have hsp := B.derivePAminus_spec hWF hax
  rcases h1 : B.derivePAminus axIdx with ⟨B1, s, f⟩; rw [h1] at hsp; dsimp only at hsp
  exact ⟨B1, s, f, hsp.1, hsp.2.1, hsp.2.2.2.2.2⟩

lemma DAGBuilder.exists_deriveAllElim {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iAll : ℕ} {φ : ArithmeticSemiformula ℕ 1}
    (hAll : B.FormAt iAll (∀¹ φ)) (t : Semiterm ℒₒᵣ ℕ 0) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f ((∀¹ φ) 🡒 φ/[t]) := by
  have hAll_lt := hAll.1
  obtain ⟨htag8, hb, hb_bv, hb_dec⟩ := B.unwrapAll_of_formAt hWF.valid hAll
  have hsp1 := B.internTerm_spec hWF.valid hWF.canon t
  rcases h1 : B.internTerm t with ⟨B1, tIdx⟩; rw [h1] at hsp1; dsimp only at hsp1
  obtain ⟨hE1, hV1, hC1, hf1, hr1, _, _, htIdx, htIdx_mb, htIdx_dec⟩ := hsp1
  have hWF1 : B1.WellFormed restrict :=
    ⟨hV1, hC1, DAGBuilder.bvBound_of_forms_eq hf1 hWF.bv0,
      DAGBuilder.depthBound_of_forms_le hWF.depth hr1 hE1.forms.length_le⟩
  have hb1 : B.forms[iAll].a1 < B1.forms.length := by rw [hf1]; exact hb
  obtain ⟨B2, iDst, rwIdx, hE2, hWF2, ⟨hiDst, hiDst_bv, hiDst_dec⟩,
    ⟨hrw_lt, hrw_if, hrw_k, _, hrw_d, hrw_s, hrw_dst⟩⟩ :=
    DAGBuilder.exists_addRwForm (kind := 0) (tIdx := tIdx) (by decide) B.forms[iAll].a1 0 B1 hWF1
      (by simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨htIdx, Nat.eq_zero_of_le_zero htIdx_mb⟩)
      hb1 (by rw [getElem_of_prefix hE1.forms hb, hb_bv]; rfl)
  change B2.forms[iDst].bv = 0 at hiDst_bv
  change decodeForm B2.terms B2.forms iDst 0 =
    rwSem (if 0 == 0 then decodeTerm B1.terms 0 tIdx else Semiterm.func Language.ORing.Func.zero ![])
      0 0 ▹ decodeForm B1.terms B1.forms B.forms[iAll].a1 1 at hiDst_dec
  have hE02 : B.Extends B2 := hE1.trans hE2
  have hAll2 := hAll.extends hE02 hWF.valid
  have hsp3 := B2.internImp_spec hWF2.valid hWF2.canon hAll2.1 hiDst (hAll2.2.1.trans hiDst_bv.symm)
  rcases h3 : B2.internImp iAll iDst with ⟨B3, fImp⟩; rw [h3] at hsp3; dsimp only at hsp3
  obtain ⟨hE3, hV3, hC3, _, hr3, _, _, _, hnb3, hfImp, hfImp_bv, hu3, hImp_dec⟩ := hsp3
  rw [hAll2.2.1] at hnb3 hfImp_bv hImp_dec
  have hWF3 : B3.WellFormed restrict :=
    ⟨hV3, hC3, DAGBuilder.bvBound_of_new_bv_eq hE3 hWF2.bv0 hnb3,
      DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
  have hE03 : B.Extends B3 := hE02.trans hE3
  have hrw3 : rwIdx < B3.rws.length := lt_of_lt_of_le hrw_lt hE3.rws.length_le
  have hAll3_lt : iAll < B3.forms.length := lt_of_lt_of_le hAll.1 hE03.forms.length_le
  have hst_ok : stepRecOk restrict ((B3.pushStep ⟨fImp, 4, rwIdx, 0, 0, 0⟩).1.toProof 0) B3.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    rw [List.getElem?_eq_getElem hfImp, hu3, List.getElem?_eq_getElem hrw3]
    dsimp only
    rw [List.getElem?_eq_getElem hAll3_lt, getElem_of_prefix hE03.forms hAll.1,
      getElem_of_prefix hE3.rws hrw_lt]
    simp [hfImp, hfImp_bv, hrw3, htag8, hrw_if, hrw_k, hrw_d, hrw_s, hrw_dst]
  refine ⟨(B3.pushStep ⟨fImp, 4, rwIdx, 0, 0, 0⟩).1, B3.steps.length, fImp,
    hE03.trans (B3.pushStep_extends _),
    B3.pushStep_wellFormed hWF3.valid hWF3.canon hWF3.bv0 hWF3.depth hst_ok,
    by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hfImp, hfImp_bv, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hImp_dec, hAll2.2.2, hiDst_dec]
  simp only [beq_self_eq_true, ↓reduceIte, htIdx_dec, rwSem, rewSubst0]
  rw [decodeForm_prefix hE1.terms hE1.forms hWF.valid.termOk hWF.valid.formOk _ hb, hb_dec]; rfl

lemma DAGBuilder.exists_deriveAllVac {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {iP : ℕ} {φ : Proposition ℒₒᵣ} (hP : B.FormAt iP φ)
    (hr : restrict = true → bpRank (∀¹ (Rew.bShift ▹ φ)) ≤ ISIGMA1_RANK_BOUND) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (φ 🡒 ∀¹ (Rew.bShift ▹ φ)) := by
  obtain ⟨B1, iSh, rwIdx, hE1, hWF1, ⟨hiSh, hiSh_bv, hiSh_dec⟩,
    ⟨hrw_lt, hrw_if, hrw_k, _, hrw_d, hrw_s, hrw_dst⟩⟩ :=
    DAGBuilder.exists_addRwForm (kind := 3) (tIdx := 0) (by decide) iP 0 B hWF rfl hP.1 hP.2.1
  change B1.forms[iSh].bv = 1 at hiSh_bv
  have hiSh_dec' : decodeForm B1.terms B1.forms iSh 1 = Rew.bShift ▹ φ := by
    change decodeForm B1.terms B1.forms iSh 1 = Rew.bShift ▹ decodeForm B.terms B.forms iP 0 at hiSh_dec
    rw [hiSh_dec, hP.2.2]
  have hsp2 := B1.internQuantForm_spec hWF1.valid hWF1.canon false hiSh hiSh_bv
    (by simpa [hiSh_dec'] using hr)
  rcases h2 : B1.internQuantForm false iSh 0 with ⟨B2, iAll⟩; rw [h2] at hsp2; dsimp only at hsp2
  obtain ⟨hE2, hV2, hC2, _, hr2, _, _, _, hnb2, hiAll, hAll_tg, hAll_a1, _, hAll_bv, hAll_dec⟩ := hsp2
  simp only [Bool.false_eq_true, ↓reduceIte] at hAll_tg hAll_dec
  have hE02 : B.Extends B2 := hE1.trans hE2
  have hWF2 : B2.WellFormed restrict :=
    ⟨hV2, hC2, DAGBuilder.bvBound_of_new_bv_eq hE2 hWF1.bv0 hnb2,
      DAGBuilder.depthBound_of_forms_le hWF1.depth hr2 hE2.forms.length_le⟩
  have hP2 := hP.extends hE02 hWF.valid
  have hsp3 := B2.internImp_spec hWF2.valid hWF2.canon hP2.1 hiAll (hP2.2.1.trans hAll_bv.symm)
  rcases h3 : B2.internImp iP iAll with ⟨B3, fImp⟩; rw [h3] at hsp3; dsimp only at hsp3
  obtain ⟨hE3, hV3, hC3, _, hr3, _, _, _, hnb3, hfImp, hfImp_bv, hu3, hImp_dec⟩ := hsp3
  rw [hP2.2.1] at hnb3 hfImp_bv hImp_dec
  have hWF3 : B3.WellFormed restrict :=
    ⟨hV3, hC3, DAGBuilder.bvBound_of_new_bv_eq hE3 hWF2.bv0 hnb3,
      DAGBuilder.depthBound_of_forms_le hWF2.depth hr3 hE3.forms.length_le⟩
  have hE03 : B.Extends B3 := hE02.trans hE3
  have hrw3 : rwIdx < B3.rws.length := lt_of_lt_of_le hrw_lt (hE2.rws.trans hE3.rws).length_le
  have hiAll3 : iAll < B3.forms.length := lt_of_lt_of_le hiAll hE3.forms.length_le
  have hst_ok : stepRecOk restrict ((B3.pushStep ⟨fImp, 6, rwIdx, 0, 0, 0⟩).1.toProof 0) B3.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    rw [List.getElem?_eq_getElem hfImp, hu3, List.getElem?_eq_getElem hrw3]
    dsimp only
    rw [List.getElem?_eq_getElem hiAll3, getElem_of_prefix hE3.forms hiAll,
      getElem_of_prefix (hE2.rws.trans hE3.rws) hrw_lt]
    simp [hfImp, hfImp_bv, hrw3, hAll_tg, hAll_a1, hrw_if, hrw_k, hrw_d, hrw_s, hrw_dst]
  refine ⟨(B3.pushStep ⟨fImp, 6, rwIdx, 0, 0, 0⟩).1, B3.steps.length, fImp,
    hE03.trans (B3.pushStep_extends _),
    B3.pushStep_wellFormed hWF3.valid hWF3.canon hWF3.bv0 hWF3.depth hst_ok,
    by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hfImp, hfImp_bv, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hImp_dec, hP2.2.2, hAll_dec, hiSh_dec']

lemma DAGBuilder.exists_deriveInd {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) (φ : ArithmeticSemiformula ℕ 1)
    (hr : restrict = true → sigRank φ ≤ 1 ∧ piRank φ ≤ 2) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (succInd φ) := by
  have hrAll : restrict = true → bpRank (∀¹ φ) ≤ ISIGMA1_RANK_BOUND := by
    intro h; have ⟨hs, hp⟩ := hr h
    simp only [bpRank, sigRank, piRank, bpRanks] at hs hp ⊢
    unfold ISIGMA1_RANK_BOUND; split_ifs <;> omega
  obtain ⟨B1, iConclAll, hE1, hWF1, hAll1⟩ := B.exists_internForm hWF (∀¹ φ) hrAll
  have hAll1_lt := hAll1.1
  obtain ⟨hConcl_tg, hPhi_lt, hPhi_bv, hPhi_dec⟩ := B1.unwrapAll_of_formAt hWF1.valid hAll1
  let iPhi := B1.forms[iConclAll].a1
  have hsp2 := B1.internTerm_spec hWF1.valid hWF1.canon
    (Semiterm.func Language.ORing.Func.zero ![] : Semiterm ℒₒᵣ ℕ 0)
  rcases h2 : B1.internTerm (Semiterm.func Language.ORing.Func.zero ![] : Semiterm ℒₒᵣ ℕ 0) with ⟨B2, tZero⟩
  rw [h2] at hsp2; dsimp only at hsp2
  obtain ⟨hE2, hV2, hC2, hf2, hr2, _, _, htZero, htZero_mb, htZero_dec⟩ := hsp2
  have htZero_tg : B2.terms[tZero].tag = 0 := by
    have htok := hV2.termOk tZero htZero
    rw [termRecOk, List.getElem?_eq_getElem htZero] at htok
    rw [decodeTerm_some (List.getElem?_eq_getElem htZero)] at htZero_dec
    rcases htg : B2.terms[tZero].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htg] at htok htZero_dec
    · rfl
    · cases htZero_dec
    · simp only [Bool.and_eq_true, beq_iff_eq] at htok; omega
    · cases htZero_dec
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      simp only [htok.1.1, htok.1.2, ↓reduceDIte] at htZero_dec; cases htZero_dec
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      simp only [htok.1.1, htok.1.2, ↓reduceDIte] at htZero_dec; cases htZero_dec
    · simp at htok
  have hWF2 : B2.WellFormed restrict :=
    ⟨hV2, hC2, DAGBuilder.bvBound_of_forms_eq hf2 hWF1.bv0,
      DAGBuilder.depthBound_of_forms_le hWF1.depth hr2 hE2.forms.length_le⟩
  have hPhi2 : iPhi < B2.forms.length := by rw [hf2]; exact hPhi_lt
  obtain ⟨B3, iPhi0, rw0, hE3, hWF3, ⟨hPhi0_lt, hPhi0_bv, hPhi0_dec⟩,
    ⟨hrw0_lt, hrw0_if, hrw0_k, hrw0_t, hrw0_d, hrw0_s, hrw0_dst⟩⟩ :=
    DAGBuilder.exists_addRwForm (kind := 0) (tIdx := tZero) (by decide) iPhi 0 B2 hWF2
      (by simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨htZero, Nat.eq_zero_of_le_zero htZero_mb⟩)
      hPhi2 (by rw [getElem_of_prefix hE2.forms hPhi_lt, hPhi_bv]; rfl)
  change B3.forms[iPhi0].bv = 0 at hPhi0_bv
  change decodeForm B3.terms B3.forms iPhi0 0 =
    rwSem (if 0 == 0 then decodeTerm B2.terms 0 tZero else Semiterm.func Language.ORing.Func.zero ![])
      0 0 ▹ decodeForm B2.terms B2.forms iPhi 1 at hPhi0_dec
  have hPhi3 : iPhi < B3.forms.length := lt_of_lt_of_le hPhi2 hE3.forms.length_le
  obtain ⟨B4, iPhiS, rwS, hE4, hWF4, ⟨hPhiS_lt, hPhiS_bv, hPhiS_dec⟩,
    ⟨hrwS_lt, hrwS_if, hrwS_k, _, hrwS_d, hrwS_s, hrwS_dst⟩⟩ :=
    DAGBuilder.exists_addRwForm (kind := 1) (tIdx := 0) (by decide) iPhi 0 B3 hWF3 rfl hPhi3
      (by rw [getElem_of_prefix (hE2.forms.trans hE3.forms) hPhi_lt, hPhi_bv]; rfl)
  change B4.forms[iPhiS].bv = 1 at hPhiS_bv
  change decodeForm B4.terms B4.forms iPhiS 1 =
    rwSem _ 1 0 ▹ decodeForm B3.terms B3.forms iPhi 1 at hPhiS_dec
  have hPhi4 : iPhi < B4.forms.length := lt_of_lt_of_le hPhi3 hE4.forms.length_le
  have hPhi4_bv : B4.forms[iPhi].bv = 1 := by
    rw [getElem_of_prefix ((hE2.forms.trans hE3.forms).trans hE4.forms) hPhi_lt]; exact hPhi_bv
  have hsp5 := B4.internImp_spec hWF4.valid hWF4.canon hPhi4 hPhiS_lt (hPhi4_bv.trans hPhiS_bv.symm)
  rcases h5 : B4.internImp iPhi iPhiS with ⟨B5, iStepBody⟩; rw [h5] at hsp5; dsimp only at hsp5
  obtain ⟨hE5, hV5, hC5, _, hr5, _, _, _, hnb5, hSB_lt, hSB_bv, hu5, hSB_dec⟩ := hsp5
  rw [hPhi4_bv] at hnb5 hSB_bv hSB_dec
  have hWF5 : B5.WellFormed restrict :=
    ⟨hV5, hC5, DAGBuilder.bvBound0_of_new_bv_le_succ hE5 hWF4.bv0
        (by have := hWF4.bv0 iPhi hPhi4; omega) hnb5,
      DAGBuilder.depthBound_of_forms_le hWF4.depth hr5 hE5.forms.length_le⟩
  have hPhi_dec_all : decodeForm B4.terms B4.forms iPhi 1 = φ := by
    rw [decodeForm_prefix ((hE2.terms.trans hE3.terms).trans hE4.terms)
      ((hE2.forms.trans hE3.forms).trans hE4.forms) hWF1.valid.termOk hWF1.valid.formOk iPhi hPhi_lt]
    exact hPhi_dec
  have hPhiS_dec' : decodeForm B4.terms B4.forms iPhiS 1 =
      Rew.subst ![Semiterm.func Language.ORing.Func.add ![#0, Semiterm.func Language.ORing.Func.one ![]]] ▹ φ := by
    rw [hPhiS_dec]
    simp only [rwSem, rewSubstSucc]
    rw [decodeForm_prefix (hE2.terms.trans hE3.terms) (hE2.forms.trans hE3.forms)
      hWF1.valid.termOk hWF1.valid.formOk iPhi hPhi_lt, hPhi_dec]; rfl
  have hSB_dec' : decodeForm B5.terms B5.forms iStepBody 1 =
      (φ 🡒 (Rew.subst ![Semiterm.func Language.ORing.Func.add ![#0, Semiterm.func Language.ORing.Func.one ![]]] ▹ φ)) := by
    rw [hSB_dec, hPhi_dec_all, hPhiS_dec']
  have hrStepAll : restrict = true →
      bpRank (if false then ∃¹ (decodeForm B5.terms B5.forms iStepBody 1)
              else ∀¹ (decodeForm B5.terms B5.forms iStepBody 1)) ≤ ISIGMA1_RANK_BOUND := by
    intro h
    simp only [Bool.false_eq_true, ↓reduceIte, hSB_dec']
    have ⟨hs, hp⟩ := hr h
    have hS := bpRanks_rew_le (n₂ := 1)
      (Rew.subst ![Semiterm.func Language.ORing.Func.add ![#0, Semiterm.func Language.ORing.Func.one ![]]]) φ
    have hbody_rk : piRank (φ 🡒 (Rew.subst ![Semiterm.func Language.ORing.Func.add
        ![#0, Semiterm.func Language.ORing.Func.one ![]]] ▹ φ)) ≤ 2 := by
      change piRank (∼φ ⋎ _) ≤ 2
      simp only [piRank, sigRank, bpRanks, bpRanks_neg] at hs hp hS ⊢; omega
    simp only [bpRank, sigRank, piRank, bpRanks] at hbody_rk ⊢
    unfold ISIGMA1_RANK_BOUND; split_ifs <;> omega
  have hsp6 := B5.internQuantForm_spec hWF5.valid hWF5.canon false hSB_lt hSB_bv hrStepAll
  rcases h6 : B5.internQuantForm false iStepBody 0 with ⟨B6, iStepAll⟩; rw [h6] at hsp6; dsimp only at hsp6
  obtain ⟨hE6, hV6, hC6, _, hr6, _, _, _, hnb6, hSA_lt, hSA_tg, hSA_a1, _, hSA_bv, hSA_dec⟩ := hsp6
  simp only [Bool.false_eq_true, ↓reduceIte] at hSA_tg hSA_dec
  have hWF6 : B6.WellFormed restrict :=
    ⟨hV6, hC6, DAGBuilder.bvBound_of_new_bv_eq hE6 hWF5.bv0 hnb6,
      DAGBuilder.depthBound_of_forms_le hWF5.depth hr6 hE6.forms.length_le⟩
  have hE16 : B1.Extends B6 := (((hE2.trans hE3).trans hE4).trans hE5).trans hE6
  have hConcl6 := hAll1.extends hE16 hWF1.valid
  have hsp7 := B6.internImp_spec hWF6.valid hWF6.canon hSA_lt hConcl6.1 (hSA_bv.trans hConcl6.2.1.symm)
  rcases h7 : B6.internImp iStepAll iConclAll with ⟨B7, iRHS⟩; rw [h7] at hsp7; dsimp only at hsp7
  obtain ⟨hE7, hV7, hC7, _, hr7, _, _, _, hnb7, hRHS_lt, hRHS_bv, hu7, hRHS_dec⟩ := hsp7
  rw [hSA_bv] at hnb7 hRHS_bv hRHS_dec
  have hWF7 : B7.WellFormed restrict :=
    ⟨hV7, hC7, DAGBuilder.bvBound_of_new_bv_eq hE7 hWF6.bv0 hnb7,
      DAGBuilder.depthBound_of_forms_le hWF6.depth hr7 hE7.forms.length_le⟩
  have hE37 : B3.Extends B7 := ((hE4.trans hE5).trans hE6).trans hE7
  have hPhi0_7 : B7.FormAt iPhi0 (Rew.subst ![Semiterm.func Language.ORing.Func.zero ![]] ▹ φ) := by
    refine (show B3.FormAt iPhi0 _ from ⟨hPhi0_lt, hPhi0_bv, ?_⟩).extends hE37 hWF3.valid
    rw [hPhi0_dec]
    simp only [beq_self_eq_true, ↓reduceIte, htZero_dec, rwSem, rewSubst0]
    rw [decodeForm_prefix hE2.terms hE2.forms hWF1.valid.termOk hWF1.valid.formOk iPhi hPhi_lt, hPhi_dec]; rfl
  have hsp8 := B7.internImp_spec hWF7.valid hWF7.canon hPhi0_7.1 hRHS_lt (hPhi0_7.2.1.trans hRHS_bv.symm)
  rcases h8 : B7.internImp iPhi0 iRHS with ⟨B8, iInd⟩; rw [h8] at hsp8; dsimp only at hsp8
  obtain ⟨hE8, hV8, hC8, _, hr8, _, _, _, hnb8, hInd_lt, hInd_bv, hu8, hInd_dec⟩ := hsp8
  rw [hPhi0_7.2.1] at hnb8 hInd_bv hInd_dec
  have hWF8 : B8.WellFormed restrict :=
    ⟨hV8, hC8, DAGBuilder.bvBound_of_new_bv_eq hE8 hWF7.bv0 hnb8,
      DAGBuilder.depthBound_of_forms_le hWF7.depth hr8 hE8.forms.length_le⟩
  have hE18 : B1.Extends B8 := (hE16.trans hE7).trans hE8
  have hE28 : B2.Extends B8 := ((((hE3.trans hE4).trans hE5).trans hE6).trans hE7).trans hE8
  have hE38 : B3.Extends B8 := hE37.trans hE8
  have hE48 : B4.Extends B8 := ((hE5.trans hE6).trans hE7).trans hE8
  have hE58 : B5.Extends B8 := (hE6.trans hE7).trans hE8
  have hE68 : B6.Extends B8 := hE7.trans hE8
  have hrw0_8 : rw0 < B8.rws.length := lt_of_lt_of_le hrw0_lt hE38.rws.length_le
  have hrwS_8 : rwS < B8.rws.length := lt_of_lt_of_le hrwS_lt hE48.rws.length_le
  have hSA_8 : iStepAll < B8.forms.length := lt_of_lt_of_le hSA_lt hE68.forms.length_le
  have hConcl_8 : iConclAll < B8.forms.length := lt_of_lt_of_le hAll1.1 hE18.forms.length_le
  have hPhi_8 : iPhi < B8.forms.length := lt_of_lt_of_le hPhi_lt hE18.forms.length_le
  have htZero_8 : tZero < B8.terms.length := lt_of_lt_of_le htZero hE28.terms.length_le
  have hu7_8 : unwrapImp B8.forms iRHS = some (iStepAll, iConclAll) :=
    (unwrapImp_prefix hE8.forms hWF7.valid.formOk hRHS_lt).trans hu7
  have hu5_8 : unwrapImp B8.forms iStepBody = some (iPhi, iPhiS) :=
    (unwrapImp_prefix hE58.forms hWF5.valid.formOk hSB_lt).trans hu5
  have hsr_phi : (!restrict || decide (B8.forms[iPhi].sr ≤ 1)) = true := by
    cases restrict
    · rfl
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      rw [getElem_of_prefix hE18.forms hPhi_lt]
      have hrk := formRec_ranks_eq_bpRanks hWF1.valid.termOk hWF1.valid.formOk iPhi hPhi_lt
      rw [hPhi_bv, hPhi_dec] at hrk
      have hrk1 : B1.forms[iPhi].sr = (bpRanks φ).1 := congrArg Prod.fst hrk
      rw [hrk1]
      exact (hr rfl).1
  have hst_ok : stepRecOk restrict ((B8.pushStep ⟨iInd, 8, rw0, rwS, 0, 0⟩).1.toProof 0) B8.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp
    rw [List.getElem?_eq_getElem hInd_lt, hu8, List.getElem?_eq_getElem hrw0_8, List.getElem?_eq_getElem hrwS_8]
    dsimp
    rw [hu7_8]
    dsimp
    rw [List.getElem?_eq_getElem hSA_8, List.getElem?_eq_getElem hConcl_8]
    dsimp
    rw [getElem_of_prefix hE68.forms hSA_lt, getElem_of_prefix hE18.forms hAll1.1,
      hSA_tg, hConcl_tg, hSA_a1, hu5_8,
      getElem_of_prefix hE38.rws hrw0_lt, getElem_of_prefix hE48.rws hrwS_lt,
      hrw0_t, List.getElem?_eq_getElem htZero_8, getElem_of_prefix hE28.terms htZero,
      List.getElem?_eq_getElem hPhi_8]
    dsimp
    rw [htZero_tg]
    simp only [hInd_lt, hInd_bv, hrw0_8, hrwS_8, hrw0_if, hrw0_k, hrw0_d, hrw0_s, hrw0_dst,
      hrwS_if, hrwS_k, hrwS_d, hrwS_s, hrwS_dst, hsr_phi, iPhi,
      decide_true, beq_self_eq_true, Bool.and_self, Bool.or_true]
  refine ⟨(B8.pushStep ⟨iInd, 8, rw0, rwS, 0, 0⟩).1, B8.steps.length, iInd,
    (hE1.trans hE18).trans (B8.pushStep_extends _),
    B8.pushStep_wellFormed hWF8.valid hWF8.canon hWF8.bv0 hWF8.depth hst_ok,
    by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hInd_lt, hInd_bv, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hInd_dec, hPhi0_7.2.2, hRHS_dec, hSA_dec, hSB_dec', hConcl6.2.2, succInd_eq_explicit]
  rfl

lemma DAGBuilder.exists_deriveGen {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {s1 f1 : ℕ} {φ : Proposition ℒₒᵣ}
    (hSt : B.StepAt s1 f1 φ)
    (hr : restrict = true → bpRank (∀¹ (Rew.fix ▹ φ)) ≤ ISIGMA1_RANK_BOUND) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (∀¹ (Rew.fix ▹ φ)) := by
  obtain ⟨B1, fFix, rwIdx, hE1, hWF1, ⟨hfFix, hfFix_bv, hfFix_dec⟩,
    ⟨hrw_lt, hrw_if, hrw_k, _, hrw_d, hrw_s, hrw_dst⟩⟩ :=
    DAGBuilder.exists_addRwForm (kind := 2) (tIdx := 0) (by decide) f1 0 B hWF rfl hSt.2.2.1 hSt.2.2.2.1
  change B1.forms[fFix].bv = 1 at hfFix_bv
  have hfFix_dec' : decodeForm B1.terms B1.forms fFix 1 = Rew.fix ▹ φ := by
    change decodeForm B1.terms B1.forms fFix 1 = Rew.fix ▹ decodeForm B.terms B.forms f1 0 at hfFix_dec
    rw [hfFix_dec, hSt.2.2.2.2]
  have hsp2 := B1.internQuantForm_spec hWF1.valid hWF1.canon false hfFix hfFix_bv
    (by simpa [hfFix_dec'] using hr)
  rcases h2 : B1.internQuantForm false fFix 0 with ⟨B2, fAll⟩; rw [h2] at hsp2; dsimp only at hsp2
  obtain ⟨hE2, hV2, hC2, _, hr2, _, _, _, hnb2, hfAll, hAll_tg, hAll_a1, _, hAll_bv, hAll_dec⟩ := hsp2
  simp only [Bool.false_eq_true, ↓reduceIte] at hAll_tg hAll_dec
  have hE02 : B.Extends B2 := hE1.trans hE2
  have hWF2 : B2.WellFormed restrict :=
    ⟨hV2, hC2, DAGBuilder.bvBound_of_new_bv_eq hE2 hWF1.bv0 hnb2,
      DAGBuilder.depthBound_of_forms_le hWF1.depth hr2 hE2.forms.length_le⟩
  have hs1_2 : s1 < B2.steps.length := lt_of_lt_of_le hSt.1 hE02.steps.length_le
  have hrw2 : rwIdx < B2.rws.length := lt_of_lt_of_le hrw_lt hE2.rws.length_le
  have hst_ok : stepRecOk restrict ((B2.pushStep ⟨fAll, 10, s1, rwIdx, 0, 0⟩).1.toProof 0) B2.steps.length = true := by
    rw [stepRecOk]
    dsimp only [DAGBuilder.pushStep, DAGBuilder.toProof]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    rw [List.getElem?_eq_getElem hfAll,
      List.getElem?_append_left hs1_2, List.getElem?_eq_getElem hs1_2,
      List.getElem?_eq_getElem hrw2,
      getElem_of_prefix hE02.steps hSt.1, getElem_of_prefix hE2.rws hrw_lt]
    simp [hfAll, hAll_bv, hs1_2, hrw2, hAll_tg, hAll_a1, hSt.2.1, hrw_if, hrw_k, hrw_d, hrw_s, hrw_dst]
  refine ⟨(B2.pushStep ⟨fAll, 10, s1, rwIdx, 0, 0⟩).1, B2.steps.length, fAll,
    hE02.trans (B2.pushStep_extends _),
    B2.pushStep_wellFormed hWF2.valid hWF2.canon hWF2.bv0 hWF2.depth hst_ok,
    by simp [DAGBuilder.pushStep], by simp [DAGBuilder.pushStep], hfAll, hAll_bv, ?_⟩
  dsimp only [DAGBuilder.pushStep]
  rw [hAll_dec, hfFix_dec']

/-! #### 5C. Theory Axioms & Cut-Free `LK` Translation -/

private lemma allClosure_fix_comm :
    ∀ {k : ℕ} (θ : ArithmeticSemiformula ℕ k),
      ∀¹* (Rew.fix ▹ θ) = ∀¹ (Rew.fix ▹ (∀¹* θ))
  | 0, _ => rfl
  | k + 1, θ => by
    change ∀¹* (∀¹ (Rew.fix ▹ θ)) = ∀¹ (Rew.fix ▹ (∀¹* (∀¹ θ)))
    have h1 : ∀¹ (Rew.fix ▹ θ) = Rew.fix ▹ (∀¹ θ) := by
      rw [Rewriting.app_all, Rew.q_fix]
    rw [h1]
    exact allClosure_fix_comm (∀¹ θ)

private lemma allClosure_fixitr_succ (m : ℕ) (ψ : Proposition ℒₒᵣ) :
    ∀¹* (Rew.fixitr 0 (m + 1) ▹ ψ) = ∀¹ (Rew.fix ▹ (∀¹* (Rew.fixitr 0 m ▹ ψ))) := by
  rw [Rew.fixitr_succ, TransitiveRewriting.comp_app]
  exact allClosure_fix_comm (Rew.fixitr 0 m ▹ ψ)

private lemma DAGBuilder.exists_deriveUnivCl_succInd {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) (φ : ArithmeticSemiformula ℕ 1)
    (hr : restrict = true → ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 φ) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      B'.StepAt s f (Rew.emb ▹ (succInd φ).univCl) := by
  have hgen : ∀ m : ℕ, ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧
      B'.StepAt s f (∀¹* (Rew.fixitr 0 m ▹ succInd φ)) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨B1, s, f, hE, hWF1, hSt⟩ := B.exists_deriveInd hWF φ
        (fun h => bpRanks_of_prenexSigma1 (hr h))
      exact ⟨B1, s, f, hE, hWF1, by simpa [allClosure] using hSt⟩
    | succ m ih =>
      obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ih
      have hr_m : restrict = true →
          bpRank (∀¹ (Rew.fix ▹ (∀¹* (Rew.fixitr 0 m ▹ succInd φ)))) ≤ ISIGMA1_RANK_BOUND := by
        intro h
        rw [← allClosure_fixitr_succ]
        have ⟨hs, hp⟩ := bpRanks_succInd_of_prenexSigma1 (hr h)
        have hfix := bpRanks_rew_le (Rew.fixitr 0 (m + 1)) (succInd φ)
        have hcl := bpRanks_allClosure_le (Rew.fixitr 0 (m + 1) ▹ succInd φ) (p := 3)
          (by omega) (by omega) (by omega)
        simp only [bpRank]; unfold ISIGMA1_RANK_BOUND; omega
      obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := B1.exists_deriveGen hWF1 hSt1 hr_m
      rw [← allClosure_fixitr_succ] at hSt2
      exact ⟨B2, s2, f2, hE1.trans hE2, hWF2, hSt2⟩
  obtain ⟨B1, s, f, hE, hWF1, hSt⟩ := hgen (succInd φ).fvSup
  refine ⟨B1, s, f, hE, hWF1, ?_⟩
  change B1.StepAt s f ((succInd φ).univCl : Proposition ℒₒᵣ)
  rw [Semiformula.coe_univCl_eq_univCl']
  exact hSt

private lemma DAGBuilder.exists_deriveTheoryAxiom {restrict : Bool} {B : DAGBuilder}
    (hWF : B.WellFormed restrict) {ψ : ArithmeticSentence}
    (hψ : ψ ∈ (if restrict then (𝗜𝚺₁ : ArithmeticTheory) else 𝗣𝗔)) :
    ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (Rew.emb ▹ ψ) := by
  cases restrict with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hψ
    rcases hψ with hpm | hind
    · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ((mem_paMinusAxioms_iff ψ).mpr hpm)
      rw [← hi_eq]
      exact B.exists_derivePAminus hWF hi
    · simp only [InductionScheme, Set.mem_ofPred_eq] at hind
      obtain ⟨φ, _, rfl⟩ := hind
      exact B.exists_deriveUnivCl_succInd hWF φ (by intro h; cases h)
  | true =>
    simp only [↓reduceIte] at hψ
    rcases hψ with hpm | hind
    · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ((mem_paMinusAxioms_iff ψ).mpr hpm)
      rw [← hi_eq]
      exact B.exists_derivePAminus hWF hi
    · simp only [InductionScheme, Set.mem_ofPred_eq] at hind
      obtain ⟨φ, hsig, rfl⟩ := hind
      exact B.exists_deriveUnivCl_succInd hWF φ (fun _ => hsig)

private lemma disjList_shift (L : List (Proposition ℒₒᵣ)) :
    disjList (L.map Rewriting.shift) = Rewriting.shift (disjList L) := by
  induction L with
  | nil => simp [disjList]
  | cons a L ih =>
    simp only [List.map_cons, disjList, LogicalConnective.HomClass.map_or, ih]

private lemma fix_shift_eq_bShift (ψ : Proposition ℒₒᵣ) :
    Rew.fix ▹ (Rewriting.shift ψ) = Rew.bShift ▹ ψ := by
  change Rew.fix ▹ (Rew.shift ▹ ψ) = Rew.bShift ▹ ψ
  rw [← TransitiveRewriting.comp_app]
  refine congrArg (fun ω => ω ▹ ψ) (by
    ext x
    · exact Fin.elim0 x
    · simp [Rew.comp_app])

private lemma fix_free_eq (φ : ArithmeticSemiformula ℕ 1) :
    Rew.fix ▹ (Rewriting.free φ) = φ := by
  change Rew.fix ▹ (Rew.free ▹ φ) = φ
  rw [← TransitiveRewriting.comp_app, Rew.fix_comp_free]
  simp

/-- Translate any cut-free `LK` derivation of sequent `Δ` (with all formulas of `bpRank ≤ R`,
and `R + 1 ≤ 10` when `restrict = true`) into a valid `DAGBuilder` derivation of `disjList L`. -/
private lemma translateCutFreeLK {restrict : Bool} {R : ℕ}
    (hR : restrict = true → R + 1 ≤ ISIGMA1_RANK_BOUND)
    {Δ : LK.Sequent ℒₒᵣ} {d : ⊢ᴸᴷ¹ Δ} (hcf : LK.Derivation.IsCutFree d) :
    ∀ (B : DAGBuilder) (L : List (Proposition ℒₒᵣ)),
      B.WellFormed restrict → (L : Multiset (Proposition ℒₒᵣ)) = Δ →
      (∀ φ ∈ L, bpRank φ ≤ R) →
      ∃ B' s f, B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s f (disjList L) := by
  induction hcf with
  | identity r v =>
    intro B L hWF hL hLrk
    have hrL : restrict = true → ∀ ψ ∈ L, bpRank ψ ≤ ISIGMA1_RANK_BOUND :=
      fun hr ψ hψ => le_trans (hLrk ψ hψ) (by have := hR hr; omega)
    have hrel_mem : Semiformula.rel r v ∈ L := by
      have : Semiformula.rel r v ∈ (L : Multiset _) := by rw [hL]; simp
      exact Multiset.mem_coe.mp this
    have hnrel_mem : Semiformula.nrel r v ∈ L := by
      have : Semiformula.nrel r v ∈ (L : Multiset _) := by rw [hL]; simp
      exact Multiset.mem_coe.mp this
    obtain ⟨B1, iA, hE1, hWF1, hFA⟩ := B.exists_internForm hWF (Semiformula.rel r v)
      (fun hr => by simp [bpRank, sigRank, piRank, bpRanks])
    obtain ⟨B2, sId, fId, hE2, hWF2, hStId⟩ := B1.exists_deriveId hWF1 hFA
    have hStOr : B2.StepAt sId fId (Semiformula.nrel r v ⋎ Semiformula.rel r v) := hStId
    obtain ⟨B3, s1, f1, hE3, hWF3, hSt1⟩ := B2.exists_deriveMemDisj hWF2 hnrel_mem hrL
    obtain ⟨B4, s2, f2, hE4, hWF4, hSt2⟩ := B3.exists_deriveMemDisj hWF3 hrel_mem hrL
    obtain ⟨B5, s3, f3, hE5, hWF5, hSt3⟩ :=
      B4.exists_deriveOrElim hWF4 (hSt1.extends hE4 hWF3.valid) hSt2
    obtain ⟨B6, s, f, hE6, hWF6, _, _, hSt⟩ :=
      B5.exists_deriveMP hWF5 hSt3 (hStOr.extends ((hE3.trans hE4).trans hE5) hWF2.valid)
    exact ⟨B6, s, f, ((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6, hWF6, hSt⟩
  | verum =>
    intro B L hWF hL hLrk
    have hrL : restrict = true → ∀ ψ ∈ L, bpRank ψ ≤ ISIGMA1_RANK_BOUND :=
      fun hr ψ hψ => le_trans (hLrk ψ hψ) (by have := hR hr; omega)
    have htop_mem : (⊤ : Proposition ℒₒᵣ) ∈ L := by
      have : (⊤ : Proposition ℒₒᵣ) ∈ (L : Multiset _) := by rw [hL]; simp
      exact Multiset.mem_coe.mp this
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := B.exists_deriveVerum hWF
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := B1.exists_deriveMemDisj hWF1 htop_mem hrL
    obtain ⟨B3, s, f, hE3, hWF3, _, _, hSt⟩ := B2.exists_deriveMP hWF2 hSt2 (hSt1.extends hE2 hWF1.valid)
    exact ⟨B3, s, f, (hE1.trans hE2).trans hE3, hWF3, hSt⟩
  | @or Γ φ ψ d _ ih =>
    intro B L hWF hL hLrk
    obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep Γ
    have hmem_or : φ ⋎ ψ ∈ L := Multiset.mem_coe.mp (by rw [hL]; simp)
    have hsub_L₀ : ∀ χ ∈ L₀, χ ∈ L := fun χ hχ =>
      Multiset.mem_coe.mp (by rw [hL]; exact Multiset.mem_add.mpr (Or.inl (by rw [← hL₀]; exact Multiset.mem_coe.mpr hχ)))
    have hr_or : bpRank (φ ⋎ ψ) ≤ R := hLrk (φ ⋎ ψ) hmem_or
    have hr_φ : bpRank φ ≤ R := le_trans (bpRank_or_left_le φ ψ) hr_or
    have hr_ψ : bpRank ψ ≤ R := le_trans (bpRank_or_right_le φ ψ) hr_or
    have hL₁_eq : ((φ :: ψ :: L₀ : List _) : Multiset _) = Γ + ⦃φ, ψ⦄ := by
      rw [← hL₀]; exact multiset_coe_cons₂_eq_add φ ψ L₀
    have hL₁_rk : ∀ χ ∈ (φ :: ψ :: L₀), bpRank χ ≤ R := by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact hr_φ
      · rcases List.mem_cons.mp hχ' with rfl | hχ''
        · exact hr_ψ
        · exact hLrk χ (hsub_L₀ χ hχ'')
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ih B (φ :: ψ :: L₀) hWF hL₁_eq hL₁_rk
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := B1.exists_deriveOrAssocL hWF1 hSt1
    have hsub : ∀ χ ∈ ((φ ⋎ ψ) :: L₀), χ ∈ L := by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact hmem_or
      · exact hsub_L₀ χ hχ'
    have hrL : restrict = true → ∀ χ ∈ L, bpRank χ ≤ ISIGMA1_RANK_BOUND :=
      fun hr χ hχ => le_trans (hLrk χ hχ) (by have := hR hr; omega)
    obtain ⟨B3, s3, f3, hE3, hWF3, hSt3⟩ := B2.exists_deriveDisjSubset hWF2 hsub hrL
    obtain ⟨B4, s, f, hE4, hWF4, _, _, hSt⟩ := B3.exists_deriveMP hWF3 hSt3 (hSt2.extends hE3 hWF2.valid)
    exact ⟨B4, s, f, ((hE1.trans hE2).trans hE3).trans hE4, hWF4, hSt⟩
  | @and Γ φ ψ dφ dψ _ _ ihφ ihψ =>
    intro B L hWF hL hLrk
    obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep Γ
    have hmem_and : φ ⋏ ψ ∈ L := Multiset.mem_coe.mp (by rw [hL]; simp)
    have hsub_L₀ : ∀ χ ∈ L₀, χ ∈ L := fun χ hχ =>
      Multiset.mem_coe.mp (by rw [hL]; exact Multiset.mem_add.mpr (Or.inl (by rw [← hL₀]; exact Multiset.mem_coe.mpr hχ)))
    have hr_and : bpRank (φ ⋏ ψ) ≤ R := hLrk (φ ⋏ ψ) hmem_and
    have hr_φ : bpRank φ ≤ R := le_trans (bpRank_and_left_le φ ψ) hr_and
    have hr_ψ : bpRank ψ ≤ R := le_trans (bpRank_and_right_le φ ψ) hr_and
    have h1_eq : ((φ :: L₀ : List _) : Multiset _) = Γ + ⦃φ⦄ := by
      rw [← hL₀]; exact multiset_coe_cons_eq_add φ L₀
    have h2_eq : ((ψ :: L₀ : List _) : Multiset _) = Γ + ⦃ψ⦄ := by
      rw [← hL₀]; exact multiset_coe_cons_eq_add ψ L₀
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ihφ B (φ :: L₀) hWF h1_eq (by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'; exact hr_φ; exact hLrk χ (hsub_L₀ χ hχ'))
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := ihψ B1 (ψ :: L₀) hWF1 h2_eq (by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'; exact hr_ψ; exact hLrk χ (hsub_L₀ χ hχ'))
    obtain ⟨B3, s3, f3, hE3, hWF3, hSt3⟩ :=
      B2.exists_deriveAndDist hWF2 (hSt1.extends hE2 hWF1.valid) hSt2
    have hsub : ∀ χ ∈ ((φ ⋏ ψ) :: L₀), χ ∈ L := by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact hmem_and
      · exact hsub_L₀ χ hχ'
    have hrL : restrict = true → ∀ χ ∈ L, bpRank χ ≤ ISIGMA1_RANK_BOUND :=
      fun hr χ hχ => le_trans (hLrk χ hχ) (by have := hR hr; omega)
    obtain ⟨B4, s4, f4, hE4, hWF4, hSt4⟩ := B3.exists_deriveDisjSubset hWF3 hsub hrL
    obtain ⟨B5, s, f, hE5, hWF5, _, _, hSt⟩ := B4.exists_deriveMP hWF4 hSt4 (hSt3.extends hE4 hWF3.valid)
    exact ⟨B5, s, f, (((hE1.trans hE2).trans hE3).trans hE4).trans hE5, hWF5, hSt⟩
  | @all Γ φ d _ ih =>
    intro B L hWF hL hLrk
    obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep Γ
    have hmem_all : (∀¹ φ) ∈ L := Multiset.mem_coe.mp (by rw [hL]; simp)
    have hsub_L₀ : ∀ χ ∈ L₀, χ ∈ L := fun χ hχ =>
      Multiset.mem_coe.mp (by rw [hL]; exact Multiset.mem_add.mpr (Or.inl (by rw [← hL₀]; exact Multiset.mem_coe.mpr hχ)))
    have hr_all : bpRank (∀¹ φ) ≤ R := hLrk (∀¹ φ) hmem_all
    have hr_φ : bpRank φ ≤ R := by
      have ⟨hs, hp⟩ := bpRanks_all_sub φ
      simp only [bpRank] at hr_all ⊢; omega
    have hr_D : bpRank (disjList L₀) ≤ R := bpRank_disjList_le (fun χ hχ => hLrk χ (hsub_L₀ χ hχ))
    have h1_eq : ((Rewriting.free φ :: L₀.map Rewriting.shift : List _) : Multiset _) =
        Γ⁺ + ⦃Rewriting.free φ⦄ := by
      rw [← hL₀]
      change ((Rewriting.free φ :: L₀.map Rewriting.shift : List _) : Multiset _) =
        (L₀ : Multiset _).map Rewriting.shift + ⦃Rewriting.free φ⦄
      rw [Multiset.map_coe]
      exact multiset_coe_cons_eq_add (Rewriting.free φ) (L₀.map Rewriting.shift)
    have h1_rk : ∀ χ ∈ (Rewriting.free φ :: L₀.map Rewriting.shift), bpRank χ ≤ R := by
      intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact le_trans (bpRank_rew_le _ φ) hr_φ
      · obtain ⟨χ₀, hχ₀, rfl⟩ := List.mem_map.mp hχ'
        exact le_trans (bpRank_rew_le _ χ₀) (hLrk χ₀ (hsub_L₀ χ₀ hχ₀))
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ih B (Rewriting.free φ :: L₀.map Rewriting.shift) hWF h1_eq h1_rk
    change B1.StepAt s1 f1 (Rewriting.free φ ⋎ disjList (L₀.map Rewriting.shift)) at hSt1
    rw [disjList_shift] at hSt1
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := B1.exists_deriveOrSwap hWF1 hSt1
    -- `hSt2 : Rewriting.shift (disjList L₀) ⋎ Rewriting.free φ = ∼(Rewriting.shift (disjList L₀)) 🡒 Rewriting.free φ`
    have hfix_body : Rew.fix ▹ (Rewriting.shift (disjList L₀) ⋎ Rewriting.free φ) =
        ((Rew.bShift ▹ ∼(disjList L₀)) 🡒 φ) := by
      simp only [LogicalConnective.HomClass.map_or, fix_shift_eq_bShift, fix_free_eq]
      change (Rew.bShift ▹ disjList L₀) ⋎ φ = ∼(Rew.bShift ▹ ∼disjList L₀) ⋎ φ
      simp
    have hr_gen : restrict = true →
        bpRank (∀¹ (Rew.fix ▹ (Rewriting.shift (disjList L₀) ⋎ Rewriting.free φ))) ≤ ISIGMA1_RANK_BOUND := by
      intro hr
      rw [hfix_body]
      have hbody : bpRank ((Rew.bShift ▹ ∼disjList L₀) 🡒 φ) ≤ R := by
        rw [bpRank_imp]
        exact max_le (le_trans (bpRank_rew_le _ _) (by rw [bpRank_neg]; exact hr_D)) hr_φ
      have := bpRank_all_le ((Rew.bShift ▹ ∼disjList L₀) 🡒 φ)
      have := hR hr; unfold ISIGMA1_RANK_BOUND at *; omega
    obtain ⟨B3, s3, f3, hE3, hWF3, hSt3⟩ := B2.exists_deriveGen hWF2 hSt2 hr_gen
    rw [hfix_body] at hSt3
    obtain ⟨_, hbody_lt, hbody_bv, hbody_dec⟩ := B3.unwrapAll_of_formAt hWF3.valid hSt3.2.2
    -- Extract the two `bv = 1` subformulas `Rew.bShift ▹ ∼disjList L₀` and `φ` from `B3.forms[f3].a1`
    set iBody := (B3.forms[f3]'hSt3.2.2.1).a1
    have hfs_b := hWF3.valid.formOk iBody hbody_lt
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hbody_lt] at hfs_b; dsimp only at hfs_b
    have hbody_tg7 : B3.forms[iBody].tag = 7 := by
      have hd := hbody_dec
      rw [decodeForm_some (List.getElem?_eq_getElem hbody_lt)] at hd
      change _ = ∼(Rew.bShift ▹ ∼disjList L₀) ⋎ φ at hd
      rcases ht : B3.forms[iBody].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [ht] at hfs_b hd
      all_goals first | rfl | cases hd | split_ifs at hd
    rw [hbody_tg7] at hfs_b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs_b
    have hbl_lt : B3.forms[iBody].a1 < B3.forms.length := lt_trans hfs_b.2.1.1 hbody_lt
    have hbr_lt : B3.forms[iBody].a2 < B3.forms.length := lt_trans hfs_b.2.1.2 hbody_lt
    have hch_b := hfs_b.2.2
    rw [List.getElem?_eq_getElem hbl_lt, List.getElem?_eq_getElem hbr_lt] at hch_b
    simp only [Bool.and_eq_true, beq_iff_eq] at hch_b
    have hbl_dec_eq := hbody_dec
    rw [decodeForm_some (List.getElem?_eq_getElem hbody_lt), hbody_tg7] at hbl_dec_eq
    simp only [hfs_b.2.1.1, hfs_b.2.1.2, ↓reduceDIte] at hbl_dec_eq
    change decodeForm B3.terms B3.forms B3.forms[iBody].a1 1 ⋎
        decodeForm B3.terms B3.forms B3.forms[iBody].a2 1 =
      ∼(Rew.bShift ▹ ∼disjList L₀) ⋎ φ at hbl_dec_eq
    have ⟨hdec_l, hdec_r⟩ :
        decodeForm B3.terms B3.forms B3.forms[iBody].a1 1 = ∼(Rew.bShift ▹ ∼disjList L₀) ∧
        decodeForm B3.terms B3.forms B3.forms[iBody].a2 1 = φ :=
      Semiformula.or.inj hbl_dec_eq
    have hnp_l := formNegOk_props hWF3.valid.negOk hbl_lt
    let iShiftND := B3.forms[B3.forms[iBody].a1].neg
    let iPhi := B3.forms[iBody].a2
    have hShiftND_lt : iShiftND < B3.forms.length := hnp_l.1
    have hShiftND_bv : B3.forms[iShiftND].bv = 1 := hnp_l.2.2.1.trans (hch_b.1.1.1.trans hbody_bv)
    have hShiftND_dec : decodeForm B3.terms B3.forms iShiftND 1 = Rew.bShift ▹ ∼disjList L₀ := by
      rw [decodeForm_neg_eq hWF3.valid.formOk hWF3.valid.negOk _ hbl_lt 1, hdec_l]; simp
    have hPhi_bv : B3.forms[iPhi].bv = 1 := hch_b.1.1.2.trans hbody_bv
    have hr_allND : restrict = true → bpRank (∀¹ (Rew.bShift ▹ ∼disjList L₀)) ≤ ISIGMA1_RANK_BOUND := by
      intro hr
      have h1 : bpRank (Rew.bShift ▹ ∼disjList L₀) ≤ R :=
        le_trans (bpRank_rew_le _ _) (by rw [bpRank_neg]; exact hr_D)
      have h2 := bpRank_all_le (Rew.bShift ▹ ∼disjList L₀)
      have := hR hr; unfold ISIGMA1_RANK_BOUND at *; omega
    obtain ⟨B4, s4, f4, hE4, hWF4, hSt4⟩ := B3.exists_deriveAllDist hWF3 hnp_l.1 hShiftND_bv hShiftND_dec
      hbr_lt hPhi_bv hdec_r
      (by simpa [hfix_body] using hr_gen) hr_allND (fun hr => le_trans hr_all (by have := hR hr; omega))
    obtain ⟨B5, s5, f5, hE5, hWF5, _, _, hSt5⟩ := B4.exists_deriveMP hWF4 hSt4 (hSt3.extends hE4 hWF3.valid)
    obtain ⟨B6, iND, hE6, hWF6, hFND⟩ := B5.exists_internForm hWF5 (∼disjList L₀)
      (fun hr => by rw [bpRank_neg]; exact le_trans hr_D (by have := hR hr; omega))
    obtain ⟨B7, s7, f7, hE7, hWF7, hSt7⟩ := B6.exists_deriveAllVac hWF6 hFND hr_allND
    obtain ⟨B8, s8, f8, hE8, hWF8, hSt8⟩ :=
      B7.exists_deriveComp hWF7 hSt7 (hSt5.extends (hE6.trans hE7) hWF5.valid)
    have hSt8' : B8.StepAt s8 f8 (disjList L₀ ⋎ (∀¹ φ)) := by simpa [imp_neg_eq_or] using hSt8
    obtain ⟨B9, s9, f9, hE9, hWF9, hSt9⟩ := B8.exists_deriveOrSwap hWF8 hSt8'
    have hsub : ∀ χ ∈ ((∀¹ φ) :: L₀), χ ∈ L := by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact hmem_all
      · exact hsub_L₀ χ hχ'
    have hrL : restrict = true → ∀ χ ∈ L, bpRank χ ≤ ISIGMA1_RANK_BOUND :=
      fun hr χ hχ => le_trans (hLrk χ hχ) (by have := hR hr; omega)
    obtain ⟨B10, s10, f10, hE10, hWF10, hSt10⟩ := B9.exists_deriveDisjSubset hWF9 hsub hrL
    obtain ⟨B11, s, f, hE11, hWF11, _, _, hSt⟩ := B10.exists_deriveMP hWF10 hSt10 (hSt9.extends hE10 hWF9.valid)
    exact ⟨B11, s, f, (((((((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6).trans hE7).trans hE8).trans hE9).trans hE10).trans hE11,
      hWF11, hSt⟩
  | @exs Γ φ t d _ ih =>
    intro B L hWF hL hLrk
    obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep Γ
    have hmem_exs : (∃¹ φ) ∈ L := Multiset.mem_coe.mp (by rw [hL]; simp)
    have hsub_L₀ : ∀ χ ∈ L₀, χ ∈ L := fun χ hχ =>
      Multiset.mem_coe.mp (by rw [hL]; exact Multiset.mem_add.mpr (Or.inl (by rw [← hL₀]; exact Multiset.mem_coe.mpr hχ)))
    have hr_exs : bpRank (∃¹ φ) ≤ R := hLrk (∃¹ φ) hmem_exs
    have hr_φ : bpRank φ ≤ R := by
      have ⟨hs, hp⟩ := bpRanks_exs_sub φ
      simp only [bpRank] at hr_exs ⊢; omega
    have hr_sub : bpRank (φ/[t]) ≤ R := le_trans (bpRank_rew_le _ φ) hr_φ
    have h1_eq : ((φ/[t] :: L₀ : List _) : Multiset _) = Γ + ⦃φ/[t]⦄ := by
      rw [← hL₀]; exact multiset_coe_cons_eq_add (φ/[t]) L₀
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ih B (φ/[t] :: L₀) hWF h1_eq (by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'; exact hr_sub; exact hLrk χ (hsub_L₀ χ hχ'))
    -- Derive `φ/[t] 🡒 ∃¹ φ` via `AllElim` on `∀¹ (∼φ)` + `Contra`
    obtain ⟨B2, iAllNeg, hE2, hWF2, hFAllNeg⟩ := B1.exists_internForm hWF1 (∀¹ (∼φ))
      (fun hr => by
        have : ∀¹ (∼φ) = ∼(∃¹ φ) := by simp
        rw [this, bpRank_neg]
        exact le_trans hr_exs (by have := hR hr; omega))
    obtain ⟨B3, s3, f3, hE3, hWF3, hSt3⟩ := B2.exists_deriveAllElim hWF2 hFAllNeg t
    have hSt3' : B3.StepAt s3 f3 (∼(∃¹ φ) 🡒 ∼(φ/[t])) := by simpa using hSt3
    obtain ⟨iNExs, iNSub, _, hFNExs, hFNSub⟩ := B3.unwrapImp_of_formAt hWF3.valid hSt3'.2.2
    have hFExs : B3.FormAt (B3.forms[iNExs]'hFNExs.1).neg (∃¹ φ) := by simpa using hFNExs.neg hWF3.valid
    have hFSub : B3.FormAt (B3.forms[iNSub]'hFNSub.1).neg (φ/[t]) := by simpa using hFNSub.neg hWF3.valid
    obtain ⟨B4, s4, f4, hE4, hWF4, hSt4⟩ := B3.exists_deriveContra hWF3 hFExs hFSub
    obtain ⟨B5, s5, f5, hE5, hWF5, _, _, hSt5⟩ := B4.exists_deriveMP hWF4 hSt4 (hSt3'.extends hE4 hWF3.valid)
    -- Lift `φ/[t] 🡒 ∃¹ φ` over `⋎ disjList L₀`
    have hE15 : B1.Extends B5 := ((hE2.trans hE3).trans hE4).trans hE5
    obtain ⟨B6, iD, hE6, hWF6, hFD⟩ := B5.exists_internForm hWF5 (disjList L₀)
      (fun hr => le_trans (bpRank_disjList_le (fun χ hχ => hLrk χ (hsub_L₀ χ hχ))) (by have := hR hr; omega))
    have hFExs6 := hFExs.extends ((hE4.trans hE5).trans hE6) hWF3.valid
    obtain ⟨B7, s7, f7, hE7, hWF7, hSt7⟩ := B6.exists_deriveDisjIntroL hWF6 hFExs6 hFD
    obtain ⟨B8, s8, f8, hE8, hWF8, hSt8⟩ :=
      B7.exists_deriveDisjIntroR hWF7 (hFExs6.extends hE7 hWF6.valid) (hFD.extends hE7 hWF6.valid)
    obtain ⟨B9, s9, f9, hE9, hWF9, hSt9⟩ :=
      B8.exists_deriveComp hWF8 (hSt5.extends ((hE6.trans hE7).trans hE8) hWF5.valid) (hSt7.extends hE8 hWF7.valid)
    obtain ⟨B10, s10, f10, hE10, hWF10, hSt10⟩ :=
      B9.exists_deriveOrElim hWF9 hSt9 (hSt8.extends hE9 hWF8.valid)
    have hE110 : B1.Extends B10 := ((((hE15.trans hE6).trans hE7).trans hE8).trans hE9).trans hE10
    obtain ⟨B11, s11, f11, hE11, hWF11, _, _, hSt11⟩ :=
      B10.exists_deriveMP hWF10 hSt10 (hSt1.extends hE110 hWF1.valid)
    have hsub : ∀ χ ∈ ((∃¹ φ) :: L₀), χ ∈ L := by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact hmem_exs
      · exact hsub_L₀ χ hχ'
    have hrL : restrict = true → ∀ χ ∈ L, bpRank χ ≤ ISIGMA1_RANK_BOUND :=
      fun hr χ hχ => le_trans (hLrk χ hχ) (by have := hR hr; omega)
    obtain ⟨B12, s12, f12, hE12, hWF12, hSt12⟩ := B11.exists_deriveDisjSubset hWF11 hsub hrL
    obtain ⟨B13, s, f, hE13, hWF13, _, _, hSt⟩ := B12.exists_deriveMP hWF12 hSt12 (hSt11.extends hE12 hWF11.valid)
    exact ⟨B13, s, f, (((hE1.trans hE110).trans hE11).trans hE12).trans hE13, hWF13, hSt⟩
  | @contraction Γ φ d _ ih =>
    intro B L hWF hL hLrk
    obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep Γ
    have hmem_φ : φ ∈ L := Multiset.mem_coe.mp (by rw [hL]; simp)
    have hsub_L₀ : ∀ χ ∈ L₀, χ ∈ L := fun χ hχ =>
      Multiset.mem_coe.mp (by rw [hL]; exact Multiset.mem_add.mpr (Or.inl (by rw [← hL₀]; exact Multiset.mem_coe.mpr hχ)))
    have h1_eq : ((φ :: φ :: L₀ : List _) : Multiset _) = Γ + ⦃φ, φ⦄ := by
      rw [← hL₀]; exact multiset_coe_cons₂_eq_add φ φ L₀
    have hsub : ∀ χ ∈ (φ :: φ :: L₀), χ ∈ L := by
      intro χ hχ; rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact hmem_φ
      · rcases List.mem_cons.mp hχ' with rfl | hχ''
        · exact hmem_φ
        · exact hsub_L₀ χ hχ''
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ih B (φ :: φ :: L₀) hWF h1_eq (fun χ hχ => hLrk χ (hsub χ hχ))
    have hrL : restrict = true → ∀ χ ∈ L, bpRank χ ≤ ISIGMA1_RANK_BOUND :=
      fun hr χ hχ => le_trans (hLrk χ hχ) (by have := hR hr; omega)
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := B1.exists_deriveDisjSubset hWF1 hsub hrL
    obtain ⟨B3, s, f, hE3, hWF3, _, _, hSt⟩ := B2.exists_deriveMP hWF2 hSt2 (hSt1.extends hE2 hWF1.valid)
    exact ⟨B3, s, f, (hE1.trans hE2).trans hE3, hWF3, hSt⟩
  | @weakening Γ φ d _ ih =>
    intro B L hWF hL hLrk
    obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep Γ
    have hsub : ∀ χ ∈ L₀, χ ∈ L := fun χ hχ =>
      Multiset.mem_coe.mp (by rw [hL]; exact Multiset.mem_add.mpr (Or.inl (by rw [← hL₀]; exact Multiset.mem_coe.mpr hχ)))
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := ih B L₀ hWF hL₀ (fun χ hχ => hLrk χ (hsub χ hχ))
    have hrL : restrict = true → ∀ χ ∈ L, bpRank χ ≤ ISIGMA1_RANK_BOUND :=
      fun hr χ hχ => le_trans (hLrk χ hχ) (by have := hR hr; omega)
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := B1.exists_deriveDisjSubset hWF1 hsub hrL
    obtain ⟨B3, s, f, hE3, hWF3, _, _, hSt⟩ := B2.exists_deriveMP hWF2 hSt2 (hSt1.extends hE2 hWF1.valid)
    exact ⟨B3, s, f, (hE1.trans hE2).trans hE3, hWF3, hSt⟩

private lemma DAGBuilder.peelTheoryAxioms {restrict : Bool} {φ : Proposition ℒₒᵣ} :
    ∀ (A : List ArithmeticSentence) (B : DAGBuilder) (s f : ℕ),
      B.WellFormed restrict →
      (∀ ψ ∈ A, ψ ∈ (if restrict then (𝗜𝚺₁ : ArithmeticTheory) else 𝗣𝗔)) →
      B.StepAt s f (disjList (A.map (fun ψ => ∼(Rew.emb ▹ ψ)) ++ [φ])) →
      ∃ B' s' f', B.Extends B' ∧ B'.WellFormed restrict ∧ B'.StepAt s' f' φ
  | [], B, s, f, hWF, _, hSt => by
    simp only [List.map_nil, List.nil_append, disjList] at hSt
    have hSt' : B.StepAt s f (∼φ 🡒 ⊥) := by rwa [imp_neg_eq_or]
    obtain ⟨iNP, _, _, hFNP, _⟩ := B.unwrapImp_of_formAt hWF.valid hSt'.2.2
    have hFP : B.FormAt (B.forms[iNP]'hFNP.1).neg φ := by simpa using hFNP.neg hWF.valid
    obtain ⟨B1, s1, f1, hE1, hWF1, hSt1⟩ := B.exists_deriveId hWF hFP
    obtain ⟨B2, s2, f2, hE2, hWF2, hSt2⟩ := B1.exists_deriveBotElim hWF1 (hFP.extends hE1 hWF.valid)
    obtain ⟨B3, s3, f3, hE3, hWF3, hSt3⟩ :=
      B2.exists_deriveOrElim hWF2 (hSt1.extends hE2 hWF1.valid) hSt2
    obtain ⟨B4, s', f', hE4, hWF4, _, _, hSt'⟩ :=
      B3.exists_deriveMP hWF3 hSt3 (hSt.extends ((hE1.trans hE2).trans hE3) hWF.valid)
    exact ⟨B4, s', f', ((hE1.trans hE2).trans hE3).trans hE4, hWF4, hSt'⟩
  | ψ :: A, B, s, f, hWF, hA, hSt => by
    simp only [List.map_cons, List.cons_append, disjList] at hSt
    have hStImp : B.StepAt s f ((Rew.emb ▹ ψ) 🡒 disjList (A.map (fun χ => ∼(Rew.emb ▹ χ)) ++ [φ])) := hSt
    obtain ⟨B1, sAx, fAx, hE1, hWF1, hStAx⟩ :=
      B.exists_deriveTheoryAxiom hWF (hA ψ (List.mem_cons_self ..))
    obtain ⟨B2, s2, f2, hE2, hWF2, _, _, hSt2⟩ :=
      B1.exists_deriveMP hWF1 (hStImp.extends hE1 hWF.valid) hStAx
    obtain ⟨B3, s', f', hE3, hWF3, hSt'⟩ :=
      DAGBuilder.peelTheoryAxioms A B2 s2 f2 hWF2 (fun χ hχ => hA χ (List.mem_cons_of_mem ψ hχ)) hSt2
    exact ⟨B3, s', f', (hE1.trans hE2).trans hE3, hWF3, hSt'⟩

private lemma complete_dag_core (restrict : Bool) {σ : ArithmeticSentence}
    (hr : restrict = true → bpRank σ ≤ 8)
    (h : (if restrict then (𝗜𝚺₁ : ArithmeticTheory) else 𝗣𝗔) ⊢ σ) :
    ∃ P : PADAGProof, checkDAGCore restrict P σ = true := by
  obtain ⟨Γ, hΓ, ⟨d0⟩⟩ := Theory.Proof.provable_iff.mp h
  obtain ⟨d, hcf⟩ := LK.Derivation.Canonical.hauptsatz d0
  obtain ⟨A, hA⟩ := Quotient.exists_rep Γ
  let L : List (Proposition ℒₒᵣ) := A.map (fun ψ => ∼(Rew.emb ▹ ψ)) ++ [Rew.emb ▹ σ]
  have hL_eq : (L : Multiset (Proposition ℒₒᵣ)) = ⦃(σ : Proposition ℒₒᵣ)⦄ + ∼LK.Sequent.embed Γ := by
    rw [← hA]
    change Multiset.ofList (A.map (fun ψ => ∼(Rew.emb ▹ ψ)) ++ [Rew.emb ▹ σ]) =
      ⦃Rew.emb ▹ σ⦄ + (Multiset.map Rewriting.emb (Multiset.ofList A)).map (∼·)
    rw [← Multiset.coe_add, add_comm, Multiset.map_map, Multiset.map_coe]
    rfl
  let R : ℕ := if restrict then max 4 (bpRank σ) else L.foldr (fun χ m => max (bpRank χ) m) 0
  have hR_bound : restrict = true → R + 1 ≤ ISIGMA1_RANK_BOUND := by
    intro hrt; simp only [R, hrt, ↓reduceIte]
    have := hr hrt; unfold ISIGMA1_RANK_BOUND; omega
  have hL_rk : ∀ χ ∈ L, bpRank χ ≤ R := by
    cases restrict with
    | false =>
      simp only [R, Bool.false_eq_true, ↓reduceIte]
      intro χ hχ
      exact le_foldr_max bpRank L hχ
    | true =>
      simp only [R, ↓reduceIte] at hΓ ⊢
      intro χ hχ
      rcases List.mem_append.mp hχ with h1 | h2
      · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp h1
        have hψΓ : ψ ∈ Γ := by rw [← hA]; exact Multiset.mem_coe.mpr hψ
        have hψT := hΓ ψ hψΓ
        rw [bpRank_neg]
        rcases hψT with hpm | hind
        · have h3 := bpRank_paMinusAxioms ψ ((mem_paMinusAxioms_iff ψ).mpr hpm)
          exact le_trans (le_trans (bpRank_rew_le _ ψ) h3) (by omega)
        · simp only [InductionScheme, Set.mem_ofPred_eq] at hind
          obtain ⟨φ, hsig, rfl⟩ := hind
          have ⟨hs, hp⟩ := bpRanks_univCl_succInd_of_prenexSigma1 hsig
          have : bpRank ((Rew.emb ▹ (succInd φ).univCl) : Proposition ℒₒᵣ) ≤ 4 := by
            exact max_le hs (le_trans hp (by decide))
          exact le_trans this (le_max_left _ _)
      · simp only [List.mem_singleton] at h2
        subst h2
        exact le_trans (bpRank_rew_le _ σ) (le_max_right _ _)
  obtain ⟨B1, s1, f1, _, hWF1, hSt1⟩ :=
    translateCutFreeLK hR_bound hcf {} L (DAGBuilder.wellFormed_empty restrict) hL_eq hL_rk
  obtain ⟨B2, s2, f2, _, hWF2, hSt2⟩ :=
    DAGBuilder.peelTheoryAxioms A B1 s1 f1 hWF1
      (fun ψ hψ => hΓ ψ (by rw [← hA]; exact Multiset.mem_coe.mpr hψ)) hSt1
  obtain ⟨B3, s3, f3, _, hWF3, hpos3, hs3, hSt3⟩ := B2.exists_bringToEnd hWF2 hSt2
  have hlast3 : B3.steps[B3.steps.length - 1].form = f3 := by
    have hget : B3.steps[B3.steps.length - 1] = B3.steps[s3] := by
      have hq : B3.steps[B3.steps.length - 1]? = B3.steps[s3]? := by rw [hs3]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hSt3.1] at hq
      exact Option.some.inj hq
    rw [hget]; exact hSt3.2.1
  have hrσ : restrict = true → bpRank σ ≤ ISIGMA1_RANK_BOUND := by
    intro hrt; have := hr hrt; unfold ISIGMA1_RANK_BOUND; omega
  exact ⟨_, (B3.finishSentence hWF3 hrσ hpos3 hlast3 hSt3.2.2).1⟩

/-! #### 5D. Exported Completeness & Multi-Arity Universal Instantiation Corollaries -/

theorem pa_complete_dag {σ : ArithmeticSentence} (h : 𝗣𝗔 ⊢ σ) :
    ∃ k, proofSearchPA k σ = true := by
  obtain ⟨P, hchk⟩ := complete_dag_core false (by intro h; cases h) h
  exact ⟨dagProofLen P, (proofSearchPA_iff_exists _ _).mpr ⟨P, le_rfl, hchk⟩⟩

theorem proofSearchPA_iff_provable (σ : ArithmeticSentence) :
    (∃ k, proofSearchPA k σ = true) ↔ (𝗣𝗔 ⊢ σ) :=
  ⟨fun ⟨_, hk⟩ => proofSearchPA_sound hk, pa_complete_dag⟩

theorem isigma1_complete_dag {σ : ArithmeticSentence} (hr : bpRank σ ≤ 8) (h : 𝗜𝚺₁ ⊢ σ) :
    ∃ k, proofSearchISigma1 k σ = true := by
  obtain ⟨P, hchk⟩ := complete_dag_core true (fun _ => hr) h
  exact ⟨dagProofLen P, (proofSearchISigma1_iff_exists _ _).mpr ⟨P, le_rfl, hchk⟩⟩

private lemma rew_q_one {ξ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ (n₁ + 1) ξ n₂) :
    ω.q (#(1 : Fin (n₁ + 2))) = Rew.bShift (ω #(0 : Fin (n₁ + 1))) := by
  rw [show (1 : Fin (n₁ + 2)) = Fin.succ 0 from Fin.ext (by simp), Rew.q_bvar_succ]

private lemma rew_q_two {ξ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ (n₁ + 2) ξ n₂) :
    ω.q (#(2 : Fin (n₁ + 3))) = Rew.bShift (ω #(1 : Fin (n₁ + 2))) := by
  rw [show (2 : Fin (n₁ + 3)) = Fin.succ (1 : Fin (n₁ + 2)) from
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 2 < n₁ + 3 by omega)]),
    Rew.q_bvar_succ]

private lemma rew_q_three {ξ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ (n₁ + 3) ξ n₂) :
    ω.q (#(3 : Fin (n₁ + 4))) = Rew.bShift (ω #(2 : Fin (n₁ + 3))) := by
  rw [show (3 : Fin (n₁ + 4)) = Fin.succ (2 : Fin (n₁ + 3)) from
    Fin.ext (by simp [Nat.mod_eq_of_lt (show 3 < n₁ + 4 by omega), Nat.mod_eq_of_lt (show 2 < n₁ + 3 by omega)]),
    Rew.q_bvar_succ]

private lemma subst_bnum2_step1 (φ : ArithmeticSemisentence 2) (b : ℕ) :
    Semiformula.subst (∀¹ φ) ![bnum b] = ∀¹ (Semiformula.subst φ ![#0, bnumAt 1 b]) := by
  change (Rew.subst ![bnum b]) ▹ (∀¹ φ) = ∀¹ ((Rew.subst ![#0, bnumAt 1 b]) ▹ φ)
  rw [Rewriting.app_all]
  refine congrArg (∀¹ ·) (congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp
      · simp [rew_q_one, bnum, bnumAt, rew_bnumAux]
    · exact Empty.elim x))

private lemma subst_bnum2_step2 (φ : ArithmeticSemisentence 2) (a b : ℕ) :
    Semiformula.subst (Semiformula.subst φ ![#0, bnumAt 1 b]) ![bnum a] =
      Semiformula.subst φ ![bnum a, bnum b] := by
  change (Rew.subst ![bnum a]) ▹ ((Rew.subst ![#0, bnumAt 1 b]) ▹ φ) =
    (Rew.subst ![bnum a, bnum b]) ▹ φ
  rw [← TransitiveRewriting.comp_app]
  refine congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp [Rew.comp_app]
      · simp [Rew.comp_app, bnum, bnumAt, rew_bnumAux]
    · exact Empty.elim x)

private lemma subst_bnum3_step1 (φ : ArithmeticSemisentence 3) (e : ℕ) :
    Semiformula.subst (∀¹ ∀¹ φ) ![bnum e] = ∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e]) := by
  change (Rew.subst ![bnum e]) ▹ (∀¹ ∀¹ φ) = ∀¹ ∀¹ ((Rew.subst ![#0, #1, bnumAt 2 e]) ▹ φ)
  rw [Rewriting.app_all, Rewriting.app_all]
  refine congrArg (fun θ => ∀¹ ∀¹ θ) (congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp
      · simp [rew_q_one]
      · simp [rew_q_two, rew_q_one, bnum, bnumAt, rew_bnumAux]
    · exact Empty.elim x))

private lemma subst_bnum3_step2 (φ : ArithmeticSemisentence 3) (b e : ℕ) :
    Semiformula.subst (∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e])) ![bnum b] =
      ∀¹ (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e]) := by
  change (Rew.subst ![bnum b]) ▹ (∀¹ ((Rew.subst ![#0, #1, bnumAt 2 e]) ▹ φ)) =
    ∀¹ ((Rew.subst ![#0, bnumAt 1 b, bnumAt 1 e]) ▹ φ)
  rw [Rewriting.app_all, ← TransitiveRewriting.comp_app]
  refine congrArg (∀¹ ·) (congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp [Rew.comp_app]
      · simp [Rew.comp_app, rew_q_one, bnum, bnumAt, rew_bnumAux]
      · simp [Rew.comp_app, bnumAt, rew_bnumAux]
    · exact Empty.elim x))

private lemma subst_bnum3_step3 (φ : ArithmeticSemisentence 3) (a b e : ℕ) :
    Semiformula.subst (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e]) ![bnum a] =
      Semiformula.subst φ ![bnum a, bnum b, bnum e] := by
  change (Rew.subst ![bnum a]) ▹ ((Rew.subst ![#0, bnumAt 1 b, bnumAt 1 e]) ▹ φ) =
    (Rew.subst ![bnum a, bnum b, bnum e]) ▹ φ
  rw [← TransitiveRewriting.comp_app]
  refine congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp [Rew.comp_app]
      · simp [Rew.comp_app, bnum, bnumAt, rew_bnumAux]
      · simp [Rew.comp_app, bnum, bnumAt, rew_bnumAux]
    · exact Empty.elim x)

private lemma subst_bnum4_step1 (φ : ArithmeticSemisentence 4) (f : ℕ) :
    Semiformula.subst (∀¹ ∀¹ ∀¹ φ) ![bnum f] =
      ∀¹ ∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f]) := by
  change (Rew.subst ![bnum f]) ▹ (∀¹ ∀¹ ∀¹ φ) =
    ∀¹ ∀¹ ∀¹ ((Rew.subst ![#0, #1, #2, bnumAt 3 f]) ▹ φ)
  rw [Rewriting.app_all, Rewriting.app_all, Rewriting.app_all]
  refine congrArg (fun θ => ∀¹ ∀¹ ∀¹ θ) (congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp
      · simp [rew_q_one]
      · simp [rew_q_two, rew_q_one]
      · simp [rew_q_three, rew_q_two, rew_q_one, bnum, bnumAt, rew_bnumAux]
    · exact Empty.elim x))

private lemma subst_bnum4_step2 (φ : ArithmeticSemisentence 4) (e f : ℕ) :
    Semiformula.subst (∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f])) ![bnum e] =
      ∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f]) := by
  change (Rew.subst ![bnum e]) ▹ (∀¹ ∀¹ ((Rew.subst ![#0, #1, #2, bnumAt 3 f]) ▹ φ)) =
    ∀¹ ∀¹ ((Rew.subst ![#0, #1, bnumAt 2 e, bnumAt 2 f]) ▹ φ)
  rw [Rewriting.app_all, Rewriting.app_all, ← TransitiveRewriting.comp_app]
  refine congrArg (fun θ => ∀¹ ∀¹ θ) (congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp [Rew.comp_app]
      · simp [Rew.comp_app, rew_q_one]
      · simp [Rew.comp_app, rew_q_two, rew_q_one, bnum, bnumAt, rew_bnumAux]
      · simp [Rew.comp_app, bnumAt, rew_bnumAux]
    · exact Empty.elim x))

private lemma subst_bnum4_step3 (φ : ArithmeticSemisentence 4) (b e f : ℕ) :
    Semiformula.subst (∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f])) ![bnum b] =
      ∀¹ (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f]) := by
  change (Rew.subst ![bnum b]) ▹ (∀¹ ((Rew.subst ![#0, #1, bnumAt 2 e, bnumAt 2 f]) ▹ φ)) =
    ∀¹ ((Rew.subst ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f]) ▹ φ)
  rw [Rewriting.app_all, ← TransitiveRewriting.comp_app]
  refine congrArg (∀¹ ·) (congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp [Rew.comp_app]
      · simp [Rew.comp_app, rew_q_one, bnum, bnumAt, rew_bnumAux]
      · simp [Rew.comp_app, bnumAt, rew_bnumAux]
      · simp [Rew.comp_app, bnumAt, rew_bnumAux]
    · exact Empty.elim x))

private lemma subst_bnum4_step4 (φ : ArithmeticSemisentence 4) (a b e f : ℕ) :
    Semiformula.subst (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f]) ![bnum a] =
      Semiformula.subst φ ![bnum a, bnum b, bnum e, bnum f] := by
  change (Rew.subst ![bnum a]) ▹ ((Rew.subst ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f]) ▹ φ) =
    (Rew.subst ![bnum a, bnum b, bnum e, bnum f]) ▹ φ
  rw [← TransitiveRewriting.comp_app]
  refine congrArg (fun ω => ω ▹ φ) (by
    ext x
    · fin_cases x
      · simp [Rew.comp_app]
      · simp [Rew.comp_app, bnum, bnumAt, rew_bnumAux]
      · simp [Rew.comp_app, bnum, bnumAt, rew_bnumAux]
      · simp [Rew.comp_app, bnum, bnumAt, rew_bnumAux]
    · exact Empty.elim x)

theorem proofSearchPA_univ_inst_1 {φ : ArithmeticSemisentence 1} (h : 𝗣𝗔 ⊢ ∀¹ φ) :
    ∃ c d, ∀ n, proofSearchPA (c + d * Nat.log2 n) (Semiformula.subst φ ![bnum n]) = true := by
  obtain ⟨P0, hP0⟩ := complete_dag_core false (by intro h; cases h) h
  let Lφ := (toksOfForm φ).length
  refine ⟨dagProofLen P0 + 5 * Lφ + 5, 6 * Lφ + 4, fun n => ?_⟩
  obtain ⟨P1, hlen1, hchk1⟩ := checkDAGCore_all_elim_bnum_sharp hP0 n
  have hsub := sentTokLen_subst_bnum1 φ n
  refine (proofSearchPA_iff_exists _ _).mpr ⟨P1, ?_, hchk1⟩
  have : Lφ * (6 * Nat.log2 n + 1) = 6 * Lφ * Nat.log2 n + Lφ := by ring
  have : (6 * Lφ + 4) * Nat.log2 n = 6 * Lφ * Nat.log2 n + 4 * Nat.log2 n := by ring
  dsimp only [Lφ] at *
  omega

theorem proofSearchISigma1_univ_inst_1 {φ : ArithmeticSemisentence 1}
    (hr : bpRank (∀¹ φ) ≤ 8) (h : 𝗜𝚺₁ ⊢ ∀¹ φ) :
    ∃ c d, ∀ n, proofSearchISigma1 (c + d * Nat.log2 n) (Semiformula.subst φ ![bnum n]) = true := by
  obtain ⟨P0, hP0⟩ := complete_dag_core true (fun _ => hr) h
  let Lφ := (toksOfForm φ).length
  refine ⟨dagProofLen P0 + 5 * Lφ + 5, 6 * Lφ + 4, fun n => ?_⟩
  obtain ⟨P1, hlen1, hchk1⟩ := checkDAGCore_all_elim_bnum_sharp hP0 n
  have hsub := sentTokLen_subst_bnum1 φ n
  refine (proofSearchISigma1_iff_exists _ _).mpr ⟨P1, ?_, hchk1⟩
  have : Lφ * (6 * Nat.log2 n + 1) = 6 * Lφ * Nat.log2 n + Lφ := by ring
  have : (6 * Lφ + 4) * Nat.log2 n = 6 * Lφ * Nat.log2 n + 4 * Nat.log2 n := by ring
  dsimp only [Lφ] at *
  omega

theorem proofSearchISigma1_univ_inst_2 {φ : ArithmeticSemisentence 2}
    (hr : bpRank (∀¹ ∀¹ φ) ≤ 8) (h : 𝗜𝚺₁ ⊢ ∀¹ ∀¹ φ) :
    ∃ c d, ∀ a b,
      proofSearchISigma1 (c + d * (Nat.log2 a + Nat.log2 b))
        (Semiformula.subst φ ![bnum a, bnum b]) = true := by
  obtain ⟨P0, hP0⟩ := complete_dag_core true (fun _ => hr) h
  let Lφ := (toksOfForm φ).length
  refine ⟨dagProofLen P0 + 11 * Lφ + 15, 36 * Lφ + 4, fun a b => ?_⟩
  obtain ⟨P1, hlen1, hchk1⟩ := checkDAGCore_all_elim_bnum_sharp hP0 b
  rw [subst_bnum2_step1] at hchk1 hlen1
  obtain ⟨P2, hlen2, hchk2⟩ := checkDAGCore_all_elim_bnum_sharp hchk1 a
  rw [subst_bnum2_step2] at hchk2 hlen2
  refine (proofSearchISigma1_iff_exists _ _).mpr ⟨P2, ?_, hchk2⟩
  have ht0 : (toksOfForm (∀¹ φ)).length = Lφ + 1 := by simp [toksOfForm, Lφ]
  have ht1 : (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b])).length ≤ Lφ * (6 * Nat.log2 b + 1) :=
    tokLen_subst_bnum_tail1 φ b
  have hs1 : sentTokLen (∀¹ (Semiformula.subst φ ![#0, bnumAt 1 b])) =
      (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b])).length + 1 := by
    simp [sentTokLen, toksOfForm]
  have hs2 : sentTokLen (Semiformula.subst φ ![bnum a, bnum b]) ≤ Lφ * (6 * Nat.log2 a + 6 * Nat.log2 b + 2) :=
    sentTokLen_subst_bnum2 φ a b
  nlinarith

theorem proofSearchISigma1_univ_inst_3 {φ : ArithmeticSemisentence 3}
    (hr : bpRank (∀¹ ∀¹ ∀¹ φ) ≤ 8) (h : 𝗜𝚺₁ ⊢ ∀¹ ∀¹ ∀¹ φ) :
    ∃ c d, ∀ a b e,
      proofSearchISigma1 (c + d * (Nat.log2 a + Nat.log2 b + Nat.log2 e))
        (Semiformula.subst φ ![bnum a, bnum b, bnum e]) = true := by
  obtain ⟨P0, hP0⟩ := complete_dag_core true (fun _ => hr) h
  let Lφ := (toksOfForm φ).length
  refine ⟨dagProofLen P0 + 22 * Lφ + 30, 66 * Lφ + 4, fun a b e => ?_⟩
  obtain ⟨P1, hlen1, hchk1⟩ := checkDAGCore_all_elim_bnum_sharp hP0 e
  rw [subst_bnum3_step1] at hchk1 hlen1
  obtain ⟨P2, hlen2, hchk2⟩ := checkDAGCore_all_elim_bnum_sharp hchk1 b
  rw [subst_bnum3_step2] at hchk2 hlen2
  obtain ⟨P3, hlen3, hchk3⟩ := checkDAGCore_all_elim_bnum_sharp hchk2 a
  rw [subst_bnum3_step3] at hchk3 hlen3
  refine (proofSearchISigma1_iff_exists _ _).mpr ⟨P3, ?_, hchk3⟩
  have ht0 : (toksOfForm (∀¹ ∀¹ φ)).length = Lφ + 2 := by simp [toksOfForm, Lφ]
  have ht1 : (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e])).length ≤ Lφ * (6 * Nat.log2 e + 1) :=
    tokLen_subst_bnum3_step1 φ e
  have ht1a : (toksOfForm (∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e]))).length =
      (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e])).length + 1 := by
    simp [toksOfForm]
  have hs1 : sentTokLen (∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e])) =
      (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e])).length + 2 := by
    simp [sentTokLen, toksOfForm]
  have ht2 : (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e])).length ≤
      Lφ * (6 * Nat.log2 b + 6 * Nat.log2 e + 2) :=
    tokLen_subst_bnum3_step2 φ b e
  have hs2 : sentTokLen (∀¹ (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e])) =
      (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e])).length + 1 := by
    simp [sentTokLen, toksOfForm]
  have hs3 : sentTokLen (Semiformula.subst φ ![bnum a, bnum b, bnum e]) ≤
      Lφ * (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 3) :=
    sentTokLen_subst_bnum3 φ a b e
  have hmul1 : Lφ * (6 * Nat.log2 e + 1) = 6 * (Lφ * Nat.log2 e) + Lφ := by ring
  have hmul2 : Lφ * (6 * Nat.log2 b + 6 * Nat.log2 e + 2) =
      6 * (Lφ * Nat.log2 b) + 6 * (Lφ * Nat.log2 e) + 2 * Lφ := by ring
  have hmul3 : Lφ * (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 3) =
      6 * (Lφ * Nat.log2 a) + 6 * (Lφ * Nat.log2 b) + 6 * (Lφ * Nat.log2 e) + 3 * Lφ := by ring
  have hmulR : (66 * Lφ + 4) * (Nat.log2 a + Nat.log2 b + Nat.log2 e) =
      66 * (Lφ * Nat.log2 a) + 66 * (Lφ * Nat.log2 b) + 66 * (Lφ * Nat.log2 e) +
      4 * Nat.log2 a + 4 * Nat.log2 b + 4 * Nat.log2 e := by ring
  omega

theorem proofSearchISigma1_univ_inst_4 {φ : ArithmeticSemisentence 4}
    (hr : bpRank (∀¹ ∀¹ ∀¹ ∀¹ φ) ≤ 8) (h : 𝗜𝚺₁ ⊢ ∀¹ ∀¹ ∀¹ ∀¹ φ) :
    ∃ c d, ∀ a b e f,
      proofSearchISigma1 (c + d * (Nat.log2 a + Nat.log2 b + Nat.log2 e + Nat.log2 f))
        (Semiformula.subst φ ![bnum a, bnum b, bnum e, bnum f]) = true := by
  obtain ⟨P0, hP0⟩ := complete_dag_core true (fun _ => hr) h
  let Lφ := (toksOfForm φ).length
  refine ⟨dagProofLen P0 + 38 * Lφ + 50, 96 * Lφ + 4, fun a b e f => ?_⟩
  obtain ⟨P1, hlen1, hchk1⟩ := checkDAGCore_all_elim_bnum_sharp hP0 f
  rw [subst_bnum4_step1] at hchk1 hlen1
  obtain ⟨P2, hlen2, hchk2⟩ := checkDAGCore_all_elim_bnum_sharp hchk1 e
  rw [subst_bnum4_step2] at hchk2 hlen2
  obtain ⟨P3, hlen3, hchk3⟩ := checkDAGCore_all_elim_bnum_sharp hchk2 b
  rw [subst_bnum4_step3] at hchk3 hlen3
  obtain ⟨P4, hlen4, hchk4⟩ := checkDAGCore_all_elim_bnum_sharp hchk3 a
  rw [subst_bnum4_step4] at hchk4 hlen4
  refine (proofSearchISigma1_iff_exists _ _).mpr ⟨P4, ?_, hchk4⟩
  have ht0 : (toksOfForm (∀¹ ∀¹ ∀¹ φ)).length = Lφ + 3 := by simp [toksOfForm, Lφ]
  have ht1 : (toksOfForm (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f])).length ≤ Lφ * (6 * Nat.log2 f + 1) :=
    tokLen_subst_bnum4_step1 φ f
  have ht1a : (toksOfForm (∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f]))).length =
      (toksOfForm (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f])).length + 2 := by
    simp [toksOfForm]
  have hs1 : sentTokLen (∀¹ ∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f])) =
      (toksOfForm (Semiformula.subst φ ![#0, #1, #2, bnumAt 3 f])).length + 3 := by
    simp [sentTokLen, toksOfForm]
  have ht2 : (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f])).length ≤
      Lφ * (6 * Nat.log2 e + 6 * Nat.log2 f + 2) :=
    tokLen_subst_bnum4_step2 φ e f
  have ht2a : (toksOfForm (∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f]))).length =
      (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f])).length + 1 := by
    simp [toksOfForm]
  have hs2 : sentTokLen (∀¹ ∀¹ (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f])) =
      (toksOfForm (Semiformula.subst φ ![#0, #1, bnumAt 2 e, bnumAt 2 f])).length + 2 := by
    simp [sentTokLen, toksOfForm]
  have ht3 : (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f])).length ≤
      Lφ * (6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 3) :=
    tokLen_subst_bnum4_step3 φ b e f
  have hs3 : sentTokLen (∀¹ (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f])) =
      (toksOfForm (Semiformula.subst φ ![#0, bnumAt 1 b, bnumAt 1 e, bnumAt 1 f])).length + 1 := by
    simp [sentTokLen, toksOfForm]
  have hs4 : sentTokLen (Semiformula.subst φ ![bnum a, bnum b, bnum e, bnum f]) ≤
      Lφ * (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 4) :=
    sentTokLen_subst_bnum4 φ a b e f
  have hmul1 : Lφ * (6 * Nat.log2 f + 1) = 6 * (Lφ * Nat.log2 f) + Lφ := by ring
  have hmul2 : Lφ * (6 * Nat.log2 e + 6 * Nat.log2 f + 2) =
      6 * (Lφ * Nat.log2 e) + 6 * (Lφ * Nat.log2 f) + 2 * Lφ := by ring
  have hmul3 : Lφ * (6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 3) =
      6 * (Lφ * Nat.log2 b) + 6 * (Lφ * Nat.log2 e) + 6 * (Lφ * Nat.log2 f) + 3 * Lφ := by ring
  have hmul4 : Lφ * (6 * Nat.log2 a + 6 * Nat.log2 b + 6 * Nat.log2 e + 6 * Nat.log2 f + 4) =
      6 * (Lφ * Nat.log2 a) + 6 * (Lφ * Nat.log2 b) + 6 * (Lφ * Nat.log2 e) +
      6 * (Lφ * Nat.log2 f) + 4 * Lφ := by ring
  have hmulR : (96 * Lφ + 4) * (Nat.log2 a + Nat.log2 b + Nat.log2 e + Nat.log2 f) =
      96 * (Lφ * Nat.log2 a) + 96 * (Lφ * Nat.log2 b) + 96 * (Lφ * Nat.log2 e) +
      96 * (Lφ * Nat.log2 f) + 4 * Nat.log2 a + 4 * Nat.log2 b + 4 * Nat.log2 e + 4 * Nat.log2 f := by ring
  omega

end SOA.Logic.ArithPA
