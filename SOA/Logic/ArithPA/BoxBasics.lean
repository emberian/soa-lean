import SOA.Logic.ArithPA.DAGComplete
import SOA.Logic.ArithPA.ConISigma1
import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

set_option autoImplicit false

/-!
# Short proofs about bounded provability at binary numerals

`boxPA k σ` and `boxISigma1 k σ` are sentences about the numerals `bnum k` and
`bnum (sentCode σ)`.  This file turns facts that hold in every model of `𝗜𝚺₁` into DAG proofs
whose length is polynomial in the bit lengths of the numerals involved.

* `isigma1_inst_of_models`: a semisentence of ranks at most `(8, 7)` that holds in every model of `𝗜𝚺₁` has,
  for every tuple of numerals, a proof of length linear in the sum of their bit lengths.
* `pa_proves_con_isigma1DAG`: `𝗣𝗔` proves `∼ boxISigma1 k ⊥` in length `O(log k)`.
* `isigma1_bnum_add`: `bnum a + bnum b + c = bnum (a + b + c)` for a carry `c ≤ 1`.
* `isigma1_appendDual`: the code of `φ 🡒 ψ` is computed from the codes of `φ` and `ψ`.
* `isigma1_box_embed`, `isigma1_box_efq`, `isigma1_box_mono`, `isigma1_box_dist`: the
  box laws for both systems (`boxOf true = boxISigma1`, `boxOf false = boxPA`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SOA.Logic.BoundedLob (log2_mono log2_add_le)

/-! ### 1. Instantiating a universally closed semisentence at numerals -/

/-- `φ` with the binary numerals of `v` substituted for its bound variables. -/
def instNum {m : ℕ} (φ : ArithmeticSemisentence m) (v : Fin m → ℕ) : ArithmeticSentence :=
  Semiformula.subst φ fun i => bnum (v i)

/-- Total bit length of a tuple of numbers. -/
def logSum {m : ℕ} (v : Fin m → ℕ) : ℕ := ∑ i, Nat.log2 (v i)

lemma logSum_succ {m : ℕ} (v : Fin (m + 1) → ℕ) :
    logSum v = Nat.log2 (v 0) + logSum fun i => v i.succ := by
  simp [logSum, Fin.sum_univ_succ]

lemma subst_subst {k l m : ℕ} (φ : ArithmeticSemisentence k)
    (w : Fin k → ClosedSemiterm ℒₒᵣ l) (v : Fin l → ClosedSemiterm ℒₒᵣ m) :
    Semiformula.subst (Semiformula.subst φ w) v =
      Semiformula.subst φ fun i => Rew.subst v (w i) := by
  simp [Semiformula.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst,
    Function.comp_def]

lemma instNum_subst {k m : ℕ} (φ : ArithmeticSemisentence k)
    (w : Fin k → ClosedSemiterm ℒₒᵣ m) (v : Fin m → ℕ) :
    instNum (Semiformula.subst φ w) v =
      Semiformula.subst φ fun i => Rew.subst (fun j => bnum (v j)) (w i) :=
  subst_subst φ w _

@[simp] lemma instNum_imp {m : ℕ} (φ ψ : ArithmeticSemisentence m) (v : Fin m → ℕ) :
    instNum (φ 🡒 ψ) v = (instNum φ v 🡒 instNum ψ v) := by
  simp [instNum, Semiformula.subst]

lemma instNum_all {m : ℕ} (φ : ArithmeticSemisentence (m + 1)) (u : Fin m → ℕ) :
    instNum (∀¹ φ) u = ∀¹ (Semiformula.subst φ (#0 :> fun i => bnumAt 1 (u i))) := by
  have hv : ((#0 : ClosedSemiterm ℒₒᵣ 1) :> ⇑Rew.bShift ∘ fun i => bnum (u i)) =
      (#0 :> fun i => bnumAt 1 (u i)) := by
    funext i
    cases i using Fin.cases <;> simp [bnum, rew_bnumAux]
  simp only [instNum, Semiformula.subst, Rewriting.app_all, Rew.q_subst, hv]

lemma instNum_cons {m : ℕ} (φ : ArithmeticSemisentence (m + 1)) (v : Fin (m + 1) → ℕ) :
    Semiformula.subst (Semiformula.subst φ (#0 :> fun i => bnumAt 1 (v i.succ))) ![bnum (v 0)] =
      instNum φ v := by
  rw [subst_subst, instNum]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [bnum, rew_bnumAux]

lemma log2_le_logSum {m : ℕ} (v : Fin m → ℕ) (i : Fin m) : Nat.log2 (v i) ≤ logSum v :=
  Finset.single_le_sum (f := fun i => Nat.log2 (v i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

lemma sentTokLen_instNum_le {m : ℕ} (φ : ArithmeticSemisentence m) (v : Fin m → ℕ) :
    sentTokLen (instNum φ v) ≤ (toksOfForm φ).length * (6 * logSum v + 1) :=
  tokLen_form_subst_of_isBnumSubst φ (by omega) fun i =>
    Or.inr ⟨v i, rfl, (bnum_tokLen_le (v i)).trans (by have := log2_le_logSum v i; omega)⟩

/-- Instantiating all `m` quantifiers of `∀¹* φ` at numerals costs a number of proof lines that
is linear in the total bit length of the numerals. -/
theorem checkDAGCore_inst {restrict : Bool} :
    ∀ (m : ℕ) (φ : ArithmeticSemisentence m) {P : PADAGProof},
      checkDAGCore restrict P (∀¹* φ) = true → ∀ v : Fin m → ℕ,
        ∃ P' : PADAGProof,
          dagProofLen P' ≤ dagProofLen P +
            m * (5 * ((toksOfForm φ).length + m) + 5) * (6 * logSum v + 1) ∧
          checkDAGCore restrict P' (instNum φ v) = true
  | 0, φ, P, hP, v => by
    have h0 : instNum φ v = φ := by
      show Rew.subst _ ▹ φ = φ
      simp
    have hc : (∀¹* φ) = φ := by simp
    rw [hc] at hP
    rw [h0]
    exact ⟨P, by simp, hP⟩
  | m + 1, φ, P, hP, v => by
    change checkDAGCore restrict P (∀¹* (∀¹ φ)) = true at hP
    obtain ⟨P₁, hlen₁, hchk₁⟩ := checkDAGCore_inst m (∀¹ φ) hP fun i => v i.succ
    rw [instNum_all] at hchk₁
    obtain ⟨P₂, hlen₂, hchk₂⟩ := checkDAGCore_all_elim_bnum_sharp hchk₁ (v 0)
    have hχ : (toksOfForm (Semiformula.subst φ (#0 :> fun i => bnumAt 1 (v i.succ)))).length ≤
        (toksOfForm φ).length * (6 * logSum (fun i => v i.succ) + 1) :=
      tokLen_form_subst_of_isBnumSubst φ (by omega) fun i => by
        cases i using Fin.cases with
        | zero => exact Or.inl ⟨Nat.zero_lt_succ _, rfl⟩
        | succ j =>
          exact Or.inr ⟨v j.succ, rfl, (bnum_tokLen_le _).trans (by
            have := log2_le_logSum (fun i => v i.succ) j; omega)⟩
    have hnew := sentTokLen_instNum_le φ v
    rw [instNum_cons] at hlen₂ hchk₂
    have hφall : (toksOfForm (∀¹ φ)).length = (toksOfForm φ).length + 1 := by simp [toksOfForm]
    rw [hφall] at hlen₁
    refine ⟨P₂, ?_, hchk₂⟩
    rw [logSum_succ v] at hnew ⊢
    generalize (toksOfForm (Semiformula.subst φ (#0 :> fun i => bnumAt 1 (v i.succ)))).length = Y
      at hχ hlen₂
    generalize (toksOfForm φ).length = n at *
    generalize sentTokLen (instNum φ v) = new at *
    generalize logSum (fun i => v i.succ) = Su at *
    generalize Nat.log2 (v 0) = l0 at *
    have e1 : (m + 1) * (5 * (n + (m + 1)) + 5) * (6 * (l0 + Su) + 1) =
        m * (5 * (n + 1 + m) + 5) * (6 * Su + 1) + m * (5 * (n + 1 + m) + 5) * (6 * l0) +
          5 * (n * (6 * Su + 1)) + 5 * (n * (6 * l0)) +
          (5 * (m + 1) + 5) * (6 * (l0 + Su) + 1) := by ring
    have e2 : n * (6 * (l0 + Su) + 1) = n * (6 * Su + 1) + n * (6 * l0) := by ring
    rw [e1]; rw [e2] at hnew
    generalize m * (5 * (n + 1 + m) + 5) * (6 * Su + 1) = A at *
    generalize m * (5 * (n + 1 + m) + 5) * (6 * l0) = A2 at *
    generalize n * (6 * Su + 1) = N1 at *
    generalize n * (6 * l0) = N2 at *
    have e3 : (5 * (m + 1) + 5) * (6 * (l0 + Su) + 1) =
        5 * (6 * (l0 + Su) + 1) + (5 * m + 5) * (6 * (l0 + Su) + 1) := by ring
    rw [e3]
    generalize (5 * m + 5) * (6 * (l0 + Su) + 1) = A3 at *
    omega

/-- A semisentence of ranks at most `(8, 7)` that holds in every model of `𝗜𝚺₁` has, at every
tuple of binary numerals, an `𝗜𝚺₁` DAG proof of length linear in their total bit length. -/
theorem isigma1_inst_of_models {m : ℕ} {φ : ArithmeticSemisentence m}
    (hs : sigRank φ ≤ 8) (hp : piRank φ ≤ 7)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V), V ⊧/e φ) :
    ∃ c : ℕ, ∀ (v : Fin m → ℕ) (L : ℕ), logSum v ≤ L →
      proofSearchISigma1 (c * (L + 1)) (instNum φ v) = true := by
  have hprov : 𝗜𝚺₁ ⊢ ∀¹* φ := by
    apply Arithmetic.complete.{0} 𝗜𝚺₁
    intro V _ _
    simpa [models_iff] using h V
  have hr : bpRank (∀¹* φ) ≤ 8 := by
    have := bpRanks_allClosure_le φ (p := 7) (by omega) hs hp
    simp only [bpRank]; omega
  obtain ⟨k, hk⟩ := isigma1_complete_dag hr hprov
  obtain ⟨P, hlen, hchk⟩ := (proofSearchISigma1_iff_exists k _).mp hk
  refine ⟨6 * (k + m * (5 * ((toksOfForm φ).length + m) + 5)), fun v L hL => ?_⟩
  obtain ⟨P', hlen', hchk'⟩ := checkDAGCore_inst m φ hchk v
  refine (proofSearchISigma1_iff_exists _ _).mpr ⟨P', ?_, hchk'⟩
  generalize m * (5 * ((toksOfForm φ).length + m) + 5) = K at *
  have h1 : K * (6 * logSum v + 1) ≤ K * (6 * (L + 1)) := Nat.mul_le_mul_left K (by omega)
  have e : 6 * (k + K) * (L + 1) = 6 * (k * (L + 1)) + K * (6 * (L + 1)) := by ring
  have h2 : k ≤ k * (L + 1) := Nat.le_mul_of_pos_right k (by omega)
  rw [e]; omega

/-- A family of existence statements over a finite index type that is monotone in the witness
has a common witness. -/
lemma exists_uniform {ι : Type} [Fintype ι] {Q : ι → ℕ → Prop}
    (hmono : ∀ i a b, a ≤ b → Q i a → Q i b) (h : ∀ i, ∃ c, Q i c) : ∃ c, ∀ i, Q i c :=
  ⟨∑ i, (h i).choose, fun i => hmono i _ _
    (Finset.single_le_sum (f := fun i => (h i).choose) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (h i).choose_spec⟩

/-! ### 2. Ranks, evaluation and substitution of the atoms used below -/

lemma sigRank_imp {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    sigRank (φ 🡒 ψ) = max (piRank φ) (sigRank ψ) := by
  change (bpRanks (∼φ ⋎ ψ)).1 = _
  simp [bpRanks, bpRanks_neg, sigRank, piRank]

lemma piRank_imp {ξ : Type*} {n : ℕ} (φ ψ : ArithmeticSemiformula ξ n) :
    piRank (φ 🡒 ψ) = max (sigRank φ) (piRank ψ) := by
  change (bpRanks (∼φ ⋎ ψ)).2 = _
  simp [bpRanks, bpRanks_neg, sigRank, piRank]

/-- Rank at most `(2, 2)`: closed under implication, and low enough for
`isigma1_inst_of_models`. -/
def LowRank {n : ℕ} (φ : ArithmeticSemisentence n) : Prop := sigRank φ ≤ 2 ∧ piRank φ ≤ 2

lemma LowRank.imp {n : ℕ} {φ ψ : ArithmeticSemisentence n} (hφ : LowRank φ) (hψ : LowRank ψ) :
    LowRank (φ 🡒 ψ) := by
  simp only [LowRank, sigRank_imp, piRank_imp] at *; omega

lemma LowRank.subst {k n : ℕ} {φ : ArithmeticSemisentence k} (hφ : LowRank φ)
    (w : Fin k → ClosedSemiterm ℒₒᵣ n) : LowRank (Semiformula.subst φ w) := by
  show (bpRanks (Rew.subst w ▹ φ)).1 ≤ 2 ∧ (bpRanks (Rew.subst w ▹ φ)).2 ≤ 2
  rw [bpRanks_rew]; exact hφ

theorem isigma1_inst_lowRank {m : ℕ} {φ : ArithmeticSemisentence m} (hφ : LowRank φ)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V), V ⊧/e φ) :
    ∃ c : ℕ, ∀ (v : Fin m → ℕ) (L : ℕ), logSum v ≤ L →
      proofSearchISigma1 (c * (L + 1)) (instNum φ v) = true :=
  isigma1_inst_of_models (by have := hφ.1; omega) (by have := hφ.2; omega) h

lemma eval_imp {V : Type} [ORingStructure V] {n : ℕ} (e : Fin n → V)
    (φ ψ : ArithmeticSemisentence n) : V ⊧/e (φ 🡒 ψ) ↔ (V ⊧/e φ → V ⊧/e ψ) := by
  simp [Semiformula.Evalb]

/-- Substitution of the numerals of `v` into a term. -/
abbrev numSub {m : ℕ} (v : Fin m → ℕ) (t : ClosedSemiterm ℒₒᵣ m) : ClosedSemiterm ℒₒᵣ 0 :=
  Rew.subst (fun j => bnum (v j)) t

@[simp] lemma numSub_bvar {m : ℕ} (v : Fin m → ℕ) (i : Fin m) : numSub v #i = bnum (v i) := by
  simp [numSub]

@[simp] lemma numSub_bnumAux {m : ℕ} (v : Fin m → ℕ) (k : ℕ) :
    numSub v (bnumAux k) = bnum k := rew_bnumAux _ k

section Box

/-- The bounded provability semisentence of `𝗜𝚺₁` (`true`) or `𝗣𝗔` (`false`). -/
def boxSemiOf : Bool → ArithmeticSemisentence 2
  | true => boxISigma1Semi
  | false => boxPASemi

/-- `boxISigma1` (`true`) or `boxPA` (`false`). -/
def boxOf (r : Bool) (k : ℕ) (σ : ArithmeticSentence) : ArithmeticSentence :=
  Semiformula.subst (boxSemiOf r) ![bnum k, bnum (sentCode σ)]

@[simp] lemma boxOf_true (k : ℕ) (σ : ArithmeticSentence) : boxOf true k σ = boxISigma1 k σ := rfl

@[simp] lemma boxOf_false (k : ℕ) (σ : ArithmeticSentence) : boxOf false k σ = boxPA k σ := rfl

/-- The box semisentence at two terms. -/
def boxAt (r : Bool) {n : ℕ} (t u : ClosedSemiterm ℒₒᵣ n) : ArithmeticSemisentence n :=
  Semiformula.subst (boxSemiOf r) ![t, u]

lemma lowRank_boxSemiOf (r : Bool) : LowRank (boxSemiOf r) := by
  cases r
  · exact ⟨bpRanks_boxPASemi.1.trans (by omega), bpRanks_boxPASemi.2⟩
  · exact ⟨bpRanks_boxISigma1Semi.1.trans (by omega), bpRanks_boxISigma1Semi.2⟩

lemma lowRank_boxAt (r : Bool) {n : ℕ} (t u : ClosedSemiterm ℒₒᵣ n) : LowRank (boxAt r t u) :=
  (lowRank_boxSemiOf r).subst _

lemma eval_boxAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (r : Bool) {n : ℕ}
    (e : Fin n → V) (t u : ClosedSemiterm ℒₒᵣ n) :
    V ⊧/e (boxAt r t u) ↔
      BoxCoreV r (Semiterm.val e Empty.elim t) (Semiterm.val e Empty.elim u) := by
  have hv : (Semiterm.val e Empty.elim ∘ ![t, u]) =
      ![Semiterm.val e Empty.elim t, Semiterm.val e Empty.elim u] := by
    funext i; fin_cases i <;> rfl
  simp only [boxAt, Semiformula.Evalb, Semiformula.eval_substs, hv]
  cases r
  · exact boxPASemi_eval _ _
  · exact boxISigma1Semi_eval _ _

lemma instNum_boxAt (r : Bool) {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) (v : Fin m → ℕ) :
    instNum (boxAt r t u) v = boxAt r (numSub v t) (numSub v u) := by
  rw [boxAt, instNum_subst, boxAt]
  congr 1
  funext i; fin_cases i <;> rfl

lemma boxAt_bnum (r : Bool) (k : ℕ) (σ : ArithmeticSentence) :
    boxAt r (bnum k) (bnum (sentCode σ)) = boxOf r k σ := rfl

end Box

/-! ### 3. Bounded consistency of `𝗜𝚺₁`, embedding and ex falso -/

/-- `𝗣𝗔` proves the bounded consistency of the rank-bounded `𝗜𝚺₁` DAG system at budget `k`
in length `O(log k)`. -/
theorem pa_proves_con_isigma1DAG :
    ∃ c_con d_con : ℕ, ∀ k : ℕ,
      proofSearchPA (c_con + d_con * Nat.log2 k) (∼ boxISigma1 k ⊥) = true := by
  obtain ⟨c, d, h⟩ := proofSearchPA_univ_inst_1 pa_proves_forall_not_boxISigma1_bot
  exact ⟨c, d, fun k => subst_conISigma1Body k ▸ h k⟩

lemma logSum_two (a b : ℕ) : logSum ![a, b] = Nat.log2 a + Nat.log2 b := by
  simp [logSum, Fin.sum_univ_succ]

/-- An `𝗜𝚺₁` DAG proof of length `≤ k` is a `𝗣𝗔` DAG proof of length `≤ k`, provably. -/
theorem isigma1_box_embed :
    ∃ c : ℕ, ∀ (k : ℕ) (σ : ArithmeticSentence),
      proofSearchISigma1 (c * (Nat.log2 k + sentTokLen σ + 1))
        (boxISigma1 k σ 🡒 boxPA k σ) = true := by
  obtain ⟨c, hc⟩ := isigma1_inst_lowRank (m := 2)
    (φ := boxAt true #0 #1 🡒 boxAt false #0 #1)
    ((lowRank_boxAt _ _ _).imp (lowRank_boxAt _ _ _))
    (fun V _ _ e => by
      rw [eval_imp, eval_boxAt, eval_boxAt]; exact boxCoreV_embed)
  refine ⟨5 * c, fun k σ => ?_⟩
  have h := hc ![k, sentCode σ] (5 * (Nat.log2 k + sentTokLen σ)) (by
    rw [logSum_two]; have := log2_sentCode_le σ; omega)
  simp only [instNum_imp, instNum_boxAt, numSub_bvar] at h
  refine proofSearchISigma1_mono ?_ h
  have e : 5 * c * (Nat.log2 k + sentTokLen σ + 1) =
      c * (5 * (Nat.log2 k + sentTokLen σ) + 1) + 4 * c := by ring
  omega

/-- Ex falso under the box, at the same budget. -/
theorem isigma1_box_efq (r : Bool) :
    ∃ c : ℕ, ∀ (k : ℕ) (σ : ArithmeticSentence),
      proofSearchISigma1 (c * (Nat.log2 k + sentTokLen σ + 1))
        (boxOf r k ⊥ 🡒 boxOf r k σ) = true := by
  obtain ⟨c, hc⟩ := isigma1_inst_lowRank (m := 2)
    (φ := boxAt r #0 (bnumAux (sentCode ⊥)) 🡒 boxAt r #0 #1)
    ((lowRank_boxAt _ _ _).imp (lowRank_boxAt _ _ _))
    (fun V _ _ e => by
      rw [eval_imp, eval_boxAt, eval_boxAt, bnumAux_val]; exact boxCoreV_efq)
  refine ⟨5 * c, fun k σ => ?_⟩
  have h := hc ![k, sentCode σ] (5 * (Nat.log2 k + sentTokLen σ)) (by
    rw [logSum_two]; have := log2_sentCode_le σ; omega)
  simp only [instNum_imp, instNum_boxAt, numSub_bvar, numSub_bnumAux] at h
  refine proofSearchISigma1_mono ?_ h
  have e : 5 * c * (Nat.log2 k + sentTokLen σ + 1) =
      c * (5 * (Nat.log2 k + sentTokLen σ) + 1) + 4 * c := by ring
  omega

/-! ### 4. Binary digits of numerals as terms -/

/-- `(1 + 1) * t` or `(1 + 1) * t + 1`: the term shape of `bnum (2 * m + b)` over `bnum m`. -/
def bitT {n : ℕ} (b : Bool) (t : ClosedSemiterm ℒₒᵣ n) : ClosedSemiterm ℒₒᵣ n :=
  bif b then
    Semiterm.func Language.Add.add
      ![Semiterm.func Language.Mul.mul
          ![Semiterm.func Language.Add.add
              ![Semiterm.func Language.One.one ![], Semiterm.func Language.One.one ![]], t],
        Semiterm.func Language.One.one ![]]
  else
    Semiterm.func Language.Mul.mul
      ![Semiterm.func Language.Add.add
          ![Semiterm.func Language.One.one ![], Semiterm.func Language.One.one ![]], t]

lemma bitT_bnumAux {n : ℕ} (b : Bool) {m : ℕ} (hm : 0 < m) :
    bitT b (bnumAux m : ClosedSemiterm ℒₒᵣ n) = bnumAux (2 * m + b.toNat) := by
  cases b
  · exact (bnumAux_eq_even hm).symm
  · exact (bnumAux_eq_odd hm).symm

lemma rew_bitT {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ Empty n₁ Empty n₂) (b : Bool)
    (t : ClosedSemiterm ℒₒᵣ n₁) : ω (bitT b t) = bitT b (ω t) := by
  cases b <;> simp [bitT, Rew.func, Matrix.empty_eq]

lemma val_bitT {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} (e : Fin n → V)
    (b : Bool) (t : ClosedSemiterm ℒₒᵣ n) :
    Semiterm.val e Empty.elim (bitT b t) = 2 * Semiterm.val e Empty.elim t + (b.toNat : V) := by
  cases b <;> simp [bitT, Semiterm.val_func, one_add_one_eq_two]

/-- The term shape of `bnum (t + 32 * r)` over `bnum r`, for a base-32 digit `t`. -/
def tokT {n : ℕ} (t : ℕ) (u : ClosedSemiterm ℒₒᵣ n) : ClosedSemiterm ℒₒᵣ n :=
  bitT (t.testBit 0) (bitT (t.testBit 1) (bitT (t.testBit 2) (bitT (t.testBit 3)
    (bitT (t.testBit 4) u))))

lemma tokT_bnumAux {n : ℕ} {t r : ℕ} (ht : t < 32) (hr : 0 < r) :
    tokT t (bnumAux r : ClosedSemiterm ℒₒᵣ n) = bnumAux (t + 32 * r) := by
  rw [tokT, bitT_bnumAux _ hr, bitT_bnumAux _ (by omega), bitT_bnumAux _ (by omega),
    bitT_bnumAux _ (by omega), bitT_bnumAux _ (by omega)]
  congr 1
  simp only [Nat.toNat_testBit, Nat.reducePow, Nat.div_one]
  omega

lemma rew_tokT {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ Empty n₁ Empty n₂) (t : ℕ)
    (u : ClosedSemiterm ℒₒᵣ n₁) : ω (tokT t u) = tokT t (ω u) := by
  simp only [tokT, rew_bitT]

lemma val_tokT {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} (e : Fin n → V)
    {t : ℕ} (ht : t < 32) (u : ClosedSemiterm ℒₒᵣ n) :
    Semiterm.val e Empty.elim (tokT t u) = (t : V) + 32 * Semiterm.val e Empty.elim u := by
  have ht' : t = t % 2 + 2 * (t / 2 % 2) + 4 * (t / 4 % 2) + 8 * (t / 8 % 2) +
      16 * (t / 16 % 2) := by omega
  simp only [tokT, val_bitT, Nat.toNat_testBit, Nat.reducePow, Nat.div_one]
  conv_rhs => rw [ht']
  push_cast
  ring

/-! ### 5. Addition of binary numerals -/

/-- `x + y + c = z` for a carry `c`. -/
def addSemi : Bool → ArithmeticSemisentence 3
  | false => “x y z. x + y = z”
  | true => “x y z. x + y + 1 = z”

/-- `t + u + c = w`. -/
def addAt (c : Bool) {n : ℕ} (t u w : ClosedSemiterm ℒₒᵣ n) : ArithmeticSemisentence n :=
  Semiformula.subst (addSemi c) ![t, u, w]

lemma lowRank_addAt (c : Bool) {n : ℕ} (t u w : ClosedSemiterm ℒₒᵣ n) :
    LowRank (addAt c t u w) := by
  have h : bpRanks (addSemi c) = (0, 0) := by cases c <;> rfl
  exact LowRank.subst ⟨by simp [sigRank, h], by simp [piRank, h]⟩ _

lemma eval_addAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c : Bool) {n : ℕ}
    (e : Fin n → V) (t u w : ClosedSemiterm ℒₒᵣ n) :
    V ⊧/e (addAt c t u w) ↔
      Semiterm.val e Empty.elim t + Semiterm.val e Empty.elim u + (c.toNat : V) =
        Semiterm.val e Empty.elim w := by
  cases c <;> simp [addAt, addSemi]

lemma instNum_addAt (c : Bool) {m : ℕ} (t u w : ClosedSemiterm ℒₒᵣ m) (v : Fin m → ℕ) :
    instNum (addAt c t u w) v = addAt c (numSub v t) (numSub v u) (numSub v w) := by
  rw [addAt, instNum_subst, addAt]
  congr 1
  funext i; fin_cases i <;> rfl

lemma instNum_zero (φ : ArithmeticSentence) (v : Fin 0 → ℕ) : instNum φ v = φ := by
  show Rew.subst _ ▹ φ = φ
  simp

/-- The half of a numeral as a term: the variable `#i`, or the literal `0` when the half is
zero (the numerals `0` and `1` are not of the shape `bitT r _`). -/
def halfP {n : ℕ} (z : Bool) (i : Fin n) : ClosedSemiterm ℒₒᵣ n := bif z then bnumAux 0 else #i

/-- The numeral with half `halfP z i` and last bit `r`. -/
def halfQ {n : ℕ} (z r : Bool) (i : Fin n) : ClosedSemiterm ℒₒᵣ n :=
  bif z then bnumAux r.toNat else bitT r #i

lemma val_halfQ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} (e : Fin n → V)
    (z r : Bool) (i : Fin n) :
    Semiterm.val e Empty.elim (halfQ z r i) =
      2 * Semiterm.val e Empty.elim (halfP z i) + (r.toNat : V) := by
  cases z <;> simp [halfP, halfQ, val_bitT, bnumAux_val]

lemma numSub_halfP {m : ℕ} (v : Fin m → ℕ) (i : Fin m) {z : Bool} (hz : z = decide (v i = 0)) :
    numSub v (halfP z i) = bnum (v i) := by
  subst hz
  by_cases h : v i = 0 <;> simp [halfP, h]

lemma numSub_halfQ {m : ℕ} (v : Fin m → ℕ) (i : Fin m) (r : Bool) {z : Bool}
    (hz : z = decide (v i = 0)) :
    numSub v (halfQ z r i) = bnum (2 * v i + r.toNat) := by
  subst hz
  by_cases h : v i = 0
  · simp [halfQ, h]
  · simp only [halfQ, h, decide_false, Bool.cond_false, numSub, rew_bitT, Rew.subst_bvar]
    exact bitT_bnumAux r (Nat.pos_of_ne_zero h)

/-- Carry out of the bit sum `r + s + c`. -/
def carryOut (r s c : Bool) : Bool := decide (2 ≤ r.toNat + s.toNat + c.toNat)

/-- Low bit of the bit sum `r + s + c`. -/
def sumBit (r s c : Bool) : Bool := decide ((r.toNat + s.toNat + c.toNat) % 2 = 1)

/-- One column of binary addition, from the halves to the numbers. -/
def addStep (r s c za zb zz : Bool) : ArithmeticSemisentence 3 :=
  addAt (carryOut r s c) (halfP za 0) (halfP zb 1) (halfP zz 2) 🡒
    addAt c (halfQ za r 0) (halfQ zb s 1) (halfQ zz (sumBit r s c) 2)

lemma addStep_valid (r s c za zb zz : Bool) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : Fin 3 → V) : V ⊧/e (addStep r s c za zb zz) := by
  rw [addStep, eval_imp, eval_addAt, eval_addAt, val_halfQ, val_halfQ, val_halfQ]
  intro h
  rw [← h]
  cases r <;> cases s <;> cases c <;> simp [carryOut, sumBit] <;> ring

lemma log2_half_succ {a : ℕ} (ha : 2 ≤ a) : Nat.log2 (a / 2) + 1 = Nat.log2 a := by
  rw [Nat.log2_def a]; simp only [ha, ↓reduceIte]

lemma toNat_decide_mod_two (n : ℕ) : (decide (n % 2 = 1)).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- `𝗜𝚺₁` proves `bnum a + bnum b + c = bnum (a + b + c)` in length quadratic in the bit
lengths of `a` and `b`. -/
theorem isigma1_bnum_add :
    ∃ K : ℕ, ∀ (c : Bool) (a b L : ℕ), Nat.log2 a + Nat.log2 b ≤ L →
      proofSearchISigma1 (K * (L + 1) ^ 2)
        (addAt c (bnum a) (bnum b) (bnum (a + b + c.toNat))) = true := by
  obtain ⟨cs, hcs⟩ := exists_uniform
    (ι := Bool × Bool × Bool × Bool × Bool × Bool)
    (Q := fun i c => ∀ (v : Fin 3 → ℕ) (L : ℕ), logSum v ≤ L →
      proofSearchISigma1 (c * (L + 1))
        (instNum (addStep i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) v) = true)
    (fun i a b hab h v L hL =>
      proofSearchISigma1_mono (Nat.mul_le_mul_right _ hab) (h v L hL))
    (fun i => isigma1_inst_lowRank ((lowRank_addAt _ _ _ _).imp (lowRank_addAt _ _ _ _))
      (addStep_valid _ _ _ _ _ _))
  obtain ⟨c0, hc0⟩ := exists_uniform (ι := Bool × Bool × Bool)
    (Q := fun i c => proofSearchISigma1 c
      (addAt i.1 (bnum i.2.1.toNat) (bnum i.2.2.toNat)
        (bnum (i.2.1.toNat + i.2.2.toNat + i.1.toNat))) = true)
    (fun i a b hab h => proofSearchISigma1_mono hab h)
    (fun i => by
      obtain ⟨c, hc⟩ := isigma1_inst_lowRank (m := 0)
        (φ := addAt i.1 (bnum i.2.1.toNat) (bnum i.2.2.toNat)
          (bnum (i.2.1.toNat + i.2.2.toNat + i.1.toNat)))
        (lowRank_addAt _ _ _ _)
        (fun V _ _ e => by
          rw [eval_addAt]; simp [bnum, bnumAux_val])
      refine ⟨c, ?_⟩
      have h := hc ![] 0 (by simp [logSum])
      rwa [instNum_zero, Nat.zero_add, Nat.mul_one] at h)
  have key : ∀ (n a b : ℕ) (c : Bool), a + b = n →
      proofSearchISigma1
        (c0 + (Nat.log2 a + Nat.log2 b) * (cs * (2 * (Nat.log2 a + Nat.log2 b) + 2) + 1))
        (addAt c (bnum a) (bnum b) (bnum (a + b + c.toNat))) = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b c hab
      by_cases hsmall : a ≤ 1 ∧ b ≤ 1
      · have h := hc0 (c, decide (a = 1), decide (b = 1))
        have ea : (decide (a = 1)).toNat = a := by
          rcases hsmall.1.eq_or_lt with h1 | h1
          · simp [h1]
          · have : a = 0 := by omega
            simp [this]
        have eb : (decide (b = 1)).toNat = b := by
          rcases hsmall.2.eq_or_lt with h1 | h1
          · simp [h1]
          · have : b = 0 := by omega
            simp [this]
        simp only [ea, eb] at h
        exact proofSearchISigma1_mono (Nat.le_add_right _ _) h
      · have hbig : 2 ≤ a ∨ 2 ≤ b := by omega
        set r : Bool := decide (a % 2 = 1) with hr
        set s : Bool := decide (b % 2 = 1) with hs
        have er : r.toNat = a % 2 := toNat_decide_mod_two a
        have es : s.toNat = b % 2 := toNat_decide_mod_two b
        have hc1 : c.toNat ≤ 1 := Bool.toNat_le c
        have ec' : (carryOut r s c).toNat = (a % 2 + b % 2 + c.toNat) / 2 := by
          simp only [carryOut, er, es]
          by_cases h2 : 2 ≤ a % 2 + b % 2 + c.toNat
          · simp only [h2, decide_true, Bool.toNat_true]; omega
          · simp only [h2, decide_false, Bool.toNat_false]; omega
        have et : (sumBit r s c).toNat = (a % 2 + b % 2 + c.toNat) % 2 := by
          simp only [sumBit, er, es]; exact toNat_decide_mod_two _
        have hprev := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) (carryOut r s c) rfl
        have hstep := hcs (r, s, c, decide (a / 2 = 0), decide (b / 2 = 0),
            decide (a / 2 + b / 2 + (carryOut r s c).toNat = 0))
          ![a / 2, b / 2, a / 2 + b / 2 + (carryOut r s c).toNat]
          (2 * (Nat.log2 a + Nat.log2 b) + 1) (by
            have h1 : Nat.log2 (a / 2) ≤ Nat.log2 a := log2_mono (Nat.div_le_self _ _)
            have h2 : Nat.log2 (b / 2) ≤ Nat.log2 b := log2_mono (Nat.div_le_self _ _)
            have h3 : Nat.log2 (a / 2 + b / 2 + (carryOut r s c).toNat) ≤ Nat.log2 (a + b) :=
              log2_mono (by rw [ec']; omega)
            have h4 := log2_add_le a b
            simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, add_zero]
            omega)
        dsimp only at hstep
        have ha : 2 * (a / 2) + r.toNat = a := by rw [er]; omega
        have hb : 2 * (b / 2) + s.toNat = b := by rw [es]; omega
        have hz : 2 * (a / 2 + b / 2 + (carryOut r s c).toNat) + (sumBit r s c).toNat =
            a + b + c.toNat := by rw [ec', et]; omega
        have p0 : numSub ![a / 2, b / 2, a / 2 + b / 2 + (carryOut r s c).toNat]
            (halfP (decide (a / 2 = 0)) 0) = bnum (a / 2) := numSub_halfP _ 0 rfl
        have p1 : numSub ![a / 2, b / 2, a / 2 + b / 2 + (carryOut r s c).toNat]
            (halfP (decide (b / 2 = 0)) 1) = bnum (b / 2) := numSub_halfP _ 1 rfl
        have p2 : numSub ![a / 2, b / 2, a / 2 + b / 2 + (carryOut r s c).toNat]
            (halfP (decide (a / 2 + b / 2 + (carryOut r s c).toNat = 0)) 2) =
              bnum (a / 2 + b / 2 + (carryOut r s c).toNat) := numSub_halfP _ 2 rfl
        have q0 : numSub ![a / 2, b / 2, a / 2 + b / 2 + (carryOut r s c).toNat]
            (halfQ (decide (a / 2 = 0)) r 0) = bnum a :=
          (numSub_halfQ _ 0 r rfl).trans (congrArg bnum ha)
        have q1 : numSub ![a / 2, b / 2, a / 2 + b / 2 + (carryOut r s c).toNat]
            (halfQ (decide (b / 2 = 0)) s 1) = bnum b :=
          (numSub_halfQ _ 1 s rfl).trans (congrArg bnum hb)
        have q2 : numSub ![a / 2, b / 2, a / 2 + b / 2 + (carryOut r s c).toNat]
            (halfQ (decide (a / 2 + b / 2 + (carryOut r s c).toNat = 0)) (sumBit r s c) 2) =
              bnum (a + b + c.toNat) :=
          (numSub_halfQ _ 2 _ rfl).trans (congrArg bnum hz)
        rw [addStep, instNum_imp, instNum_addAt, instNum_addAt, p0, p1, p2, q0, q1, q2] at hstep
        have hmp := proofSearchISigma1_mp hstep hprev
        refine proofSearchISigma1_mono ?_ hmp
        have hL' : Nat.log2 (a / 2) + Nat.log2 (b / 2) + 1 ≤ Nat.log2 a + Nat.log2 b := by
          have h1 : Nat.log2 (a / 2) ≤ Nat.log2 a := log2_mono (Nat.div_le_self _ _)
          have h2 : Nat.log2 (b / 2) ≤ Nat.log2 b := log2_mono (Nat.div_le_self _ _)
          rcases hbig with h | h
          · have := log2_half_succ h; omega
          · have := log2_half_succ h; omega
        generalize Nat.log2 (a / 2) + Nat.log2 (b / 2) = L' at hL' ⊢
        obtain ⟨M, hM⟩ : ∃ M, Nat.log2 a + Nat.log2 b = M + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
          (by omega)).symm⟩
        rw [hM] at hL' ⊢
        have h1 : L' * (cs * (2 * L' + 2) + 1) ≤ M * (cs * (2 * (M + 1) + 2) + 1) :=
          Nat.mul_le_mul (by omega)
            (Nat.add_le_add_right (Nat.mul_le_mul_left cs (by omega)) 1)
        have e : (M + 1) * (cs * (2 * (M + 1) + 2) + 1) =
            M * (cs * (2 * (M + 1) + 2) + 1) + cs * (2 * (M + 1) + 2) + 1 := by ring
        have e2 : cs * (2 * (M + 1) + 1 + 1) = cs * (2 * (M + 1) + 2) := by ring
        rw [e, e2]
        omega
  refine ⟨c0 + 2 * cs + 1, fun c a b L hL => ?_⟩
  refine proofSearchISigma1_mono ?_ (key (a + b) a b c rfl)
  generalize Nat.log2 a + Nat.log2 b = M at hL ⊢
  have h1 : M * (cs * (2 * M + 2) + 1) ≤ (L + 1) * ((2 * cs + 1) * (L + 1)) :=
    Nat.mul_le_mul (by omega) (by
      have : cs * (2 * M + 2) ≤ cs * (2 * (L + 1)) := Nat.mul_le_mul_left cs (by omega)
      have e : (2 * cs + 1) * (L + 1) = cs * (2 * (L + 1)) + (L + 1) := by ring
      omega)
  have h0 : c0 ≤ c0 * (L + 1) ^ 2 := Nat.le_mul_of_pos_right c0 (by positivity)
  have e : (c0 + 2 * cs + 1) * (L + 1) ^ 2 =
      c0 * (L + 1) ^ 2 + (L + 1) * ((2 * cs + 1) * (L + 1)) := by ring
  omega

/-! ### 6. The code of an implication from the codes of its parts -/

/-- A `𝚺₁` semisentence is equivalent, over `𝗜𝚺₁`, to one of rank `(1, 2)`. -/
theorem exists_lowRank_of_sigma1 {k : ℕ} (g : 𝚺ᴬ₁.Semisentence k) :
    ∃ θ : ArithmeticSemisentence k, LowRank θ ∧
      ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin k → V),
        V ⊧/e θ ↔ V ⊧/e g.val := by
  obtain ⟨φ', hφ'⟩ := ISigma1.hasPrenex (φ := g.val) g.sigma_prop
  have hr := bpRanks_of_prenexSigma1 (φ := φ'.val) ⟨φ', rfl⟩
  exact ⟨φ'.val, ⟨hr.1.trans (by omega), hr.2⟩,
    fun V _ _ e => (models_iff_of_provable_iff hφ' V e).symm⟩

/-- Graph of `z = base32DualV x + base32PowV x * y`: the tokens of `x` flipped, followed by the
tokens of `y`. -/
def appendDualGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “x y z. ∃ l, !lengthDef l x ∧ ∃ s, !base32StateAuxDef s l x ∧
    ∃ q, ∃ dd, ∃ pp, !pair₃Def s q dd pp ∧ z = dd + pp * y”

lemma appendDualGraph_eval {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 3 → V) :
    V ⊧/v appendDualGraph.val ↔ v 2 = base32DualV (v 0) + base32PowV (v 0) * v 1 := by
  simp only [appendDualGraph, base32DualV, base32PowV]
  simp
  constructor
  · rintro ⟨q, dd, pp, hs, hz⟩
    rw [hz, hs]; simp
  · intro h
    exact ⟨π₁ (base32StateAux ‖v 0‖ (v 0)), π₁ (π₂ (base32StateAux ‖v 0‖ (v 0))),
      π₂ (π₂ (base32StateAux ‖v 0‖ (v 0))), by simp, h⟩

/-- A rank-`(1, 2)` form of `appendDualGraph`. -/
noncomputable def appendDualSemi : ArithmeticSemisentence 3 :=
  (exists_lowRank_of_sigma1 appendDualGraph).choose

/-- `w = base32DualV t + base32PowV t * u`. -/
noncomputable def adAt {n : ℕ} (t u w : ClosedSemiterm ℒₒᵣ n) : ArithmeticSemisentence n :=
  Semiformula.subst appendDualSemi ![t, u, w]

lemma lowRank_adAt {n : ℕ} (t u w : ClosedSemiterm ℒₒᵣ n) : LowRank (adAt t u w) :=
  (exists_lowRank_of_sigma1 appendDualGraph).choose_spec.1.subst _

lemma eval_adAt {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ}
    (e : Fin n → V) (t u w : ClosedSemiterm ℒₒᵣ n) :
    V ⊧/e (adAt t u w) ↔
      Semiterm.val e Empty.elim w =
        base32DualV (Semiterm.val e Empty.elim t) +
          base32PowV (Semiterm.val e Empty.elim t) * Semiterm.val e Empty.elim u := by
  have h := (exists_lowRank_of_sigma1 appendDualGraph).choose_spec.2 V
    (Semiterm.val e Empty.elim ∘ ![t, u, w])
  rw [appendDualGraph_eval] at h
  simpa [adAt, appendDualSemi, Semiformula.Evalb] using h

lemma instNum_adAt {m : ℕ} (t u w : ClosedSemiterm ℒₒᵣ m) (v : Fin m → ℕ) :
    instNum (adAt t u w) v = adAt (numSub v t) (numSub v u) (numSub v w) := by
  rw [adAt, instNum_subst, adAt]
  congr 1
  funext i; fin_cases i <;> rfl

lemma flipTokV_natCast {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {t : ℕ} (ht : t ≤ 16) :
    flipTokV ((t : ℕ) : V) = ((flipTok t : ℕ) : V) := by
  interval_cases t <;> simp [flipTokV, flipTok]

/-- The flipped tokens of `ts` followed by the tokens coded by `y`, as a number. -/
def adVal : List ℕ → ℕ → ℕ
  | [], y => y
  | t :: ts, y => flipTok t + 32 * adVal ts y

lemma adVal_encodeTokens (ts ys : List ℕ) :
    adVal ts (encodeTokens ys) = encodeTokens (ts.map flipTok ++ ys) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [adVal, ih, List.map_cons, List.cons_append, encodeTokens]; rfl

lemma le_adVal (ts : List ℕ) (y : ℕ) : y ≤ adVal ts y := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => simp only [adVal]; omega

lemma sentCode_imp (φ ψ : ArithmeticSentence) :
    sentCode (φ 🡒 ψ) = 14 + 32 * adVal (toksOfForm φ) (sentCode ψ) := by
  rw [sentCode, toksOfForm_imp, sentCode, adVal_encodeTokens]; rfl

lemma toksOfForm_ne_nil {n : ℕ} (φ : ArithmeticSemisentence n) : toksOfForm φ ≠ [] := by
  induction φ using Semiformula.rec' with
  | hverum => simp [toksOfForm]
  | hfalsum => simp [toksOfForm]
  | hrel r v => cases r <;> simp [toksOfForm]
  | hnrel r v => cases r <;> simp [toksOfForm]
  | hand φ ψ _ _ => simp [toksOfForm]
  | hor φ ψ _ _ => simp [toksOfForm]
  | hall φ _ => simp [toksOfForm]
  | hexs φ _ => simp [toksOfForm]

lemma sentCode_pos (σ : ArithmeticSentence) : 0 < sentCode σ := by
  rw [sentCode]
  rcases h : toksOfForm σ with _ | ⟨t, ts⟩
  · exact absurd h (toksOfForm_ne_nil σ)
  · have := (toksOfForm_mem σ (h ▸ List.mem_cons_self ..)).1
    simp only [encodeTokens]; omega

/-- Prefixing one token `t` to `x` (whose half-term is `halfP zr 0`). -/
noncomputable def adStep (t : ℕ) (zr : Bool) : ArithmeticSemisentence 3 :=
  adAt (halfP zr 0) #1 #2 🡒
    adAt (bif zr then bnumAux t else tokT t #0) #1 (tokT (flipTok t) #2)

lemma flipTok_le {t : ℕ} (ht : t ≤ 16) : flipTok t ≤ 16 := by
  interval_cases t <;> decide

lemma adStep_valid {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ 16) (zr : Bool) (V : Type)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 3 → V) : V ⊧/e (adStep t zr) := by
  rw [adStep, eval_imp, eval_adAt, eval_adAt, val_tokT e (by have := flipTok_le ht; omega)]
  intro h
  have hx : Semiterm.val e Empty.elim (bif zr then bnumAux t else tokT t #0) =
      (t : V) + 32 * Semiterm.val e Empty.elim (halfP zr 0) := by
    cases zr
    · simp only [Bool.cond_false, val_tokT e (show t < 32 by omega), halfP]
    · simp [halfP, bnumAux_val]
  have hd : ((t : ℕ) : V) < 32 := by exact_mod_cast (show t < 32 by omega)
  have hpos : (0 : V) < (t : V) + 32 * Semiterm.val e Empty.elim (halfP zr 0) :=
    lt_of_lt_of_le (by exact_mod_cast ht1) le_self_add
  rw [hx, base32DualV_cons hd hpos, base32PowV_cons hd hpos, flipTokV_natCast ht, h]
  ring

/-- `𝗜𝚺₁` proves, token by token, that `adVal ts y` is the flipped tokens of `ts` followed by
`y`. -/
theorem isigma1_appendDual_tokens :
    ∃ cb cs : ℕ, ∀ (ts : List ℕ), (∀ t ∈ ts, 1 ≤ t ∧ t ≤ 16) → ∀ (y M : ℕ), 0 < y →
      Nat.log2 (encodeTokens ts) + Nat.log2 y + Nat.log2 (adVal ts y) ≤ M →
      proofSearchISigma1 (cb * (M + 1) + ts.length * (cs * (M + 1) + 1))
        (adAt (bnum (encodeTokens ts)) (bnum y) (bnum (adVal ts y))) = true := by
  obtain ⟨cb, hcb⟩ := isigma1_inst_lowRank (m := 1) (φ := adAt (bnumAux 0) #0 #0)
    (lowRank_adAt _ _ _)
    (fun V _ _ e => by rw [eval_adAt]; simp [bnumAux_val])
  obtain ⟨cs, hcs⟩ := exists_uniform (ι := Fin 16 × Bool)
    (Q := fun i c => ∀ (v : Fin 3 → ℕ) (L : ℕ), logSum v ≤ L →
      proofSearchISigma1 (c * (L + 1)) (instNum (adStep (i.1.val + 1) i.2) v) = true)
    (fun i a b hab h v L hL =>
      proofSearchISigma1_mono (Nat.mul_le_mul_right _ hab) (h v L hL))
    (fun i => isigma1_inst_lowRank ((lowRank_adAt _ _ _).imp (lowRank_adAt _ _ _))
      (adStep_valid (by omega) (by have := i.1.isLt; omega) i.2))
  refine ⟨cb, cs, fun ts => ?_⟩
  induction ts with
  | nil =>
    intro _ y M _ hM
    have h := hcb ![y] M (by
      simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, add_zero]
      simp only [adVal] at hM; omega)
    rw [instNum_adAt] at h
    simpa [adVal, encodeTokens] using h
  | cons t ts ih =>
    intro hts y M hy hM
    have ht := hts t (List.mem_cons_self ..)
    have henc : encodeTokens (t :: ts) = t + 32 * encodeTokens ts := rfl
    have hval : adVal (t :: ts) y = flipTok t + 32 * adVal ts y := rfl
    rw [henc, hval] at hM ⊢
    have hzpos : 0 < adVal ts y := lt_of_lt_of_le hy (le_adVal ts y)
    have h1 : Nat.log2 (encodeTokens ts) ≤ Nat.log2 (t + 32 * encodeTokens ts) :=
      log2_mono (by omega)
    have h2 : Nat.log2 (adVal ts y) ≤ Nat.log2 (flipTok t + 32 * adVal ts y) :=
      log2_mono (by omega)
    have hprev := ih (fun u hu => hts u (List.mem_cons_of_mem t hu)) y M hy (by omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin 16, j.val + 1 = t := ⟨⟨t - 1, by omega⟩, by simp; omega⟩
    have hstep := hcs (j, decide (encodeTokens ts = 0)) ![encodeTokens ts, y, adVal ts y] M (by
      simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      omega)
    dsimp only at hstep
    rw [hj] at hstep
    have p0 : numSub ![encodeTokens ts, y, adVal ts y]
        (halfP (decide (encodeTokens ts = 0)) 0) = bnum (encodeTokens ts) :=
      numSub_halfP _ 0 rfl
    have q0 : numSub ![encodeTokens ts, y, adVal ts y]
        (bif decide (encodeTokens ts = 0) then bnumAux t else tokT t #0) =
          bnum (t + 32 * encodeTokens ts) := by
      by_cases h0 : encodeTokens ts = 0
      · simp [h0]
      · simp only [h0, decide_false, Bool.cond_false, numSub, rew_tokT, Rew.subst_bvar]
        exact tokT_bnumAux (by omega) (Nat.pos_of_ne_zero h0)
    have q2 : numSub ![encodeTokens ts, y, adVal ts y] (tokT (flipTok t) #2) =
        bnum (flipTok t + 32 * adVal ts y) := by
      simp only [numSub, rew_tokT, Rew.subst_bvar]
      exact tokT_bnumAux (by have := flipTok_le ht.2; omega) hzpos
    rw [adStep, instNum_imp, instNum_adAt, instNum_adAt, p0, q0, q2, numSub_bvar, numSub_bvar]
      at hstep
    refine proofSearchISigma1_mono ?_ (proofSearchISigma1_mp hstep hprev)
    have e : (ts.length + 1) * (cs * (M + 1) + 1) =
        ts.length * (cs * (M + 1) + 1) + cs * (M + 1) + 1 := by ring
    simp only [List.length_cons]
    rw [e]; omega

/-- `𝗜𝚺₁` proves that the code of `φ 🡒 ψ` is built from the codes of `φ` and `ψ`, in length
quadratic in their sizes. -/
theorem isigma1_appendDual :
    ∃ c : ℕ, ∀ φ ψ : ArithmeticSentence,
      proofSearchISigma1 (c * (sentTokLen φ + sentTokLen ψ + 1) ^ 2)
        (adAt (bnum (sentCode φ)) (bnum (sentCode ψ))
          (bnum (adVal (toksOfForm φ) (sentCode ψ)))) = true := by
  obtain ⟨cb, cs, h⟩ := isigma1_appendDual_tokens
  refine ⟨10 * cb + 10 * cs + 1, fun φ ψ => ?_⟩
  have hz : Nat.log2 (adVal (toksOfForm φ) (sentCode ψ)) ≤
      5 * (sentTokLen φ + sentTokLen ψ + 1) := by
    have h1 := log2_sentCode_le (φ 🡒 ψ)
    rw [sentTokLen_imp] at h1
    have h0 := log2_mono (show adVal (toksOfForm φ) (sentCode ψ) ≤ sentCode (φ 🡒 ψ) by
      rw [sentCode_imp]; omega)
    omega
  have := h (toksOfForm φ) (fun t ht => toksOfForm_mem φ ht) (sentCode ψ)
    (10 * (sentTokLen φ + sentTokLen ψ) + 5) (sentCode_pos ψ) (by
      have h1 := log2_sentCode_le φ
      have h2 := log2_sentCode_le ψ
      rw [show encodeTokens (toksOfForm φ) = sentCode φ from rfl]
      omega)
  refine proofSearchISigma1_mono ?_ this
  rw [show (toksOfForm φ).length = sentTokLen φ from rfl]
  generalize sentTokLen ψ = b
  generalize sentTokLen φ = a
  have h1 : a * (cs * (10 * (a + b) + 5 + 1) + 1) ≤
      (a + b + 1) * ((10 * cs + 1) * (a + b + 1)) :=
    Nat.mul_le_mul (by omega) (by
      have e : (10 * cs + 1) * (a + b + 1) = cs * (10 * (a + b) + 5 + 1) + 4 * cs + (a + b + 1) := by
        ring
      omega)
  have h2 : cb * (10 * (a + b) + 5 + 1) ≤ 10 * cb * (a + b + 1) ^ 2 := by
    have e : 10 * cb * (a + b + 1) ^ 2 = cb * (10 * ((a + b + 1) * (a + b + 1))) := by ring
    rw [e]
    exact Nat.mul_le_mul_left cb (by nlinarith)
  have e : (10 * cb + 10 * cs + 1) * (a + b + 1) ^ 2 =
      10 * cb * (a + b + 1) ^ 2 + (a + b + 1) * ((10 * cs + 1) * (a + b + 1)) := by ring
  omega

/-! ### 7. Monotonicity and distribution of the box -/

/-- The box is monotone in its budget. -/
theorem isigma1_box_mono (r : Bool) :
    ∃ c : ℕ, ∀ (a b : ℕ) (σ : ArithmeticSentence), a ≤ b →
      proofSearchISigma1 (c * (Nat.log2 b + sentTokLen σ + 1) ^ 2)
        (boxOf r a σ 🡒 boxOf r b σ) = true := by
  obtain ⟨c1, hc1⟩ := isigma1_inst_lowRank (m := 4)
    (φ := addAt false #0 #1 #2 🡒 boxAt r #0 #3 🡒 boxAt r #2 #3)
    ((lowRank_addAt _ _ _ _).imp ((lowRank_boxAt _ _ _).imp (lowRank_boxAt _ _ _)))
    (fun V _ _ e => by
      rw [eval_imp, eval_imp, eval_addAt, eval_boxAt, eval_boxAt]
      intro h
      refine boxCoreV_mono ?_
      rw [← h]; simp)
  obtain ⟨K, hK⟩ := isigma1_bnum_add
  refine ⟨5 * c1 + 4 * K + 1, fun a b σ hab => ?_⟩
  have hla : Nat.log2 a ≤ Nat.log2 b := log2_mono hab
  have hld : Nat.log2 (b - a) ≤ Nat.log2 b := log2_mono (Nat.sub_le _ _)
  have h1 := hc1 ![a, b - a, b, sentCode σ] (5 * (Nat.log2 b + sentTokLen σ)) (by
    have := log2_sentCode_le σ
    simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero]
    omega)
  have h2 := hK false a (b - a) (2 * Nat.log2 b) (by omega)
  rw [show a + (b - a) + false.toNat = b by simp; omega] at h2
  simp only [instNum_imp, instNum_addAt, instNum_boxAt, numSub_bvar] at h1
  refine proofSearchISigma1_mono ?_ (proofSearchISigma1_mp h1 h2)
  have hS : Nat.log2 b ≤ Nat.log2 b + sentTokLen σ := by omega
  generalize Nat.log2 b + sentTokLen σ = S at hS ⊢
  generalize Nat.log2 b = l at hS ⊢
  have e1 : c1 * (5 * S + 1) ≤ 5 * c1 * (S + 1) ^ 2 := by
    have e : 5 * c1 * (S + 1) ^ 2 = c1 * (5 * ((S + 1) * (S + 1))) := by ring
    rw [e]; exact Nat.mul_le_mul_left c1 (by nlinarith)
  have e2 : K * (2 * l + 1) ^ 2 ≤ 4 * K * (S + 1) ^ 2 := by
    have e : 4 * K * (S + 1) ^ 2 = K * (2 * (S + 1)) ^ 2 := by ring
    rw [e]; exact Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) 2)
  have e3 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e : (5 * c1 + 4 * K + 1) * (S + 1) ^ 2 =
      5 * c1 * (S + 1) ^ 2 + 4 * K * (S + 1) ^ 2 + (S + 1) ^ 2 := by ring
  omega

/-- The box distributes over implication, with additive budgets. -/
theorem isigma1_box_dist (r : Bool) :
    ∃ c : ℕ, ∀ (a b : ℕ) (φ ψ : ArithmeticSentence),
      proofSearchISigma1
        (c * (Nat.log2 a + Nat.log2 b + sentTokLen φ + sentTokLen ψ + 1) ^ 2)
        (boxOf r a (φ 🡒 ψ) 🡒 boxOf r b φ 🡒 boxOf r (a + b + 1) ψ) = true := by
  obtain ⟨c1, hc1⟩ := isigma1_inst_lowRank (m := 6)
    (φ := addAt true #0 #1 #2 🡒 adAt #3 #4 #5 🡒
      boxAt r #0 (tokT 14 #5) 🡒 boxAt r #1 #3 🡒 boxAt r #2 #4)
    ((lowRank_addAt _ _ _ _).imp ((lowRank_adAt _ _ _).imp
      ((lowRank_boxAt _ _ _).imp ((lowRank_boxAt _ _ _).imp (lowRank_boxAt _ _ _)))))
    (fun V _ _ e => by
      rw [eval_imp, eval_imp, eval_imp, eval_imp, eval_addAt, eval_adAt, eval_boxAt,
        eval_boxAt, eval_boxAt, val_tokT e (by omega)]
      intro hadd had h1 h2
      simp only [Semiterm.val_bvar] at *
      rw [had] at h1
      have := boxCoreV_dist (x := e 3) (y := e 4) (by simpa [codeImpV] using h1) h2
      rw [← hadd]; simpa using this)
  obtain ⟨K, hK⟩ := isigma1_bnum_add
  obtain ⟨c2, hc2⟩ := isigma1_appendDual
  refine ⟨10 * c1 + K + c2 + 2, fun a b φ ψ => ?_⟩
  have hZ : 0 < adVal (toksOfForm φ) (sentCode ψ) :=
    lt_of_lt_of_le (sentCode_pos ψ) (le_adVal _ _)
  have hz : Nat.log2 (adVal (toksOfForm φ) (sentCode ψ)) ≤
      5 * (sentTokLen φ + sentTokLen ψ + 1) := by
    have h1 := log2_sentCode_le (φ 🡒 ψ)
    rw [sentTokLen_imp] at h1
    have h0 := log2_mono (show adVal (toksOfForm φ) (sentCode ψ) ≤ sentCode (φ 🡒 ψ) by
      rw [sentCode_imp]; omega)
    omega
  have h1 := hc1 ![a, b, a + b + 1, sentCode φ, sentCode ψ, adVal (toksOfForm φ) (sentCode ψ)]
    (10 * (Nat.log2 a + Nat.log2 b + sentTokLen φ + sentTokLen ψ) + 8) (by
      have hφ := log2_sentCode_le φ
      have hψ := log2_sentCode_le ψ
      have hs1 := log2_add_le a b
      have hs2 := log2_add_le (a + b) 1
      have h10 : Nat.log2 1 = 0 := by decide
      simp only [logSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      omega)
  have h2 := hK true a b (Nat.log2 a + Nat.log2 b) le_rfl
  have h3 := hc2 φ ψ
  have q : numSub ![a, b, a + b + 1, sentCode φ, sentCode ψ, adVal (toksOfForm φ) (sentCode ψ)]
      (tokT 14 #5) = bnum (sentCode (φ 🡒 ψ)) := by
    simp only [numSub, rew_tokT, Rew.subst_bvar]
    rw [sentCode_imp]
    exact tokT_bnumAux (by omega) hZ
  simp only [instNum_imp, instNum_addAt, instNum_adAt, instNum_boxAt, q, numSub_bvar] at h1
  have hmp := proofSearchISigma1_mp (proofSearchISigma1_mp h1 h2) h3
  refine proofSearchISigma1_mono ?_ hmp
  generalize sentTokLen ψ = n2
  generalize sentTokLen φ = n1
  generalize Nat.log2 b = lb
  generalize Nat.log2 a = la
  have e1 : c1 * (10 * (la + lb + n1 + n2) + 8 + 1) ≤ 10 * c1 * (la + lb + n1 + n2 + 1) ^ 2 := by
    have e : 10 * c1 * (la + lb + n1 + n2 + 1) ^ 2 =
        c1 * (10 * ((la + lb + n1 + n2 + 1) * (la + lb + n1 + n2 + 1))) := by ring
    rw [e]; exact Nat.mul_le_mul_left c1 (by nlinarith)
  have e2 : K * (la + lb + 1) ^ 2 ≤ K * (la + lb + n1 + n2 + 1) ^ 2 :=
    Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) 2)
  have e3 : c2 * (n1 + n2 + 1) ^ 2 ≤ c2 * (la + lb + n1 + n2 + 1) ^ 2 :=
    Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (by omega) 2)
  have e4 : 1 ≤ (la + lb + n1 + n2 + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e : (10 * c1 + K + c2 + 2) * (la + lb + n1 + n2 + 1) ^ 2 =
      10 * c1 * (la + lb + n1 + n2 + 1) ^ 2 + K * (la + lb + n1 + n2 + 1) ^ 2 +
        c2 * (la + lb + n1 + n2 + 1) ^ 2 + 2 * (la + lb + n1 + n2 + 1) ^ 2 := by ring
  omega

end SOA.Logic.ArithPA
