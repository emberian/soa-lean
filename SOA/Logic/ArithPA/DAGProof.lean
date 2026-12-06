import SOA.Logic.ArithPA.SyntaxCode

set_option autoImplicit false

/-!
# Computable First-Order Hilbert-DAG Proof System for `𝗣𝗔` and `𝗜𝚺₁`

Defines a concrete, strictly backward-referencing DAG proof system (`PADAGProof`) over raw
first-order arithmetic `ℒₒᵣ`, with:

* **100% computable proof verification and bounded search (`def`, NOT `noncomputable`):**
  `checkPADAG`, `checkISigma1DAG`, `dagProofLen`, `enumPADAG`, `proofSearchPA`, and
  `proofSearchISigma1`.
* **Exact `1×` subtheory embedding:** every `checkISigma1DAG` proof is a valid `checkPADAG`
  proof of the exact same length (`proofSearchISigma1_sound_pa`).
* **Semantic soundness:** every `checkPADAG`-valid proof yields `𝗣𝗔 ⊢ σ` (hence `ℕ↓[ℒₒᵣ] ⊧ σ`),
  and every `checkISigma1DAG`-valid proof yields `𝗜𝚺₁ ⊢ σ`.
* **Exact additive Modus Ponens (`dag_mp`):** concatenating proofs of `φ 🡒 ψ` (length `a`) and
  `φ` (length `b`) produces a proof of `ψ` of exact length `a + b + 1` (`c_mp = 1`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### 0. Rewriting Invariance of `isPosTerm`, `isDelta0` and `bpRanks` -/

lemma isPosTerm_bShift {ξ : Type*} {n : ℕ} (t : Semiterm ℒₒᵣ ξ n) :
    isPosTerm (Rew.bShift t) = true := by
  induction t with
  | bvar x => simp [isPosTerm]
  | fvar x => simp [isPosTerm]
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => simp [Rew.func, isPosTerm]
    | 0, .one => simp [Rew.func, isPosTerm]
    | 2, .add => simp [Rew.func, isPosTerm, ih 0, ih 1]
    | 2, .mul => simp [Rew.func, isPosTerm, ih 0, ih 1]

lemma isPosTerm_rew_q {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (t : Semiterm ℒₒᵣ ξ₁ (n₁ + 1)) :
    isPosTerm (ω.q t) = isPosTerm t := by
  induction t with
  | bvar x =>
    cases x using Fin.cases with
    | zero => simp [Rew.q, isPosTerm]
    | succ i =>
      have hq : ω.q (#i.succ) = Rew.bShift (ω #i) := by simp [Rew.q]
      rw [hq, isPosTerm_bShift]
      simp [isPosTerm]
  | fvar x =>
    have hq : ω.q (&x) = Rew.bShift (ω &x) := by simp [Rew.q]
    rw [hq, isPosTerm_bShift]
    rfl
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero => simp [Rew.func, isPosTerm]
    | 0, .one => simp [Rew.func, isPosTerm]
    | 2, .add => simp [Rew.func, isPosTerm, ih 0, ih 1]
    | 2, .mul => simp [Rew.func, isPosTerm, ih 0, ih 1]

lemma isDelta0_rew {ξ₁ ξ₂ : Type*} : {n₁ n₂ : ℕ} → (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) →
    (φ : ArithmeticSemiformula ξ₁ n₁) → isDelta0 (ω ▹ φ) = isDelta0 φ
  | _, _, _, ⊤ => rfl
  | _, _, _, ⊥ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, _, .nrel _ _ => rfl
  | _, _, ω, φ ⋏ ψ => by
      change isDelta0 ((ω ▹ φ) ⋏ (ω ▹ ψ)) = _
      simp [isDelta0, isDelta0_rew ω φ, isDelta0_rew ω ψ]
  | _, _, ω, φ ⋎ ψ => by
      change isDelta0 ((ω ▹ φ) ⋎ (ω ▹ ψ)) = _
      simp [isDelta0, isDelta0_rew ω φ, isDelta0_rew ω ψ]
  | _, _, ω, ∀¹ φ => by
      cases φ with
      | or l r =>
        cases l with
        | @nrel _ ar relSym v =>
          match ar, relSym with
          | 2, .lt =>
            change isDelta0 (∀¹ (Semiformula.nrel Language.ORing.Rel.lt (ω.q ∘ v) ⋎ (ω.q ▹ r))) = _
            cases hv0 : v 0 with
            | bvar idx =>
              cases idx with
              | mk val hlt =>
                cases val with
                | zero =>
                  have hq0 : ω.q (v 0) = #0 := by rw [hv0]; simp [Rew.q]
                  change (match ω.q (v 0) with | #⟨0, _⟩ => isPosTerm (ω.q (v 1)) && isDelta0 (ω.q ▹ r) | _ => false) =
                    (match v 0 with | #⟨0, _⟩ => isPosTerm (v 1) && isDelta0 r | _ => false)
                  rw [hq0, hv0, isPosTerm_rew_q, isDelta0_rew]; rfl
                | succ k =>
                  have hne : isPosTerm (ω.q (v 0)) = true := by
                    rw [isPosTerm_rew_q, hv0]; simp [isPosTerm]
                  change (match ω.q (v 0) with | #⟨0, _⟩ => _ | _ => false) =
                    (match v 0 with | #⟨0, _⟩ => _ | _ => false)
                  cases hqv : ω.q (v 0) with
                  | bvar j =>
                    cases j with
                    | mk jv hj =>
                      cases jv with
                      | zero => rw [hqv] at hne; simp [isPosTerm] at hne
                      | succ _ => rw [hv0]; simp
                  | fvar _ => rw [hv0]; simp
                  | func _ _ => rw [hv0]; simp
            | fvar _ =>
              have hne : isPosTerm (ω.q (v 0)) = true := by
                rw [isPosTerm_rew_q, hv0]; simp [isPosTerm]
              change (match ω.q (v 0) with | #⟨0, _⟩ => _ | _ => false) =
                (match v 0 with | #⟨0, _⟩ => _ | _ => false)
              cases hqv : ω.q (v 0) with
              | bvar j =>
                cases j with
                | mk jv hj =>
                  cases jv with
                  | zero => rw [hqv] at hne; simp [isPosTerm] at hne
                  | succ _ => rw [hv0]; simp
              | fvar _ => rw [hv0]
              | func _ _ => rw [hv0]
            | func _ _ =>
              change (match ω.q (v 0) with | #⟨0, _⟩ => _ | _ => false) =
                (match v 0 with | #⟨0, _⟩ => _ | _ => false)
              rw [hv0]; simp [Rew.func]
          | 2, .eq => rfl
        | verum => rfl
        | falsum => rfl
        | rel _ _ => rfl
        | and _ _ => rfl
        | or _ _ => rfl
        | all _ => rfl
        | exs _ => rfl
      | verum => rfl
      | falsum => rfl
      | rel _ _ => rfl
      | nrel _ _ => rfl
      | and _ _ => rfl
      | all _ => rfl
      | exs _ => rfl
  | _, _, ω, ∃¹ φ => by
      cases φ with
      | and l r =>
        cases l with
        | @rel _ ar relSym v =>
          match ar, relSym with
          | 2, .lt =>
            change isDelta0 (∃¹ (Semiformula.rel Language.ORing.Rel.lt (ω.q ∘ v) ⋏ (ω.q ▹ r))) = _
            cases hv0 : v 0 with
            | bvar idx =>
              cases idx with
              | mk val hlt =>
                cases val with
                | zero =>
                  have hq0 : ω.q (v 0) = #0 := by rw [hv0]; simp [Rew.q]
                  change (match ω.q (v 0) with | #⟨0, _⟩ => isPosTerm (ω.q (v 1)) && isDelta0 (ω.q ▹ r) | _ => false) =
                    (match v 0 with | #⟨0, _⟩ => isPosTerm (v 1) && isDelta0 r | _ => false)
                  rw [hq0, hv0, isPosTerm_rew_q, isDelta0_rew]; rfl
                | succ k =>
                  have hne : isPosTerm (ω.q (v 0)) = true := by
                    rw [isPosTerm_rew_q, hv0]; simp [isPosTerm]
                  change (match ω.q (v 0) with | #⟨0, _⟩ => _ | _ => false) =
                    (match v 0 with | #⟨0, _⟩ => _ | _ => false)
                  cases hqv : ω.q (v 0) with
                  | bvar j =>
                    cases j with
                    | mk jv hj =>
                      cases jv with
                      | zero => rw [hqv] at hne; simp [isPosTerm] at hne
                      | succ _ => rw [hv0]; simp
                  | fvar _ => rw [hv0]; simp
                  | func _ _ => rw [hv0]; simp
            | fvar _ =>
              have hne : isPosTerm (ω.q (v 0)) = true := by
                rw [isPosTerm_rew_q, hv0]; simp [isPosTerm]
              change (match ω.q (v 0) with | #⟨0, _⟩ => _ | _ => false) =
                (match v 0 with | #⟨0, _⟩ => _ | _ => false)
              cases hqv : ω.q (v 0) with
              | bvar j =>
                cases j with
                | mk jv hj =>
                  cases jv with
                  | zero => rw [hqv] at hne; simp [isPosTerm] at hne
                  | succ _ => rw [hv0]; simp
              | fvar _ => rw [hv0]
              | func _ _ => rw [hv0]
            | func _ _ =>
              change (match ω.q (v 0) with | #⟨0, _⟩ => _ | _ => false) =
                (match v 0 with | #⟨0, _⟩ => _ | _ => false)
              rw [hv0]; simp [Rew.func]
          | 2, .eq => rfl
        | verum => rfl
        | falsum => rfl
        | nrel _ _ => rfl
        | and _ _ => rfl
        | or _ _ => rfl
        | all _ => rfl
        | exs _ => rfl
      | verum => rfl
      | falsum => rfl
      | rel _ _ => rfl
      | nrel _ _ => rfl
      | or _ _ => rfl
      | all _ => rfl
      | exs _ => rfl

theorem bpRanks_rew {ξ₁ ξ₂ : Type*} : {n₁ n₂ : ℕ} → (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) →
    (φ : ArithmeticSemiformula ξ₁ n₁) → bpRanks (ω ▹ φ) = bpRanks φ
  | _, _, _, ⊤ => rfl
  | _, _, _, ⊥ => rfl
  | _, _, _, .rel _ _ => rfl
  | _, _, _, .nrel _ _ => rfl
  | _, _, ω, φ ⋏ ψ => by
      change bpRanks ((ω ▹ φ) ⋏ (ω ▹ ψ)) = _
      simp [bpRanks, bpRanks_rew ω φ, bpRanks_rew ω ψ]
  | _, _, ω, φ ⋎ ψ => by
      change bpRanks ((ω ▹ φ) ⋎ (ω ▹ ψ)) = _
      simp [bpRanks, bpRanks_rew ω φ, bpRanks_rew ω ψ]
  | _, _, ω, ∀¹ φ => by
      change bpRanks (∀¹ (ω.q ▹ φ)) = _
      simp only [bpRanks]
      have hd : isDelta0 (∀¹ (ω.q ▹ φ)) = isDelta0 (∀¹ φ) := isDelta0_rew ω (∀¹ φ)
      rw [hd, bpRanks_rew ω.q φ]
  | _, _, ω, ∃¹ φ => by
      change bpRanks (∃¹ (ω.q ▹ φ)) = _
      simp only [bpRanks]
      have hd : isDelta0 (∃¹ (ω.q ▹ φ)) = isDelta0 (∃¹ φ) := isDelta0_rew ω (∃¹ φ)
      rw [hd, bpRanks_rew ω.q φ]

/-! ### 1. Explicit Finite Enumeration of `𝗣𝗔⁻` Axioms -/

/-- Exact finite list of all 26 axioms of `Foundation`'s `𝗣𝗔⁻` (`𝗘𝗤 ℒₒᵣ` + `PeanoMinus.Axiom`). -/
def paMinusAxioms : List ArithmeticSentence :=
  [ Theory.Eq.refl ℒₒᵣ,
    Theory.Eq.symm ℒₒᵣ,
    Theory.Eq.trans ℒₒᵣ,
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.zero,
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.one,
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.add,
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.mul,
    Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.eq,
    Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.lt,
    PeanoMinus.Axiom.addZero,
    PeanoMinus.Axiom.addAssoc,
    PeanoMinus.Axiom.addComm,
    PeanoMinus.Axiom.addEqOfLt,
    PeanoMinus.Axiom.zeroLe,
    PeanoMinus.Axiom.zeroLtOne,
    PeanoMinus.Axiom.oneLeOfZeroLt,
    PeanoMinus.Axiom.addLtAdd,
    PeanoMinus.Axiom.mulZero,
    PeanoMinus.Axiom.mulOne,
    PeanoMinus.Axiom.mulAssoc,
    PeanoMinus.Axiom.mulComm,
    PeanoMinus.Axiom.mulLtMul,
    PeanoMinus.Axiom.distr,
    PeanoMinus.Axiom.ltIrrefl,
    PeanoMinus.Axiom.ltTrans,
    PeanoMinus.Axiom.ltTri ]

lemma paMinusAxioms_length : paMinusAxioms.length = 26 := rfl

/-- `paMinusAxioms` enumerates `𝗣𝗔⁻` exactly. -/
theorem mem_paMinusAxioms_iff (σ : ArithmeticSentence) :
    σ ∈ paMinusAxioms ↔ σ ∈ 𝗣𝗔⁻ := by
  constructor
  · intro h
    simp only [paMinusAxioms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.refl
    · exact IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.symm
    · exact IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.trans
    · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
    · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.relExt _)
    · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.relExt _)
    · exact IsPeanoMinusAxiom.addZero
    · exact IsPeanoMinusAxiom.addAssoc
    · exact IsPeanoMinusAxiom.addComm
    · exact IsPeanoMinusAxiom.addEqOfLt
    · exact IsPeanoMinusAxiom.zeroLe
    · exact IsPeanoMinusAxiom.zeroLtOne
    · exact IsPeanoMinusAxiom.oneLeOfZeroLt
    · exact IsPeanoMinusAxiom.addLtAdd
    · exact IsPeanoMinusAxiom.mulZero
    · exact IsPeanoMinusAxiom.mulOne
    · exact IsPeanoMinusAxiom.mulAssoc
    · exact IsPeanoMinusAxiom.mulComm
    · exact IsPeanoMinusAxiom.mulLtMul
    · exact IsPeanoMinusAxiom.distr
    · exact IsPeanoMinusAxiom.ltIrrefl
    · exact IsPeanoMinusAxiom.ltTrans
    · exact IsPeanoMinusAxiom.ltTri
  · intro h
    cases h with
    | equal _ heq =>
      cases heq with
      | refl => simp [paMinusAxioms]
      | symm => simp [paMinusAxioms]
      | trans => simp [paMinusAxioms]
      | funcExt f => cases f <;> simp [paMinusAxioms]
      | relExt r => cases r <;> simp [paMinusAxioms]
    | addZero => simp [paMinusAxioms]
    | addAssoc => simp [paMinusAxioms]
    | addComm => simp [paMinusAxioms]
    | addEqOfLt => simp [paMinusAxioms]
    | zeroLe => simp [paMinusAxioms]
    | zeroLtOne => simp [paMinusAxioms]
    | oneLeOfZeroLt => simp [paMinusAxioms]
    | addLtAdd => simp [paMinusAxioms]
    | mulZero => simp [paMinusAxioms]
    | mulOne => simp [paMinusAxioms]
    | mulAssoc => simp [paMinusAxioms]
    | mulComm => simp [paMinusAxioms]
    | mulLtMul => simp [paMinusAxioms]
    | distr => simp [paMinusAxioms]
    | ltIrrefl => simp [paMinusAxioms]
    | ltTrans => simp [paMinusAxioms]
    | ltTri => simp [paMinusAxioms]

/-- Fixed boolean-prenex rank ceiling for `checkISigma1DAG` (`R = 10`). -/
def ISIGMA1_RANK_BOUND : ℕ := 10

/-! ### 2. Concrete DAG Record Types & Proof Length -/

/-- Term DAG node: `tag ∈ {0=zero, 1=one, 2=bvar, 3=fvar, 4=add, 5=mul}`. -/
structure TermRec where
  tag   : ℕ
  a1    : ℕ
  a2    : ℕ
  minBv : ℕ
  pos   : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Formula DAG node: `tag ∈ {0=⊤, 1=⊥, 2==, 3=≠, 4=<, 5=≮, 6=⋏, 7=⋎, 8=∀, 9=∃}`. -/
structure FormRec where
  tag : ℕ
  a1  : ℕ
  a2  : ℕ
  bv  : ℕ
  neg : ℕ
  sr  : ℕ
  pr  : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Local rewrite witness node: `kind ∈ {0=subst0(tIdx), 1=substSucc, 2=fix, 3=bShift0}`. -/
structure RwRec where
  isForm : ℕ
  kind   : ℕ
  tIdx   : ℕ
  depth  : ℕ
  src    : ℕ
  dst    : ℕ
  c1     : ℕ
  c2     : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Hilbert proof step node:
`rule ∈ {0=Verum, 1=K, 2=S, 3=Contra, 4=AllElim, 5=AllDist, 6=AllVac, 7=PAminus, 8=Ind, 9=MP, 10=Gen, 11=ParseMP}`. -/
structure StepRec where
  form : ℕ
  rule : ℕ
  a1   : ℕ
  a2   : ℕ
  a3   : ℕ := 0
  a4   : ℕ := 0
  deriving DecidableEq, Repr, Inhabited

/-- Prefix-free Polish parse table node linking base-32 token strings to DAG nodes. -/
structure ParseRec where
  tok    : ℕ
  endPos : ℕ
  node   : ℕ
  isForm : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Concrete, flat, backward-referencing first-order Hilbert-DAG proof over `ℒₒᵣ`. -/
structure PADAGProof where
  terms  : List TermRec
  forms  : List FormRec
  rws    : List RwRec
  steps  : List StepRec
  parse  : List ParseRec
  conclP : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Length contribution of a single term node (charging `a1` only for `bvar`/`fvar` indices). -/
def TermRec.cost (r : TermRec) : ℕ :=
  1 + match r.tag with
    | 2 | 3 => r.a1
    | _ => 0

/-- Proper computable proof length: additive across concatenation, positive on every valid proof,
and bounding all record counts and variable indices so `{P | dagProofLen P ≤ k}` is finite. -/
def dagProofLen (P : PADAGProof) : ℕ :=
  (P.terms.map TermRec.cost).sum + P.forms.length + P.rws.length +
    P.steps.length + P.parse.length

lemma terms_length_le_cost_sum (ts : List TermRec) :
    ts.length ≤ (ts.map TermRec.cost).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, TermRec.cost]
    omega

lemma lengths_le_dagProofLen (P : PADAGProof) :
    P.terms.length + P.forms.length + P.rws.length + P.steps.length + P.parse.length ≤
      dagProofLen P := by
  have h := terms_length_le_cost_sum P.terms
  simp only [dagProofLen]; omega

lemma term_var_le_dagProofLen {P : PADAGProof} {r : TermRec} (hr : r ∈ P.terms)
    (htag : r.tag = 2 ∨ r.tag = 3) : r.a1 < dagProofLen P := by
  have h1 : r.cost ≤ (P.terms.map TermRec.cost).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have h2 : r.a1 + 1 ≤ r.cost := by
    rcases htag with h | h <;> simp [TermRec.cost, h]
  simp only [dagProofLen]; omega

/-! ### 3. Local Computable DAG Verifier (`checkPADAG`, `checkISigma1DAG`) -/

/-- Check local validity of `terms[i]`. -/
def termRecOk (terms : List TermRec) (i : ℕ) : Bool :=
  match terms[i]? with
  | none => false
  | some r =>
    match r.tag with
    | 0 | 1 => r.a1 == 0 && r.a2 == 0 && r.minBv == 0 && r.pos == 1
    | 2 => r.a2 == 0 && r.minBv == r.a1 + 1 && r.pos == (if r.a1 == 0 then 0 else 1)
    | 3 => r.a2 == 0 && r.minBv == 0 && r.pos == 1
    | 4 | 5 =>
      decide (r.a1 < i) && decide (r.a2 < i) &&
      match terms[r.a1]?, terms[r.a2]? with
      | some tl, some tr =>
        r.minBv == max tl.minBv tr.minBv && r.pos == min tl.pos tr.pos
      | _, _ => false
    | _ => false

/-- Helper: check if `forms[body]` is `(#0 ≮ t) ⋎ ψ` with `t.Positive` and `ψ` `Δ₀`. -/
def isBallBody (terms : List TermRec) (forms : List FormRec) (body : ℕ) : Bool :=
  match forms[body]? with
  | some fb =>
    fb.tag == 7 &&
    match forms[fb.a1]?, forms[fb.a2]? with
    | some fl, some fr =>
      fl.tag == 5 && fr.sr == 0 && fr.pr == 0 &&
      match terms[fl.a1]?, terms[fl.a2]? with
      | some t0, some t1 => t0.tag == 2 && t0.a1 == 0 && t1.pos == 1
      | _, _ => false
    | _, _ => false
  | none => false

/-- Helper: check if `forms[body]` is `(#0 < t) ⋏ ψ` with `t.Positive` and `ψ` `Δ₀`. -/
def isBexBody (terms : List TermRec) (forms : List FormRec) (body : ℕ) : Bool :=
  match forms[body]? with
  | some fb =>
    fb.tag == 6 &&
    match forms[fb.a1]?, forms[fb.a2]? with
    | some fl, some fr =>
      fl.tag == 4 && fr.sr == 0 && fr.pr == 0 &&
      match terms[fl.a1]?, terms[fl.a2]? with
      | some t0, some t1 => t0.tag == 2 && t0.a1 == 0 && t1.pos == 1
      | _, _ => false
    | _, _ => false
  | none => false

/-- Check local structural + `bv` + `bpRank` validity of `forms[i]`. -/
def formStructOk (terms : List TermRec) (forms : List FormRec) (i : ℕ) : Bool :=
  match forms[i]? with
  | none => false
  | some r =>
    decide (r.bv ≤ forms.length) && decide (r.neg < forms.length) &&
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

/-- Check local De Morgan negation consistency of `forms[i].neg`. -/
def formNegOk (forms : List FormRec) (i : ℕ) : Bool :=
  match forms[i]? with
  | none => false
  | some r =>
    match forms[r.neg]? with
    | none => false
    | some rn =>
      rn.neg == i && rn.bv == r.bv && rn.sr == r.pr && rn.pr == r.sr &&
      match r.tag with
      | 0 => rn.tag == 1
      | 1 => rn.tag == 0
      | 2 => rn.tag == 3 && rn.a1 == r.a1 && rn.a2 == r.a2
      | 3 => rn.tag == 2 && rn.a1 == r.a1 && rn.a2 == r.a2
      | 4 => rn.tag == 5 && rn.a1 == r.a1 && rn.a2 == r.a2
      | 5 => rn.tag == 4 && rn.a1 == r.a1 && rn.a2 == r.a2
      | 6 =>
        rn.tag == 7 &&
        match forms[r.a1]?, forms[r.a2]? with
        | some fl, some fr => rn.a1 == fl.neg && rn.a2 == fr.neg
        | _, _ => false
      | 7 =>
        rn.tag == 6 &&
        match forms[r.a1]?, forms[r.a2]? with
        | some fl, some fr => rn.a1 == fl.neg && rn.a2 == fr.neg
        | _, _ => false
      | 8 =>
        rn.tag == 9 &&
        match forms[r.a1]? with
        | some fb => rn.a1 == fb.neg
        | none => false
      | 9 =>
        rn.tag == 8 &&
        match forms[r.a1]? with
        | some fb => rn.a1 == fb.neg
        | none => false
      | _ => false

/-- Check local validity of rewrite witness `rws[e]`. -/
def rwRecOk (terms : List TermRec) (forms : List FormRec) (rws : List RwRec) (e : ℕ) : Bool :=
  match rws[e]? with
  | none => false
  | some r =>
    decide (r.kind < 4) && decide (r.depth ≤ forms.length) &&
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

/-- Check local validity of Polish parse table entry `parse[j]`. -/
def parseRecOk (terms : List TermRec) (forms : List FormRec) (parse : List ParseRec) (j : ℕ) :
    Bool :=
  match parse[j]? with
  | none => false
  | some r =>
    decide (j < r.endPos) && decide (r.endPos ≤ parse.length) &&
    match r.isForm with
    | 0 =>
      decide (r.node < terms.length) &&
      match terms[r.node]? with
      | none => false
      | some tn =>
        match r.tok with
        | 1 => r.endPos == j + 1 && tn.tag == 0
        | 2 => r.endPos == j + 1 && tn.tag == 1
        | 5 => r.endPos == j + 1 && tn.tag == 2 && tn.a1 == 0
        | 6 =>
          decide (j + 1 < parse.length) &&
          match parse[j + 1]? with
          | some p1 =>
            p1.isForm == 0 && r.endPos == p1.endPos && tn.tag == 2 &&
            match terms[p1.node]? with
            | some tn1 => tn1.tag == 2 && tn.a1 == tn1.a1 + 1
            | none => false
          | none => false
        | 3 | 4 =>
          decide (j + 1 < parse.length) &&
          match parse[j + 1]? with
          | some p1 =>
            p1.isForm == 0 && decide (p1.endPos < parse.length) &&
            match parse[p1.endPos]? with
            | some p2 =>
              p2.isForm == 0 && r.endPos == p2.endPos &&
              tn.tag == r.tok + 1 && tn.a1 == p1.node && tn.a2 == p2.node
            | none => false
          | none => false
        | _ => false
    | 1 =>
      decide (r.node < forms.length) &&
      match forms[r.node]? with
      | none => false
      | some fn =>
        match r.tok with
        | 7 => r.endPos == j + 1 && fn.tag == 0
        | 8 => r.endPos == j + 1 && fn.tag == 1
        | 9 | 10 | 11 | 12 =>
          decide (j + 1 < parse.length) &&
          match parse[j + 1]? with
          | some p1 =>
            p1.isForm == 0 && decide (p1.endPos < parse.length) &&
            match parse[p1.endPos]? with
            | some p2 =>
              p2.isForm == 0 && r.endPos == p2.endPos &&
              fn.tag == r.tok - 7 && fn.a1 == p1.node && fn.a2 == p2.node
            | none => false
          | none => false
        | 13 | 14 =>
          decide (j + 1 < parse.length) &&
          match parse[j + 1]? with
          | some p1 =>
            p1.isForm == 1 && decide (p1.endPos < parse.length) &&
            match parse[p1.endPos]? with
            | some p2 =>
              p2.isForm == 1 && r.endPos == p2.endPos &&
              fn.tag == r.tok - 7 && fn.a1 == p1.node && fn.a2 == p2.node
            | none => false
          | none => false
        | 15 | 16 =>
          decide (j + 1 < parse.length) &&
          match parse[j + 1]? with
          | some p1 =>
            p1.isForm == 1 && r.endPos == p1.endPos &&
            fn.tag == r.tok - 7 && fn.a1 == p1.node
          | none => false
        | _ => false
    | _ => false

lemma parseRecOk_some {terms : List TermRec} {forms : List FormRec} {parse : List ParseRec}
    {j : ℕ} {r : ParseRec} (h : parse[j]? = some r) :
    parseRecOk terms forms parse j =
      (decide (j < r.endPos) && decide (r.endPos ≤ parse.length) &&
      match r.isForm with
      | 0 =>
        decide (r.node < terms.length) &&
        match terms[r.node]? with
        | none => false
        | some tn =>
          match r.tok with
          | 1 => r.endPos == j + 1 && tn.tag == 0
          | 2 => r.endPos == j + 1 && tn.tag == 1
          | 5 => r.endPos == j + 1 && tn.tag == 2 && tn.a1 == 0
          | 6 =>
            decide (j + 1 < parse.length) &&
            match parse[j + 1]? with
            | some p1 =>
              p1.isForm == 0 && r.endPos == p1.endPos && tn.tag == 2 &&
              match terms[p1.node]? with
              | some tn1 => tn1.tag == 2 && tn.a1 == tn1.a1 + 1
              | none => false
            | none => false
          | 3 | 4 =>
            decide (j + 1 < parse.length) &&
            match parse[j + 1]? with
            | some p1 =>
              p1.isForm == 0 && decide (p1.endPos < parse.length) &&
              match parse[p1.endPos]? with
              | some p2 =>
                p2.isForm == 0 && r.endPos == p2.endPos &&
                tn.tag == r.tok + 1 && tn.a1 == p1.node && tn.a2 == p2.node
              | none => false
            | none => false
          | _ => false
      | 1 =>
        decide (r.node < forms.length) &&
        match forms[r.node]? with
        | none => false
        | some fn =>
          match r.tok with
          | 7 => r.endPos == j + 1 && fn.tag == 0
          | 8 => r.endPos == j + 1 && fn.tag == 1
          | 9 | 10 | 11 | 12 =>
            decide (j + 1 < parse.length) &&
            match parse[j + 1]? with
            | some p1 =>
              p1.isForm == 0 && decide (p1.endPos < parse.length) &&
              match parse[p1.endPos]? with
              | some p2 =>
                p2.isForm == 0 && r.endPos == p2.endPos &&
                fn.tag == r.tok - 7 && fn.a1 == p1.node && fn.a2 == p2.node
              | none => false
            | none => false
          | 13 | 14 =>
            decide (j + 1 < parse.length) &&
            match parse[j + 1]? with
            | some p1 =>
              p1.isForm == 1 && decide (p1.endPos < parse.length) &&
              match parse[p1.endPos]? with
              | some p2 =>
                p2.isForm == 1 && r.endPos == p2.endPos &&
                fn.tag == r.tok - 7 && fn.a1 == p1.node && fn.a2 == p2.node
              | none => false
            | none => false
          | 15 | 16 =>
            decide (j + 1 < parse.length) &&
            match parse[j + 1]? with
            | some p1 =>
              p1.isForm == 1 && r.endPos == p1.endPos &&
              fn.tag == r.tok - 7 && fn.a1 == p1.node
            | none => false
          | _ => false
      | _ => false) := by
  rw [parseRecOk, h]

/-- Extract the token list of the parse segment starting at `pIdx`. -/
def parseSegTokens (parse : List ParseRec) (pIdx : ℕ) : List ℕ :=
  match parse[pIdx]? with
  | none => []
  | some r => ((parse.drop pIdx).take (r.endPos - pIdx)).map ParseRec.tok

/-- Helper: unwrap an implication `p 🡒 q = ∼p ⋎ q` in `forms`, returning `some (p, q)`. -/
def unwrapImp (forms : List FormRec) (idx : ℕ) : Option (ℕ × ℕ) :=
  match forms[idx]? with
  | some f =>
    if f.tag == 7 then
      match forms[f.a1]? with
      | some fl => some (fl.neg, f.a2)
      | none => none
    else none
  | none => none

/-- Check local validity of proof step `steps[i]`.
When `restrictISigma1 = true`, `axInd` requires `forms[φ].sr ≤ 1`. -/
def stepRecOk (restrictISigma1 : Bool) (P : PADAGProof) (i : ℕ) : Bool :=
  match P.steps[i]? with
  | none => false
  | some s =>
    decide (s.form < P.forms.length) &&
    match P.forms[s.form]? with
    | none => false
    | some sf =>
      sf.bv == 0 && (s.rule == 11 || (s.a3 == 0 && s.a4 == 0)) &&
      match s.rule with
      | 0 => s.a1 == 0 && s.a2 == 0 && sf.tag == 0
      | 1 =>
        s.a1 == 0 && s.a2 == 0 &&
        match unwrapImp P.forms s.form with
        | some (p, rhs) =>
          match unwrapImp P.forms rhs with
          | some (_, p') => p == p'
          | none => false
        | none => false
      | 2 =>
        s.a1 == 0 && s.a2 == 0 &&
        match unwrapImp P.forms s.form with
        | some (lhs, rhs) =>
          match unwrapImp P.forms lhs, unwrapImp P.forms rhs with
          | some (p1, qr), some (pq, pr) =>
            match unwrapImp P.forms qr, unwrapImp P.forms pq, unwrapImp P.forms pr with
            | some (q1, r1), some (p2, q2), some (p3, r2) =>
              p1 == p2 && p1 == p3 && q1 == q2 && r1 == r2
            | _, _, _ => false
          | _, _ => false
        | none => false
      | 3 =>
        s.a1 == 0 && s.a2 == 0 &&
        match unwrapImp P.forms s.form with
        | some (lhs, rhs) =>
          match unwrapImp P.forms lhs, unwrapImp P.forms rhs with
          | some (np, nq), some (q, p) =>
            match P.forms[p]?, P.forms[q]? with
            | some fp, some fq => np == fp.neg && nq == fq.neg
            | _, _ => false
          | _, _ => false
        | none => false
      | 4 =>
        s.a2 == 0 && decide (s.a1 < P.rws.length) &&
        match unwrapImp P.forms s.form, P.rws[s.a1]? with
        | some (lhs, rhs), some rw =>
          match P.forms[lhs]? with
          | some fl =>
            fl.tag == 8 && rw.isForm == 1 && rw.kind == 0 &&
            rw.depth == 0 && rw.src == fl.a1 && rw.dst == rhs
          | none => false
        | _, _ => false
      | 5 =>
        s.a1 == 0 && s.a2 == 0 &&
        match unwrapImp P.forms s.form with
        | some (lhs, rhs) =>
          match P.forms[lhs]?, unwrapImp P.forms rhs with
          | some fl, some (ap, aq) =>
            fl.tag == 8 &&
            match unwrapImp P.forms fl.a1, P.forms[ap]?, P.forms[aq]? with
            | some (p1, q1), some fap, some faq =>
              fap.tag == 8 && faq.tag == 8 && fap.a1 == p1 && faq.a1 == q1
            | _, _, _ => false
          | _, _ => false
        | none => false
      | 6 =>
        s.a2 == 0 && decide (s.a1 < P.rws.length) &&
        match unwrapImp P.forms s.form, P.rws[s.a1]? with
        | some (lhs, rhs), some rw =>
          match P.forms[rhs]? with
          | some fr =>
            fr.tag == 8 && rw.isForm == 1 && rw.kind == 3 &&
            rw.depth == 0 && rw.src == lhs && rw.dst == fr.a1
          | none => false
        | _, _ => false
      | 7 =>
        decide (s.a1 < paMinusAxioms.length) && decide (s.a2 < P.parse.length) &&
        match paMinusAxioms[s.a1]?, P.parse[s.a2]? with
        | some ax, some pr =>
          pr.isForm == 1 && pr.node == s.form &&
          parseSegTokens P.parse s.a2 == toksOfForm ax
        | _, _ => false
      | 8 =>
        decide (s.a1 < P.rws.length) && decide (s.a2 < P.rws.length) &&
        match unwrapImp P.forms s.form, P.rws[s.a1]?, P.rws[s.a2]? with
        | some (phi0, rhs), some rw0, some rwS =>
          match unwrapImp P.forms rhs with
          | some (stepAll, conclAll) =>
            match P.forms[stepAll]?, P.forms[conclAll]? with
            | some fsa, some fca =>
              fsa.tag == 8 && fca.tag == 8 &&
              match unwrapImp P.forms fsa.a1, P.terms[rw0.tIdx]?, P.forms[fca.a1]? with
              | some (phi1, phiS), some tz, some fphi =>
                phi1 == fca.a1 &&
                rw0.isForm == 1 && rw0.kind == 0 && tz.tag == 0 &&
                rw0.depth == 0 && rw0.src == phi1 && rw0.dst == phi0 &&
                rwS.isForm == 1 && rwS.kind == 1 &&
                rwS.depth == 0 && rwS.src == phi1 && rwS.dst == phiS &&
                (!restrictISigma1 || decide (fphi.sr ≤ 1))
              | _, _, _ => false
            | _, _ => false
          | none => false
        | _, _, _ => false
      | 9 =>
        decide (s.a1 < i) && decide (s.a2 < i) &&
        match P.steps[s.a1]?, P.steps[s.a2]? with
        | some s1, some s2 =>
          match unwrapImp P.forms s1.form with
          | some (p, q) => p == s2.form && q == s.form
          | none => false
        | _, _ => false
      | 10 =>
        decide (s.a1 < i) && decide (s.a2 < P.rws.length) &&
        match P.steps[s.a1]?, P.rws[s.a2]? with
        | some s1, some rw =>
          sf.tag == 8 && rw.isForm == 1 && rw.kind == 2 &&
          rw.depth == 0 && rw.src == s1.form && rw.dst == sf.a1
        | _, _ => false
      | 11 =>
        decide (s.a1 < i) && decide (s.a2 < i) &&
        decide (s.a3 < P.parse.length) && decide (s.a4 < P.parse.length) &&
        decide (s.a3 + 1 < P.parse.length) &&
        match P.steps[s.a1]?, P.steps[s.a2]?, P.parse[s.a3]?, P.parse[s.a4]?, P.parse[s.a3 + 1]? with
        | some s1, some s2, some pImp, some pAnt, some pL =>
          pImp.isForm == 1 && pImp.node == s1.form && pImp.tok == TOK_OR &&
          pAnt.isForm == 1 && pAnt.node == s2.form &&
          decide (pL.endPos < P.parse.length) &&
          match P.parse[pL.endPos]? with
          | some pR =>
            pR.node == s.form &&
            parseSegTokens P.parse (s.a3 + 1) == (parseSegTokens P.parse s.a4).map flipTok
          | none => false
        | _, _, _, _, _ => false
      | _ => false

/-- Core computable checker for a `PADAGProof` (shared between `𝗣𝗔` and `𝗜𝚺₁`). -/
def checkDAGCore (restrictISigma1 : Bool) (P : PADAGProof) (σ : ArithmeticSentence) : Bool :=
  decide (0 < P.steps.length) &&
  decide (P.conclP < P.parse.length) &&
  (List.range P.terms.length).all (termRecOk P.terms) &&
  (List.range P.forms.length).all (formStructOk P.terms P.forms) &&
  (List.range P.forms.length).all (formNegOk P.forms) &&
  (!restrictISigma1 ||
    P.forms.all fun f => decide (f.sr ≤ ISIGMA1_RANK_BOUND) && decide (f.pr ≤ ISIGMA1_RANK_BOUND)) &&
  (List.range P.rws.length).all (rwRecOk P.terms P.forms P.rws) &&
  (List.range P.parse.length).all (parseRecOk P.terms P.forms P.parse) &&
  (List.range P.steps.length).all (stepRecOk restrictISigma1 P) &&
  match P.steps[P.steps.length - 1]?, P.parse[P.conclP]? with
  | some sLast, some pRoot =>
    (match P.forms[sLast.form]? with
     | some sf => sf.tag == 1
     | none => false) ||
    (pRoot.isForm == 1 && pRoot.node == sLast.form &&
      parseSegTokens P.parse P.conclP == toksOfForm σ)
  | _, _ => false

/-- 100% computable DAG proof checker for full first-order Peano Arithmetic `𝗣𝗔`. -/
def checkPADAG (P : PADAGProof) (σ : ArithmeticSentence) : Bool :=
  checkDAGCore false P σ

/-- 100% computable DAG proof checker for rank-bounded `𝗜𝚺₁` (`sr, pr ≤ 10`, `Σ₁`-induction). -/
def checkISigma1DAG (P : PADAGProof) (σ : ArithmeticSentence) : Bool :=
  checkDAGCore true P σ

theorem checkISigma1DAG_implies_checkPADAG {P : PADAGProof} {σ : ArithmeticSentence}
    (h : checkISigma1DAG P σ = true) : checkPADAG P σ = true := by
  simp only [checkISigma1DAG, checkPADAG, checkDAGCore, Bool.and_eq_true, Bool.not_true,
    Bool.false_or, Bool.not_false, Bool.true_or, List.all_eq_true, List.mem_range] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, trivial⟩, h7⟩, h8⟩, ?_⟩, h10⟩
  intro i hi
  have hi' := h9 i hi
  simp only [stepRecOk] at hi'; rw [stepRecOk]
  cases hs : P.steps[i]? with
  | none => rw [hs] at hi'; cases hi'
  | some s =>
    rw [hs] at hi'
    cases hsf : P.forms[s.form]? with
    | none => simp [hsf] at hi'
    | some sf =>
      simp only [hsf, Bool.and_eq_true] at hi' ⊢
      refine ⟨hi'.1, hi'.2.1, ?_⟩
      have hr := hi'.2.2
      rcases hrule : s.rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [hrule] at hr ⊢
      all_goals try exact hr
      -- Only `s.rule = 8` (`axInd`) differs between `true` and `false`
      simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨hr.1, ?_⟩
      have hbody := hr.2
      cases h1u : unwrapImp P.forms s.form with
      | none => simp [h1u] at hbody ⊢
      | some p0r =>
        cases hrw0 : P.rws[s.a1]? with
        | none => simp [h1u, hrw0] at hbody ⊢
        | some rw0 =>
          cases hrwS : P.rws[s.a2]? with
          | none => simp [h1u, hrw0, hrwS] at hbody ⊢
          | some rwS =>
            simp only [h1u, hrw0, hrwS] at hbody ⊢
            cases h2u : unwrapImp P.forms p0r.2 with
            | none => simp [h2u] at hbody ⊢
            | some sc =>
              cases hfsa : P.forms[sc.1]? with
              | none => simp [h2u, hfsa] at hbody ⊢
              | some fsa =>
                cases hfca : P.forms[sc.2]? with
                | none => simp [h2u, hfsa, hfca] at hbody ⊢
                | some fca =>
                  simp only [h2u, hfsa, hfca, Bool.and_eq_true] at hbody ⊢
                  refine ⟨hbody.1, ?_⟩
                  have h3b := hbody.2
                  cases h3u : unwrapImp P.forms fsa.a1 with
                  | none => simp [h3u] at h3b ⊢
                  | some p1s =>
                    cases htz : P.terms[rw0.tIdx]? with
                    | none => simp [h3u, htz] at h3b ⊢
                    | some tz =>
                      cases hfphi : P.forms[fca.a1]? with
                      | none => simp [h3u, htz, hfphi] at h3b ⊢
                      | some fphi =>
                        simp only [h3u, htz, hfphi, Bool.and_eq_true, Bool.not_true,
                          Bool.false_or, Bool.not_false, Bool.true_or] at h3b ⊢
                        exact ⟨h3b.1, trivial⟩

/-! ### 4. Computable Finite Enumeration (`enumPADAG`) & Proof Search -/

/-- Enumerate all lists of length `≤ maxLen` drawn from a finite pool `pool`. -/
def enumListsUpTo {α : Type} (pool : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 =>
    let prev := enumListsUpTo pool n
    [] :: prev.flatMap fun xs => pool.map fun x => x :: xs

lemma mem_enumListsUpTo {α : Type} {pool : List α} :
    ∀ {n : ℕ} {xs : List α}, xs.length ≤ n → (∀ x ∈ xs, x ∈ pool) →
      xs ∈ enumListsUpTo pool n
  | 0, [], _, _ => by simp [enumListsUpTo]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, [], _, _ => by simp [enumListsUpTo]
  | n + 1, x :: xs, hlen, hmem => by
    simp only [enumListsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    refine ⟨xs, mem_enumListsUpTo (by simp at hlen; omega)
      (fun y hy => hmem y (List.mem_cons_of_mem x hy)), x, hmem x (List.mem_cons_self ..), rfl⟩

def enumTermRecs (B : ℕ) : List TermRec :=
  (List.range 6).flatMap fun tag =>
  (List.range (B + 1)).flatMap fun a1 =>
  (List.range (B + 1)).flatMap fun a2 =>
  (List.range (B + 2)).flatMap fun minBv =>
  (List.range 2).map fun pos =>
    ⟨tag, a1, a2, minBv, pos⟩

def enumFormRecs (B : ℕ) : List FormRec :=
  (List.range 10).flatMap fun tag =>
  (List.range (B + 1)).flatMap fun a1 =>
  (List.range (B + 1)).flatMap fun a2 =>
  (List.range (B + 1)).flatMap fun bv =>
  (List.range (B + 1)).flatMap fun neg =>
  (List.range (B + 2)).flatMap fun sr =>
  (List.range (B + 2)).map fun pr =>
    ⟨tag, a1, a2, bv, neg, sr, pr⟩

def enumRwRecs (B : ℕ) : List RwRec :=
  (List.range 2).flatMap fun isForm =>
  (List.range 4).flatMap fun kind =>
  (List.range (B + 1)).flatMap fun tIdx =>
  (List.range (B + 1)).flatMap fun depth =>
  (List.range (B + 1)).flatMap fun src =>
  (List.range (B + 1)).flatMap fun dst =>
  (List.range (B + 1)).flatMap fun c1 =>
  (List.range (B + 1)).map fun c2 =>
    ⟨isForm, kind, tIdx, depth, src, dst, c1, c2⟩

def enumStepRecs (B : ℕ) : List StepRec :=
  let B' := max B 26
  (List.range (B + 1)).flatMap fun form =>
  (List.range 12).flatMap fun rule =>
  (List.range (B' + 1)).flatMap fun a1 =>
  (List.range (B + 1)).flatMap fun a2 =>
  (List.range (B + 1)).flatMap fun a3 =>
  (List.range (B + 1)).map fun a4 =>
    ⟨form, rule, a1, a2, a3, a4⟩

def enumParseRecs (B : ℕ) : List ParseRec :=
  (List.range 17).flatMap fun tok =>
  (List.range (B + 1)).flatMap fun endPos =>
  (List.range (B + 1)).flatMap fun node =>
  (List.range 2).map fun isForm =>
    ⟨tok, endPos, node, isForm⟩

/-- Computable finite enumeration of all candidate valid `PADAGProof`s of length `≤ k`,
with `enumPADAG 0 = []`. -/
def enumPADAG : ℕ → List PADAGProof
  | 0 => []
  | k + 1 =>
    let B := k + 1
    let raw :=
      (enumListsUpTo (enumTermRecs B) B).flatMap fun terms =>
      (enumListsUpTo (enumFormRecs B) B).flatMap fun forms =>
      (enumListsUpTo (enumRwRecs B) B).flatMap fun rws =>
      (enumListsUpTo (enumStepRecs B) B).flatMap fun steps =>
      (enumListsUpTo (enumParseRecs B) B).flatMap fun parse =>
      (List.range B).map fun conclP =>
        ⟨terms, forms, rws, steps, parse, conclP⟩
    raw.filter fun P => decide (dagProofLen P ≤ B)

/-- **100% Computable Bounded Proof Search in Full First-Order Peano Arithmetic (`𝗣𝗔`).** -/
def proofSearchPA (k : ℕ) (σ : ArithmeticSentence) : Bool :=
  (enumPADAG k).any fun P => checkPADAG P σ

/-- **100% Computable Bounded Proof Search in Rank-Bounded `𝗜𝚺₁`.** -/
def proofSearchISigma1 (k : ℕ) (σ : ArithmeticSentence) : Bool :=
  (enumPADAG k).any fun P => checkISigma1DAG P σ

@[simp] theorem proofSearchPA_zero (σ : ArithmeticSentence) : proofSearchPA 0 σ = false := rfl

@[simp] theorem proofSearchISigma1_zero (σ : ArithmeticSentence) :
    proofSearchISigma1 0 σ = false := rfl

private lemma termRec_mem_enum {P : PADAGProof} {B : ℕ} (hB : dagProofLen P ≤ B)
    (htok : ∀ i < P.terms.length, termRecOk P.terms i = true) :
    ∀ i (hi : i < P.terms.length),
      P.terms[i] ∈ enumTermRecs B ∧ P.terms[i].minBv ≤ B ∧ P.terms[i].pos < 2 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hlen : P.terms.length ≤ B := by have := lengths_le_dagProofLen P; omega
    have hok := htok i hi
    simp only [termRecOk, List.getElem?_eq_getElem hi] at hok
    have hmem_of : P.terms[i].tag < 6 → P.terms[i].a1 ≤ B → P.terms[i].a2 ≤ B →
        P.terms[i].minBv ≤ B → P.terms[i].pos < 2 →
        P.terms[i] ∈ enumTermRecs B ∧ P.terms[i].minBv ≤ B ∧ P.terms[i].pos < 2 := by
      intro h1 h2 h3 h4 h5
      refine ⟨?_, h4, h5⟩
      simp only [enumTermRecs, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨P.terms[i].tag, h1, P.terms[i].a1, by omega, P.terms[i].a2, by omega,
        P.terms[i].minBv, by omega, P.terms[i].pos, h5, rfl⟩
    rcases htag : P.terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have ha1 : P.terms[i].a1 < B :=
        (term_var_le_dagProofLen (List.getElem_mem hi) (Or.inl htag)).trans_le hB
      have hpos : P.terms[i].pos < 2 := by split_ifs at hok <;> omega
      exact hmem_of (by omega) (by omega) (by omega) (by omega) hpos
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have ha1 : P.terms[i].a1 < B :=
        (term_var_le_dagProofLen (List.getElem_mem hi) (Or.inr htag)).trans_le hB
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have ihl := ih P.terms[i].a1 hl (by omega)
      have ihr := ih P.terms[i].a2 hr (by omega)
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have ihl := ih P.terms[i].a1 hl (by omega)
      have ihr := ih P.terms[i].a2 hr (by omega)
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · cases hok

private lemma formRec_mem_enum {P : PADAGProof} {B : ℕ} (hB : dagProofLen P ≤ B)
    (hfok : ∀ i < P.forms.length, formStructOk P.terms P.forms i = true) :
    ∀ i (hi : i < P.forms.length),
      P.forms[i] ∈ enumFormRecs B ∧ P.forms[i].sr ≤ i + 1 ∧ P.forms[i].pr ≤ i + 1 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hlenF : P.forms.length ≤ B := by have := lengths_le_dagProofLen P; omega
    have hlenT : P.terms.length ≤ B := by have := lengths_le_dagProofLen P; omega
    have hok := hfok i hi
    simp only [formStructOk, List.getElem?_eq_getElem hi] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hbv, hneg⟩, hrest⟩ := hok
    have hmem_of : P.forms[i].tag < 10 → P.forms[i].a1 ≤ B → P.forms[i].a2 ≤ B →
        P.forms[i].sr ≤ i + 1 → P.forms[i].pr ≤ i + 1 →
        P.forms[i] ∈ enumFormRecs B ∧ P.forms[i].sr ≤ i + 1 ∧ P.forms[i].pr ≤ i + 1 := by
      intro ht ha1 ha2 hsr hpr
      refine ⟨?_, hsr, hpr⟩
      simp only [enumFormRecs, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨P.forms[i].tag, ht, P.forms[i].a1, by omega, P.forms[i].a2, by omega,
        P.forms[i].bv, by omega, P.forms[i].neg, by omega,
        P.forms[i].sr, by omega, P.forms[i].pr, by omega, rfl⟩
    rcases htag : P.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htag] at hrest
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have ihl := ih P.forms[i].a1 hl (by omega)
      have ihr := ih P.forms[i].a2 hr (by omega)
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have ihl := ih P.forms[i].a1 hl (by omega)
      have ihr := ih P.forms[i].a2 hr (by omega)
      exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨hl, ha2⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have ihl := ih P.forms[i].a1 hl (by omega)
      have hsrpr : P.forms[i].sr ≤ i + 1 ∧ P.forms[i].pr ≤ i + 1 := by
        have hb := hbody.2
        split_ifs at hb <;> simp only [Bool.and_eq_true, beq_iff_eq] at hb <;> omega
      exact hmem_of (by omega) (by omega) (by omega) hsrpr.1 hsrpr.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨hl, ha2⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      have ihl := ih P.forms[i].a1 hl (by omega)
      have hsrpr : P.forms[i].sr ≤ i + 1 ∧ P.forms[i].pr ≤ i + 1 := by
        have hb := hbody.2
        split_ifs at hb <;> simp only [Bool.and_eq_true, beq_iff_eq] at hb <;> omega
      exact hmem_of (by omega) (by omega) (by omega) hsrpr.1 hsrpr.2
    · cases hrest

/-- Every valid `PADAGProof` of length `≤ k` appears in `enumPADAG k`. -/
theorem mem_enumPADAG_of_check {restrict : Bool} {P : PADAGProof} {k : ℕ} {σ : ArithmeticSentence}
    (hlen : dagProofLen P ≤ k) (hok : checkDAGCore restrict P σ = true) :
    P ∈ enumPADAG k := by
  have hsum := lengths_le_dagProofLen P
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsteps_pos, hconcl⟩, htok⟩, hfok⟩, _⟩, _⟩, hrok⟩, hpok⟩, hsok⟩, _⟩ := hok
  cases k with
  | zero => omega
  | succ k' =>
    simp only [enumPADAG, List.mem_filter, decide_eq_true_eq, List.mem_flatMap, List.mem_map,
      List.mem_range]
    refine ⟨?_, hlen⟩
    have hterms : P.terms ∈ enumListsUpTo (enumTermRecs (k' + 1)) (k' + 1) := by
      refine mem_enumListsUpTo (by omega) fun t ht => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact (termRec_mem_enum hlen htok i hi).1
    have hforms : P.forms ∈ enumListsUpTo (enumFormRecs (k' + 1)) (k' + 1) := by
      refine mem_enumListsUpTo (by omega) fun f hf => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      exact (formRec_mem_enum hlen hfok i hi).1
    have hrws : P.rws ∈ enumListsUpTo (enumRwRecs (k' + 1)) (k' + 1) := by
      refine mem_enumListsUpTo (by omega) fun r hr => ?_
      obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hr
      have heok := hrok e he
      simp only [rwRecOk, List.getElem?_eq_getElem he] at heok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at heok
      obtain ⟨⟨⟨hk, hd⟩, htidx⟩, hrest⟩ := heok
      have ht_le : P.rws[e].tIdx ≤ k' + 1 := by
        cases hkk : P.rws[e].kind <;> simp only [hkk] at htidx
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at htidx; omega
        · simp only [beq_iff_eq] at htidx; omega
      have hmem_of : P.rws[e].isForm < 2 → P.rws[e].src ≤ k' + 1 → P.rws[e].dst ≤ k' + 1 →
          P.rws[e].c1 ≤ k' + 1 → P.rws[e].c2 ≤ k' + 1 → P.rws[e] ∈ enumRwRecs (k' + 1) := by
        intro h1 h2 h3 h4 h5
        simp only [enumRwRecs, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨P.rws[e].isForm, h1, P.rws[e].kind, hk, P.rws[e].tIdx, by omega,
          P.rws[e].depth, by omega, P.rws[e].src, by omega, P.rws[e].dst, by omega,
          P.rws[e].c1, by omega, P.rws[e].c2, by omega, rfl⟩
      rcases hif : P.rws[e].isForm with _ | _ | _ <;> simp only [hif] at hrest
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨⟨hsrc, hdst⟩, hbody⟩ := hrest
        rw [List.getElem?_eq_getElem hsrc, List.getElem?_eq_getElem hdst] at hbody
        rcases hts : P.terms[P.rws[e].src].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [hts] at hbody
        · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · cases hbody
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
        obtain ⟨⟨hsrc, hdst⟩, hbody⟩ := hrest
        rw [List.getElem?_eq_getElem hsrc, List.getElem?_eq_getElem hdst] at hbody
        simp only [Bool.and_eq_true] at hbody
        have hbody2 := hbody.2
        rcases hfs : P.forms[P.rws[e].src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [hfs] at hbody2
        · simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
          exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
        · cases hbody2
      · cases hrest
    have hsteps : P.steps ∈ enumListsUpTo (enumStepRecs (k' + 1)) (k' + 1) := by
      refine mem_enumListsUpTo (by omega) fun s hs => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have hiok := hsok i hi
      simp only [stepRecOk, List.getElem?_eq_getElem hi] at hiok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hiok
      obtain ⟨hform, hbody⟩ := hiok
      rw [List.getElem?_eq_getElem hform] at hbody
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbody
      obtain ⟨⟨_, ha34⟩, hbody2⟩ := hbody
      have hmem_of : P.steps[i].rule < 12 → P.steps[i].a1 ≤ max (k' + 1) 26 →
          P.steps[i].a2 ≤ k' + 1 → P.steps[i].a3 ≤ k' + 1 → P.steps[i].a4 ≤ k' + 1 →
          P.steps[i] ∈ enumStepRecs (k' + 1) := by
        intro h1 h2 h3 h4 h5
        simp only [enumStepRecs, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨P.steps[i].form, by omega, P.steps[i].rule, h1, P.steps[i].a1, by omega,
          P.steps[i].a2, by omega, P.steps[i].a3, by omega, P.steps[i].a4, by omega, rfl⟩
      rcases hrule : P.steps[i].rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [hrule] at hbody2
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
        obtain ⟨⟨ha1_lt, ha2_lt⟩, _⟩ := hbody2
        have hlen26 : paMinusAxioms.length = 26 := rfl
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody2
        exact hmem_of (by omega) (by omega) (by omega) (by omega) (by omega)
      · cases hbody2
    have hparse : P.parse ∈ enumListsUpTo (enumParseRecs (k' + 1)) (k' + 1) := by
      refine mem_enumListsUpTo (by omega) fun p hp => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have hjok := hpok j hj
      rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hjok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hjok
      obtain ⟨⟨_, hend⟩, hbody⟩ := hjok
      have hmem_of : P.parse[j].tok < 17 → P.parse[j].node ≤ k' + 1 → P.parse[j].isForm < 2 →
          P.parse[j] ∈ enumParseRecs (k' + 1) := by
        intro h1 h2 h3
        simp only [enumParseRecs, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨P.parse[j].tok, h1, P.parse[j].endPos, by omega, P.parse[j].node, by omega,
          P.parse[j].isForm, h3, rfl⟩
      rcases hif : P.parse[j].isForm with _ | _ | _ <;> simp only [hif] at hbody
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨hnode, hbody2⟩ := hbody
        rw [List.getElem?_eq_getElem hnode] at hbody2
        rcases htokv : P.parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htokv] at hbody2
        · cases hbody2
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · cases hbody2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
        obtain ⟨hnode, hbody2⟩ := hbody
        rw [List.getElem?_eq_getElem hnode] at hbody2
        rcases htokv : P.parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          simp only [htokv] at hbody2
        · cases hbody2
        · cases hbody2
        · cases hbody2
        · cases hbody2
        · cases hbody2
        · cases hbody2
        · cases hbody2
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · exact hmem_of (by omega) (by omega) (by omega)
        · cases hbody2
      · cases hbody
    exact ⟨P.terms, hterms, P.forms, hforms, P.rws, hrws, P.steps, hsteps, P.parse, hparse,
      P.conclP, by omega, rfl⟩

/-- Exact equivalence between computable `proofSearchPA k σ` and existence of a length-`≤ k`
valid `PADAGProof`. -/
theorem proofSearchPA_iff_exists (k : ℕ) (σ : ArithmeticSentence) :
    proofSearchPA k σ = true ↔ ∃ P : PADAGProof, dagProofLen P ≤ k ∧ checkPADAG P σ = true := by
  constructor
  · intro h
    simp only [proofSearchPA, List.any_eq_true] at h
    obtain ⟨P, hmem, hchk⟩ := h
    cases k with
    | zero => simp [enumPADAG] at hmem
    | succ k' =>
      simp only [enumPADAG, List.mem_filter, decide_eq_true_eq] at hmem
      exact ⟨P, hmem.2, hchk⟩
  · rintro ⟨P, hlen, hchk⟩
    simp only [proofSearchPA, List.any_eq_true]
    exact ⟨P, mem_enumPADAG_of_check hlen hchk, hchk⟩

/-- Exact equivalence between computable `proofSearchISigma1 k σ` and existence of a length-`≤ k`
valid rank-bounded `𝗜𝚺₁` DAG proof. -/
theorem proofSearchISigma1_iff_exists (k : ℕ) (σ : ArithmeticSentence) :
    proofSearchISigma1 k σ = true ↔
      ∃ P : PADAGProof, dagProofLen P ≤ k ∧ checkISigma1DAG P σ = true := by
  constructor
  · intro h
    simp only [proofSearchISigma1, List.any_eq_true] at h
    obtain ⟨P, hmem, hchk⟩ := h
    cases k with
    | zero => simp [enumPADAG] at hmem
    | succ k' =>
      simp only [enumPADAG, List.mem_filter, decide_eq_true_eq] at hmem
      exact ⟨P, hmem.2, hchk⟩
  · rintro ⟨P, hlen, hchk⟩
    simp only [proofSearchISigma1, List.any_eq_true]
    exact ⟨P, mem_enumPADAG_of_check hlen hchk, hchk⟩

theorem proofSearchPA_mono {a b : ℕ} {σ : ArithmeticSentence} (h : a ≤ b)
    (hp : proofSearchPA a σ = true) : proofSearchPA b σ = true := by
  rw [proofSearchPA_iff_exists] at hp ⊢
  obtain ⟨P, hlen, hchk⟩ := hp
  exact ⟨P, hlen.trans h, hchk⟩

theorem proofSearchISigma1_mono {a b : ℕ} {σ : ArithmeticSentence} (h : a ≤ b)
    (hp : proofSearchISigma1 a σ = true) : proofSearchISigma1 b σ = true := by
  rw [proofSearchISigma1_iff_exists] at hp ⊢
  obtain ⟨P, hlen, hchk⟩ := hp
  exact ⟨P, hlen.trans h, hchk⟩

/-- Exact `1×` length embedding of `proofSearchISigma1` into `proofSearchPA`. -/
theorem proofSearchISigma1_sound_pa {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchISigma1 k σ = true) : proofSearchPA k σ = true := by
  rw [proofSearchISigma1_iff_exists] at h
  rw [proofSearchPA_iff_exists]
  obtain ⟨P, hlen, hchk⟩ := h
  exact ⟨P, hlen, checkISigma1DAG_implies_checkPADAG hchk⟩

/-! ### 5. Semantic Soundness (`checkPADAG → 𝗣𝗔 ⊢ σ`, `checkISigma1DAG → 𝗜𝚺₁ ⊢ σ`) -/

/-- Non-dependent decoder for term DAG node `i` at explicit bound-variable arity `bv`. -/
def decodeTerm (terms : List TermRec) (bv : ℕ) : ℕ → ArithmeticSemiterm ℕ bv
  | i =>
    match terms[i]? with
    | none => Semiterm.func Language.Zero.zero ![]
    | some r =>
      match r.tag with
      | 0 => Semiterm.func Language.Zero.zero ![]
      | 1 => Semiterm.func Language.One.one ![]
      | 2 => if h : r.a1 < bv then #⟨r.a1, h⟩ else Semiterm.func Language.Zero.zero ![]
      | 3 => &r.a1
      | 4 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            Semiterm.func Language.Add.add ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
          else Semiterm.func Language.Zero.zero ![]
        else Semiterm.func Language.Zero.zero ![]
      | 5 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            Semiterm.func Language.Mul.mul ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
          else Semiterm.func Language.Zero.zero ![]
        else Semiterm.func Language.Zero.zero ![]
      | _ => Semiterm.func Language.Zero.zero ![]
termination_by i => i

/-- Non-dependent decoder for formula DAG node `i` at explicit bound-variable arity `bv`. -/
def decodeForm (terms : List TermRec) (forms : List FormRec) :
    (i : ℕ) → (bv : ℕ) → ArithmeticSemiformula ℕ bv
  | i, bv =>
    match forms[i]? with
    | none => ⊥
    | some r =>
      match r.tag with
      | 0 => ⊤
      | 1 => ⊥
      | 2 => Semiformula.rel Language.ORing.Rel.eq ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 3 => Semiformula.nrel Language.ORing.Rel.eq ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 4 => Semiformula.rel Language.ORing.Rel.lt ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 5 => Semiformula.nrel Language.ORing.Rel.lt ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 6 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then decodeForm terms forms r.a1 bv ⋏ decodeForm terms forms r.a2 bv
          else ⊥
        else ⊥
      | 7 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then decodeForm terms forms r.a1 bv ⋎ decodeForm terms forms r.a2 bv
          else ⊥
        else ⊥
      | 8 =>
        if _h1 : r.a1 < i then ∀¹ (decodeForm terms forms r.a1 (bv + 1)) else ⊥
      | 9 =>
        if _h1 : r.a1 < i then ∃¹ (decodeForm terms forms r.a1 (bv + 1)) else ⊥
      | _ => ⊥
termination_by i => i

/-- Direct semantic evaluation of term DAG node `i` in any `ORingStructure V`. -/
def evalTermDAG {V : Type*} [ORingStructure V] (terms : List TermRec)
    (e : ℕ → V) (fv : ℕ → V) : ℕ → V
  | i =>
    match terms[i]? with
    | none => 0
    | some r =>
      match r.tag with
      | 0 => 0
      | 1 => 1
      | 2 => e r.a1
      | 3 => fv r.a1
      | 4 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then evalTermDAG terms e fv r.a1 + evalTermDAG terms e fv r.a2
          else 0
        else 0
      | 5 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then evalTermDAG terms e fv r.a1 * evalTermDAG terms e fv r.a2
          else 0
        else 0
      | _ => 0
termination_by i => i

/-- Direct semantic evaluation of formula DAG node `i` in any `ORingStructure V`. -/
def evalFormDAG {V : Type*} [ORingStructure V] (terms : List TermRec) (forms : List FormRec) :
    ℕ → (ℕ → V) → (ℕ → V) → Prop
  | i, e, fv =>
    match forms[i]? with
    | none => False
    | some r =>
      match r.tag with
      | 0 => True
      | 1 => False
      | 2 => evalTermDAG terms e fv r.a1 = evalTermDAG terms e fv r.a2
      | 3 => evalTermDAG terms e fv r.a1 ≠ evalTermDAG terms e fv r.a2
      | 4 => evalTermDAG terms e fv r.a1 < evalTermDAG terms e fv r.a2
      | 5 => ¬ (evalTermDAG terms e fv r.a1 < evalTermDAG terms e fv r.a2)
      | 6 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            evalFormDAG terms forms r.a1 e fv ∧ evalFormDAG terms forms r.a2 e fv
          else False
        else False
      | 7 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            evalFormDAG terms forms r.a1 e fv ∨ evalFormDAG terms forms r.a2 e fv
          else False
        else False
      | 8 =>
        if _h1 : r.a1 < i then
          ∀ x : V, evalFormDAG terms forms r.a1 (fun k => if k = 0 then x else e (k - 1)) fv
        else False
      | 9 =>
        if _h1 : r.a1 < i then
          ∃ x : V, evalFormDAG terms forms r.a1 (fun k => if k = 0 then x else e (k - 1)) fv
        else False
      | _ => False
termination_by i => i

lemma decodeTerm_some {terms : List TermRec} {bv i : ℕ} {r : TermRec} (h : terms[i]? = some r) :
    decodeTerm terms bv i =
      match r.tag with
      | 0 => Semiterm.func Language.Zero.zero ![]
      | 1 => Semiterm.func Language.One.one ![]
      | 2 => if hbv : r.a1 < bv then #⟨r.a1, hbv⟩ else Semiterm.func Language.Zero.zero ![]
      | 3 => &r.a1
      | 4 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            Semiterm.func Language.Add.add ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
          else Semiterm.func Language.Zero.zero ![]
        else Semiterm.func Language.Zero.zero ![]
      | 5 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            Semiterm.func Language.Mul.mul ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
          else Semiterm.func Language.Zero.zero ![]
        else Semiterm.func Language.Zero.zero ![]
      | _ => Semiterm.func Language.Zero.zero ![] := by
  rw [decodeTerm, h]

lemma decodeForm_some {terms : List TermRec} {forms : List FormRec} {i bv : ℕ} {r : FormRec}
    (h : forms[i]? = some r) :
    decodeForm terms forms i bv =
      match r.tag with
      | 0 => ⊤
      | 1 => ⊥
      | 2 => Semiformula.rel Language.ORing.Rel.eq ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 3 => Semiformula.nrel Language.ORing.Rel.eq ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 4 => Semiformula.rel Language.ORing.Rel.lt ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 5 => Semiformula.nrel Language.ORing.Rel.lt ![decodeTerm terms bv r.a1, decodeTerm terms bv r.a2]
      | 6 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then decodeForm terms forms r.a1 bv ⋏ decodeForm terms forms r.a2 bv
          else ⊥
        else ⊥
      | 7 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then decodeForm terms forms r.a1 bv ⋎ decodeForm terms forms r.a2 bv
          else ⊥
        else ⊥
      | 8 => if _h1 : r.a1 < i then ∀¹ (decodeForm terms forms r.a1 (bv + 1)) else ⊥
      | 9 => if _h1 : r.a1 < i then ∃¹ (decodeForm terms forms r.a1 (bv + 1)) else ⊥
      | _ => ⊥ := by
  rw [decodeForm, h]

lemma evalTermDAG_some {V : Type*} [ORingStructure V] {terms : List TermRec}
    {e fv : ℕ → V} {i : ℕ} {r : TermRec} (h : terms[i]? = some r) :
    evalTermDAG terms e fv i =
      match r.tag with
      | 0 => 0
      | 1 => 1
      | 2 => e r.a1
      | 3 => fv r.a1
      | 4 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then evalTermDAG terms e fv r.a1 + evalTermDAG terms e fv r.a2
          else 0
        else 0
      | 5 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then evalTermDAG terms e fv r.a1 * evalTermDAG terms e fv r.a2
          else 0
        else 0
      | _ => 0 := by
  rw [evalTermDAG, h]

lemma evalFormDAG_some {V : Type*} [ORingStructure V] {terms : List TermRec} {forms : List FormRec}
    {i : ℕ} {e fv : ℕ → V} {r : FormRec} (h : forms[i]? = some r) :
    evalFormDAG terms forms i e fv =
      match r.tag with
      | 0 => True
      | 1 => False
      | 2 => evalTermDAG terms e fv r.a1 = evalTermDAG terms e fv r.a2
      | 3 => evalTermDAG terms e fv r.a1 ≠ evalTermDAG terms e fv r.a2
      | 4 => evalTermDAG terms e fv r.a1 < evalTermDAG terms e fv r.a2
      | 5 => ¬ (evalTermDAG terms e fv r.a1 < evalTermDAG terms e fv r.a2)
      | 6 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            evalFormDAG terms forms r.a1 e fv ∧ evalFormDAG terms forms r.a2 e fv
          else False
        else False
      | 7 =>
        if _h1 : r.a1 < i then
          if _h2 : r.a2 < i then
            evalFormDAG terms forms r.a1 e fv ∨ evalFormDAG terms forms r.a2 e fv
          else False
        else False
      | 8 =>
        if _h1 : r.a1 < i then
          ∀ x : V, evalFormDAG terms forms r.a1 (fun k => if k = 0 then x else e (k - 1)) fv
        else False
      | 9 =>
        if _h1 : r.a1 < i then
          ∃ x : V, evalFormDAG terms forms r.a1 (fun k => if k = 0 then x else e (k - 1)) fv
        else False
      | _ => False := by
  rw [evalFormDAG, h]

def pushEnv {V : Type*} (x : V) (e : ℕ → V) : ℕ → V :=
  fun k => if k = 0 then x else e (k - 1)

def insertAtEnv {V : Type*} (d : ℕ) (val : V) (e : ℕ → V) : ℕ → V :=
  fun k => if k < d then e k else if k = d then val else e (k - 1)

def succAtEnv {V : Type*} [ORingStructure V] (d : ℕ) (e : ℕ → V) : ℕ → V :=
  fun k => if k = d then e d + 1 else e k

lemma pushEnv_insertAtEnv {V : Type*} (x : V) (d : ℕ) (val : V) (e : ℕ → V) :
    pushEnv x (insertAtEnv d val e) = insertAtEnv (d + 1) val (pushEnv x e) := by
  funext k
  cases k with
  | zero => simp [pushEnv, insertAtEnv]
  | succ k =>
    simp only [pushEnv, insertAtEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h1 : k < d
    · have h2 : k + 1 < d + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : k = d
      · subst h2; simp
      · have h3 : ¬ (k + 1 < d + 1) := by omega
        have h5 : k ≠ 0 := by omega
        simp [h1, h2, h3, h5]

lemma pushEnv_succAtEnv {V : Type*} [ORingStructure V] (x : V) (d : ℕ) (e : ℕ → V) :
    pushEnv x (succAtEnv d e) = succAtEnv (d + 1) (pushEnv x e) := by
  funext k
  cases k with
  | zero => simp [pushEnv, succAtEnv]
  | succ k =>
    simp only [pushEnv, succAtEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h : k = d
    · subst h; simp
    · simp [h]

lemma evalTermDAG_env_congr {V : Type*} [ORingStructure V] {terms : List TermRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true) :
    ∀ i (hi : i < terms.length) {e₁ e₂ fv : ℕ → V},
      (∀ k < terms[i].minBv, e₁ k = e₂ k) →
      evalTermDAG terms e₁ fv i = evalTermDAG terms e₂ fv i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi e₁ e₂ fv hcongr
    have hok := htok i hi
    have hget : terms[i]? = some terms[i] := List.getElem?_eq_getElem hi
    simp only [termRecOk, hget] at hok
    rw [evalTermDAG_some (hget), evalTermDAG_some (hget)]
    rcases htag : terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok
    · rfl
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact hcongr terms[i].a1 (by omega)
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte]
      rw [ih terms[i].a1 hl (by omega) (fun k hk => hcongr k (by omega)),
          ih terms[i].a2 hr (by omega) (fun k hk => hcongr k (by omega))]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte]
      rw [ih terms[i].a1 hl (by omega) (fun k hk => hcongr k (by omega)),
          ih terms[i].a2 hr (by omega) (fun k hk => hcongr k (by omega))]
    · cases hok

lemma evalFormDAG_env_congr {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true) :
    ∀ i (hi : i < forms.length) {e₁ e₂ fv : ℕ → V},
      (∀ k < forms[i].bv, e₁ k = e₂ k) →
      (evalFormDAG terms forms i e₁ fv ↔ evalFormDAG terms forms i e₂ fv) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi e₁ e₂ fv hcongr
    have hok := hfok i hi
    have hget : forms[i]? = some forms[i] := List.getElem?_eq_getElem hi
    simp only [formStructOk, hget] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hrest := hok.2
    rw [evalFormDAG_some (hget), evalFormDAG_some (hget)]
    rcases htag : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htag] at hrest
    · exact Iff.rfl
    · exact Iff.rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, _⟩, _⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      rw [evalTermDAG_env_congr htok forms[i].a1 hl (fun k hk => hcongr k (by omega)),
          evalTermDAG_env_congr htok forms[i].a2 hr (fun k hk => hcongr k (by omega))]; exact Iff.rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, _⟩, _⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      rw [evalTermDAG_env_congr htok forms[i].a1 hl (fun k hk => hcongr k (by omega)),
          evalTermDAG_env_congr htok forms[i].a2 hr (fun k hk => hcongr k (by omega))]; exact Iff.rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, _⟩, _⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      rw [evalTermDAG_env_congr htok forms[i].a1 hl (fun k hk => hcongr k (by omega)),
          evalTermDAG_env_congr htok forms[i].a2 hr (fun k hk => hcongr k (by omega))]; exact Iff.rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, _⟩, _⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      rw [evalTermDAG_env_congr htok forms[i].a1 hl (fun k hk => hcongr k (by omega)),
          evalTermDAG_env_congr htok forms[i].a2 hr (fun k hk => hcongr k (by omega))]; exact Iff.rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte]
      exact and_congr (ih forms[i].a1 hl (by omega) (fun k hk => hcongr k (by omega)))
        (ih forms[i].a2 hr (by omega) (fun k hk => hcongr k (by omega)))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte]
      exact or_congr (ih forms[i].a1 hl (by omega) (fun k hk => hcongr k (by omega)))
        (ih forms[i].a2 hr (by omega) (fun k hk => hcongr k (by omega)))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, _⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, ↓reduceDIte]
      refine forall_congr' fun x => ih forms[i].a1 hl (by omega) fun k hk => ?_
      cases k with
      | zero => rfl
      | succ k => exact hcongr k (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, _⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, ↓reduceDIte]
      refine exists_congr fun x => ih forms[i].a1 hl (by omega) fun k hk => ?_
      cases k with
      | zero => rfl
      | succ k => exact hcongr k (by omega)
    · cases hrest

lemma evalFormDAG_neg {V : Type*} [ORingStructure V] {terms : List TermRec} {forms : List FormRec}
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    (hnok : ∀ i < forms.length, formNegOk forms i = true) :
    ∀ i (hi : i < forms.length) (e fv : ℕ → V),
      evalFormDAG terms forms forms[i].neg e fv ↔ ¬ evalFormDAG terms forms i e fv := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi e fv
    have hfs := hfok i hi
    have hfn := hnok i hi
    have hgi : forms[i]? = some forms[i] := List.getElem?_eq_getElem hi
    simp only [formStructOk, hgi] at hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
    have hneg_lt : forms[i].neg < forms.length := hfs.1.2
    have hgn : forms[forms[i].neg]? = some forms[forms[i].neg] := List.getElem?_eq_getElem hneg_lt
    simp only [formNegOk, hgi, hgn] at hfn
    simp only [Bool.and_eq_true, beq_iff_eq] at hfn
    have hfs_n := hfok forms[i].neg hneg_lt
    simp only [formStructOk, hgn] at hfs_n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs_n
    rw [evalFormDAG_some (hgi), evalFormDAG_some (hgn)]
    have hbody := hfn.2
    have hrest := hfs.2
    have hrest_n := hfs_n.2
    rcases htag : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htag] at hbody hrest
    · simp only [beq_iff_eq] at hbody; rw [hbody]; simp
    · simp only [beq_iff_eq] at hbody; rw [hbody]; simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      rw [hbody.1.1, hbody.1.2, hbody.2]; exact Iff.rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      rw [hbody.1.1, hbody.1.2, hbody.2]; simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      rw [hbody.1.1, hbody.1.2, hbody.2]; exact Iff.rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      rw [hbody.1.1, hbody.1.2, hbody.2]; simp
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest hbody
      obtain ⟨⟨hl, hr⟩, _⟩ := hrest
      obtain ⟨hntag, hch⟩ := hbody
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hch
      simp only [Bool.and_eq_true, beq_iff_eq] at hch
      rw [hntag] at hrest_n ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest_n
      simp only [hl, hr, hrest_n.1.1, hrest_n.1.2, ↓reduceDIte]; simp only [hch.1, hch.2,
        ih forms[i].a1 hl (by omega) e fv, ih forms[i].a2 hr (by omega) e fv]
      tauto
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest hbody
      obtain ⟨⟨hl, hr⟩, _⟩ := hrest
      obtain ⟨hntag, hch⟩ := hbody
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hch
      simp only [Bool.and_eq_true, beq_iff_eq] at hch
      rw [hntag] at hrest_n ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest_n
      simp only [hl, hr, hrest_n.1.1, hrest_n.1.2, ↓reduceDIte]; simp only [hch.1, hch.2,
        ih forms[i].a1 hl (by omega) e fv, ih forms[i].a2 hr (by omega) e fv]
      tauto
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest hbody
      obtain ⟨⟨hl, _⟩, _⟩ := hrest
      obtain ⟨hntag, hch⟩ := hbody
      rw [List.getElem?_eq_getElem (by omega)] at hch
      simp only [beq_iff_eq] at hch
      rw [hntag] at hrest_n ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest_n
      simp only [hl, hrest_n.1.1, ↓reduceDIte]; simp only [hch]
      constructor
      · rintro ⟨x, hx⟩ hall
        exact (ih forms[i].a1 hl (by omega) _ fv).mp hx (hall x)
      · intro hnot
        by_contra hnex; apply hnot; intro x; by_contra hnx
        exact hnex ⟨x, (ih forms[i].a1 hl (by omega) _ fv).mpr hnx⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest hbody
      obtain ⟨⟨hl, _⟩, _⟩ := hrest
      obtain ⟨hntag, hch⟩ := hbody
      rw [List.getElem?_eq_getElem (by omega)] at hch
      simp only [beq_iff_eq] at hch
      rw [hntag] at hrest_n ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest_n
      simp only [hl, hrest_n.1.1, ↓reduceDIte]; simp only [hch]
      constructor
      · rintro hall ⟨x, hx⟩
        exact (ih forms[i].a1 hl (by omega) _ fv).mp (hall x) hx
      · intro hnot x
        exact (ih forms[i].a1 hl (by omega) _ fv).mpr fun hx => hnot ⟨x, hx⟩
    · cases hbody

lemma evalFormDAG_unwrapImp {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec}
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    (hnok : ∀ i < forms.length, formNegOk forms i = true)
    {idx p q : ℕ} (hidx : idx < forms.length)
    (hu : unwrapImp forms idx = some (p, q)) (e fv : ℕ → V) :
    p < forms.length ∧ q < forms.length ∧
    (evalFormDAG terms forms idx e fv ↔
      (evalFormDAG terms forms p e fv → evalFormDAG terms forms q e fv)) := by
  have hfs := hfok idx hidx
  have hgi : forms[idx]? = some forms[idx] := List.getElem?_eq_getElem hidx
  simp only [unwrapImp, hgi] at hu
  split_ifs at hu with h7
  simp only [beq_iff_eq] at h7
  simp only [formStructOk, hgi, h7] at hfs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
  obtain ⟨_, ⟨hl, hr⟩, _⟩ := hfs
  have hgl : forms[forms[idx].a1]? = some forms[forms[idx].a1] := List.getElem?_eq_getElem (by omega)
  simp only [hgl, Option.some.injEq, Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  have hfls := hfok forms[idx].a1 (by omega)
  simp only [formStructOk, hgl] at hfls
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfls
  have hneg_lt : forms[forms[idx].a1].neg < forms.length := hfls.1.2
  have hev_neg := evalFormDAG_neg hfok hnok forms[idx].a1 (by omega) e fv
  refine ⟨hneg_lt, by omega, ?_⟩
  rw [evalFormDAG_some (hgi), h7]
  simp only [hl, hr, ↓reduceDIte]
  tauto

lemma rwRecOk_sound {V : Type*} [ORingStructure V] {terms : List TermRec} {forms : List FormRec}
    {rws : List RwRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    (hrok : ∀ e < rws.length, rwRecOk terms forms rws e = true) :
    ∀ e (he : e < rws.length) (eEnv fv : ℕ → V),
      (rws[e].isForm = 0 →
        (rws[e].kind = 0 → evalTermDAG terms eEnv fv rws[e].dst =
          evalTermDAG terms (insertAtEnv rws[e].depth (evalTermDAG terms eEnv fv rws[e].tIdx) eEnv) fv rws[e].src) ∧
        (rws[e].kind = 1 → evalTermDAG terms eEnv fv rws[e].dst =
          evalTermDAG terms (succAtEnv rws[e].depth eEnv) fv rws[e].src) ∧
        (rws[e].kind = 2 → evalTermDAG terms eEnv fv rws[e].dst =
          evalTermDAG terms eEnv (pushEnv (eEnv rws[e].depth) fv) rws[e].src) ∧
        (rws[e].kind = 3 → evalTermDAG terms eEnv fv rws[e].dst = evalTermDAG terms eEnv fv rws[e].src)) ∧
      (rws[e].isForm = 1 →
        (rws[e].kind = 0 → (evalFormDAG terms forms rws[e].dst eEnv fv ↔
          evalFormDAG terms forms rws[e].src
            (insertAtEnv rws[e].depth (evalTermDAG terms eEnv fv rws[e].tIdx) eEnv) fv)) ∧
        (rws[e].kind = 1 → (evalFormDAG terms forms rws[e].dst eEnv fv ↔
          evalFormDAG terms forms rws[e].src (succAtEnv rws[e].depth eEnv) fv)) ∧
        (rws[e].kind = 2 → (evalFormDAG terms forms rws[e].dst eEnv fv ↔
          evalFormDAG terms forms rws[e].src eEnv (pushEnv (eEnv rws[e].depth) fv))) ∧
        (rws[e].kind = 3 → (evalFormDAG terms forms rws[e].dst eEnv fv ↔
          evalFormDAG terms forms rws[e].src eEnv fv))) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro he eEnv fv
    have hok := hrok e he
    simp only [rwRecOk, List.getElem?_eq_getElem he] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hkind, hdepth⟩, htidx⟩, hrest⟩ := hok
    have htidx_bv0 : rws[e].kind = 0 → ∃ h : rws[e].tIdx < terms.length, terms[rws[e].tIdx].minBv = 0 := by
      intro hk0; rw [hk0] at htidx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htidx
      obtain ⟨hlt, hmb⟩ := htidx
      rw [List.getElem?_eq_getElem hlt] at hmb
      exact ⟨hlt, by simpa using hmb⟩
    constructor
    · intro his0
      rw [his0] at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hsrc, hdst⟩, hbody⟩ := hrest
      have hge_s : terms[rws[e].src]? = some terms[rws[e].src] := List.getElem?_eq_getElem hsrc
      have hge_d : terms[rws[e].dst]? = some terms[rws[e].dst] := List.getElem?_eq_getElem hdst
      rw [hge_s, hge_d] at hbody
      have hts_ok := htok rws[e].src hsrc
      have htd_ok := htok rws[e].dst hdst
      simp only [termRecOk, hge_s] at hts_ok
      simp only [termRecOk, hge_d] at htd_ok
      rcases htst : terms[rws[e].src].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htst] at hbody hts_ok
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
          (rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), hbody.2, htst]; rfl)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
          (rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), hbody.2, htst]; rfl)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        have hb2 := hbody.2
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩
        · simp only [hk0] at hb2
          rw [evalTermDAG_some (hge_s), htst]
          simp only [insertAtEnv]
          by_cases hlt : terms[rws[e].src].a1 < rws[e].depth
          · simp only [hlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
            rw [evalTermDAG_some (hge_d), hb2.1]; simp [hb2.2]
          · by_cases heq : terms[rws[e].src].a1 = rws[e].depth
            · simp only [heq, Nat.lt_irrefl, ↓reduceIte, beq_iff_eq] at hb2 ⊢
              rw [hb2]
            · simp only [hlt, heq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2
              rw [evalTermDAG_some (hge_d), hb2.1]
              have ha1 : terms[rws[e].dst].a1 = terms[rws[e].src].a1 - 1 := by omega
              simp [ha1, hlt, heq]
        · simp only [hk1] at hb2
          rw [evalTermDAG_some (hge_s), htst]
          simp only [succAtEnv]
          by_cases heq : terms[rws[e].src].a1 = rws[e].depth
          · simp only [heq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
            obtain ⟨htd4, hch⟩ := hb2
            simp only [htd4, Bool.and_eq_true, decide_eq_true_eq] at htd_ok
            obtain ⟨⟨hl, hr⟩, _⟩ := htd_ok
            have hl' : terms[rws[e].dst].a1 < terms.length := lt_trans hl hdst
            have hr' : terms[rws[e].dst].a2 < terms.length := lt_trans hr hdst
            rw [List.getElem?_eq_getElem hl', List.getElem?_eq_getElem hr'] at hch
            simp only [Bool.and_eq_true, beq_iff_eq] at hch
            rw [evalTermDAG_some (hge_d), htd4]; simp only [hl, hr, ↓reduceDIte]
            rw [evalTermDAG_some (List.getElem?_eq_getElem hl'), hch.1.1]
            rw [evalTermDAG_some (List.getElem?_eq_getElem hr'), hch.2]
            simp [hch.1.2]
          · simp only [heq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2
            rw [evalTermDAG_some (hge_d), hb2.1]; simp [hb2.2, heq]
        · simp only [hk2] at hb2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2
          rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), htst, hb2.1.2, hb2.2]; rfl
        · simp only [hk3] at hb2
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2
          rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), htst, hb2.1.2, hb2.2]; rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
        have hb3 := hbody.2
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩
        · simp only [hk0] at hb3; simp only [Bool.and_eq_true, beq_iff_eq] at hb3
          rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), htst, hb3.1, hb3.2]; rfl
        · simp only [hk1] at hb3; simp only [Bool.and_eq_true, beq_iff_eq] at hb3
          rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), htst, hb3.1, hb3.2]; rfl
        · simp only [hk2] at hb3
          rw [evalTermDAG_some (hge_s), htst]
          simp only [pushEnv]
          by_cases hz : terms[rws[e].src].a1 = 0
          · simp only [hz, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb3 ⊢
            rw [evalTermDAG_some (hge_d), hb3.1]; simp [hb3.2]
          · simp only [hz, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb3
            have ha1 : terms[rws[e].dst].a1 = terms[rws[e].src].a1 - 1 := by omega
            rw [evalTermDAG_some (hge_d), hb3.1]; simp [ha1, hz]
        · simp only [hk3] at hb3; simp only [Bool.and_eq_true, beq_iff_eq] at hb3
          rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), htst, hb3.1, hb3.2]; rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody hts_ok
        obtain ⟨⟨⟨hteq, hc1⟩, hc2⟩, hch⟩ := hbody
        simp only [hteq, Bool.and_eq_true, decide_eq_true_eq] at htd_ok
        have hc1_lt : rws[e].c1 < rws.length := lt_trans hc1 he
        have hc2_lt : rws[e].c2 < rws.length := lt_trans hc2 he
        rw [List.getElem?_eq_getElem hc1_lt, List.getElem?_eq_getElem hc2_lt] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 hc1_lt eEnv fv).1 hc1f
        have ih2 := (ih rws[e].c2 hc2 hc2_lt eEnv fv).1 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), hteq, htst]
          simp only [hts_ok.1.1, hts_ok.1.2, htd_ok.1.1, htd_ok.1.2, ↓reduceDIte]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody hts_ok
        obtain ⟨⟨⟨hteq, hc1⟩, hc2⟩, hch⟩ := hbody
        simp only [hteq, Bool.and_eq_true, decide_eq_true_eq] at htd_ok
        have hc1_lt : rws[e].c1 < rws.length := lt_trans hc1 he
        have hc2_lt : rws[e].c2 < rws.length := lt_trans hc2 he
        rw [List.getElem?_eq_getElem hc1_lt, List.getElem?_eq_getElem hc2_lt] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 hc1_lt eEnv fv).1 hc1f
        have ih2 := (ih rws[e].c2 hc2 hc2_lt eEnv fv).1 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalTermDAG_some (hge_s), evalTermDAG_some (hge_d), hteq, htst]
          simp only [hts_ok.1.1, hts_ok.1.2, htd_ok.1.1, htd_ok.1.2, ↓reduceDIte]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
      · cases hbody
    · intro his1
      rw [his1] at hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hsrc, hdst⟩, hbody⟩ := hrest
      have hge_s : forms[rws[e].src]? = some forms[rws[e].src] := List.getElem?_eq_getElem hsrc
      have hge_d : forms[rws[e].dst]? = some forms[rws[e].dst] := List.getElem?_eq_getElem hdst
      rw [hge_s, hge_d] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨⟨_, hteq⟩, hb⟩ := hbody
      have hfs_ok := hfok rws[e].src hsrc
      have hfd_ok := hfok rws[e].dst hdst
      simp only [formStructOk, hge_s] at hfs_ok
      simp only [formStructOk, hge_d] at hfd_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs_ok hfd_ok
      have hfs_r := hfs_ok.2
      have hfd_r := hfd_ok.2
      rcases hfst : forms[rws[e].src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [hfst] at hb hfs_r
      · refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
          (rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]; exact Iff.rfl)
      · refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
          (rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]; exact Iff.rfl)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he), List.getElem?_eq_getElem (lt_trans hc2 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) eEnv fv).1 hc1f
        have ih2 := (ih rws[e].c2 hc2 (lt_trans hc2 he) eEnv fv).1 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
          exact Iff.rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he), List.getElem?_eq_getElem (lt_trans hc2 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) eEnv fv).1 hc1f
        have ih2 := (ih rws[e].c2 hc2 (lt_trans hc2 he) eEnv fv).1 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
          exact Iff.rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he), List.getElem?_eq_getElem (lt_trans hc2 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) eEnv fv).1 hc1f
        have ih2 := (ih rws[e].c2 hc2 (lt_trans hc2 he) eEnv fv).1 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
          exact Iff.rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he), List.getElem?_eq_getElem (lt_trans hc2 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) eEnv fv).1 hc1f
        have ih2 := (ih rws[e].c2 hc2 (lt_trans hc2 he) eEnv fv).1 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
          exact Iff.rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb hfs_r
        simp only [hteq, hfst, Bool.and_eq_true, decide_eq_true_eq] at hfd_r
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he), List.getElem?_eq_getElem (lt_trans hc2 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) eEnv fv).2 hc1f
        have ih2 := (ih rws[e].c2 hc2 (lt_trans hc2 he) eEnv fv).2 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfs_r.1.2, hfd_r.1.1, hfd_r.1.2, ↓reduceDIte]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb hfs_r
        simp only [hteq, hfst, Bool.and_eq_true, decide_eq_true_eq] at hfd_r
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he), List.getElem?_eq_getElem (lt_trans hc2 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩, hc2f⟩, hc2k⟩, hc2t⟩, hc2d⟩,
          hc2s⟩, hc2dst⟩ := hch
        have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) eEnv fv).2 hc1f
        have ih2 := (ih rws[e].c2 hc2 (lt_trans hc2 he) eEnv fv).2 hc2f
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩ <;>
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfs_r.1.2, hfd_r.1.1, hfd_r.1.2, ↓reduceDIte]
          first
          | (rw [← hc1dst, ← hc2dst, ih1.1 (by omega), ih2.1 (by omega), hc1t, hc1d, hc1s, hc2t, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.1 (by omega), ih2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.1 (by omega), ih2.2.2.1 (by omega), hc1d, hc1s, hc2d, hc2s])
          | (rw [← hc1dst, ← hc2dst, ih1.2.2.2 (by omega), ih2.2.2.2 (by omega), hc1s, hc2s])
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb hfs_r
        simp only [hteq, hfst, Bool.and_eq_true, decide_eq_true_eq] at hfd_r
        obtain ⟨⟨hc1, _⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩ := hch
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine forall_congr' fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.1 (by omega)
          have htval : evalTermDAG terms (pushEnv x eEnv) fv rws[e].tIdx =
              evalTermDAG terms eEnv fv rws[e].tIdx := by
            obtain ⟨htlt, ht0⟩ := htidx_bv0 hk0
            exact evalTermDAG_env_congr htok rws[e].tIdx htlt fun k hk => by omega
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1
              (pushEnv x (insertAtEnv rws[e].depth (evalTermDAG terms eEnv fv rws[e].tIdx) eEnv)) fv
          rw [pushEnv_insertAtEnv, ← hc1dst, ih1, hc1t, hc1d, hc1s, htval]
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine forall_congr' fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.2.1 (by omega)
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1 (pushEnv x (succAtEnv rws[e].depth eEnv)) fv
          rw [pushEnv_succAtEnv, ← hc1dst, ih1, hc1d, hc1s]
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine forall_congr' fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.2.2.1 (by omega)
          have hpd : pushEnv x eEnv (rws[e].depth + 1) = eEnv rws[e].depth := by simp [pushEnv]
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1 (pushEnv x eEnv) (pushEnv (eEnv rws[e].depth) fv)
          rw [← hc1dst, ih1, hc1d, hc1s, hpd]
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine forall_congr' fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.2.2.2 (by omega)
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1 (pushEnv x eEnv) fv
          rw [← hc1dst, ih1, hc1s]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb hfs_r
        simp only [hteq, hfst, Bool.and_eq_true, decide_eq_true_eq] at hfd_r
        obtain ⟨⟨hc1, _⟩, hch⟩ := hb
        rw [List.getElem?_eq_getElem (lt_trans hc1 he)] at hch
        simp only [Bool.and_eq_true, beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨hc1f, hc1k⟩, hc1t⟩, hc1d⟩, hc1s⟩, hc1dst⟩ := hch
        refine ⟨fun hk0 => ?_, fun hk1 => ?_, fun hk2 => ?_, fun hk3 => ?_⟩
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine exists_congr fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.1 (by omega)
          have htval : evalTermDAG terms (pushEnv x eEnv) fv rws[e].tIdx =
              evalTermDAG terms eEnv fv rws[e].tIdx := by
            obtain ⟨htlt, ht0⟩ := htidx_bv0 hk0
            exact evalTermDAG_env_congr htok rws[e].tIdx htlt fun k hk => by omega
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1
              (pushEnv x (insertAtEnv rws[e].depth (evalTermDAG terms eEnv fv rws[e].tIdx) eEnv)) fv
          rw [pushEnv_insertAtEnv, ← hc1dst, ih1, hc1t, hc1d, hc1s, htval]
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine exists_congr fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.2.1 (by omega)
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1 (pushEnv x (succAtEnv rws[e].depth eEnv)) fv
          rw [pushEnv_succAtEnv, ← hc1dst, ih1, hc1d, hc1s]
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine exists_congr fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.2.2.1 (by omega)
          have hpd : pushEnv x eEnv (rws[e].depth + 1) = eEnv rws[e].depth := by simp [pushEnv]
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1 (pushEnv x eEnv) (pushEnv (eEnv rws[e].depth) fv)
          rw [← hc1dst, ih1, hc1d, hc1s, hpd]
        · rw [evalFormDAG_some (hge_s), evalFormDAG_some (hge_d), hteq, hfst]
          simp only [hfs_r.1.1, hfd_r.1.1, ↓reduceDIte]
          refine exists_congr fun x => ?_
          have ih1 := (ih rws[e].c1 hc1 (lt_trans hc1 he) (pushEnv x eEnv) fv).2 hc1f |>.2.2.2 (by omega)
          change evalFormDAG terms forms forms[rws[e].dst].a1 (pushEnv x eEnv) fv ↔
            evalFormDAG terms forms forms[rws[e].src].a1 (pushEnv x eEnv) fv
          rw [← hc1dst, ih1, hc1s]
      · cases hb

/-- Prefix-form soundness of `parseRecOk` for unary bound variables `toksOfBvar k`. -/
lemma parseSeg_bvar_prefix_sound {terms : List TermRec} {forms : List FormRec}
    {parse : List ParseRec}
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true) :
    ∀ {k j : ℕ} (hj : j < parse.length) {rest : List ℕ},
      parse[j].isForm = 0 →
      (parse.drop j).map ParseRec.tok = toksOfBvar k ++ rest →
      parse[j].endPos = j + (toksOfBvar k).length ∧
      ∃ hn : parse[j].node < terms.length,
        terms[parse[j].node].tag = 2 ∧
        terms[parse[j].node].a1 = k := by
  intro k
  induction k with
  | zero =>
    intro j hj rest his0 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hok
    simp only [his0] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hnode] at hbody; dsimp only at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    obtain ⟨htok0, _⟩ := List.cons.inj hdrop
    rw [htok0] at hbody
    simp only [TOK_BVAR0, Bool.and_eq_true, beq_iff_eq] at hbody
    exact ⟨by simp [toksOfBvar, hbody.1.1], hnode, hbody.1.2, hbody.2⟩
  | succ k ih =>
    intro j hj rest his0 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hok
    simp only [his0] at hok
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
    obtain ⟨⟨⟨hp1f, hendeq⟩, htag2⟩, htn1⟩ := hbody2
    obtain ⟨hend1, hn1, ht1, ha1⟩ := ih hj1 hp1f hdrop1
    rw [List.getElem?_eq_getElem hn1] at htn1; dsimp only at htn1
    simp only [Bool.and_eq_true, beq_iff_eq] at htn1
    exact ⟨by simp only [toksOfBvar, List.length_cons]; omega, hnode, htag2, by omega⟩

/-- Prefix-form semantic soundness of `parseRecOk` for closed terms. -/
lemma parseSeg_term_prefix_sound {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec} {parse : List ParseRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true) :
    ∀ {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) {j : ℕ} (hj : j < parse.length) {rest : List ℕ},
      parse[j].isForm = 0 →
      (parse.drop j).map ParseRec.tok = toksOfTerm t ++ rest →
      parse[j].endPos = j + (toksOfTerm t).length ∧
      parse[j].node < terms.length ∧
      ∀ (e : Fin n → V) (eNat fv : ℕ → V),
        (∀ x : Fin n, eNat x.val = e x) →
        evalTermDAG terms eNat fv parse[j].node = t.valb e := by
  intro n t
  induction t with
  | bvar x =>
    intro j hj rest his0 hdrop
    obtain ⟨hend, hn, ht2, ha1⟩ := parseSeg_bvar_prefix_sound hpok hj his0 hdrop
    refine ⟨hend, hn, fun e eNat fv he => ?_⟩
    rw [evalTermDAG_some (List.getElem?_eq_getElem hn), ht2]
    simp [ha1, he x, Semiterm.valb]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    intro j hj rest his0 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his0] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : terms[parse[j].node]? = some terms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    match ar, f with
    | 0, .zero =>
      simp only [toksOfTerm, List.singleton_append] at hdrop
      obtain ⟨htok0, _⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_ZERO, Bool.and_eq_true, beq_iff_eq] at hbody
      refine ⟨by simp [toksOfTerm, hbody.1], hnode, fun e eNat fv _ => ?_⟩
      rw [evalTermDAG_some (hgn), hbody.2]; simp [Semiterm.valb, Semiterm.val_func]; rfl
    | 0, .one =>
      simp only [toksOfTerm, List.singleton_append] at hdrop
      obtain ⟨htok0, _⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_ONE, Bool.and_eq_true, beq_iff_eq] at hbody
      refine ⟨by simp [toksOfTerm, hbody.1], hnode, fun e eNat fv _ => ?_⟩
      rw [evalTermDAG_some (hgn), hbody.2]; simp [Semiterm.valb, Semiterm.val_func]; rfl
    | 2, .add =>
      simp only [toksOfTerm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody
      simp only [TOK_ADD, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag4⟩, ha1⟩, ha2⟩ := hbody3
      obtain ⟨hend1, _, hev0⟩ := ih 0 hj1 hp1f hdrop1
      have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok =
          toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨hend2, _, hev1⟩ := ih 1 hp1lt hp2f hdrop2
      have htnok := htok parse[j].node hnode
      simp only [termRecOk, hgn, htag4] at htnok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htnok
      refine ⟨by simp only [toksOfTerm, List.length_cons, List.length_append]; omega, hnode,
        fun e eNat fv he => ?_⟩
      rw [evalTermDAG_some (hgn), htag4]
      simp only [htnok.1.1, htnok.1.2, ↓reduceDIte]; simp only [ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
      simp [Semiterm.valb, Semiterm.val_func]; rfl
    | 2, .mul =>
      simp only [toksOfTerm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody
      simp only [TOK_MUL, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag5⟩, ha1⟩, ha2⟩ := hbody3
      obtain ⟨hend1, _, hev0⟩ := ih 0 hj1 hp1f hdrop1
      have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok =
          toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨hend2, _, hev1⟩ := ih 1 hp1lt hp2f hdrop2
      have htnok := htok parse[j].node hnode
      simp only [termRecOk, hgn, htag5] at htnok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htnok
      refine ⟨by simp only [toksOfTerm, List.length_cons, List.length_append]; omega, hnode,
        fun e eNat fv he => ?_⟩
      rw [evalTermDAG_some (hgn), htag5]
      simp only [htnok.1.1, htnok.1.2, ↓reduceDIte]; simp only [ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
      simp [Semiterm.valb, Semiterm.val_func]; rfl

/-- Prefix-form semantic soundness of `parseRecOk` for closed semisentences. -/
lemma parseSeg_form_prefix_sound {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec} {parse : List ParseRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true) :
    ∀ {n : ℕ} (φ : ArithmeticSemisentence n) {j : ℕ} (hj : j < parse.length) {rest : List ℕ},
      parse[j].isForm = 1 →
      (parse.drop j).map ParseRec.tok = toksOfForm φ ++ rest →
      parse[j].endPos = j + (toksOfForm φ).length ∧
      parse[j].node < forms.length ∧
      ∀ (e : Fin n → V) (eNat fv : ℕ → V),
        (∀ x : Fin n, eNat x.val = e x) →
        (evalFormDAG terms forms parse[j].node eNat fv ↔ V ⊧/e φ) := by
  intro n φ
  induction φ with
  | verum =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.singleton_append] at hdrop
    obtain ⟨htok0, _⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_VERUM, Bool.and_eq_true, beq_iff_eq] at hbody
    refine ⟨by simp [toksOfForm, hbody.1], hnode, fun e eNat fv _ => ?_⟩
    rw [evalFormDAG_some (hgn), hbody.2]; simp [Semiformula.Evalb]; trivial
  | falsum =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.singleton_append] at hdrop
    obtain ⟨htok0, _⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_FALSUM, Bool.and_eq_true, beq_iff_eq] at hbody
    refine ⟨by simp [toksOfForm, hbody.1], hnode, fun e eNat fv _ => ?_⟩
    rw [evalFormDAG_some (hgn), hbody.2]; simp [Semiformula.Evalb]; exact fun h => h
  | @rel n ar r v =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    match ar, r with
    | 2, .eq =>
      simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_EQ, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag⟩, ha1⟩, ha2⟩ := hbody3
      obtain ⟨hend1, _, hev0⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 0) hj1 hp1f hdrop1
      have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok =
          toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨hend2, _, hev1⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 1) hp1lt hp2f hdrop2
      refine ⟨by simp only [toksOfForm, List.length_cons, List.length_append]; omega, hnode,
        fun e eNat fv he => ?_⟩
      rw [evalFormDAG_some (hgn), htag, ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
      simp [Semiformula.Evalb, Semiformula.eval_rel, Semiterm.valb]; rfl
    | 2, .lt =>
      simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_LT, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag⟩, ha1⟩, ha2⟩ := hbody3
      obtain ⟨hend1, _, hev0⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 0) hj1 hp1f hdrop1
      have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok =
          toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨hend2, _, hev1⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 1) hp1lt hp2f hdrop2
      refine ⟨by simp only [toksOfForm, List.length_cons, List.length_append]; omega, hnode,
        fun e eNat fv he => ?_⟩
      rw [evalFormDAG_some (hgn), htag, ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
      simp [Semiformula.Evalb, Semiformula.eval_rel, Semiterm.valb]; rfl
  | @nrel n ar r v =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    match ar, r with
    | 2, .eq =>
      simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_NEQ, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag⟩, ha1⟩, ha2⟩ := hbody3
      obtain ⟨hend1, _, hev0⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 0) hj1 hp1f hdrop1
      have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok =
          toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨hend2, _, hev1⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 1) hp1lt hp2f hdrop2
      refine ⟨by simp only [toksOfForm, List.length_cons, List.length_append]; omega, hnode,
        fun e eNat fv he => ?_⟩
      rw [evalFormDAG_some (hgn), htag, ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
      simp [Semiformula.Evalb, Semiformula.eval_nrel, Semiterm.valb]; rfl
    | 2, .lt =>
      simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
      obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
      rw [htok0] at hbody; simp only [TOK_NLT, Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag⟩, ha1⟩, ha2⟩ := hbody3
      obtain ⟨hend1, _, hev0⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 0) hj1 hp1f hdrop1
      have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok =
          toksOfTerm (v 1) ++ rest := by
        rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
      obtain ⟨hend2, _, hev1⟩ := parseSeg_term_prefix_sound (V := V) htok hpok (v 1) hp1lt hp2f hdrop2
      refine ⟨by simp only [toksOfForm, List.length_cons, List.length_append]; omega, hnode,
        fun e eNat fv he => ?_⟩
      rw [evalFormDAG_some (hgn), htag, ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
      simp [Semiformula.Evalb, Semiformula.eval_nrel, Semiterm.valb]; rfl
  | and φ ψ ihφ ihψ =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_AND, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
    obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
    rw [List.getElem?_eq_getElem hp1lt] at hbody3
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
    obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag⟩, ha1⟩, ha2⟩ := hbody3
    obtain ⟨hend1, _, hev0⟩ := ihφ hj1 hp1f hdrop1
    have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok = toksOfForm ψ ++ rest := by
      rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
    obtain ⟨hend2, _, hev1⟩ := ihψ hp1lt hp2f hdrop2
    have hfnok := hfok parse[j].node hnode
    simp only [formStructOk, hgn, htag] at hfnok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfnok
    refine ⟨by simp only [toksOfForm, List.length_cons, List.length_append]; omega, hnode,
      fun e eNat fv he => ?_⟩
    rw [evalFormDAG_some (hgn), htag]
    simp only [hfnok.2.1.1, hfnok.2.1.2, ↓reduceDIte]; simp only [ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
    rfl
  | or φ ψ ihφ ihψ =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append, List.append_assoc] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_OR, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
    obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
    rw [List.getElem?_eq_getElem hp1lt] at hbody3
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
    obtain ⟨⟨⟨⟨hp2f, hendeq⟩, htag⟩, ha1⟩, ha2⟩ := hbody3
    obtain ⟨hend1, _, hev0⟩ := ihφ hj1 hp1f hdrop1
    have hdrop2 : (parse.drop parse[j + 1].endPos).map ParseRec.tok = toksOfForm ψ ++ rest := by
      rw [hend1, ← List.drop_drop, List.map_drop, hdrop1]; simp
    obtain ⟨hend2, _, hev1⟩ := ihψ hp1lt hp2f hdrop2
    have hfnok := hfok parse[j].node hnode
    simp only [formStructOk, hgn, htag] at hfnok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfnok
    refine ⟨by simp only [toksOfForm, List.length_cons, List.length_append]; omega, hnode,
      fun e eNat fv he => ?_⟩
    rw [evalFormDAG_some (hgn), htag]
    simp only [hfnok.2.1.1, hfnok.2.1.2, ↓reduceDIte]; simp only [ha1, ha2, hev0 e eNat fv he, hev1 e eNat fv he]
    rfl
  | all φ ih =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_ALL, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
    obtain ⟨⟨⟨hp1f, hendeq⟩, htag⟩, ha1⟩ := hbody2
    obtain ⟨hend1, _, hev0⟩ := ih hj1 hp1f hdrop1
    have hfnok := hfok parse[j].node hnode
    simp only [formStructOk, hgn, htag] at hfnok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfnok
    refine ⟨by simp only [toksOfForm, List.length_cons]; omega, hnode,
      fun e eNat fv he => ?_⟩
    rw [evalFormDAG_some (hgn), htag]
    simp only [hfnok.2.1.1, ↓reduceDIte]; simp only [ha1]
    refine forall_congr' fun x => hev0 (x :> e) (pushEnv x eNat) fv fun idx => ?_
    cases idx using Fin.cases with
    | zero => rfl
    | succ idx => simpa [pushEnv] using he idx
  | exs φ ih =>
    intro j hj rest his1 hdrop
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his1] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨_, hnode, hbody⟩ := hok
    have hgn : forms[parse[j].node]? = some forms[parse[j].node] := List.getElem?_eq_getElem hnode
    rw [hgn] at hbody
    rw [List.drop_eq_getElem_cons hj, List.map_cons] at hdrop
    simp only [toksOfForm, List.cons_append] at hdrop
    obtain ⟨htok0, hdrop1⟩ := List.cons.inj hdrop
    rw [htok0] at hbody; simp only [TOK_EXS, Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨hj1, hbody2⟩ := hbody
    rw [List.getElem?_eq_getElem hj1] at hbody2
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
    obtain ⟨⟨⟨hp1f, hendeq⟩, htag⟩, ha1⟩ := hbody2
    obtain ⟨hend1, _, hev0⟩ := ih hj1 hp1f hdrop1
    have hfnok := hfok parse[j].node hnode
    simp only [formStructOk, hgn, htag] at hfnok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfnok
    refine ⟨by simp only [toksOfForm, List.length_cons]; omega, hnode,
      fun e eNat fv he => ?_⟩
    rw [evalFormDAG_some (hgn), htag]
    simp only [hfnok.2.1.1, ↓reduceDIte]; simp only [ha1]
    refine exists_congr fun x => hev0 (x :> e) (pushEnv x eNat) fv fun idx => ?_
    cases idx using Fin.cases with
    | zero => rfl
    | succ idx => simpa [pushEnv] using he idx

lemma parseSeg_sentence_sound {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec} {parse : List ParseRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true)
    {σ : ArithmeticSentence} {j : ℕ} (hj : j < parse.length)
    (his1 : parse[j].isForm = 1) (hseg : parseSegTokens parse j = toksOfForm σ)
    (eNat fv : ℕ → V) :
    evalFormDAG terms forms parse[j].node eNat fv ↔ V↓[ℒₒᵣ] ⊧ σ := by
  have hgj : parse[j]? = some parse[j] := List.getElem?_eq_getElem hj
  have hok := hpok j hj
  rw [parseRecOk_some (hgj)] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hdrop : (parse.drop j).map ParseRec.tok =
      toksOfForm σ ++ (parse.drop parse[j].endPos).map ParseRec.tok := by
    have hsplit : parse.drop j =
        (parse.drop j).take (parse[j].endPos - j) ++ parse.drop parse[j].endPos := by
      conv_lhs => rw [← List.take_append_drop (parse[j].endPos - j) (parse.drop j)]
      rw [List.drop_drop]
      have : j + (parse[j].endPos - j) = parse[j].endPos := by omega
      rw [this]
    rw [hsplit, List.map_append]
    simp only [parseSegTokens, hgj] at hseg
    rw [hseg]
  obtain ⟨_, _, hev⟩ := parseSeg_form_prefix_sound (V := V) htok hfok hpok σ hj his1 hdrop
  simpa [models_iff] using hev ![] eNat fv fun x => Fin.elim0 x

/-! #### Parse-Segment Token Equality & Dual-Polarity Soundness (for `ParseMP`) -/

private lemma parseSegTokens_eq_cons_of_lt {parse : List ParseRec} {j : ℕ}
    (hj : j < parse.length) (hlt : j < parse[j].endPos) :
    parseSegTokens parse j =
      parse[j].tok :: ((parse.drop (j + 1)).take (parse[j].endPos - (j + 1))).map ParseRec.tok := by
  have hgj : parse[j]? = some parse[j] := List.getElem?_eq_getElem hj
  simp only [parseSegTokens, hgj]
  obtain ⟨d, hd⟩ : ∃ d, parse[j].endPos - j = d + 1 := ⟨parse[j].endPos - (j + 1), by omega⟩
  have hd' : parse[j].endPos - (j + 1) = d := by omega
  rw [hd, hd', List.drop_eq_getElem_cons hj, List.take_succ_cons, List.map_cons]

private lemma parseSegTokens_eq_singleton {parse : List ParseRec} {j : ℕ}
    (hj : j < parse.length) (he : parse[j].endPos = j + 1) :
    parseSegTokens parse j = [parse[j].tok] := by
  rw [parseSegTokens_eq_cons_of_lt hj (by omega), he]; simp

private lemma parseSegTokens_eq_cons_child {parse : List ParseRec} {j : ℕ}
    (hj : j < parse.length) (hj1 : j + 1 < parse.length)
    (he : parse[j].endPos = parse[j + 1].endPos) (hlt1 : j + 1 < parse[j + 1].endPos) :
    parseSegTokens parse j = parse[j].tok :: parseSegTokens parse (j + 1) := by
  rw [parseSegTokens_eq_cons_of_lt hj (by omega), he]
  simp [parseSegTokens, List.getElem?_eq_getElem hj1]

private lemma parseSegTokens_eq_cons_two {parse : List ParseRec} {j : ℕ}
    (hj : j < parse.length) (hj1 : j + 1 < parse.length) (hm : parse[j + 1].endPos < parse.length)
    (hlt1 : j + 1 < parse[j + 1].endPos) (hlt2 : parse[j + 1].endPos < parse[parse[j + 1].endPos].endPos)
    (he : parse[j].endPos = parse[parse[j + 1].endPos].endPos) :
    parseSegTokens parse j =
      parse[j].tok :: (parseSegTokens parse (j + 1) ++ parseSegTokens parse parse[j + 1].endPos) := by
  rw [parseSegTokens_eq_cons_of_lt hj (by omega), he]
  have h1 : parseSegTokens parse (j + 1) =
      ((parse.drop (j + 1)).take (parse[j + 1].endPos - (j + 1))).map ParseRec.tok := by
    simp [parseSegTokens, List.getElem?_eq_getElem hj1]
  have h2 : parseSegTokens parse parse[j + 1].endPos =
      ((parse.drop parse[j + 1].endPos).take
        (parse[parse[j + 1].endPos].endPos - parse[j + 1].endPos)).map ParseRec.tok := by
    simp [parseSegTokens, List.getElem?_eq_getElem hm]
  rw [h1, h2, ← List.map_append]
  congr 1; congr 1
  have hlen : parse[parse[j + 1].endPos].endPos - (j + 1) =
      (parse[j + 1].endPos - (j + 1)) +
        (parse[parse[j + 1].endPos].endPos - parse[j + 1].endPos) := by omega
  rw [hlen, List.take_add, List.drop_drop]
  have hadd : j + 1 + (parse[j + 1].endPos - (j + 1)) = parse[j + 1].endPos := by omega
  rw [hadd]

private lemma parseSegTokens_term_map_flipTok {terms : List TermRec} {forms : List FormRec}
    {parse : List ParseRec}
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true) :
    ∀ (m : ℕ) {j : ℕ} (hj : j < parse.length),
      parse[j].endPos - j ≤ m → parse[j].isForm = 0 →
      (parseSegTokens parse j).map flipTok = parseSegTokens parse j := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro j hj hm his0
    have hok := hpok j hj
    rw [parseRecOk_some (List.getElem?_eq_getElem hj), his0] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hlt, _⟩, hnode, hbody⟩ := hok
    rw [List.getElem?_eq_getElem hnode] at hbody
    rcases htokv : parse[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htokv] at hbody
    · cases hbody
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      rw [parseSegTokens_eq_singleton hj hbody.1, htokv]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      rw [parseSegTokens_eq_singleton hj hbody.1, htokv]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      have hok1 := hpok (j + 1) hj1
      rw [parseRecOk_some (List.getElem?_eq_getElem hj1)] at hok1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
      have hok2 := hpok parse[j + 1].endPos hp1lt
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt)] at hok2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2
      rw [parseSegTokens_eq_cons_two hj hj1 hp1lt hok1.1.1 hok2.1.1 hbody3.1.1.1.2, htokv]
      simp only [List.map_cons, List.map_append, flipTok]
      rw [ih (parse[j + 1].endPos - (j + 1)) (by omega) hj1 le_rfl hp1f,
          ih (parse[parse[j + 1].endPos].endPos - parse[j + 1].endPos) (by omega) hp1lt le_rfl
            hbody3.1.1.1.1]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody2
      obtain ⟨⟨hp1f, hp1lt⟩, hbody3⟩ := hbody2
      rw [List.getElem?_eq_getElem hp1lt] at hbody3
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody3
      have hok1 := hpok (j + 1) hj1
      rw [parseRecOk_some (List.getElem?_eq_getElem hj1)] at hok1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
      have hok2 := hpok parse[j + 1].endPos hp1lt
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt)] at hok2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2
      rw [parseSegTokens_eq_cons_two hj hj1 hp1lt hok1.1.1 hok2.1.1 hbody3.1.1.1.2, htokv]
      simp only [List.map_cons, List.map_append, flipTok]
      rw [ih (parse[j + 1].endPos - (j + 1)) (by omega) hj1 le_rfl hp1f,
          ih (parse[parse[j + 1].endPos].endPos - parse[j + 1].endPos) (by omega) hp1lt le_rfl
            hbody3.1.1.1.1]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      rw [parseSegTokens_eq_singleton hj hbody.1.1, htokv]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      obtain ⟨hj1, hbody2⟩ := hbody
      rw [List.getElem?_eq_getElem hj1] at hbody2
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody2
      have hok1 := hpok (j + 1) hj1
      rw [parseRecOk_some (List.getElem?_eq_getElem hj1)] at hok1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1
      rw [parseSegTokens_eq_cons_child hj hj1 hbody2.1.1.2 hok1.1.1, htokv]
      simp only [List.map_cons, flipTok]
      rw [ih (parse[j + 1].endPos - (j + 1)) (by omega) hj1 le_rfl hbody2.1.1.1]
    · cases hbody

private lemma parseSeg_term_prefix_eq {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec} {parse : List ParseRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true) :
    ∀ (m : ℕ) {j₁ j₂ : ℕ} (hj₁ : j₁ < parse.length) (hj₂ : j₂ < parse.length)
      {rest₁ rest₂ : List ℕ},
      parse[j₁].endPos - j₁ ≤ m → parse[j₁].isForm = 0 → parse[j₂].isForm = 0 →
      parseSegTokens parse j₁ ++ rest₁ = parseSegTokens parse j₂ ++ rest₂ →
      parseSegTokens parse j₁ = parseSegTokens parse j₂ ∧ rest₁ = rest₂ ∧
      (terms[parse[j₁].node]?.map TermRec.tag = some 2 →
        terms[parse[j₂].node]?.map TermRec.tag = some 2 ∧
        terms[parse[j₁].node]?.map TermRec.a1 = terms[parse[j₂].node]?.map TermRec.a1) ∧
      ∀ (e fv : ℕ → V),
        evalTermDAG terms e fv parse[j₁].node = evalTermDAG terms e fv parse[j₂].node := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro j₁ j₂ hj₁ hj₂ rest₁ rest₂ hm his1 his2 heq
    have hok1 := hpok j₁ hj₁
    have hok2 := hpok j₂ hj₂
    rw [parseRecOk_some (List.getElem?_eq_getElem hj₁), his1] at hok1
    rw [parseRecOk_some (List.getElem?_eq_getElem hj₂), his2] at hok2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1 hok2
    obtain ⟨⟨hlt1, _⟩, hn1, hb1⟩ := hok1
    obtain ⟨⟨hlt2, _⟩, hn2, hb2⟩ := hok2
    have hgn1 : terms[parse[j₁].node]? = some terms[parse[j₁].node] := List.getElem?_eq_getElem hn1
    have hgn2 : terms[parse[j₂].node]? = some terms[parse[j₂].node] := List.getElem?_eq_getElem hn2
    rw [hgn1] at hb1; rw [hgn2] at hb2
    have hhead : parse[j₁].tok = parse[j₂].tok := by
      have h1 := parseSegTokens_eq_cons_of_lt hj₁ hlt1
      have h2 := parseSegTokens_eq_cons_of_lt hj₂ hlt2
      rw [h1, h2, List.cons_append, List.cons_append] at heq
      exact (List.cons.inj heq).1
    rw [← hhead] at hb2
    rcases htk : parse[j₁].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htk] at hb1 hb2
    · cases hb1
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb1 hb2
      have hs1 := parseSegTokens_eq_singleton hj₁ hb1.1
      have hs2 := parseSegTokens_eq_singleton hj₂ hb2.1
      rw [hs1, hs2, htk, ← hhead, htk] at heq
      simp only [List.singleton_append, List.cons.injEq, true_and] at heq
      refine ⟨by rw [hs1, hs2, hhead], heq, fun ht2 => by simp [hgn1, hb1.2] at ht2,
        fun e fv => by rw [evalTermDAG_some (hgn1), evalTermDAG_some (hgn2), hb1.2, hb2.2]; rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb1 hb2
      have hs1 := parseSegTokens_eq_singleton hj₁ hb1.1
      have hs2 := parseSegTokens_eq_singleton hj₂ hb2.1
      rw [hs1, hs2, htk, ← hhead, htk] at heq
      simp only [List.singleton_append, List.cons.injEq, true_and] at heq
      refine ⟨by rw [hs1, hs2, hhead], heq, fun ht2 => by simp [hgn1, hb1.2] at ht2,
        fun e fv => by rw [evalTermDAG_some (hgn1), evalTermDAG_some (hgn2), hb1.2, hb2.2]; rfl⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
      obtain ⟨hj1', hb1'⟩ := hb1; obtain ⟨hj2', hb2'⟩ := hb2
      rw [List.getElem?_eq_getElem hj1'] at hb1'
      rw [List.getElem?_eq_getElem hj2'] at hb2'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb1' hb2'
      obtain ⟨⟨hp1f1, hp1lt1⟩, hb1''⟩ := hb1'
      obtain ⟨⟨hp1f2, hp1lt2⟩, hb2''⟩ := hb2'
      rw [List.getElem?_eq_getElem hp1lt1] at hb1''
      rw [List.getElem?_eq_getElem hp1lt2] at hb2''
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1'' hb2''
      have hok1a := hpok (j₁ + 1) hj1'; rw [parseRecOk_some (List.getElem?_eq_getElem hj1')] at hok1a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1a
      have hok1b := hpok parse[j₁ + 1].endPos hp1lt1
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt1)] at hok1b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1b
      have hok2a := hpok (j₂ + 1) hj2'; rw [parseRecOk_some (List.getElem?_eq_getElem hj2')] at hok2a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2a
      have hok2b := hpok parse[j₂ + 1].endPos hp1lt2
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt2)] at hok2b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2b
      have hs1 := parseSegTokens_eq_cons_two hj₁ hj1' hp1lt1 hok1a.1.1 hok1b.1.1 hb1''.1.1.1.2
      have hs2 := parseSegTokens_eq_cons_two hj₂ hj2' hp1lt2 hok2a.1.1 hok2b.1.1 hb2''.1.1.1.2
      rw [hs1, hs2, List.cons_append, List.cons_append, List.append_assoc, List.append_assoc] at heq
      have htail := (List.cons.inj heq).2
      obtain ⟨hsegL, hrestL, _, hevL⟩ :=
        ih (parse[j₁ + 1].endPos - (j₁ + 1)) (by omega) hj1' hj2' le_rfl hp1f1 hp1f2 htail
      obtain ⟨hsegR, hrestR, _, hevR⟩ :=
        ih (parse[parse[j₁ + 1].endPos].endPos - parse[j₁ + 1].endPos) (by omega)
          hp1lt1 hp1lt2 le_rfl hb1''.1.1.1.1 hb2''.1.1.1.1 hrestL
      have htn1 := htok parse[j₁].node hn1
      simp only [termRecOk, hgn1, hb1''.1.1.2] at htn1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htn1
      have htn2 := htok parse[j₂].node hn2
      simp only [termRecOk, hgn2, hb2''.1.1.2] at htn2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htn2
      refine ⟨by rw [hs1, hs2, hhead, hsegL, hsegR], hrestR,
        fun ht2 => by simp [hgn1, hb1''.1.1.2] at ht2, fun e fv => ?_⟩
      rw [evalTermDAG_some (hgn1), evalTermDAG_some (hgn2), hb1''.1.1.2, hb2''.1.1.2]
      simp only [htn1.1.1, htn1.1.2, htn2.1.1, htn2.1.2, ↓reduceDIte]; simp only [hb1''.1.2, hb1''.2, hb2''.1.2, hb2''.2, hevL e fv, hevR e fv]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
      obtain ⟨hj1', hb1'⟩ := hb1; obtain ⟨hj2', hb2'⟩ := hb2
      rw [List.getElem?_eq_getElem hj1'] at hb1'
      rw [List.getElem?_eq_getElem hj2'] at hb2'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb1' hb2'
      obtain ⟨⟨hp1f1, hp1lt1⟩, hb1''⟩ := hb1'
      obtain ⟨⟨hp1f2, hp1lt2⟩, hb2''⟩ := hb2'
      rw [List.getElem?_eq_getElem hp1lt1] at hb1''
      rw [List.getElem?_eq_getElem hp1lt2] at hb2''
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1'' hb2''
      have hok1a := hpok (j₁ + 1) hj1'; rw [parseRecOk_some (List.getElem?_eq_getElem hj1')] at hok1a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1a
      have hok1b := hpok parse[j₁ + 1].endPos hp1lt1
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt1)] at hok1b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1b
      have hok2a := hpok (j₂ + 1) hj2'; rw [parseRecOk_some (List.getElem?_eq_getElem hj2')] at hok2a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2a
      have hok2b := hpok parse[j₂ + 1].endPos hp1lt2
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt2)] at hok2b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2b
      have hs1 := parseSegTokens_eq_cons_two hj₁ hj1' hp1lt1 hok1a.1.1 hok1b.1.1 hb1''.1.1.1.2
      have hs2 := parseSegTokens_eq_cons_two hj₂ hj2' hp1lt2 hok2a.1.1 hok2b.1.1 hb2''.1.1.1.2
      rw [hs1, hs2, List.cons_append, List.cons_append, List.append_assoc, List.append_assoc] at heq
      have htail := (List.cons.inj heq).2
      obtain ⟨hsegL, hrestL, _, hevL⟩ :=
        ih (parse[j₁ + 1].endPos - (j₁ + 1)) (by omega) hj1' hj2' le_rfl hp1f1 hp1f2 htail
      obtain ⟨hsegR, hrestR, _, hevR⟩ :=
        ih (parse[parse[j₁ + 1].endPos].endPos - parse[j₁ + 1].endPos) (by omega)
          hp1lt1 hp1lt2 le_rfl hb1''.1.1.1.1 hb2''.1.1.1.1 hrestL
      have htn1 := htok parse[j₁].node hn1
      simp only [termRecOk, hgn1, hb1''.1.1.2] at htn1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htn1
      have htn2 := htok parse[j₂].node hn2
      simp only [termRecOk, hgn2, hb2''.1.1.2] at htn2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htn2
      refine ⟨by rw [hs1, hs2, hhead, hsegL, hsegR], hrestR,
        fun ht2 => by simp [hgn1, hb1''.1.1.2] at ht2, fun e fv => ?_⟩
      rw [evalTermDAG_some (hgn1), evalTermDAG_some (hgn2), hb1''.1.1.2, hb2''.1.1.2]
      simp only [htn1.1.1, htn1.1.2, htn2.1.1, htn2.1.2, ↓reduceDIte]; simp only [hb1''.1.2, hb1''.2, hb2''.1.2, hb2''.2, hevL e fv, hevR e fv]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb1 hb2
      have hs1 := parseSegTokens_eq_singleton hj₁ hb1.1.1
      have hs2 := parseSegTokens_eq_singleton hj₂ hb2.1.1
      rw [hs1, hs2, htk, ← hhead, htk] at heq
      simp only [List.singleton_append, List.cons.injEq, true_and] at heq
      refine ⟨by rw [hs1, hs2, hhead], heq,
        fun _ => by simp [hgn1, hgn2, hb2.1.2, hb1.2, hb2.2],
        fun e fv => by rw [evalTermDAG_some (hgn1), evalTermDAG_some (hgn2), hb1.1.2, hb2.1.2, hb1.2, hb2.2]; rfl⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
      obtain ⟨hj1', hb1'⟩ := hb1; obtain ⟨hj2', hb2'⟩ := hb2
      rw [List.getElem?_eq_getElem hj1'] at hb1'
      rw [List.getElem?_eq_getElem hj2'] at hb2'
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1' hb2'
      obtain ⟨⟨⟨hp1f1, he1⟩, ht1⟩, htn1⟩ := hb1'
      obtain ⟨⟨⟨hp1f2, he2⟩, ht2⟩, htn2⟩ := hb2'
      have hok1a := hpok (j₁ + 1) hj1'; rw [parseRecOk_some (List.getElem?_eq_getElem hj1')] at hok1a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1a
      have hok2a := hpok (j₂ + 1) hj2'; rw [parseRecOk_some (List.getElem?_eq_getElem hj2')] at hok2a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2a
      have hs1 := parseSegTokens_eq_cons_child hj₁ hj1' he1 hok1a.1.1
      have hs2 := parseSegTokens_eq_cons_child hj₂ hj2' he2 hok2a.1.1
      rw [hs1, hs2, List.cons_append, List.cons_append] at heq
      have htail := (List.cons.inj heq).2
      obtain ⟨hsegC, hrestC, hbvC, _⟩ :=
        ih (parse[j₁ + 1].endPos - (j₁ + 1)) (by omega) hj1' hj2' le_rfl hp1f1 hp1f2 htail
      cases htc1 : terms[parse[j₁ + 1].node]? with
      | none => rw [htc1] at htn1; cases htn1
      | some tc1 =>
        cases htc2 : terms[parse[j₂ + 1].node]? with
        | none => rw [htc2] at htn2; cases htn2
        | some tc2 =>
          rw [htc1] at htn1; rw [htc2] at htn2
          simp only [Bool.and_eq_true, beq_iff_eq] at htn1 htn2
          have ⟨_, ha1c⟩ := hbvC (by simp [htc1, htn1.1])
          simp only [htc1, htc2, Option.map_some, Option.some.injEq] at ha1c
          refine ⟨by rw [hs1, hs2, hhead, hsegC], hrestC,
            fun _ => by simp [hgn1, hgn2, ht2, htn1.2, htn2.2, ha1c],
            fun e fv => by
              rw [evalTermDAG_some (hgn1), evalTermDAG_some (hgn2), ht1, ht2, htn1.2, htn2.2, ha1c]; rfl⟩
    · cases hb1

private lemma parseSeg_dual_prefix_sound {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec} {parse : List ParseRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true) :
    ∀ (m : ℕ) {j₁ j₂ : ℕ} (hj₁ : j₁ < parse.length) (hj₂ : j₂ < parse.length)
      {rest₁ rest₂ : List ℕ},
      parse[j₁].endPos - j₁ ≤ m → parse[j₁].isForm = 1 → parse[j₂].isForm = 1 →
      parseSegTokens parse j₁ ++ rest₁ = (parseSegTokens parse j₂).map flipTok ++ rest₂ →
      parseSegTokens parse j₁ = (parseSegTokens parse j₂).map flipTok ∧ rest₁ = rest₂ ∧
      ∀ (e fv : ℕ → V),
        (evalFormDAG terms forms parse[j₁].node e fv ↔
          ¬ evalFormDAG terms forms parse[j₂].node e fv) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro j₁ j₂ hj₁ hj₂ rest₁ rest₂ hm his1 his2 heq
    have hok1 := hpok j₁ hj₁
    have hok2 := hpok j₂ hj₂
    rw [parseRecOk_some (List.getElem?_eq_getElem hj₁), his1] at hok1
    rw [parseRecOk_some (List.getElem?_eq_getElem hj₂), his2] at hok2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1 hok2
    obtain ⟨⟨hlt1, _⟩, hn1, hb1⟩ := hok1
    obtain ⟨⟨hlt2, _⟩, hn2, hb2⟩ := hok2
    have hgn1 : forms[parse[j₁].node]? = some forms[parse[j₁].node] := List.getElem?_eq_getElem hn1
    have hgn2 : forms[parse[j₂].node]? = some forms[parse[j₂].node] := List.getElem?_eq_getElem hn2
    rw [hgn1] at hb1; rw [hgn2] at hb2
    have hhead : parse[j₁].tok = flipTok parse[j₂].tok := by
      have h1 := parseSegTokens_eq_cons_of_lt hj₁ hlt1
      have h2 := parseSegTokens_eq_cons_of_lt hj₂ hlt2
      rw [h1, h2, List.map_cons, List.cons_append, List.cons_append] at heq
      exact (List.cons.inj heq).1
    have hatom : ∀ (t1 t2 : ℕ), parse[j₁].tok = t1 → parse[j₂].tok = t2 →
        t1 = flipTok t2 → t1 - 7 < 6 → t2 - 7 < 6 →
        (decide (j₁ + 1 < parse.length) &&
          match parse[j₁ + 1]? with
          | some p1 =>
            p1.isForm == 0 && decide (p1.endPos < parse.length) &&
            match parse[p1.endPos]? with
            | some p2 =>
              p2.isForm == 0 && parse[j₁].endPos == p2.endPos &&
              forms[parse[j₁].node].tag == t1 - 7 &&
              forms[parse[j₁].node].a1 == p1.node && forms[parse[j₁].node].a2 == p2.node
            | none => false
          | none => false) = true →
        (decide (j₂ + 1 < parse.length) &&
          match parse[j₂ + 1]? with
          | some p1 =>
            p1.isForm == 0 && decide (p1.endPos < parse.length) &&
            match parse[p1.endPos]? with
            | some p2 =>
              p2.isForm == 0 && parse[j₂].endPos == p2.endPos &&
              forms[parse[j₂].node].tag == t2 - 7 &&
              forms[parse[j₂].node].a1 == p1.node && forms[parse[j₂].node].a2 == p2.node
            | none => false
          | none => false) = true →
        (∀ a b : V,
          (match t1 - 7 with
           | 0 => True | 1 => False | 2 => a = b | 3 => a ≠ b | 4 => a < b | 5 => ¬ a < b
           | _ => False) ↔
          ¬ (match t2 - 7 with
             | 0 => True | 1 => False | 2 => a = b | 3 => a ≠ b | 4 => a < b | 5 => ¬ a < b
             | _ => False)) →
        parseSegTokens parse j₁ = (parseSegTokens parse j₂).map flipTok ∧ rest₁ = rest₂ ∧
        ∀ (e fv : ℕ → V),
          (evalFormDAG terms forms parse[j₁].node e fv ↔
            ¬ evalFormDAG terms forms parse[j₂].node e fv) := by
      intro t1 t2 ht1 ht2 hfl h1lt h2lt ha1 ha2 hiff
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha1 ha2
      obtain ⟨hj1', ha1'⟩ := ha1; obtain ⟨hj2', ha2'⟩ := ha2
      rw [List.getElem?_eq_getElem hj1'] at ha1'
      rw [List.getElem?_eq_getElem hj2'] at ha2'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha1' ha2'
      obtain ⟨⟨hp1f1, hp1lt1⟩, ha1''⟩ := ha1'
      obtain ⟨⟨hp1f2, hp1lt2⟩, ha2''⟩ := ha2'
      rw [List.getElem?_eq_getElem hp1lt1] at ha1''
      rw [List.getElem?_eq_getElem hp1lt2] at ha2''
      simp only [Bool.and_eq_true, beq_iff_eq] at ha1'' ha2''
      have hok1a := hpok (j₁ + 1) hj1'; rw [parseRecOk_some (List.getElem?_eq_getElem hj1')] at hok1a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1a
      have hok1b := hpok parse[j₁ + 1].endPos hp1lt1
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt1)] at hok1b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1b
      have hok2a := hpok (j₂ + 1) hj2'; rw [parseRecOk_some (List.getElem?_eq_getElem hj2')] at hok2a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2a
      have hok2b := hpok parse[j₂ + 1].endPos hp1lt2
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt2)] at hok2b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2b
      have hs1 := parseSegTokens_eq_cons_two hj₁ hj1' hp1lt1 hok1a.1.1 hok1b.1.1 ha1''.1.1.1.2
      have hs2 := parseSegTokens_eq_cons_two hj₂ hj2' hp1lt2 hok2a.1.1 hok2b.1.1 ha2''.1.1.1.2
      rw [hs1, hs2, List.map_cons, List.map_append, List.cons_append, List.cons_append,
        List.append_assoc, List.append_assoc] at heq
      have htail := (List.cons.inj heq).2
      have hflL := parseSegTokens_term_map_flipTok hpok _ hj2' le_rfl hp1f2
      have hflR := parseSegTokens_term_map_flipTok hpok _ hp1lt2 le_rfl ha2''.1.1.1.1
      rw [hflL, hflR] at htail
      obtain ⟨hsegL, hrestL, _, hevL⟩ :=
        parseSeg_term_prefix_eq (V := V) htok hpok _ hj1' hj2' le_rfl hp1f1 hp1f2 htail
      obtain ⟨hsegR, hrestR, _, hevR⟩ :=
        parseSeg_term_prefix_eq (V := V) htok hpok _ hp1lt1 hp1lt2 le_rfl
          ha1''.1.1.1.1 ha2''.1.1.1.1 hrestL
      refine ⟨by rw [hs1, hs2, List.map_cons, List.map_append, hflL, hflR, ht1, ht2, hfl, hsegL, hsegR],
        hrestR, fun e fv => ?_⟩
      rw [evalFormDAG_some (hgn1), evalFormDAG_some (hgn2)]
      rw [ha1''.1.1.2, ha2''.1.1.2, ha1''.1.2, ha1''.2, ha2''.1.2, ha2''.2, hevL e fv, hevR e fv]
      have hgoal := hiff (evalTermDAG terms e fv parse[j₂ + 1].node)
        (evalTermDAG terms e fv parse[parse[j₂ + 1].endPos].node)
      rcases h1 : t1 - 7 with _ | _ | _ | _ | _ | _ | _ <;>
        rcases h2 : t2 - 7 with _ | _ | _ | _ | _ | _ | _ <;>
        simp only [h1, h2] at hgoal ⊢ <;>
        try exact hgoal
      all_goals omega
    rcases htk2 : parse[j₂].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htk2] at hb2
    · cases hb2
    · cases hb2
    · cases hb2
    · cases hb2
    · cases hb2
    · cases hb2
    · cases hb2
    -- 7 ↔ 8 (`⊤ ↔ ⊥`)
    · rw [htk2] at hhead; simp only [flipTok] at hhead; rw [hhead] at hb1
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1 hb2
      have hs1 := parseSegTokens_eq_singleton hj₁ hb1.1
      have hs2 := parseSegTokens_eq_singleton hj₂ hb2.1
      rw [hs1, hs2, hhead, htk2] at heq
      simp only [List.map_cons, List.map_nil, flipTok, List.singleton_append, List.cons.injEq,
        true_and] at heq
      refine ⟨by rw [hs1, hs2, hhead, htk2]; rfl, heq, fun e fv => by
        rw [evalFormDAG_some (hgn1), evalFormDAG_some (hgn2), hb1.2, hb2.2]; simp⟩
    -- 8 ↔ 7 (`⊥ ↔ ⊤`)
    · rw [htk2] at hhead; simp only [flipTok] at hhead; rw [hhead] at hb1
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1 hb2
      have hs1 := parseSegTokens_eq_singleton hj₁ hb1.1
      have hs2 := parseSegTokens_eq_singleton hj₂ hb2.1
      rw [hs1, hs2, hhead, htk2] at heq
      simp only [List.map_cons, List.map_nil, flipTok, List.singleton_append, List.cons.injEq,
        true_and] at heq
      refine ⟨by rw [hs1, hs2, hhead, htk2]; rfl, heq, fun e fv => by
        rw [evalFormDAG_some (hgn1), evalFormDAG_some (hgn2), hb1.2, hb2.2]; simp⟩
    -- 9 ↔ 10 (`= ↔ ≠`), 10 ↔ 9, 11 ↔ 12 (`< ↔ ≮`), 12 ↔ 11
    · rw [htk2] at hhead; simp only [flipTok] at hhead; rw [hhead] at hb1
      exact hatom 10 9 hhead (by omega) rfl (by omega) (by omega) hb1
        (by simpa [Nat.zero_add, Nat.reduceAdd] using hb2) (fun _ _ => by simp [ne_eq])
    · rw [htk2] at hhead; simp only [flipTok] at hhead; rw [hhead] at hb1
      exact hatom 9 10 hhead (by omega) rfl (by omega) (by omega) hb1
        (by simpa [Nat.zero_add, Nat.reduceAdd] using hb2) (fun _ _ => by simp [ne_eq, Classical.not_not])
    · rw [htk2] at hhead; simp only [flipTok] at hhead; rw [hhead] at hb1
      exact hatom 12 11 hhead (by omega) rfl (by omega) (by omega) hb1
        (by simpa [Nat.zero_add, Nat.reduceAdd] using hb2) (fun _ _ => Iff.rfl)
    · rw [htk2] at hhead; simp only [flipTok] at hhead; rw [hhead] at hb1
      exact hatom 11 12 hhead (by omega) rfl (by omega) (by omega) hb1
        (by simpa [Nat.zero_add, Nat.reduceAdd] using hb2) (fun _ _ => Classical.not_not.symm)
    all_goals first
    | cases hb2
    | (
      -- Binary connective cases (13 ↔ 14: `⋏ ↔ ⋎`)
      rw [htk2] at hhead; simp only [flipTok] at hhead; simp only [hhead] at hb1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
      obtain ⟨hj1', hb1'⟩ := hb1; obtain ⟨hj2', hb2'⟩ := hb2
      rw [List.getElem?_eq_getElem hj1'] at hb1'
      rw [List.getElem?_eq_getElem hj2'] at hb2'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb1' hb2'
      obtain ⟨⟨hp1f1, hp1lt1⟩, hb1''⟩ := hb1'
      obtain ⟨⟨hp1f2, hp1lt2⟩, hb2''⟩ := hb2'
      rw [List.getElem?_eq_getElem hp1lt1] at hb1''
      rw [List.getElem?_eq_getElem hp1lt2] at hb2''
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1'' hb2''
      have hok1a := hpok (j₁ + 1) hj1'; rw [parseRecOk_some (List.getElem?_eq_getElem hj1')] at hok1a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1a
      have hok1b := hpok parse[j₁ + 1].endPos hp1lt1
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt1)] at hok1b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1b
      have hok2a := hpok (j₂ + 1) hj2'; rw [parseRecOk_some (List.getElem?_eq_getElem hj2')] at hok2a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2a
      have hok2b := hpok parse[j₂ + 1].endPos hp1lt2
      rw [parseRecOk_some (List.getElem?_eq_getElem hp1lt2)] at hok2b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2b
      have hs1 := parseSegTokens_eq_cons_two hj₁ hj1' hp1lt1 hok1a.1.1 hok1b.1.1 hb1''.1.1.1.2
      have hs2 := parseSegTokens_eq_cons_two hj₂ hj2' hp1lt2 hok2a.1.1 hok2b.1.1 hb2''.1.1.1.2
      rw [hs1, hs2, List.map_cons, List.map_append, List.cons_append, List.cons_append,
        List.append_assoc, List.append_assoc] at heq
      have htail := (List.cons.inj heq).2
      obtain ⟨hsegL, hrestL, hevL⟩ :=
        ih (parse[j₁ + 1].endPos - (j₁ + 1)) (by omega) hj1' hj2' le_rfl hp1f1 hp1f2 htail
      obtain ⟨hsegR, hrestR, hevR⟩ :=
        ih (parse[parse[j₁ + 1].endPos].endPos - parse[j₁ + 1].endPos) (by omega)
          hp1lt1 hp1lt2 le_rfl hb1''.1.1.1.1 hb2''.1.1.1.1 hrestL
      have hfn1 := hfok parse[j₁].node hn1
      simp only [formStructOk, hgn1, hb1''.1.1.2, Nat.reduceSub] at hfn1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfn1
      have hfn2 := hfok parse[j₂].node hn2
      simp only [formStructOk, hgn2, hb2''.1.1.2, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub] at hfn2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfn2
      refine ⟨by rw [hs1, hs2, List.map_cons, List.map_append, hhead, htk2, hsegL, hsegR]; rfl,
        hrestR, fun e fv => ?_⟩
      rw [evalFormDAG_some (hgn1), evalFormDAG_some (hgn2)]
      simp only [hb1''.1.1.2, hb2''.1.1.2, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub]
      simp only [hfn1.2.1.1, hfn1.2.1.2, hfn2.2.1.1, hfn2.2.1.2, ↓reduceDIte]
      simp only [hb1''.1.2, hb1''.2, hb2''.1.2, hb2''.2, hevL e fv, hevR e fv]
      tauto)
    | (
      -- Quantifier cases (15 ↔ 16: `∀ ↔ ∃`)
      rw [htk2] at hhead; simp only [flipTok] at hhead; simp only [hhead] at hb1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
      obtain ⟨hj1', hb1'⟩ := hb1; obtain ⟨hj2', hb2'⟩ := hb2
      rw [List.getElem?_eq_getElem hj1'] at hb1'
      rw [List.getElem?_eq_getElem hj2'] at hb2'
      simp only [Bool.and_eq_true, beq_iff_eq] at hb1' hb2'
      obtain ⟨⟨⟨hp1f1, he1⟩, ht1⟩, ha1⟩ := hb1'
      obtain ⟨⟨⟨hp1f2, he2⟩, ht2⟩, ha2⟩ := hb2'
      have hok1a := hpok (j₁ + 1) hj1'; rw [parseRecOk_some (List.getElem?_eq_getElem hj1')] at hok1a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1a
      have hok2a := hpok (j₂ + 1) hj2'; rw [parseRecOk_some (List.getElem?_eq_getElem hj2')] at hok2a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2a
      have hs1 := parseSegTokens_eq_cons_child hj₁ hj1' he1 hok1a.1.1
      have hs2 := parseSegTokens_eq_cons_child hj₂ hj2' he2 hok2a.1.1
      rw [hs1, hs2, List.map_cons, List.cons_append, List.cons_append] at heq
      have htail := (List.cons.inj heq).2
      obtain ⟨hsegC, hrestC, hevC⟩ :=
        ih (parse[j₁ + 1].endPos - (j₁ + 1)) (by omega) hj1' hj2' le_rfl hp1f1 hp1f2 htail
      have hfn1 := hfok parse[j₁].node hn1
      simp only [formStructOk, hgn1, ht1, Nat.reduceSub] at hfn1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfn1
      have hfn2 := hfok parse[j₂].node hn2
      simp only [formStructOk, hgn2, ht2, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub] at hfn2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfn2
      refine ⟨by rw [hs1, hs2, List.map_cons, hhead, htk2, hsegC]; rfl, hrestC, fun e fv => ?_⟩
      rw [evalFormDAG_some (hgn1), evalFormDAG_some (hgn2)]
      simp only [ht1, ht2, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub]
      simp only [hfn1.2.1.1, hfn2.2.1.1, ↓reduceDIte]; simp only [ha1, ha2]
      first
      | exact ⟨fun ⟨x, hx⟩ hall => (hevC _ fv).mp hx (hall x), fun hnot => by
          by_contra hnex; apply hnot; intro x; by_contra hnx
          exact hnex ⟨x, (hevC _ fv).mpr hnx⟩⟩
      | exact ⟨fun hall ⟨x, hx⟩ => (hevC _ fv).mp (hall x) hx, fun hnot x =>
          (hevC _ fv).mpr fun hx => hnot ⟨x, hx⟩⟩)

lemma parseSeg_dual_sound {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec} {parse : List ParseRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    (hpok : ∀ j < parse.length, parseRecOk terms forms parse j = true)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < parse.length) (hj₂ : j₂ < parse.length)
    (his1 : parse[j₁].isForm = 1) (his2 : parse[j₂].isForm = 1)
    (hdual : parseSegTokens parse j₁ = (parseSegTokens parse j₂).map flipTok)
    (e fv : ℕ → V) :
    evalFormDAG terms forms parse[j₁].node e fv ↔
      ¬ evalFormDAG terms forms parse[j₂].node e fv :=
  (parseSeg_dual_prefix_sound (V := V) htok hfok hpok (parse[j₁].endPos - j₁) hj₁ hj₂
    (rest₁ := []) (rest₂ := []) le_rfl his1 his2 (by simpa using hdual)).2.2 e fv

/-! #### Bridging `evalFormDAG` to `decodeForm` (Non-Dependent, Zero Casts!) -/

lemma decodeTerm_eval {V : Type*} [ORingStructure V] {terms : List TermRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true) :
    ∀ (i : ℕ) (hi : i < terms.length) (bv : ℕ) (_hbv : terms[i].minBv ≤ bv)
      (e : Fin bv → V) (eNat fv : ℕ → V),
      (∀ x : Fin bv, eNat x.val = e x) →
      (decodeTerm terms bv i).val e fv = evalTermDAG terms eNat fv i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi bv hbv e eNat fv he
    have hok := htok i hi
    have hgi : terms[i]? = some terms[i] := List.getElem?_eq_getElem hi
    simp only [termRecOk, hgi] at hok
    rw [decodeTerm_some (hgi), evalTermDAG_some (hgi)]
    rcases htag : terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok
    · simp [Semiterm.val_func]
    · simp [Semiterm.val_func]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have hlt : terms[i].a1 < bv := by omega
      simp [hlt, he ⟨terms[i].a1, hlt⟩]
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte]
      simp [Semiterm.val_func,
        ih terms[i].a1 hl (by omega) bv (by omega) e eNat fv he,
        ih terms[i].a2 hr (by omega) bv (by omega) e eNat fv he]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte]
      simp [Semiterm.val_func,
        ih terms[i].a1 hl (by omega) bv (by omega) e eNat fv he,
        ih terms[i].a2 hr (by omega) bv (by omega) e eNat fv he]
    · cases hok

private lemma termRec_pos_le_one {terms : List TermRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true) :
    ∀ i (hi : i < terms.length), terms[i].pos ≤ 1 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hok := htok i hi
    simp only [termRecOk, List.getElem?_eq_getElem hi] at hok
    rcases htag : terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; split_ifs at hok <;> omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have := ih terms[i].a1 hok.1.1 (by omega); omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have := ih terms[i].a1 hok.1.1 (by omega); omega
    · cases hok

lemma decodeTerm_isPosTerm {terms : List TermRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true) :
    ∀ (i : ℕ) (hi : i < terms.length) (bv : ℕ) (_hbv : terms[i].minBv ≤ bv + 1),
      isPosTerm (decodeTerm terms (bv + 1) i) = decide (terms[i].pos = 1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi bv hbv
    have hok := htok i hi
    have hgi : terms[i]? = some terms[i] := List.getElem?_eq_getElem hi
    simp only [termRecOk, hgi] at hok
    rw [decodeTerm_some (hgi)]
    rcases htag : terms[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.2, isPosTerm]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.2, isPosTerm]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have hlt : terms[i].a1 < bv + 1 := by omega
      simp only [hlt, ↓reduceDIte, isPosTerm]
      by_cases hz : terms[i].a1 = 0
      · simp [hz] at hok ⊢; omega
      · have hpos : 0 < terms[i].a1 := by omega
        have h1 : terms[i].pos = 1 := by simp [hz] at hok; exact hok.2
        simp [hpos, h1]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok; simp [hok.2, isPosTerm]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte, isPosTerm, Matrix.cons_val_zero, Matrix.cons_val_one,
        ih terms[i].a1 hl (by omega) bv (by omega),
        ih terms[i].a2 hr (by omega) bv (by omega), hbody.2]
      have hpl := termRec_pos_le_one htok terms[i].a1 (by omega)
      have hpr := termRec_pos_le_one htok terms[i].a2 (by omega)
      by_cases a : terms[terms[i].a1].pos = 1 <;> by_cases b : terms[terms[i].a2].pos = 1 <;>
        simp [a, b] <;> omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hok
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      simp only [hl, hr, ↓reduceDIte, isPosTerm, Matrix.cons_val_zero, Matrix.cons_val_one,
        ih terms[i].a1 hl (by omega) bv (by omega),
        ih terms[i].a2 hr (by omega) bv (by omega), hbody.2]
      have hpl := termRec_pos_le_one htok terms[i].a1 (by omega)
      have hpr := termRec_pos_le_one htok terms[i].a2 (by omega)
      by_cases a : terms[terms[i].a1].pos = 1 <;> by_cases b : terms[terms[i].a2].pos = 1 <;>
        simp [a, b] <;> omega
    · cases hok

private lemma isDelta0_all_nlt_or {ξ : Type*} {n : ℕ} (t u : Semiterm ℒₒᵣ ξ (n + 1))
    (ψ : ArithmeticSemiformula ξ (n + 1)) :
    isDelta0 (∀¹ ((Semiformula.nrel Language.ORing.Rel.lt ![t, u]) ⋎ ψ)) =
      match t with
      | #⟨0, _⟩ => isPosTerm u && isDelta0 ψ
      | _ => false := rfl

private lemma isDelta0_exs_lt_and {ξ : Type*} {n : ℕ} (t u : Semiterm ℒₒᵣ ξ (n + 1))
    (ψ : ArithmeticSemiformula ξ (n + 1)) :
    isDelta0 (∃¹ ((Semiformula.rel Language.ORing.Rel.lt ![t, u]) ⋏ ψ)) =
      match t with
      | #⟨0, _⟩ => isPosTerm u && isDelta0 ψ
      | _ => false := rfl

private lemma eval_decodeForm_cast {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec} {i m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (e : Fin m₂ → V) (eNat fv : ℕ → V) (he : ∀ x : Fin m₂, eNat x.val = e x)
    (h : ∀ (e : Fin m₁ → V) (eNat fv : ℕ → V), (∀ x : Fin m₁, eNat x.val = e x) →
      ((decodeForm terms forms i m₁).Eval e fv ↔ evalFormDAG terms forms i eNat fv)) :
    (decodeForm terms forms i m₂).Eval e fv ↔ evalFormDAG terms forms i eNat fv := by
  subst hm; exact h e eNat fv he

private lemma isDelta0_decodeForm_all {terms : List TermRec} {forms : List FormRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    {b bv : ℕ} (hb : b < forms.length) (hbv : forms[b].bv = bv + 1)
    (hrank_lt : ∀ m < b, (hm : m < forms.length) →
      bpRanks (decodeForm terms forms m forms[m].bv) = (forms[m].sr, forms[m].pr)) :
    isDelta0 (∀¹ (decodeForm terms forms b (bv + 1))) = isBallBody terms forms b := by
  have hgb : forms[b]? = some forms[b] := List.getElem?_eq_getElem hb
  have hfb_ok := hfok b hb
  simp only [formStructOk, hgb] at hfb_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfb_ok
  simp only [isBallBody, hgb]
  conv_lhs => rw [decodeForm_some (hgb)]
  rcases htb : forms[b].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [htb] at hfb_ok
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · split_ifs <;> simp [isDelta0]
  · -- Tag 7 (`or`): only possible bounded universal body
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfb_ok
    obtain ⟨⟨hl2, hr2⟩, hb2⟩ := hfb_ok.2
    have hgl2 : forms[forms[b].a1]? = some forms[forms[b].a1] := List.getElem?_eq_getElem (by omega)
    have hgr2 : forms[forms[b].a2]? = some forms[forms[b].a2] := List.getElem?_eq_getElem (by omega)
    simp only [hgl2, hgr2, Bool.and_eq_true, beq_iff_eq] at hb2
    simp only [hl2, hr2, ↓reduceDIte, hgl2, hgr2, beq_self_eq_true, Bool.true_and]
    conv_lhs => rw [decodeForm_some (hgl2)]
    rcases htl : forms[forms[b].a1].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · -- Tag 5 (`nlt`)
      have hfl_ok := hfok forms[b].a1 (by omega)
      simp only [formStructOk, hgl2, htl] at hfl_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl_ok
      obtain ⟨⟨⟨⟨ht1lt, ht2lt⟩, _⟩, _⟩, htmb⟩ := hfl_ok.2
      set t1Idx := forms[forms[b].a1].a1
      set t2Idx := forms[forms[b].a1].a2
      have hgt1 : terms[t1Idx]? = some terms[t1Idx] := List.getElem?_eq_getElem ht1lt
      have hgt2 : terms[t2Idx]? = some terms[t2Idx] := List.getElem?_eq_getElem ht2lt
      simp only [hgt1, hgt2, Bool.and_eq_true, decide_eq_true_eq] at htmb
      have hr_ranks := hrank_lt forms[b].a2 hr2 (by omega)
      have hr_bv : forms[forms[b].a2].bv = bv + 1 := by omega
      have hr_d0 : isDelta0 (decodeForm terms forms forms[b].a2 (bv + 1)) =
          (forms[forms[b].a2].sr == 0 && forms[forms[b].a2].pr == 0) := by
        rw [← hr_bv]
        cases h : isDelta0 (decodeForm terms forms forms[b].a2 forms[forms[b].a2].bv)
        · symm; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra hcon; push Not at hcon
          have : bpRanks (decodeForm terms forms forms[b].a2 forms[forms[b].a2].bv) = (0, 0) := by
            rw [hr_ranks, hcon.1, hcon.2]
          have := (bpRanks_zero_iff_isDelta0 _).mp this
          rw [h] at this; cases this
        · have h0 := (bpRanks_zero_iff_isDelta0 _).mpr h
          rw [hr_ranks] at h0
          obtain ⟨h1, h2⟩ := Prod.mk.inj h0
          simp [h1, h2]
      have ht2_pos := decodeTerm_isPosTerm htok t2Idx ht2lt bv (by omega)
      simp only [Nat.zero_add, Nat.reduceAdd]
      rw [isDelta0_all_nlt_or]
      simp only [hgt1, hgt2, ht2_pos, hr_d0, beq_self_eq_true, Bool.true_and]
      rw [decodeTerm_some (hgt1)]
      have ht1_ok := htok t1Idx ht1lt
      simp only [termRecOk, hgt1] at ht1_ok
      rcases htt : terms[t1Idx].tag with _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htt] at ht1_ok
      · simp
      · simp
      · simp only [Bool.and_eq_true, beq_iff_eq] at ht1_ok
        by_cases ha0 : terms[t1Idx].a1 = 0
        · simp only [ha0, Nat.zero_lt_succ, ↓reduceDIte, beq_self_eq_true, Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          tauto
        · obtain ⟨k, hk⟩ : ∃ k, terms[t1Idx].a1 = k + 1 := ⟨terms[t1Idx].a1 - 1, by omega⟩
          simp only [hk, Nat.add_lt_add_iff_right]
          split_ifs <;> simp
      · simp
      · split_ifs <;> simp
      · split_ifs <;> simp
      · simp
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · rfl

private lemma isDelta0_decodeForm_exs {terms : List TermRec} {forms : List FormRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true)
    {b bv : ℕ} (hb : b < forms.length) (hbv : forms[b].bv = bv + 1)
    (hrank_lt : ∀ m < b, (hm : m < forms.length) →
      bpRanks (decodeForm terms forms m forms[m].bv) = (forms[m].sr, forms[m].pr)) :
    isDelta0 (∃¹ (decodeForm terms forms b (bv + 1))) = isBexBody terms forms b := by
  have hgb : forms[b]? = some forms[b] := List.getElem?_eq_getElem hb
  have hfb_ok := hfok b hb
  simp only [formStructOk, hgb] at hfb_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfb_ok
  simp only [isBexBody, hgb]
  conv_lhs => rw [decodeForm_some (hgb)]
  rcases htb : forms[b].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [htb] at hfb_ok
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · -- Tag 6 (`and`): only possible bounded existential body
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfb_ok
    obtain ⟨⟨hl2, hr2⟩, hb2⟩ := hfb_ok.2
    have hgl2 : forms[forms[b].a1]? = some forms[forms[b].a1] := List.getElem?_eq_getElem (by omega)
    have hgr2 : forms[forms[b].a2]? = some forms[forms[b].a2] := List.getElem?_eq_getElem (by omega)
    simp only [hgl2, hgr2, Bool.and_eq_true, beq_iff_eq] at hb2
    simp only [hl2, hr2, ↓reduceDIte, hgl2, hgr2, beq_self_eq_true, Bool.true_and]
    conv_lhs => rw [decodeForm_some (hgl2)]
    rcases htl : forms[forms[b].a1].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · -- Tag 4 (`lt`)
      have hfl_ok := hfok forms[b].a1 (by omega)
      simp only [formStructOk, hgl2, htl] at hfl_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfl_ok
      obtain ⟨⟨⟨⟨ht1lt, ht2lt⟩, _⟩, _⟩, htmb⟩ := hfl_ok.2
      set t1Idx := forms[forms[b].a1].a1
      set t2Idx := forms[forms[b].a1].a2
      have hgt1 : terms[t1Idx]? = some terms[t1Idx] := List.getElem?_eq_getElem ht1lt
      have hgt2 : terms[t2Idx]? = some terms[t2Idx] := List.getElem?_eq_getElem ht2lt
      simp only [hgt1, hgt2, Bool.and_eq_true, decide_eq_true_eq] at htmb
      have hr_ranks := hrank_lt forms[b].a2 hr2 (by omega)
      have hr_bv : forms[forms[b].a2].bv = bv + 1 := by omega
      have hr_d0 : isDelta0 (decodeForm terms forms forms[b].a2 (bv + 1)) =
          (forms[forms[b].a2].sr == 0 && forms[forms[b].a2].pr == 0) := by
        rw [← hr_bv]
        cases h : isDelta0 (decodeForm terms forms forms[b].a2 forms[forms[b].a2].bv)
        · symm; simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra hcon; push Not at hcon
          have : bpRanks (decodeForm terms forms forms[b].a2 forms[forms[b].a2].bv) = (0, 0) := by
            rw [hr_ranks, hcon.1, hcon.2]
          have := (bpRanks_zero_iff_isDelta0 _).mp this
          rw [h] at this; cases this
        · have h0 := (bpRanks_zero_iff_isDelta0 _).mpr h
          rw [hr_ranks] at h0
          obtain ⟨h1, h2⟩ := Prod.mk.inj h0
          simp [h1, h2]
      have ht2_pos := decodeTerm_isPosTerm htok t2Idx ht2lt bv (by omega)
      simp only [Nat.zero_add, Nat.reduceAdd]
      rw [isDelta0_exs_lt_and]
      simp only [hgt1, hgt2, ht2_pos, hr_d0, beq_self_eq_true, Bool.true_and]
      rw [decodeTerm_some (hgt1)]
      have ht1_ok := htok t1Idx ht1lt
      simp only [termRecOk, hgt1] at ht1_ok
      rcases htt : terms[t1Idx].tag with _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htt] at ht1_ok
      · simp
      · simp
      · simp only [Bool.and_eq_true, beq_iff_eq] at ht1_ok
        by_cases ha0 : terms[t1Idx].a1 = 0
        · simp only [ha0, Nat.zero_lt_succ, ↓reduceDIte, beq_self_eq_true, Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          tauto
        · obtain ⟨k, hk⟩ : ∃ k, terms[t1Idx].a1 = k + 1 := ⟨terms[t1Idx].a1 - 1, by omega⟩
          simp only [hk, Nat.add_lt_add_iff_right]
          split_ifs <;> simp
      · simp
      · split_ifs <;> simp
      · split_ifs <;> simp
      · simp
    · rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · rfl

lemma decodeForm_eval_and_ranks {V : Type*} [ORingStructure V] {terms : List TermRec}
    {forms : List FormRec}
    (htok : ∀ i < terms.length, termRecOk terms i = true)
    (hfok : ∀ i < forms.length, formStructOk terms forms i = true) :
    ∀ (i : ℕ) (hi : i < forms.length),
      bpRanks (decodeForm terms forms i forms[i].bv) = (forms[i].sr, forms[i].pr) ∧
      ∀ (e : Fin forms[i].bv → V) (eNat fv : ℕ → V),
        (∀ x : Fin forms[i].bv, eNat x.val = e x) →
        ((decodeForm terms forms i forms[i].bv).Eval e fv ↔ evalFormDAG terms forms i eNat fv) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hok := hfok i hi
    have hgi : forms[i]? = some forms[i] := List.getElem?_eq_getElem hi
    simp only [formStructOk, hgi] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hrest := hok.2
    rcases htag : forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htag] at hrest
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      refine ⟨by rw [decodeForm_some (hgi), htag]; simp [bpRanks, hrest.1.2, hrest.2],
        fun _ _ _ _ => by rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]; simp⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      refine ⟨by rw [decodeForm_some (hgi), htag]; simp [bpRanks, hrest.1.2, hrest.2],
        fun _ _ _ _ => by rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]; simp⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, hsr⟩, hpr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      refine ⟨by rw [decodeForm_some (hgi), htag]; simp [bpRanks, hsr, hpr], fun e eNat fv he => ?_⟩
      rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
      simp [Semiformula.eval_rel,
        decodeTerm_eval htok forms[i].a1 hl forms[i].bv hbody.1 e eNat fv he,
        decodeTerm_eval htok forms[i].a2 hr forms[i].bv hbody.2 e eNat fv he]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, hsr⟩, hpr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      refine ⟨by rw [decodeForm_some (hgi), htag]; simp [bpRanks, hsr, hpr], fun e eNat fv he => ?_⟩
      rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
      simp [Semiformula.eval_nrel,
        decodeTerm_eval htok forms[i].a1 hl forms[i].bv hbody.1 e eNat fv he,
        decodeTerm_eval htok forms[i].a2 hr forms[i].bv hbody.2 e eNat fv he]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, hsr⟩, hpr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      refine ⟨by rw [decodeForm_some (hgi), htag]; simp [bpRanks, hsr, hpr], fun e eNat fv he => ?_⟩
      rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
      simp [Semiformula.eval_rel,
        decodeTerm_eval htok forms[i].a1 hl forms[i].bv hbody.1 e eNat fv he,
        decodeTerm_eval htok forms[i].a2 hr forms[i].bv hbody.2 e eNat fv he]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨hl, hr⟩, hsr⟩, hpr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      refine ⟨by rw [decodeForm_some (hgi), htag]; simp [bpRanks, hsr, hpr], fun e eNat fv he => ?_⟩
      rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
      simp [Semiformula.eval_nrel,
        decodeTerm_eval htok forms[i].a1 hl forms[i].bv hbody.1 e eNat fv he,
        decodeTerm_eval htok forms[i].a2 hr forms[i].bv hbody.2 e eNat fv he]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨⟨⟨hb1, hb2⟩, hsr⟩, hpr⟩ := hbody
      have ihl := ih forms[i].a1 hl (by omega)
      have ihr := ih forms[i].a2 hr (by omega)
      constructor
      · rw [decodeForm_some (hgi), htag]
        simp only [hl, hr, ↓reduceDIte, bpRanks, hsr, hpr]
        have h1 : bpRanks (decodeForm terms forms forms[i].a1 forms[i].bv) =
            (forms[forms[i].a1].sr, forms[forms[i].a1].pr) := by rw [← hb1]; exact ihl.1
        have h2 : bpRanks (decodeForm terms forms forms[i].a2 forms[i].bv) =
            (forms[forms[i].a2].sr, forms[forms[i].a2].pr) := by rw [← hb2]; exact ihr.1
        rw [h1, h2]
      · intro e eNat fv he
        rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
        simp only [hl, hr, ↓reduceDIte]
        have hl_ev := eval_decodeForm_cast hb1 e eNat fv he ihl.2
        have hr_ev := eval_decodeForm_cast hb2 e eNat fv he ihr.2
        simpa using and_congr hl_ev hr_ev
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨hl, hr⟩, hbody⟩ := hrest
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨⟨⟨hb1, hb2⟩, hsr⟩, hpr⟩ := hbody
      have ihl := ih forms[i].a1 hl (by omega)
      have ihr := ih forms[i].a2 hr (by omega)
      constructor
      · rw [decodeForm_some (hgi), htag]
        simp only [hl, hr, ↓reduceDIte, bpRanks, hsr, hpr]
        have h1 : bpRanks (decodeForm terms forms forms[i].a1 forms[i].bv) =
            (forms[forms[i].a1].sr, forms[forms[i].a1].pr) := by rw [← hb1]; exact ihl.1
        have h2 : bpRanks (decodeForm terms forms forms[i].a2 forms[i].bv) =
            (forms[forms[i].a2].sr, forms[forms[i].a2].pr) := by rw [← hb2]; exact ihr.1
        rw [h1, h2]
      · intro e eNat fv he
        rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
        simp only [hl, hr, ↓reduceDIte]
        have hl_ev := eval_decodeForm_cast hb1 e eNat fv he ihl.2
        have hr_ev := eval_decodeForm_cast hb2 e eNat fv he ihr.2
        simpa using or_congr hl_ev hr_ev
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨hl, _⟩, hbody⟩ := hrest
      have hgb : forms[forms[i].a1]? = some forms[forms[i].a1] := List.getElem?_eq_getElem (by omega)
      rw [hgb] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨hb1, hrank⟩ := hbody
      have ihl := ih forms[i].a1 hl (by omega)
      have hisball := isDelta0_decodeForm_all htok hfok (by omega) hb1
        (fun m hm hml => (ih m (by omega) hml).1)
      constructor
      · rw [decodeForm_some (hgi), htag]
        simp only [hl, ↓reduceDIte, bpRanks, hisball]
        split_ifs at hrank ⊢
        · simp only [Bool.and_eq_true, beq_iff_eq] at hrank
          exact Prod.ext hrank.1.symm hrank.2.symm
        · simp only [Bool.and_eq_true, beq_iff_eq] at hrank
          rw [← hb1, ihl.1]; exact Prod.ext hrank.2.symm hrank.1.symm
      · intro e eNat fv he
        rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
        simp only [hl, ↓reduceDIte, Semiformula.eval_all]
        refine forall_congr' fun x => eval_decodeForm_cast hb1 (x :> e) (pushEnv x eNat) fv
          (fun idx => by
            cases idx using Fin.cases with
            | zero => rfl
            | succ idx => simpa [pushEnv] using he idx) ihl.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
      obtain ⟨⟨hl, _⟩, hbody⟩ := hrest
      have hgb : forms[forms[i].a1]? = some forms[forms[i].a1] := List.getElem?_eq_getElem (by omega)
      rw [hgb] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨hb1, hrank⟩ := hbody
      have ihl := ih forms[i].a1 hl (by omega)
      have hisbex := isDelta0_decodeForm_exs htok hfok (by omega) hb1
        (fun m hm hml => (ih m (by omega) hml).1)
      constructor
      · rw [decodeForm_some (hgi), htag]
        simp only [hl, ↓reduceDIte, bpRanks, hisbex]
        split_ifs at hrank ⊢
        · simp only [Bool.and_eq_true, beq_iff_eq] at hrank
          exact Prod.ext hrank.1.symm hrank.2.symm
        · simp only [Bool.and_eq_true, beq_iff_eq] at hrank
          rw [← hb1, ihl.1]; exact Prod.ext hrank.1.symm hrank.2.symm
      · intro e eNat fv he
        rw [decodeForm_some (hgi), evalFormDAG_some (hgi), htag]
        simp only [hl, ↓reduceDIte, Semiformula.eval_ex]
        refine exists_congr fun x => eval_decodeForm_cast hb1 (x :> e) (pushEnv x eNat) fv
          (fun idx => by
            cases idx using Fin.cases with
            | zero => rfl
            | succ idx => simpa [pushEnv] using he idx) ihl.2
    · cases hrest

/-- Unified model-theoretic soundness of `checkDAGCore`. -/
lemma checkDAGCore_models {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {restrict : Bool}
    (hind : ∀ (φ : ArithmeticSemiformula ℕ 1),
      (restrict = true → sigRank φ ≤ 1) →
      ∀ (fv : ℕ → V),
        φ.Eval ![0] fv → (∀ x : V, φ.Eval ![x] fv → φ.Eval ![x + 1] fv) →
          ∀ x : V, φ.Eval ![x] fv)
    {P : PADAGProof} {σ : ArithmeticSentence}
    (hok : checkDAGCore restrict P σ = true) :
    V↓[ℒₒᵣ] ⊧ σ := by
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsteps_pos, hconcl⟩, htok⟩, hfok⟩, hnok⟩, _⟩, hrok⟩, hpok⟩, hsok⟩, hlast⟩ := hok
  have hsteps_sound : ∀ i (hi : i < P.steps.length) (eNat fv : ℕ → V),
      evalFormDAG P.terms P.forms P.steps[i].form eNat fv := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi eNat fv
      have hsi := hsok i hi
      simp only [stepRecOk, List.getElem?_eq_getElem hi] at hsi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsi
      obtain ⟨hform_lt, hbody⟩ := hsi
      have hgf : P.forms[P.steps[i].form]? = some P.forms[P.steps[i].form] :=
        List.getElem?_eq_getElem hform_lt
      simp only [hgf] at hbody
      simp only [Bool.and_eq_true, beq_iff_eq] at hbody
      obtain ⟨⟨hbv0, _⟩, hr⟩ := hbody
      rcases hrule : P.steps[i].rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [hrule] at hr
      · simp only [Bool.and_eq_true, beq_iff_eq] at hr
        rw [evalFormDAG_some (hgf), hr.2]; trivial
      · simp only [Bool.and_eq_true, beq_iff_eq] at hr
        cases hu1 : unwrapImp P.forms P.steps[i].form with
        | none => simp only [hu1] at hr; simp at hr
        | some pr =>
          rcases pr with ⟨p, rhs⟩; simp only [hu1] at hr
          have ⟨_, hrhs_lt, hev1⟩ := evalFormDAG_unwrapImp hfok hnok hform_lt hu1 eNat fv
          cases hu2 : unwrapImp P.forms rhs with
          | none => simp only [hu2] at hr; simp at hr
          | some qp =>
            rcases qp with ⟨q, p'⟩; simp only [hu2] at hr; simp only [beq_iff_eq] at hr
            have ⟨_, _, hev2⟩ := evalFormDAG_unwrapImp hfok hnok hrhs_lt hu2 eNat fv
            rw [hev1, hev2, hr.2]; intro hp _; exact hp
      · simp only [Bool.and_eq_true, beq_iff_eq] at hr
        cases hu1 : unwrapImp P.forms P.steps[i].form with
        | none => simp only [hu1] at hr; simp at hr
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; simp only [hu1] at hr
          have ⟨hlhs_lt, hrhs_lt, hev1⟩ := evalFormDAG_unwrapImp hfok hnok hform_lt hu1 eNat fv
          cases hul : unwrapImp P.forms lhs with
          | none => simp only [hul] at hr; simp at hr
          | some pqr =>
            cases hur : unwrapImp P.forms rhs with
            | none => simp only [hul, hur] at hr; simp at hr
            | some pqpr =>
              rcases pqr with ⟨p1, qr⟩; rcases pqpr with ⟨pq, pr⟩; simp only [hul, hur] at hr
              have ⟨_, hqr_lt, hevl⟩ := evalFormDAG_unwrapImp hfok hnok hlhs_lt hul eNat fv
              have ⟨hpq_lt, hpr_lt, hevr⟩ := evalFormDAG_unwrapImp hfok hnok hrhs_lt hur eNat fv
              cases huqr : unwrapImp P.forms qr with
              | none => simp only [huqr] at hr; simp at hr
              | some qr' =>
                cases hupq : unwrapImp P.forms pq with
                | none => simp only [huqr, hupq] at hr; simp at hr
                | some pq' =>
                  cases hupr : unwrapImp P.forms pr with
                  | none => simp only [huqr, hupq, hupr] at hr; simp at hr
                  | some pr' =>
                    rcases qr' with ⟨q1, r1'⟩; rcases pq' with ⟨p2, q2⟩; rcases pr' with ⟨p3, r2'⟩
                    simp only [huqr, hupq, hupr] at hr
                    simp only [Bool.and_eq_true, beq_iff_eq] at hr
                    have ⟨_, _, hevqr⟩ := evalFormDAG_unwrapImp hfok hnok hqr_lt huqr eNat fv
                    have ⟨_, _, hevpq⟩ := evalFormDAG_unwrapImp hfok hnok hpq_lt hupq eNat fv
                    have ⟨_, _, hevpr⟩ := evalFormDAG_unwrapImp hfok hnok hpr_lt hupr eNat fv
                    obtain ⟨_, ⟨⟨⟨ep2, ep3⟩, eq2⟩, er2⟩⟩ := hr
                    rw [hev1, hevl, hevr, hevqr, hevpq, hevpr, ← ep2, ← ep3, ← eq2, ← er2]
                    exact fun f g hp => f hp (g hp)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hr
        cases hu1 : unwrapImp P.forms P.steps[i].form with
        | none => simp only [hu1] at hr; simp at hr
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; simp only [hu1] at hr
          have ⟨hlhs_lt, hrhs_lt, hev1⟩ := evalFormDAG_unwrapImp hfok hnok hform_lt hu1 eNat fv
          cases hul : unwrapImp P.forms lhs with
          | none => simp only [hul] at hr; simp at hr
          | some npnq =>
            cases hur : unwrapImp P.forms rhs with
            | none => simp only [hul, hur] at hr; simp at hr
            | some qp =>
              rcases npnq with ⟨np, nq⟩; rcases qp with ⟨q, p⟩; simp only [hul, hur] at hr
              have ⟨_, _, hevl⟩ := evalFormDAG_unwrapImp hfok hnok hlhs_lt hul eNat fv
              have ⟨hq_lt, hp_lt, hevr⟩ := evalFormDAG_unwrapImp hfok hnok hrhs_lt hur eNat fv
              simp only [List.getElem?_eq_getElem hp_lt, List.getElem?_eq_getElem hq_lt] at hr
              simp only [Bool.and_eq_true, beq_iff_eq] at hr
              have hnp := evalFormDAG_neg hfok hnok p hp_lt eNat fv
              have hnq := evalFormDAG_neg hfok hnok q hq_lt eNat fv
              rw [hev1, hevl, hevr, hr.2.1, hr.2.2, hnp, hnq]
              tauto
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        obtain ⟨⟨_, hrw_lt⟩, hbody4⟩ := hr
        cases hu1 : unwrapImp P.forms P.steps[i].form with
        | none => simp only [hu1] at hbody4; cases hbody4
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩
          simp only [hu1, List.getElem?_eq_getElem hrw_lt] at hbody4
          have ⟨hlhs_lt, _, hev1⟩ := evalFormDAG_unwrapImp hfok hnok hform_lt hu1 eNat fv
          have hglhs : P.forms[lhs]? = some P.forms[lhs] := List.getElem?_eq_getElem hlhs_lt
          simp only [hglhs] at hbody4
          simp only [Bool.and_eq_true, beq_iff_eq] at hbody4
          obtain ⟨⟨⟨⟨⟨ht8, his1⟩, hk0⟩, hd0⟩, hsrc⟩, hdst⟩ := hbody4
          have hfls := hfok lhs hlhs_lt
          simp only [formStructOk, hglhs, ht8] at hfls
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfls
          have hrws := (rwRecOk_sound htok hfok hrok P.steps[i].a1 hrw_lt eNat fv).2 his1 |>.1 hk0
          rw [hev1, ← hdst, hrws, hsrc, hd0, evalFormDAG_some (hglhs), ht8]
          simp only [hfls.2.1.1, ↓reduceDIte]
          intro hall
          have hspec := hall (evalTermDAG P.terms eNat fv P.rws[P.steps[i].a1].tIdx)
          have henv : insertAtEnv 0 (evalTermDAG P.terms eNat fv P.rws[P.steps[i].a1].tIdx) eNat =
              fun k => if k = 0 then evalTermDAG P.terms eNat fv P.rws[P.steps[i].a1].tIdx else eNat (k - 1) := by
            funext k; cases k <;> simp [insertAtEnv]
          rwa [henv]
      · simp only [Bool.and_eq_true, beq_iff_eq] at hr
        cases hu1 : unwrapImp P.forms P.steps[i].form with
        | none => simp only [hu1] at hr; simp at hr
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩; simp only [hu1] at hr
          have ⟨hlhs_lt, hrhs_lt, hev1⟩ := evalFormDAG_unwrapImp hfok hnok hform_lt hu1 eNat fv
          have hglhs : P.forms[lhs]? = some P.forms[lhs] := List.getElem?_eq_getElem hlhs_lt
          simp only [hglhs] at hr
          cases hur : unwrapImp P.forms rhs with
          | none => simp only [hur] at hr; simp at hr
          | some apaq =>
            rcases apaq with ⟨ap, aq⟩; simp only [hur] at hr
            have ⟨hap_lt, haq_lt, hevr⟩ := evalFormDAG_unwrapImp hfok hnok hrhs_lt hur eNat fv
            simp only [Bool.and_eq_true, beq_iff_eq] at hr
            obtain ⟨_, ht8l, hinner⟩ := hr
            have hfls := hfok lhs hlhs_lt
            simp only [formStructOk, hglhs, ht8l] at hfls
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfls
            cases hub : unwrapImp P.forms P.forms[lhs].a1 with
            | none => simp only [hub] at hinner; cases hinner
            | some pq1 =>
              rcases pq1 with ⟨p1, q1⟩
              have hgap : P.forms[ap]? = some P.forms[ap] := List.getElem?_eq_getElem hap_lt
              have hgaq : P.forms[aq]? = some P.forms[aq] := List.getElem?_eq_getElem haq_lt
              simp only [hub, hgap, hgaq] at hinner
              simp only [Bool.and_eq_true, beq_iff_eq] at hinner
              obtain ⟨⟨⟨ht8p, ht8q⟩, ep⟩, eq⟩ := hinner
              have hfap := hfok ap hap_lt
              have hfaq := hfok aq haq_lt
              simp only [formStructOk, hgap, ht8p] at hfap
              simp only [formStructOk, hgaq, ht8q] at hfaq
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hfap hfaq
              rw [hev1, hevr, evalFormDAG_some (hglhs), ht8l, evalFormDAG_some (hgap), ht8p,
                evalFormDAG_some (hgaq), ht8q]
              simp only [hfls.2.1.1, hfap.2.1.1, hfaq.2.1.1, ↓reduceDIte]
              simp only [ep, eq]
              intro hall1 hall2 x
              have ⟨_, _, hevb⟩ := evalFormDAG_unwrapImp hfok hnok (by omega) hub
                (fun k => if k = 0 then x else eNat (k - 1)) fv
              exact hevb.mp (hall1 x) (hall2 x)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
        obtain ⟨⟨_, hrw_lt⟩, hbody6⟩ := hr
        cases hu1 : unwrapImp P.forms P.steps[i].form with
        | none => simp only [hu1] at hbody6; cases hbody6
        | some lr =>
          rcases lr with ⟨lhs, rhs⟩
          simp only [hu1, List.getElem?_eq_getElem hrw_lt] at hbody6
          have ⟨hlhs_lt, hrhs_lt, hev1⟩ := evalFormDAG_unwrapImp hfok hnok hform_lt hu1 eNat fv
          have hgrhs : P.forms[rhs]? = some P.forms[rhs] := List.getElem?_eq_getElem hrhs_lt
          simp only [hgrhs] at hbody6
          simp only [Bool.and_eq_true, beq_iff_eq] at hbody6
          obtain ⟨⟨⟨⟨⟨ht8, his1⟩, hk3⟩, hd0⟩, hsrc⟩, hdst⟩ := hbody6
          have hfrs := hfok rhs hrhs_lt
          simp only [formStructOk, hgrhs, ht8] at hfrs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfrs
          have hrws_ok := hrok P.steps[i].a1 hrw_lt
          simp only [rwRecOk, List.getElem?_eq_getElem hrw_lt, his1, hk3, hd0] at hrws_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrws_ok
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hrws_ok
          simp only [Bool.and_eq_true, beq_iff_eq] at hrws_ok
          have hbv_lhs : P.forms[lhs].bv = 0 := by
            have := hrws_ok.2.2.1.1.1
            simpa [hsrc] using this
          rw [hev1, evalFormDAG_some (hgrhs), ht8]
          simp only [hfrs.2.1.1, ↓reduceDIte]
          intro hlhs x
          have hrew := (rwRecOk_sound htok hfok hrok P.steps[i].a1 hrw_lt
            (fun k => if k = 0 then x else eNat (k - 1)) fv).2 his1 |>.2.2.2 hk3
          rw [← hdst, hrew, hsrc]
          exact (evalFormDAG_env_congr htok hfok lhs hlhs_lt (fun k hk => by omega)).mp hlhs
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨hax_lt, hp_lt⟩, hbody7⟩ := hr
        simp only [List.getElem?_eq_getElem hax_lt, List.getElem?_eq_getElem hp_lt] at hbody7
        simp only [Bool.and_eq_true, beq_iff_eq] at hbody7
        obtain ⟨⟨hp1, hnode⟩, hseg⟩ := hbody7
        have hmod : V↓[ℒₒᵣ] ⊧ paMinusAxioms[P.steps[i].a1] :=
          Semantics.modelsSet_iff.mp (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻)
            ((mem_paMinusAxioms_iff _).mp (List.getElem_mem hax_lt))
        rw [← hnode]
        exact (parseSeg_sentence_sound htok hfok hpok hp_lt hp1 hseg eNat fv).mpr hmod
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨hrw0_lt, hrwS_lt⟩, hbody8⟩ := hr
        cases hu1 : unwrapImp P.forms P.steps[i].form with
        | none => simp only [hu1] at hbody8; cases hbody8
        | some p0r =>
          rcases p0r with ⟨phi0, rhs⟩
          simp only [hu1, List.getElem?_eq_getElem hrw0_lt, List.getElem?_eq_getElem hrwS_lt] at hbody8
          have ⟨hphi0_lt, hrhs_lt, hev1⟩ := evalFormDAG_unwrapImp hfok hnok hform_lt hu1 eNat fv
          cases hu2 : unwrapImp P.forms rhs with
          | none => simp only [hu2] at hbody8; cases hbody8
          | some sc =>
            rcases sc with ⟨stepAll, conclAll⟩; simp only [hu2] at hbody8
            have ⟨hsa_lt, hca_lt, hev2⟩ := evalFormDAG_unwrapImp hfok hnok hrhs_lt hu2 eNat fv
            have hgsa : P.forms[stepAll]? = some P.forms[stepAll] := List.getElem?_eq_getElem hsa_lt
            have hgca : P.forms[conclAll]? = some P.forms[conclAll] := List.getElem?_eq_getElem hca_lt
            simp only [hgsa, hgca] at hbody8
            simp only [Bool.and_eq_true, beq_iff_eq] at hbody8
            obtain ⟨⟨ht8s, ht8c⟩, hbody8b⟩ := hbody8
            have hfsa := hfok stepAll hsa_lt
            have hfca := hfok conclAll hca_lt
            simp only [formStructOk, hgsa, ht8s] at hfsa
            simp only [formStructOk, hgca, ht8c] at hfca
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfsa hfca
            cases hu3 : unwrapImp P.forms P.forms[stepAll].a1 with
            | none => simp only [hu3] at hbody8b; cases hbody8b
            | some p1s =>
              rcases p1s with ⟨phi1, phiS⟩
              cases htz : P.terms[P.rws[P.steps[i].a1].tIdx]? with
              | none => simp only [hu3, htz] at hbody8b; cases hbody8b
              | some tz =>
                have hphi1_lt : P.forms[conclAll].a1 < P.forms.length := by omega
                have hgp1 : P.forms[P.forms[conclAll].a1]? = some P.forms[P.forms[conclAll].a1] :=
                  List.getElem?_eq_getElem hphi1_lt
                simp only [hu3, htz, hgp1] at hbody8b
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
                  decide_eq_true_eq] at hbody8b
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ephi, h0f⟩, h0k⟩, htz0⟩, h0d⟩, h0s⟩, h0dst⟩, hSf⟩, hSk⟩, hSd⟩,
                  hSs⟩, hSdst⟩, hsr_ok⟩ := hbody8b
                rw [hev1, hev2, evalFormDAG_some (hgsa), ht8s, evalFormDAG_some (hgca), ht8c]
                simp only [hfsa.2.1.1, hfca.2.1.1, ↓reduceDIte]
                intro hbase hstep
                -- Verify `P.forms[P.forms[conclAll].a1].bv = 1` from `hrw0`
                have hbv_phi1 : P.forms[P.forms[conclAll].a1].bv = 1 := by
                  have hrw0_ok := hrok P.steps[i].a1 hrw0_lt
                  simp only [rwRecOk, List.getElem?_eq_getElem hrw0_lt, h0f, h0k, h0d] at hrw0_ok
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrw0_ok
                  have hsrc0 : P.rws[P.steps[i].a1].src < P.forms.length := hrw0_ok.2.1.1
                  have hdst0 : P.rws[P.steps[i].a1].dst < P.forms.length := hrw0_ok.2.1.2
                  simp only [List.getElem?_eq_getElem hsrc0, List.getElem?_eq_getElem hdst0,
                    Bool.and_eq_true, beq_iff_eq] at hrw0_ok
                  have hbv1 := hrw0_ok.2.2.1.1.1
                  simpa [h0s, ephi] using hbv1
                let φdec : ArithmeticSemiformula ℕ 1 :=
                  decodeForm P.terms P.forms P.forms[conclAll].a1 1
                have ⟨hranks_dec, heval_dec⟩ :=
                  decodeForm_eval_and_ranks (V := V) htok hfok P.forms[conclAll].a1 hphi1_lt
                have hphi_iff : ∀ x : V, φdec.Eval ![x] fv ↔
                    evalFormDAG P.terms P.forms P.forms[conclAll].a1
                      (fun k => if k = 0 then x else eNat (k - 1)) fv := fun x => by
                  have h1 : ∀ (m : ℕ) (hm : m = 1) (e : Fin m → V),
                      (∀ idx : Fin m, (fun k => if k = 0 then x else eNat (k - 1)) idx.val = e idx) →
                      ((decodeForm P.terms P.forms P.forms[conclAll].a1 m).Eval e fv ↔
                        evalFormDAG P.terms P.forms P.forms[conclAll].a1
                          (fun k => if k = 0 then x else eNat (k - 1)) fv) := by
                    intro m hm e he
                    subst hm
                    have := heval_dec
                    rw [hbv_phi1] at this
                    exact this e (fun k => if k = 0 then x else eNat (k - 1)) fv he
                  exact h1 1 rfl ![x] (fun idx => by fin_cases idx; rfl)
                have hsr_dec : restrict = true → sigRank φdec ≤ 1 := by
                  intro hres
                  have hr1 : bpRanks φdec =
                      (P.forms[P.forms[conclAll].a1].sr, P.forms[P.forms[conclAll].a1].pr) := by
                    dsimp only [φdec]; rw [← hbv_phi1]; exact hranks_dec
                  simp only [sigRank, hr1]
                  rcases hsr_ok with hfalse | hle
                  · rw [hres] at hfalse; cases hfalse
                  · exact hle
                have hbase_dec : φdec.Eval ![0] fv := by
                  rw [hphi_iff 0]
                  have hr0 := (rwRecOk_sound htok hfok hrok P.steps[i].a1 hrw0_lt eNat fv).2 h0f |>.1 h0k
                  rw [← h0dst] at hbase
                  have hbase' := hr0.mp hbase
                  rw [h0s, ephi, h0d] at hbase'
                  have htz_val : evalTermDAG P.terms eNat fv P.rws[P.steps[i].a1].tIdx = 0 := by
                    rw [evalTermDAG_some (htz), htz0]; rfl
                  rw [htz_val] at hbase'
                  have henv : insertAtEnv 0 (0 : V) eNat =
                      fun k => if k = 0 then 0 else eNat (k - 1) := by
                    funext k; cases k <;> simp [insertAtEnv]
                  rwa [← henv]
                have hstep_dec : ∀ x : V, φdec.Eval ![x] fv → φdec.Eval ![x + 1] fv := by
                  intro x hx
                  rw [hphi_iff x] at hx; rw [hphi_iff (x + 1)]
                  have hst := hstep x
                  have ⟨_, _, hevu3⟩ := evalFormDAG_unwrapImp hfok hnok (by omega) hu3
                    (fun k => if k = 0 then x else eNat (k - 1)) fv
                  rw [ephi] at hevu3
                  have hxS := hevu3.mp hst hx
                  have hrS := (rwRecOk_sound htok hfok hrok P.steps[i].a2 hrwS_lt
                    (fun k => if k = 0 then x else eNat (k - 1)) fv).2 hSf |>.2.1 hSk
                  rw [← hSdst] at hxS
                  have hxS' := hrS.mp hxS
                  rw [hSs, ephi, hSd] at hxS'
                  have henv : succAtEnv 0 (fun k => if k = 0 then x else eNat (k - 1)) =
                      fun k => if k = 0 then x + 1 else eNat (k - 1) := by
                    funext k; cases k <;> simp [succAtEnv]
                  rwa [← henv]
                intro x
                exact (hphi_iff x).mp (hind φdec hsr_dec fv hbase_dec hstep_dec x)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨ha1_lt, ha2_lt⟩, hbody9⟩ := hr
        have ha1' : P.steps[i].a1 < P.steps.length := lt_trans ha1_lt hi
        have ha2' : P.steps[i].a2 < P.steps.length := lt_trans ha2_lt hi
        simp only [List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem ha2'] at hbody9
        cases hu : unwrapImp P.forms P.steps[P.steps[i].a1].form with
        | none => simp only [hu] at hbody9; cases hbody9
        | some pq =>
          rcases pq with ⟨p, q⟩; simp only [hu] at hbody9
          simp only [Bool.and_eq_true, beq_iff_eq] at hbody9
          have hs1_lt : P.steps[P.steps[i].a1].form < P.forms.length := by
            have h := hsok P.steps[i].a1 ha1'
            simp only [stepRecOk, List.getElem?_eq_getElem ha1'] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
          have ⟨_, _, hev⟩ := evalFormDAG_unwrapImp hfok hnok hs1_lt hu eNat fv
          have h1 := ih P.steps[i].a1 ha1_lt ha1' eNat fv
          have h2 := ih P.steps[i].a2 ha2_lt ha2' eNat fv
          rw [← hbody9.2]; exact hev.mp h1 (hbody9.1 ▸ h2)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨ha1_lt, hrw_lt⟩, hbody10⟩ := hr
        have ha1' : P.steps[i].a1 < P.steps.length := lt_trans ha1_lt hi
        simp only [List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem hrw_lt] at hbody10
        simp only [Bool.and_eq_true, beq_iff_eq] at hbody10
        obtain ⟨⟨⟨⟨⟨ht8, his1⟩, hk2⟩, hd0⟩, hsrc⟩, hdst⟩ := hbody10
        have hfs := hfok P.steps[i].form hform_lt
        simp only [formStructOk, hgf, ht8] at hfs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
        rw [evalFormDAG_some (hgf), ht8]; simp only [hfs.2.1.1, ↓reduceDIte]
        intro x
        have hrw := (rwRecOk_sound htok hfok hrok P.steps[i].a2 hrw_lt
          (fun k => if k = 0 then x else eNat (k - 1)) fv).2 his1 |>.2.2.1 hk2
        rw [← hdst, hrw, hsrc, hd0]
        exact ih P.steps[i].a1 ha1_lt ha1' _ _
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨⟨⟨⟨⟨ha1_lt, ha2_lt⟩, ha3_lt⟩, ha4_lt⟩, ha31_lt⟩, hbody11⟩ := hr
        have ha1' : P.steps[i].a1 < P.steps.length := lt_trans ha1_lt hi
        have ha2' : P.steps[i].a2 < P.steps.length := lt_trans ha2_lt hi
        simp only [List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem ha2',
            List.getElem?_eq_getElem ha3_lt, List.getElem?_eq_getElem ha4_lt,
            List.getElem?_eq_getElem ha31_lt] at hbody11
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbody11
        obtain ⟨⟨⟨⟨⟨⟨himpf, himpn⟩, himpt⟩, hantf⟩, hantn⟩, hpl_end_lt⟩, hbody11b⟩ := hbody11
        simp only [List.getElem?_eq_getElem hpl_end_lt] at hbody11b
        simp only [Bool.and_eq_true, beq_iff_eq] at hbody11b
        obtain ⟨hprn, hdual⟩ := hbody11b
        have hpok_imp := hpok P.steps[i].a3 ha3_lt
        rw [parseRecOk_some (List.getElem?_eq_getElem ha3_lt), himpf] at hpok_imp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpok_imp
        obtain ⟨_, himp_n_lt, hb_imp⟩ := hpok_imp
        have hgf_imp : P.forms[P.parse[P.steps[i].a3].node]? =
            some P.forms[P.parse[P.steps[i].a3].node] := List.getElem?_eq_getElem himp_n_lt
        simp only [hgf_imp, himpt] at hb_imp
        simp only [TOK_OR, Bool.and_eq_true, decide_eq_true_eq] at hb_imp
        obtain ⟨_, hb_imp2⟩ := hb_imp
        simp only [List.getElem?_eq_getElem ha31_lt] at hb_imp2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb_imp2
        obtain ⟨⟨hplf, _⟩, hb_imp3⟩ := hb_imp2
        simp only [List.getElem?_eq_getElem hpl_end_lt] at hb_imp3
        simp only [Bool.and_eq_true, beq_iff_eq] at hb_imp3
        obtain ⟨⟨⟨⟨_, _⟩, ht7⟩, hfa1⟩, hfa2⟩ := hb_imp3
        have hfs_imp := hfok P.parse[P.steps[i].a3].node himp_n_lt
        simp only [formStructOk, hgf_imp, ht7] at hfs_imp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs_imp
        have h1 := ih P.steps[i].a1 ha1_lt (by omega) eNat fv
        have h2 := ih P.steps[i].a2 ha2_lt (by omega) eNat fv
        rw [← himpn] at h1
        rw [evalFormDAG_some (hgf_imp), ht7] at h1
        simp only [hfs_imp.2.1.1, hfs_imp.2.1.2, ↓reduceDIte] at h1
        simp only [hfa1, hfa2] at h1
        rw [← hantn] at h2
        have hdu := parseSeg_dual_sound (V := V) htok hfok hpok ha31_lt ha4_lt hplf hantf hdual eNat fv
        rw [← hprn]
        rcases h1 with hl | hr_eval
        · exact False.elim ((hdu.mp hl) h2)
        · exact hr_eval
      · cases hr
  have hlast_lt : P.steps.length - 1 < P.steps.length := by omega
  simp only [List.getElem?_eq_getElem hlast_lt, List.getElem?_eq_getElem hconcl,
    Bool.or_eq_true] at hlast
  have hval := hsteps_sound (P.steps.length - 1) hlast_lt (fun _ => 0) (fun _ => 0)
  rcases hlast with hbot | hnorm
  · cases hgf : P.forms[P.steps[P.steps.length - 1].form]? with
    | none => rw [hgf] at hbot; cases hbot
    | some sf =>
      rw [hgf, beq_iff_eq] at hbot
      rw [evalFormDAG_some hgf, hbot] at hval
      exact False.elim hval
  · simp only [Bool.and_eq_true, beq_iff_eq] at hnorm
    obtain ⟨⟨hp1, hnode⟩, hseg⟩ := hnorm
    rw [← hnode] at hval
    exact (parseSeg_sentence_sound htok hfok hpok hconcl hp1 hseg (fun _ => 0) (fun _ => 0)).mp hval

/-- Soundness of `checkPADAG` w.r.t. literal `FFL.FirstOrder.Arithmetic.𝗣𝗔`. -/
theorem checkPADAG_sound {P : PADAGProof} {σ : ArithmeticSentence}
    (h : checkPADAG P σ = true) : 𝗣𝗔 ⊢ σ :=
  Arithmetic.complete.{0} 𝗣𝗔 σ fun V _ _ => by
    have : InductionScheme ℒₒᵣ (fun _ => True) ⪯ 𝗣𝗔 :=
      Entailment.Axiomatized.weakerThanOfSubset Set.subset_union_right
    have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
      models_of_subtheory (T := InductionScheme ℒₒᵣ (fun _ => True)) (U := 𝗣𝗔) inferInstance
    exact checkDAGCore_models
      (fun φ _ fv h0 hs =>
        InductionScheme.succ_induction (V := V) (C := fun _ => True)
          ⟨fv, φ, trivial, fun _ => Iff.rfl⟩ h0 hs)
      h

/-- Soundness of `checkISigma1DAG` w.r.t. literal `FFL.FirstOrder.Arithmetic.𝗜𝚺₁`. -/
theorem checkISigma1DAG_sound {P : PADAGProof} {σ : ArithmeticSentence}
    (h : checkISigma1DAG P σ = true) : 𝗜𝚺₁ ⊢ σ :=
  Arithmetic.complete.{0} 𝗜𝚺₁ σ fun V _ _ => by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁ := inferInstance
    exact checkDAGCore_models
      (fun φ hsr fv h0 hs =>
        InductionScheme.succ_induction (V := V) (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)
          ⟨fv, φ, hierarchy_sigma1_of_sigRank_le_one φ (hsr rfl), fun _ => Iff.rfl⟩ h0 hs)
      h

theorem proofSearchPA_sound {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchPA k σ = true) : 𝗣𝗔 ⊢ σ := by
  obtain ⟨P, _, hchk⟩ := (proofSearchPA_iff_exists k σ).mp h
  exact checkPADAG_sound hchk

theorem proofSearchISigma1_sound {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchISigma1 k σ = true) : 𝗜𝚺₁ ⊢ σ := by
  obtain ⟨P, _, hchk⟩ := (proofSearchISigma1_iff_exists k σ).mp h
  exact checkISigma1DAG_sound hchk

/-- Soundness of `proofSearchPA` in the standard model `ℕ`. -/
theorem proofSearchPA_sound_nat {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchPA k σ = true) : ℕ↓[ℒₒᵣ] ⊧ σ :=
  models_of_provable (T := 𝗣𝗔) inferInstance (proofSearchPA_sound h)

/-- Soundness of `proofSearchISigma1` in the standard model `ℕ`. -/
theorem proofSearchISigma1_sound_nat {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchISigma1 k σ = true) : ℕ↓[ℒₒᵣ] ⊧ σ :=
  proofSearchPA_sound_nat (proofSearchISigma1_sound_pa h)

/-! ### 8. Exact `+1` Additive Modus Ponens (`concatMP`, `dag_mp`) -/

/-- Shift internal term references by `dt` while preserving variable indices and `cost`. -/
def TermRec.shift (dt : ℕ) (r : TermRec) : TermRec :=
  match r.tag with
  | 4 | 5 => { r with a1 := r.a1 + dt, a2 := r.a2 + dt }
  | _ => r

lemma TermRec.cost_shift (dt : ℕ) (r : TermRec) : (r.shift dt).cost = r.cost := by
  rcases h : r.tag with _ | _ | _ | _ | _ | _ | _ <;> simp [TermRec.shift, TermRec.cost, h]

/-- Shift internal term/formula references in a `FormRec` by `(dt, df)`, preserving `bv, sr, pr`. -/
def FormRec.shift (dt df : ℕ) (r : FormRec) : FormRec :=
  match r.tag with
  | 2 | 3 | 4 | 5 => { r with a1 := r.a1 + dt, a2 := r.a2 + dt, neg := r.neg + df }
  | 6 | 7 => { r with a1 := r.a1 + df, a2 := r.a2 + df, neg := r.neg + df }
  | 8 | 9 => { r with a1 := r.a1 + df, neg := r.neg + df }
  | _ => { r with neg := r.neg + df }

/-- Shift internal indices in an `RwRec`, keeping zero-required unused fields at `0`. -/
def RwRec.shift (terms₂ : List TermRec) (forms₂ : List FormRec) (dt df dr : ℕ) (r : RwRec) :
    RwRec :=
  let tIdx' := if r.kind == 0 then r.tIdx + dt else r.tIdx
  if r.isForm == 0 then
    let hasC := match terms₂[r.src]? with
      | some ts => ts.tag == 4 || ts.tag == 5
      | none => false
    { r with
      tIdx := tIdx', src := r.src + dt, dst := r.dst + dt,
      c1 := if hasC then r.c1 + dr else r.c1,
      c2 := if hasC then r.c2 + dr else r.c2 }
  else
    let c1' := match forms₂[r.src]? with
      | some fs => if 2 ≤ fs.tag && fs.tag ≤ 9 then r.c1 + dr else r.c1
      | none => r.c1
    let c2' := match forms₂[r.src]? with
      | some fs => if 2 ≤ fs.tag && fs.tag ≤ 7 then r.c2 + dr else r.c2
      | none => r.c2
    { r with tIdx := tIdx', src := r.src + df, dst := r.dst + df, c1 := c1', c2 := c2' }

/-- Shift a `ParseRec` by `(dt, df, dp)`. -/
def ParseRec.shift (dt df dp : ℕ) (r : ParseRec) : ParseRec :=
  { r with
    endPos := r.endPos + dp,
    node := r.node + if r.isForm == 0 then dt else df }

/-- Shift a `StepRec` by `(df, dr, ds, dp)`, keeping zero-required unused fields at `0`. -/
def StepRec.shift (df dr ds dp : ℕ) (s : StepRec) : StepRec :=
  match s.rule with
  | 4 | 6 => { s with form := s.form + df, a1 := s.a1 + dr }
  | 7 => { s with form := s.form + df, a2 := s.a2 + dp }
  | 8 => { s with form := s.form + df, a1 := s.a1 + dr, a2 := s.a2 + dr }
  | 9 => { s with form := s.form + df, a1 := s.a1 + ds, a2 := s.a2 + ds }
  | 10 => { s with form := s.form + df, a1 := s.a1 + ds, a2 := s.a2 + dr }
  | 11 =>
    { s with form := s.form + df, a1 := s.a1 + ds, a2 := s.a2 + ds,
             a3 := s.a3 + dp, a4 := s.a4 + dp }
  | _ => { s with form := s.form + df }

/-- Concatenate a proof `P₁` of `φ ⟶ ψ` and a proof `P₂` of `φ` with a single `ParseMP`
(`rule = 11`) step, yielding a proof of `ψ` of exact length `dagProofLen P₁ + dagProofLen P₂ + 1`. -/
def PADAGProof.concatMP (P₁ P₂ : PADAGProof) : PADAGProof :=
  let dt := P₁.terms.length
  let df := P₁.forms.length
  let dr := P₁.rws.length
  let ds := P₁.steps.length
  let dp := P₁.parse.length
  let conclR := match P₁.parse[P₁.conclP + 1]? with
    | some pL => pL.endPos
    | none => 0
  let formR := match P₁.parse[conclR]? with
    | some pR => pR.node
    | none => 0
  let mpStep : StepRec :=
    { form := formR, rule := 11, a1 := ds - 1, a2 := ds + P₂.steps.length - 1,
      a3 := P₁.conclP, a4 := dp + P₂.conclP }
  { terms := P₁.terms ++ P₂.terms.map (TermRec.shift dt)
    forms := P₁.forms ++ P₂.forms.map (FormRec.shift dt df)
    rws := P₁.rws ++ P₂.rws.map (RwRec.shift P₂.terms P₂.forms dt df dr)
    steps := P₁.steps ++ P₂.steps.map (StepRec.shift df dr ds dp) ++ [mpStep]
    parse := P₁.parse ++ P₂.parse.map (ParseRec.shift dt df dp)
    conclP := conclR }

theorem dagProofLen_concatMP (P₁ P₂ : PADAGProof) :
    dagProofLen (P₁.concatMP P₂) = dagProofLen P₁ + dagProofLen P₂ + 1 := by
  have hsum : ((P₂.terms.map (TermRec.shift P₁.terms.length)).map TermRec.cost).sum =
      (P₂.terms.map TermRec.cost).sum := by
    rw [List.map_map]
    congr 1; apply List.map_congr_left
    intro r _; exact TermRec.cost_shift P₁.terms.length r
  simp only [dagProofLen, PADAGProof.concatMP, List.map_append, List.sum_append, List.length_append,
    List.length_map, List.length_singleton, hsum]
  omega

private lemma getElem?_append_left_of_lt {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length) :
    GetElem?.getElem? (l₁ ++ l₂) i = l₁[i]? := by
  exact List.getElem?_append_left hi

private lemma getElem?_append_right_shift {α : Type*} (l₁ l₂ : List α) (f : α → α) {i : ℕ}
    (hi : i < l₂.length) :
    GetElem?.getElem? (l₁ ++ l₂.map f) (l₁.length + i) = some (f l₂[i]) := by
  simp [hi]

private lemma getElem?_append_mid_shift {α : Type*} (l₁ l₂ l₃ : List α) (f : α → α) {i : ℕ}
    (hi : i < l₂.length) :
    GetElem?.getElem? (l₁ ++ l₂.map f ++ l₃) (l₁.length + i) = some (f l₂[i]) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hi]), List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]

private lemma FormRec.shift_meta (dt df : ℕ) (r : FormRec) :
    (r.shift dt df).tag = r.tag ∧ (r.shift dt df).bv = r.bv ∧
    (r.shift dt df).neg = r.neg + df ∧ (r.shift dt df).sr = r.sr ∧
    (r.shift dt df).pr = r.pr := by
  rcases h : r.tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [FormRec.shift, h]

private lemma TermRec.shift_meta (dt : ℕ) (r : TermRec) :
    (r.shift dt).tag = r.tag ∧ (r.shift dt).minBv = r.minBv ∧ (r.shift dt).pos = r.pos := by
  rcases h : r.tag with _ | _ | _ | _ | _ | _ | _ <;> simp [TermRec.shift, h]

private lemma TermRec.shift_args_bin {r : TermRec} (dt : ℕ) (h : r.tag = 4 ∨ r.tag = 5) :
    (r.shift dt).a1 = r.a1 + dt ∧ (r.shift dt).a2 = r.a2 + dt := by
  rcases h with h | h <;> simp [TermRec.shift, h]

private lemma FormRec.shift_args_rel {r : FormRec} (dt df : ℕ)
    (h : r.tag = 2 ∨ r.tag = 3 ∨ r.tag = 4 ∨ r.tag = 5) :
    (r.shift dt df).a1 = r.a1 + dt ∧ (r.shift dt df).a2 = r.a2 + dt := by
  rcases h with h | h | h | h <;> simp [FormRec.shift, h]

private lemma FormRec.shift_args_bin {r : FormRec} (dt df : ℕ) (h : r.tag = 6 ∨ r.tag = 7) :
    (r.shift dt df).a1 = r.a1 + df ∧ (r.shift dt df).a2 = r.a2 + df := by
  rcases h with h | h <;> simp [FormRec.shift, h]

private lemma FormRec.shift_args_quant {r : FormRec} (dt df : ℕ) (h : r.tag = 8 ∨ r.tag = 9) :
    (r.shift dt df).a1 = r.a1 + df := by
  rcases h with h | h <;> simp [FormRec.shift, h]

private lemma termRecOk_append_left {t₁ t₂ : List TermRec} {i : ℕ} (hi : i < t₁.length)
    (hok : termRecOk t₁ i = true) : termRecOk (t₁ ++ t₂) i = true := by
  simp only [termRecOk, List.getElem?_eq_getElem hi] at hok
  rw [termRecOk, getElem?_append_left_of_lt _ _ hi, List.getElem?_eq_getElem hi]
  rcases htag : t₁[i].tag with _ | _ | _ | _ | _ | _ | _ <;> simp only [htag] at hok ⊢
  · exact hok
  · exact hok
  · exact hok
  · exact hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hok
    rw [getElem?_append_left_of_lt _ _ (lt_trans h1 hi),
      getElem?_append_left_of_lt _ _ (lt_trans h2 hi)]
    exact ⟨⟨h1, h2⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hok
    rw [getElem?_append_left_of_lt _ _ (lt_trans h1 hi),
      getElem?_append_left_of_lt _ _ (lt_trans h2 hi)]
    exact ⟨⟨h1, h2⟩, hb⟩
  · cases hok

private lemma termRecOk_append_right {t₁ t₂ : List TermRec} {i : ℕ} (hi : i < t₂.length)
    (hok : termRecOk t₂ i = true) :
    termRecOk (t₁ ++ t₂.map (TermRec.shift t₁.length)) (t₁.length + i) = true := by
  simp only [termRecOk, List.getElem?_eq_getElem hi] at hok
  rw [termRecOk, getElem?_append_right_shift _ _ _ hi]
  rcases htag : t₂[i].tag with _ | _ | _ | _ | _ | _ | _ <;>
    simp only [TermRec.shift, htag] at hok ⊢
  · exact hok
  · exact hok
  · exact hok
  · exact hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hok
    have h1' : t₂[i].a1 < t₂.length := lt_trans h1 hi
    have h2' : t₂[i].a2 < t₂.length := lt_trans h2 hi
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hb
    have hmb1 := TermRec.shift_meta t₁.length t₂[t₂[i].a1]
    have hmb2 := TermRec.shift_meta t₁.length t₂[t₂[i].a2]
    simp only [Nat.add_comm t₂[i].a1 t₁.length, Nat.add_comm t₂[i].a2 t₁.length,
      getElem?_append_right_shift _ _ _ h1', getElem?_append_right_shift _ _ _ h2',
      hmb1.2.1, hmb2.2.1, hmb1.2.2, hmb2.2.2]
    exact ⟨⟨by omega, by omega⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hok
    have h1' : t₂[i].a1 < t₂.length := lt_trans h1 hi
    have h2' : t₂[i].a2 < t₂.length := lt_trans h2 hi
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hb
    have hmb1 := TermRec.shift_meta t₁.length t₂[t₂[i].a1]
    have hmb2 := TermRec.shift_meta t₁.length t₂[t₂[i].a2]
    simp only [Nat.add_comm t₂[i].a1 t₁.length, Nat.add_comm t₂[i].a2 t₁.length,
      getElem?_append_right_shift _ _ _ h1', getElem?_append_right_shift _ _ _ h2',
      hmb1.2.1, hmb2.2.1, hmb1.2.2, hmb2.2.2]
    exact ⟨⟨by omega, by omega⟩, hb⟩
  · cases hok

private lemma isBallBody_append_left {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₁.length, formStructOk t₁ f₁ i = true) {b : ℕ} (hb : b < f₁.length) :
    isBallBody (t₁ ++ t₂) (f₁ ++ f₂) b = isBallBody t₁ f₁ b := by
  simp only [isBallBody, getElem?_append_left_of_lt _ _ hb, List.getElem?_eq_getElem hb]
  by_cases ht7 : f₁[b].tag = 7
  · have hok := hfok b hb
    simp only [formStructOk, List.getElem?_eq_getElem hb, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hl1 : f₁[b].a1 < f₁.length := lt_trans hok.2.1.1 hb
    have hl2 : f₁[b].a2 < f₁.length := lt_trans hok.2.1.2 hb
    simp only [ht7, beq_self_eq_true, Bool.true_and,
      getElem?_append_left_of_lt _ _ hl1, getElem?_append_left_of_lt _ _ hl2,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
    by_cases ht5 : f₁[f₁[b].a1].tag = 5
    · have hokl := hfok f₁[b].a1 hl1
      simp only [formStructOk, List.getElem?_eq_getElem hl1, ht5, Bool.and_eq_true,
        decide_eq_true_eq] at hokl
      rw [getElem?_append_left_of_lt _ _ hokl.2.1.1.1.1,
        getElem?_append_left_of_lt _ _ hokl.2.1.1.1.2]
    · simp only [beq_eq_false_iff_ne.mpr ht5, Bool.false_and]
  · simp only [beq_eq_false_iff_ne.mpr ht7, Bool.false_and]

private lemma isBexBody_append_left {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₁.length, formStructOk t₁ f₁ i = true) {b : ℕ} (hb : b < f₁.length) :
    isBexBody (t₁ ++ t₂) (f₁ ++ f₂) b = isBexBody t₁ f₁ b := by
  simp only [isBexBody, getElem?_append_left_of_lt _ _ hb, List.getElem?_eq_getElem hb]
  by_cases ht6 : f₁[b].tag = 6
  · have hok := hfok b hb
    simp only [formStructOk, List.getElem?_eq_getElem hb, ht6, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hl1 : f₁[b].a1 < f₁.length := lt_trans hok.2.1.1 hb
    have hl2 : f₁[b].a2 < f₁.length := lt_trans hok.2.1.2 hb
    simp only [ht6, beq_self_eq_true, Bool.true_and,
      getElem?_append_left_of_lt _ _ hl1, getElem?_append_left_of_lt _ _ hl2,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
    by_cases ht4 : f₁[f₁[b].a1].tag = 4
    · have hokl := hfok f₁[b].a1 hl1
      simp only [formStructOk, List.getElem?_eq_getElem hl1, ht4, Bool.and_eq_true,
        decide_eq_true_eq] at hokl
      rw [getElem?_append_left_of_lt _ _ hokl.2.1.1.1.1,
        getElem?_append_left_of_lt _ _ hokl.2.1.1.1.2]
    · simp only [beq_eq_false_iff_ne.mpr ht4, Bool.false_and]
  · simp only [beq_eq_false_iff_ne.mpr ht6, Bool.false_and]

private lemma isBallBody_append_right {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₂.length, formStructOk t₂ f₂ i = true) {b : ℕ} (hb : b < f₂.length) :
    isBallBody (t₁ ++ t₂.map (TermRec.shift t₁.length))
      (f₁ ++ f₂.map (FormRec.shift t₁.length f₁.length)) (f₁.length + b) =
    isBallBody t₂ f₂ b := by
  simp only [isBallBody, getElem?_append_right_shift _ _ _ hb, List.getElem?_eq_getElem hb]
  by_cases ht7 : f₂[b].tag = 7
  · have hok := hfok b hb
    simp only [formStructOk, List.getElem?_eq_getElem hb, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hl1 : f₂[b].a1 < f₂.length := lt_trans hok.2.1.1 hb
    have hl2 : f₂[b].a2 < f₂.length := lt_trans hok.2.1.2 hb
    have hba := FormRec.shift_args_bin (r := f₂[b]) t₁.length f₁.length (Or.inr ht7)
    simp only [(FormRec.shift_meta t₁.length f₁.length f₂[b]).1, ht7, beq_self_eq_true,
      Bool.true_and, hba.1, hba.2,
      Nat.add_comm f₂[b].a1 f₁.length, Nat.add_comm f₂[b].a2 f₁.length,
      getElem?_append_right_shift _ _ _ hl1, getElem?_append_right_shift _ _ _ hl2,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
    have hm1 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[b].a1]
    have hm2 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[b].a2]
    simp only [hm1.1, hm2.2.2.2.1, hm2.2.2.2.2]
    by_cases ht5 : f₂[f₂[b].a1].tag = 5
    · have hokl := hfok f₂[b].a1 hl1
      simp only [formStructOk, List.getElem?_eq_getElem hl1, ht5, Bool.and_eq_true,
        decide_eq_true_eq] at hokl
      have hargs := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inr (Or.inr ht5)))
      simp only [ht5, beq_self_eq_true, Bool.true_and, hargs.1, hargs.2,
        Nat.add_comm f₂[f₂[b].a1].a1 t₁.length, Nat.add_comm f₂[f₂[b].a1].a2 t₁.length,
        getElem?_append_right_shift _ _ _ hokl.2.1.1.1.1,
        getElem?_append_right_shift _ _ _ hokl.2.1.1.1.2,
        List.getElem?_eq_getElem hokl.2.1.1.1.1, List.getElem?_eq_getElem hokl.2.1.1.1.2]
      have ht0m := TermRec.shift_meta t₁.length t₂[f₂[f₂[b].a1].a1]
      have ht1m := TermRec.shift_meta t₁.length t₂[f₂[f₂[b].a1].a2]
      simp only [ht0m.1, ht1m.2.2]
      by_cases ht2 : t₂[f₂[f₂[b].a1].a1].tag = 2
      · simp [TermRec.shift, ht2]
      · have hne : (t₂[f₂[f₂[b].a1].a1].tag == 2) = false := beq_eq_false_iff_ne.mpr ht2
        rw [hne]; rfl
    · have hne : (f₂[f₂[b].a1].tag == 5) = false := beq_eq_false_iff_ne.mpr ht5
      rw [hne]; rfl
  · have hne : (f₂[b].tag == 7) = false := beq_eq_false_iff_ne.mpr ht7
    rw [(FormRec.shift_meta t₁.length f₁.length f₂[b]).1, hne]; rfl

private lemma isBexBody_append_right {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₂.length, formStructOk t₂ f₂ i = true) {b : ℕ} (hb : b < f₂.length) :
    isBexBody (t₁ ++ t₂.map (TermRec.shift t₁.length))
      (f₁ ++ f₂.map (FormRec.shift t₁.length f₁.length)) (f₁.length + b) =
    isBexBody t₂ f₂ b := by
  simp only [isBexBody, getElem?_append_right_shift _ _ _ hb, List.getElem?_eq_getElem hb]
  by_cases ht6 : f₂[b].tag = 6
  · have hok := hfok b hb
    simp only [formStructOk, List.getElem?_eq_getElem hb, ht6, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hl1 : f₂[b].a1 < f₂.length := lt_trans hok.2.1.1 hb
    have hl2 : f₂[b].a2 < f₂.length := lt_trans hok.2.1.2 hb
    have hba := FormRec.shift_args_bin (r := f₂[b]) t₁.length f₁.length (Or.inl ht6)
    simp only [(FormRec.shift_meta t₁.length f₁.length f₂[b]).1, ht6, beq_self_eq_true,
      Bool.true_and, hba.1, hba.2,
      Nat.add_comm f₂[b].a1 f₁.length, Nat.add_comm f₂[b].a2 f₁.length,
      getElem?_append_right_shift _ _ _ hl1, getElem?_append_right_shift _ _ _ hl2,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2]
    have hm1 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[b].a1]
    have hm2 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[b].a2]
    simp only [hm1.1, hm2.2.2.2.1, hm2.2.2.2.2]
    by_cases ht4 : f₂[f₂[b].a1].tag = 4
    · have hokl := hfok f₂[b].a1 hl1
      simp only [formStructOk, List.getElem?_eq_getElem hl1, ht4, Bool.and_eq_true,
        decide_eq_true_eq] at hokl
      have hargs := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inr (Or.inl ht4)))
      simp only [ht4, beq_self_eq_true, Bool.true_and, hargs.1, hargs.2,
        Nat.add_comm f₂[f₂[b].a1].a1 t₁.length, Nat.add_comm f₂[f₂[b].a1].a2 t₁.length,
        getElem?_append_right_shift _ _ _ hokl.2.1.1.1.1,
        getElem?_append_right_shift _ _ _ hokl.2.1.1.1.2,
        List.getElem?_eq_getElem hokl.2.1.1.1.1, List.getElem?_eq_getElem hokl.2.1.1.1.2]
      have ht0m := TermRec.shift_meta t₁.length t₂[f₂[f₂[b].a1].a1]
      have ht1m := TermRec.shift_meta t₁.length t₂[f₂[f₂[b].a1].a2]
      simp only [ht0m.1, ht1m.2.2]
      by_cases ht2 : t₂[f₂[f₂[b].a1].a1].tag = 2
      · simp [TermRec.shift, ht2]
      · have hne : (t₂[f₂[f₂[b].a1].a1].tag == 2) = false := beq_eq_false_iff_ne.mpr ht2
        rw [hne]; rfl
    · have hne : (f₂[f₂[b].a1].tag == 4) = false := beq_eq_false_iff_ne.mpr ht4
      rw [hne]; rfl
  · have hne : (f₂[b].tag == 6) = false := beq_eq_false_iff_ne.mpr ht6
    rw [(FormRec.shift_meta t₁.length f₁.length f₂[b]).1, hne]; rfl

private lemma formStructOk_append_left {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₁.length, formStructOk t₁ f₁ i = true) {i : ℕ} (hi : i < f₁.length) :
    formStructOk (t₁ ++ t₂) (f₁ ++ f₂) i = true := by
  have hok := hfok i hi
  simp only [formStructOk, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [formStructOk, getElem?_append_left_of_lt _ _ hi, List.getElem?_eq_getElem hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hr := hok.2
  rcases htag : f₁[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [htag] at hr ⊢
  · exact hr
  · exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ h1, getElem?_append_left_of_lt _ _ h2]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ h1, getElem?_append_left_of_lt _ _ h2]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ h1, getElem?_append_left_of_lt _ _ h2]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ h1, getElem?_append_left_of_lt _ _ h2]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ (lt_trans h1 hi),
      getElem?_append_left_of_lt _ _ (lt_trans h2 hi)]
    exact ⟨⟨h1, h2⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ (lt_trans h1 hi),
      getElem?_append_left_of_lt _ _ (lt_trans h2 hi)]
    exact ⟨⟨h1, h2⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ (lt_trans h1 hi), isBallBody_append_left hfok (lt_trans h1 hi)]
    exact ⟨⟨h1, h2⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ (lt_trans h1 hi), isBexBody_append_left hfok (lt_trans h1 hi)]
    exact ⟨⟨h1, h2⟩, hb⟩
  · cases hr

private lemma formStructOk_append_right {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₂.length, formStructOk t₂ f₂ i = true) {i : ℕ} (hi : i < f₂.length) :
    formStructOk (t₁ ++ t₂.map (TermRec.shift t₁.length))
      (f₁ ++ f₂.map (FormRec.shift t₁.length f₁.length)) (f₁.length + i) = true := by
  have hok := hfok i hi
  simp only [formStructOk, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [formStructOk, getElem?_append_right_shift _ _ _ hi]
  have hm := FormRec.shift_meta t₁.length f₁.length f₂[i]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_map,
    hm.2.1, hm.2.2.1]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hr := hok.2
  rcases htag : f₂[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [FormRec.shift, htag] at hr ⊢
  · exact hr
  · exact hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hb
    simp only [Nat.add_comm f₂[i].a1 t₁.length, Nat.add_comm f₂[i].a2 t₁.length,
      getElem?_append_right_shift _ _ _ h1, getElem?_append_right_shift _ _ _ h2,
      (TermRec.shift_meta _ _).2.1]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hb
    simp only [Nat.add_comm f₂[i].a1 t₁.length, Nat.add_comm f₂[i].a2 t₁.length,
      getElem?_append_right_shift _ _ _ h1, getElem?_append_right_shift _ _ _ h2,
      (TermRec.shift_meta _ _).2.1]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hb
    simp only [Nat.add_comm f₂[i].a1 t₁.length, Nat.add_comm f₂[i].a2 t₁.length,
      getElem?_append_right_shift _ _ _ h1, getElem?_append_right_shift _ _ _ h2,
      (TermRec.shift_meta _ _).2.1]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, hsr⟩, hpr⟩, hb⟩ := hr
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hb
    simp only [Nat.add_comm f₂[i].a1 t₁.length, Nat.add_comm f₂[i].a2 t₁.length,
      getElem?_append_right_shift _ _ _ h1, getElem?_append_right_shift _ _ _ h2,
      (TermRec.shift_meta _ _).2.1]
    exact ⟨⟨⟨⟨by omega, by omega⟩, hsr⟩, hpr⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    have h1' := lt_trans h1 hi; have h2' := lt_trans h2 hi
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hb
    have m1 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[i].a1]
    have m2 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[i].a2]
    simp only [Nat.add_comm f₂[i].a1 f₁.length, Nat.add_comm f₂[i].a2 f₁.length,
      getElem?_append_right_shift _ _ _ h1', getElem?_append_right_shift _ _ _ h2',
      m1.2.1, m2.2.1, m1.2.2.2.1, m2.2.2.2.1, m1.2.2.2.2, m2.2.2.2.2]
    exact ⟨⟨by omega, by omega⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    have h1' := lt_trans h1 hi; have h2' := lt_trans h2 hi
    rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hb
    have m1 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[i].a1]
    have m2 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[i].a2]
    simp only [Nat.add_comm f₂[i].a1 f₁.length, Nat.add_comm f₂[i].a2 f₁.length,
      getElem?_append_right_shift _ _ _ h1', getElem?_append_right_shift _ _ _ h2',
      m1.2.1, m2.2.1, m1.2.2.2.1, m2.2.2.2.1, m1.2.2.2.2, m2.2.2.2.2]
    exact ⟨⟨by omega, by omega⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    have h1' := lt_trans h1 hi
    rw [List.getElem?_eq_getElem h1'] at hb
    have m1 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[i].a1]
    simp only [Nat.add_comm f₂[i].a1 f₁.length, getElem?_append_right_shift _ _ _ h1',
      isBallBody_append_right hfok h1', m1.2.1, m1.2.2.2.2]
    exact ⟨⟨by omega, h2⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨h1, h2⟩, hb⟩ := hr
    have h1' := lt_trans h1 hi
    rw [List.getElem?_eq_getElem h1'] at hb
    have m1 := FormRec.shift_meta t₁.length f₁.length f₂[f₂[i].a1]
    simp only [Nat.add_comm f₂[i].a1 f₁.length, getElem?_append_right_shift _ _ _ h1',
      isBexBody_append_right hfok h1', m1.2.1, m1.2.2.2.1]
    exact ⟨⟨by omega, h2⟩, hb⟩
  · cases hr

private lemma formNegOk_append_left {t₁ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₁.length, formStructOk t₁ f₁ i = true)
    {i : ℕ} (hi : i < f₁.length) (hnok : formNegOk f₁ i = true) :
    formNegOk (f₁ ++ f₂) i = true := by
  have hs := hfok i hi
  simp only [formStructOk, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hneg_lt : f₁[i].neg < f₁.length := hs.1.2
  simp only [formNegOk, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hneg_lt] at hnok
  simp only [formNegOk, getElem?_append_left_of_lt _ _ hi, List.getElem?_eq_getElem hi,
    getElem?_append_left_of_lt _ _ hneg_lt, List.getElem?_eq_getElem hneg_lt]
  simp only [Bool.and_eq_true] at hnok ⊢
  refine ⟨hnok.1, ?_⟩
  have hb := hnok.2; have hsr := hs.2
  rcases htag : f₁[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [htag] at hb hsr ⊢
  all_goals try exact hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    rw [getElem?_append_left_of_lt _ _ (lt_trans hsr.1.1 hi),
      getElem?_append_left_of_lt _ _ (lt_trans hsr.1.2 hi)]
    exact hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    rw [getElem?_append_left_of_lt _ _ (lt_trans hsr.1.1 hi),
      getElem?_append_left_of_lt _ _ (lt_trans hsr.1.2 hi)]
    exact hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    rw [getElem?_append_left_of_lt _ _ (lt_trans hsr.1.1 hi)]
    exact hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    rw [getElem?_append_left_of_lt _ _ (lt_trans hsr.1.1 hi)]
    exact hb

private lemma formNegOk_append_right {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₂.length, formStructOk t₂ f₂ i = true)
    {i : ℕ} (hi : i < f₂.length) (hnok : formNegOk f₂ i = true) :
    formNegOk (f₁ ++ f₂.map (FormRec.shift t₁.length f₁.length)) (f₁.length + i) = true := by
  have hs := hfok i hi
  simp only [formStructOk, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hneg_lt : f₂[i].neg < f₂.length := hs.1.2
  simp only [formNegOk, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hneg_lt] at hnok
  have hm := FormRec.shift_meta t₁.length f₁.length f₂[i]
  simp only [formNegOk, getElem?_append_right_shift _ _ _ hi, hm.2.2.1,
    Nat.add_comm f₂[i].neg f₁.length, getElem?_append_right_shift _ _ _ hneg_lt]
  have hmn := FormRec.shift_meta t₁.length f₁.length f₂[f₂[i].neg]
  simp only [Bool.and_eq_true, beq_iff_eq, hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2,
    hmn.1, hmn.2.1, hmn.2.2.1, hmn.2.2.2.1, hmn.2.2.2.2] at hnok ⊢
  refine ⟨⟨⟨⟨by omega, hnok.1.1.1.2⟩, hnok.1.1.2⟩, hnok.1.2⟩, ?_⟩
  have hb := hnok.2; have hsr := hs.2
  rcases htag : f₂[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [htag] at hb hsr ⊢
  · exact hb
  · exact hb
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢
    obtain ⟨⟨ht, ha1⟩, ha2⟩ := hb
    have hns := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inl ht))
    have his' := FormRec.shift_args_rel t₁.length f₁.length (Or.inl (by omega))
    rw [hns.1, hns.2, his'.1, his'.2]; exact ⟨⟨ht, by omega⟩, by omega⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢
    obtain ⟨⟨ht, ha1⟩, ha2⟩ := hb
    have hns := FormRec.shift_args_rel t₁.length f₁.length (Or.inl ht)
    have his' := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inl (by omega)))
    rw [hns.1, hns.2, his'.1, his'.2]; exact ⟨⟨ht, by omega⟩, by omega⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢
    obtain ⟨⟨ht, ha1⟩, ha2⟩ := hb
    have hns := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inr (Or.inr ht)))
    have his' := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inr (Or.inl (by omega))))
    rw [hns.1, hns.2, his'.1, his'.2]; exact ⟨⟨ht, by omega⟩, by omega⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢
    obtain ⟨⟨ht, ha1⟩, ha2⟩ := hb
    have hns := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inr (Or.inl ht)))
    have his' := FormRec.shift_args_rel t₁.length f₁.length (Or.inr (Or.inr (Or.inr (by omega))))
    rw [hns.1, hns.2, his'.1, his'.2]; exact ⟨⟨ht, by omega⟩, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    have h1' := lt_trans hsr.1.1 hi; have h2' := lt_trans hsr.1.2 hi
    simp only [Bool.and_eq_true, beq_iff_eq, List.getElem?_eq_getElem h1',
      List.getElem?_eq_getElem h2'] at hb
    obtain ⟨ht, ha1, ha2⟩ := hb
    have hns := FormRec.shift_args_bin t₁.length f₁.length (Or.inr ht)
    have his' := FormRec.shift_args_bin t₁.length f₁.length (Or.inl (by omega))
    simp only [his'.1, his'.2, Nat.add_comm f₂[i].a1 f₁.length, Nat.add_comm f₂[i].a2 f₁.length,
      getElem?_append_right_shift _ _ _ h1', getElem?_append_right_shift _ _ _ h2',
      hns.1, hns.2, Bool.and_eq_true, beq_iff_eq, (FormRec.shift_meta _ _ _).2.2.1]
    exact ⟨ht, by omega, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    have h1' := lt_trans hsr.1.1 hi; have h2' := lt_trans hsr.1.2 hi
    simp only [Bool.and_eq_true, beq_iff_eq, List.getElem?_eq_getElem h1',
      List.getElem?_eq_getElem h2'] at hb
    obtain ⟨ht, ha1, ha2⟩ := hb
    have hns := FormRec.shift_args_bin t₁.length f₁.length (Or.inl ht)
    have his' := FormRec.shift_args_bin t₁.length f₁.length (Or.inr (by omega))
    simp only [his'.1, his'.2, Nat.add_comm f₂[i].a1 f₁.length, Nat.add_comm f₂[i].a2 f₁.length,
      getElem?_append_right_shift _ _ _ h1', getElem?_append_right_shift _ _ _ h2',
      hns.1, hns.2, Bool.and_eq_true, beq_iff_eq, (FormRec.shift_meta _ _ _).2.2.1]
    exact ⟨ht, by omega, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    have h1' := lt_trans hsr.1.1 hi
    simp only [Bool.and_eq_true, beq_iff_eq, List.getElem?_eq_getElem h1'] at hb
    obtain ⟨ht, ha1⟩ := hb
    have hns := FormRec.shift_args_quant t₁.length f₁.length (Or.inr ht)
    have his' := FormRec.shift_args_quant t₁.length f₁.length (Or.inl (by omega))
    simp only [his', Nat.add_comm f₂[i].a1 f₁.length, getElem?_append_right_shift _ _ _ h1',
      hns, Bool.and_eq_true, beq_iff_eq, (FormRec.shift_meta _ _ _).2.2.1]
    exact ⟨ht, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsr
    have h1' := lt_trans hsr.1.1 hi
    simp only [Bool.and_eq_true, beq_iff_eq, List.getElem?_eq_getElem h1'] at hb
    obtain ⟨ht, ha1⟩ := hb
    have hns := FormRec.shift_args_quant t₁.length f₁.length (Or.inl ht)
    have his' := FormRec.shift_args_quant t₁.length f₁.length (Or.inr (by omega))
    simp only [his', Nat.add_comm f₂[i].a1 f₁.length, getElem?_append_right_shift _ _ _ h1',
      hns, Bool.and_eq_true, beq_iff_eq, (FormRec.shift_meta _ _ _).2.2.1]
    exact ⟨ht, by omega⟩
  · cases hb

private lemma rwRecOk_append_left {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    {r₁ r₂ : List RwRec} (htok : ∀ i < t₁.length, termRecOk t₁ i = true)
    {e : ℕ} (he : e < r₁.length) (hok : rwRecOk t₁ f₁ r₁ e = true) :
    rwRecOk (t₁ ++ t₂) (f₁ ++ f₂) (r₁ ++ r₂) e = true := by
  simp only [rwRecOk, List.getElem?_eq_getElem he, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [rwRecOk, getElem?_append_left_of_lt _ _ he, List.getElem?_eq_getElem he]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append]
  obtain ⟨⟨⟨hk, hd⟩, ht⟩, hrest⟩ := hok
  refine ⟨⟨⟨hk, by omega⟩, ?_⟩, ?_⟩
  · by_cases hk0 : r₁[e].kind = 0
    · simp only [hk0, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
      rw [getElem?_append_left_of_lt _ _ ht.1]
      exact ⟨by omega, ht.2⟩
    · simp only [beq_iff_eq] at ht ⊢; exact ht
  · rcases his : r₁[e].isForm with _ | _ | _ <;> simp only [his] at hrest ⊢
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest ⊢
      obtain ⟨⟨hs, hdst⟩, hb⟩ := hrest
      rw [getElem?_append_left_of_lt _ _ hs, getElem?_append_left_of_lt _ _ hdst,
        List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hdst]
      rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hdst] at hb
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases htst : t₁[r₁[e].src].tag with _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htst] at hb ⊢
      · exact hb
      · exact hb
      · simp only [Bool.and_eq_true] at hb ⊢
        refine ⟨hb.1, ?_⟩
        have hb2 := hb.2
        rcases hkr : r₁[e].kind with _ | _ | _ | _ | _ <;> simp only [hkr] at hb2 ⊢
        · exact hb2
        · by_cases heq : t₁[r₁[e].src].a1 = r₁[e].depth
          · simp only [heq, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
            obtain ⟨ht4, hch⟩ := hb2
            have htd := htok r₁[e].dst hdst
            simp only [termRecOk, List.getElem?_eq_getElem hdst, ht4, Bool.and_eq_true,
              decide_eq_true_eq] at htd
            rw [getElem?_append_left_of_lt _ _ (lt_trans htd.1.1 hdst),
              getElem?_append_left_of_lt _ _ (lt_trans htd.1.2 hdst)]
            exact ⟨ht4, hch⟩
          · simp only [heq, beq_iff_eq, ↓reduceIte] at hb2 ⊢; exact hb2
        · exact hb2
        · exact hb2
        · exact hb2
      · exact hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
        obtain ⟨⟨⟨hte, hc1⟩, hc2⟩, hch⟩ := hb
        rw [getElem?_append_left_of_lt _ _ (lt_trans hc1 he),
          getElem?_append_left_of_lt _ _ (lt_trans hc2 he)]
        exact ⟨⟨⟨hte, hc1⟩, hc2⟩, hch⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
        obtain ⟨⟨⟨hte, hc1⟩, hc2⟩, hch⟩ := hb
        rw [getElem?_append_left_of_lt _ _ (lt_trans hc1 he),
          getElem?_append_left_of_lt _ _ (lt_trans hc2 he)]
        exact ⟨⟨⟨hte, hc1⟩, hc2⟩, hch⟩
      · exact hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest ⊢
      obtain ⟨⟨hs, hdst⟩, hb⟩ := hrest
      rw [getElem?_append_left_of_lt _ _ hs, getElem?_append_left_of_lt _ _ hdst,
        List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hdst]
      rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hdst] at hb
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [Bool.and_eq_true] at hb ⊢
      refine ⟨hb.1, ?_⟩
      have hb2 := hb.2
      rcases hfst : f₁[r₁[e].src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [hfst] at hb2 ⊢
      · exact hb2
      · exact hb2
      all_goals try (
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb2
        rw [getElem?_append_left_of_lt _ _ (lt_trans hc1 he),
          getElem?_append_left_of_lt _ _ (lt_trans hc2 he)]
        exact ⟨⟨hc1, hc2⟩, hch⟩)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb2
        rw [getElem?_append_left_of_lt _ _ (lt_trans hc1 he)]
        exact ⟨⟨hc1, hc2⟩, hch⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb2
        rw [getElem?_append_left_of_lt _ _ (lt_trans hc1 he)]
        exact ⟨⟨hc1, hc2⟩, hch⟩
      · exact hb2
    · exact hrest

private lemma RwRec.shift_meta (t₂ : List TermRec) (f₂ : List FormRec) (dt df dr : ℕ) (r : RwRec) :
    (r.shift t₂ f₂ dt df dr).isForm = r.isForm ∧
    (r.shift t₂ f₂ dt df dr).kind = r.kind ∧
    (r.shift t₂ f₂ dt df dr).depth = r.depth ∧
    (r.shift t₂ f₂ dt df dr).tIdx = (if r.kind == 0 then r.tIdx + dt else r.tIdx) ∧
    (r.shift t₂ f₂ dt df dr).src = r.src + (if r.isForm == 0 then dt else df) ∧
    (r.shift t₂ f₂ dt df dr).dst = r.dst + (if r.isForm == 0 then dt else df) := by
  unfold RwRec.shift; split_ifs <;> simp

private lemma rwRecOk_append_right {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    {r₁ r₂ : List RwRec} (htok : ∀ i < t₂.length, termRecOk t₂ i = true)
    {e : ℕ} (he : e < r₂.length) (hok : rwRecOk t₂ f₂ r₂ e = true) :
    rwRecOk (t₁ ++ t₂.map (TermRec.shift t₁.length))
      (f₁ ++ f₂.map (FormRec.shift t₁.length f₁.length))
      (r₁ ++ r₂.map (RwRec.shift t₂ f₂ t₁.length f₁.length r₁.length))
      (r₁.length + e) = true := by
  simp only [rwRecOk, List.getElem?_eq_getElem he, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [rwRecOk, getElem?_append_right_shift _ _ _ he]
  have rm := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[e]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_map,
    rm.1, rm.2.1, rm.2.2.1, rm.2.2.2.1, rm.2.2.2.2.1, rm.2.2.2.2.2]
  obtain ⟨⟨⟨hk, hd⟩, ht⟩, hrest⟩ := hok
  refine ⟨⟨⟨hk, by omega⟩, ?_⟩, ?_⟩
  · by_cases hk0 : r₂[e].kind = 0
    · simp only [hk0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
      rw [List.getElem?_eq_getElem ht.1] at ht
      simp only [Nat.add_comm r₂[e].tIdx t₁.length, getElem?_append_right_shift _ _ _ ht.1,
        (TermRec.shift_meta _ _).2.1]
      exact ⟨by omega, ht.2⟩
    · simp only [hk0, beq_iff_eq] at ht ⊢; exact ht
  · rcases his : r₂[e].isForm with _ | _ | _ <;> simp only [his] at hrest ⊢
    · simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest ⊢
      obtain ⟨⟨hs, hdst⟩, hb⟩ := hrest
      rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hdst] at hb
      have htsm := TermRec.shift_meta t₁.length t₂[r₂[e].src]
      have htdm := TermRec.shift_meta t₁.length t₂[r₂[e].dst]
      simp only [Nat.add_comm r₂[e].src t₁.length, Nat.add_comm r₂[e].dst t₁.length,
        getElem?_append_right_shift _ _ _ hs, getElem?_append_right_shift _ _ _ hdst, htsm.1]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases htst : t₂[r₂[e].src].tag with _ | _ | _ | _ | _ | _ | _ <;>
        simp only [htst] at hb ⊢
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, htst]
        rw [htdm.1, hc.1, hc.2]; exact hb
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, htst]
        rw [htdm.1, hc.1, hc.2]; exact hb
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, htst]
        rw [hc.1, hc.2]
        have ha1s : (t₂[r₂[e].src].shift t₁.length).a1 = t₂[r₂[e].src].a1 := by
          simp [TermRec.shift, htst]
        rw [ha1s]
        simp only [Bool.and_eq_true] at hb ⊢
        refine ⟨hb.1, ?_⟩
        have hb2 := hb.2
        rcases hkr : r₂[e].kind with _ | _ | _ | _ | _ <;> simp only [hkr] at hb2 ⊢
        · simp only [beq_self_eq_true, ↓reduceIte]
          by_cases hlt : t₂[r₂[e].src].a1 < r₂[e].depth
          · simp only [hlt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
            have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
              simp [TermRec.shift, hb2.1]
            rw [htdm.1, ha1d]; exact hb2
          · by_cases heq : t₂[r₂[e].src].a1 = r₂[e].depth
            · simp [heq] at hb2 ⊢; omega
            · simp only [hlt, heq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
              have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
                simp [TermRec.shift, hb2.1]
              rw [htdm.1, ha1d]; exact hb2
        · by_cases heq : t₂[r₂[e].src].a1 = r₂[e].depth
          · simp only [heq, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
            obtain ⟨ht4, hch⟩ := hb2
            have htd := htok r₂[e].dst hdst
            simp only [termRecOk, List.getElem?_eq_getElem hdst, ht4, Bool.and_eq_true,
              decide_eq_true_eq] at htd
            have h1' := lt_trans htd.1.1 hdst; have h2' := lt_trans htd.1.2 hdst
            rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hch
            have hds := TermRec.shift_args_bin t₁.length (Or.inl ht4)
            simp only [htdm.1, hds.1, hds.2, Nat.add_comm t₂[r₂[e].dst].a1 t₁.length,
              Nat.add_comm t₂[r₂[e].dst].a2 t₁.length,
              getElem?_append_right_shift _ _ _ h1', getElem?_append_right_shift _ _ _ h2',
              Bool.and_eq_true, beq_iff_eq] at hch ⊢
            have ha1_l : (t₂[t₂[r₂[e].dst].a1].shift t₁.length).a1 = t₂[t₂[r₂[e].dst].a1].a1 := by
              simp [TermRec.shift, hch.1.1]
            rw [(TermRec.shift_meta _ _).1, (TermRec.shift_meta _ _).1, ha1_l]
            exact ⟨ht4, hch⟩
          · simp only [heq, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hb2 ⊢
            have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
              simp [TermRec.shift, hb2.1]
            rw [htdm.1, ha1d]; exact hb2
        · simp only [Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
          have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
            simp [TermRec.shift, hb2.1.2]
          rw [htdm.1, ha1d]; exact hb2
        · simp only [Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
          have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
            simp [TermRec.shift, hb2.1.2]
          rw [htdm.1, ha1d]; exact hb2
        · omega
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, htst]
        rw [hc.1, hc.2]
        have ha1s : (t₂[r₂[e].src].shift t₁.length).a1 = t₂[r₂[e].src].a1 := by
          simp [TermRec.shift, htst]
        rw [ha1s]
        simp only [Bool.and_eq_true] at hb ⊢
        refine ⟨hb.1, ?_⟩
        have hb2 := hb.2
        rcases hkr : r₂[e].kind with _ | _ | _ | _ | _ <;> simp only [hkr] at hb2 ⊢
        · simp only [Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
          have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
            simp [TermRec.shift, hb2.1]
          rw [htdm.1, ha1d]; exact hb2
        · simp only [Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
          have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
            simp [TermRec.shift, hb2.1]
          rw [htdm.1, ha1d]; exact hb2
        · by_cases hz : t₂[r₂[e].src].a1 = 0
          · simp only [hz, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
            have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
              simp [TermRec.shift, hb2.1]
            rw [htdm.1, ha1d]; exact hb2
          · simp only [hz, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hb2 ⊢
            have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
              simp [TermRec.shift, hb2.1]
            rw [htdm.1, ha1d]; exact hb2
        · simp only [Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
          have ha1d : (t₂[r₂[e].dst].shift t₁.length).a1 = t₂[r₂[e].dst].a1 := by
            simp [TermRec.shift, hb2.1]
          rw [htdm.1, ha1d]; exact hb2
        · omega
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 + r₁.length ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 + r₁.length := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, htst]
        rw [hc.1, hc.2, htdm.1]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb ⊢
        obtain ⟨⟨⟨hteq, hc1⟩, hc2⟩, hch⟩ := hb
        have hc1' := lt_trans hc1 he; have hc2' := lt_trans hc2 he
        rw [List.getElem?_eq_getElem hc1', List.getElem?_eq_getElem hc2'] at hch
        have m1 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c1]
        have m2 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c2]
        have hss := TermRec.shift_args_bin t₁.length (Or.inl htst)
        have hds := TermRec.shift_args_bin t₁.length (Or.inl hteq)
        simp only [Nat.add_comm r₂[e].c1 r₁.length, Nat.add_comm r₂[e].c2 r₁.length,
          getElem?_append_right_shift _ _ _ hc1', getElem?_append_right_shift _ _ _ hc2',
          hss.1, hss.2, hds.1, hds.2, Bool.and_eq_true, beq_iff_eq, m1.1, m1.2.1, m1.2.2.1,
          m1.2.2.2.1, m1.2.2.2.2.1, m1.2.2.2.2.2, m2.1, m2.2.1, m2.2.2.1, m2.2.2.2.1,
          m2.2.2.2.2.1, m2.2.2.2.2.2] at hch ⊢
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, g⟩, h⟩, i'⟩, j⟩, k'⟩, l⟩, m⟩ := hch
        refine ⟨⟨⟨hteq, by omega⟩, by omega⟩, ?_⟩
        simp only [a, h, b, i', ↓reduceIte]
        by_cases hk0 : r₂[e].kind = 0 <;> simp [hk0] <;> omega
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 + r₁.length ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 + r₁.length := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, htst]
        rw [hc.1, hc.2, htdm.1]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb ⊢
        obtain ⟨⟨⟨hteq, hc1⟩, hc2⟩, hch⟩ := hb
        have hc1' := lt_trans hc1 he; have hc2' := lt_trans hc2 he
        rw [List.getElem?_eq_getElem hc1', List.getElem?_eq_getElem hc2'] at hch
        have m1 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c1]
        have m2 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c2]
        have hss := TermRec.shift_args_bin t₁.length (Or.inr htst)
        have hds := TermRec.shift_args_bin t₁.length (Or.inr hteq)
        simp only [Nat.add_comm r₂[e].c1 r₁.length, Nat.add_comm r₂[e].c2 r₁.length,
          getElem?_append_right_shift _ _ _ hc1', getElem?_append_right_shift _ _ _ hc2',
          hss.1, hss.2, hds.1, hds.2, Bool.and_eq_true, beq_iff_eq, m1.1, m1.2.1, m1.2.2.1,
          m1.2.2.2.1, m1.2.2.2.2.1, m1.2.2.2.2.2, m2.1, m2.2.1, m2.2.2.1, m2.2.2.2.1,
          m2.2.2.2.2.1, m2.2.2.2.2.2] at hch ⊢
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, g⟩, h⟩, i'⟩, j⟩, k'⟩, l⟩, m⟩ := hch
        refine ⟨⟨⟨hteq, by omega⟩, by omega⟩, ?_⟩
        simp only [a, h, b, i', ↓reduceIte]
        by_cases hk0 : r₂[e].kind = 0 <;> simp [hk0] <;> omega
      · exact hb
    · simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hrest ⊢
      obtain ⟨⟨hs, hdst⟩, hb⟩ := hrest
      rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hdst] at hb
      rw [Nat.add_comm r₂[e].src f₁.length, Nat.add_comm r₂[e].dst f₁.length,
        getElem?_append_right_shift _ _ _ hs, getElem?_append_right_shift _ _ _ hdst]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hfsm := FormRec.shift_meta t₁.length f₁.length f₂[r₂[e].src]
      have hfdm := FormRec.shift_meta t₁.length f₁.length f₂[r₂[e].dst]
      simp only [Bool.and_eq_true, beq_iff_eq, hfsm.1, hfsm.2.1, hfdm.1, hfdm.2.1] at hb ⊢
      obtain ⟨⟨hbv, hteq⟩, hb2⟩ := hb
      refine ⟨⟨hbv, hteq⟩, ?_⟩
      rcases hfst : f₂[r₂[e].src].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        simp only [hfst] at hb2 ⊢
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, hfst]
        rw [hc.1, hc.2]; exact hb2
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, hfst]
        rw [hc.1, hc.2]; exact hb2
      all_goals try (
        have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 + r₁.length ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 + r₁.length := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, hfst, Nat.reduceAdd]
        rw [hc.1, hc.2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb2
        have hc1' := lt_trans hc1 he; have hc2' := lt_trans hc2 he
        rw [List.getElem?_eq_getElem hc1', List.getElem?_eq_getElem hc2'] at hch
        have m1 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c1]
        have m2 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c2]
        simp only [Nat.add_comm r₂[e].c1 r₁.length, Nat.add_comm r₂[e].c2 r₁.length,
          getElem?_append_right_shift _ _ _ hc1', getElem?_append_right_shift _ _ _ hc2',
          Bool.and_eq_true, beq_iff_eq, m1.1, m1.2.1, m1.2.2.1, m1.2.2.2.1,
          m1.2.2.2.2.1, m1.2.2.2.2.2, m2.1, m2.2.1, m2.2.2.1, m2.2.2.2.1,
          m2.2.2.2.2.1, m2.2.2.2.2.2, FormRec.shift, hfst, hteq, Nat.zero_add, Nat.reduceAdd] at hch ⊢
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, g⟩, h⟩, i'⟩, j⟩, k'⟩, l⟩, m⟩ := hch
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [a, h, b, i']
        by_cases hk0 : r₂[e].kind = 0 <;> simp [hk0] <;> omega)
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 + r₁.length ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, hfst, Nat.reduceAdd]
        rw [hc.1, hc.2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb2
        have hc1' := lt_trans hc1 he
        rw [List.getElem?_eq_getElem hc1'] at hch
        have m1 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c1]
        have hs_q := FormRec.shift_args_quant (r := f₂[r₂[e].src]) t₁.length f₁.length (Or.inl (by omega))
        have hd_q := FormRec.shift_args_quant (r := f₂[r₂[e].dst]) t₁.length f₁.length (Or.inl (by omega))
        simp only [Nat.add_comm r₂[e].c1 r₁.length, getElem?_append_right_shift _ _ _ hc1',
          Bool.and_eq_true, beq_iff_eq, m1.1, m1.2.1, m1.2.2.1, m1.2.2.2.1,
          m1.2.2.2.2.1, m1.2.2.2.2.2, hs_q, hd_q] at hch ⊢
        obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, g⟩ := hch
        refine ⟨⟨by omega, beq_iff_eq.mp hc2⟩, ?_⟩
        simp only [a, b]
        by_cases hk0 : r₂[e].kind = 0 <;> simp [hk0] <;> omega
      · have hc : (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c1 = r₂[e].c1 + r₁.length ∧
            (r₂[e].shift t₂ f₂ t₁.length f₁.length r₁.length).c2 = r₂[e].c2 := by
          simp [RwRec.shift, his, List.getElem?_eq_getElem hs, hfst, Nat.reduceAdd]
        rw [hc.1, hc.2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
        obtain ⟨⟨hc1, hc2⟩, hch⟩ := hb2
        have hc1' := lt_trans hc1 he
        rw [List.getElem?_eq_getElem hc1'] at hch
        have m1 := RwRec.shift_meta t₂ f₂ t₁.length f₁.length r₁.length r₂[r₂[e].c1]
        have hs_q := FormRec.shift_args_quant (r := f₂[r₂[e].src]) t₁.length f₁.length (Or.inr (by omega))
        have hd_q := FormRec.shift_args_quant (r := f₂[r₂[e].dst]) t₁.length f₁.length (Or.inr (by omega))
        simp only [Nat.add_comm r₂[e].c1 r₁.length, getElem?_append_right_shift _ _ _ hc1',
          Bool.and_eq_true, beq_iff_eq, m1.1, m1.2.1, m1.2.2.1, m1.2.2.2.1,
          m1.2.2.2.2.1, m1.2.2.2.2.2, hs_q, hd_q] at hch ⊢
        obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, g⟩ := hch
        refine ⟨⟨by omega, beq_iff_eq.mp hc2⟩, ?_⟩
        simp only [a, b]
        by_cases hk0 : r₂[e].kind = 0 <;> simp [hk0] <;> omega
      · exact hb2
    · exact hrest

private lemma parseRecOk_append_left {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    {p₁ p₂ : List ParseRec} {j : ℕ} (hj : j < p₁.length) (hok : parseRecOk t₁ f₁ p₁ j = true) :
    parseRecOk (t₁ ++ t₂) (f₁ ++ f₂) (p₁ ++ p₂) j = true := by
  rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hok
  rw [parseRecOk_some (by rw [getElem?_append_left_of_lt _ _ hj, List.getElem?_eq_getElem hj])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append] at hok ⊢
  obtain ⟨⟨h1, h2⟩, hr⟩ := hok
  refine ⟨⟨h1, by omega⟩, ?_⟩
  rcases his : p₁[j].isForm with _ | _ | _ <;> simp only [his] at hr ⊢
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨hn, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ hn, List.getElem?_eq_getElem hn]
    rw [List.getElem?_eq_getElem hn] at hb
    refine ⟨by omega, ?_⟩
    rcases htk : p₁[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htk] at hb ⊢
    · exact hb
    · exact hb
    · exact hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [getElem?_append_left_of_lt _ _ hj1, List.getElem?_eq_getElem hj1]
      rw [List.getElem?_eq_getElem hj1] at hb2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
      obtain ⟨⟨hpf, hlt⟩, hb3⟩ := hb2
      rw [getElem?_append_left_of_lt _ _ hlt]
      exact ⟨by omega, ⟨hpf, by omega⟩, hb3⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [getElem?_append_left_of_lt _ _ hj1, List.getElem?_eq_getElem hj1]
      rw [List.getElem?_eq_getElem hj1] at hb2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
      obtain ⟨⟨hpf, hlt⟩, hb3⟩ := hb2
      rw [getElem?_append_left_of_lt _ _ hlt]
      exact ⟨by omega, ⟨hpf, by omega⟩, hb3⟩
    · exact hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [getElem?_append_left_of_lt _ _ hj1, List.getElem?_eq_getElem hj1]
      rw [List.getElem?_eq_getElem hj1] at hb2
      simp only [Bool.and_eq_true] at hb2 ⊢
      refine ⟨by omega, hb2.1, ?_⟩
      have hb3 := hb2.2
      cases htn : t₁[p₁[j + 1].node]? with
      | none => rw [htn] at hb3; cases hb3
      | some tn1 =>
        have hlt : p₁[j + 1].node < t₁.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at htn; cases htn
        rw [getElem?_append_left_of_lt _ _ hlt, htn]; rw [htn] at hb3; exact hb3
    · exact hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨hn, hb⟩ := hr
    rw [getElem?_append_left_of_lt _ _ hn, List.getElem?_eq_getElem hn]
    rw [List.getElem?_eq_getElem hn] at hb
    refine ⟨by omega, ?_⟩
    rcases htk : p₁[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htk] at hb ⊢
    all_goals try exact hb
    all_goals try (
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [getElem?_append_left_of_lt _ _ hj1, List.getElem?_eq_getElem hj1]
      rw [List.getElem?_eq_getElem hj1] at hb2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb2 ⊢
      obtain ⟨⟨hpf, hlt⟩, hb3⟩ := hb2
      rw [getElem?_append_left_of_lt _ _ hlt]
      exact ⟨by omega, ⟨hpf, by omega⟩, hb3⟩)
    all_goals (
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [getElem?_append_left_of_lt _ _ hj1]
      exact ⟨by omega, hb2⟩)
  · exact hr

private lemma parseRecOk_append_right {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    {p₁ p₂ : List ParseRec} {j : ℕ} (hj : j < p₂.length) (hok : parseRecOk t₂ f₂ p₂ j = true) :
    parseRecOk (t₁ ++ t₂.map (TermRec.shift t₁.length))
      (f₁ ++ f₂.map (FormRec.shift t₁.length f₁.length))
      (p₁ ++ p₂.map (ParseRec.shift t₁.length f₁.length p₁.length))
      (p₁.length + j) = true := by
  rw [parseRecOk_some (List.getElem?_eq_getElem hj)] at hok
  rw [parseRecOk_some (getElem?_append_right_shift _ _ _ hj)]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  simp only [ParseRec.shift, List.length_append, List.length_map] at hok ⊢
  obtain ⟨⟨h1, h2⟩, hr⟩ := hok
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases his : p₂[j].isForm with _ | _ | _ <;> simp only [his] at hr ⊢
  · simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨hn, hb⟩ := hr
    rw [List.getElem?_eq_getElem hn] at hb
    rw [Nat.add_comm p₂[j].node t₁.length, getElem?_append_right_shift _ _ _ hn]
    refine ⟨by omega, ?_⟩
    have htm := TermRec.shift_meta t₁.length t₂[p₂[j].node]
    rcases htk : p₂[j].tok with _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [htk] at hb ⊢
    · exact hb
    · rw [htm.1]; simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢; exact ⟨by omega, hb.2⟩
    · rw [htm.1]; simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢; exact ⟨by omega, hb.2⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [List.getElem?_eq_getElem hj1] at hb2
      rw [Nat.add_assoc, getElem?_append_right_shift _ _ _ hj1]
      simp only [ParseRec.shift, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2 ⊢
      obtain ⟨⟨hpf1, hlt⟩, hb3⟩ := hb2
      rw [List.getElem?_eq_getElem hlt] at hb3
      rw [Nat.add_comm p₂[j + 1].endPos p₁.length, getElem?_append_right_shift _ _ _ hlt]
      simp only [ParseRec.shift, hpf1, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq] at hb3 ⊢
      obtain ⟨⟨⟨⟨hpf2, he⟩, htn⟩, ha1⟩, ha2⟩ := hb3
      have hts := TermRec.shift_args_bin t₁.length (Or.inl (by omega))
      rw [htm.1, hts.1, hts.2, hpf2]; simp only [↓reduceIte]
      exact ⟨by omega, ⟨trivial, by omega⟩, ⟨⟨⟨⟨trivial, by omega⟩, htn⟩, by omega⟩, by omega⟩⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [List.getElem?_eq_getElem hj1] at hb2
      rw [Nat.add_assoc, getElem?_append_right_shift _ _ _ hj1]
      simp only [ParseRec.shift, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2 ⊢
      obtain ⟨⟨hpf1, hlt⟩, hb3⟩ := hb2
      rw [List.getElem?_eq_getElem hlt] at hb3
      rw [Nat.add_comm p₂[j + 1].endPos p₁.length, getElem?_append_right_shift _ _ _ hlt]
      simp only [ParseRec.shift, hpf1, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq] at hb3 ⊢
      obtain ⟨⟨⟨⟨hpf2, he⟩, htn⟩, ha1⟩, ha2⟩ := hb3
      have hts := TermRec.shift_args_bin t₁.length (Or.inr (by omega))
      rw [htm.1, hts.1, hts.2, hpf2]; simp only [↓reduceIte]
      exact ⟨by omega, ⟨trivial, by omega⟩, ⟨⟨⟨⟨trivial, by omega⟩, htn⟩, by omega⟩, by omega⟩⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢
      have ha1 : (t₂[p₂[j].node].shift t₁.length).a1 = t₂[p₂[j].node].a1 := by
        simp [TermRec.shift, hb.1.2]
      rw [htm.1, ha1]; exact ⟨⟨by omega, hb.1.2⟩, hb.2⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [List.getElem?_eq_getElem hj1] at hb2
      rw [Nat.add_assoc, getElem?_append_right_shift _ _ _ hj1]
      simp only [ParseRec.shift, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
      obtain ⟨⟨⟨hpf1, he⟩, htn⟩, hb3⟩ := hb2
      cases htn1 : t₂[p₂[j + 1].node]? with
      | none => rw [htn1] at hb3; cases hb3
      | some tn1 =>
        have hn1 : p₂[j + 1].node < t₂.length := by
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at htn1; cases htn1
        rw [htn1] at hb3
        have htn1_eq : t₂[p₂[j + 1].node] = tn1 := by
          have := List.getElem?_eq_getElem hn1; rw [htn1] at this; exact Option.some.inj this.symm
        simp only [hpf1, ↓reduceIte]
        rw [Nat.add_comm p₂[j + 1].node t₁.length, getElem?_append_right_shift _ _ _ hn1, htn1_eq]
        simp only [Bool.and_eq_true, beq_iff_eq] at hb3 ⊢
        have ha1 : (t₂[p₂[j].node].shift t₁.length).a1 = t₂[p₂[j].node].a1 := by
          simp [TermRec.shift, htn]
        have ha1' : (tn1.shift t₁.length).a1 = tn1.a1 := by simp [TermRec.shift, hb3.1]
        rw [htm.1, ha1, (TermRec.shift_meta _ _).1, ha1']
        exact ⟨by omega, ⟨⟨⟨trivial, by omega⟩, htn⟩, hb3⟩⟩
    · exact hb
  · simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hr ⊢
    obtain ⟨hn, hb⟩ := hr
    rw [List.getElem?_eq_getElem hn] at hb
    rw [Nat.add_comm p₂[j].node f₁.length, getElem?_append_right_shift _ _ _ hn]
    refine ⟨by omega, ?_⟩
    have hfm := FormRec.shift_meta t₁.length f₁.length f₂[p₂[j].node]
    rcases htk : p₂[j].tok with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [htk] at hb ⊢
    all_goals try exact hb
    · rw [hfm.1]; simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢; exact ⟨by omega, hb.2⟩
    · rw [hfm.1]; simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢; exact ⟨by omega, hb.2⟩
    all_goals first
    | (
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [List.getElem?_eq_getElem hj1] at hb2
      rw [Nat.add_assoc, getElem?_append_right_shift _ _ _ hj1]
      simp only [ParseRec.shift, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2 ⊢
      obtain ⟨⟨hpf1, hlt⟩, hb3⟩ := hb2
      rw [List.getElem?_eq_getElem hlt] at hb3
      rw [Nat.add_comm p₂[j + 1].endPos p₁.length, getElem?_append_right_shift _ _ _ hlt]
      simp only [ParseRec.shift, hpf1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb3 ⊢
      obtain ⟨⟨⟨⟨hpf2, he⟩, hfn⟩, ha1⟩, ha2⟩ := hb3
      have hfa := FormRec.shift_args_rel (r := f₂[p₂[j].node]) t₁.length f₁.length (by omega)
      rw [hfm.1, hfa.1, hfa.2, hpf2]; simp only [↓reduceIte]
      exact ⟨by omega, ⟨trivial, by omega⟩, ⟨⟨⟨⟨trivial, by omega⟩, hfn⟩, by omega⟩, by omega⟩⟩)
    | (
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [List.getElem?_eq_getElem hj1] at hb2
      rw [Nat.add_assoc, getElem?_append_right_shift _ _ _ hj1]
      simp only [ParseRec.shift, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2 ⊢
      obtain ⟨⟨hpf1, hlt⟩, hb3⟩ := hb2
      rw [List.getElem?_eq_getElem hlt] at hb3
      rw [Nat.add_comm p₂[j + 1].endPos p₁.length, getElem?_append_right_shift _ _ _ hlt]
      simp only [ParseRec.shift, hpf1, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true] at hb3 ⊢
      obtain ⟨⟨⟨⟨hpf2, he⟩, hfn⟩, ha1⟩, ha2⟩ := hb3
      have hfa := FormRec.shift_args_bin (r := f₂[p₂[j].node]) t₁.length f₁.length (by omega)
      rw [hfm.1, hfa.1, hfa.2, hpf2]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨by omega, ⟨trivial, by omega⟩, ⟨⟨⟨⟨trivial, by omega⟩, hfn⟩, by omega⟩, by omega⟩⟩)
    | (
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      obtain ⟨hj1, hb2⟩ := hb
      rw [List.getElem?_eq_getElem hj1] at hb2
      rw [Nat.add_assoc, getElem?_append_right_shift _ _ _ hj1]
      simp only [ParseRec.shift, Bool.and_eq_true, beq_iff_eq] at hb2 ⊢
      obtain ⟨⟨⟨hpf1, he⟩, hfn⟩, ha1⟩ := hb2
      have hfa := FormRec.shift_args_quant (r := f₂[p₂[j].node]) t₁.length f₁.length (by omega)
      rw [hfm.1, hfa, hpf1]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨by omega, ⟨⟨⟨trivial, by omega⟩, hfn⟩, by omega⟩⟩)
  · exact hr

private lemma parseSegTokens_append_left {p₁ p₂ : List ParseRec} {j : ℕ}
    (hj : j < p₁.length) (hend : p₁[j].endPos ≤ p₁.length) :
    parseSegTokens (p₁ ++ p₂) j = parseSegTokens p₁ j := by
  simp only [parseSegTokens, getElem?_append_left_of_lt _ _ hj, List.getElem?_eq_getElem hj]
  rw [List.drop_append, Nat.sub_eq_zero_of_le (le_of_lt hj), List.drop_zero,
    List.take_append, show p₁[j].endPos - j - (p₁.drop j).length = 0 by simp; omega,
    List.take_zero, List.append_nil]

private lemma parseSegTokens_append_right {p₁ p₂ : List ParseRec} {dt df : ℕ} {j : ℕ}
    (hj : j < p₂.length) :
    parseSegTokens (p₁ ++ p₂.map (ParseRec.shift dt df p₁.length)) (p₁.length + j) =
      parseSegTokens p₂ j := by
  simp only [parseSegTokens, getElem?_append_right_shift _ _ _ hj, List.getElem?_eq_getElem hj,
    ParseRec.shift]
  have hsub : p₂[j].endPos + p₁.length - (p₁.length + j) = p₂[j].endPos - j := by omega
  rw [hsub, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    Nat.add_sub_cancel_left, ← List.map_drop, ← List.map_take, List.map_map]
  rfl

private lemma unwrapImp_append_left {t₁ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₁.length, formStructOk t₁ f₁ i = true) {i : ℕ} (hi : i < f₁.length) :
    unwrapImp (f₁ ++ f₂) i = unwrapImp f₁ i := by
  simp only [unwrapImp, getElem?_append_left_of_lt _ _ hi, List.getElem?_eq_getElem hi]
  by_cases ht7 : f₁[i].tag = 7
  · have hok := hfok i hi
    simp only [formStructOk, List.getElem?_eq_getElem hi, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    simp only [ht7, beq_self_eq_true, ↓reduceIte,
      getElem?_append_left_of_lt _ _ (lt_trans hok.2.1.1 hi)]
  · simp [ht7]

private lemma unwrapImp_append_right {t₁ t₂ : List TermRec} {f₁ f₂ : List FormRec}
    (hfok : ∀ i < f₂.length, formStructOk t₂ f₂ i = true) {i : ℕ} (hi : i < f₂.length) :
    unwrapImp (f₁ ++ f₂.map (FormRec.shift t₁.length f₁.length)) (f₁.length + i) =
      (unwrapImp f₂ i).map (fun pq => (pq.1 + f₁.length, pq.2 + f₁.length)) := by
  simp only [unwrapImp, getElem?_append_right_shift _ _ _ hi, List.getElem?_eq_getElem hi]
  have hm := FormRec.shift_meta t₁.length f₁.length f₂[i]
  rw [hm.1]
  by_cases ht7 : f₂[i].tag = 7
  · have hok := hfok i hi
    simp only [formStructOk, List.getElem?_eq_getElem hi, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have hl1 := lt_trans hok.2.1.1 hi
    have hargs := FormRec.shift_args_bin t₁.length f₁.length (Or.inr ht7)
    simp only [ht7, beq_self_eq_true, ↓reduceIte, hargs.1, hargs.2,
      Nat.add_comm f₂[i].a1 f₁.length, getElem?_append_right_shift _ _ _ hl1,
      List.getElem?_eq_getElem hl1, Option.map_some, (FormRec.shift_meta _ _ _).2.2.1]
  · simp [ht7]

private lemma unwrapImp_lt {t : List TermRec} {f : List FormRec}
    (hfok : ∀ i < f.length, formStructOk t f i = true) {i p q : ℕ}
    (hi : i < f.length) (hu : unwrapImp f i = some (p, q)) : p < f.length ∧ q < f.length := by
  simp only [unwrapImp, List.getElem?_eq_getElem hi] at hu
  by_cases ht7 : f[i].tag = 7
  · simp only [ht7, beq_self_eq_true, ↓reduceIte] at hu
    have hok := hfok i hi
    simp only [formStructOk, List.getElem?_eq_getElem hi, ht7, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    have h1 := lt_trans hok.2.1.1 hi; have h2 := lt_trans hok.2.1.2 hi
    rw [List.getElem?_eq_getElem h1] at hu
    have hok1 := hfok f[i].a1 h1
    simp only [formStructOk, List.getElem?_eq_getElem h1, Bool.and_eq_true,
      decide_eq_true_eq] at hok1
    injection hu with hpair; cases hpair
    exact ⟨hok1.1.2, h2⟩
  · simp only [ht7, beq_iff_eq, ↓reduceIte] at hu; cases hu

private lemma stepRecOk_concatMP_left {restrict : Bool} {P₁ P₂ : PADAGProof}
    (hfok : ∀ i < P₁.forms.length, formStructOk P₁.terms P₁.forms i = true)
    (hpok : ∀ j < P₁.parse.length, parseRecOk P₁.terms P₁.forms P₁.parse j = true)
    {i : ℕ} (hi : i < P₁.steps.length) (hok : stepRecOk restrict P₁ i = true) :
    stepRecOk restrict (P₁.concatMP P₂) i = true := by
  have hst : (P₁.concatMP P₂).steps =
      P₁.steps ++ (P₂.steps.map (StepRec.shift P₁.forms.length P₁.rws.length
        P₁.steps.length P₁.parse.length) ++ _) := List.append_assoc _ _ _
  simp only [stepRecOk, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [stepRecOk, hst, getElem?_append_left_of_lt _ _ hi, List.getElem?_eq_getElem hi]
  obtain ⟨hf_lt, hbody⟩ := hok
  rw [List.getElem?_eq_getElem hf_lt] at hbody
  simp only [Bool.and_eq_true] at hbody
  simp only [PADAGProof.concatMP, getElem?_append_left_of_lt _ _ hf_lt,
    List.getElem?_eq_getElem hf_lt, Bool.and_eq_true, decide_eq_true_eq, List.length_append]
  refine ⟨by omega, hbody.1, ?_⟩
  have hr := hbody.2
  rcases hrule : P₁.steps[i].rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [hrule] at hr ⊢
  · exact hr
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_append_left hfok hf_lt]
    cases hu : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu] at hr; cases hr.2
    | some pq =>
      rcases pq with ⟨p, q⟩
      simp only [hu] at hr ⊢; have ⟨_, hq⟩ := unwrapImp_lt hfok hf_lt hu
      rw [unwrapImp_append_left hfok hq]; exact hr.2
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_append_left hfok hf_lt]
    cases hu : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu] at hr; cases hr.2
    | some lr =>
      rcases lr with ⟨l, r⟩
      simp only [hu] at hr ⊢; have ⟨hl, hr'⟩ := unwrapImp_lt hfok hf_lt hu
      rw [unwrapImp_append_left hfok hl, unwrapImp_append_left hfok hr']
      cases hu1 : unwrapImp P₁.forms l with
      | none => rw [hu1] at hr; cases hr.2
      | some p1qr =>
        cases hu2 : unwrapImp P₁.forms r with
        | none => rw [hu1, hu2] at hr; cases hr.2
        | some pqpr =>
          rcases p1qr with ⟨p1, qr⟩; rcases pqpr with ⟨pq, pr⟩
          simp only [hu1, hu2] at hr ⊢
          have ⟨_, hqr⟩ := unwrapImp_lt hfok hl hu1
          have ⟨hpq, hpr⟩ := unwrapImp_lt hfok hr' hu2
          rw [unwrapImp_append_left hfok hqr, unwrapImp_append_left hfok hpq,
            unwrapImp_append_left hfok hpr]
          exact hr.2
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_append_left hfok hf_lt]
    cases hu : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu] at hr; cases hr.2
    | some lr =>
      rcases lr with ⟨l, r⟩
      simp only [hu] at hr ⊢; have ⟨hl, hr'⟩ := unwrapImp_lt hfok hf_lt hu
      rw [unwrapImp_append_left hfok hl, unwrapImp_append_left hfok hr']
      cases hu1 : unwrapImp P₁.forms l with
      | none => rw [hu1] at hr; cases hr.2
      | some npnq =>
        cases hu2 : unwrapImp P₁.forms r with
        | none => rw [hu1, hu2] at hr; cases hr.2
        | some qp =>
          rcases npnq with ⟨np, nq⟩; rcases qp with ⟨q, p⟩
          simp only [hu1, hu2] at hr ⊢
          have ⟨hq, hp⟩ := unwrapImp_lt hfok hr' hu2
          rw [getElem?_append_left_of_lt _ _ hp, getElem?_append_left_of_lt _ _ hq]
          exact hr.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨ha2, ha1⟩, hb⟩ := hr
    rw [unwrapImp_append_left hfok hf_lt, getElem?_append_left_of_lt _ _ ha1]
    refine ⟨⟨ha2, by omega⟩, ?_⟩
    cases hu : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu] at hb; cases hb
    | some lr =>
      rcases lr with ⟨l, r⟩
      have ⟨hl, _⟩ := unwrapImp_lt hfok hf_lt hu
      cases hrw : P₁.rws[P₁.steps[i].a1]? with
      | none => rw [hu, hrw] at hb; cases hb
      | some rw0 => simp only [hu, hrw] at hb ⊢; rw [getElem?_append_left_of_lt _ _ hl]; exact hb
  · simp only [Bool.and_eq_true] at hr ⊢
    refine ⟨hr.1, ?_⟩
    rw [unwrapImp_append_left hfok hf_lt]
    cases hu : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu] at hr; cases hr.2
    | some lr =>
      rcases lr with ⟨l, r⟩
      simp only [hu] at hr ⊢; have ⟨hl, hr'⟩ := unwrapImp_lt hfok hf_lt hu
      rw [getElem?_append_left_of_lt _ _ hl, List.getElem?_eq_getElem hl,
        unwrapImp_append_left hfok hr']
      rw [List.getElem?_eq_getElem hl] at hr
      cases hu2 : unwrapImp P₁.forms r with
      | none => rw [hu2] at hr; cases hr.2
      | some apaq =>
        rcases apaq with ⟨ap, aq⟩
        simp only [hu2] at hr ⊢
        have ⟨hap, haq⟩ := unwrapImp_lt hfok hr' hu2
        simp only [Bool.and_eq_true, beq_iff_eq] at hr ⊢
        have hokl := hfok l hl
        simp only [formStructOk, List.getElem?_eq_getElem hl, hr.2.1, Bool.and_eq_true,
          decide_eq_true_eq] at hokl
        rw [unwrapImp_append_left hfok (lt_trans hokl.2.1.1 hl),
          getElem?_append_left_of_lt _ _ hap, getElem?_append_left_of_lt _ _ haq]
        exact hr.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨ha2, ha1⟩, hb⟩ := hr
    rw [unwrapImp_append_left hfok hf_lt, getElem?_append_left_of_lt _ _ ha1]
    refine ⟨⟨ha2, by omega⟩, ?_⟩
    cases hu : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu] at hb; cases hb
    | some lr =>
      rcases lr with ⟨l, r⟩
      have ⟨_, hr'⟩ := unwrapImp_lt hfok hf_lt hu
      cases hrw : P₁.rws[P₁.steps[i].a1]? with
      | none => rw [hu, hrw] at hb; cases hb
      | some rw0 => simp only [hu, hrw] at hb ⊢; rw [getElem?_append_left_of_lt _ _ hr']; exact hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
    have hp := hpok P₁.steps[i].a2 ha2
    rw [parseRecOk_some (List.getElem?_eq_getElem ha2)] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [getElem?_append_left_of_lt _ _ ha2, parseSegTokens_append_left ha2 hp.1.2]
    exact ⟨⟨ha1, by omega⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
    rw [unwrapImp_append_left hfok hf_lt, getElem?_append_left_of_lt _ _ ha1,
      getElem?_append_left_of_lt _ _ ha2]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    cases hu : unwrapImp P₁.forms P₁.steps[i].form with
    | none => rw [hu] at hb; cases hb
    | some p0r =>
      rcases p0r with ⟨p0, r⟩
      have ⟨_, hr'⟩ := unwrapImp_lt hfok hf_lt hu
      cases hrw0 : P₁.rws[P₁.steps[i].a1]? with
      | none => rw [hu, hrw0] at hb; cases hb
      | some rw0 =>
        cases hrwS : P₁.rws[P₁.steps[i].a2]? with
        | none => rw [hu, hrw0, hrwS] at hb; cases hb
        | some rwS =>
          simp only [hu, hrw0, hrwS] at hb ⊢; rw [unwrapImp_append_left hfok hr']
          cases hu2 : unwrapImp P₁.forms r with
          | none => rw [hu2] at hb; cases hb
          | some sc =>
            rcases sc with ⟨sa, ca⟩
            simp only [hu2] at hb ⊢; have ⟨hsa, hca⟩ := unwrapImp_lt hfok hr' hu2
            rw [getElem?_append_left_of_lt _ _ hsa, getElem?_append_left_of_lt _ _ hca,
              List.getElem?_eq_getElem hsa, List.getElem?_eq_getElem hca]
            rw [List.getElem?_eq_getElem hsa, List.getElem?_eq_getElem hca] at hb
            simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢
            obtain ⟨⟨htsa, htca⟩, hb2⟩ := hb
            have hok_sa := hfok sa hsa
            simp only [formStructOk, List.getElem?_eq_getElem hsa, htsa, Bool.and_eq_true,
              decide_eq_true_eq] at hok_sa
            have hok_ca := hfok ca hca
            simp only [formStructOk, List.getElem?_eq_getElem hca, htca, Bool.and_eq_true,
              decide_eq_true_eq] at hok_ca
            rw [unwrapImp_append_left hfok (lt_trans hok_sa.2.1.1 hsa),
              getElem?_append_left_of_lt _ _ (lt_trans hok_ca.2.1.1 hca)]
            cases htz : P₁.terms[rw0.tIdx]? with
            | none => cases hu3 : unwrapImp P₁.forms P₁.forms[sa].a1 <;> simp [hu3, htz] at hb2
            | some tz =>
              have htlt : rw0.tIdx < P₁.terms.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at htz; cases htz
              rw [getElem?_append_left_of_lt _ _ htlt, htz]; rw [htz] at hb2
              exact ⟨⟨htsa, htca⟩, hb2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
    have ha1' := lt_trans ha1 hi; have ha2' := lt_trans ha2 hi
    simp only [getElem?_append_left_of_lt _ _ ha1',
      getElem?_append_left_of_lt _ _ ha2', List.getElem?_eq_getElem ha1',
      List.getElem?_eq_getElem ha2'] at hb ⊢
    have hsf1 : P₁.steps[P₁.steps[i].a1].form < P₁.forms.length := by
      cases hu : unwrapImp P₁.forms P₁.steps[P₁.steps[i].a1].form with
      | none => rw [hu] at hb; cases hb
      | some _ =>
        by_contra hge
        have hge' : P₁.forms.length ≤ P₁.steps[P₁.steps[i].a1].form := by omega
        simp [unwrapImp, List.getElem?_eq_none hge'] at hu
    rw [unwrapImp_append_left hfok hsf1]
    exact ⟨⟨ha1, ha2⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
    simp only [getElem?_append_left_of_lt _ _ (lt_trans ha1 hi),
      getElem?_append_left_of_lt _ _ ha2]
    exact ⟨⟨ha1, by omega⟩, hb⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    obtain ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha31⟩, hb⟩ := hr
    have hp3 := hpok P₁.steps[i].a3 ha3
    have hp4 := hpok P₁.steps[i].a4 ha4
    have hp31 := hpok (P₁.steps[i].a3 + 1) ha31
    rw [parseRecOk_some (List.getElem?_eq_getElem ha3)] at hp3
    rw [parseRecOk_some (List.getElem?_eq_getElem ha4)] at hp4
    rw [parseRecOk_some (List.getElem?_eq_getElem ha31)] at hp31
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp3 hp4 hp31
    simp only [getElem?_append_left_of_lt _ _ (lt_trans ha1 hi),
      getElem?_append_left_of_lt _ _ (lt_trans ha2 hi),
      getElem?_append_left_of_lt _ _ ha3, getElem?_append_left_of_lt _ _ ha4,
      getElem?_append_left_of_lt _ _ ha31,
      List.getElem?_eq_getElem (lt_trans ha1 hi), List.getElem?_eq_getElem (lt_trans ha2 hi),
      List.getElem?_eq_getElem ha3, List.getElem?_eq_getElem ha4, List.getElem?_eq_getElem ha31]
    rw [List.getElem?_eq_getElem (lt_trans ha1 hi), List.getElem?_eq_getElem (lt_trans ha2 hi),
      List.getElem?_eq_getElem ha3, List.getElem?_eq_getElem ha4, List.getElem?_eq_getElem ha31] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hpl⟩, hb2⟩ := hb
    rw [getElem?_append_left_of_lt _ _ hpl, parseSegTokens_append_left ha31 hp31.1.2,
      parseSegTokens_append_left ha4 hp4.1.2]
    exact ⟨⟨⟨⟨⟨ha1, ha2⟩, by omega⟩, by omega⟩, by omega⟩,
      ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, by omega⟩, hb2⟩
  · exact hr

private lemma StepRec.shift_meta (df dr ds dp : ℕ) (s : StepRec) :
    (s.shift df dr ds dp).form = s.form + df ∧ (s.shift df dr ds dp).rule = s.rule := by
  rcases h : s.rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [StepRec.shift, h]

private lemma stepRecOk_concatMP_right {restrict : Bool} {P₁ P₂ : PADAGProof}
    (hfok : ∀ i < P₂.forms.length, formStructOk P₂.terms P₂.forms i = true)
    (hpok : ∀ j < P₂.parse.length, parseRecOk P₂.terms P₂.forms P₂.parse j = true)
    {i : ℕ} (hi : i < P₂.steps.length) (hok : stepRecOk restrict P₂ i = true) :
    stepRecOk restrict (P₁.concatMP P₂) (P₁.steps.length + i) = true := by
  have hgetS : (P₁.concatMP P₂).steps[P₁.steps.length + i]? =
      some (P₂.steps[i].shift P₁.forms.length P₁.rws.length P₁.steps.length P₁.parse.length) := by
    simp only [PADAGProof.concatMP, List.append_assoc]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some]
  simp only [stepRecOk, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hf_lt, hbody⟩ := hok
  rw [List.getElem?_eq_getElem hf_lt] at hbody
  simp only [Bool.and_eq_true] at hbody
  rw [stepRecOk, hgetS]
  have sm := StepRec.shift_meta P₁.forms.length P₁.rws.length P₁.steps.length P₁.parse.length
    P₂.steps[i]
  simp only [PADAGProof.concatMP, sm.1]
  have hadd : P₂.steps[i].form + P₁.forms.length = P₁.forms.length + P₂.steps[i].form :=
    Nat.add_comm _ _
  simp only [hadd, getElem?_append_right_shift _ _ _ hf_lt, (FormRec.shift_meta _ _ _).2.1,
    Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_map]
  refine ⟨by omega, ⟨hbody.1.1, ?_⟩, ?_⟩
  · rcases hrule : P₂.steps[i].rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [StepRec.shift, hrule] at hbody ⊢ <;> exact hbody.1.2
  · have hr := hbody.2
    rcases hrule : P₂.steps[i].rule with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [StepRec.shift, hrule] at hr ⊢
    · simp only [(FormRec.shift_meta _ _ _).1]; exact hr
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨hr.1, ?_⟩
      rw [unwrapImp_append_right hfok hf_lt]
      cases hu : unwrapImp P₂.forms P₂.steps[i].form with
      | none => rw [hu] at hr; cases hr.2
      | some pq =>
        rcases pq with ⟨p, q⟩
        simp only [hu, Option.map_some] at hr ⊢
        have ⟨_, hq⟩ := unwrapImp_lt hfok hf_lt hu
        simp only [Nat.add_comm q P₁.forms.length, unwrapImp_append_right hfok hq]
        cases hu2 : unwrapImp P₂.forms q with
        | none => rw [hu2] at hr; cases hr.2
        | some qp' =>
          rcases qp' with ⟨q', p'⟩
          simp only [hu2, Option.map_some, beq_iff_eq] at hr ⊢; omega
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨hr.1, ?_⟩
      rw [unwrapImp_append_right hfok hf_lt]
      cases hu : unwrapImp P₂.forms P₂.steps[i].form with
      | none => rw [hu] at hr; cases hr.2
      | some lr =>
        rcases lr with ⟨l, r⟩
        simp only [hu, Option.map_some] at hr ⊢
        have ⟨hl, hr'⟩ := unwrapImp_lt hfok hf_lt hu
        simp only [Nat.add_comm l P₁.forms.length, Nat.add_comm r P₁.forms.length,
          unwrapImp_append_right hfok hl, unwrapImp_append_right hfok hr']
        cases hu1 : unwrapImp P₂.forms l with
        | none => rw [hu1] at hr; cases hr.2
        | some p1qr =>
          cases hu2 : unwrapImp P₂.forms r with
          | none => rw [hu1, hu2] at hr; cases hr.2
          | some pqpr =>
            rcases p1qr with ⟨p1, qr⟩; rcases pqpr with ⟨pq, pr⟩
            simp only [hu1, hu2, Option.map_some] at hr ⊢
            have ⟨_, hqr⟩ := unwrapImp_lt hfok hl hu1
            have ⟨hpq, hpr⟩ := unwrapImp_lt hfok hr' hu2
            simp only [Nat.add_comm qr P₁.forms.length, Nat.add_comm pq P₁.forms.length,
              Nat.add_comm pr P₁.forms.length, unwrapImp_append_right hfok hqr,
              unwrapImp_append_right hfok hpq, unwrapImp_append_right hfok hpr]
            cases h3 : unwrapImp P₂.forms qr with
            | none => rw [h3] at hr; cases hr.2
            | some q1r1 =>
              cases h4 : unwrapImp P₂.forms pq with
              | none => rw [h3, h4] at hr; cases hr.2
              | some p2q2 =>
                cases h5 : unwrapImp P₂.forms pr with
                | none => rw [h3, h4, h5] at hr; cases hr.2
                | some p3r2 =>
                  rcases q1r1 with ⟨q1, r1⟩; rcases p2q2 with ⟨p2, q2⟩; rcases p3r2 with ⟨p3, r2⟩
                  simp only [h3, h4, h5, Option.map_some, Bool.and_eq_true, beq_iff_eq] at hr ⊢
                  omega
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨hr.1, ?_⟩
      rw [unwrapImp_append_right hfok hf_lt]
      cases hu : unwrapImp P₂.forms P₂.steps[i].form with
      | none => rw [hu] at hr; cases hr.2
      | some lr =>
        rcases lr with ⟨l, r⟩
        simp only [hu, Option.map_some] at hr ⊢
        have ⟨hl, hr'⟩ := unwrapImp_lt hfok hf_lt hu
        simp only [Nat.add_comm l P₁.forms.length, Nat.add_comm r P₁.forms.length,
          unwrapImp_append_right hfok hl, unwrapImp_append_right hfok hr']
        cases hu1 : unwrapImp P₂.forms l with
        | none => rw [hu1] at hr; cases hr.2
        | some npnq =>
          cases hu2 : unwrapImp P₂.forms r with
          | none => rw [hu1, hu2] at hr; cases hr.2
          | some qp =>
            rcases npnq with ⟨np, nq⟩; rcases qp with ⟨q, p⟩
            simp only [hu1, hu2, Option.map_some] at hr ⊢
            have ⟨hq, hp⟩ := unwrapImp_lt hfok hr' hu2
            simp only [Nat.add_comm q P₁.forms.length, Nat.add_comm p P₁.forms.length,
              getElem?_append_right_shift _ _ _ hp, getElem?_append_right_shift _ _ _ hq,
              (FormRec.shift_meta _ _ _).2.2.1]
            rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq] at hr
            simp only [Bool.and_eq_true, beq_iff_eq] at hr ⊢; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      obtain ⟨⟨ha2, ha1⟩, hb⟩ := hr
      rw [unwrapImp_append_right hfok hf_lt,
        Nat.add_comm P₂.steps[i].a1 P₁.rws.length, getElem?_append_right_shift _ _ _ ha1]
      rw [List.getElem?_eq_getElem ha1] at hb
      refine ⟨⟨ha2, by omega⟩, ?_⟩
      cases hu : unwrapImp P₂.forms P₂.steps[i].form with
      | none => rw [hu] at hb; cases hb
      | some lr =>
        rcases lr with ⟨l, r⟩
        simp only [hu, Option.map_some] at hb ⊢
        have ⟨hl, _⟩ := unwrapImp_lt hfok hf_lt hu
        rw [List.getElem?_eq_getElem hl] at hb
        simp only [Nat.add_comm l P₁.forms.length, getElem?_append_right_shift _ _ _ hl]
        have rm := RwRec.shift_meta P₂.terms P₂.forms P₁.terms.length P₁.forms.length
          P₁.rws.length P₂.rws[P₂.steps[i].a1]
        have fm := FormRec.shift_meta P₁.terms.length P₁.forms.length P₂.forms[l]
        simp only [Bool.and_eq_true, beq_iff_eq, rm.1, rm.2.1, rm.2.2.1, rm.2.2.2.2.1,
          rm.2.2.2.2.2, fm.1] at hb ⊢
        obtain ⟨⟨⟨⟨⟨ht8, hf1⟩, hk0⟩, hd0⟩, hsrc⟩, hdst⟩ := hb
        have hfls : (P₂.forms[l].shift P₁.terms.length P₁.forms.length).a1 =
            P₂.forms[l].a1 + P₁.forms.length := by
          simp [FormRec.shift, ht8]
        rw [hfls, hf1]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact ⟨⟨⟨⟨⟨ht8, trivial⟩, hk0⟩, hd0⟩, by omega⟩, by omega⟩
    · simp only [Bool.and_eq_true] at hr ⊢
      refine ⟨hr.1, ?_⟩
      rw [unwrapImp_append_right hfok hf_lt]
      cases hu : unwrapImp P₂.forms P₂.steps[i].form with
      | none => rw [hu] at hr; cases hr.2
      | some lr =>
        rcases lr with ⟨l, r⟩
        simp only [hu, Option.map_some] at hr ⊢
        have ⟨hl, hr'⟩ := unwrapImp_lt hfok hf_lt hu
        simp only [Nat.add_comm l P₁.forms.length, Nat.add_comm r P₁.forms.length,
          getElem?_append_right_shift _ _ _ hl, unwrapImp_append_right hfok hr']
        rw [List.getElem?_eq_getElem hl] at hr
        cases hu2 : unwrapImp P₂.forms r with
        | none => rw [hu2] at hr; cases hr.2
        | some apaq =>
          rcases apaq with ⟨ap, aq⟩
          simp only [hu2, Option.map_some] at hr ⊢
          have ⟨hap, haq⟩ := unwrapImp_lt hfok hr' hu2
          simp only [Bool.and_eq_true, beq_iff_eq] at hr ⊢
          have hokl := hfok l hl
          simp only [formStructOk, List.getElem?_eq_getElem hl, hr.2.1, Bool.and_eq_true,
            decide_eq_true_eq] at hokl
          have hfls : (P₂.forms[l].shift P₁.terms.length P₁.forms.length).a1 =
              P₂.forms[l].a1 + P₁.forms.length := by
            simp [FormRec.shift, hr.2.1]
          rw [(FormRec.shift_meta _ _ _).1, hfls, Nat.add_comm P₂.forms[l].a1 P₁.forms.length,
            unwrapImp_append_right hfok (lt_trans hokl.2.1.1 hl),
            Nat.add_comm ap P₁.forms.length, Nat.add_comm aq P₁.forms.length,
            getElem?_append_right_shift _ _ _ hap, getElem?_append_right_shift _ _ _ haq]
          rw [List.getElem?_eq_getElem hap, List.getElem?_eq_getElem haq] at hr
          refine ⟨hr.2.1, ?_⟩
          cases hu3 : unwrapImp P₂.forms P₂.forms[l].a1 with
          | none => rw [hu3] at hr; cases hr.2.2
          | some p1q1 =>
            rcases p1q1 with ⟨p1, q1⟩
            simp only [hu3, Option.map_some, Bool.and_eq_true, beq_iff_eq,
              (FormRec.shift_meta _ _ _).1] at hr ⊢
            obtain ⟨⟨⟨ht1, ht2⟩, ha1⟩, ha2⟩ := hr.2.2
            have h1s : (P₂.forms[ap].shift P₁.terms.length P₁.forms.length).a1 =
                P₂.forms[ap].a1 + P₁.forms.length := by
              simp [FormRec.shift, ht1]
            have h2s : (P₂.forms[aq].shift P₁.terms.length P₁.forms.length).a1 =
                P₂.forms[aq].a1 + P₁.forms.length := by
              simp [FormRec.shift, ht2]
            rw [h1s, h2s]; exact ⟨⟨⟨ht1, ht2⟩, by omega⟩, by omega⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      obtain ⟨⟨ha2, ha1⟩, hb⟩ := hr
      rw [unwrapImp_append_right hfok hf_lt,
        Nat.add_comm P₂.steps[i].a1 P₁.rws.length, getElem?_append_right_shift _ _ _ ha1]
      rw [List.getElem?_eq_getElem ha1] at hb
      refine ⟨⟨ha2, by omega⟩, ?_⟩
      cases hu : unwrapImp P₂.forms P₂.steps[i].form with
      | none => rw [hu] at hb; cases hb
      | some lr =>
        rcases lr with ⟨l, r⟩
        simp only [hu, Option.map_some] at hb ⊢
        have ⟨_, hr'⟩ := unwrapImp_lt hfok hf_lt hu
        rw [List.getElem?_eq_getElem hr'] at hb
        simp only [Nat.add_comm r P₁.forms.length, getElem?_append_right_shift _ _ _ hr']
        have rm := RwRec.shift_meta P₂.terms P₂.forms P₁.terms.length P₁.forms.length
          P₁.rws.length P₂.rws[P₂.steps[i].a1]
        have fm := FormRec.shift_meta P₁.terms.length P₁.forms.length P₂.forms[r]
        simp only [Bool.and_eq_true, beq_iff_eq, rm.1, rm.2.1, rm.2.2.1, rm.2.2.2.2.1,
          rm.2.2.2.2.2, fm.1] at hb ⊢
        obtain ⟨⟨⟨⟨⟨ht8, hf1⟩, hk3⟩, hd0⟩, hsrc⟩, hdst⟩ := hb
        have hfrs : (P₂.forms[r].shift P₁.terms.length P₁.forms.length).a1 =
            P₂.forms[r].a1 + P₁.forms.length := by
          simp [FormRec.shift, ht8]
        rw [hfrs, hf1]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact ⟨⟨⟨⟨⟨ht8, trivial⟩, hk3⟩, hd0⟩, by omega⟩, by omega⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
      rw [List.getElem?_eq_getElem ha2] at hb
      rw [Nat.add_comm P₂.steps[i].a2 P₁.parse.length, getElem?_append_right_shift _ _ _ ha2,
        parseSegTokens_append_right ha2]
      refine ⟨⟨ha1, by omega⟩, ?_⟩
      cases hax : paMinusAxioms[P₂.steps[i].a1]? with
      | none => rw [hax] at hb; cases hb
      | some ax =>
        rw [hax] at hb
        simp only [ParseRec.shift, Bool.and_eq_true, beq_iff_eq] at hb ⊢
        obtain ⟨⟨hf1, hnode⟩, hseg⟩ := hb
        simp only [hf1, Nat.succ_ne_zero, ↓reduceIte]
        exact ⟨⟨trivial, by omega⟩, hseg⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
      rw [unwrapImp_append_right hfok hf_lt,
        Nat.add_comm P₂.steps[i].a1 P₁.rws.length, Nat.add_comm P₂.steps[i].a2 P₁.rws.length,
        getElem?_append_right_shift _ _ _ ha1, getElem?_append_right_shift _ _ _ ha2]
      rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2] at hb
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      cases hu : unwrapImp P₂.forms P₂.steps[i].form with
      | none => rw [hu] at hb; cases hb
      | some p0r =>
        rcases p0r with ⟨p0, r⟩
        simp only [hu, Option.map_some] at hb ⊢
        have ⟨_, hr'⟩ := unwrapImp_lt hfok hf_lt hu
        simp only [Nat.add_comm r P₁.forms.length, unwrapImp_append_right hfok hr']
        cases hu2 : unwrapImp P₂.forms r with
        | none => rw [hu2] at hb; cases hb
        | some sc =>
          rcases sc with ⟨sa, ca⟩
          simp only [hu2, Option.map_some] at hb ⊢
          have ⟨hsa, hca⟩ := unwrapImp_lt hfok hr' hu2
          simp only [Nat.add_comm sa P₁.forms.length, Nat.add_comm ca P₁.forms.length,
            getElem?_append_right_shift _ _ _ hsa, getElem?_append_right_shift _ _ _ hca]
          rw [List.getElem?_eq_getElem hsa, List.getElem?_eq_getElem hca] at hb
          simp only [Bool.and_eq_true, beq_iff_eq, (FormRec.shift_meta _ _ _).1] at hb ⊢
          obtain ⟨⟨htsa, htca⟩, hb2⟩ := hb
          have hok_sa := hfok sa hsa
          simp only [formStructOk, List.getElem?_eq_getElem hsa, htsa, Bool.and_eq_true,
            decide_eq_true_eq] at hok_sa
          have hok_ca := hfok ca hca
          simp only [formStructOk, List.getElem?_eq_getElem hca, htca, Bool.and_eq_true,
            decide_eq_true_eq] at hok_ca
          have hsas : (P₂.forms[sa].shift P₁.terms.length P₁.forms.length).a1 =
              P₂.forms[sa].a1 + P₁.forms.length := by
            simp [FormRec.shift, htsa]
          have hcas : (P₂.forms[ca].shift P₁.terms.length P₁.forms.length).a1 =
              P₂.forms[ca].a1 + P₁.forms.length := by
            simp [FormRec.shift, htca]
          have rm0 := RwRec.shift_meta P₂.terms P₂.forms P₁.terms.length P₁.forms.length
            P₁.rws.length P₂.rws[P₂.steps[i].a1]
          have rmS := RwRec.shift_meta P₂.terms P₂.forms P₁.terms.length P₁.forms.length
            P₁.rws.length P₂.rws[P₂.steps[i].a2]
          rw [hsas, hcas, Nat.add_comm P₂.forms[sa].a1 P₁.forms.length,
            Nat.add_comm P₂.forms[ca].a1 P₁.forms.length,
            unwrapImp_append_right hfok (lt_trans hok_sa.2.1.1 hsa),
            getElem?_append_right_shift _ _ _ (lt_trans hok_ca.2.1.1 hca)]
          rw [List.getElem?_eq_getElem (lt_trans hok_ca.2.1.1 hca)] at hb2
          refine ⟨⟨htsa, htca⟩, ?_⟩
          cases hu3 : unwrapImp P₂.forms P₂.forms[sa].a1 with
          | none => rw [hu3] at hb2; cases hb2
          | some p1pS =>
            rcases p1pS with ⟨p1, pS⟩
            simp only [hu3, Option.map_some] at hb2 ⊢
            cases htz : P₂.terms[P₂.rws[P₂.steps[i].a1].tIdx]? with
            | none => rw [htz] at hb2; cases hb2
            | some tz =>
              have htz_lt : P₂.rws[P₂.steps[i].a1].tIdx < P₂.terms.length := by
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at htz; cases htz
              rw [htz] at hb2
              have htz_eq : P₂.terms[P₂.rws[P₂.steps[i].a1].tIdx] = tz := by
                have := List.getElem?_eq_getElem htz_lt
                rw [htz] at this; exact Option.some.inj this.symm
              simp only [Bool.and_eq_true, beq_iff_eq] at hb2
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := hb2
              rw [rm0.2.2.2.1]; simp only [h3, beq_self_eq_true, ↓reduceIte]
              rw [Nat.add_comm P₂.rws[P₂.steps[i].a1].tIdx P₁.terms.length,
                getElem?_append_right_shift _ _ _ htz_lt, htz_eq]
              simp only [Bool.and_eq_true, beq_iff_eq, rm0.1, rm0.2.1, rm0.2.2.1,
                rm0.2.2.2.2.1, rm0.2.2.2.2.2, rmS.1, rmS.2.1, rmS.2.2.1, rmS.2.2.2.2.1,
                rmS.2.2.2.2.2, (TermRec.shift_meta _ _).1, (FormRec.shift_meta _ _ _).2.2.2.1,
                h2, h3, h8, h9, Nat.succ_ne_zero, ↓reduceIte]
              exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, trivial⟩, trivial⟩, h4⟩, h5⟩, by omega⟩, by omega⟩,
                trivial⟩, trivial⟩, h10⟩, by omega⟩, by omega⟩, h13⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
      have ha1' := lt_trans ha1 hi; have ha2' := lt_trans ha2 hi
      simp only [List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem ha2'] at hb
      have hsf1 : P₂.steps[P₂.steps[i].a1].form < P₂.forms.length := by
        cases hu : unwrapImp P₂.forms P₂.steps[P₂.steps[i].a1].form with
        | none => rw [hu] at hb; cases hb
        | some _ =>
          by_contra hge
          have hge' : P₂.forms.length ≤ P₂.steps[P₂.steps[i].a1].form := by omega
          simp [unwrapImp, List.getElem?_eq_none hge'] at hu
      simp only [Nat.add_comm P₂.steps[i].a1 P₁.steps.length,
        Nat.add_comm P₂.steps[i].a2 P₁.steps.length,
        getElem?_append_mid_shift _ _ _ _ ha1', getElem?_append_mid_shift _ _ _ _ ha2',
        (StepRec.shift_meta _ _ _ _ _).1,
        Nat.add_comm P₂.steps[P₂.steps[i].a1].form P₁.forms.length,
        unwrapImp_append_right hfok hsf1]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      cases hu : unwrapImp P₂.forms P₂.steps[P₂.steps[i].a1].form with
      | none => rw [hu] at hb; cases hb
      | some pq =>
        rcases pq with ⟨p, q⟩
        simp only [hu, Option.map_some, Bool.and_eq_true, beq_iff_eq] at hb ⊢; omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      obtain ⟨⟨ha1, ha2⟩, hb⟩ := hr
      have ha1' := lt_trans ha1 hi
      rw [List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem ha2] at hb
      have rm := RwRec.shift_meta P₂.terms P₂.forms P₁.terms.length P₁.forms.length
        P₁.rws.length P₂.rws[P₂.steps[i].a2]
      simp only [Nat.add_comm P₂.steps[i].a1 P₁.steps.length,
        getElem?_append_mid_shift _ _ _ _ ha1',
        Nat.add_comm P₂.steps[i].a2 P₁.rws.length, getElem?_append_right_shift _ _ _ ha2,
        Bool.and_eq_true, beq_iff_eq, (FormRec.shift_meta _ _ _).1,
        (StepRec.shift_meta _ _ _ _ _).1, rm.1, rm.2.1, rm.2.2.1, rm.2.2.2.2.1, rm.2.2.2.2.2] at hb ⊢
      obtain ⟨⟨⟨⟨⟨ht8, hf1⟩, hk2⟩, hd0⟩, hsrc⟩, hdst⟩ := hb
      have hfs := FormRec.shift_args_quant (r := P₂.forms[P₂.steps[i].form])
        P₁.terms.length P₁.forms.length (Or.inl ht8)
      rw [hfs, hf1]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨⟨by omega, by omega⟩, ⟨⟨⟨⟨⟨ht8, trivial⟩, hk2⟩, hd0⟩, by omega⟩, by omega⟩⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      obtain ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha31⟩, hb⟩ := hr
      have ha1' := lt_trans ha1 hi; have ha2' := lt_trans ha2 hi
      rw [List.getElem?_eq_getElem ha1', List.getElem?_eq_getElem ha2',
        List.getElem?_eq_getElem ha3, List.getElem?_eq_getElem ha4,
        List.getElem?_eq_getElem ha31] at hb
      have ha31_eq : P₁.parse.length + P₂.steps[i].a3 + 1 =
          P₁.parse.length + (P₂.steps[i].a3 + 1) := Nat.add_assoc _ _ _
      simp only [Nat.add_comm P₂.steps[i].a1 P₁.steps.length,
        Nat.add_comm P₂.steps[i].a2 P₁.steps.length,
        getElem?_append_mid_shift _ _ _ _ ha1', getElem?_append_mid_shift _ _ _ _ ha2',
        Nat.add_comm P₂.steps[i].a3 P₁.parse.length, Nat.add_comm P₂.steps[i].a4 P₁.parse.length,
        getElem?_append_right_shift _ _ _ ha3, getElem?_append_right_shift _ _ _ ha4,
        ha31_eq, getElem?_append_right_shift _ _ _ ha31,
        ParseRec.shift, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        (StepRec.shift_meta _ _ _ _ _).1] at hb ⊢
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hpl⟩, hb2⟩ := hb
      rw [List.getElem?_eq_getElem hpl] at hb2
      rw [Nat.add_comm P₂.parse[P₂.steps[i].a3 + 1].endPos P₁.parse.length,
        getElem?_append_right_shift _ _ _ hpl,
        parseSegTokens_append_right ha31, parseSegTokens_append_right ha4]
      simp only [ParseRec.shift, Bool.and_eq_true, beq_iff_eq, h1, h4, Nat.succ_ne_zero,
        ↓reduceIte] at hb2 ⊢
      obtain ⟨hrn, hseg⟩ := hb2
      have hpimp_ok := hpok P₂.steps[i].a3 ha3
      rw [parseRecOk_some (List.getElem?_eq_getElem ha3), h1] at hpimp_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpimp_ok
      have hfn_lt := hpimp_ok.2.1
      have hpimp_b := hpimp_ok.2.2
      rw [List.getElem?_eq_getElem hfn_lt, h3] at hpimp_b
      simp only [TOK_OR, Bool.and_eq_true, decide_eq_true_eq,
        List.getElem?_eq_getElem ha31, List.getElem?_eq_getElem hpl, beq_iff_eq] at hpimp_b
      have hpr_f : P₂.parse[P₂.parse[P₂.steps[i].a3 + 1].endPos].isForm = 1 := hpimp_b.2.2.1.1.1.1
      simp only [hpr_f, Nat.succ_ne_zero, ↓reduceIte]
      exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
        ⟨⟨⟨⟨⟨⟨trivial, by omega⟩, h3⟩, trivial⟩, by omega⟩, by omega⟩, by omega, hseg⟩⟩
    · exact hr

/-- Ex Falso Quodlibet at zero length overhead: any valid DAG proof of `⊥` proves every `σ`. -/
theorem checkDAGCore_efq {restrict : Bool} {P : PADAGProof} {σ : ArithmeticSentence}
    (h : checkDAGCore restrict P ⊥ = true) :
    checkDAGCore restrict P σ = true := by
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hc⟩, ht⟩, hf⟩, hn⟩, hr⟩, hrw⟩, hp⟩, hst⟩, hlast⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hc⟩, ht⟩, hf⟩, hn⟩, hr⟩, hrw⟩, hp⟩, hst⟩, ?_⟩
  have hs_lt : P.steps.length - 1 < P.steps.length := by omega
  simp only [List.getElem?_eq_getElem hs_lt, List.getElem?_eq_getElem hc, Bool.or_eq_true] at hlast ⊢
  rcases hlast with hbot | hnorm
  · exact Or.inl hbot
  · left
    simp only [Bool.and_eq_true, beq_iff_eq] at hnorm
    obtain ⟨⟨hpf, hnode⟩, hseg⟩ := hnorm
    have hp_ok := hp P.conclP hc
    rw [parseRecOk_some (List.getElem?_eq_getElem hc), hpf] at hp_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
    obtain ⟨⟨hp_lt, _⟩, hp_nlt, hp_b⟩ := hp_ok
    have hp_tok : P.parse[P.conclP].tok = TOK_FALSUM := by
      have hcons := parseSegTokens_eq_cons_of_lt hc hp_lt
      rw [hseg] at hcons
      change [TOK_FALSUM] = P.parse[P.conclP].tok :: _ at hcons
      exact (List.cons.inj hcons).1.symm
    rw [List.getElem?_eq_getElem hp_nlt, hp_tok] at hp_b
    simp only [TOK_FALSUM, Bool.and_eq_true, beq_iff_eq] at hp_b
    rw [← hnode, List.getElem?_eq_getElem hp_nlt, beq_iff_eq]
    exact hp_b.2

theorem proofSearchPA_efq {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchPA k ⊥ = true) : proofSearchPA k σ = true := by
  obtain ⟨P, hlen, hchk⟩ := (proofSearchPA_iff_exists k ⊥).mp h
  exact (proofSearchPA_iff_exists k σ).mpr ⟨P, hlen, checkDAGCore_efq hchk⟩

theorem proofSearchISigma1_efq {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchISigma1 k ⊥ = true) : proofSearchISigma1 k σ = true := by
  obtain ⟨P, hlen, hchk⟩ := (proofSearchISigma1_iff_exists k ⊥).mp h
  exact (proofSearchISigma1_iff_exists k σ).mpr ⟨P, hlen, checkDAGCore_efq hchk⟩

theorem checkDAGCore_mp_exists {restrict : Bool} {P₁ P₂ : PADAGProof} {φ ψ : ArithmeticSentence}
    (h₁ : checkDAGCore restrict P₁ (φ 🡒 ψ) = true)
    (h₂ : checkDAGCore restrict P₂ φ = true) :
    ∃ P' : PADAGProof, dagProofLen P' ≤ dagProofLen P₁ + dagProofLen P₂ + 1 ∧
      checkDAGCore restrict P' ψ = true := by
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h₁ h₂
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1s, h1c⟩, h1t⟩, h1f⟩, h1n⟩, h1r⟩, h1rw⟩, h1p⟩, h1st⟩, h1last⟩ := h₁
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2s, h2c⟩, h2t⟩, h2f⟩, h2n⟩, h2r⟩, h2rw⟩, h2p⟩, h2st⟩, h2last⟩ := h₂
  have h1s_lt : P₁.steps.length - 1 < P₁.steps.length := by omega
  have h2s_lt : P₂.steps.length - 1 < P₂.steps.length := by omega
  simp only [List.getElem?_eq_getElem h1s_lt, List.getElem?_eq_getElem h1c,
    Bool.or_eq_true] at h1last
  simp only [List.getElem?_eq_getElem h2s_lt, List.getElem?_eq_getElem h2c,
    Bool.or_eq_true] at h2last
  rcases h1last with h1bot | h1norm
  · refine ⟨P₁, by omega, ?_⟩
    simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1s, h1c⟩, h1t⟩, h1f⟩, h1n⟩, h1r⟩, h1rw⟩, h1p⟩, h1st⟩, ?_⟩
    simp only [List.getElem?_eq_getElem h1s_lt, List.getElem?_eq_getElem h1c, Bool.or_eq_true]
    exact Or.inl h1bot
  rcases h2last with h2bot | h2norm
  · refine ⟨P₂, by omega, ?_⟩
    simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2s, h2c⟩, h2t⟩, h2f⟩, h2n⟩, h2r⟩, h2rw⟩, h2p⟩, h2st⟩, ?_⟩
    simp only [List.getElem?_eq_getElem h2s_lt, List.getElem?_eq_getElem h2c, Bool.or_eq_true]
    exact Or.inl h2bot
  refine ⟨P₁.concatMP P₂, by rw [dagProofLen_concatMP], ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h1norm h2norm
  obtain ⟨⟨hp1f, hp1node⟩, hp1seg⟩ := h1norm
  obtain ⟨⟨hp2f, hp2node⟩, hp2seg⟩ := h2norm
  -- Inspect `P₁.parse[P₁.conclP]` to extract `pL` (`∼φ`) and `pR` (`ψ`)
  have hp1_ok := h1p P₁.conclP h1c
  rw [parseRecOk_some (List.getElem?_eq_getElem h1c), hp1f] at hp1_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1_ok
  obtain ⟨⟨hp1_lt, hp1_end⟩, hp1_nlt, hp1_b⟩ := hp1_ok
  have hp1_tok : P₁.parse[P₁.conclP].tok = TOK_OR := by
    have hcons := parseSegTokens_eq_cons_of_lt h1c hp1_lt
    rw [hp1seg] at hcons
    change TOK_OR :: (toksOfForm (∼φ) ++ toksOfForm ψ) = P₁.parse[P₁.conclP].tok :: _ at hcons
    exact (List.cons.inj hcons).1.symm
  rw [List.getElem?_eq_getElem hp1_nlt, hp1_tok] at hp1_b
  simp only [TOK_OR, Bool.and_eq_true, decide_eq_true_eq] at hp1_b
  obtain ⟨hpl_lt, hp1_b2⟩ := hp1_b
  rw [List.getElem?_eq_getElem hpl_lt] at hp1_b2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp1_b2
  obtain ⟨⟨hpl_f, hpr_lt⟩, hp1_b3⟩ := hp1_b2
  rw [List.getElem?_eq_getElem hpr_lt] at hp1_b3
  simp only [Bool.and_eq_true, beq_iff_eq] at hp1_b3
  obtain ⟨⟨⟨⟨hpr_f, hpr_end⟩, hp1_tag⟩, hp1_a1⟩, hp1_a2⟩ := hp1_b3
  -- Split `parseSegTokens P₁.parse P₁.conclP = TOK_OR :: (toksOfForm (∼φ) ++ toksOfForm ψ)`
  have hdrop1 : (P₁.parse.drop P₁.conclP).map ParseRec.tok =
      (TOK_OR :: (toksOfForm (∼φ) ++ toksOfForm ψ)) ++
        (P₁.parse.drop P₁.parse[P₁.conclP].endPos).map ParseRec.tok := by
    have hsp : P₁.parse.drop P₁.conclP =
        (P₁.parse.drop P₁.conclP).take (P₁.parse[P₁.conclP].endPos - P₁.conclP) ++
        P₁.parse.drop P₁.parse[P₁.conclP].endPos := by
      conv_lhs => rw [← List.take_append_drop (P₁.parse[P₁.conclP].endPos - P₁.conclP) (P₁.parse.drop P₁.conclP)]
      rw [List.drop_drop, show P₁.conclP + (P₁.parse[P₁.conclP].endPos - P₁.conclP) =
        P₁.parse[P₁.conclP].endPos by omega]
    rw [hsp, List.map_append]
    simp only [parseSegTokens, List.getElem?_eq_getElem h1c] at hp1seg
    rw [hp1seg]; rfl
  have hdropL : (P₁.parse.drop (P₁.conclP + 1)).map ParseRec.tok =
      toksOfForm (∼φ) ++ (toksOfForm ψ ++
        (P₁.parse.drop P₁.parse[P₁.conclP].endPos).map ParseRec.tok) := by
    have h1 := List.drop_eq_getElem_cons h1c
    rw [h1, List.map_cons, List.cons_append, List.append_assoc] at hdrop1
    exact (List.cons.inj hdrop1).2
  obtain ⟨hpl_end, _, _⟩ := parseSeg_form_prefix_sound (V := ℕ) h1t h1f h1p (∼φ) hpl_lt hpl_f hdropL
  have hsegL : parseSegTokens P₁.parse (P₁.conclP + 1) = toksOfForm (∼φ) := by
    simp only [parseSegTokens, List.getElem?_eq_getElem hpl_lt, hpl_end, Nat.add_sub_cancel_left]
    rw [List.map_take, hdropL, List.take_left]
  have hdropR : (P₁.parse.drop P₁.parse[P₁.conclP + 1].endPos).map ParseRec.tok =
      toksOfForm ψ ++ (P₁.parse.drop P₁.parse[P₁.conclP].endPos).map ParseRec.tok := by
    rw [hpl_end, ← List.drop_drop, List.map_drop, hdropL, List.drop_left]
  obtain ⟨hpr_end', hpr_nlt, _⟩ := parseSeg_form_prefix_sound (V := ℕ) h1t h1f h1p ψ hpr_lt hpr_f hdropR
  have hsegR : parseSegTokens P₁.parse P₁.parse[P₁.conclP + 1].endPos = toksOfForm ψ := by
    simp only [parseSegTokens, List.getElem?_eq_getElem hpr_lt, hpr_end', Nat.add_sub_cancel_left]
    rw [List.map_take, hdropR, List.take_left]
  -- `pR.node` has `bv = 0` since `pImp.node = sLast₁.form` has `bv = 0` and tag 7
  have hst1_last := h1st (P₁.steps.length - 1) h1s_lt
  simp only [stepRecOk, List.getElem?_eq_getElem h1s_lt, Bool.and_eq_true,
    decide_eq_true_eq] at hst1_last
  rw [← hp1node, List.getElem?_eq_getElem hp1_nlt] at hst1_last
  simp only [Bool.and_eq_true, beq_iff_eq] at hst1_last
  have hp1_bv0 : P₁.forms[P₁.parse[P₁.conclP].node].bv = 0 := hst1_last.2.1.1
  have hf_imp := h1f P₁.parse[P₁.conclP].node hp1_nlt
  simp only [formStructOk, List.getElem?_eq_getElem hp1_nlt, hp1_tag, Bool.and_eq_true,
    decide_eq_true_eq] at hf_imp
  have hpr_bv0 : P₁.forms[P₁.parse[P₁.parse[P₁.conclP + 1].endPos].node].bv = 0 := by
    have hb := hf_imp.2.2
    rw [hp1_a1, hp1_a2, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem hpr_nlt] at hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    omega
  -- Check `checkDAGCore` on `P₁.concatMP P₂`
  simp only [checkDAGCore, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have hconclP : (P₁.concatMP P₂).conclP = P₁.parse[P₁.conclP + 1].endPos := by
    simp [PADAGProof.concatMP, List.getElem?_eq_getElem hpl_lt]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [PADAGProof.concatMP]
  · rw [hconclP]; simp only [PADAGProof.concatMP, List.length_append, List.length_map]; omega
  · intro i hi
    simp only [PADAGProof.concatMP, List.length_append, List.length_map] at hi ⊢
    by_cases hlt : i < P₁.terms.length
    · exact termRecOk_append_left hlt (h1t i hlt)
    · have hi' : i - P₁.terms.length < P₂.terms.length := by omega
      have heq : P₁.terms.length + (i - P₁.terms.length) = i := by omega
      rw [← heq]; exact termRecOk_append_right hi' (h2t _ hi')
  · intro i hi
    simp only [PADAGProof.concatMP, List.length_append, List.length_map] at hi ⊢
    by_cases hlt : i < P₁.forms.length
    · exact formStructOk_append_left h1f hlt
    · have hi' : i - P₁.forms.length < P₂.forms.length := by omega
      have heq : P₁.forms.length + (i - P₁.forms.length) = i := by omega
      rw [← heq]; exact formStructOk_append_right h2f hi'
  · intro i hi
    simp only [PADAGProof.concatMP, List.length_append, List.length_map] at hi ⊢
    by_cases hlt : i < P₁.forms.length
    · exact formNegOk_append_left h1f hlt (h1n i hlt)
    · have hi' : i - P₁.forms.length < P₂.forms.length := by omega
      have heq : P₁.forms.length + (i - P₁.forms.length) = i := by omega
      rw [← heq]; exact formNegOk_append_right h2f hi' (h2n _ hi')
  · cases restrict
    · simp
    · simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, PADAGProof.concatMP, List.mem_append, List.mem_map] at h1r h2r ⊢
      rintro f (hf1 | ⟨f2, hf2, rfl⟩)
      · exact h1r f hf1
      · have hm := FormRec.shift_meta P₁.terms.length P₁.forms.length f2
        rw [hm.2.2.2.1, hm.2.2.2.2]; exact h2r f2 hf2
  · intro e he
    simp only [PADAGProof.concatMP, List.length_append, List.length_map] at he ⊢
    by_cases hlt : e < P₁.rws.length
    · exact rwRecOk_append_left h1t hlt (h1rw e hlt)
    · have he' : e - P₁.rws.length < P₂.rws.length := by omega
      have heq : P₁.rws.length + (e - P₁.rws.length) = e := by omega
      rw [← heq]; exact rwRecOk_append_right h2t he' (h2rw _ he')
  · intro j hj
    simp only [PADAGProof.concatMP, List.length_append, List.length_map] at hj ⊢
    by_cases hlt : j < P₁.parse.length
    · exact parseRecOk_append_left hlt (h1p j hlt)
    · have hj' : j - P₁.parse.length < P₂.parse.length := by omega
      have heq : P₁.parse.length + (j - P₁.parse.length) = j := by omega
      rw [← heq]; exact parseRecOk_append_right hj' (h2p _ hj')
  · intro i hi
    simp only [PADAGProof.concatMP, List.length_append, List.length_map,
      List.length_singleton] at hi
    by_cases hlt1 : i < P₁.steps.length
    · exact stepRecOk_concatMP_left h1f h1p hlt1 (h1st i hlt1)
    · by_cases hlt2 : i < P₁.steps.length + P₂.steps.length
      · have hi' : i - P₁.steps.length < P₂.steps.length := by omega
        have heq : P₁.steps.length + (i - P₁.steps.length) = i := by omega
        rw [← heq]; exact stepRecOk_concatMP_right h2f h2p hi' (h2st _ hi')
      · have hi_last : i = P₁.steps.length + P₂.steps.length := by omega
        subst hi_last
        have hget_last : (P₁.concatMP P₂).steps[P₁.steps.length + P₂.steps.length]? =
            some (StepRec.mk P₁.parse[P₁.parse[P₁.conclP + 1].endPos].node 11
              (P₁.steps.length - 1) (P₁.steps.length + P₂.steps.length - 1)
              P₁.conclP (P₁.parse.length + P₂.conclP)) := by
          simp only [PADAGProof.concatMP, List.getElem?_eq_getElem hpl_lt,
            List.getElem?_eq_getElem hpr_lt]
          rw [List.getElem?_append_right (by simp)]
          simp only [List.length_append, List.length_map, Nat.sub_self]; rfl
        have hget_s1 : (P₁.concatMP P₂).steps[P₁.steps.length - 1]? =
            some P₁.steps[P₁.steps.length - 1] := by
          simp only [PADAGProof.concatMP, List.append_assoc]
          rw [getElem?_append_left_of_lt _ _ h1s_lt, List.getElem?_eq_getElem h1s_lt]
        have hget_s2 : (P₁.concatMP P₂).steps[P₁.steps.length + P₂.steps.length - 1]? =
            some (P₂.steps[P₂.steps.length - 1].shift P₁.forms.length P₁.rws.length
              P₁.steps.length P₁.parse.length) := by
          have heq2 : P₁.steps.length + P₂.steps.length - 1 =
              P₁.steps.length + (P₂.steps.length - 1) := by omega
          rw [heq2]; exact getElem?_append_mid_shift _ _ _ _ h2s_lt
        rw [stepRecOk, hget_last]
        simp only [hget_s1, hget_s2]
        simp only [PADAGProof.concatMP, List.length_append, List.length_map,
          getElem?_append_left_of_lt _ _ hpr_nlt, List.getElem?_eq_getElem hpr_nlt,
          hpr_bv0, beq_self_eq_true, Bool.true_or, Bool.and_eq_true, decide_eq_true_eq,
          getElem?_append_left_of_lt _ _ h1c, List.getElem?_eq_getElem h1c,
          getElem?_append_right_shift _ _ _ h2c,
          getElem?_append_left_of_lt _ _ hpl_lt, List.getElem?_eq_getElem hpl_lt,
          getElem?_append_left_of_lt _ _ hpr_lt, List.getElem?_eq_getElem hpr_lt]
        have hpL_ok := h1p (P₁.conclP + 1) hpl_lt
        rw [parseRecOk_some (List.getElem?_eq_getElem hpl_lt)] at hpL_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpL_ok
        rw [parseSegTokens_append_left hpl_lt hpL_ok.1.2, parseSegTokens_append_right h2c,
          hsegL, hp2seg, toksOfForm_neg]
        simp only [ParseRec.shift, hp2f, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte,
          (StepRec.shift_meta _ _ _ _ _).1, hp1f, hp1node, hp1_tok, hp2node]
        exact ⟨by omega, ⟨trivial, trivial⟩,
          ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
            ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, by omega⟩, trivial, trivial⟩⟩⟩
  · have hlen : (P₁.concatMP P₂).steps.length - 1 = P₁.steps.length + P₂.steps.length := by
      simp [PADAGProof.concatMP]
    have hget_last : (P₁.concatMP P₂).steps[(P₁.concatMP P₂).steps.length - 1]? =
        some (StepRec.mk P₁.parse[P₁.parse[P₁.conclP + 1].endPos].node 11
          (P₁.steps.length - 1) (P₁.steps.length + P₂.steps.length - 1)
          P₁.conclP (P₁.parse.length + P₂.conclP)) := by
      rw [hlen]
      simp only [PADAGProof.concatMP, List.getElem?_eq_getElem hpl_lt,
        List.getElem?_eq_getElem hpr_lt]
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_append, List.length_map, Nat.sub_self]; rfl
    have hpR_ok := h1p P₁.parse[P₁.conclP + 1].endPos hpr_lt
    rw [parseRecOk_some (List.getElem?_eq_getElem hpr_lt)] at hpR_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpR_ok
    rw [hget_last, hconclP]
    simp only [PADAGProof.concatMP, getElem?_append_left_of_lt _ _ hpr_lt,
      List.getElem?_eq_getElem hpr_lt, parseSegTokens_append_left hpr_lt hpR_ok.1.2,
      hpr_f, hsegR, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact Or.inr ⟨⟨trivial, trivial⟩, trivial⟩

/-- Exact `+1` additive Modus Ponens for `proofSearchPA`. -/
theorem proofSearchPA_mp {a b : ℕ} {φ ψ : ArithmeticSentence}
    (h₁ : proofSearchPA a (φ 🡒 ψ) = true) (h₂ : proofSearchPA b φ = true) :
    proofSearchPA (a + b + 1) ψ = true := by
  obtain ⟨P₁, hlen₁, hchk₁⟩ := (proofSearchPA_iff_exists a (φ 🡒 ψ)).mp h₁
  obtain ⟨P₂, hlen₂, hchk₂⟩ := (proofSearchPA_iff_exists b φ).mp h₂
  obtain ⟨P', hlen', hchk'⟩ := checkDAGCore_mp_exists hchk₁ hchk₂
  exact (proofSearchPA_iff_exists (a + b + 1) ψ).mpr ⟨P', by omega, hchk'⟩

/-- Exact `+1` additive Modus Ponens for `proofSearchISigma1`. -/
theorem proofSearchISigma1_mp {a b : ℕ} {φ ψ : ArithmeticSentence}
    (h₁ : proofSearchISigma1 a (φ 🡒 ψ) = true) (h₂ : proofSearchISigma1 b φ = true) :
    proofSearchISigma1 (a + b + 1) ψ = true := by
  obtain ⟨P₁, hlen₁, hchk₁⟩ := (proofSearchISigma1_iff_exists a (φ 🡒 ψ)).mp h₁
  obtain ⟨P₂, hlen₂, hchk₂⟩ := (proofSearchISigma1_iff_exists b φ).mp h₂
  obtain ⟨P', hlen', hchk'⟩ := checkDAGCore_mp_exists hchk₁ hchk₂
  exact (proofSearchISigma1_iff_exists (a + b + 1) ψ).mpr ⟨P', by omega, hchk'⟩

end SOA.Logic.ArithPA
