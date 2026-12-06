import SOA.Logic.ArithPA.InternalDAG
import SOA.Logic.ArithPA.DAGComplete

set_option autoImplicit false

/-!
# A standard builder's records inside any model

`builder_lift`: the term, formula and rewrite bands of a valid standard `DAGBuilder` are the
`dagT`, `dagF`, `dagR` accessors of a standard pair `(c, d)` in every model of `𝗜𝚺₁`, with every
field the cast of the standard one and every record locally valid there. Unlike `lift_std_proof`
this needs no steps, parse table or conclusion, and it keeps the record indices.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Gödel's `β` commutes with the embedding of the standard numbers. -/
lemma beta_cast (c d i : ℕ) : beta (c : V) (d : V) (i : V) = ((beta c d i : ℕ) : V) := by
  have h := SmallD0.eval_cast_iff (V := V)
    (SmallD0.letBeta (n := 4) #0 #1 #2 (.eq #0 #4)) ![c, d, i, beta c d i]
  have hN : ℕ ⊧/![c, d, i, beta c d i]
      (SmallD0.letBeta (n := 4) #0 #1 #2 (.eq #0 #4)).toForm := by
    simp [SmallD0.eval_letBeta]
  have hV := h.mpr hN
  simpa [SmallD0.eval_letBeta] using hV

lemma dagOffF_cast (nT : ℕ) : ((dagOffF nT : ℕ) : V) = dagOffF (nT : V) := by
  simp [dagOffF, foundation_ofNat_nat]

lemma dagOffR_cast (nT nF : ℕ) : ((dagOffR nT nF : ℕ) : V) = dagOffR (nT : V) (nF : V) := by
  simp [dagOffR, dagOffF, foundation_ofNat_nat]

end

/-- **Lifting a builder.** The term, formula and rewrite records of a valid standard builder,
read in any model of `𝗜𝚺₁` through one standard pair `(c, d)`. -/
theorem builder_lift {restrict : Bool} (B : DAGBuilder) (hV : B.Valid restrict)
    (hbv : B.bvBound 0) (hdepth : B.depthBound) :
    ∃ c d : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      let nT : V := (B.terms.length : ℕ)
      let nF : V := (B.forms.length : ℕ)
      (∀ i (hi : i < B.terms.length),
        dagT (c : V) d (i : ℕ) 0 = (B.terms[i].tag : ℕ) ∧
        dagT (c : V) d (i : ℕ) 1 = (B.terms[i].a1 : ℕ) ∧
        dagT (c : V) d (i : ℕ) 2 = (B.terms[i].a2 : ℕ) ∧
        dagT (c : V) d (i : ℕ) 3 = (B.terms[i].minBv : ℕ) ∧
        dagT (c : V) d (i : ℕ) 4 = (B.terms[i].pos : ℕ)) ∧
      (∀ i (hi : i < B.forms.length),
        dagF (c : V) d (dagOffF nT) (i : ℕ) 0 = (B.forms[i].tag : ℕ) ∧
        dagF (c : V) d (dagOffF nT) (i : ℕ) 1 = (B.forms[i].a1 : ℕ) ∧
        dagF (c : V) d (dagOffF nT) (i : ℕ) 2 = (B.forms[i].a2 : ℕ) ∧
        dagF (c : V) d (dagOffF nT) (i : ℕ) 3 = (B.forms[i].bv : ℕ) ∧
        dagF (c : V) d (dagOffF nT) (i : ℕ) 4 = (B.forms[i].neg : ℕ) ∧
        dagF (c : V) d (dagOffF nT) (i : ℕ) 5 = (B.forms[i].sr : ℕ) ∧
        dagF (c : V) d (dagOffF nT) (i : ℕ) 6 = (B.forms[i].pr : ℕ)) ∧
      (∀ e (he : e < B.rws.length),
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 0 = (B.rws[e].isForm : ℕ) ∧
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 1 = (B.rws[e].kind : ℕ) ∧
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 2 = (B.rws[e].tIdx : ℕ) ∧
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 3 = (B.rws[e].depth : ℕ) ∧
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 4 = (B.rws[e].src : ℕ) ∧
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 5 = (B.rws[e].dst : ℕ) ∧
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 6 = (B.rws[e].c1 : ℕ) ∧
        dagR (c : V) d (dagOffR nT nF) (e : ℕ) 7 = (B.rws[e].c2 : ℕ)) ∧
      (∀ i < B.terms.length, TermRecOkV (c : V) d (i : ℕ)) ∧
      (∀ i < B.forms.length,
        FormStructOkV (c : V) d nT nF (dagOffF nT) (i : ℕ) ∧
        FormNegOkV (c : V) d nF (dagOffF nT) (i : ℕ)) ∧
      (∀ e < B.rws.length, RwRecOkV (c : V) d nT nF (dagOffF nT) (dagOffR nT nF) (e : ℕ)) := by
  obtain ⟨c, d, hbeta⟩ := crt_beta_exists_list (packDAGProof (B.toProof 0))
  obtain ⟨hT, -, hF, hR, -, -, -, -, -⟩ := packDAGProof_beta_access (B.toProof 0) hbeta
  change ∀ i (hi : i < B.terms.length), _ at hT
  change ∀ i (hi : i < B.forms.length), _ at hF
  change ∀ e (he : e < B.rws.length), _ at hR
  refine ⟨c, d, fun {V} _ _ => ?_⟩
  have vec3 : ∀ a b e : ℕ, (fun j : Fin 3 => ((![a, b, e] j : ℕ) : V)) = ![(a : V), b, e] :=
    fun a b e => by funext j; fin_cases j <;> rfl
  have castT : ∀ i k : ℕ, dagT (c : V) d (i : ℕ) (k : ℕ) = ((dagT c d i k : ℕ) : V) := by
    intro i k
    simp only [dagT]
    rw [← beta_cast]; simp [foundation_ofNat_nat]
  have castF : ∀ i k : ℕ, dagF (c : V) d (dagOffF ((B.terms.length : ℕ) : V)) (i : ℕ) (k : ℕ) =
      ((dagF c d (dagOffF B.terms.length) i k : ℕ) : V) := by
    intro i k
    simp only [dagF]
    rw [← beta_cast, ← dagOffF_cast]; simp [foundation_ofNat_nat]
  have castR : ∀ e k : ℕ,
      dagR (c : V) d (dagOffR ((B.terms.length : ℕ) : V) ((B.forms.length : ℕ) : V)) (e : ℕ)
        (k : ℕ) = ((dagR c d (dagOffR B.terms.length B.forms.length) e k : ℕ) : V) := by
    intro e k
    simp only [dagR]
    rw [← beta_cast, ← dagOffR_cast]; simp [foundation_ofNat_nat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h0, h1, h2, h3, h4⟩ := hT i hi
    have f : ∀ (k x : ℕ), dagT c d i k = x → dagT (c : V) d (i : ℕ) (k : ℕ) = (x : ℕ) :=
      fun k x h => by rw [castT, h]
    exact ⟨by simpa [foundation_ofNat_nat] using
        (f 0 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h0)),
      by simpa [foundation_ofNat_nat] using
        (f 1 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h1)),
      by simpa [foundation_ofNat_nat] using
        (f 2 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h2)),
      by simpa [foundation_ofNat_nat] using
        (f 3 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h3)),
      by simpa [foundation_ofNat_nat] using
        (f 4 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h4))⟩
  · intro i hi
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hF i hi
    have f : ∀ (k x : ℕ), dagF c d (dagOffF B.terms.length) i k = x → dagF (c : V) d (dagOffF ((B.terms.length : ℕ) : V)) (i : ℕ) (k : ℕ) = (x : ℕ) :=
      fun k x h => by rw [castF, h]
    exact ⟨by simpa [foundation_ofNat_nat] using
        (f 0 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h0)),
      by simpa [foundation_ofNat_nat] using
        (f 1 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h1)),
      by simpa [foundation_ofNat_nat] using
        (f 2 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h2)),
      by simpa [foundation_ofNat_nat] using
        (f 3 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h3)),
      by simpa [foundation_ofNat_nat] using
        (f 4 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h4)),
      by simpa [foundation_ofNat_nat] using
        (f 5 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h5)),
      by simpa [foundation_ofNat_nat] using
        (f 6 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h6))⟩
  · intro e he
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hR e he
    have f : ∀ (k x : ℕ), dagR c d (dagOffR B.terms.length B.forms.length) e k = x → dagR (c : V) d (dagOffR ((B.terms.length : ℕ) : V) ((B.forms.length : ℕ) : V)) (e : ℕ) (k : ℕ) = (x : ℕ) :=
      fun k x h => by rw [castR, h]
    exact ⟨by simpa [foundation_ofNat_nat] using
        (f 0 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h0)),
      by simpa [foundation_ofNat_nat] using
        (f 1 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h1)),
      by simpa [foundation_ofNat_nat] using
        (f 2 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h2)),
      by simpa [foundation_ofNat_nat] using
        (f 3 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h3)),
      by simpa [foundation_ofNat_nat] using
        (f 4 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h4)),
      by simpa [foundation_ofNat_nat] using
        (f 5 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h5)),
      by simpa [foundation_ofNat_nat] using
        (f 6 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h6)),
      by simpa [foundation_ofNat_nat] using
        (f 7 _ (by simpa [foundation_ofNat_nat, DAGBuilder.toProof] using h7))⟩
  · intro i hi
    have hN : TermRecOkV (V := ℕ) c d i := (termRecOk_iff_V hT hi).mp (hV.termOk i hi)
    have h := (SmallD0.eval_cast_iff (V := V) termRecOkD0 ![c, d, i]).mpr
      ((eval_termRecOkD0 (V := ℕ) c d i).mpr hN)
    rw [vec3] at h
    exact (eval_termRecOkD0 (V := V) c d i).mp h
  · intro i hi
    have hS : FormStructOkV (V := ℕ) c d B.terms.length B.forms.length
        (dagOffF B.terms.length) i :=
      (formStructOk_iff_V hT hF hi).mp
        ((formStructOk_iff_relaxed hi).mpr ⟨by simpa using hbv i hi, hV.formOk i hi⟩)
    have hNg : FormNegOkV (V := ℕ) c d B.forms.length (dagOffF B.terms.length) i :=
      (formNegOk_iff_V hF hi).mp (hV.negOk i hi)
    have h1 := (SmallD0.eval_cast_iff (V := V) formStructOkD0
      ![c, d, B.terms.length, B.forms.length, dagOffF B.terms.length, i]).mpr
      ((eval_formStructOkD0 (V := ℕ) _ _ _ _ _ _).mpr hS)
    have h2 := (SmallD0.eval_cast_iff (V := V) formNegOkD0
      ![c, d, B.forms.length, dagOffF B.terms.length, i]).mpr
      ((eval_formNegOkD0 (V := ℕ) _ _ _ _ _).mpr hNg)
    have v1 : (fun j : Fin 6 => ((![c, d, B.terms.length, B.forms.length,
        dagOffF B.terms.length, i] j : ℕ) : V)) =
        ![(c : V), d, (B.terms.length : ℕ), (B.forms.length : ℕ),
          dagOffF ((B.terms.length : ℕ) : V), (i : ℕ)] := by
      funext j; fin_cases j <;> first | rfl | exact dagOffF_cast _
    have v2 : (fun j : Fin 5 => ((![c, d, B.forms.length, dagOffF B.terms.length, i] j : ℕ) : V)) =
        ![(c : V), d, (B.forms.length : ℕ), dagOffF ((B.terms.length : ℕ) : V), (i : ℕ)] := by
      funext j; fin_cases j <;> first | rfl | exact dagOffF_cast _
    rw [v1] at h1; rw [v2] at h2
    exact ⟨(eval_formStructOkD0 (V := V) _ _ _ _ _ _).mp h1,
      (eval_formNegOkD0 (V := V) _ _ _ _ _).mp h2⟩
  · intro e he
    have hN : RwRecOkV (V := ℕ) c d B.terms.length B.forms.length (dagOffF B.terms.length)
        (dagOffR B.terms.length B.forms.length) e :=
      (rwRecOk_iff_V hT hF hR he).mp
        ((rwRecOk_iff_relaxed he).mpr ⟨hdepth e he, hV.rwOk e he⟩)
    have h := (SmallD0.eval_cast_iff (V := V) rwRecOkD0
      ![c, d, B.terms.length, B.forms.length, dagOffF B.terms.length,
        dagOffR B.terms.length B.forms.length, e]).mpr
      ((eval_rwRecOkD0 (V := ℕ) _ _ _ _ _ _ _).mpr hN)
    have v : (fun j : Fin 7 => ((![c, d, B.terms.length, B.forms.length, dagOffF B.terms.length,
        dagOffR B.terms.length B.forms.length, e] j : ℕ) : V)) =
        ![(c : V), d, (B.terms.length : ℕ), (B.forms.length : ℕ),
          dagOffF ((B.terms.length : ℕ) : V),
          dagOffR ((B.terms.length : ℕ) : V) ((B.forms.length : ℕ) : V), (e : ℕ)] := by
      funext j
      fin_cases j <;> first | rfl | exact dagOffF_cast _ | exact dagOffR_cast _ _
    rw [v] at h
    exact (eval_rwRecOkD0 (V := V) _ _ _ _ _ _ _).mp h

end SOA.Logic.ArithPA
