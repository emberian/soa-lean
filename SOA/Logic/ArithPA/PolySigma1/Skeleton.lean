import SOA.Logic.ArithPA.DAGComplete

set_option autoImplicit false

/-!
# The skeleton of a universal instantiation

For `θ` with parameters `#0, …, #m`, the *skeleton* of `∀¹ θ 🡒 θ` is that formula with every
parameter replaced by a free variable (`skelQ`). `skeleton_exists` is a standard builder holding
it: the node of the implication, of `∀¹ θ`, of the instance, and the rewrite record that turns
the body of `∀¹ θ` into the instance.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- The rewriting that keeps the `d` innermost bound variables and turns the parameter
`#(d + i)` into the free variable `&i`. -/
def skelQ (n : ℕ) : (d : ℕ) → Rew ℒₒᵣ Empty (n + d) ℕ d
  | 0 => Rew.bind (fun i : Fin n => (&i.val : Semiterm ℒₒᵣ ℕ 0)) Empty.elim
  | d + 1 => (skelQ n d).q

lemma skelQ_bvar (n : ℕ) : ∀ (d : ℕ) (x : Fin (n + d)),
    skelQ n d (#x : ClosedSemiterm ℒₒᵣ (n + d)) =
      if h : x.val < d then #⟨x.val, h⟩ else &(x.val - d)
  | 0, x => by simp [skelQ]
  | d + 1, x => by
    simp only [skelQ]
    cases x using Fin.cases with
    | zero => simp [Rew.q]
    | succ j =>
      have ih := skelQ_bvar n d j
      simp only [Rew.q, Rew.bind_bvar, Matrix.cons_val_succ, Function.comp_apply, Fin.val_succ]
      rw [ih]
      split_ifs with hj1 hj2 hj3
      · simp
      · omega
      · omega
      · have hsub : j.val + 1 - (d + 1) = j.val - d := by omega
        simp [hsub]

/-- Instantiating the bound variable of the skeleton of `∀¹ θ` by `&0` gives the skeleton of
`θ`. -/
lemma skelQ_inst {m : ℕ} (θ : ArithmeticSemisentence (m + 1)) :
    (Rew.subst ![(&0 : Semiterm ℒₒᵣ ℕ 0)]) ▹
        ((skelQ (m + 1) 0).q ▹ ((Rew.bShift : Rew ℒₒᵣ Empty m Empty (m + 1)).q ▹ θ)) =
      skelQ (m + 1) 0 ▹ θ := by
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  refine congrArg (fun ω => ω ▹ θ) ?_
  ext x
  · cases x using Fin.cases with
    | zero => simp [Rew.comp_app, skelQ]
    | succ j => simp [Rew.comp_app, skelQ]
  · exact Empty.elim x

/-- **The skeleton builder.** A well-formed standard builder containing the skeleton of
`∀¹ θ 🡒 θ` at `iImp`, its two sides, and the rewrite record `rwIdx` instantiating the body of
the universal formula by the term record `t0`. -/
theorem skeleton_exists {m : ℕ} (θ : ArithmeticSemisentence (m + 1))
    (hr : bpRank (∀¹ θ) ≤ ISIGMA1_RANK_BOUND) :
    ∃ (B : DAGBuilder) (iAll iInst iImp iNeg t0 rwIdx : ℕ),
      B.WellFormed true ∧
      (∃ h : iImp < B.forms.length,
        B.forms[iImp].bv = 0 ∧ B.forms[iImp].tag = 7 ∧ B.forms[iImp].a1 = iNeg ∧
        B.forms[iImp].a2 = iInst ∧
        decodeForm B.terms B.forms iImp 0 =
          skelQ (m + 1) 0 ▹ ((Rew.bShift ▹ (∀¹ θ)) 🡒 θ)) ∧
      (∃ h : iNeg < B.forms.length, B.forms[iNeg].neg = iAll) ∧
      (∃ h : iAll < B.forms.length, B.forms[iAll].tag = 8 ∧
        ∃ h' : rwIdx < B.rws.length,
          B.rws[rwIdx].isForm = 1 ∧ B.rws[rwIdx].kind = 0 ∧ B.rws[rwIdx].tIdx = t0 ∧
          B.rws[rwIdx].depth = 0 ∧ B.rws[rwIdx].src = B.forms[iAll].a1 ∧
          B.rws[rwIdx].dst = iInst) ∧
      (∃ h : t0 < B.terms.length, B.terms[t0].minBv = 0) := by
  let G : ArithmeticSemiformula ℕ 1 :=
    (skelQ (m + 1) 0).q ▹ ((Rew.bShift : Rew ℒₒᵣ Empty m Empty (m + 1)).q ▹ θ)
  have hFG : skelQ (m + 1) 0 ▹ (Rew.bShift ▹ (∀¹ θ)) = ∀¹ G := by
    simp only [Rewriting.app_all]; rfl
  have hrF : true = true → bpRank (∀¹ G) ≤ ISIGMA1_RANK_BOUND := fun _ => by
    rw [← hFG]
    exact le_trans (bpRank_rew_le _ _) (le_trans (bpRank_rew_le _ _) hr)
  have hWF0 := DAGBuilder.wellFormed_empty true
  -- the universal formula
  have hsp0 := DAGBuilder.internForm_spec (B := {}) hWF0.valid hWF0.canon (∀¹ G) hrF
  have hbv0 := DAGBuilder.internForm_bvBound (B := {}) hWF0.valid hWF0.canon hWF0.bv0 (∀¹ G) hrF
  rcases h0 : DAGBuilder.internForm {} (∀¹ G) with ⟨B1, iAll⟩
  rw [h0] at hsp0 hbv0; dsimp only at hsp0 hbv0
  obtain ⟨hE0, hV1, hC1, hrw1, -, -, -, hAll1⟩ := hsp0
  have hWF1 : B1.WellFormed true :=
    ⟨hV1, hC1, hbv0, DAGBuilder.depthBound_of_forms_le hWF0.depth hrw1 hE0.forms.length_le⟩
  -- the instantiation term
  have hsp1 := B1.internTerm_spec hWF1.valid hWF1.canon (&0 : Semiterm ℒₒᵣ ℕ 0)
  rcases h1 : B1.internTerm (&0 : Semiterm ℒₒᵣ ℕ 0) with ⟨B2, t0⟩
  rw [h1] at hsp1; dsimp only at hsp1
  obtain ⟨hE1, hV2, hC2, hf2, hr2, -, -, ht0, ht0_mb, ht0_dec⟩ := hsp1
  have hWF2 : B2.WellFormed true :=
    ⟨hV2, hC2, DAGBuilder.bvBound_of_forms_eq hf2 hWF1.bv0,
      DAGBuilder.depthBound_of_forms_le hWF1.depth hr2 hE1.forms.length_le⟩
  have hAll2 : B2.FormAt iAll (∀¹ G) := DAGBuilder.FormAt.extends hE1 hWF1.valid hAll1
  obtain ⟨htag8, hb, hb_bv, hb_dec⟩ := B2.unwrapAll_of_formAt hWF2.valid hAll2
  -- the instance
  obtain ⟨B3, iDst, rwIdx, hE2, hWF3, ⟨hiDst, hiDst_bv, hiDst_dec⟩,
      ⟨hrw_lt, hrw_if, hrw_k, hrw_t, hrw_d, hrw_s, hrw_dst⟩⟩ :=
    DAGBuilder.exists_addRwForm (restrict := true) (kind := 0) (tIdx := t0) (by decide)
      (B2.forms[iAll]'hAll2.1).a1 0 B2 hWF2
      (by simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨ht0, Nat.eq_zero_of_le_zero ht0_mb⟩)
      hb (by rw [hb_bv]; rfl)
  change B3.forms[iDst].bv = 0 at hiDst_bv
  change decodeForm B3.terms B3.forms iDst 0 =
    rwSem (if 0 == 0 then decodeTerm B2.terms 0 t0
      else Semiterm.func Language.ORing.Func.zero ![]) 0 0 ▹
      decodeForm B2.terms B2.forms (B2.forms[iAll]'hAll2.1).a1 1 at hiDst_dec
  have hAll3 : B3.FormAt iAll (∀¹ G) := DAGBuilder.FormAt.extends hE2 hWF2.valid hAll2
  -- the implication
  have hsp3 := B3.internImp_spec hWF3.valid hWF3.canon hAll3.1 hiDst
    (hAll3.2.1.trans hiDst_bv.symm)
  rcases h3 : B3.internImp iAll iDst with ⟨B4, fImp⟩
  rw [h3] at hsp3; dsimp only at hsp3
  obtain ⟨hE3, hV4, hC4, hterms4, hr4, -, -, -, hnb4, hfImp, hfImp_bv, hu4, hImp_dec⟩ := hsp3
  rw [hAll3.2.1] at hnb4 hfImp_bv hImp_dec
  have hWF4 : B4.WellFormed true :=
    ⟨hV4, hC4, DAGBuilder.bvBound_of_new_bv_eq hE3 hWF3.bv0 hnb4,
      DAGBuilder.depthBound_of_forms_le hWF3.depth hr4 hE3.forms.length_le⟩
  -- the two sides of the implication
  rw [unwrapImp, List.getElem?_eq_getElem hfImp] at hu4
  dsimp only at hu4
  split_ifs at hu4 with htag7
  rcases hfl : B4.forms[(B4.forms[fImp]).a1]? with _ | fl
  · rw [hfl] at hu4; cases hu4
  rw [hfl] at hu4
  simp only [Option.some.injEq, Prod.mk.injEq] at hu4
  obtain ⟨hneg, ha2⟩ := hu4
  obtain ⟨hNeg_lt, hNeg_eq⟩ := List.getElem?_eq_some_iff.mp hfl
  have hAll4_lt : iAll < B4.forms.length := lt_of_lt_of_le hAll3.1 hE3.forms.length_le
  have hAll4_eq : B4.forms[iAll] = B2.forms[iAll]'hAll2.1 := by
    rw [← hE3.forms.getElem hAll3.1, ← hE2.forms.getElem hAll2.1]
  have hrw4_lt : rwIdx < B4.rws.length := lt_of_lt_of_le hrw_lt hE3.rws.length_le
  have hrw4_eq : B4.rws[rwIdx] = B3.rws[rwIdx] := (hE3.rws.getElem hrw_lt).symm
  have ht0_3 : t0 < B3.terms.length := lt_of_lt_of_le ht0 hE2.terms.length_le
  refine ⟨B4, iAll, iDst, fImp, (B4.forms[fImp]).a1, t0, rwIdx, hWF4,
    ⟨hfImp, hfImp_bv, by simpa using htag7, rfl, ha2, ?_⟩,
    ⟨hNeg_lt, by rw [hNeg_eq]; exact hneg⟩,
    ⟨hAll4_lt, by rw [hAll4_eq]; exact htag8, hrw4_lt, by rw [hrw4_eq]; exact hrw_if,
      by rw [hrw4_eq]; exact hrw_k, by rw [hrw4_eq]; exact hrw_t, by rw [hrw4_eq]; exact hrw_d,
      by rw [hrw4_eq, hAll4_eq]; exact hrw_s, by rw [hrw4_eq]; exact hrw_dst⟩,
    ⟨by rw [hterms4]; exact ht0_3, ?_⟩⟩
  · rw [hImp_dec, hAll3.2.2, hiDst_dec]
    simp only [beq_self_eq_true, ↓reduceIte, ht0_dec, rwSem, rewSubst0]
    have hG : (Rew.subst ![(&0 : Semiterm ℒₒᵣ ℕ 0)]) ▹ G = skelQ (m + 1) 0 ▹ θ := skelQ_inst θ
    rw [hb_dec]
    refine (congrArg (fun X => (∀¹ G) 🡒 X) hG).trans ?_
    rw [← hFG]
    simp
  · have h4 : B4.terms[t0]'(by rw [hterms4]; exact ht0_3) = B2.terms[t0] := by
      simp only [hterms4]
      exact (hE2.terms.getElem ht0).symm
    rw [h4]
    exact Nat.eq_zero_of_le_zero ht0_mb

/-- **The skeleton builder with bound-variable nodes.** The builder of `skeleton_exists`, extended
by a term record for every bound variable `#x` with `x ≤ B.forms.length`. -/
theorem skeleton_chain_exists {m : ℕ} (θ : ArithmeticSemisentence (m + 1))
    (hr : bpRank (∀¹ θ) ≤ ISIGMA1_RANK_BOUND) :
    ∃ (B : DAGBuilder) (iAll iInst iImp iNeg t0 rwIdx : ℕ),
      B.WellFormed true ∧
      (∃ h : iImp < B.forms.length,
        B.forms[iImp].bv = 0 ∧ B.forms[iImp].tag = 7 ∧ B.forms[iImp].a1 = iNeg ∧
        B.forms[iImp].a2 = iInst ∧
        decodeForm B.terms B.forms iImp 0 =
          skelQ (m + 1) 0 ▹ ((Rew.bShift ▹ (∀¹ θ)) 🡒 θ)) ∧
      (∃ h : iNeg < B.forms.length, B.forms[iNeg].neg = iAll) ∧
      (∃ h : iAll < B.forms.length, B.forms[iAll].tag = 8 ∧
        ∃ h' : rwIdx < B.rws.length,
          B.rws[rwIdx].isForm = 1 ∧ B.rws[rwIdx].kind = 0 ∧ B.rws[rwIdx].tIdx = t0 ∧
          B.rws[rwIdx].depth = 0 ∧ B.rws[rwIdx].src = B.forms[iAll].a1 ∧
          B.rws[rwIdx].dst = iInst) ∧
      (∃ h : t0 < B.terms.length, B.terms[t0].minBv = 0) ∧
      (∀ x ≤ B.forms.length, ∃ j, ∃ hj : j < B.terms.length,
        B.terms[j].tag = 2 ∧ B.terms[j].a1 = x) := by
  obtain ⟨B, iAll, iInst, iImp, iNeg, t0, rwIdx, hWF, ⟨hI, hIbv, hItag, hIa1, hIa2, hIdec⟩,
    ⟨hN, hNneg⟩, ⟨hA, hAtag, hR, r1, r2, r3, r4, r5, r6⟩, ⟨hT, hTmb⟩⟩ := skeleton_exists θ hr
  have hsp := B.internBvarChain_spec hWF.valid hWF.canon B.forms.length
  generalize B.internBvarChain B.forms.length = B' at hsp
  obtain ⟨hE, hV', hC', hforms, hrws, -, -, hch, -⟩ := hsp
  obtain ⟨hI', hIbv', hIdec'⟩ :=
    DAGBuilder.FormAt.extends hE hWF.valid (⟨hI, hIbv, hIdec⟩ : B.FormAt iImp _)
  refine ⟨B', iAll, iInst, iImp, iNeg, t0, rwIdx,
    ⟨hV', hC', DAGBuilder.bvBound_of_forms_eq hforms hWF.bv0,
      DAGBuilder.depthBound_of_forms_le hWF.depth hrws hE.forms.length_le⟩,
    ⟨hI', hIbv', ?_, ?_, ?_, hIdec'⟩,
    ⟨lt_of_lt_of_le hN hE.forms.length_le, ?_⟩,
    ⟨lt_of_lt_of_le hA hE.forms.length_le, ?_, lt_of_lt_of_le hR hE.rws.length_le,
      ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨lt_of_lt_of_le hT hE.terms.length_le, ?_⟩, ?_⟩
  · rw [← hE.forms.getElem hI]; exact hItag
  · rw [← hE.forms.getElem hI]; exact hIa1
  · rw [← hE.forms.getElem hI]; exact hIa2
  · rw [← hE.forms.getElem hN]; exact hNneg
  · rw [← hE.forms.getElem hA]; exact hAtag
  · rw [← hE.rws.getElem hR]; exact r1
  · rw [← hE.rws.getElem hR]; exact r2
  · rw [← hE.rws.getElem hR]; exact r3
  · rw [← hE.rws.getElem hR]; exact r4
  · rw [← hE.rws.getElem hR, ← hE.forms.getElem hA]; exact r5
  · rw [← hE.rws.getElem hR]; exact r6
  · rw [← hE.terms.getElem hT]; exact hTmb
  · intro x hx
    rw [hforms] at hx
    obtain ⟨j, hj, a, b, -⟩ := hch x hx
    exact ⟨j, hj, a, b⟩

end SOA.Logic.ArithPA
