import SOA.Logic.ArithPA.PolySigma1.Shift

set_option autoImplicit false

/-!
# Rewrite records under a shift

`RwRecOkV_shift`: a rewrite record stays locally valid when the term band is moved up by `N` and
the rewrite band by `Rf`, provided its child pointers move with it. Records whose source is a
free-variable leaf are excluded: there the leaf has been replaced by a numeral and the record
needs children of its own.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Record `Rf + e` of the new rewrite band is record `e` of the old one, with its term indices
moved by `N` and its child pointers by `Rf`. -/
def RwShiftAt (c₀ d₀ offF₀ offR₀ c d offR N Rf e : V) : Prop :=
  dagR c d offR (Rf + e) 0 = dagR c₀ d₀ offR₀ e 0 ∧
  dagR c d offR (Rf + e) 1 = dagR c₀ d₀ offR₀ e 1 ∧
  dagR c d offR (Rf + e) 2 = N + dagR c₀ d₀ offR₀ e 2 ∧
  dagR c d offR (Rf + e) 3 = dagR c₀ d₀ offR₀ e 3 ∧
  (dagR c₀ d₀ offR₀ e 0 = 0 →
    dagR c d offR (Rf + e) 4 = N + dagR c₀ d₀ offR₀ e 4 ∧
    dagR c d offR (Rf + e) 5 = N + dagR c₀ d₀ offR₀ e 5) ∧
  (dagR c₀ d₀ offR₀ e 0 = 1 →
    dagR c d offR (Rf + e) 4 = dagR c₀ d₀ offR₀ e 4 ∧
    dagR c d offR (Rf + e) 5 = dagR c₀ d₀ offR₀ e 5) ∧
  (dagR c₀ d₀ offR₀ e 0 = 0 →
    (dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 = 4 ∨ dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 = 5) →
    dagR c d offR (Rf + e) 6 = Rf + dagR c₀ d₀ offR₀ e 6 ∧
    dagR c d offR (Rf + e) 7 = Rf + dagR c₀ d₀ offR₀ e 7) ∧
  (dagR c₀ d₀ offR₀ e 0 = 0 →
    (dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 = 0 ∨ dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 = 1 ∨
      dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 = 2) →
    dagR c d offR (Rf + e) 6 = 0 ∧ dagR c d offR (Rf + e) 7 = 0) ∧
  (dagR c₀ d₀ offR₀ e 0 = 1 →
    (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 0 ∨
      dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 1) →
    dagR c d offR (Rf + e) 6 = 0 ∧ dagR c d offR (Rf + e) 7 = 0) ∧
  (dagR c₀ d₀ offR₀ e 0 = 1 →
    (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 2 ∨
      dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 3 ∨
      dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 4 ∨
      dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 5 ∨
      dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 6 ∨
      dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 7) →
    dagR c d offR (Rf + e) 6 = Rf + dagR c₀ d₀ offR₀ e 6 ∧
    dagR c d offR (Rf + e) 7 = Rf + dagR c₀ d₀ offR₀ e 7) ∧
  (dagR c₀ d₀ offR₀ e 0 = 1 →
    (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 8 ∨
      dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0 = 9) →
    dagR c d offR (Rf + e) 6 = Rf + dagR c₀ d₀ offR₀ e 6 ∧ dagR c d offR (Rf + e) 7 = 0)

variable {c₀ d₀ offF₀ offR₀ c d offF offR N Rf t0 nT₀ nT nF nR₀ : V}

private lemma rwShift_term (hT : TermShift c₀ d₀ c d N nT₀ nT)
    (hTag : ∀ j < nT₀, dagT c₀ d₀ j 0 ≠ 3 → dagT c d (N + j) 0 = dagT c₀ d₀ j 0)
    (hBin : ∀ j < nT₀, dagT c₀ d₀ j 0 = 4 ∨ dagT c₀ d₀ j 0 = 5 →
      dagT c d (N + j) 1 = N + dagT c₀ d₀ j 1 ∧ dagT c d (N + j) 2 = N + dagT c₀ d₀ j 2)
    (hR : ∀ x < nR₀, dagR c₀ d₀ offR₀ x 1 = 0 → dagR c₀ d₀ offR₀ x 2 = t0 →
      RwShiftAt c₀ d₀ offF₀ offR₀ c d offR N Rf x)
    {e : V} (he : e < nR₀) (hk1 : dagR c₀ d₀ offR₀ e 1 = 0) (hk2 : dagR c₀ d₀ offR₀ e 2 = t0)
    (hif : dagR c₀ d₀ offR₀ e 0 = 0)
    (hL : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 ≠ 3)
    (h : RwRecOkV c₀ d₀ nT₀ nF offF₀ offR₀ e) : RwRecOkV c d nT nF offF offR (Rf + e) := by
  obtain ⟨r0, r1, r2, r3, rsT, rsF, c45, c012, cF01, cF27, cF89⟩ := hR e he hk1 hk2
  have childT : ∀ {dp s t x : V}, x < e →
      RwChildMatchV c₀ d₀ offR₀ 0 (dagR c₀ d₀ offR₀ e 1) (dagR c₀ d₀ offR₀ e 2) dp s t x →
      RwChildMatchV c d offR 0 (dagR c₀ d₀ offR₀ e 1) (N + dagR c₀ d₀ offR₀ e 2) dp
        (N + s) (N + t) (Rf + x) := by
    intro dp s t x hx hm
    unfold RwChildMatchV at hm ⊢
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hm
    obtain ⟨q0, q1, q2, q3, qT, -⟩ := hR x (lt_trans hx he) (m1.trans hk1) (m2.trans hk2)
    exact ⟨by rw [q0]; exact m0, by rw [q1]; exact m1, by rw [q2, m2], by rw [q3]; exact m3,
      by rw [(qT m0).1, m4], by rw [(qT m0).2, m5]⟩
  simp only [RwRecOkV] at h ⊢
  obtain ⟨hk, hd, ht, hc⟩ := h
  have ht' : dagR c₀ d₀ offR₀ e 2 < nT₀ ∧ dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 2) 3 = 0 := by
    rcases ht with ⟨-, a, b⟩ | ⟨a, -⟩
    · exact ⟨a, b⟩
    · exact absurd hk1 a
  rw [r0, r1, r2, r3]
  refine ⟨hk, hd, Or.inl ⟨hk1, by rw [hT.nT_eq]; exact add_lt_add_right ht'.1 N,
    by rw [hT.minBv _ ht'.1]; exact ht'.2⟩, ?_⟩
  rcases hc with ⟨-, hs, hdst, hcase⟩ | ⟨hif', -⟩
  swap
  · rw [hif] at hif'; norm_num at hif'
  rw [(rsT hif).1, (rsT hif).2]
  have hsN : N + dagR c₀ d₀ offR₀ e 4 < nT := by rw [hT.nT_eq]; exact add_lt_add_right hs N
  have hdN : N + dagR c₀ d₀ offR₀ e 5 < nT := by
    rw [hT.nT_eq]; exact add_lt_add_right hdst N
  rcases hcase with ⟨ht01, c1z, c2z, tdt⟩ | ⟨ht2, c1z, c2z, hkc⟩ | ⟨ht3, -⟩ |
      ⟨ht45, tdt, c1lt, c2lt, m1, m2⟩
  · have hne : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 ≠ 3 := by
      rcases ht01 with h | h <;> rw [h] <;> norm_num
    have hne' : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 5) 0 ≠ 3 := by rw [tdt]; exact hne
    have h012 := c012 hif (ht01.elim Or.inl (fun h => Or.inr (Or.inl h)))
    rw [hTag _ hs hne, hTag _ hdst hne', h012.1, h012.2]
    exact Or.inl ⟨hif, hsN, hdN, Or.inl ⟨ht01, rfl, rfl, tdt⟩⟩
  · have hne : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 ≠ 3 := by rw [ht2]; norm_num
    have h012 := c012 hif (Or.inr (Or.inr ht2))
    rw [hTag _ hs hne, hT.bvar_idx _ hs ht2, h012.1, h012.2]
    refine Or.inl ⟨hif, hsN, hdN, Or.inr (Or.inl ⟨ht2, rfl, rfl, Or.inl ⟨hk1, ?_⟩⟩)⟩
    rcases hkc with ⟨-, hsub⟩ | ⟨hk', -⟩ | ⟨hk', -⟩
    · rcases hsub with ⟨a, b, c'⟩ | ⟨a, b⟩ | ⟨a, b, c'⟩
      · have hne' : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 5) 0 ≠ 3 := by rw [b]; norm_num
        rw [hTag _ hdst hne', hT.bvar_idx _ hdst b]
        exact Or.inl ⟨a, b, c'⟩
      · exact Or.inr (Or.inl ⟨a, by rw [b]⟩)
      · have hne' : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 5) 0 ≠ 3 := by rw [b]; norm_num
        rw [hTag _ hdst hne', hT.bvar_idx _ hdst b]
        exact Or.inr (Or.inr ⟨a, b, c'⟩)
    · rw [hk1] at hk'; norm_num at hk'
    · rcases hk' with h | h <;> (rw [hk1] at h; norm_num at h)
  · exact absurd ht3 hL
  · have hne : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 ≠ 3 := by
      rcases ht45 with h | h <;> rw [h] <;> norm_num
    have ht45' : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 5) 0 = 4 ∨
        dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 5) 0 = 5 := by rw [tdt]; exact ht45
    have hne' : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 5) 0 ≠ 3 := by rw [tdt]; exact hne
    have h45 := c45 hif ht45
    rw [hTag _ hs hne, hTag _ hdst hne', (hBin _ hs ht45).1, (hBin _ hs ht45).2,
      (hBin _ hdst ht45').1, (hBin _ hdst ht45').2, h45.1, h45.2]
    exact Or.inl ⟨hif, hsN, hdN, Or.inr (Or.inr (Or.inr ⟨ht45, tdt, add_lt_add_right c1lt Rf,
      add_lt_add_right c2lt Rf, childT c1lt m1, childT c2lt m2⟩))⟩

private lemma rwShift_form (hT : TermShift c₀ d₀ c d N nT₀ nT)
    (hF : FormShift c₀ d₀ offF₀ c d offF N nF)
    (hR : ∀ x < nR₀, dagR c₀ d₀ offR₀ x 1 = 0 → dagR c₀ d₀ offR₀ x 2 = t0 →
      RwShiftAt c₀ d₀ offF₀ offR₀ c d offR N Rf x)
    {e : V} (he : e < nR₀) (hk1 : dagR c₀ d₀ offR₀ e 1 = 0) (hk2 : dagR c₀ d₀ offR₀ e 2 = t0)
    (hif : dagR c₀ d₀ offR₀ e 0 = 1)
    (h : RwRecOkV c₀ d₀ nT₀ nF offF₀ offR₀ e) : RwRecOkV c d nT nF offF offR (Rf + e) := by
  obtain ⟨r0, r1, r2, r3, rsT, rsF, c45, c012, cF01, cF27, cF89⟩ := hR e he hk1 hk2
  have natom : ∀ {t : V}, t = 0 ∨ t = 1 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 → ¬IsAtomTag t := by
    rintro t (rfl | rfl | rfl | rfl | rfl | rfl) <;> (rintro (h | h | h | h) <;> norm_num at h)
  have childT : ∀ {dp s t x : V}, x < e →
      RwChildMatchV c₀ d₀ offR₀ 0 (dagR c₀ d₀ offR₀ e 1) (dagR c₀ d₀ offR₀ e 2) dp s t x →
      RwChildMatchV c d offR 0 (dagR c₀ d₀ offR₀ e 1) (N + dagR c₀ d₀ offR₀ e 2) dp
        (N + s) (N + t) (Rf + x) := by
    intro dp s t x hx hm
    unfold RwChildMatchV at hm ⊢
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hm
    obtain ⟨q0, q1, q2, q3, qT, -⟩ := hR x (lt_trans hx he) (m1.trans hk1) (m2.trans hk2)
    exact ⟨by rw [q0]; exact m0, by rw [q1]; exact m1, by rw [q2, m2], by rw [q3]; exact m3,
      by rw [(qT m0).1, m4], by rw [(qT m0).2, m5]⟩
  have childF : ∀ {dp s t x : V}, x < e →
      RwChildMatchV c₀ d₀ offR₀ 1 (dagR c₀ d₀ offR₀ e 1) (dagR c₀ d₀ offR₀ e 2) dp s t x →
      RwChildMatchV c d offR 1 (dagR c₀ d₀ offR₀ e 1) (N + dagR c₀ d₀ offR₀ e 2) dp
        s t (Rf + x) := by
    intro dp s t x hx hm
    unfold RwChildMatchV at hm ⊢
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hm
    obtain ⟨q0, q1, q2, q3, -, qF, -⟩ := hR x (lt_trans hx he) (m1.trans hk1) (m2.trans hk2)
    exact ⟨by rw [q0]; exact m0, by rw [q1]; exact m1, by rw [q2, m2], by rw [q3]; exact m3,
      by rw [(qF m0).1, m4], by rw [(qF m0).2, m5]⟩
  simp only [RwRecOkV] at h ⊢
  obtain ⟨hk, hd, ht, hc⟩ := h
  have ht' : dagR c₀ d₀ offR₀ e 2 < nT₀ ∧ dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 2) 3 = 0 := by
    rcases ht with ⟨-, a, b⟩ | ⟨a, -⟩
    · exact ⟨a, b⟩
    · exact absurd hk1 a
  rw [r0, r1, r2, r3]
  refine ⟨hk, hd, Or.inl ⟨hk1, by rw [hT.nT_eq]; exact add_lt_add_right ht'.1 N,
    by rw [hT.minBv _ ht'.1]; exact ht'.2⟩, ?_⟩
  rcases hc with ⟨hif', -⟩ | ⟨-, hs, hdst, hkb, htg, hcase⟩
  · rw [hif] at hif'; norm_num at hif'
  rw [(rsF hif).1, (rsF hif).2, hF.tag _ hs, hF.tag _ hdst, hF.bv _ hs, hF.bv _ hdst]
  refine Or.inr ⟨hif, hs, hdst, hkb, htg, ?_⟩
  rcases hcase with ⟨ht, c1z, c2z⟩ | ⟨ht, c1lt, c2lt, m1, m2⟩ | ⟨ht, c1lt, c2lt, m1, m2⟩ |
      ⟨ht, c1lt, c2z, m1⟩
  · rw [(cF01 hif ht).1, (cF01 hif ht).2]
    exact Or.inl ⟨ht, rfl, rfl⟩
  · have hat : IsAtomTag (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0) := ht
    have hat' : IsAtomTag (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 5) 0) := by rw [htg]; exact ht
    have h27 := cF27 hif (ht.elim Or.inl fun h => Or.inr (h.elim Or.inl fun h => Or.inr (h.elim Or.inl fun h => Or.inr (Or.inl h))))
    rw [hF.atom_a1 _ hs hat, hF.atom_a2 _ hs hat, hF.atom_a1 _ hdst hat',
      hF.atom_a2 _ hdst hat', h27.1, h27.2]
    exact Or.inr (Or.inl ⟨ht, add_lt_add_right c1lt Rf, add_lt_add_right c2lt Rf,
      childT c1lt m1, childT c2lt m2⟩)
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0) := natom (Or.inr (Or.inr (ht.elim Or.inl fun h => Or.inr (Or.inl h))))
    have hna' : ¬IsAtomTag (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 5) 0) := by
      rw [htg]; exact hna
    have h27 := cF27 hif (Or.inr (Or.inr (Or.inr (Or.inr ht))))
    rw [hF.other_a1 _ hs hna, hF.other_a2 _ hs hna, hF.other_a1 _ hdst hna',
      hF.other_a2 _ hdst hna', h27.1, h27.2]
    exact Or.inr (Or.inr (Or.inl ⟨ht, add_lt_add_right c1lt Rf, add_lt_add_right c2lt Rf,
      childF c1lt m1, childF c2lt m2⟩))
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 4) 0) := natom (Or.inr (Or.inr (Or.inr (Or.inr ht))))
    have hna' : ¬IsAtomTag (dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ e 5) 0) := by
      rw [htg]; exact hna
    rw [hF.other_a1 _ hs hna, hF.other_a1 _ hdst hna', (cF89 hif ht).1, (cF89 hif ht).2]
    exact Or.inr (Or.inr (Or.inr ⟨ht, add_lt_add_right c1lt Rf, rfl, childF c1lt m1⟩))

/-- **Congruence for `RwRecOkV`.** A rewrite record with kind `0` and instantiation term `t0`
stays valid under the shift, unless its source is a free-variable leaf. -/
theorem RwRecOkV_shift (hT : TermShift c₀ d₀ c d N nT₀ nT)
    (hF : FormShift c₀ d₀ offF₀ c d offF N nF)
    (hTag : ∀ j < nT₀, dagT c₀ d₀ j 0 ≠ 3 → dagT c d (N + j) 0 = dagT c₀ d₀ j 0)
    (hBin : ∀ j < nT₀, dagT c₀ d₀ j 0 = 4 ∨ dagT c₀ d₀ j 0 = 5 →
      dagT c d (N + j) 1 = N + dagT c₀ d₀ j 1 ∧ dagT c d (N + j) 2 = N + dagT c₀ d₀ j 2)
    (hR : ∀ x < nR₀, dagR c₀ d₀ offR₀ x 1 = 0 → dagR c₀ d₀ offR₀ x 2 = t0 →
      RwShiftAt c₀ d₀ offF₀ offR₀ c d offR N Rf x)
    {e : V} (he : e < nR₀) (hk1 : dagR c₀ d₀ offR₀ e 1 = 0) (hk2 : dagR c₀ d₀ offR₀ e 2 = t0)
    (hleaf : dagR c₀ d₀ offR₀ e 0 = 0 → dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 = 3 →
      RwRecOkV c d nT nF offF offR (Rf + e))
    (h : RwRecOkV c₀ d₀ nT₀ nF offF₀ offR₀ e) : RwRecOkV c d nT nF offF offR (Rf + e) := by
  have hif : dagR c₀ d₀ offR₀ e 0 = 0 ∨ dagR c₀ d₀ offR₀ e 0 = 1 := by
    rcases h.2.2.2 with ⟨a, -⟩ | ⟨a, -⟩
    · exact Or.inl a
    · exact Or.inr a
  rcases hif with hif | hif
  · by_cases hL : dagT c₀ d₀ (dagR c₀ d₀ offR₀ e 4) 0 = 3
    · exact hleaf hif hL
    · exact rwShift_term hT hTag hBin hR he hk1 hk2 hif hL h
  · exact rwShift_form hT hF hR he hk1 hk2 hif h

end SOA.Logic.ArithPA
