import SOA.Logic.ArithPA.InternalDAG

set_option autoImplicit false

/-!
# Formula records are invariant under shifting the term band

`FormStructOkV` and `FormNegOkV` read a term record only through its `minBv`, its `pos`, and
whether it is the bound variable `#0`. So they survive any re-indexing `j ↦ N + j` of the term
band that preserves those three readings (`TermShift`), provided the atomic formula records
follow the re-indexing (`FormShift`). The records at the shifted positions may otherwise differ:
this is what lets a free-variable leaf be overwritten by the top node of a numeral.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The tags of atomic formula records, the only ones whose arguments are term indices. -/
def IsAtomTag (t : V) : Prop := t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5

/-- The term band of `(c, d)` is that of `(c₀, d₀)` moved up by `N`, as far as formula records
can tell: `minBv`, `pos`, and being the bound variable with a given index are preserved. -/
structure TermShift (c₀ d₀ c d N nT₀ nT : V) : Prop where
  nT_eq : nT = N + nT₀
  minBv : ∀ j < nT₀, dagT c d (N + j) 3 = dagT c₀ d₀ j 3
  pos : ∀ j < nT₀, dagT c d (N + j) 4 = dagT c₀ d₀ j 4
  bvar_iff : ∀ j < nT₀, (dagT c d (N + j) 0 = 2 ↔ dagT c₀ d₀ j 0 = 2)
  bvar_idx : ∀ j < nT₀, dagT c₀ d₀ j 0 = 2 → dagT c d (N + j) 1 = dagT c₀ d₀ j 1

/-- The formula band of `(c, d)` is that of `(c₀, d₀)` with the term arguments of atomic records
moved up by `N`. -/
structure FormShift (c₀ d₀ offF₀ c d offF N nF : V) : Prop where
  tag : ∀ i < nF, dagF c d offF i 0 = dagF c₀ d₀ offF₀ i 0
  bv : ∀ i < nF, dagF c d offF i 3 = dagF c₀ d₀ offF₀ i 3
  neg : ∀ i < nF, dagF c d offF i 4 = dagF c₀ d₀ offF₀ i 4
  sr : ∀ i < nF, dagF c d offF i 5 = dagF c₀ d₀ offF₀ i 5
  pr : ∀ i < nF, dagF c d offF i 6 = dagF c₀ d₀ offF₀ i 6
  atom_a1 : ∀ i < nF, IsAtomTag (dagF c₀ d₀ offF₀ i 0) →
    dagF c d offF i 1 = N + dagF c₀ d₀ offF₀ i 1
  atom_a2 : ∀ i < nF, IsAtomTag (dagF c₀ d₀ offF₀ i 0) →
    dagF c d offF i 2 = N + dagF c₀ d₀ offF₀ i 2
  other_a1 : ∀ i < nF, ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) →
    dagF c d offF i 1 = dagF c₀ d₀ offF₀ i 1
  other_a2 : ∀ i < nF, ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) →
    dagF c d offF i 2 = dagF c₀ d₀ offF₀ i 2

section

variable {c₀ d₀ offF₀ c d offF N nT₀ nT nF : V}

private lemma not_atom_of_eq {t : V} (h : t = 0 ∨ t = 1 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9) :
    ¬IsAtomTag t := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rintro (h | h | h | h) <;> norm_num at h)

/-- Bounded-universal bodies are recognised identically before and after a term shift. -/
lemma IsBallBodyV_shift (hT : TermShift c₀ d₀ c d N nT₀ nT)
    (hF : FormShift c₀ d₀ offF₀ c d offF N nF) {body : V} (hb : body < nF) :
    IsBallBodyV c d nT nF offF body ↔ IsBallBodyV c₀ d₀ nT₀ nF offF₀ body := by
  simp only [IsBallBodyV]
  rw [hF.tag body hb]
  constructor
  · rintro ⟨h7, h⟩
    have hna := not_atom_of_eq (Or.inr (Or.inr (Or.inr (Or.inl h7))))
    rw [hF.other_a1 body hb hna, hF.other_a2 body hb hna] at h
    obtain ⟨h1, h2, h5, hs, hp, h⟩ := h
    rw [hF.tag _ h1] at h5
    have hat : IsAtomTag (dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ body 1) 0) :=
      Or.inr (Or.inr (Or.inr h5))
    rw [hF.sr _ h2] at hs; rw [hF.pr _ h2] at hp
    rw [hF.atom_a1 _ h1 hat, hF.atom_a2 _ h1 hat, hT.nT_eq] at h
    obtain ⟨l1, l2, t0, t1, t4⟩ := h
    have l1' := lt_of_add_lt_add_left l1
    have l2' := lt_of_add_lt_add_left l2
    have t0' := (hT.bvar_iff _ l1').mp t0
    rw [hT.bvar_idx _ l1' t0'] at t1
    rw [hT.pos _ l2'] at t4
    exact ⟨h7, h1, h2, h5, hs, hp, l1', l2', t0', t1, t4⟩
  · rintro ⟨h7, h1, h2, h5, hs, hp, l1, l2, t0, t1, t4⟩
    have hna := not_atom_of_eq (Or.inr (Or.inr (Or.inr (Or.inl h7))))
    have hat : IsAtomTag (dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ body 1) 0) :=
      Or.inr (Or.inr (Or.inr h5))
    rw [hF.other_a1 body hb hna, hF.other_a2 body hb hna, hF.tag _ h1, hF.sr _ h2, hF.pr _ h2,
      hF.atom_a1 _ h1 hat, hF.atom_a2 _ h1 hat, hT.nT_eq, hT.bvar_idx _ l1 t0, hT.pos _ l2]
    exact ⟨h7, h1, h2, h5, hs, hp, add_lt_add_right l1 N, add_lt_add_right l2 N,
      (hT.bvar_iff _ l1).mpr t0, t1, t4⟩

/-- Bounded-existential bodies are recognised identically before and after a term shift. -/
lemma IsBexBodyV_shift (hT : TermShift c₀ d₀ c d N nT₀ nT)
    (hF : FormShift c₀ d₀ offF₀ c d offF N nF) {body : V} (hb : body < nF) :
    IsBexBodyV c d nT nF offF body ↔ IsBexBodyV c₀ d₀ nT₀ nF offF₀ body := by
  simp only [IsBexBodyV]
  rw [hF.tag body hb]
  constructor
  · rintro ⟨h6, h⟩
    have hna := not_atom_of_eq (Or.inr (Or.inr (Or.inl h6)))
    rw [hF.other_a1 body hb hna, hF.other_a2 body hb hna] at h
    obtain ⟨h1, h2, h4, hs, hp, h⟩ := h
    rw [hF.tag _ h1] at h4
    have hat : IsAtomTag (dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ body 1) 0) :=
      Or.inr (Or.inr (Or.inl h4))
    rw [hF.sr _ h2] at hs; rw [hF.pr _ h2] at hp
    rw [hF.atom_a1 _ h1 hat, hF.atom_a2 _ h1 hat, hT.nT_eq] at h
    obtain ⟨l1, l2, t0, t1, t4⟩ := h
    have l1' := lt_of_add_lt_add_left l1
    have l2' := lt_of_add_lt_add_left l2
    have t0' := (hT.bvar_iff _ l1').mp t0
    rw [hT.bvar_idx _ l1' t0'] at t1
    rw [hT.pos _ l2'] at t4
    exact ⟨h6, h1, h2, h4, hs, hp, l1', l2', t0', t1, t4⟩
  · rintro ⟨h6, h1, h2, h4, hs, hp, l1, l2, t0, t1, t4⟩
    have hna := not_atom_of_eq (Or.inr (Or.inr (Or.inl h6)))
    have hat : IsAtomTag (dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ body 1) 0) :=
      Or.inr (Or.inr (Or.inl h4))
    rw [hF.other_a1 body hb hna, hF.other_a2 body hb hna, hF.tag _ h1, hF.sr _ h2, hF.pr _ h2,
      hF.atom_a1 _ h1 hat, hF.atom_a2 _ h1 hat, hT.nT_eq, hT.bvar_idx _ l1 t0, hT.pos _ l2]
    exact ⟨h6, h1, h2, h4, hs, hp, add_lt_add_right l1 N, add_lt_add_right l2 N,
      (hT.bvar_iff _ l1).mpr t0, t1, t4⟩

/-- **Congruence for `FormStructOkV`.** Structural validity of a formula record survives a term
shift. -/
theorem FormStructOkV_shift (hT : TermShift c₀ d₀ c d N nT₀ nT)
    (hF : FormShift c₀ d₀ offF₀ c d offF N nF) {i : V} (hi : i < nF)
    (h : FormStructOkV c₀ d₀ nT₀ nF offF₀ i) : FormStructOkV c d nT nF offF i := by
  simp only [FormStructOkV] at h ⊢
  obtain ⟨hbv, hneg, hc⟩ := h
  rw [hF.tag i hi, hF.bv i hi, hF.neg i hi, hF.sr i hi, hF.pr i hi]
  refine ⟨hbv, hneg, ?_⟩
  rcases hc with ⟨ht, h1, h2, hs, hp⟩ | ⟨ht, h1, h2, hs, hp, m1, m2⟩ |
      ⟨ht, h1, h2, b1, b2, ms, mp⟩ | ⟨ht, h1, h2, b1, hq⟩ | ⟨ht, h1, h2, b1, hq⟩
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    rw [hF.other_a1 i hi hna, hF.other_a2 i hi hna]
    exact Or.inl ⟨ht, h1, h2, hs, hp⟩
  · have hat : IsAtomTag (dagF c₀ d₀ offF₀ i 0) := ht
    rw [hF.atom_a1 i hi hat, hF.atom_a2 i hi hat, hT.nT_eq, hT.minBv _ h1, hT.minBv _ h2]
    exact Or.inr (Or.inl ⟨ht, add_lt_add_right h1 N, add_lt_add_right h2 N, hs, hp, m1, m2⟩)
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    have l1 := lt_trans h1 hi
    have l2 := lt_trans h2 hi
    rw [hF.other_a1 i hi hna, hF.other_a2 i hi hna, hF.bv _ l1, hF.bv _ l2, hF.sr _ l1,
      hF.sr _ l2, hF.pr _ l1, hF.pr _ l2]
    exact Or.inr (Or.inr (Or.inl ⟨ht, h1, h2, b1, b2, ms, mp⟩))
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    have l1 := lt_trans h1 hi
    rw [hF.other_a1 i hi hna, hF.other_a2 i hi hna, hF.bv _ l1, hF.pr _ l1,
      IsBallBodyV_shift hT hF l1]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, h1, h2, b1, hq⟩)))
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    have l1 := lt_trans h1 hi
    rw [hF.other_a1 i hi hna, hF.other_a2 i hi hna, hF.bv _ l1, hF.sr _ l1,
      IsBexBodyV_shift hT hF l1]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, h1, h2, b1, hq⟩)))

/-- **Congruence for `FormNegOkV`.** De Morgan consistency of a formula record survives a term
shift. -/
theorem FormNegOkV_shift (hF : FormShift c₀ d₀ offF₀ c d offF N nF) {i : V} (hi : i < nF)
    (h : FormNegOkV c₀ d₀ nF offF₀ i) : FormNegOkV c d nF offF i := by
  simp only [FormNegOkV] at h ⊢
  obtain ⟨hneg, n4, n3, n5, n6, hc⟩ := h
  rw [hF.tag i hi, hF.bv i hi, hF.neg i hi, hF.sr i hi, hF.pr i hi, hF.tag _ hneg,
    hF.bv _ hneg, hF.neg _ hneg, hF.sr _ hneg, hF.pr _ hneg]
  refine ⟨hneg, n4, n3, n5, n6, ?_⟩
  -- the negation of an atom is an atom, and of a non-atom a non-atom
  have atom : ∀ {t t' : V}, dagF c₀ d₀ offF₀ i 0 = t →
      dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ i 4) 0 = t' → IsAtomTag t → IsAtomTag t' →
      dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ i 4) 1 = dagF c₀ d₀ offF₀ i 1 →
      dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ i 4) 2 = dagF c₀ d₀ offF₀ i 2 →
      dagF c d offF (dagF c₀ d₀ offF₀ i 4) 1 = dagF c d offF i 1 ∧
      dagF c d offF (dagF c₀ d₀ offF₀ i 4) 2 = dagF c d offF i 2 := by
    intro t t' ht ht' hat hat' e1 e2
    rw [hF.atom_a1 _ hneg (ht' ▸ hat'), hF.atom_a2 _ hneg (ht' ▸ hat'),
      hF.atom_a1 i hi (ht ▸ hat), hF.atom_a2 i hi (ht ▸ hat), e1, e2]
    exact ⟨rfl, rfl⟩
  have other1 : ∀ {t' : V}, dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ i 4) 0 = t' →
      (t' = 6 ∨ t' = 7 ∨ t' = 8 ∨ t' = 9) →
      dagF c d offF (dagF c₀ d₀ offF₀ i 4) 1 = dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ i 4) 1 ∧
      dagF c d offF (dagF c₀ d₀ offF₀ i 4) 2 = dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ i 4) 2 := by
    intro t' ht' h'
    have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ (dagF c₀ d₀ offF₀ i 4) 0) :=
      not_atom_of_eq (by rw [ht']; tauto)
    exact ⟨hF.other_a1 _ hneg hna, hF.other_a2 _ hneg hna⟩
  rcases hc with ⟨ht, hn⟩ | ⟨ht, hn⟩ | ⟨ht, hn, e1, e2⟩ | ⟨ht, hn, e1, e2⟩ | ⟨ht, hn, e1, e2⟩ |
      ⟨ht, hn, e1, e2⟩ | ⟨ht, hn, l1, l2, e1, e2⟩ | ⟨ht, hn, l1, l2, e1, e2⟩ |
      ⟨ht, hn, l1, e1⟩ | ⟨ht, hn, l1, e1⟩
  · exact Or.inl ⟨ht, hn⟩
  · exact Or.inr (Or.inl ⟨ht, hn⟩)
  · obtain ⟨a, b⟩ := atom ht hn (Or.inl rfl) (Or.inr (Or.inl rfl)) e1 e2
    exact Or.inr (Or.inr (Or.inl ⟨ht, hn, a, b⟩))
  · obtain ⟨a, b⟩ := atom ht hn (Or.inr (Or.inl rfl)) (Or.inl rfl) e1 e2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hn, a, b⟩)))
  · obtain ⟨a, b⟩ := atom ht hn (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) e1 e2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hn, a, b⟩))))
  · obtain ⟨a, b⟩ := atom ht hn (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl))) e1 e2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hn, a, b⟩)))))
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    obtain ⟨a, b⟩ := other1 hn (by tauto)
    rw [hF.other_a1 i hi hna, hF.other_a2 i hi hna, a, b, hF.neg _ l1, hF.neg _ l2]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hn, l1, l2, e1, e2⟩))))))
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    obtain ⟨a, b⟩ := other1 hn (by tauto)
    rw [hF.other_a1 i hi hna, hF.other_a2 i hi hna, a, b, hF.neg _ l1, hF.neg _ l2]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨ht, hn, l1, l2, e1, e2⟩)))))))
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    obtain ⟨a, -⟩ := other1 hn (by tauto)
    rw [hF.other_a1 i hi hna, a, hF.neg _ l1]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨ht, hn, l1, e1⟩))))))))
  · have hna : ¬IsAtomTag (dagF c₀ d₀ offF₀ i 0) := not_atom_of_eq (by tauto)
    obtain ⟨a, -⟩ := other1 hn (by tauto)
    rw [hF.other_a1 i hi hna, a, hF.neg _ l1]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨ht, hn, l1, e1⟩))))))))

/-- **Congruence for `TermRecOkV`.** A term record moved up by `N`, with the arguments of a
sum or product moved with it, stays valid. -/
theorem TermRecOkV_shift (hT : TermShift c₀ d₀ c d N nT₀ nT) {j : V} (hj : j < nT₀)
    (h0 : dagT c d (N + j) 0 = dagT c₀ d₀ j 0)
    (hbin : dagT c₀ d₀ j 0 = 4 ∨ dagT c₀ d₀ j 0 = 5 →
      dagT c d (N + j) 1 = N + dagT c₀ d₀ j 1 ∧ dagT c d (N + j) 2 = N + dagT c₀ d₀ j 2)
    (hleaf : ¬(dagT c₀ d₀ j 0 = 4 ∨ dagT c₀ d₀ j 0 = 5) →
      dagT c d (N + j) 1 = dagT c₀ d₀ j 1 ∧ dagT c d (N + j) 2 = dagT c₀ d₀ j 2)
    (h : TermRecOkV c₀ d₀ j) : TermRecOkV c d (N + j) := by
  simp only [TermRecOkV] at h ⊢
  rw [h0, hT.minBv j hj, hT.pos j hj]
  have not45 : ∀ {t : V}, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 → ¬(t = 4 ∨ t = 5) := by
    rintro t (rfl | rfl | rfl | rfl) <;> (rintro (h | h) <;> norm_num at h)
  rcases h with ⟨ht, a1, a2, mb, ps⟩ | ⟨ht, a2, mb, hp⟩ | ⟨ht, a2, mb, ps⟩ | ⟨ht, l1, l2, mx, mn⟩
  · obtain ⟨e1, e2⟩ := hleaf (not45 (by tauto))
    rw [e1, e2]; exact Or.inl ⟨ht, a1, a2, mb, ps⟩
  · obtain ⟨e1, e2⟩ := hleaf (not45 (by tauto))
    rw [e1, e2]; exact Or.inr (Or.inl ⟨ht, a2, mb, hp⟩)
  · obtain ⟨e1, e2⟩ := hleaf (not45 (by tauto))
    rw [e2]; exact Or.inr (Or.inr (Or.inl ⟨ht, a2, mb, ps⟩))
  · obtain ⟨e1, e2⟩ := hbin ht
    rw [e1, e2, hT.minBv _ (lt_trans l1 hj), hT.minBv _ (lt_trans l2 hj),
      hT.pos _ (lt_trans l1 hj), hT.pos _ (lt_trans l2 hj)]
    exact Or.inr (Or.inr (Or.inr ⟨ht, add_lt_add_right l1 N, add_lt_add_right l2 N, mx, mn⟩))

end

end SOA.Logic.ArithPA
