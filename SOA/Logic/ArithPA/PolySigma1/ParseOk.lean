import SOA.Logic.ArithPA.PolySigma1.Block

set_option autoImplicit false

/-!
# From parse blocks to the parse band

* `ParseRecOkV_of_PRecOkV`: a block entry read with absolute end positions is a valid parse
  record;
* `dual_horner`: the Horner array of the polarity-flipped tokens of a block.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section

variable {tF fF : V → V → V} {nT nF nP offF offP c d cb db : V}

/-- A block entry, read with absolute end positions in an array holding the same term and formula
records, is a valid parse record. -/
theorem ParseRecOkV_of_PRecOkV
    (hT : ∀ i < nT, ∀ k < 3, dagT c d i k = tF i k)
    (hF : ∀ i < nF, ∀ k < 3, dagF c d offF i k = fF i k)
    (hP : ∀ j < nP, dagP c d offP j 0 = pbF cb db j 0 ∧ dagP c d offP j 1 = j + pbF cb db j 1 ∧
      dagP c d offP j 2 = pbF cb db j 2 ∧ dagP c d offP j 3 = pbF cb db j 3)
    {j : V} (hj : j < nP) (h : PRecOkV tF fF nT nF cb db nP j) :
    ParseRecOkV c d nT nF nP offF offP j := by
  obtain ⟨hpos, hle, hc⟩ := h
  obtain ⟨p0, p1, p2, p3⟩ := hP j hj
  simp only [ParseRecOkV]
  rw [p0, p1, p2, p3]
  refine ⟨lt_add_of_pos_right j hpos, hle, ?_⟩
  rcases hc with ⟨b1, hl⟩ | ⟨a, b, hu⟩ | ⟨a, a2, b, hb⟩
  · rcases hl with ⟨f0, hn, ht⟩ | ⟨f1, hn, ht⟩
    · refine Or.inl ⟨f0, hn, ?_⟩
      rcases ht with ⟨t, e⟩ | ⟨t, e⟩ | ⟨t, e, e'⟩
      · exact Or.inl ⟨t, by rw [b1], by rw [hT _ hn 0 (by norm_num)]; exact e⟩
      · exact Or.inr (Or.inl ⟨t, by rw [b1], by rw [hT _ hn 0 (by norm_num)]; exact e⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t, by rw [b1], by rw [hT _ hn 0 (by norm_num)]; exact e,
          by rw [hT _ hn 1 (by norm_num)]; exact e'⟩))
    · refine Or.inr ⟨f1, hn, ?_⟩
      rcases ht with ⟨t, e⟩ | ⟨t, e⟩
      · exact Or.inl ⟨t, by rw [b1], by rw [hF _ hn 0 (by norm_num)]; exact e⟩
      · exact Or.inr (Or.inl ⟨t, by rw [b1], by rw [hF _ hn 0 (by norm_num)]; exact e⟩)
  · obtain ⟨-, q1, q2, q3⟩ := hP (j + 1) a
    rcases hu with ⟨f0, hn, t, g0, tg, hn1, tg1, ea⟩ | ⟨f1, hn, t, g1, tg, ea⟩
    · exact Or.inl ⟨f0, hn, Or.inr (Or.inr (Or.inr (Or.inl ⟨t, a, by rw [q3]; exact g0,
        by rw [q1, b]; ring, by rw [hT _ hn 0 (by norm_num)]; exact tg, by rw [q2]; exact hn1,
        by rw [q2, hT _ hn1 0 (by norm_num)]; exact tg1,
        by rw [q2, hT _ hn 1 (by norm_num), hT _ hn1 1 (by norm_num)]; exact ea⟩)))⟩
    · exact Or.inr ⟨f1, hn, Or.inr (Or.inr (Or.inr (Or.inr ⟨t, a, by rw [q3]; exact g1,
        by rw [q1, b]; ring, by rw [hF _ hn 0 (by norm_num)]; exact tg,
        by rw [q2, hF _ hn 1 (by norm_num)]; exact ea⟩)))⟩
  · obtain ⟨-, q1, q2, q3⟩ := hP (j + 1) a
    obtain ⟨-, r1, r2, r3⟩ := hP (j + 1 + pbF cb db (j + 1) 1) a2
    rcases hb with ⟨f0, hn, t, g1, g2, tg, e1, e2⟩ | ⟨f1, hn, tg, e1, e2, ⟨t, g1, g2⟩ | ⟨t, g1, g2⟩⟩
    · exact Or.inl ⟨f0, hn, Or.inr (Or.inr (Or.inr (Or.inr ⟨t, a, by rw [q3]; exact g1,
        by rw [q1]; exact a2, by rw [q1, r3]; exact g2, by rw [q1, r1, b]; ring,
        by rw [hT _ hn 0 (by norm_num)]; exact tg, by rw [q2, hT _ hn 1 (by norm_num)]; exact e1,
        by rw [q1, r2, hT _ hn 2 (by norm_num)]; exact e2⟩)))⟩
    · exact Or.inr ⟨f1, hn, Or.inr (Or.inr (Or.inl ⟨t, a, by rw [q3]; exact g1,
        by rw [q1]; exact a2, by rw [q1, r3]; exact g2, by rw [q1, r1, b]; ring,
        by rw [hF _ hn 0 (by norm_num)]; exact tg, by rw [q2, hF _ hn 1 (by norm_num)]; exact e1,
        by rw [q1, r2, hF _ hn 2 (by norm_num)]; exact e2⟩))⟩
    · exact Or.inr ⟨f1, hn, Or.inr (Or.inr (Or.inr (Or.inl ⟨t, a, by rw [q3]; exact g1,
        by rw [q1]; exact a2, by rw [q1, r3]; exact g2, by rw [q1, r1, b]; ring,
        by rw [hF _ hn 0 (by norm_num)]; exact tg, by rw [q2, hF _ hn 1 (by norm_num)]; exact e1,
        by rw [q1, r2, hF _ hn 2 (by norm_num)]; exact e2⟩)))⟩

end

/-- The polarity flip of a token is a token. -/
lemma flipTokV_lt {t : V} (h : t ≤ 16) : flipTokV t < 17 := by
  rcases FlipTokRelV_flipTokV t with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ |
      ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨a, -⟩
  · rw [e]; exact lt_of_le_of_lt h (by norm_num)
  all_goals first
    | (rw [e]; norm_num)
    | exact absurd h (not_le.mpr a)

/-- The Horner array of the polarity-flipped tokens of a block. -/
theorem dual_horner (cb db L : V) :
    ∃ cD dD : V, beta cD dD L = 0 ∧
      ∀ j < L, beta cD dD j = flipTokV (pbF cb db j 0) + 32 * beta cD dD (j + 1) := by
  obtain ⟨c', d', h0, hstep⟩ := rec_band
    (G := fun i x : V => flipTokV (beta cb db (4 * (L - 1 - i))) + 32 * x) (by definability) 0 L
  obtain ⟨cD, dD, hD⟩ := beta_realize (f := fun j : V => beta c' d' (L - j)) (by definability)
    (L + 1)
  refine ⟨cD, dD, by rw [hD L (by simp), tsub_self, h0], fun j hj => ?_⟩
  obtain ⟨z, hz⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp hj)
  have q1 : L - j = z + 1 := by rw [hz, add_assoc, add_tsub_cancel_left, add_comm]
  have q2 : L - (j + 1) = z := by rw [hz, add_tsub_cancel_left]
  have q3 : L - 1 - z = j := by
    rw [FFL.FirstOrder.Arithmetic.sub_sub, hz, add_assoc, add_tsub_cancel_right]
  have hzL : z < L := by
    rw [hz, add_comm (j + 1) z, ← add_assoc]; exact lt_of_le_of_lt le_self_add (lt_add_one _)
  rw [hD j (lt_trans hj (lt_add_one L)), hD (j + 1) (add_lt_add_left hj 1), q1, q2,
    hstep z hzL, q3]
  simp [pbF]

end SOA.Logic.ArithPA
