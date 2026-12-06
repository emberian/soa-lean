import SOA.Logic.ArithPA.PolySigma1.Compile

set_option autoImplicit false

/-!
# Polynomial inner necessitation

`boxCoreV_inner_nec`: in every model of `𝗜𝚺₁`, a proof of `x` of length at most `a` yields a proof
of the sentence "`x` has a proof of length at most `a`" of length polynomial in `a`.

A proof that ends in falsity proves every sentence at the same length. Otherwise `x` is read off
the proof, so it is bounded by the proof's code; the proof is re-packed with a code of polynomial
bit length (`boxCoreV_small_witness`), the verifier formula is compiled at the numerals of the
code (`compiles_of_noNestedBall`), and one valid rule introduces the existential quantifiers.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

universe u

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma beta_le_code (c d i : V) : beta c d i ≤ c := by
  have hrel : BetaRel c d i (beta c d i) := (BetaRel_iff_eq_beta _ _ _ _).mpr rfl
  rcases hrel with ⟨q, _, heq, _⟩
  conv_rhs => rw [heq]
  exact le_add_self

/-- A valid proof either ends in falsity, and then proves everything, or its conclusion is
bounded by its code. -/
lemma validDAGV_concl {r : Bool} {c d a x : V} (h : ValidDAGV r c d a x) :
    (∀ y, ValidDAGV r c d a y) ∨ x ≤ c := by
  obtain ⟨nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hTerms, hForms, hRws, hParse, hSteps,
    hConcl⟩ := h
  rcases hConcl with ⟨lastIdx, hlastLt, hlastEq, hbot | hnorm⟩
  · exact Or.inl fun y => ⟨nT, hT, nF, hF, nR, hR, nS, hS, nP, hP, cP, hcP,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hTerms, hForms, hRws, hParse, hSteps,
      lastIdx, hlastLt, hlastEq, Or.inl hbot⟩
  · obtain ⟨_, _, len, _, _, hhor⟩ := hnorm
    exact Or.inr (le_trans (le_of_le_of_eq le_self_add hhor.symm) (beta_le_code _ _ _))

lemma codeBoxV_eq_substVec (r : Bool) (a x : V) : codeBoxV r a x = substBnumVecV (boxSemiOf r) ![a, x] := by
  cases r <;> rfl

/-! ### The bit lengths of a small proof code -/

/-- A bound, in `N = a + 1`, on everything the compilation of a small proof code needs. -/
noncomputable def necL (N : V) : V :=
  ((340 : ℕ) : V) * N * (N + (((250 : ℕ) : V) * N * N + ((20 : ℕ) : V))) + ((1 : ℕ) : V) +
    ((33 : ℕ) : V) * N + ((22 : ℕ) : V) + (((250 : ℕ) : V) * N * N + ((20 : ℕ) : V))

lemma necL_PL {N : V} (h1 : 1 ≤ N) : PL N (necL N)
    ((340 * 1 + 340 + 1) * (1 + ((250 * 1 + 250 + 1) * 1 + (250 * 1 + 250 + 1) + 1 + 20)) +
        (340 * 1 + 340 + 1) + (1 + ((250 * 1 + 250 + 1) * 1 + (250 * 1 + 250 + 1) + 1 + 20)) + 1 +
      (33 * 1 + 33 + 1) + 22 + ((250 * 1 + 250 + 1) * 1 + (250 * 1 + 250 + 1) + 1 + 20)) :=
  PL.add h1 (PL.add h1 (PL.add h1 (PL.add h1
    (PL.mul h1 (PL.mul h1 (PL.nat h1 340) PL.self)
      (PL.add h1 PL.self (PL.add h1 (PL.mul h1 (PL.mul h1 (PL.nat h1 250) PL.self) PL.self)
        (PL.nat h1 20))))
    (PL.nat h1 1)) (PL.mul h1 (PL.nat h1 33) PL.self)) (PL.nat h1 22))
    (PL.add h1 (PL.mul h1 (PL.mul h1 (PL.nat h1 250) PL.self) PL.self) (PL.nat h1 20))

lemma nec_len {c d a x : V} (hd : ‖d‖ ≤ 250 * (a + 1) * (‖a‖ + 1) + 20)
    (hc : ‖c‖ ≤ 340 * (a + 1) * (‖a‖ + ‖d‖ + 1) + 1) (hx : x ≤ c) :
    ‖c‖ ≤ necL (a + 1) ∧ ‖d‖ ≤ necL (a + 1) ∧ ‖a‖ ≤ necL (a + 1) ∧ ‖x‖ ≤ necL (a + 1) ∧
      ‖c + 33 * a + 20‖ ≤ necL (a + 1) ∧ a + 1 ≤ necL (a + 1) ∧ 1 ≤ necL (a + 1) := by
  have hN : ‖a‖ + 1 ≤ a + 1 := add_le_add (length_le a) (le_refl _)
  have hD : ‖d‖ ≤ 250 * (a + 1) * (a + 1) + 20 :=
    le_trans hd (add_le_add (mul_le_mul (le_refl _) hN (by simp) (by simp)) (le_refl _))
  have hsum : ‖a‖ + ‖d‖ + 1 ≤ a + 1 + (250 * (a + 1) * (a + 1) + 20) := by
    calc ‖a‖ + ‖d‖ + 1 = ‖a‖ + 1 + ‖d‖ := by ring
      _ ≤ a + 1 + (250 * (a + 1) * (a + 1) + 20) := add_le_add hN hD
  have hC : ‖c‖ ≤ 340 * (a + 1) * (a + 1 + (250 * (a + 1) * (a + 1) + 20)) + 1 :=
    le_trans hc (add_le_add (mul_le_mul (le_refl _) hsum (by simp) (by simp)) (le_refl _))
  have h33 : ‖33 * a‖ ≤ 33 * (a + 1) :=
    le_trans (length_le _) (mul_le_mul (le_refl _) le_self_add (by simp) (by simp))
  have hW : ‖c + 33 * a + 20‖ ≤
      340 * (a + 1) * (a + 1 + (250 * (a + 1) * (a + 1) + 20)) + 1 + 33 * (a + 1) + 22 := by
    calc ‖c + 33 * a + 20‖ ≤ ‖c + 33 * a‖ + ‖(20 : V)‖ + 1 := length_add_le' _ _
      _ ≤ ‖c‖ + ‖33 * a‖ + 1 + 20 + 1 :=
          add_le_add (add_le_add (length_add_le' _ _) (length_le _)) (le_refl _)
      _ ≤ 340 * (a + 1) * (a + 1 + (250 * (a + 1) * (a + 1) + 20)) + 1 + 33 * (a + 1) + 1 + 20 + 1 :=
          add_le_add (add_le_add (add_le_add (add_le_add hC h33) (le_refl _)) (le_refl _))
            (le_refl _)
      _ = 340 * (a + 1) * (a + 1 + (250 * (a + 1) * (a + 1) + 20)) + 1 + 33 * (a + 1) + 22 := by
          ring
  have hNN : a + 1 ≤ 33 * (a + 1) := by
    calc a + 1 ≤ a + 1 + 32 * (a + 1) := le_self_add
      _ = 33 * (a + 1) := by ring
  have hL : necL (a + 1) =
      340 * (a + 1) * (a + 1 + (250 * (a + 1) * (a + 1) + 20)) + 1 + 33 * (a + 1) + 22 +
        (250 * (a + 1) * (a + 1) + 20) := by
    simp only [necL, Nat.cast_ofNat, Nat.cast_one]
  rw [hL]
  have hCL : ‖c‖ ≤ 340 * (a + 1) * (a + 1 + (250 * (a + 1) * (a + 1) + 20)) + 1 + 33 * (a + 1) + 22 +
      (250 * (a + 1) * (a + 1) + 20) :=
    le_trans hC (le_trans le_self_add (le_trans le_self_add le_self_add))
  have hNL : a + 1 ≤ 340 * (a + 1) * (a + 1 + (250 * (a + 1) * (a + 1) + 20)) + 1 + 33 * (a + 1) + 22 +
      (250 * (a + 1) * (a + 1) + 20) :=
    le_trans hNN (le_trans le_add_self (le_trans le_self_add le_self_add))
  exact ⟨hCL, le_trans hD le_add_self, le_trans (le_trans (length_le a) le_self_add) hNL,
    le_trans (length_monotone hx) hCL, le_trans hW le_self_add, hNL, le_trans le_add_self hNL⟩

/-! ### The normal case -/

theorem nec_normal (r : Bool) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (c d a x : V),
      ValidDAGV r c d a x → x ≤ c → ‖d‖ ≤ 250 * (a + 1) * (‖a‖ + 1) + 20 →
      ‖c‖ ≤ 340 * (a + 1) * (‖a‖ + ‖d‖ + 1) + 1 →
      BoxCoreV true ((k : V) * (a + 1) ^ k) (codeBoxV r a x) := by
  obtain ⟨kc, hcomp⟩ := compiles_of_noNestedBall.{u} (validDAGBodyAST r)
    (validDAGBodyAST_noNestedBall r)
  obtain ⟨cw, hw⟩ := box_rule1 (lowRank_toForm (validDAGBodyAST r))
    (lowRank_boxAt r (#2 : ClosedSemiterm ℒₒᵣ 4) #3) (fun V _ _ e h => by
      have he : e = ![e 0, e 1, e 2, e 3] := by funext i; fin_cases i <;> rfl
      have hv : V ⊧/![e 0, e 1, e 2, e 3] (validDAGBodyAST r).toForm := by rw [← he]; exact h
      rw [eval_boxAt]
      exact ⟨_, _, (validDAGBody_eval r _ _ _ _).mp (by rw [validDAGBody_eq_toForm]; exact hv)⟩)
  exact ⟨_, fun {V} _ _ c d a x hv hxc hd hc =>
    have h1 : (1 : V) ≤ a + 1 := le_add_self
    box_of_PL (PL.add h1
        (PL.mul h1 (PL.nat h1 (cw * (4 + 1) + 1)) (PL.add h1 (necL_PL h1) (PL.one h1)))
        (PL.comp h1 (necL_PL h1) (PL.rfl' (necL (a + 1)) kc)))
      (by
        obtain ⟨hcL, hdL, haL, hxL, hWL, hNL, h1L⟩ := nec_len hd hc hxc
        have hE : ∀ i, ‖(![c, d, a, x] : Fin 4 → V) i‖ ≤ necL (a + 1) :=
          len_vcons hcL (len_vcons hdL (len_vcons haL (len_vcons hxL len_vnil)))
        have hb := hcomp a (c + 33 * a + 20) (necL (a + 1)) ![c, d, a, x] h1L hNL hWL hE
          (validDAGBodyAST_evalBounded r hv)
        have hr := hw ![c, d, a, x] _ hb
        have e1 : substBnumVecV (boxAt r (#2 : ClosedSemiterm ℒₒᵣ 4) #3) ![c, d, a, x] =
            codeBoxV r a x := by
          rw [codeBoxV_eq_substVec]
          exact subst_termIs _ (termIs_cons (termIs_bvar' rfl)
            (termIs_cons (termIs_bvar' rfl) termIs_nil))
        rw [e1] at hr
        exact boxCoreV_mono (by simpa using rule_cost cw 1 ![c, d, a, x] (necL (a + 1)) _ hE) hr)⟩

/-! ### Inner necessitation -/

/-- **Polynomial inner necessitation**, for `𝗣𝗔` (`false`) and `𝗜𝚺₁` (`true`), in every model of
`𝗜𝚺₁`. -/
theorem boxCoreV_inner_nec (r : Bool) :
    ∃ C d : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a x : V),
      BoxCoreV r a x → BoxCoreV r ((C : V) * (a + 1) ^ d) (codeBoxV r a x) := by
  obtain ⟨k, hk⟩ := nec_normal.{u} r
  refine ⟨k + 1, k + 1, fun {V} _ _ a x h => ?_⟩
  obtain ⟨c, d, hv, hd, hc⟩ := boxCoreV_small_witness h
  have h1 : (1 : V) ≤ a + 1 := le_add_self
  rcases validDAGV_concl hv with hall | hxc
  · exact boxCoreV_mono (PL.mono h1 (PL.self.le le_self_add) (Nat.le_add_left 1 k))
      ⟨c, d, hall _⟩
  · have hn := boxCoreV_mono (PL.mono h1 (PL.rfl' (a + 1) k) (Nat.le_succ k)) (hk c d a x hv hxc hd hc)
    cases r
    · exact boxCoreV_embed hn
    · exact hn

end SOA.Logic.ArithPA
