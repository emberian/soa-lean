import SOA.Bell.Behaviour

set_option autoImplicit false

/-!
# Fine's theorem

For the two-party, two-setting, two-outcome scenario, a no-signalling behaviour `p` has a global
joint distribution `J a₀ a₁ b₀ b₁` of the four observables whose pairwise marginals are `p` if
and only if all eight CHSH inequalities hold (Fine 1982, Proposition (2)).

The proof follows Fine's. *Necessity*: each CH expression is a combination of the sixteen
`J`-cells with coefficients in `{-1, 0}`. *Sufficiency*: Fine's Proposition (1) glues two
three-variable distributions `P(A B B')` and `P(A' B B')` with a common `P(B B')` into
`J = P(A B B') P(A' B B') / P(B B')`; the triples are Fine's explicit ones, with
`β = P(B B')` the minimum of six terms and `α = P(A B B')`, `α' = P(A' B B')` minima of four, and
the CHSH inequalities are exactly what makes every cell nonnegative.

## Main results

* `glue_marg_left`, `glue_marg_right`: **Fine's Proposition (1)**, the gluing lemma.
* `fineParam_nonneg`, `jointMarg_fineJoint`: Fine's construction, in the eight parameters
  `P(A_x=+)`, `P(B_y=+)`, `P(A_x=+, B_y=+)`.
* `ch_bounds_of_isGlobalJoint`: a global joint forces the eight Bell/CH inequalities.
* `exists_isGlobalJoint_iff_ch` and **`exists_isGlobalJoint_iff_chsh`** (Fine's theorem).
* `not_exists_isGlobalJoint_prBox`: the PR box has no global joint.

## Fidelity

* Source (Fine 1982, Prop. (2)): "Necessary and also sufficient for the existence of a
  deterministic hidden-variables model is that the Bell/CH inequalities hold for the
  probabilities of the experiment", where (eq. (3) and the paragraph after it) a deterministic
  model is the same as "a distribution P(AA'BB') for the four observables, one whose marginals
  return the single and double experimental probabilities". Proved as
  `exists_isGlobalJoint_iff_ch` (Fine's CH form) and `exists_isGlobalJoint_iff_chsh` (correlator
  form), for every no-signalling behaviour, over `ℝ`. The equivalence with hidden-variable
  models is in `SOA.Bell.HiddenVariable`.
* Assumed: `IsBehaviour p` and `NoSignalling p` (Fine's "experimental probabilities" have
  well-defined single marginals). Necessity holds without no-signalling assumed, since the
  marginals of a joint never signal (`noSignalling_jointMarg`).
* Fine says the verification of nonnegativity "follows from the definitions of α, α', and β,
  and from the assumption that the Bell/CH inequalities hold, together with the usual
  probabilistic connections"; `fineParam_nonneg` carries this out (the β lower bounds
  `beta_lower` are where the CH inequalities enter).
* Negative test: no-signalling is needed for sufficiency. `chsh_signalling_no_joint` gives a
  signalling behaviour satisfying all eight CHSH inequalities that has no global joint.
* Non-vacuity: the PR box (`not_exists_isGlobalJoint_prBox`) is a no-signalling behaviour on the
  failing side; the uniform behaviour (`isGlobalJoint_uniform`) on the holding side.

## References

* A. Fine, *Hidden variables, joint probability, and the Bell inequalities*, Phys. Rev. Lett. 48
  (1982) 291–295, doi:10.1103/PhysRevLett.48.291. Propositions (1)–(3), eqs. (3)–(8).
* A. Fine, *Joint distributions, quantum correlations, and commuting observables*, J. Math.
  Phys. 23 (1982) 1306–1310, doi:10.1063/1.525514 (metadata verified via Crossref; not read).
-/

namespace SOA.Bell

open Finset

/-! ### Proposition (1): gluing two triples along a common pair -/

/-- Fine's gluing `P(A A' B B') = P(A B B') P(A' B B') / P(B B')` (zero where `P(B B') = 0`,
which is Lean's division by zero). -/
noncomputable def glue (T T' : Bool → Bool → Bool → ℝ) (R : Bool → Bool → ℝ) : Bool → Bool → Bool → Bool → ℝ :=
  fun a₀ a₁ b₀ b₁ => T a₀ b₀ b₁ * T' a₁ b₀ b₁ / R b₀ b₁

lemma glue_nonneg {T T' : Bool → Bool → Bool → ℝ} {R : Bool → Bool → ℝ} (hT : ∀ a b₀ b₁, 0 ≤ T a b₀ b₁)
    (hT' : ∀ a b₀ b₁, 0 ≤ T' a b₀ b₁) (hR : ∀ b₀ b₁, 0 ≤ R b₀ b₁) (a₀ a₁ b₀ b₁ : Bool) :
    0 ≤ glue T T' R a₀ a₁ b₀ b₁ :=
  div_nonneg (mul_nonneg (hT _ _ _) (hT' _ _ _)) (hR _ _)

private lemma glue_aux (t s₁ s₂ r : ℝ) (hs : s₁ + s₂ = r) (ht : r = 0 → t = 0) :
    t * s₁ / r + t * s₂ / r = t := by
  by_cases hr : r = 0
  · simp [hr, ht hr]
  · rw [← add_div, ← mul_add, hs, mul_div_assoc, div_self hr, mul_one]

/-- **Fine's Proposition (1)**, first triple: summing out `A'` returns `P(A B B')`. -/
theorem glue_marg_left {T T' : Bool → Bool → Bool → ℝ} {R : Bool → Bool → ℝ} (hT : ∀ a b₀ b₁, 0 ≤ T a b₀ b₁)
    (hTR : ∀ b₀ b₁, ∑ a, T a b₀ b₁ = R b₀ b₁) (hT'R : ∀ b₀ b₁, ∑ a, T' a b₀ b₁ = R b₀ b₁)
    (a₀ b₀ b₁ : Bool) : ∑ a₁, glue T T' R a₀ a₁ b₀ b₁ = T a₀ b₀ b₁ := by
  have h1 := hT'R b₀ b₁
  have h2 := hTR b₀ b₁
  simp only [Fintype.sum_bool] at h1 h2 ⊢
  refine glue_aux _ _ _ _ h1 fun hr => ?_
  have := hT true b₀ b₁; have := hT false b₀ b₁
  cases a₀ <;> linarith

/-- **Fine's Proposition (1)**, second triple: summing out `A` returns `P(A' B B')`. -/
theorem glue_marg_right {T T' : Bool → Bool → Bool → ℝ} {R : Bool → Bool → ℝ} (hT' : ∀ a b₀ b₁, 0 ≤ T' a b₀ b₁)
    (hTR : ∀ b₀ b₁, ∑ a, T a b₀ b₁ = R b₀ b₁) (hT'R : ∀ b₀ b₁, ∑ a, T' a b₀ b₁ = R b₀ b₁)
    (a₁ b₀ b₁ : Bool) : ∑ a₀, glue T T' R a₀ a₁ b₀ b₁ = T' a₁ b₀ b₁ := by
  have h1 := hTR b₀ b₁
  have h2 := hT'R b₀ b₁
  simp only [glue, Fintype.sum_bool] at h1 h2 ⊢
  rw [mul_comm (T true b₀ b₁), mul_comm (T false b₀ b₁)]
  refine glue_aux _ _ _ _ h1 fun hr => ?_
  have := hT' true b₀ b₁; have := hT' false b₀ b₁
  cases a₁ <;> linarith

/-! ### Fine's explicit triples -/

/-- The four cells of a pair `(S, T)` with `P(S=+) = s`, `P(T=+) = t`, `P(S=+, T=+) = c`. -/
def cell (s t c : ℝ) : Bool → Bool → ℝ
  | true, true => c
  | true, false => s - c
  | false, true => t - c
  | false, false => 1 - s - t + c

/-- Fine's triple `P(A B B')` with `P(A)=a`, `P(B)=b₀`, `P(B')=b₁`, `P(AB)=c₀`, `P(AB')=c₁`,
`P(BB')=β` and `P(ABB')=α`. -/
def triple (a b₀ b₁ c₀ c₁ β α : ℝ) : Bool → Bool → Bool → ℝ
  | true, true, true => α
  | true, true, false => c₀ - α
  | true, false, true => c₁ - α
  | true, false, false => a - c₀ - c₁ + α
  | false, true, true => β - α
  | false, true, false => b₀ - c₀ - (β - α)
  | false, false, true => b₁ - c₁ - (β - α)
  | false, false, false => 1 - a - b₀ - b₁ + c₀ + c₁ + (β - α)

lemma sum_triple (a b₀ b₁ c₀ c₁ β α : ℝ) (u v : Bool) :
    ∑ x, triple a b₀ b₁ c₀ c₁ β α x u v = cell b₀ b₁ β u v := by
  cases u <;> cases v <;> simp [triple, cell] <;> ring

lemma sum_triple_right (a b₀ b₁ c₀ c₁ β α : ℝ) (x u : Bool) :
    ∑ v, triple a b₀ b₁ c₀ c₁ β α x u v = cell a b₀ c₀ x u := by
  cases x <;> cases u <;> simp only [triple, cell, Fintype.sum_bool] <;> ring

lemma sum_triple_left (a b₀ b₁ c₀ c₁ β α : ℝ) (x v : Bool) :
    ∑ u, triple a b₀ b₁ c₀ c₁ β α x u v = cell a b₁ c₁ x v := by
  cases x <;> cases v <;> simp [triple, cell] <;> ring

/-- Fine's `β`: the minimum of `P(B), P(B'), P(AB) + P(B') - P(AB'), P(AB') + P(B) - P(AB),
P(A'B) + P(B') - P(A'B'), P(A'B') + P(B) - P(A'B)`. Parameters: `a x = P(A_x)`, `b y = P(B_y)`,
`c x y = P(A_x B_y)`. -/
noncomputable def fineBeta (b : Bool → ℝ) (c : Bool → Bool → ℝ) : ℝ :=
  min (min (min (b false) (b true)) (min (c false false + b true - c false true)
    (c false true + b false - c false false)))
    (min (c true false + b true - c true true) (c true true + b false - c true false))

/-- Fine's `α` (for `x = false`) and `α'` (for `x = true`):
`min(β, β - [P(A_x) + P(B) + P(B') - P(A_x B') - P(A_x B) - 1], P(A_x B), P(A_x B'))`. -/
noncomputable def fineAlpha (a b : Bool → ℝ) (c : Bool → Bool → ℝ) (x : Bool) : ℝ :=
  min (min (fineBeta b c) (fineBeta b c - (a x + b false + b true - c x true - c x false - 1)))
    (min (c x false) (c x true))

/-- The triple `P(A_x B B')` of Fine's construction. -/
noncomputable def fineTriple (a b : Bool → ℝ) (c : Bool → Bool → ℝ) (x : Bool) :
    Bool → Bool → Bool → ℝ :=
  triple (a x) (b false) (b true) (c x false) (c x true) (fineBeta b c) (fineAlpha a b c x)

/-- Fine's global joint `P(A A' B B')`. -/
noncomputable def fineJoint (a b : Bool → ℝ) (c : Bool → Bool → ℝ) :
    Bool → Bool → Bool → Bool → ℝ :=
  glue (fineTriple a b c false) (fineTriple a b c true) (cell (b false) (b true) (fineBeta b c))

/-- The hypotheses of Fine's construction: the pairs are probability tables, and the eight
Bell/CH inequalities hold. -/
structure FineHyp (a b : Bool → ℝ) (c : Bool → Bool → ℝ) : Prop where
  c_nonneg : ∀ x y, 0 ≤ c x y
  c_le_a : ∀ x y, c x y ≤ a x
  c_le_b : ∀ x y, c x y ≤ b y
  le_c : ∀ x y, a x + b y - 1 ≤ c x y
  ch_lower : ∀ x₀ y₀, -1 ≤ (∑ x, ∑ y, chshSign x₀ y₀ x y * c x y) - a (!x₀) - b (!y₀)
  ch_upper : ∀ x₀ y₀, (∑ x, ∑ y, chshSign x₀ y₀ x y * c x y) - a (!x₀) - b (!y₀) ≤ 0

section construction

variable {a b : Bool → ℝ} {c : Bool → Bool → ℝ}

/-- The lower bounds on `β` that the cells need; the CH inequalities enter here. -/
lemma beta_lower (h : FineHyp a b c) :
    0 ≤ fineBeta b c ∧ b false + b true - 1 ≤ fineBeta b c ∧
    (∀ x, c x false + c x true - a x ≤ fineBeta b c) ∧
    ∀ x, a x + b false + b true - c x true - c x false - 1 ≤ fineBeta b c := by
  have h0 := h.c_nonneg; have h1 := h.c_le_a; have h2 := h.c_le_b; have h3 := h.le_c
  have l := h.ch_lower; have u := h.ch_upper
  simp only [chshSign, Fintype.sum_bool] at l u
  have l1 := l true true; have l2 := l true false; have l3 := l false true
  have l4 := l false false
  have u1 := u true true; have u2 := u true false; have u3 := u false true
  have u4 := u false false
  simp at l1 l2 l3 l4 u1 u2 u3 u4
  have := h0 false false; have := h0 false true; have := h0 true false; have := h0 true true
  have := h1 false false; have := h1 false true; have := h1 true false; have := h1 true true
  have := h2 false false; have := h2 false true; have := h2 true false; have := h2 true true
  have := h3 false false; have := h3 false true; have := h3 true false; have := h3 true true
  refine ⟨?_, ?_, fun x => ?_, fun x => ?_⟩ <;> try cases x
  all_goals
    simp only [fineBeta, le_min_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma beta_upper (b : Bool → ℝ) (c : Bool → Bool → ℝ) :
    fineBeta b c ≤ b false ∧ fineBeta b c ≤ b true ∧
    fineBeta b c ≤ c false false + b true - c false true ∧
    fineBeta b c ≤ c false true + b false - c false false ∧
    fineBeta b c ≤ c true false + b true - c true true ∧
    fineBeta b c ≤ c true true + b false - c true false := by
  simp only [fineBeta]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Every cell of Fine's triples and of the common pair is nonnegative. -/
theorem fineParam_nonneg (h : FineHyp a b c) :
    (∀ x u v w, 0 ≤ fineTriple a b c x u v w) ∧
      ∀ u v, 0 ≤ cell (b false) (b true) (fineBeta b c) u v := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := beta_lower h
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := beta_upper b c
  have h0 := h.c_nonneg; have h1 := h.c_le_a; have h2 := h.c_le_b; have h3 := h.le_c
  refine ⟨fun x u v w => ?_, fun u v => ?_⟩
  · have hα : fineAlpha a b c x ≤ fineBeta b c ∧
        fineAlpha a b c x ≤ fineBeta b c - (a x + b false + b true - c x true - c x false - 1) ∧
        fineAlpha a b c x ≤ c x false ∧ fineAlpha a b c x ≤ c x true := by
      simp only [fineAlpha]
      exact ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hb2x := hb2 x; have hb3x := hb3 x
    have hα' : 0 ≤ fineAlpha a b c x ∧ c x false + c x true - a x ≤ fineAlpha a b c x ∧
        fineBeta b c - b false + c x false ≤ fineAlpha a b c x ∧
        fineBeta b c - b true + c x true ≤ fineAlpha a b c x := by
      cases x <;>
      · simp only [fineAlpha, le_min_iff]
        have := h0 false false; have := h0 false true; have := h0 true false
        have := h0 true true; have := h1 false false; have := h1 false true
        have := h1 true false; have := h1 true true; have := h2 false false
        have := h2 false true; have := h2 true false; have := h2 true true
        have := h3 false false; have := h3 false true; have := h3 true false
        have := h3 true true
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;>
          linarith
    obtain ⟨α1, α2, α3, α4⟩ := hα
    obtain ⟨β1, β2, β3, β4⟩ := hα'
    cases u <;> cases v <;> cases w <;> simp only [fineTriple, triple] <;> linarith
  · cases u <;> cases v <;> simp only [cell] <;> linarith

/-- Fine's joint returns the given pair tables: `P(A_x = u, B_y = v) = cell (a x) (b y) (c x y)`. -/
theorem jointMarg_fineJoint (h : FineHyp a b c) (x y u v : Bool) :
    jointMarg (fineJoint a b c) x y u v = cell (a x) (b y) (c x y) u v := by
  obtain ⟨hT, -⟩ := fineParam_nonneg h
  have hsum : ∀ x u v, ∑ w, fineTriple a b c x w u v = cell (b false) (b true) (fineBeta b c) u v :=
    fun x u v => sum_triple _ _ _ _ _ _ _ u v
  have hl : ∀ a₀ u v, ∑ a₁, fineJoint a b c a₀ a₁ u v = fineTriple a b c false a₀ u v :=
    glue_marg_left (hT false) (hsum false) (hsum true)
  have hr : ∀ a₁ u v, ∑ a₀, fineJoint a b c a₀ a₁ u v = fineTriple a b c true a₁ u v :=
    glue_marg_right (hT true) (hsum false) (hsum true)
  cases x <;> cases y
  · rw [jointMarg_ff, Finset.sum_comm]
    simp only [hl]
    exact sum_triple_right _ _ _ _ _ _ _ u v
  · rw [jointMarg_ft, Finset.sum_comm]
    simp only [hl]
    exact sum_triple_left _ _ _ _ _ _ _ u v
  · rw [jointMarg_tf, Finset.sum_comm]
    simp only [hr]
    exact sum_triple_right _ _ _ _ _ _ _ u v
  · rw [jointMarg_tt, Finset.sum_comm]
    simp only [hr]
    exact sum_triple_left _ _ _ _ _ _ _ u v

end construction

/-! ### Fine's theorem -/

section fine

variable {p : Table}

/-- A no-signalling behaviour is the table of its eight parameters. -/
lemma eq_cell_of_noSignalling (hb : IsBehaviour p) (h : NoSignalling p) (x y u v : Bool) :
    p x y u v = cell (margA p x true) (margB p y true) (p x y true true) u v := by
  obtain ⟨c1, c2, c3⟩ := cells_of_noSignalling hb h x y
  cases u <;> cases v <;> simp [cell, c1, c2, c3]

/-- **Necessity**: a global joint forces the eight Bell/CH inequalities. -/
theorem ch_bounds_of_isGlobalJoint {J : Bool → Bool → Bool → Bool → ℝ} (hb : IsBehaviour p)
    (hJ : IsGlobalJoint p J) (x₀ y₀ : Bool) : -1 ≤ ch p x₀ y₀ ∧ ch p x₀ y₀ ≤ 0 := by
  obtain ⟨hJ0, rfl⟩ := hJ
  have ht := hb.2 false false
  simp only [jointMarg, pick, Fintype.sum_bool] at ht
  simp at ht
  have := hJ0 true true true true; have := hJ0 true true true false
  have := hJ0 true true false true; have := hJ0 true true false false
  have := hJ0 true false true true; have := hJ0 true false true false
  have := hJ0 true false false true; have := hJ0 true false false false
  have := hJ0 false true true true; have := hJ0 false true true false
  have := hJ0 false true false true; have := hJ0 false true false false
  have := hJ0 false false true true; have := hJ0 false false true false
  have := hJ0 false false false true; have := hJ0 false false false false
  cases x₀ <;> cases y₀ <;>
    simp only [ch, chshSign, margA, margB, jointMarg, pick, Fintype.sum_bool, Bool.not_true,
      Bool.not_false] <;> simp <;> constructor <;> linarith

/-- **Fine's theorem, CH form.** A no-signalling behaviour has a global joint distribution iff
the eight Bell/CH inequalities hold. -/
theorem exists_isGlobalJoint_iff_ch (hb : IsBehaviour p) (h : NoSignalling p) :
    (∃ J, IsGlobalJoint p J) ↔ ∀ x₀ y₀, -1 ≤ ch p x₀ y₀ ∧ ch p x₀ y₀ ≤ 0 := by
  refine ⟨fun ⟨J, hJ⟩ => ch_bounds_of_isGlobalJoint hb hJ, fun hch => ?_⟩
  set a : Bool → ℝ := fun x => margA p x true
  set b : Bool → ℝ := fun y => margB p y true
  set c : Bool → Bool → ℝ := fun x y => p x y true true
  have hcell := eq_cell_of_noSignalling hb h
  have hF : FineHyp a b c := by
    refine ⟨fun x y => hb.1 x y true true, fun x y => ?_, fun x y => ?_, fun x y => ?_,
      fun x₀ y₀ => (hch x₀ y₀).1, fun x₀ y₀ => (hch x₀ y₀).2⟩
    · have := hcell x y true false; have := hb.1 x y true false
      simp only [cell] at *; linarith
    · have := hcell x y false true; have := hb.1 x y false true
      simp only [cell] at *; linarith
    · have := hcell x y false false; have := hb.1 x y false false
      simp only [cell] at *; linarith
  obtain ⟨hT, hR⟩ := fineParam_nonneg hF
  refine ⟨fineJoint a b c, fun a₀ a₁ b₀ b₁ => glue_nonneg (hT false) (hT true) hR a₀ a₁ b₀ b₁, ?_⟩
  funext x y u v
  rw [jointMarg_fineJoint hF, hcell]

/-- **Fine's theorem** (Fine 1982, Prop. (2)), correlator form. A no-signalling behaviour has a
global joint distribution of `A₀, A₁, B₀, B₁` returning its pairwise marginals iff all eight
CHSH inequalities `|chsh p x₀ y₀| ≤ 2` hold. -/
theorem exists_isGlobalJoint_iff_chsh (hb : IsBehaviour p) (h : NoSignalling p) :
    (∃ J, IsGlobalJoint p J) ↔ ∀ x₀ y₀, |chsh p x₀ y₀| ≤ 2 := by
  simp only [abs_chsh_le_two_iff hb h]
  exact exists_isGlobalJoint_iff_ch hb h

/-- The PR box has no global joint distribution. -/
theorem not_exists_isGlobalJoint_prBox : ¬ ∃ J, IsGlobalJoint prBox J := by
  rw [exists_isGlobalJoint_iff_chsh prBox_isBehaviour prBox_noSignalling]
  intro h
  have := h true true
  rw [chsh_prBox] at this
  norm_num at this

/-- Non-vacuity on the holding side: the uniform behaviour has the uniform joint. -/
theorem isGlobalJoint_uniform : IsGlobalJoint (fun _ _ _ _ => 1 / 4) (fun _ _ _ _ => 1 / 16) := by
  refine ⟨fun _ _ _ _ => by norm_num, ?_⟩
  funext x y u v
  cases x <;> cases y <;> cases u <;> cases v <;> simp [jointMarg, pick] <;>
    norm_num

/-- Negative test: no-signalling is necessary for sufficiency. Alice answers Bob's setting `y`
and Bob answers `true`: every CHSH expression is `±2` (so all eight inequalities hold), but the
marginals signal, so no joint returns them. -/
theorem chsh_signalling_no_joint :
    ∃ p : Table, IsBehaviour p ∧ (∀ x₀ y₀, |chsh p x₀ y₀| ≤ 2) ∧ ¬ ∃ J, IsGlobalJoint p J := by
  refine ⟨fun _ y a b => if a = y ∧ b = true then 1 else 0, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a b; dsimp only; split_ifs <;> norm_num
  · intro x y; cases y <;> simp only [Fintype.sum_bool] <;> norm_num
  · intro x₀ y₀
    cases x₀ <;> cases y₀ <;> simp only [chsh, chshSign, corr_eq, Fintype.sum_bool] <;> norm_num
  · rintro ⟨J, -, hJ⟩
    have h := noSignalling_jointMarg J
    rw [← hJ] at h
    have := h.1 false true
    simp only [Fintype.sum_bool] at this
    norm_num at this

end fine

end SOA.Bell
