import SOA.Bell.Behaviour

/-!
# Classical Hidden-Variable Post-Selection and Müller's Detection Loophole

Formalisation of Müller (2020), §7 Lemmas 7.4 & 7.5 and Appendix Lemma A.2, purely in terms of
classical probability tables (`SOA.Bell.Table`) with zero quantum-matrix dependencies:

* `ExtTable`, `IsExtBehaviour`, `ExtNoSignalling`, `IsExtLocal`: bipartite behaviours where
  Alice's outcome lies in `Option Bool` (`none` = `'∅'`, observer forgetting / state reset;
  `some a` = remembered outcome `a : Bool`).
* `abortProb` and `postSelect`: conditioning on Alice remembering (`oa ≠ none`),
  `P(a, b | x, y) = P₀(some a, b | x, y) / (1 - P₀(∅ | x, y))`.
* `postSelect_noSignalling_bob_to_alice`: Bob-to-Alice no-signalling is automatic under
  `ExtNoSignalling`.
* **`noSignalling_of_empty_indep`** (Müller 2020, Lemma 7.5 & Lemma A.2): conditional independence
  `EmptyIndep P₀` (`∅ ⊥ b | x, y`) implies two-way `NoSignalling (postSelect P₀)`.
* **`cosmological_detection_loophole`** (Müller 2020, Lemma 7.4): Müller's explicit 4-state
  classical local hidden-variable model `{+∅++, ∅++-, ∅--+, -∅--}` (`mullerLoopProb`) satisfies
  `IsExtLocal` and `EmptyIndep`, yet post-selects to `prBox` (`chsh = 4`).
* **`exists_extLocal_signalling_postSelect`** (sharpness test, Müller 2020, p. 40): dropping
  `EmptyIndep` allows a classical local model to signal from Alice to Bob after post-selection.

## References

* M. P. Müller, *Law without law: from observer states to physics via algorithmic information
  theory*, Quantum 4, 301 (2020), arXiv:1712.01826, §7 (Lemmas 7.4, 7.5) and Appendix Lemma A.2.
-/

namespace SOA.Bell

open Finset

/-- Extended bipartite table `P₀ x y oa b = P₀(oa, b | x, y)` where Alice's raw outcome is
`Option Bool` (`none` = `'∅'`, observer forgetting / reset to earlier state `x`; `some a` =
remembered outcome `a : Bool`). -/
abbrev ExtTable := Bool → Bool → Option Bool → Bool → ℝ

/-- `P₀` is a valid probability distribution on `Option Bool × Bool` for every setting pair. -/
def IsExtBehaviour (P₀ : ExtTable) : Prop :=
  (∀ x y oa b, 0 ≤ P₀ x y oa b) ∧ ∀ x y, ∑ oa : Option Bool, ∑ b : Bool, P₀ x y oa b = 1

/-- Two-way no-signalling on the extended outcome alphabet `Option Bool × Bool`. -/
def ExtNoSignalling (P₀ : ExtTable) : Prop :=
  (∀ x oa, ∑ b, P₀ x false oa b = ∑ b, P₀ x true oa b) ∧
    ∀ y b, ∑ oa, P₀ false y oa b = ∑ oa, P₀ true y oa b

/-- `P₀` arises from a purely classical local hidden-variable model on a finite space `Λ`. -/
def IsExtLocal (P₀ : ExtTable) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (μ : Λ → ℝ)
    (A : Bool → Λ → Option Bool → ℝ) (B : Bool → Λ → Bool → ℝ),
    (∀ l, 0 ≤ μ l) ∧ (∑ l, μ l = 1) ∧
    (∀ x l oa, 0 ≤ A x l oa) ∧ (∀ x l, ∑ oa, A x l oa = 1) ∧
    (∀ y l b, 0 ≤ B y l b) ∧ (∀ y l, ∑ b, B y l b = 1) ∧
    ∀ x y oa b, P₀ x y oa b = ∑ l, μ l * A x l oa * B y l b

theorem IsExtLocal.isExtBehaviour {P₀ : ExtTable} (hL : IsExtLocal P₀) :
    IsExtBehaviour P₀ := by
  obtain ⟨Λ, _, μ, A, B, hμ0, hμ1, hA0, hA1, hB0, hB1, hP⟩ := hL
  refine ⟨fun x y oa b => ?_, fun x y => ?_⟩
  · rw [hP]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hμ0 l) (hA0 x l oa)) (hB0 y l b)
  · simp_rw [hP]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, b]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hl : ∀ l, ∑ b : Bool, ∑ oa : Option Bool, μ l * A x l oa * B y l b = μ l := fun l => by
      have h1 : ∀ b, ∑ oa : Option Bool, μ l * A x l oa * B y l b = μ l * B y l b := fun b => by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hA1 x l, one_mul]
      simp_rw [h1, ← Finset.mul_sum, hB1 y l, mul_one]
    simp_rw [hl, hμ1]

theorem IsExtLocal.extNoSignalling {P₀ : ExtTable} (hL : IsExtLocal P₀) :
    ExtNoSignalling P₀ := by
  obtain ⟨Λ, _, μ, A, B, _, _, _, hA1, _, hB1, hP⟩ := hL
  refine ⟨fun x oa => ?_, fun y b => ?_⟩
  · simp_rw [hP]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Bool))]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [← Finset.mul_sum, hB1 _ l, mul_one]
  · simp_rw [hP]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Option Bool))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : ∀ x, ∑ oa : Option Bool, μ l * A x l oa * B y l b = μ l * B y l b := fun x => by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hA1 x l, one_mul]
    rw [h1, h1]

/-- Probability `P₀(∅ | x, y) = ∑_b P₀(none, b | x, y)` that Alice resets / forgets the run. -/
def abortProb (P₀ : ExtTable) (x y : Bool) : ℝ :=
  ∑ b : Bool, P₀ x y none b

/-- **Post-selected remembered correlation** `P(a, b | x, y) = P₀(some a, b | x, y) / (1 - P₀(∅ | x, y))`
(Müller 2020, eq. (10) & Lemma A.2). -/
noncomputable def postSelect (P₀ : ExtTable) : Table :=
  fun x y a b => P₀ x y (some a) b / (1 - abortProb P₀ x y)

lemma sum_option_bool (f : Option Bool → ℝ) :
    ∑ oa : Option Bool, f oa = f none + ∑ a : Bool, f (some a) := by
  simp [Fintype.sum_option]

theorem postSelect_isBehaviour {P₀ : ExtTable} (hb : IsExtBehaviour P₀)
    (hab : ∀ x y, abortProb P₀ x y < 1) : IsBehaviour (postSelect P₀) := by
  refine ⟨fun x y a b => div_nonneg (hb.1 x y (some a) b) (by linarith [hab x y]), fun x y => ?_⟩
  have htot := hb.2 x y
  rw [sum_option_bool] at htot
  have hpos : 1 - abortProb P₀ x y ≠ 0 := by linarith [hab x y]
  simp only [postSelect, ← Finset.sum_div]
  rw [div_eq_iff hpos, one_mul]
  unfold abortProb
  linarith

/-- **One-way no-signalling from Bob to Alice is automatic** under `ExtNoSignalling`
(Müller 2020, Lemma A.2, first claim). -/
theorem postSelect_noSignalling_bob_to_alice {P₀ : ExtTable} (hns : ExtNoSignalling P₀)
    (x a : Bool) :
    ∑ b, postSelect P₀ x false a b = ∑ b, postSelect P₀ x true a b := by
  have hab : abortProb P₀ x false = abortProb P₀ x true := hns.1 x none
  simp only [postSelect, ← Finset.sum_div, hab, hns.1 x (some a)]

/-- Conditional independence `∅ ⊥ b | x, y` (Müller 2020, eqs. (11)–(12)): Alice's reset event
`none` and Bob's outcome `b` factorise given `(x, y)`. -/
def EmptyIndep (P₀ : ExtTable) : Prop :=
  ∀ x y b, P₀ x y none b = abortProb P₀ x y * (∑ oa : Option Bool, P₀ x y oa b)

/-- **Müller (2020), Lemma 7.5 & Appendix Lemma A.2 (`noSignalling_of_empty_indep`)**:
if `P₀` is a non-signalling extended behaviour with `abortProb < 1` and Alice's forgetting event
`∅` is conditionally independent of Bob's outcome `b` given `(x, y)` (`EmptyIndep P₀`), then the
post-selected remembered correlation `postSelect P₀` is a two-way `NoSignalling` behaviour. -/
theorem noSignalling_of_empty_indep {P₀ : ExtTable} (hns : ExtNoSignalling P₀)
    (hab : ∀ x y, abortProb P₀ x y < 1) (hind : EmptyIndep P₀) :
    NoSignalling (postSelect P₀) := by
  refine ⟨postSelect_noSignalling_bob_to_alice hns, fun y b => ?_⟩
  have hcol : ∀ x : Bool, ∑ a : Bool, postSelect P₀ x y a b =
      ∑ oa : Option Bool, P₀ false y oa b := fun x => by
    have h1 : ∑ oa : Option Bool, P₀ x y oa b = P₀ x y none b + ∑ a : Bool, P₀ x y (some a) b :=
      sum_option_bool (fun oa => P₀ x y oa b)
    have hden : 1 - abortProb P₀ x y ≠ 0 := by linarith [hab x y]
    have hmargB : ∑ oa : Option Bool, P₀ x y oa b = ∑ oa : Option Bool, P₀ false y oa b := by
      cases x
      · rfl
      · exact (hns.2 y b).symm
    simp only [postSelect, ← Finset.sum_div]
    have hnum : ∑ a : Bool, P₀ x y (some a) b =
        (1 - abortProb P₀ x y) * ∑ oa : Option Bool, P₀ x y oa b := by
      rw [hind x y b] at h1
      linarith
    rw [hnum, mul_div_cancel_left₀ _ hden, hmargB]
  rw [hcol false, hcol true]

/-! ### Müller (2020), §7 Lemma 7.4: explicit 4-state local forgetting model reaching `prBox` -/

/-- Alice's deterministic response `l_x ∈ Option Bool` on Müller's four hidden states
`{+∅++, ∅++-, ∅--+, -∅--}`. -/
def mullerAliceOut : Fin 4 → Bool → Option Bool
  | 0, false => some true
  | 0, true  => none
  | 1, false => none
  | 1, true  => some true
  | 2, false => none
  | 2, true  => some false
  | 3, false => some false
  | 3, true  => none

/-- Bob's deterministic response `l'_y ∈ Bool` on Müller's four hidden states
`{+∅++, ∅++-, ∅--+, -∅--}`. -/
def mullerBobOut : Fin 4 → Bool → Bool
  | 0, _     => true
  | 1, false => true
  | 1, true  => false
  | 2, false => false
  | 2, true  => true
  | 3, _     => false

/-- Extended table `P₀` of Müller's §7 Bell experiment. -/
noncomputable def mullerLoopProb : ExtTable :=
  fun x y oa b => ∑ l : Fin 4, (1 / 4 : ℝ) *
    (if mullerAliceOut l x = oa then 1 else 0) * (if mullerBobOut l y = b then 1 else 0)

theorem mullerLoopProb_isExtLocal : IsExtLocal mullerLoopProb :=
  ⟨Fin 4, inferInstance, fun _ => 1 / 4,
    fun x l oa => if mullerAliceOut l x = oa then 1 else 0,
    fun y l b => if mullerBobOut l y = b then 1 else 0,
    fun _ => by norm_num,
    by norm_num [Fin.sum_univ_four],
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
    fun x l => by fin_cases l <;> cases x <;> simp [mullerAliceOut, Fintype.sum_option],
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
    fun y l => by fin_cases l <;> cases y <;> simp [mullerBobOut],
    fun _ _ _ _ => rfl⟩

theorem mullerLoopProb_abortProb (x y : Bool) : abortProb mullerLoopProb x y = 1 / 2 := by
  cases x <;> cases y <;>
    simp [abortProb, mullerLoopProb, mullerAliceOut, mullerBobOut, Fin.sum_univ_four] <;>
    norm_num

theorem mullerLoopProb_emptyIndep : EmptyIndep mullerLoopProb := by
  intro x y b
  cases x <;> cases y <;> cases b <;>
    simp [mullerLoopProb_abortProb, mullerLoopProb, mullerAliceOut, mullerBobOut,
      Fin.sum_univ_four, Fintype.sum_option] <;>
    norm_num

theorem postSelect_mullerLoopProb : postSelect mullerLoopProb = prBox := by
  funext x y a b
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [postSelect, mullerLoopProb_abortProb, mullerLoopProb, mullerAliceOut, mullerBobOut,
      prBox, Fin.sum_univ_four] <;>
    norm_num

/-- **Müller (2020), §7 Lemma 7.4 (`cosmological_detection_loophole`)**:
a purely local classical hidden-variable model (`IsExtLocal mullerLoopProb`) with observer
forgetting / state-reset (`abortProb = 1/2`) and `EmptyIndep` post-selects to the exact
Popescu–Rohrlich box `prBox` (`chsh = 4`), remaining two-way `NoSignalling`. -/
theorem cosmological_detection_loophole :
    IsExtLocal mullerLoopProb ∧
      EmptyIndep mullerLoopProb ∧
      postSelect mullerLoopProb = prBox ∧
      NoSignalling (postSelect mullerLoopProb) ∧
      chsh (postSelect mullerLoopProb) true true = 4 := by
  have hns := noSignalling_of_empty_indep
    mullerLoopProb_isExtLocal.extNoSignalling
    (fun x y => by rw [mullerLoopProb_abortProb]; norm_num)
    mullerLoopProb_emptyIndep
  exact ⟨mullerLoopProb_isExtLocal, mullerLoopProb_emptyIndep, postSelect_mullerLoopProb, hns,
    by rw [postSelect_mullerLoopProb, chsh_prBox]⟩

/-- **Negative test (`exists_extLocal_signalling_postSelect`, Müller 2020, p. 40)**:
the conditional independence hypothesis `EmptyIndep` in Lemma 7.5 / A.2 cannot be dropped: without
it, a classical local correlation (`IsExtLocal P₀`, hence `ExtNoSignalling P₀`) with `abortProb < 1`
can become **Alice-to-Bob signalling** after post-selecting on Alice not forgetting. -/
theorem exists_extLocal_signalling_postSelect :
    ∃ P₀ : ExtTable, IsExtLocal P₀ ∧ (∀ x y, abortProb P₀ x y < 1) ∧
      ¬ EmptyIndep P₀ ∧ ¬ NoSignalling (postSelect P₀) := by
  let A : Bool → Bool → Option Bool → ℝ := fun x l oa =>
    if x = false then (if oa = some true then 1 else 0)
    else if l = true then (if oa = some true then 1 else 0)
    else (if oa = none then 1 else 0)
  let B : Bool → Bool → Bool → ℝ := fun _ l b => if b = l then 1 else 0
  let P₀ : ExtTable := fun x y oa b => ∑ l : Bool, (1 / 2 : ℝ) * A x l oa * B y l b
  have hLocal : IsExtLocal P₀ :=
    ⟨Bool, inferInstance, fun _ => 1 / 2, A, B,
      fun _ => by norm_num,
      by simp,
      fun x l oa => by dsimp only [A]; split_ifs <;> norm_num,
      fun x l => by cases x <;> cases l <;> simp [A],
      fun _ l b => by dsimp only [B]; split_ifs <;> norm_num,
      fun _ l => by cases l <;> simp [B],
      fun _ _ _ _ => rfl⟩
  refine ⟨P₀, hLocal, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;>
      simp [abortProb, P₀, A, B] <;> norm_num
  · intro hind
    have h := hind true false true
    simp [abortProb, P₀, A, B] at h
  · rintro ⟨-, hAB⟩
    have h := hAB false true
    simp [postSelect, abortProb, P₀, A, B] at h
    norm_num at h

end SOA.Bell

#print axioms SOA.Bell.noSignalling_of_empty_indep
#print axioms SOA.Bell.postSelect_mullerLoopProb
#print axioms SOA.Bell.cosmological_detection_loophole
#print axioms SOA.Bell.exists_extLocal_signalling_postSelect
