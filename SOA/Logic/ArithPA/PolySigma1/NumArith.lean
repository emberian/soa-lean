import SOA.Logic.ArithPA.PolySigma1.Inst

set_option autoImplicit false

/-!
# Arithmetic of binary numerals, in every model

`box_succ`, `box_add`, `box_mul`: the equations `bnum y + 1 = bnum (y + 1)`,
`bnum x + bnum y = bnum (x + y)` and `bnum x * bnum y = bnum (x * y)` are boxed, in every model of
`𝗜𝚺₁` and for all `x`, `y`, at a length polynomial in the bit lengths. The proofs are `𝚺₁`
inductions on the box statement; every step is a valid rule instantiated at numerals.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The code of a bounded formula at the numerals of `e`. -/
noncomputable abbrev sb {n : ℕ} (φ : SmallD0 n) (e : Fin n → V) : V := substBnumVecV φ.toForm e

lemma lowRank_toForm {n : ℕ} (φ : SmallD0 n) : LowRank φ.toForm := by
  have h := (bpRanks_zero_iff_isDelta0 _).mpr (SmallD0.isDelta0_toForm φ)
  simp [LowRank, sigRank, piRank, h]

lemma sb_subst {m n : ℕ} (φ : SmallD0 m) {w : Fin m → ArithTerm n} {e : Fin n → V}
    {e' : Fin m → V} (h : ∀ i, TermIs (w i) e (e' i)) : sb (φ.subst w) e = sb φ e' := by
  show substBnumVecV (φ.subst w).toForm e = _
  rw [SmallD0.toForm_subst]
  exact subst_termIs φ.toForm h

lemma box_of_PL {r : Bool} {L a x : V} {k : ℕ} (hp : PL L a k) (h : BoxCoreV r a x) :
    BoxCoreV r ((k : V) * L ^ k) x := boxCoreV_mono hp h

/-! ### Rules on bounded formulas -/

lemma len_vnil {M : V} : ∀ i : Fin 0, ‖(![] : Fin 0 → V) i‖ ≤ M := fun i => i.elim0

lemma len_vcons {m : ℕ} {a M : V} {e : Fin m → V} (h0 : ‖a‖ ≤ M) (h : ∀ i, ‖e i‖ ≤ M) :
    ∀ i, ‖(a :> e) i‖ ≤ M := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using h0
  | succ i => simpa using h i

lemma rule_cost {m : ℕ} (c k : ℕ) (e : Fin m → V) (M a : V) (h : ∀ i, ‖e i‖ ≤ M) :
    (c : V) * ((∑ i, ‖e i‖) + 1) + a + (k : V) ≤ ((c * (m + 1) + k : ℕ) : V) * (M + 1) + a := by
  have h1 : (∑ i, ‖e i‖) + 1 ≤ ((m + 1 : ℕ) : V) * (M + 1) := by
    have := sum_len_le e M h
    calc (∑ i, ‖e i‖) + 1 ≤ (m : V) * M + 1 := add_le_add this (le_refl _)
      _ ≤ (m : V) * M + 1 + ((m : V) + M) := le_self_add
      _ = ((m + 1 : ℕ) : V) * (M + 1) := by push_cast; ring
  have h2 : (c : V) * ((∑ i, ‖e i‖) + 1) ≤ ((c * (m + 1) : ℕ) : V) * (M + 1) := by
    calc (c : V) * ((∑ i, ‖e i‖) + 1) ≤ (c : V) * (((m + 1 : ℕ) : V) * (M + 1)) :=
          mul_le_mul (le_refl _) h1 (by simp) (by simp)
      _ = ((c * (m + 1) : ℕ) : V) * (M + 1) := by push_cast; ring
  have h3 : (k : V) ≤ (k : V) * (M + 1) := by
    calc (k : V) = (k : V) * 1 := by simp
      _ ≤ (k : V) * (M + 1) := mul_le_mul (le_refl _) le_add_self (by simp) (by simp)
  calc (c : V) * ((∑ i, ‖e i‖) + 1) + a + (k : V)
      = (c : V) * ((∑ i, ‖e i‖) + 1) + (k : V) + a := by ring
    _ ≤ ((c * (m + 1) : ℕ) : V) * (M + 1) + (k : V) * (M + 1) + a :=
        add_le_add (add_le_add h2 h3) (le_refl _)
    _ = ((c * (m + 1) + k : ℕ) : V) * (M + 1) + a := by push_cast; ring

/-- A valid bounded formula at numerals of length at most `M`. -/
theorem d0_inst {m : ℕ} (A : SmallD0 m)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V), V ⊧/e A.toForm) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V) (M : V),
      (∀ i, ‖e i‖ ≤ M) → BoxCoreV true ((c : V) * (M + 1)) (sb A e) := by
  have hr := lowRank_toForm A
  obtain ⟨c, hc⟩ := inst_box A.toForm (hr.1.trans (by omega)) (hr.2.trans (by omega)) h
  refine ⟨c * (m + 1) + 0, fun {V} _ _ e M hM => boxCoreV_mono ?_ (hc e)⟩
  simpa using rule_cost c 0 e M 0 hM

/-- A valid rule with one premise, on bounded formulas. -/
theorem d0_rule1 {m : ℕ} (A B : SmallD0 m)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V),
      V ⊧/e A.toForm → V ⊧/e B.toForm) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V) (M a : V),
      (∀ i, ‖e i‖ ≤ M) → BoxCoreV true a (sb A e) →
      BoxCoreV true ((c : V) * (M + 1) + a) (sb B e) := by
  obtain ⟨c, hc⟩ := box_rule1 (lowRank_toForm A) (lowRank_toForm B) h
  refine ⟨c * (m + 1) + 1, fun {V} _ _ e M a hM ha => boxCoreV_mono ?_ (hc e a ha)⟩
  simpa using rule_cost c 1 e M a hM

/-- A valid rule with two premises, on bounded formulas. -/
theorem d0_rule2 {m : ℕ} (A₁ A₂ B : SmallD0 m)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V),
      V ⊧/e A₁.toForm → V ⊧/e A₂.toForm → V ⊧/e B.toForm) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V) (M a₁ a₂ : V),
      (∀ i, ‖e i‖ ≤ M) → BoxCoreV true a₁ (sb A₁ e) → BoxCoreV true a₂ (sb A₂ e) →
      BoxCoreV true ((c : V) * (M + 1) + (a₁ + a₂)) (sb B e) := by
  obtain ⟨c, hc⟩ := box_rule2 (lowRank_toForm A₁) (lowRank_toForm A₂) (lowRank_toForm B) h
  refine ⟨c * (m + 1) + 2, fun {V} _ _ e M a₁ a₂ hM h₁ h₂ => boxCoreV_mono ?_ (hc e a₁ a₂ h₁ h₂)⟩
  have := rule_cost c 2 e M (a₁ + a₂) hM
  calc (c : V) * ((∑ i, ‖e i‖) + 1) + a₁ + 1 + a₂ + 1
      = (c : V) * ((∑ i, ‖e i‖) + 1) + (a₁ + a₂) + ((2 : ℕ) : V) := by push_cast; ring
    _ ≤ _ := this

/-- A valid rule with three premises, on bounded formulas. -/
theorem d0_rule3 {m : ℕ} (A₁ A₂ A₃ B : SmallD0 m)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V),
      V ⊧/e A₁.toForm → V ⊧/e A₂.toForm → V ⊧/e A₃.toForm → V ⊧/e B.toForm) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V) (M a₁ a₂ a₃ : V),
      (∀ i, ‖e i‖ ≤ M) → BoxCoreV true a₁ (sb A₁ e) → BoxCoreV true a₂ (sb A₂ e) →
      BoxCoreV true a₃ (sb A₃ e) →
      BoxCoreV true ((c : V) * (M + 1) + (a₁ + a₂ + a₃)) (sb B e) := by
  obtain ⟨c, hc⟩ := box_rule3 (lowRank_toForm A₁) (lowRank_toForm A₂) (lowRank_toForm A₃)
    (lowRank_toForm B) h
  refine ⟨c * (m + 1) + 3, fun {V} _ _ e M a₁ a₂ a₃ hM h₁ h₂ h₃ =>
    boxCoreV_mono ?_ (hc e a₁ a₂ a₃ h₁ h₂ h₃)⟩
  have := rule_cost c 3 e M (a₁ + a₂ + a₃) hM
  calc (c : V) * ((∑ i, ‖e i‖) + 1) + a₁ + 1 + a₂ + 1 + a₃ + 1
      = (c : V) * ((∑ i, ‖e i‖) + 1) + (a₁ + a₂ + a₃) + ((3 : ℕ) : V) := by push_cast; ring
    _ ≤ _ := this

/-! ### Definability of codes -/

lemma def_mul' {f g : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (hg : 𝚺ᴬ₁-Function₁ g) :
    𝚺ᴬ₁-Function₁ (fun x : V => f x * g x) := by definability

lemma def_chunks {m : ℕ} (cs : List (SubstChunk m)) {e : V → Fin m → V}
    (he : ∀ i, 𝚺ᴬ₁-Function₁ (fun x : V => e x i)) :
    𝚺ᴬ₁-Function₁ (fun x : V => (evalChunksPairV cs (e x)).1) := by
  induction cs with
  | nil => exact def_const 0
  | cons c cs ih =>
    cases c with
    | const t =>
      show 𝚺ᴬ₁-Function₁ (fun x : V => (t : V) + 32 * (evalChunksPairV cs (e x)).1)
      exact def_addc _ (def_mulc 32 ih)
    | param i =>
      show 𝚺ᴬ₁-Function₁ (fun x : V =>
        bnumCodeV (e x i) + bnumPowV (e x i) * (evalChunksPairV cs (e x)).1)
      exact def_add (def_comp bnumCodeV_definable (he i))
        (def_mul' (def_comp bnumPowV_definable (he i)) ih)

lemma def_sb {m : ℕ} (φ : SmallD0 m) {e : V → Fin m → V}
    (he : ∀ i, 𝚺ᴬ₁-Function₁ (fun x : V => e x i)) : 𝚺ᴬ₁-Function₁ (fun x : V => sb φ (e x)) :=
  def_chunks _ he

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma def_vnil : ∀ i : Fin 0, 𝚺ᴬ₁-Function₁ (fun _ : V => (![] : Fin 0 → V) i) := fun i => i.elim0

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma def_vcons {m : ℕ} {f : V → V} {e : V → Fin m → V} (h0 : 𝚺ᴬ₁-Function₁ f)
    (h : ∀ i, 𝚺ᴬ₁-Function₁ (fun x : V => e x i)) :
    ∀ i, 𝚺ᴬ₁-Function₁ (fun x : V => (f x :> e x) i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using h0
  | succ i => simpa using h i

/-! ### Small facts -/

lemma num_cases (y : V) : y = 0 ∨ y = 1 ∨ ∃ b, 0 < b ∧ (y = 2 * b ∨ y = 2 * b + 1) := by
  obtain ⟨b, hb | hb⟩ := even_or_odd y
  · by_cases h0 : b = 0
    · left; simp [hb, h0]
    · right; right; exact ⟨b, pos_iff_ne_zero.mpr h0, Or.inl hb⟩
  · by_cases h0 : b = 0
    · right; left; simp [hb, h0]
    · right; right; exact ⟨b, pos_iff_ne_zero.mpr h0, Or.inr hb⟩

lemma lt_two_mul_of_pos {b : V} (hb : 0 < b) : b < 2 * b := by
  rw [two_mul]; exact lt_add_of_pos_left b hb

lemma lt_two_mul_add_one (b : V) : b < 2 * b + 1 := lt_of_le_of_lt le_two_mul_left (lt_add_one _)

lemma length_add_le' (x y : V) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ + 1 := by
  have key : ∀ a b : V, a ≤ b → ‖a + b‖ ≤ ‖b‖ + 1 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp [nonpos_iff_eq_zero.mp hab]
    · have : a + b ≤ 2 * b := by rw [two_mul]; exact add_le_add hab (le_refl _)
      exact le_trans (length_monotone this)
        (le_of_eq (length_two_mul_of_pos (pos_iff_ne_zero.mpr hb)))
  rcases le_total x y with h | h
  · exact le_trans (key x y h) (add_le_add le_add_self (le_refl _))
  · rw [add_comm x y]
    exact le_trans (key y x h) (add_le_add le_self_add (le_refl _))

lemma le_KQ {K l Q s : V} (h : s ≤ K * Q) : s ≤ K * (l + 1) * Q := by
  have e : K * (l + 1) * Q = K * Q + K * l * Q := by ring
  rw [e]; exact le_trans h le_self_add

lemma cK {c K M Q : V} (hc : c ≤ K) (hM : M ≤ Q) : c * M ≤ K * Q :=
  mul_le_mul hc hM (by simp) (by simp)

lemma step_le {K l Q Q' a s : V} (hs : s ≤ K * Q) (hQ : Q' ≤ Q) (ha : a ≤ K * l * Q') :
    s + a ≤ K * (l + 1) * Q := by
  have e : K * (l + 1) * Q = K * Q + K * l * Q := by ring
  rw [e]
  exact add_le_add hs (le_trans ha (mul_le_mul (le_refl _) hQ (by simp) (by simp)))

lemma le_sq {a N : V} (h : a ≤ N) (h1 : 1 ≤ N) : a ≤ N * N := by
  calc a ≤ N := h
    _ = N * 1 := by simp
    _ ≤ N * N := mul_le_mul (le_refl _) h1 (by simp) (by simp)

lemma sum2_le {c₁ c₂ K u v Q : V} (hK : c₁ + c₂ ≤ K) (hu : u ≤ Q) (hv : v ≤ Q) :
    c₁ * u + c₂ * v ≤ K * Q := by
  calc c₁ * u + c₂ * v ≤ c₁ * Q + c₂ * Q :=
        add_le_add (mul_le_mul (le_refl _) hu (by simp) (by simp))
          (mul_le_mul (le_refl _) hv (by simp) (by simp))
    _ = (c₁ + c₂) * Q := by ring
    _ ≤ K * Q := mul_le_mul hK (le_refl _) (by simp) (by simp)

/-! ### The successor of a numeral -/

/-- `#0 + 1 = #1`. -/
def succEq : SmallD0 2 := .eq (tAdd #0 tOne) #1

/-- `#0 + #1 = #2`. -/
def addEq : SmallD0 3 := .eq (tAdd #0 #1) #2

/-- `#0 * #1 = #2`. -/
def mulEq : SmallD0 3 := .eq (tMul #0 #1) #2

lemma def_succ : 𝚺ᴬ₁-Function₁ (fun y : V => y + 1) := by definability

lemma def_cost_succ (K : V) : 𝚺ᴬ₁-Function₁ (fun y : V => K * (‖y‖ + 1) * (‖y‖ + 1)) := by
  definability

theorem box_succ_aux : ∃ K : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y : V),
    BoxCoreV true ((K : V) * (‖y‖ + 1) * (‖y‖ + 1)) (sb succEq ![y, y + 1]) := by
  obtain ⟨c0, h0⟩ := d0_inst (succEq.subst (![tZero, tOne] : Fin 2 → ArithTerm 0)) (fun V _ _ e => by
    simp [SmallD0.eval_subst, succEq])
  obtain ⟨c1, h1⟩ := d0_inst (succEq.subst (![tOne, tDbl tOne] : Fin 2 → ArithTerm 0)) (fun V _ _ e => by
    simp [SmallD0.eval_subst, succEq, tDbl])
  obtain ⟨c2, h2⟩ := d0_inst (succEq.subst (![tDbl #0, tOdd #0] : Fin 2 → ArithTerm 1)) (fun V _ _ e => by
    simp [SmallD0.eval_subst, succEq, tDbl, tOdd])
  obtain ⟨c3, h3⟩ := d0_rule1 succEq (succEq.subst (![tOdd #0, tDbl #1] : Fin 2 → ArithTerm 2)) (fun V _ _ e => by
    simp [SmallD0.eval_subst, succEq, tDbl, tOdd]
    intro h; rw [← h]; ring)
  refine ⟨c0 + c1 + c2 + c3 + 1, fun {V} _ _ y => ?_⟩
  generalize hK : c0 + c1 + c2 + c3 + 1 = K
  have k0 : (c0 : V) ≤ K := by exact_mod_cast (by omega : c0 ≤ K)
  have k1 : (c1 : V) ≤ K := by exact_mod_cast (by omega : c1 ≤ K)
  have k2 : (c2 : V) ≤ K := by exact_mod_cast (by omega : c2 ≤ K)
  have k3 : (c3 : V) ≤ K := by exact_mod_cast (by omega : c3 ≤ K)
  induction y using ISigma1.sigma1_order_induction with
  | hP =>
    exact def_box true (def_cost_succ _)
      (def_sb succEq (def_vcons def_id (def_vcons def_succ def_vnil)))
  | ind y ih =>
    rcases num_cases y with rfl | rfl | ⟨b, hb, rfl | rfl⟩
    · have h := h0 (V := V) ![] 0 len_vnil
      have e1 : sb (succEq.subst (![tZero, tOne] : Fin 2 → ArithTerm 0)) (![] : Fin 0 → V) = sb succEq ![0, 0 + 1] := by
        rw [zero_add]
        exact sb_subst succEq (termIs_cons (TermIs.zero _) (termIs_cons (TermIs.one _) termIs_nil))
      rw [e1] at h
      exact boxCoreV_mono (le_KQ (cK k0 (by simp))) h
    · have h := h1 (V := V) ![] 0 len_vnil
      have e1 : sb (succEq.subst (![tOne, tDbl tOne] : Fin 2 → ArithTerm 0)) (![] : Fin 0 → V) = sb succEq ![1, 1 + 1] := by
        have e2 : (1 : V) + 1 = 2 * 1 := by rw [mul_one, one_add_one_eq_two]
        rw [e2]
        exact sb_subst succEq (termIs_cons (TermIs.one _)
          (termIs_cons (TermIs.dbl (TermIs.one _) (by simp)) termIs_nil))
      rw [e1] at h
      exact boxCoreV_mono (le_KQ (cK k1 (by simp))) h
    · have h := h2 ![b] ‖b‖ (len_vcons (le_refl _) len_vnil)
      have e1 : sb (succEq.subst (![tDbl #0, tOdd #0] : Fin 2 → ArithTerm 1)) ![b] = sb succEq ![2 * b, 2 * b + 1] :=
        sb_subst succEq (termIs_cons (TermIs.dbl (TermIs.bvar _ 0) hb)
          (termIs_cons (TermIs.odd (TermIs.bvar _ 0) hb) termIs_nil))
      rw [e1] at h
      rw [length_two_mul_of_pos hb]
      exact boxCoreV_mono (le_KQ (cK k2 le_self_add)) h
    · have hi := ih b (lt_two_mul_add_one b)
      have h := h3 ![b, b + 1] (‖b‖ + 1) _
        (len_vcons le_self_add (len_vcons (length_add_one_le b) len_vnil)) hi
      have e1 : sb (succEq.subst (![tOdd #0, tDbl #1] : Fin 2 → ArithTerm 2)) ![b, b + 1] =
          sb succEq ![2 * b + 1, 2 * b + 1 + 1] := by
        have e2 : 2 * b + 1 + 1 = 2 * (b + 1) := by ring
        rw [e2]
        exact sb_subst succEq (termIs_cons (TermIs.odd (TermIs.bvar _ 0) hb)
          (termIs_cons (TermIs.dbl (TermIs.bvar _ 1) (by simp)) termIs_nil))
      rw [e1] at h
      rw [length_two_mul_add_one]
      exact boxCoreV_mono (step_le (cK k3 (le_refl _)) le_self_add (le_refl _)) h

/-! ### Sums of numerals -/

lemma def_cost_add (K : V) : 𝚺ᴬ₁-Function₁ (fun p : V =>
    K * (‖π₁ p‖ + 1) * ((‖π₁ p‖ + ‖π₂ p‖ + 2) * (‖π₁ p‖ + ‖π₂ p‖ + 2))) := by
  definability

lemma def_pi1 : 𝚺ᴬ₁-Function₁ (fun p : V => π₁ p) := by definability

lemma def_pi2 : 𝚺ᴬ₁-Function₁ (fun p : V => π₂ p) := by definability

lemma def_pisum : 𝚺ᴬ₁-Function₁ (fun p : V => π₁ p + π₂ p) := by definability

/-- The parity step of the addition proof. -/
lemma add_step {K c : V} {a b x' y' z' : V} {w : Fin 3 → ArithTerm 3} (hc : c ≤ K)
    (hrule : ∀ (e : Fin 3 → V) (M u : V), (∀ i, ‖e i‖ ≤ M) → BoxCoreV true u (sb addEq e) →
      BoxCoreV true (c * (M + 1) + u) (sb (addEq.subst w) e))
    (hw : ∀ i, TermIs (w i) ![a, b, a + b] (![x', y', z'] i))
    (hx : ‖x'‖ = ‖a‖ + 1) (hy : ‖y'‖ = ‖b‖ + 1)
    (ih : BoxCoreV true (K * (‖a‖ + 1) * ((‖a‖ + ‖b‖ + 2) * (‖a‖ + ‖b‖ + 2)))
      (sb addEq ![a, b, a + b])) :
    BoxCoreV true (K * (‖x'‖ + 1) * ((‖x'‖ + ‖y'‖ + 2) * (‖x'‖ + ‖y'‖ + 2)))
      (sb addEq ![x', y', z']) := by
  have h := hrule ![a, b, a + b] (‖a‖ + ‖b‖ + 1) _
    (len_vcons (le_trans le_self_add le_self_add)
      (len_vcons (le_trans le_add_self le_self_add) (len_vcons (length_add_le' a b) len_vnil))) ih
  rw [sb_subst addEq hw] at h
  rw [hx, hy]
  refine boxCoreV_mono (step_le ?_ ?_ (le_refl _)) h
  · refine cK hc (le_sq ?_ (le_trans (by simp) le_add_self))
    exact le_iff_exists_add.mpr ⟨2, by ring⟩
  · have e1 : ‖a‖ + ‖b‖ + 2 ≤ ‖a‖ + 1 + (‖b‖ + 1) + 2 := le_iff_exists_add.mpr ⟨2, by ring⟩
    exact mul_le_mul e1 e1 (by simp) (by simp)

/-- The carry step of the addition proof. -/
lemma add_step_oo {K Ks coo : V} {a b : V} (hc : coo + Ks ≤ K) (ha : 0 < a) (hb : 0 < b)
    (hoo : ∀ (e : Fin 4 → V) (M u₁ u₂ : V), (∀ i, ‖e i‖ ≤ M) →
      BoxCoreV true u₁ (sb (addEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4)) e) →
      BoxCoreV true u₂ (sb (succEq.subst (![#2, #3] : Fin 2 → ArithTerm 4)) e) →
      BoxCoreV true (coo * (M + 1) + (u₁ + u₂))
        (sb (addEq.subst (![tOdd #0, tOdd #1, tDbl #3] : Fin 3 → ArithTerm 4)) e))
    (hsucc : BoxCoreV true (Ks * (‖a + b‖ + 1) * (‖a + b‖ + 1)) (sb succEq ![a + b, a + b + 1]))
    (ih : BoxCoreV true (K * (‖a‖ + 1) * ((‖a‖ + ‖b‖ + 2) * (‖a‖ + ‖b‖ + 2)))
      (sb addEq ![a, b, a + b])) :
    BoxCoreV true (K * (‖a‖ + 1 + 1) * ((‖a‖ + 1 + (‖b‖ + 1) + 2) * (‖a‖ + 1 + (‖b‖ + 1) + 2)))
      (sb addEq ![2 * a + 1, 2 * b + 1, 2 * (a + b + 1)]) := by
    have hN1 : ∀ u v : V, (1 : V) ≤ u + v + 2 := fun u v => le_trans (by simp) le_add_self
    have hsl : ‖a + b‖ ≤ ‖a‖ + ‖b‖ + 1 := length_add_le' a b
    have hi1 : BoxCoreV true (K * (‖a‖ + 1) * ((‖a‖ + ‖b‖ + 2) * (‖a‖ + ‖b‖ + 2)))
        (sb (addEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4))
        ![a, b, a + b, a + b + 1]) := by
      have e1 : sb (addEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4)) ![a, b, a + b, a + b + 1] =
          sb addEq ![a, b, a + b] :=
        sb_subst addEq (termIs_cons (TermIs.bvar _ 0)
          (termIs_cons (TermIs.bvar _ 1) (termIs_cons (TermIs.bvar _ 2) termIs_nil)))
      rw [e1]
      exact ih
    have hi2 : BoxCoreV true (Ks * (‖a + b‖ + 1) * (‖a + b‖ + 1))
        (sb (succEq.subst (![#2, #3] : Fin 2 → ArithTerm 4))
        ![a, b, a + b, a + b + 1]) := by
      have e1 : sb (succEq.subst (![#2, #3] : Fin 2 → ArithTerm 4)) ![a, b, a + b, a + b + 1] =
          sb succEq ![a + b, a + b + 1] :=
        sb_subst succEq (termIs_cons (TermIs.bvar _ 2) (termIs_cons (TermIs.bvar _ 3) termIs_nil))
      rw [e1]
      exact hsucc
    have h := hoo ![a, b, a + b, a + b + 1] (‖a‖ + ‖b‖ + 2) _ _
      (len_vcons (le_trans le_self_add le_self_add)
        (len_vcons (le_trans le_add_self le_self_add)
          (len_vcons (le_trans hsl (le_iff_exists_add.mpr ⟨1, by ring⟩))
            (len_vcons (le_trans (length_add_one_le _)
              (le_trans (add_le_add hsl (le_refl 1)) (le_of_eq (by ring))))
              len_vnil)))) hi1 hi2
    have e4 : sb (addEq.subst (![tOdd #0, tOdd #1, tDbl #3] : Fin 3 → ArithTerm 4))
        ![a, b, a + b, a + b + 1] = sb addEq ![2 * a + 1, 2 * b + 1, 2 * (a + b + 1)] :=
      sb_subst addEq (termIs_cons (TermIs.odd (TermIs.bvar _ 0) ha)
        (termIs_cons (TermIs.odd (TermIs.bvar _ 1) hb)
          (termIs_cons (TermIs.dbl (TermIs.bvar _ 3) (by simp)) termIs_nil)))
    rw [e4] at h
    refine boxCoreV_mono ?_ h
    have e3 : coo * (‖a‖ + ‖b‖ + 2 + 1) +
        (K * (‖a‖ + 1) * ((‖a‖ + ‖b‖ + 2) * (‖a‖ + ‖b‖ + 2)) +
          Ks * (‖a + b‖ + 1) * (‖a + b‖ + 1)) =
        (coo * (‖a‖ + ‖b‖ + 2 + 1) + Ks * ((‖a + b‖ + 1) * (‖a + b‖ + 1))) +
          K * (‖a‖ + 1) * ((‖a‖ + ‖b‖ + 2) * (‖a‖ + ‖b‖ + 2)) := by ring
    rw [e3]
    have hN : ‖a‖ + ‖b‖ + 2 ≤ ‖a‖ + 1 + (‖b‖ + 1) + 2 := le_iff_exists_add.mpr ⟨2, by ring⟩
    have hS : ‖a + b‖ + 1 ≤ ‖a‖ + 1 + (‖b‖ + 1) + 2 :=
      le_trans (add_le_add hsl (le_refl _)) (le_iff_exists_add.mpr ⟨2, by ring⟩)
    refine step_le (sum2_le hc (le_sq ?_ (hN1 _ _)) (mul_le_mul hS hS (by simp) (by simp)))
      (mul_le_mul hN hN (by simp) (by simp)) (le_refl _)
    exact le_iff_exists_add.mpr ⟨1, by ring⟩


theorem box_add_aux : ∃ K : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y : V),
    BoxCoreV true ((K : V) * (‖x‖ + 1) * ((‖x‖ + ‖y‖ + 2) * (‖x‖ + ‖y‖ + 2)))
      (sb addEq ![x, y, x + y]) := by
  obtain ⟨Ks, hs⟩ := box_succ_aux
  obtain ⟨cz1, hz1⟩ := d0_inst (addEq.subst (![tZero, #0, #0] : Fin 3 → ArithTerm 1))
    (fun V _ _ e => by simp [SmallD0.eval_subst, addEq])
  obtain ⟨cz2, hz2⟩ := d0_inst (addEq.subst (![#0, tZero, #0] : Fin 3 → ArithTerm 1))
    (fun V _ _ e => by simp [SmallD0.eval_subst, addEq])
  obtain ⟨co1, ho1⟩ := d0_rule1 succEq (addEq.subst (![tOne, #0, #1] : Fin 3 → ArithTerm 2))
    (fun V _ _ e => by
      simp [SmallD0.eval_subst, addEq, succEq]
      intro h; rw [← h, add_comm])
  obtain ⟨co2, ho2⟩ := d0_rule1 succEq (addEq.subst (![#0, tOne, #1] : Fin 3 → ArithTerm 2))
    (fun V _ _ e => by simp [SmallD0.eval_subst, addEq, succEq])
  obtain ⟨cee, hee⟩ := d0_rule1 addEq
    (addEq.subst (![tDbl #0, tDbl #1, tDbl #2] : Fin 3 → ArithTerm 3)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, addEq, tDbl]
      intro h; rw [← h]; ring)
  obtain ⟨ceo, heo⟩ := d0_rule1 addEq
    (addEq.subst (![tDbl #0, tOdd #1, tOdd #2] : Fin 3 → ArithTerm 3)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, addEq, tDbl, tOdd]
      intro h; rw [← h]; ring)
  obtain ⟨coe, hoe⟩ := d0_rule1 addEq
    (addEq.subst (![tOdd #0, tDbl #1, tOdd #2] : Fin 3 → ArithTerm 3)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, addEq, tDbl, tOdd]
      intro h; rw [← h]; ring)
  obtain ⟨coo, hoo⟩ := d0_rule2 (addEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4))
    (succEq.subst (![#2, #3] : Fin 2 → ArithTerm 4))
    (addEq.subst (![tOdd #0, tOdd #1, tDbl #3] : Fin 3 → ArithTerm 4)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, addEq, succEq, tDbl, tOdd]
      intro h h'; rw [← h', ← h]; ring)
  refine ⟨Ks + cz1 + cz2 + co1 + co2 + cee + ceo + coe + coo + 1, fun {V} _ _ x y => ?_⟩
  generalize hK : Ks + cz1 + cz2 + co1 + co2 + cee + ceo + coe + coo + 1 = K
  have kz1 : (cz1 : V) ≤ K := by exact_mod_cast (by omega : cz1 ≤ K)
  have kz2 : (cz2 : V) ≤ K := by exact_mod_cast (by omega : cz2 ≤ K)
  have ko1 : (co1 : V) + Ks ≤ K := by exact_mod_cast (by omega : co1 + Ks ≤ K)
  have ko2 : (co2 : V) + Ks ≤ K := by exact_mod_cast (by omega : co2 + Ks ≤ K)
  have kee : (cee : V) ≤ K := by exact_mod_cast (by omega : cee ≤ K)
  have keo : (ceo : V) ≤ K := by exact_mod_cast (by omega : ceo ≤ K)
  have koe : (coe : V) ≤ K := by exact_mod_cast (by omega : coe ≤ K)
  have koo : (coo : V) + Ks ≤ K := by exact_mod_cast (by omega : coo + Ks ≤ K)
  suffices hmain : ∀ p : V, BoxCoreV true ((K : V) * (‖π₁ p‖ + 1) *
      ((‖π₁ p‖ + ‖π₂ p‖ + 2) * (‖π₁ p‖ + ‖π₂ p‖ + 2))) (sb addEq ![π₁ p, π₂ p, π₁ p + π₂ p]) by
    simpa using hmain ⟪x, y⟫
  clear x y
  intro p
  induction p using ISigma1.sigma1_order_induction with
  | hP =>
    exact def_box true (def_cost_add _)
      (def_sb addEq (def_vcons def_pi1 (def_vcons def_pi2 (def_vcons def_pisum def_vnil))))
  | ind p ih =>
    obtain ⟨x, y, rfl⟩ : ∃ x y : V, p = ⟪x, y⟫ := ⟨π₁ p, π₂ p, by simp⟩
    simp only [pi₁_pair, pi₂_pair]
    have ih' : ∀ a b : V, a < x → b < y → BoxCoreV true ((K : V) * (‖a‖ + 1) *
        ((‖a‖ + ‖b‖ + 2) * (‖a‖ + ‖b‖ + 2))) (sb addEq ![a, b, a + b]) := fun a b ha hb => by
      simpa using ih ⟪a, b⟫ (pair_lt_pair ha hb)
    have hN1 : ∀ u v : V, (1 : V) ≤ u + v + 2 := fun u v => le_trans (by simp) le_add_self
    rcases num_cases x with rfl | rfl | ⟨a, ha, hx⟩
    · -- `0 + y`
      have h := hz1 ![y] ‖y‖ (len_vcons (le_refl _) len_vnil)
      have e1 : sb (addEq.subst (![tZero, #0, #0] : Fin 3 → ArithTerm 1)) ![y] =
          sb addEq ![0, y, 0 + y] := by
        rw [zero_add]
        exact sb_subst addEq (termIs_cons (TermIs.zero _) (termIs_cons (TermIs.bvar _ 0)
          (termIs_cons (TermIs.bvar _ 0) termIs_nil)))
      rw [e1] at h
      refine boxCoreV_mono (le_KQ (cK kz1 (le_sq ?_ (hN1 _ _)))) h
      exact le_iff_exists_add.mpr ⟨‖(0 : V)‖ + 1, by ring⟩
    · -- `1 + y`
      have h := ho1 ![y, y + 1] (‖y‖ + 1) _
        (len_vcons le_self_add (len_vcons (length_add_one_le y) len_vnil)) (hs y)
      have e1 : sb (addEq.subst (![tOne, #0, #1] : Fin 3 → ArithTerm 2)) ![y, y + 1] =
          sb addEq ![1, y, 1 + y] := by
        rw [add_comm 1 y]
        exact sb_subst addEq (termIs_cons (TermIs.one _) (termIs_cons (TermIs.bvar _ 0)
          (termIs_cons (TermIs.bvar _ 1) termIs_nil)))
      rw [e1] at h
      refine boxCoreV_mono (le_KQ ?_) h
      have e2 : (Ks : V) * (‖y‖ + 1) * (‖y‖ + 1) = (Ks : V) * ((‖y‖ + 1) * (‖y‖ + 1)) := by ring
      rw [e2]
      have hle : ‖y‖ + 1 ≤ ‖(1 : V)‖ + ‖y‖ + 2 := le_iff_exists_add.mpr ⟨‖(1 : V)‖ + 1, by ring⟩
      refine sum2_le ko1 (le_sq ?_ (hN1 _ _)) (mul_le_mul hle hle (by simp) (by simp))
      exact le_iff_exists_add.mpr ⟨‖(1 : V)‖, by ring⟩
    · rcases num_cases y with rfl | rfl | ⟨b, hb, hy⟩
      · -- `x + 0`
        have h := hz2 ![x] ‖x‖ (len_vcons (le_refl _) len_vnil)
        have e1 : sb (addEq.subst (![#0, tZero, #0] : Fin 3 → ArithTerm 1)) ![x] =
            sb addEq ![x, 0, x + 0] := by
          rw [add_zero]
          exact sb_subst addEq (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.zero _)
            (termIs_cons (TermIs.bvar _ 0) termIs_nil)))
        rw [e1] at h
        refine boxCoreV_mono (le_KQ (cK kz2 (le_sq ?_ (hN1 _ _)))) h
        exact le_iff_exists_add.mpr ⟨‖(0 : V)‖ + 1, by ring⟩
      · -- `x + 1`
        have h := ho2 ![x, x + 1] (‖x‖ + 1) _
          (len_vcons le_self_add (len_vcons (length_add_one_le x) len_vnil)) (hs x)
        have e1 : sb (addEq.subst (![#0, tOne, #1] : Fin 3 → ArithTerm 2)) ![x, x + 1] =
            sb addEq ![x, 1, x + 1] :=
          sb_subst addEq (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.one _)
            (termIs_cons (TermIs.bvar _ 1) termIs_nil)))
        rw [e1] at h
        refine boxCoreV_mono (le_KQ ?_) h
        have e2 : (Ks : V) * (‖x‖ + 1) * (‖x‖ + 1) = (Ks : V) * ((‖x‖ + 1) * (‖x‖ + 1)) := by ring
        rw [e2]
        have hle : ‖x‖ + 1 ≤ ‖x‖ + ‖(1 : V)‖ + 2 := le_iff_exists_add.mpr ⟨‖(1 : V)‖ + 1, by ring⟩
        refine sum2_le ko2 (le_sq ?_ (hN1 _ _)) (mul_le_mul hle hle (by simp) (by simp))
        exact le_iff_exists_add.mpr ⟨‖(1 : V)‖, by ring⟩
      · have hax : a < x := by
          rcases hx with rfl | rfl
          · exact lt_two_mul_of_pos ha
          · exact lt_two_mul_add_one a
        have hby : b < y := by
          rcases hy with rfl | rfl
          · exact lt_two_mul_of_pos hb
          · exact lt_two_mul_add_one b
        have hi := ih' a b hax hby
        have hab : 0 < a + b := lt_of_lt_of_le ha le_self_add
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · have e2 : 2 * a + 2 * b = 2 * (a + b) := by ring
          rw [e2]
          exact add_step kee (fun e M u => hee e M u)
            (termIs_cons (TermIs.dbl (TermIs.bvar _ 0) ha)
              (termIs_cons (TermIs.dbl (TermIs.bvar _ 1) hb)
                (termIs_cons (TermIs.dbl (TermIs.bvar _ 2) hab) termIs_nil)))
            (length_two_mul_of_pos ha) (length_two_mul_of_pos hb) hi
        · have e2 : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by ring
          rw [e2]
          exact add_step keo (fun e M u => heo e M u)
            (termIs_cons (TermIs.dbl (TermIs.bvar _ 0) ha)
              (termIs_cons (TermIs.odd (TermIs.bvar _ 1) hb)
                (termIs_cons (TermIs.odd (TermIs.bvar _ 2) hab) termIs_nil)))
            (length_two_mul_of_pos ha) (length_two_mul_add_one b) hi
        · have e2 : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by ring
          rw [e2]
          exact add_step koe (fun e M u => hoe e M u)
            (termIs_cons (TermIs.odd (TermIs.bvar _ 0) ha)
              (termIs_cons (TermIs.dbl (TermIs.bvar _ 1) hb)
                (termIs_cons (TermIs.odd (TermIs.bvar _ 2) hab) termIs_nil)))
            (length_two_mul_add_one a) (length_two_mul_of_pos hb) hi
        · -- two odd numbers: a carry
          have e2 : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by ring
          rw [e2, length_two_mul_add_one, length_two_mul_add_one]
          exact add_step_oo koo ha hb (fun e M u₁ u₂ => hoo e M u₁ u₂) (hs (a + b)) hi

/-! ### Products of numerals -/

/-- The cost of one step of the multiplication proof. -/
noncomputable def mulQ (x y : V) : V :=
  (‖x‖ + ‖y‖ + 2) * ((‖x‖ + ‖y‖ + 2 + (‖x‖ + ‖y‖ + 2)) * (‖x‖ + ‖y‖ + 2 + (‖x‖ + ‖y‖ + 2)))

lemma def_cost_mul (K x : V) : 𝚺ᴬ₁-Function₁ (fun y : V => K * (‖y‖ + 1) * mulQ x y) := by
  unfold mulQ; definability

lemma le_mulQ {u x y : V} (h : u ≤ ‖x‖ + ‖y‖ + 2) : u ≤ mulQ x y := by
  have h1 : (1 : V) ≤ ‖x‖ + ‖y‖ + 2 := le_trans (by simp) le_add_self
  have h2 : (1 : V) ≤ ‖x‖ + ‖y‖ + 2 + (‖x‖ + ‖y‖ + 2) := le_trans h1 le_self_add
  calc u ≤ ‖x‖ + ‖y‖ + 2 := h
    _ = (‖x‖ + ‖y‖ + 2) * (1 * 1) := by simp
    _ ≤ mulQ x y := mul_le_mul (le_refl _) (mul_le_mul h2 h2 (by simp) (by simp)) (by simp)
        (by simp)

lemma mulQ_mono {x q y : V} (h : ‖q‖ ≤ ‖y‖) : mulQ x q ≤ mulQ x y := by
  have h1 : ‖x‖ + ‖q‖ + 2 ≤ ‖x‖ + ‖y‖ + 2 := add_le_add (add_le_add (le_refl _) h) (le_refl _)
  have h2 := add_le_add h1 h1
  exact mul_le_mul h1 (mul_le_mul h2 h2 (by simp) (by simp)) (by simp) (by simp)

lemma mul_step_even {K ce x q : V} (hc : ce ≤ K) (hq : 0 < q) (hp : 0 < x * q)
    (hce : ∀ (e : Fin 3 → V) (M u : V), (∀ i, ‖e i‖ ≤ M) → BoxCoreV true u (sb mulEq e) →
      BoxCoreV true (ce * (M + 1) + u)
        (sb (mulEq.subst (![#0, tDbl #1, tDbl #2] : Fin 3 → ArithTerm 3)) e))
    (ih : BoxCoreV true (K * (‖q‖ + 1) * mulQ x q) (sb mulEq ![x, q, x * q])) :
    BoxCoreV true (K * (‖2 * q‖ + 1) * mulQ x (2 * q)) (sb mulEq ![x, 2 * q, x * (2 * q)]) := by
  have h := hce ![x, q, x * q] (‖x‖ + ‖q‖) _
    (len_vcons le_self_add (len_vcons le_add_self (len_vcons (length_mul_le x q) len_vnil))) ih
  have e1 : sb (mulEq.subst (![#0, tDbl #1, tDbl #2] : Fin 3 → ArithTerm 3)) ![x, q, x * q] =
      sb mulEq ![x, 2 * q, x * (2 * q)] := by
    have e2 : x * (2 * q) = 2 * (x * q) := by ring
    rw [e2]
    exact sb_subst mulEq (termIs_cons (TermIs.bvar _ 0)
      (termIs_cons (TermIs.dbl (TermIs.bvar _ 1) hq)
        (termIs_cons (TermIs.dbl (TermIs.bvar _ 2) hp) termIs_nil)))
  rw [e1] at h
  have hl : ‖2 * q‖ = ‖q‖ + 1 := length_two_mul_of_pos hq
  rw [hl]
  refine boxCoreV_mono (step_le (cK hc (le_mulQ ?_)) (mulQ_mono (by rw [hl]; exact le_self_add))
    (le_refl _)) h
  rw [hl]; exact le_iff_exists_add.mpr ⟨2, by ring⟩

lemma mul_step_odd {K Ka cod x q : V} (hc : cod + Ka ≤ K) (hq : 0 < q) (hp : 0 < x * q)
    (hcod : ∀ (e : Fin 4 → V) (M u₁ u₂ : V), (∀ i, ‖e i‖ ≤ M) →
      BoxCoreV true u₁ (sb (mulEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4)) e) →
      BoxCoreV true u₂ (sb (addEq.subst (![tDbl #2, #0, #3] : Fin 3 → ArithTerm 4)) e) →
      BoxCoreV true (cod * (M + 1) + (u₁ + u₂))
        (sb (mulEq.subst (![#0, tOdd #1, #3] : Fin 3 → ArithTerm 4)) e))
    (hadd : BoxCoreV true (Ka * (‖2 * (x * q)‖ + 1) *
        ((‖2 * (x * q)‖ + ‖x‖ + 2) * (‖2 * (x * q)‖ + ‖x‖ + 2)))
      (sb addEq ![2 * (x * q), x, 2 * (x * q) + x]))
    (ih : BoxCoreV true (K * (‖q‖ + 1) * mulQ x q) (sb mulEq ![x, q, x * q])) :
    BoxCoreV true (K * (‖2 * q + 1‖ + 1) * mulQ x (2 * q + 1))
      (sb mulEq ![x, 2 * q + 1, x * (2 * q + 1)]) := by
  have er : x * (2 * q + 1) = 2 * (x * q) + x := by ring
  have hl : ‖2 * q + 1‖ = ‖q‖ + 1 := length_two_mul_add_one q
  have hpl : ‖x * q‖ ≤ ‖x‖ + ‖q‖ := length_mul_le x q
  have h2p : ‖2 * (x * q)‖ = ‖x * q‖ + 1 := length_two_mul_of_pos hp
  have hrl : ‖2 * (x * q) + x‖ ≤ ‖x‖ + ‖q‖ + 1 := by
    rw [← er]; exact le_trans (length_mul_le _ _) (by rw [hl, add_assoc])
  have hi1 : BoxCoreV true (K * (‖q‖ + 1) * mulQ x q)
      (sb (mulEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4))
        ![x, q, x * q, 2 * (x * q) + x]) := by
    have e1 : sb (mulEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4))
        ![x, q, x * q, 2 * (x * q) + x] = sb mulEq ![x, q, x * q] :=
      sb_subst mulEq (termIs_cons (TermIs.bvar _ 0)
        (termIs_cons (TermIs.bvar _ 1) (termIs_cons (TermIs.bvar _ 2) termIs_nil)))
    rw [e1]; exact ih
  have hi2 : BoxCoreV true (Ka * (‖2 * (x * q)‖ + 1) *
        ((‖2 * (x * q)‖ + ‖x‖ + 2) * (‖2 * (x * q)‖ + ‖x‖ + 2)))
      (sb (addEq.subst (![tDbl #2, #0, #3] : Fin 3 → ArithTerm 4))
        ![x, q, x * q, 2 * (x * q) + x]) := by
    have e1 : sb (addEq.subst (![tDbl #2, #0, #3] : Fin 3 → ArithTerm 4))
        ![x, q, x * q, 2 * (x * q) + x] = sb addEq ![2 * (x * q), x, 2 * (x * q) + x] :=
      sb_subst addEq (termIs_cons (TermIs.dbl (TermIs.bvar _ 2) hp)
        (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.bvar _ 3) termIs_nil)))
    rw [e1]; exact hadd
  have h := hcod ![x, q, x * q, 2 * (x * q) + x] (‖x‖ + ‖q‖ + 1) _ _
    (len_vcons (le_trans le_self_add le_self_add)
      (len_vcons (le_trans le_add_self le_self_add)
        (len_vcons (le_trans hpl le_self_add) (len_vcons hrl len_vnil)))) hi1 hi2
  have e4 : sb (mulEq.subst (![#0, tOdd #1, #3] : Fin 3 → ArithTerm 4))
      ![x, q, x * q, 2 * (x * q) + x] = sb mulEq ![x, 2 * q + 1, x * (2 * q + 1)] := by
    rw [er]
    exact sb_subst mulEq (termIs_cons (TermIs.bvar _ 0)
      (termIs_cons (TermIs.odd (TermIs.bvar _ 1) hq) (termIs_cons (TermIs.bvar _ 3) termIs_nil)))
  rw [e4] at h
  rw [hl]
  refine boxCoreV_mono ?_ h
  have e3 : cod * (‖x‖ + ‖q‖ + 1 + 1) + (K * (‖q‖ + 1) * mulQ x q +
        Ka * (‖2 * (x * q)‖ + 1) * ((‖2 * (x * q)‖ + ‖x‖ + 2) * (‖2 * (x * q)‖ + ‖x‖ + 2))) =
      (cod * (‖x‖ + ‖q‖ + 1 + 1) + Ka * ((‖2 * (x * q)‖ + 1) *
        ((‖2 * (x * q)‖ + ‖x‖ + 2) * (‖2 * (x * q)‖ + ‖x‖ + 2)))) +
        K * (‖q‖ + 1) * mulQ x q := by ring
  rw [e3]
  have hN : ‖x‖ + ‖q‖ + 1 + 1 ≤ ‖x‖ + ‖2 * q + 1‖ + 2 := by
    rw [hl]; exact le_iff_exists_add.mpr ⟨1, by ring⟩
  have h1 : ‖2 * (x * q)‖ + 1 ≤ ‖x‖ + ‖2 * q + 1‖ + 2 := by
    rw [hl, h2p]
    exact le_trans (add_le_add (add_le_add hpl (le_refl 1)) (le_refl 1))
      (le_iff_exists_add.mpr ⟨1, by ring⟩)
  have h2 : ‖2 * (x * q)‖ + ‖x‖ + 2 ≤ ‖x‖ + ‖2 * q + 1‖ + 2 + (‖x‖ + ‖2 * q + 1‖ + 2) := by
    rw [hl, h2p]
    exact le_trans (add_le_add (add_le_add (add_le_add hpl (le_refl 1)) (le_refl _)) (le_refl 2))
      (le_iff_exists_add.mpr ⟨‖q‖ + 3, by ring⟩)
  refine step_le (sum2_le hc (le_mulQ hN) ?_) (mulQ_mono (by rw [hl]; exact le_self_add))
    (le_refl _)
  exact mul_le_mul h1 (mul_le_mul h2 h2 (by simp) (by simp)) (by simp) (by simp)

theorem box_mul_aux : ∃ K : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y : V),
    BoxCoreV true ((K : V) * (‖y‖ + 1) * mulQ x y) (sb mulEq ![x, y, x * y]) := by
  obtain ⟨Ka, hadd⟩ := box_add_aux
  obtain ⟨cm0, hm0⟩ := d0_inst (mulEq.subst (![tZero, #0, tZero] : Fin 3 → ArithTerm 1))
    (fun V _ _ e => by simp [SmallD0.eval_subst, mulEq])
  obtain ⟨cy0, hy0⟩ := d0_inst (mulEq.subst (![#0, tZero, tZero] : Fin 3 → ArithTerm 1))
    (fun V _ _ e => by simp [SmallD0.eval_subst, mulEq])
  obtain ⟨cy1, hy1⟩ := d0_inst (mulEq.subst (![#0, tOne, #0] : Fin 3 → ArithTerm 1))
    (fun V _ _ e => by simp [SmallD0.eval_subst, mulEq])
  obtain ⟨ce, hce⟩ := d0_rule1 mulEq
    (mulEq.subst (![#0, tDbl #1, tDbl #2] : Fin 3 → ArithTerm 3)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, mulEq, tDbl]
      intro h; rw [← h]; ring)
  obtain ⟨cod, hcod⟩ := d0_rule2 (mulEq.subst (![#0, #1, #2] : Fin 3 → ArithTerm 4))
    (addEq.subst (![tDbl #2, #0, #3] : Fin 3 → ArithTerm 4))
    (mulEq.subst (![#0, tOdd #1, #3] : Fin 3 → ArithTerm 4)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, mulEq, addEq, tDbl, tOdd]
      intro h h'; rw [← h', ← h]; ring)
  refine ⟨Ka + cm0 + cy0 + cy1 + ce + cod + 1, fun {V} _ _ x y => ?_⟩
  generalize hK : Ka + cm0 + cy0 + cy1 + ce + cod + 1 = K
  have km0 : (cm0 : V) ≤ K := by exact_mod_cast (by omega : cm0 ≤ K)
  have ky0 : (cy0 : V) ≤ K := by exact_mod_cast (by omega : cy0 ≤ K)
  have ky1 : (cy1 : V) ≤ K := by exact_mod_cast (by omega : cy1 ≤ K)
  have ke : (ce : V) ≤ K := by exact_mod_cast (by omega : ce ≤ K)
  have kod : (cod : V) + Ka ≤ K := by exact_mod_cast (by omega : cod + Ka ≤ K)
  by_cases hx0 : x = 0
  · subst hx0
    have h := hm0 ![y] ‖y‖ (len_vcons (le_refl _) len_vnil)
    have e1 : sb (mulEq.subst (![tZero, #0, tZero] : Fin 3 → ArithTerm 1)) ![y] =
        sb mulEq ![0, y, 0 * y] := by
      rw [zero_mul]
      exact sb_subst mulEq (termIs_cons (TermIs.zero _) (termIs_cons (TermIs.bvar _ 0)
        (termIs_cons (TermIs.zero _) termIs_nil)))
    rw [e1] at h
    exact boxCoreV_mono (le_KQ (cK km0 (le_mulQ (le_iff_exists_add.mpr ⟨‖(0 : V)‖ + 1, by ring⟩)))) h
  have hx : 0 < x := pos_iff_ne_zero.mpr hx0
  induction y using ISigma1.sigma1_order_induction with
  | hP =>
    exact def_box true (def_cost_mul _ x)
      (def_sb mulEq (def_vcons (def_const x) (def_vcons def_id (def_vcons (def_mulc x def_id)
        def_vnil))))
  | ind y ih =>
    rcases num_cases y with rfl | rfl | ⟨q, hq, rfl | rfl⟩
    · have h := hy0 ![x] ‖x‖ (len_vcons (le_refl _) len_vnil)
      have e1 : sb (mulEq.subst (![#0, tZero, tZero] : Fin 3 → ArithTerm 1)) ![x] =
          sb mulEq ![x, 0, x * 0] := by
        rw [mul_zero]
        exact sb_subst mulEq (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.zero _)
          (termIs_cons (TermIs.zero _) termIs_nil)))
      rw [e1] at h
      exact boxCoreV_mono (le_KQ (cK ky0 (le_mulQ
        (le_iff_exists_add.mpr ⟨‖(0 : V)‖ + 1, by ring⟩)))) h
    · have h := hy1 ![x] ‖x‖ (len_vcons (le_refl _) len_vnil)
      have e1 : sb (mulEq.subst (![#0, tOne, #0] : Fin 3 → ArithTerm 1)) ![x] =
          sb mulEq ![x, 1, x * 1] := by
        rw [mul_one]
        exact sb_subst mulEq (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.one _)
          (termIs_cons (TermIs.bvar _ 0) termIs_nil)))
      rw [e1] at h
      exact boxCoreV_mono (le_KQ (cK ky1 (le_mulQ
        (le_iff_exists_add.mpr ⟨‖(1 : V)‖ + 1, by ring⟩)))) h
    · exact mul_step_even ke hq (mul_pos hx hq) (fun e M u => hce e M u)
        (ih q (lt_two_mul_of_pos hq))
    · exact mul_step_odd kod hq (mul_pos hx hq) (fun e M u₁ u₂ => hcod e M u₁ u₂)
        (hadd (2 * (x * q)) x) (ih q (lt_two_mul_add_one q))

/-! ### The three operations, with polynomial bounds -/

theorem box_succ : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y L : V),
    ‖y‖ + 1 ≤ L → BoxCoreV true ((k : V) * L ^ k) (sb succEq ![y, y + 1]) := by
  obtain ⟨K, hK⟩ := box_succ_aux
  exact ⟨_, fun {V} _ _ y L hL =>
    have h1 : (1 : V) ≤ L := le_trans le_add_self hL
    box_of_PL (PL.mul h1 (PL.mul h1 (PL.nat h1 K) (PL.self.le hL)) (PL.self.le hL)) (hK y)⟩

theorem box_add : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y L : V),
    ‖x‖ + ‖y‖ + 2 ≤ L → BoxCoreV true ((k : V) * L ^ k) (sb addEq ![x, y, x + y]) := by
  obtain ⟨K, hK⟩ := box_add_aux
  exact ⟨_, fun {V} _ _ x y L hL =>
    have h1 : (1 : V) ≤ L := le_trans (le_trans (by simp) le_add_self) hL
    have hx : ‖x‖ + 1 ≤ L := le_trans (le_iff_exists_add.mpr ⟨‖y‖ + 1, by ring⟩) hL
    box_of_PL (PL.mul h1 (PL.mul h1 (PL.nat h1 K) (PL.self.le hx))
      (PL.mul h1 (PL.self.le hL) (PL.self.le hL))) (hK x y)⟩

theorem box_mul : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y L : V),
    ‖x‖ + ‖y‖ + 2 ≤ L → BoxCoreV true ((k : V) * L ^ k) (sb mulEq ![x, y, x * y]) := by
  obtain ⟨K, hK⟩ := box_mul_aux
  exact ⟨_, fun {V} _ _ x y L hL =>
    have h1 : (1 : V) ≤ L := le_trans (le_trans (by simp) le_add_self) hL
    have hy : ‖y‖ + 1 ≤ L := le_trans (le_iff_exists_add.mpr ⟨‖x‖ + 1, by ring⟩) hL
    have hLL := PL.add h1 (PL.self.le hL) (PL.self.le hL)
    box_of_PL (PL.mul h1 (PL.mul h1 (PL.nat h1 K) (PL.self.le hy))
      (PL.mul h1 (PL.self.le hL) (PL.mul h1 hLL hLL))) (hK x y)⟩

end SOA.Logic.ArithPA
