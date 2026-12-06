import SOA.Logic.ArithPA.PolySigma1.Atoms

set_option autoImplicit false

/-!
# Bounded formulas at numerals

`compiles_of_noNestedBall`: a bounded formula without nested small universal quantifiers that
holds at `e`, with its small universal bounds below `B` and its existential witnesses below `W`,
is boxed at the numerals of `e`, at a length polynomial in any `L` that bounds `B + 1`, the bit
length of `W` and the bit lengths of `e`.

A small universal quantifier is unrolled by a `𝚺₁` induction on the bound (`ball_loop`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

universe u

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `φ` at numerals has proofs of length polynomial in `L`. -/
def Compiles {n : ℕ} (φ : SmallD0 n) : Prop :=
  ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (B W L : V) (e : Fin n → V),
    1 ≤ L → B + 1 ≤ L → ‖W‖ ≤ L → (∀ i, ‖e i‖ ≤ L) → φ.EvalBounded B W e →
    BoxCoreV true ((k : V) * L ^ k) (sb φ e)

/-! ### Environments under substitution -/

section env
omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma forall_cons1 {α : Type*} {n : ℕ} {P : (Fin (n + 1) → α) → Prop} (h : ∀ a e, P (a :> e)) :
    ∀ e, P e :=
  fun e => by
    have he : (e 0 :> fun i => e i.succ) = e := by
      funext i; cases i using Fin.cases <;> rfl
    exact he ▸ h (e 0) (fun i => e i.succ)

lemma forall_cons2 {α : Type*} {n : ℕ} {P : (Fin (n + 2) → α) → Prop}
    (h : ∀ a b e, P (a :> b :> e)) :
    ∀ e, P e :=
  forall_cons1 fun a => forall_cons1 fun b e => h a b e

lemma sub_keep0 {n : ℕ} (a b : V) (e : Fin n → V) :
    Semiterm.valb (a :> b :> e) ∘ ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ) =
      (a :> e) := by
  funext i; cases i using Fin.cases <;> simp

lemma sub_keep1 {n : ℕ} (a b : V) (e : Fin n → V) :
    Semiterm.valb (a :> b :> e) ∘ ((#1 : ArithTerm (n + 2)) :> fun i => #i.succ.succ) =
      (b :> e) := by
  funext i; cases i using Fin.cases <;> simp

lemma sub_pair {n : ℕ} (a b : V) (e : Fin n → V) :
    Semiterm.valb (a :> b :> e) ∘ (![#0, #1] : Fin 2 → ArithTerm (n + 2)) = ![a, b] := by
  funext i; fin_cases i <;> simp

lemma sub_tail {n : ℕ} (a : V) (e : Fin n → V) :
    Semiterm.valb (a :> e) ∘ (fun i => (#i.succ : ArithTerm (n + 1))) = e := by
  funext i; simp

lemma sub_zero {n : ℕ} (e : Fin n → V) :
    Semiterm.valb e ∘ ((tZero : ArithTerm n) :> fun i => #i) = ((0 : V) :> e) := by
  funext i; cases i using Fin.cases <;> simp

end env

/-! ### The cases without a small universal quantifier -/

theorem compiles_verum {n : ℕ} : Compiles.{u} (.verum : SmallD0 n) := by
  obtain ⟨c, hc⟩ := d0_inst (.verum : SmallD0 n) (fun V _ _ e => by simp)
  exact ⟨_, fun {V} _ _ B W L e h1 _ _ he _ =>
    box_of_PL (PL.mul h1 (PL.nat h1 c) (PL.succ h1)) (hc e L he)⟩

theorem compiles_falsum {n : ℕ} : Compiles.{u} (.falsum : SmallD0 n) :=
  ⟨0, fun {_} _ _ _ _ _ _ _ _ _ _ h => False.elim h⟩

theorem compiles_eq {n : ℕ} (t s : ArithTerm n) : Compiles.{u} (.eq t s) := by
  obtain ⟨k, hk⟩ := box_atom_eq t s
  exact ⟨k, fun {V} _ _ B W L e h1 _ _ he h => hk e L h1 he h⟩

theorem compiles_neq {n : ℕ} (t s : ArithTerm n) : Compiles.{u} (.neq t s) := by
  obtain ⟨k, hk⟩ := box_atom_neq t s
  exact ⟨k, fun {V} _ _ B W L e h1 _ _ he h => hk e L h1 he h⟩

theorem compiles_lt {n : ℕ} (t s : ArithTerm n) : Compiles.{u} (.lt t s) := by
  obtain ⟨k, hk⟩ := box_atom_lt t s
  exact ⟨k, fun {V} _ _ B W L e h1 _ _ he h => hk e L h1 he h⟩

theorem compiles_nlt {n : ℕ} (t s : ArithTerm n) : Compiles.{u} (.nlt t s) := by
  obtain ⟨k, hk⟩ := box_atom_nlt t s
  exact ⟨k, fun {V} _ _ B W L e h1 _ _ he h => hk e L h1 he h⟩

theorem compiles_and {n : ℕ} {φ ψ : SmallD0 n} (hφ : Compiles.{u} φ) (hψ : Compiles.{u} ψ) :
    Compiles.{u} (.and φ ψ) := by
  obtain ⟨k₁, h₁⟩ := hφ
  obtain ⟨k₂, h₂⟩ := hψ
  obtain ⟨c, hc⟩ := d0_rule2 φ ψ (.and φ ψ) (fun V _ _ e a b => by
    rw [SmallD0.eval_and]; exact ⟨a, b⟩)
  exact ⟨_, fun {V} _ _ B W L e h1 hB hW he h =>
    box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.succ h1))
        (PL.add h1 (PL.rfl' L k₁) (PL.rfl' L k₂)))
      (hc e L _ _ he (h₁ B W L e h1 hB hW he h.1) (h₂ B W L e h1 hB hW he h.2))⟩

lemma or_cost₁ (c₁ c₂ : ℕ) (L a b : V) :
    (c₁ : V) * (L + 1) + a ≤ ((c₁ + c₂ : ℕ) : V) * (L + 1) + (a + b) :=
  add_le_add (mul_le_mul (Nat.cast_le.mpr (Nat.le_add_right _ _)) (le_refl _) (by simp) (by simp))
    le_self_add

lemma or_cost₂ (c₁ c₂ : ℕ) (L a b : V) :
    (c₂ : V) * (L + 1) + b ≤ ((c₁ + c₂ : ℕ) : V) * (L + 1) + (a + b) :=
  add_le_add (mul_le_mul (Nat.cast_le.mpr (Nat.le_add_left _ _)) (le_refl _) (by simp) (by simp))
    le_add_self

theorem compiles_or {n : ℕ} {φ ψ : SmallD0 n} (hφ : Compiles.{u} φ) (hψ : Compiles.{u} ψ) :
    Compiles.{u} (.or φ ψ) := by
  obtain ⟨k₁, h₁⟩ := hφ
  obtain ⟨k₂, h₂⟩ := hψ
  obtain ⟨c₁, hc₁⟩ := d0_rule1 φ (.or φ ψ) (fun V _ _ e a => by
    rw [SmallD0.eval_or]; exact Or.inl a)
  obtain ⟨c₂, hc₂⟩ := d0_rule1 ψ (.or φ ψ) (fun V _ _ e b => by
    rw [SmallD0.eval_or]; exact Or.inr b)
  exact ⟨_, fun {V} _ _ B W L e h1 hB hW he h =>
    box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 (c₁ + c₂)) (PL.succ h1))
        (PL.add h1 (PL.rfl' L k₁) (PL.rfl' L k₂)))
      (h.elim
        (fun a => boxCoreV_mono (or_cost₁ c₁ c₂ L _ _)
          (hc₁ e L _ he (h₁ B W L e h1 hB hW he a)))
        (fun b => boxCoreV_mono (or_cost₂ c₁ c₂ L _ _)
          (hc₂ e L _ he (h₂ B W L e h1 hB hW he b))))⟩

theorem compiles_bex {n : ℕ} (t : ArithTerm n) {φ : SmallD0 (n + 1)} (hφ : Compiles.{u} φ) :
    Compiles.{u} (.bex t φ) := by
  obtain ⟨k₁, h₁⟩ := hφ
  obtain ⟨kl, hl⟩ := box_atom_lt (#0 : ArithTerm (n + 1)) (Rew.bShift t)
  obtain ⟨c, hc⟩ := d0_rule2 (.lt #0 (Rew.bShift t)) φ
    ((SmallD0.bex t φ).subst (fun i => (#i.succ : ArithTerm (n + 1))))
    (fun V _ _ => forall_cons1 fun w e a b => by
      rw [SmallD0.eval_subst, sub_tail, SmallD0.eval_bex]
      rw [SmallD0.eval_lt, valb_bShift, valb_bvar] at a
      exact ⟨w, a, b⟩)
  exact ⟨_, fun {V} _ _ B W L e h1 hB hW he h =>
    box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.succ h1))
        (PL.add h1 (PL.rfl' L kl) (PL.rfl' L k₁)))
      (by
        obtain ⟨w, hw, hwW, hb⟩ := h
        have he' := len_vcons (le_trans (length_monotone hwW) hW) he
        have e1 : sb ((SmallD0.bex t φ).subst (fun i => (#i.succ : ArithTerm (n + 1)))) (w :> e) =
            sb (.bex t φ) e := sb_subst _ (fun i => termIs_bvar' rfl)
        rw [← e1]
        exact hc (w :> e) L _ _ he'
          (hl (w :> e) L h1 he' (by rw [valb_bShift, valb_bvar]; exact hw))
          (h₁ B W L (w :> e) h1 hB hW he' hb))⟩

/-! ### Small universal quantifiers -/

/-- `∀ x < #0, φ`, with the bound a variable. -/
def ballVar {n : ℕ} (φ : SmallD0 (n + 1)) : SmallD0 (n + 1) :=
  .ballSmall #0 (φ.subst ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma eval_ballVar {n : ℕ} (φ : SmallD0 (n + 1)) (k : V) (e : Fin n → V) :
    V ⊧/(k :> e) (ballVar φ).toForm ↔ ∀ x < k, V ⊧/(x :> e) φ.toForm := by
  rw [ballVar, SmallD0.eval_ballSmall, valb_bvar]
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [SmallD0.eval_subst, sub_keep0]

lemma def_le_box (T : V) {f g : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (hg : 𝚺ᴬ₁-Function₁ g) :
    𝚺ᴬ₁-Predicate (fun x : V => x ≤ T → BoxCoreV true (f x) (g x)) := by definability

lemma def_cost_lin (Q : V) : 𝚺ᴬ₁-Function₁ (fun k : V => Q * (k + 1)) := by definability

/-- A statement about `k` that holds at `0` and passes from `j` to `j + 1` below `T`, at a cost
of `Q` a step, holds up to `T`. -/
lemma ball_loop {n : ℕ} (A : SmallD0 (n + 1)) (e : Fin n → V) (T Q q0 : V)
    (h0 : BoxCoreV true q0 (sb A ((0 : V) :> e))) (hq : q0 ≤ Q)
    (hstep : ∀ j < T, ∀ a, BoxCoreV true a (sb A (j :> e)) →
      BoxCoreV true (a + Q) (sb A ((j + 1) :> e))) :
    ∀ k ≤ T, BoxCoreV true (Q * (k + 1)) (sb A (k :> e)) := by
  intro k
  induction k using ISigma1.sigma1_order_induction with
  | hP =>
    exact def_le_box T (def_cost_lin Q) (def_sb A (def_vcons def_id (fun i => def_const (e i))))
  | ind k ih =>
    intro hk
    rcases zero_or_succ k with rfl | ⟨j, rfl⟩
    · exact boxCoreV_mono (by simpa using hq) h0
    · have hj : j < T := lt_of_lt_of_le (lt_add_one j) hk
      exact boxCoreV_mono (le_of_eq (by ring))
        (hstep j hj _ (ih j (lt_add_one j) (le_of_lt hj)))

lemma loop_cost (q0 cc a x y : V) : cc + (a + x + y) ≤ a + (q0 + (cc + (x + y))) := by
  calc cc + (a + x + y) = a + (cc + (x + y)) := by ring
    _ ≤ a + (q0 + (cc + (x + y))) := add_le_add (le_refl _) le_add_self

theorem compiles_ball {n : ℕ} (t : ArithTerm n) {φ : SmallD0 (n + 1)} (hφ : Compiles.{u} φ) :
    Compiles.{u} (.ballSmall t φ) := by
  obtain ⟨k₁, h₁⟩ := hφ
  obtain ⟨kt, ht⟩ := box_term t
  obtain ⟨ks, hs⟩ := box_succ_M
  obtain ⟨c0, hc0⟩ := d0_inst ((ballVar φ).subst ((tZero : ArithTerm n) :> fun i => #i))
    (fun V _ _ e => by
      rw [SmallD0.eval_subst, sub_zero, eval_ballVar]
      exact fun x hx => absurd hx (by simp))
  obtain ⟨c, hc⟩ := d0_rule3
    ((ballVar φ).subst ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
    (φ.subst ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
    (succEq.subst (![#0, #1] : Fin 2 → ArithTerm (n + 2)))
    ((ballVar φ).subst ((#1 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
    (fun V _ _ => forall_cons2 fun a b e p₁ p₂ p₃ => by
      rw [SmallD0.eval_subst, sub_keep0] at p₁ p₂
      rw [SmallD0.eval_subst, sub_pair] at p₃
      rw [eval_ballVar] at p₁
      rw [SmallD0.eval_subst, sub_keep1, eval_ballVar]
      have hab : a + 1 = b := by simpa [succEq] using p₃
      intro x hx
      rw [← hab] at hx
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hx) with hlt | rfl
      · exact p₁ x hlt
      · exact p₂)
  obtain ⟨cF, hcF⟩ := d0_rule2 (ballVar φ) (evalEq t)
    ((SmallD0.ballSmall t φ).subst (fun i => (#i.succ : ArithTerm (n + 1))))
    (fun V _ _ => forall_cons1 fun T e p₁ p₂ => by
      rw [eval_ballVar] at p₁
      rw [evalEq, SmallD0.eval_eq, valb_bShift, valb_bvar] at p₂
      rw [SmallD0.eval_subst, sub_tail, SmallD0.eval_ballSmall, p₂]
      exact p₁)
  exact ⟨_, fun {V} _ _ B W L e h1 hB hW he h =>
    box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 cF) (PL.succ h1))
        (PL.add h1
          (PL.mul h1
            (PL.add h1 (PL.mul h1 (PL.nat h1 c0) (PL.succ h1))
              (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.succ h1))
                (PL.add h1 (PL.rfl' L k₁) (PL.rfl' L ks))))
            PL.self)
          (PL.rfl' L kt)))
      (by
        obtain ⟨hTB, hall⟩ := h
        have hT1 : t.valb e + 1 ≤ L := le_trans (add_le_add hTB (le_refl _)) hB
        have hlen : ∀ j ≤ t.valb e, ‖j‖ ≤ L := fun j hj =>
          le_trans (length_le j) (le_trans hj (le_trans le_self_add hT1))
        have hlen1 : ∀ j < t.valb e, ‖j + 1‖ ≤ L := fun j hj =>
          le_trans (length_le _) (le_trans (lt_iff_succ_le.mp hj) (le_trans le_self_add hT1))
        have h0 : BoxCoreV true ((c0 : V) * (L + 1)) (sb (ballVar φ) ((0 : V) :> e)) := by
          have e0 : sb ((ballVar φ).subst ((tZero : ArithTerm n) :> fun i => #i)) e =
              sb (ballVar φ) ((0 : V) :> e) :=
            sb_subst _ (termIs_cons (TermIs.zero _) (fun i => TermIs.bvar e i))
          rw [← e0]; exact hc0 e L he
        have hloop := ball_loop (ballVar φ) e (t.valb e)
          ((c0 : V) * (L + 1) + ((c : V) * (L + 1) + ((k₁ : V) * L ^ k₁ + (ks : V) * L ^ ks)))
          ((c0 : V) * (L + 1)) h0 le_self_add (fun j hj a ha => by
            have hE := len_vcons (hlen j (le_of_lt hj)) (len_vcons (hlen1 j hj) he)
            have e1 : sb ((ballVar φ).subst ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
                (j :> (j + 1) :> e) = sb (ballVar φ) (j :> e) :=
              sb_subst _ (termIs_cons (termIs_bvar' rfl) (fun i => termIs_bvar' rfl))
            have e2 : sb (φ.subst ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
                (j :> (j + 1) :> e) = sb φ (j :> e) :=
              sb_subst _ (termIs_cons (termIs_bvar' rfl) (fun i => termIs_bvar' rfl))
            have e3 : sb (succEq.subst (![#0, #1] : Fin 2 → ArithTerm (n + 2)))
                (j :> (j + 1) :> e) = sb succEq ![j, j + 1] :=
              sb_subst _ (termIs_cons (termIs_bvar' rfl) (termIs_cons (termIs_bvar' rfl)
                termIs_nil))
            have e4 : sb ((ballVar φ).subst ((#1 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
                (j :> (j + 1) :> e) = sb (ballVar φ) ((j + 1) :> e) :=
              sb_subst _ (termIs_cons (termIs_bvar' rfl) (fun i => termIs_bvar' rfl))
            have hr := hc (j :> (j + 1) :> e) L a ((k₁ : V) * L ^ k₁) ((ks : V) * L ^ ks) hE
              (by rw [e1]; exact ha)
              (by rw [e2]; exact h₁ B W L (j :> e) h1 hB hW
                    (len_vcons (hlen j (le_of_lt hj)) he) (hall j hj))
              (by rw [e3]; exact hs j L h1 (hlen j (le_of_lt hj)))
            rw [e4] at hr
            exact boxCoreV_mono (loop_cost _ _ _ _ _) hr) (t.valb e) (le_refl _)
        have e5 : sb ((SmallD0.ballSmall t φ).subst (fun i => (#i.succ : ArithTerm (n + 1))))
            (t.valb e :> e) = sb (.ballSmall t φ) e := sb_subst _ (fun i => termIs_bvar' rfl)
        have hr := hcF (t.valb e :> e) L _ _ (len_vcons (hlen _ (le_refl _)) he) hloop
          (ht e L h1 he)
        rw [e5] at hr
        exact boxCoreV_mono (add_le_add (le_refl _) (add_le_add
          (mul_le_mul (le_refl _) hT1 (by simp) (by simp)) (le_refl _))) hr)⟩

/-! ### All formulas without nested small universal quantifiers -/

theorem compiles_of_noNestedBall {n : ℕ} (φ : SmallD0 n) :
    φ.noNestedBall = true → Compiles.{u} φ := by
  induction φ with
  | verum => exact fun _ => compiles_verum
  | falsum => exact fun _ => compiles_falsum
  | eq t s => exact fun _ => compiles_eq t s
  | neq t s => exact fun _ => compiles_neq t s
  | lt t s => exact fun _ => compiles_lt t s
  | nlt t s => exact fun _ => compiles_nlt t s
  | and φ ψ ihφ ihψ =>
    intro h
    have h' := Bool.and_eq_true_iff.mp h
    exact compiles_and (ihφ h'.1) (ihψ h'.2)
  | or φ ψ ihφ ihψ =>
    intro h
    have h' := Bool.and_eq_true_iff.mp h
    exact compiles_or (ihφ h'.1) (ihψ h'.2)
  | bex t φ ih => exact fun h => compiles_bex t (ih h)
  | ballSmall t φ ih =>
    exact fun h => compiles_ball t (ih (SmallD0.noNestedBall_of_noBall φ h))

end SOA.Logic.ArithPA
