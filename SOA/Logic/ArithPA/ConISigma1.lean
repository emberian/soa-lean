import SOA.Logic.ArithPA.InternalDAG

set_option autoImplicit false

/-!
# Consistency of `𝗜𝚺₁` Inside `𝗣𝗔` via Stratified DAG Satisfaction

Proves that every model `V` of `𝗣𝗔` satisfies `¬ BoxCoreV true k (sentCode ⊥ : V)` for all `k : V`,
and lifts this via Gödel completeness to `𝗣𝗔 ⊢ ∀¹ conISigma1Body` where
`Semiformula.subst conISigma1Body ![bnum k] = ∼ boxISigma1 k ⊥`.

The proof works directly on the Gödel-`β`-packed DAG structure (`ValidDAGVAt true`) using
Foundation's hereditary finite sets (`HFS.Seq`, `HFS.Vec`) and stratified partial satisfaction
predicates `Delta0Sat`, `SigSat k`, `PiSat k` (`k ≤ 10`), avoiding any translation through
external formula codings.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Bounding.HierarchySymbol (Definable)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Helpers

variable {V : Type*} [ORingStructure V]

/-- Successor induction in `𝗣𝗔` at any fixed level `Γᴬ_[s]` of the arithmetical hierarchy. -/
private lemma pa_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (Γ : SigmaPiDelta) (s : ℕ) {P : V → Prop}
    (hP : Γᴬ_[s].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction_sigma Γ s hP zero succ

/-- Strong (order) induction in `𝗣𝗔` at any fixed level `Γᴬ_[s]` of the arithmetical hierarchy. -/
private lemma pa_order_induction [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (Γ : SigmaPiDelta) (s : ℕ) {P : V → Prop}
    (hP : Γᴬ_[s].DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction_sigma Γ s hP ind

/-! #### Definability Instances for Flat Gödel-`β` Field Accessors -/

@[definability, simp]
private instance dagT_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₄ (dagT : V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₄ (dagT : V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

@[definability, simp]
private instance dagF_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₅ (dagF : V → V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₅ (dagF : V → V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

@[definability, simp]
private instance dagR_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₅ (dagR : V → V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₅ (dagR : V → V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

@[definability, simp]
private instance dagS_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₅ (dagS : V → V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₅ (dagS : V → V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

@[definability, simp]
private instance dagP_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₅ (dagP : V → V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₅ (dagP : V → V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

@[definability, simp]
private instance dagH_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₄ (dagH : V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₄ (dagH : V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

@[definability, simp]
private instance dagDH_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₄ (dagDH : V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₄ (dagDH : V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

@[definability, simp]
private instance dagP32_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableFunction₄ (dagP32 : V → V → V → V → V) :=
  (show 𝚺ᴬ₁.DefinableFunction₄ (dagP32 : V → V → V → V → V) from
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := beta)
      (by definability) (by definability) (by definability)).of_sigmaOne

private lemma znth_seqCons_of_lt [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {s x i : V} (hs : Seq s) (hi : i < lh s) :
    znth (s ⁀' x) i = znth s i := by
  have hmem : ⟪i, znth s i⟫ ∈ s ⁀' x := Seq.subset_seqCons s x (hs.znth hi)
  exact (hs.seqCons x).znth_eq_of_mem hmem

private lemma znth_seqCons_lh [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {s x : V} (hs : Seq s) :
    znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (lh_mem_seqCons s x)

private lemma le_of_add_one_le [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {a b : V} (h : a + 1 ≤ b + 1) : a ≤ b :=
  lt_succ_iff_le.mp (lt_of_lt_of_le (lt_add_one a) h)

private lemma sub_one_add_one [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {a : V} (ha : 0 < a) : (a - 1) + 1 = a := by
  have h : 1 + (a - 1) = a := add_tsub_self_of_le (by simpa using lt_iff_succ_le.mp ha)
  calc (a - 1) + 1 = 1 + (a - 1) := by ring
    _ = a := h

/-- Base-32 digit and quotient uniqueness in `𝗣𝗔⁻`. -/
private lemma mod32_unique [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {a b q₁ q₂ : V} (ha : a < 32) (hb : b < 32)
    (heq : a + 32 * q₁ = b + 32 * q₂) : a = b ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · have hstep : q₁ + 1 ≤ q₂ := lt_iff_succ_le.mp hlt
      have hlt' : a + 32 * q₁ < b + 32 * q₂ := calc
        a + 32 * q₁ < 32 + 32 * q₁ := by simpa [add_comm] using ha
        _ = 32 * (q₁ + 1) := by ring
        _ ≤ 32 * q₂ := mul_le_mul_left hstep
        _ ≤ b + 32 * q₂ := le_add_self
      exact (_root_.lt_irrefl _ (heq ▸ hlt')).elim
    · rfl
    · have hstep : q₂ + 1 ≤ q₁ := lt_iff_succ_le.mp hgt
      have hlt' : b + 32 * q₂ < a + 32 * q₁ := calc
        b + 32 * q₂ < 32 + 32 * q₂ := by simpa [add_comm] using hb
        _ = 32 * (q₂ + 1) := by ring
        _ ≤ 32 * q₁ := mul_le_mul_left hstep
        _ ≤ a + 32 * q₁ := le_add_self
      exact (_root_.lt_irrefl _ (heq.symm ▸ hlt')).elim
  subst hq
  exact ⟨add_right_cancel heq, rfl⟩

private lemma isMaxV_le_left [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {m x y : V} (h : IsMaxV m x y) : x ≤ m := by
  rcases h with ⟨_, rfl⟩ | ⟨hlt, rfl⟩
  · exact le_refl m
  · exact le_of_lt hlt

private lemma isMaxV_le_right [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {m x y : V} (h : IsMaxV m x y) : y ≤ m := by
  rcases h with ⟨hle, rfl⟩ | ⟨_, rfl⟩
  · exact hle
  · exact le_refl m

private lemma isMaxV_le_of_le {m x y z : V} (h : IsMaxV m x y) (hx : x ≤ z) (hy : y ≤ z) :
    m ≤ z := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption

private lemma isMaxV_eq_zero_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {m x y : V} (h : IsMaxV m x y) :
    m = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · rintro rfl
    exact ⟨nonpos_iff_eq_zero.mp (isMaxV_le_left h), nonpos_iff_eq_zero.mp (isMaxV_le_right h)⟩
  · rintro ⟨rfl, rfl⟩
    rcases h with ⟨_, rfl⟩ | ⟨hlt, _⟩
    · rfl
    · exact (_root_.lt_irrefl (0 : V) hlt).elim

private lemma isMinV_le_left [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {m x y : V} (h : IsMinV m x y) : m ≤ x := by
  rcases h with ⟨_, rfl⟩ | ⟨hlt, rfl⟩
  · exact le_refl m
  · exact le_of_lt hlt

private lemma isMinV_le_right [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {m x y : V} (h : IsMinV m x y) : m ≤ y := by
  rcases h with ⟨hle, rfl⟩ | ⟨_, rfl⟩
  · exact hle
  · exact le_refl m

private lemma isMinV_eq_one [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {x y : V} (h : IsMinV (1 : V) x y) (hx : x ≤ 1)
    (hy : y ≤ 1) : x = 1 ∧ y = 1 :=
  ⟨le_antisymm hx (isMinV_le_left h), le_antisymm hy (isMinV_le_right h)⟩

end Helpers

/-! ### 1. Unconditional `𝚺ᴬ₁` Term Evaluation (`termValV`) -/

section TermEval

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Single-node evaluation relation for term node `i` against prefix table `tbl`.
Includes a total `0`-fallback for out-of-range tags so `termValV` is unconditionally total and `𝚺ᴬ₁`. -/
private def TermValStep (c d e fv tbl i v : V) : Prop :=
  (dagT c d i 0 = 0 ∧ v = 0) ∨
  (dagT c d i 0 = 1 ∧ v = 1) ∨
  (dagT c d i 0 = 2 ∧ v = e.[dagT c d i 1]) ∨
  (dagT c d i 0 = 3 ∧ v = fv.[dagT c d i 1]) ∨
  (dagT c d i 0 = 4 ∧ dagT c d i 1 < i ∧ dagT c d i 2 < i ∧
    v = znth tbl (dagT c d i 1) + znth tbl (dagT c d i 2)) ∨
  (dagT c d i 0 = 5 ∧ dagT c d i 1 < i ∧ dagT c d i 2 < i ∧
    v = znth tbl (dagT c d i 1) * znth tbl (dagT c d i 2)) ∨
  (dagT c d i 0 ≠ 0 ∧ dagT c d i 0 ≠ 1 ∧ dagT c d i 0 ≠ 2 ∧ dagT c d i 0 ≠ 3 ∧
    (dagT c d i 0 ≠ 4 ∨ i ≤ dagT c d i 1 ∨ i ≤ dagT c d i 2) ∧
    (dagT c d i 0 ≠ 5 ∨ i ≤ dagT c d i 1 ∨ i ≤ dagT c d i 2) ∧ v = 0)

private def TermValPrefix (c d e fv m tbl : V) : Prop :=
  Seq tbl ∧ lh tbl = m ∧ ∀ i < m, TermValStep c d e fv tbl i (znth tbl i)

private lemma termValStep_fallback_definable (Γ : SigmaPiDelta) (s : ℕ) (c d : V) :
    Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      dagT c d (w 3) 0 ≠ 0 ∧ dagT c d (w 3) 0 ≠ 1 ∧ dagT c d (w 3) 0 ≠ 2 ∧ dagT c d (w 3) 0 ≠ 3 ∧
      (dagT c d (w 3) 0 ≠ 4 ∨ w 3 ≤ dagT c d (w 3) 1 ∨ w 3 ≤ dagT c d (w 3) 2) ∧
      (dagT c d (w 3) 0 ≠ 5 ∨ w 3 ≤ dagT c d (w 3) 1 ∨ w 3 ≤ dagT c d (w 3) 2) ∧ w 4 = 0) := by
  have h1 : Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      dagT c d (w 3) 0 ≠ 0 ∧ dagT c d (w 3) 0 ≠ 1 ∧ dagT c d (w 3) 0 ≠ 2 ∧ dagT c d (w 3) 0 ≠ 3) := by
    definability
  have h2 : Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      dagT c d (w 3) 0 ≠ 4 ∨ w 3 ≤ dagT c d (w 3) 1 ∨ w 3 ≤ dagT c d (w 3) 2) := by
    definability
  have h3 : Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      dagT c d (w 3) 0 ≠ 5 ∨ w 3 ≤ dagT c d (w 3) 1 ∨ w 3 ≤ dagT c d (w 3) 2) := by
    definability
  have h4 : Γᴬ_[s + 1].Definable (fun w : Fin 5 → V => w 4 = 0) := by definability
  have h01 : Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      (dagT c d (w 3) 0 ≠ 0 ∧ dagT c d (w 3) 0 ≠ 1 ∧ dagT c d (w 3) 0 ≠ 2 ∧ dagT c d (w 3) 0 ≠ 3) ∧
      (dagT c d (w 3) 0 ≠ 4 ∨ w 3 ≤ dagT c d (w 3) 1 ∨ w 3 ≤ dagT c d (w 3) 2) ∧
      (dagT c d (w 3) 0 ≠ 5 ∨ w 3 ≤ dagT c d (w 3) 1 ∨ w 3 ≤ dagT c d (w 3) 2) ∧
      w 4 = 0) :=
    Definable.and h1 (Definable.and h2 (Definable.and h3 h4))
  exact h01.of_iff fun _ => by simp only [and_assoc]

private lemma termValStep_definable (Γ : SigmaPiDelta) (s : ℕ) (c d : V) :
    Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      TermValStep c d (w 0) (w 1) (w 2) (w 3) (w 4)) := by
  have hfb := termValStep_fallback_definable Γ s c d
  unfold TermValStep
  apply Definable.or (by definability)
  apply Definable.or (by definability)
  apply Definable.or (by definability)
  apply Definable.or (by definability)
  apply Definable.or (by definability)
  apply Definable.or (by definability)
  exact hfb

private lemma termValStep_definable_efv (Γ : SigmaPiDelta) (s : ℕ) (c d e fv : V) :
    Γᴬ_[s + 1].DefinableRel₃ (fun tbl i v : V => TermValStep c d e fv tbl i v) := by
  have hS := termValStep_definable Γ s c d
  refine Definable.substitution (f := ![
    fun _ => e, fun _ => fv, fun w => w 0, fun w => w 1, fun w => w 2]) hS ?_
  intro k; fin_cases k <;> definability

private lemma termValPrefix_definable (Γ : SigmaPiDelta) (s : ℕ) (c d : V) :
    Γᴬ_[s + 1].Definable (fun w : Fin 4 → V =>
      TermValPrefix c d (w 0) (w 1) (w 2) (w 3)) := by
  have hS : Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      TermValStep c d (w 0) (w 1) (w 2) (w 3) (w 4)) := termValStep_definable Γ s c d
  have hSub : Γᴬ_[s + 1].Definable (fun w : Fin 5 → V =>
      TermValStep c d (w 1) (w 2) (w 4) (w 0) (znth (w 4) (w 0))) := by
    refine Definable.substitution (f := ![
      fun w => w 1, fun w => w 2, fun w => w 4, fun w => w 0, fun w => znth (w 4) (w 0)]) hS ?_
    intro k; fin_cases k <;> definability
  unfold TermValPrefix
  apply Definable.and (by definability)
  apply Definable.and (by definability)
  exact Definable.arithmetic_ball_lt (by definability) hSub

private lemma termValStep_unique {c d e fv tbl i v₁ v₂ : V}
    (h₁ : TermValStep c d e fv tbl i v₁) (h₂ : TermValStep c d e fv tbl i v₂) :
    v₁ = v₂ := by
  have hfall : ∀ {v : V}, TermValStep c d e fv tbl i v →
      dagT c d i 0 ≠ 0 → dagT c d i 0 ≠ 1 → dagT c d i 0 ≠ 2 → dagT c d i 0 ≠ 3 →
      (dagT c d i 0 ≠ 4 ∨ i ≤ dagT c d i 1 ∨ i ≤ dagT c d i 2) →
      (dagT c d i 0 ≠ 5 ∨ i ≤ dagT c d i 1 ∨ i ≤ dagT c d i 2) → v = 0 := by
    intro v hv hn0 hn1 hn2 hn3 hn4 hn5
    rcases hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, h1, h2, _⟩ | ⟨h, h1, h2, _⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact (hn0 h).elim
    · exact (hn1 h).elim
    · exact (hn2 h).elim
    · exact (hn3 h).elim
    · rcases hn4 with hn | hn | hn
      · exact (hn h).elim
      · exact (not_lt_of_ge hn h1).elim
      · exact (not_lt_of_ge hn h2).elim
    · rcases hn5 with hn | hn | hn
      · exact (hn h).elim
      · exact (not_lt_of_ge hn h1).elim
      · exact (not_lt_of_ge hn h2).elim
    · rfl
  rcases h₁ with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ |
      ⟨ht, h1, h2, rfl⟩ | ⟨ht, h1, h2, rfl⟩ | ⟨hn0, hn1, hn2, hn3, hn4, hn5, rfl⟩
  · rcases h₂ with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hn, _⟩
    · rfl
    all_goals first | exact (hn ht).elim | (rw [ht] at h; norm_num at h)
  · rcases h₂ with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hn, _⟩
    · rw [ht] at h; norm_num at h
    · rfl
    all_goals first | exact (hn ht).elim | (rw [ht] at h; norm_num at h)
  · rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hn, _⟩
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rfl
    all_goals first | exact (hn ht).elim | (rw [ht] at h; norm_num at h)
  · rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hn, _⟩
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rfl
    all_goals first | exact (hn ht).elim | (rw [ht] at h; norm_num at h)
  · rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨h, _⟩ |
        ⟨_, _, _, _, hn4, _, _⟩
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rfl
    · rw [ht] at h; norm_num at h
    · rcases hn4 with hn | hn | hn
      · exact (hn ht).elim
      · exact (not_lt_of_ge hn h1).elim
      · exact (not_lt_of_ge hn h2).elim
  · rcases h₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, _, hn5, _⟩
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rw [ht] at h; norm_num at h
    · rfl
    · rcases hn5 with hn | hn | hn
      · exact (hn ht).elim
      · exact (not_lt_of_ge hn h1).elim
      · exact (not_lt_of_ge hn h2).elim
  · exact (hfall h₂ hn0 hn1 hn2 hn3 hn4 hn5).symm

private lemma termValStep_exists (c d e fv tbl i : V) :
    ∃ v, TermValStep c d e fv tbl i v := by
  set tag := dagT c d i 0
  set a1 := dagT c d i 1
  set a2 := dagT c d i 2
  by_cases h0 : tag = 0
  · exact ⟨0, Or.inl ⟨h0, rfl⟩⟩
  by_cases h1 : tag = 1
  · exact ⟨1, Or.inr (Or.inl ⟨h1, rfl⟩)⟩
  by_cases h2 : tag = 2
  · exact ⟨e.[a1], Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
  by_cases h3 : tag = 3
  · exact ⟨fv.[a1], Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
  by_cases h4 : tag = 4 ∧ a1 < i ∧ a2 < i
  · exact ⟨znth tbl a1 + znth tbl a2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2.1, h4.2.2, rfl⟩))))⟩
  by_cases h5 : tag = 5 ∧ a1 < i ∧ a2 < i
  · exact ⟨znth tbl a1 * znth tbl a2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1, h5.2.1, h5.2.2, rfl⟩)))))⟩
  refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, ?_, ?_, rfl⟩)))))⟩
  · by_cases ht : tag = 4
    · by_cases ha1 : a1 < i
      · exact Or.inr (Or.inr (not_lt.mp fun ha2 => h4 ⟨ht, ha1, ha2⟩))
      · exact Or.inr (Or.inl (not_lt.mp ha1))
    · exact Or.inl ht
  · by_cases ht : tag = 5
    · by_cases ha1 : a1 < i
      · exact Or.inr (Or.inr (not_lt.mp fun ha2 => h5 ⟨ht, ha1, ha2⟩))
      · exact Or.inr (Or.inl (not_lt.mp ha1))
    · exact Or.inl ht

private lemma termValStep_congr_tbl {c d e fv tbl₁ tbl₂ i v : V}
    (hagree : ∀ j < i, znth tbl₁ j = znth tbl₂ j) :
    TermValStep c d e fv tbl₁ i v → TermValStep c d e fv tbl₂ i v := by
  unfold TermValStep
  rintro (h | h | h | h | ⟨ht, h1, h2, rfl⟩ | ⟨ht, h1, h2, rfl⟩ | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, h1, h2, by rw [hagree _ h1, hagree _ h2]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, h1, h2, by rw [hagree _ h1, hagree _ h2]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

private lemma termValPrefix_exists (c d e fv m : V) :
    ∃ tbl, TermValPrefix c d e fv m tbl := by
  have : 𝚺ᴬ₁.DefinableRel₃ (TermValStep c d e fv : V → V → V → Prop) :=
    termValStep_definable_efv 𝚺 0 c d e fv
  refine pa_succ_induction 𝚺 1 (P := fun m => ∃ tbl, TermValPrefix c d e fv m tbl) ?_ ?_ ?_ m
  · unfold TermValPrefix; definability
  · exact ⟨∅, seq_empty, lh_empty, fun i hi => by simp at hi⟩
  · intro m ih
    rcases ih with ⟨tbl, hseq, hlh, hstep⟩
    rcases termValStep_exists c d e fv tbl m with ⟨v, hv⟩
    refine ⟨tbl ⁀' v, hseq.seqCons v, by rw [hseq.lh_seqCons, hlh], ?_⟩
    intro i hi
    have hcongr : ∀ j < m, znth (tbl ⁀' v) j = znth tbl j := fun j hj =>
      znth_seqCons_of_lt hseq (hlh.symm ▸ hj)
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
    · rw [hcongr i hlt]
      exact termValStep_congr_tbl (fun j hj => (hcongr j (lt_trans hj hlt)).symm) (hstep i hlt)
    · rw [← hlh, znth_seqCons_lh hseq, hlh]
      exact termValStep_congr_tbl (fun j hj => (hcongr j hj).symm) hv

private lemma termValPrefix_znth_eq {c d e fv m₁ m₂ tbl₁ tbl₂ : V}
    (h₁ : TermValPrefix c d e fv m₁ tbl₁) (h₂ : TermValPrefix c d e fv m₂ tbl₂) :
    ∀ i, i < m₁ → i < m₂ → znth tbl₁ i = znth tbl₂ i := by
  refine pa_order_induction 𝚷 1 (P := fun i => i < m₁ → i < m₂ → znth tbl₁ i = znth tbl₂ i)
    (by definability) ?_
  intro i ih hi₁ hi₂
  have hs₁ := h₁.2.2 i hi₁
  have hs₂ := h₂.2.2 i hi₂
  have hs₁' := termValStep_congr_tbl
    (fun j hj => ih j hj (lt_trans hj hi₁) (lt_trans hj hi₂)) hs₁
  exact termValStep_unique hs₁' hs₂

private def TermValRel (c d e fv i v : V) : Prop :=
  ∃ tbl, TermValPrefix c d e fv (i + 1) tbl ∧ znth tbl i = v

private lemma termValRel_existsUnique (c d e fv i : V) :
    ∃! v, TermValRel c d e fv i v := by
  rcases termValPrefix_exists c d e fv (i + 1) with ⟨tbl, htbl⟩
  refine ⟨znth tbl i, ⟨tbl, htbl, rfl⟩, ?_⟩
  rintro v ⟨tbl', htbl', rfl⟩
  exact termValPrefix_znth_eq htbl' htbl i (lt_add_one i) (lt_add_one i)

/-- Unconditional `𝚺ᴬ₁`-definable term evaluator on the flat Gödel-`β` term DAG. -/
noncomputable def termValV (c d e fv i : V) : V :=
  Classical.choose! (termValRel_existsUnique c d e fv i)

private lemma termValV_spec (c d e fv i : V) :
    TermValRel c d e fv i (termValV c d e fv i) :=
  Classical.choose!_spec (termValRel_existsUnique c d e fv i)

private lemma termValV_eq_iff (c d e fv i v : V) :
    v = termValV c d e fv i ↔ TermValRel c d e fv i v := by
  constructor
  · rintro rfl; exact termValV_spec c d e fv i
  · intro h; exact (termValRel_existsUnique c d e fv i).unique h (termValV_spec c d e fv i)

private lemma termValV_eq_znth {c d e fv m tbl i : V}
    (htbl : TermValPrefix c d e fv m tbl) (hi : i < m) :
    termValV c d e fv i = znth tbl i := by
  rcases termValV_spec c d e fv i with ⟨tbl', htbl', hv⟩
  rw [← hv]
  exact termValPrefix_znth_eq htbl' htbl i (lt_add_one i) hi

private lemma termValV_definable (c d : V) :
    𝚺ᴬ₁-Function₃ (termValV c d : V → V → V → V) := by
  have hP := termValPrefix_definable 𝚺 0 c d
  have hBody : 𝚺ᴬ₁.Definable (fun w : Fin 5 → V =>
      TermValPrefix c d (w 2) (w 3) (w 4 + 1) (w 0) ∧ znth (w 0) (w 4) = w 1) := by
    apply Definable.and
    · refine Definable.substitution (f := ![
        fun w => w 2, fun w => w 3, fun w => w 4 + 1, fun w => w 0]) hP ?_
      intro k; fin_cases k <;> definability
    · definability
  have hrel : 𝚺ᴬ₁.Definable (fun w : Fin 4 → V => TermValRel c d (w 1) (w 2) (w 3) (w 0)) := by
    unfold TermValRel
    exact Definable.exs hBody
  exact hrel.of_iff fun w => termValV_eq_iff c d (w 1) (w 2) (w 3) (w 0)

private lemma termValV_definable' (Γ : SigmaPiDelta) (s : ℕ) (c d : V) :
    Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
  (termValV_definable c d).of_sigmaOne

private lemma termValV_step (c d e fv i : V) :
    ∃ tbl, TermValPrefix c d e fv (i + 1) tbl ∧
      TermValStep c d e fv tbl i (termValV c d e fv i) := by
  rcases termValV_spec c d e fv i with ⟨tbl, htbl, hv⟩
  exact ⟨tbl, htbl, hv ▸ htbl.2.2 i (lt_add_one i)⟩

private lemma termValV_zero {c d e fv i : V} (ht : dagT c d i 0 = 0) :
    termValV c d e fv i = 0 := by
  rcases termValV_step c d e fv i with ⟨_, _, hs⟩
  exact termValStep_unique hs (Or.inl ⟨ht, rfl⟩)

private lemma termValV_one {c d e fv i : V} (ht : dagT c d i 0 = 1) :
    termValV c d e fv i = 1 := by
  rcases termValV_step c d e fv i with ⟨_, _, hs⟩
  exact termValStep_unique hs (Or.inr (Or.inl ⟨ht, rfl⟩))

private lemma termValV_bvar {c d e fv i : V} (ht : dagT c d i 0 = 2) :
    termValV c d e fv i = e.[dagT c d i 1] := by
  rcases termValV_step c d e fv i with ⟨_, _, hs⟩
  exact termValStep_unique hs (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))

private lemma termValV_fvar {c d e fv i : V} (ht : dagT c d i 0 = 3) :
    termValV c d e fv i = fv.[dagT c d i 1] := by
  rcases termValV_step c d e fv i with ⟨_, _, hs⟩
  exact termValStep_unique hs (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))

private lemma termValV_add {c d e fv i : V} (ht : dagT c d i 0 = 4)
    (h1 : dagT c d i 1 < i) (h2 : dagT c d i 2 < i) :
    termValV c d e fv i = termValV c d e fv (dagT c d i 1) + termValV c d e fv (dagT c d i 2) := by
  rcases termValV_step c d e fv i with ⟨tbl, htbl, hs⟩
  have hv := termValStep_unique hs
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, h1, h2, rfl⟩)))))
  rw [hv, ← termValV_eq_znth htbl (lt_trans h1 (lt_add_one i)),
      ← termValV_eq_znth htbl (lt_trans h2 (lt_add_one i))]

private lemma termValV_mul {c d e fv i : V} (ht : dagT c d i 0 = 5)
    (h1 : dagT c d i 1 < i) (h2 : dagT c d i 2 < i) :
    termValV c d e fv i = termValV c d e fv (dagT c d i 1) * termValV c d e fv (dagT c d i 2) := by
  rcases termValV_step c d e fv i with ⟨tbl, htbl, hs⟩
  have hv := termValStep_unique hs
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, h1, h2, rfl⟩))))))
  rw [hv, ← termValV_eq_znth htbl (lt_trans h1 (lt_add_one i)),
      ← termValV_eq_znth htbl (lt_trans h2 (lt_add_one i))]

private lemma termRec_pos_le_one {c d nT : V}
    (hT : ∀ i < nT, TermRecOkV c d i) :
    ∀ i < nT, dagT c d i 4 ≤ 1 := by
  refine pa_order_induction 𝚷 1 (P := fun i => i < nT → dagT c d i 4 ≤ 1) (by definability) ?_
  intro i ih hi
  have hok := hT i hi
  unfold TermRecOkV at hok
  rcases hok with ⟨_, _, _, _, hp⟩ | ⟨_, _, _, ⟨_, hp⟩ | ⟨_, hp⟩⟩ | ⟨_, _, _, hp⟩ |
      ⟨_, h1, _, _, hmin⟩
  · rw [hp]
  · rw [hp]; simp
  · rw [hp]
  · rw [hp]
  · exact le_trans (isMinV_le_left hmin) (ih _ h1 (lt_trans h1 hi))

/-- Positive terms (`pos = 1`) are independent of `#0`. -/
private lemma termValV_pos_indep {c d nT : V}
    (hT : ∀ i < nT, TermRecOkV c d i) :
    ∀ i < nT, dagT c d i 4 = 1 →
      ∀ x y e fv, termValV c d (x ∷ e) fv i = termValV c d (y ∷ e) fv i := by
  have : 𝚺ᴬ₁-Function₃ (termValV c d : V → V → V → V) := termValV_definable c d
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  refine pa_order_induction 𝚷 2 (P := fun i =>
      i < nT → dagT c d i 4 = 1 →
        ∀ x y e fv, termValV c d (x ∷ e) fv i = termValV c d (y ∷ e) fv i) (by definability) ?_
  intro i ih hi hp x y e fv
  have hok := hT i hi
  unfold TermRecOkV at hok
  rcases hok with ⟨h0 | h1, _, _, _, _⟩ | ⟨ht2, _, _, ⟨_, hp0⟩ | ⟨hne, _⟩⟩ | ⟨ht3, _, _, _⟩ |
      ⟨h4 | h5, h1, h2, _, hmin⟩
  · rw [termValV_zero h0, termValV_zero h0]
  · rw [termValV_one h1, termValV_one h1]
  · rw [hp] at hp0; exact (_root_.one_ne_zero hp0).elim
  · rw [termValV_bvar ht2, termValV_bvar ht2]
    rcases zero_or_succ (dagT c d i 1) with hz | ⟨k, hk⟩
    · exact (hne hz).elim
    · rw [hk, nth_adjoin_succ, nth_adjoin_succ]
  · rw [termValV_fvar ht3, termValV_fvar ht3]
  · have hp12 := isMinV_eq_one (hp ▸ hmin)
      (termRec_pos_le_one hT _ (lt_trans h1 hi))
      (termRec_pos_le_one hT _ (lt_trans h2 hi))
    rw [termValV_add h4 h1 h2, termValV_add h4 h1 h2,
        ih _ h1 (lt_trans h1 hi) hp12.1 x y e fv,
        ih _ h2 (lt_trans h2 hi) hp12.2 x y e fv]
  · have hp12 := isMinV_eq_one (hp ▸ hmin)
      (termRec_pos_le_one hT _ (lt_trans h1 hi))
      (termRec_pos_le_one hT _ (lt_trans h2 hi))
    rw [termValV_mul h5 h1 h2, termValV_mul h5 h1 h2,
        ih _ h1 (lt_trans h1 hi) hp12.1 x y e fv,
        ih _ h2 (lt_trans h2 hi) hp12.2 x y e fv]

/-- Term evaluation depends only on bound variables `< minBv`. -/
private lemma termValV_env_congr {c d nT : V}
    (hT : ∀ i < nT, TermRecOkV c d i) :
    ∀ i < nT, ∀ e₁ e₂ fv, (∀ k < dagT c d i 3, e₁.[k] = e₂.[k]) →
      termValV c d e₁ fv i = termValV c d e₂ fv i := by
  have : 𝚺ᴬ₁-Function₃ (termValV c d : V → V → V → V) := termValV_definable c d
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  refine pa_order_induction 𝚷 2 (P := fun i =>
      i < nT → ∀ e₁ e₂ fv, (∀ k < dagT c d i 3, e₁.[k] = e₂.[k]) →
        termValV c d e₁ fv i = termValV c d e₂ fv i) (by definability) ?_
  intro i ih hi e₁ e₂ fv heq
  have hok := hT i hi
  unfold TermRecOkV at hok
  rcases hok with ⟨h0 | h1, _, _, _, _⟩ | ⟨ht2, _, hmb, _⟩ | ⟨ht3, _, _, _⟩ |
      ⟨h4 | h5, h1, h2, hmax, _⟩
  · rw [termValV_zero h0, termValV_zero h0]
  · rw [termValV_one h1, termValV_one h1]
  · rw [termValV_bvar ht2, termValV_bvar ht2]
    exact heq _ (by rw [hmb]; exact lt_add_one _)
  · rw [termValV_fvar ht3, termValV_fvar ht3]
  · rw [termValV_add h4 h1 h2, termValV_add h4 h1 h2,
        ih _ h1 (lt_trans h1 hi) e₁ e₂ fv fun k hk => heq k (lt_of_lt_of_le hk (isMaxV_le_left hmax)),
        ih _ h2 (lt_trans h2 hi) e₁ e₂ fv fun k hk => heq k (lt_of_lt_of_le hk (isMaxV_le_right hmax))]
  · rw [termValV_mul h5 h1 h2, termValV_mul h5 h1 h2,
        ih _ h1 (lt_trans h1 hi) e₁ e₂ fv fun k hk => heq k (lt_of_lt_of_le hk (isMaxV_le_left hmax)),
        ih _ h2 (lt_trans h2 hi) e₁ e₂ fv fun k hk => heq k (lt_of_lt_of_le hk (isMaxV_le_right hmax))]

end TermEval

/-! ### 2. Stratified DAG Satisfaction (`Delta0Sat`, `SigSat`, `PiSat`, `SatV`) -/

section StratifiedSat

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Atomic positive clause (`tags 0, 2, 3, 4, 5`; `tag = 1` is uninhabited) for `Δ₀` witness pairs `⟪j, e⟫`. -/
private def Delta0AtomOk (c d offF fv j e : V) : Prop :=
  dagF c d offF j 0 = 0 ∨
  (dagF c d offF j 0 = 2 ∧
    termValV c d e fv (dagF c d offF j 1) = termValV c d e fv (dagF c d offF j 2)) ∨
  (dagF c d offF j 0 = 3 ∧
    termValV c d e fv (dagF c d offF j 1) ≠ termValV c d e fv (dagF c d offF j 2)) ∨
  (dagF c d offF j 0 = 4 ∧
    termValV c d e fv (dagF c d offF j 1) < termValV c d e fv (dagF c d offF j 2)) ∨
  (dagF c d offF j 0 = 5 ∧
    ¬ termValV c d e fv (dagF c d offF j 1) < termValV c d e fv (dagF c d offF j 2))

/-- Boolean positive clause (`tags 6, 7`) for `Δ₀` witness pairs `⟪j, e⟫`. -/
private def Delta0BoolOk (c d offF W j e : V) : Prop :=
  (dagF c d offF j 0 = 6 ∧ ⟪dagF c d offF j 1, e⟫ ∈ W ∧ ⟪dagF c d offF j 2, e⟫ ∈ W) ∨
  (dagF c d offF j 0 = 7 ∧ (⟪dagF c d offF j 1, e⟫ ∈ W ∨ ⟪dagF c d offF j 2, e⟫ ∈ W))

/-- Bounded quantifier positive clause (`tags 8, 9`) for `Δ₀` witness pairs `⟪j, e⟫`. -/
private def Delta0QuantOk (c d offF fv W j e : V) : Prop :=
  (dagF c d offF j 0 = 8 ∧
    ∀ x < termValV c d (0 ∷ e) fv
      (dagF c d offF (dagF c d offF (dagF c d offF j 1) 1) 2),
      ⟪dagF c d offF (dagF c d offF j 1) 2, x ∷ e⟫ ∈ W) ∨
  (dagF c d offF j 0 = 9 ∧
    ∃ x < termValV c d (0 ∷ e) fv
      (dagF c d offF (dagF c d offF (dagF c d offF j 1) 1) 2),
      ⟪dagF c d offF (dagF c d offF j 1) 2, x ∷ e⟫ ∈ W)

/-- Local closure clause for a single pair `p = ⟪j, e⟫ ∈ W` in a `Δ₀` truth witness set `W`. -/
private def Delta0NodeOk (c d nF offF fv W p : V) : Prop :=
  π₁ p < nF ∧ dagF c d offF (π₁ p) 5 = 0 ∧ dagF c d offF (π₁ p) 6 = 0 ∧
  (Delta0AtomOk c d offF fv (π₁ p) (π₂ p) ∨
   Delta0BoolOk c d offF W (π₁ p) (π₂ p) ∨
   Delta0QuantOk c d offF fv W (π₁ p) (π₂ p))

private def Delta0Closed (c d nF offF fv W : V) : Prop :=
  ∀ p ∈ W, Delta0NodeOk c d nF offF fv W p

private def Delta0Sat (c d nF offF i e fv : V) : Prop :=
  ∃ W, ⟪i, e⟫ ∈ W ∧ Delta0Closed c d nF offF fv W

private lemma delta0AtomOk_definable (Γ : SigmaPiDelta) (s : ℕ) (c d offF : V) :
    Γᴬ_[s + 1].DefinableRel₃ (Delta0AtomOk c d offF : V → V → V → Prop) := by
  have : 𝚺ᴬ₁-Function₃ (termValV c d : V → V → V → V) := termValV_definable c d
  have (Γ' : SigmaPiDelta) (m : ℕ) : Γ'ᴬ_[m + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ' m c d
  unfold Delta0AtomOk
  refine Definable.or (by definability)
    (Definable.or (Definable.and (by definability) (by definability))
    (Definable.or (Definable.and (by definability) (by definability))
    (Definable.or (Definable.and (by definability) (by definability))
      (Definable.and (by definability) (by definability)))))

private lemma delta0BoolOk_definable (Γ : SigmaPiDelta) (s : ℕ) (c d offF : V) :
    Γᴬ_[s + 1].DefinableRel₃ (Delta0BoolOk c d offF : V → V → V → Prop) := by
  unfold Delta0BoolOk
  definability

private lemma delta0QuantOk_definable (Γ : SigmaPiDelta) (s : ℕ) (c d offF : V) :
    Γᴬ_[s + 1].DefinableRel₄ (Delta0QuantOk c d offF : V → V → V → V → Prop) := by
  have : 𝚺ᴬ₁-Function₃ (termValV c d : V → V → V → V) := termValV_definable c d
  have (Γ' : SigmaPiDelta) (m : ℕ) : Γ'ᴬ_[m + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ' m c d
  unfold Delta0QuantOk
  refine Definable.or
    (Definable.and (by definability) (Definable.arithmetic_ball_lt (by definability) (by definability)))
    (Definable.and (by definability) (Definable.arithmetic_bexs_lt (by definability) (by definability)))

private lemma delta0NodeOk_definable (Γ : SigmaPiDelta) (s : ℕ) (c d nF offF : V) :
    Γᴬ_[s + 1].DefinableRel₃ (Delta0NodeOk c d nF offF : V → V → V → Prop) := by
  have : Γᴬ_[s + 1].DefinableRel₃ (Delta0AtomOk c d offF : V → V → V → Prop) :=
    delta0AtomOk_definable Γ s c d offF
  have : Γᴬ_[s + 1].DefinableRel₃ (Delta0BoolOk c d offF : V → V → V → Prop) :=
    delta0BoolOk_definable Γ s c d offF
  have : Γᴬ_[s + 1].DefinableRel₄ (Delta0QuantOk c d offF : V → V → V → V → Prop) :=
    delta0QuantOk_definable Γ s c d offF
  unfold Delta0NodeOk
  definability

private lemma delta0Closed_definable (Γ : SigmaPiDelta) (s : ℕ) (c d nF offF : V) :
    Γᴬ_[s + 1].DefinableRel (Delta0Closed c d nF offF : V → V → Prop) := by
  have : Γᴬ_[s + 1].DefinableRel₃ (Delta0NodeOk c d nF offF : V → V → V → Prop) :=
    delta0NodeOk_definable Γ s c d nF offF
  unfold Delta0Closed
  definability

private lemma delta0Sat_definable (s : ℕ) (c d nF offF : V) :
    𝚺ᴬ_[s + 1].DefinableRel₃ (Delta0Sat c d nF offF : V → V → V → Prop) := by
  have : 𝚺ᴬ_[s + 1].DefinableRel (Delta0Closed c d nF offF : V → V → Prop) :=
    delta0Closed_definable 𝚺 s c d nF offF
  unfold Delta0Sat
  definability

private lemma delta0NodeOk_mono {c d nF offF fv W₁ W₂ p : V}
    (hsub : W₁ ⊆ W₂) (h : Delta0NodeOk c d nF offF fv W₁ p) :
    Delta0NodeOk c d nF offF fv W₂ p := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with ha | hb | hq
  · exact Or.inl ha
  · refine Or.inr (Or.inl ?_)
    rcases hb with ⟨ht6, ha1, ha2⟩ | ⟨ht7, ha1 | ha2⟩
    · exact Or.inl ⟨ht6, hsub ha1, hsub ha2⟩
    · exact Or.inr ⟨ht7, Or.inl (hsub ha1)⟩
    · exact Or.inr ⟨ht7, Or.inr (hsub ha2)⟩
  · refine Or.inr (Or.inr ?_)
    rcases hq with ⟨ht8, hall⟩ | ⟨ht9, x, hx, hmem⟩
    · exact Or.inl ⟨ht8, fun x hx => hsub (hall x hx)⟩
    · exact Or.inr ⟨ht9, x, hx, hsub hmem⟩

private lemma delta0Closed_union {c d nF offF fv W₁ W₂ : V}
    (h₁ : Delta0Closed c d nF offF fv W₁) (h₂ : Delta0Closed c d nF offF fv W₂) :
    Delta0Closed c d nF offF fv (W₁ ∪ W₂) := by
  intro p hp
  rcases mem_cup_iff.mp hp with hp₁ | hp₂
  · exact delta0NodeOk_mono (union_succ_union_left W₁ W₂) (h₁ p hp₁)
  · exact delta0NodeOk_mono (union_succ_union_right W₁ W₂) (h₂ p hp₂)

private lemma delta0Closed_sUnion {c d nF offF fv T : V}
    (hT : ∀ W ∈ T, Delta0Closed c d nF offF fv W) :
    Delta0Closed c d nF offF fv (⋃ʰᶠ T) := by
  intro p hp
  rcases mem_sUnion_iff.mp hp with ⟨W, hWT, hpW⟩
  have hsub : W ⊆ ⋃ʰᶠ T := fun q hq => mem_sUnion_iff.mpr ⟨W, hWT, hq⟩
  exact delta0NodeOk_mono hsub (hT W hWT p hpW)

private lemma delta0Closed_insert {c d nF offF fv W p : V}
    (hW : Delta0Closed c d nF offF fv W)
    (hp : Delta0NodeOk c d nF offF fv (insert p W) p) :
    Delta0Closed c d nF offF fv (insert p W) := by
  intro q hq
  rcases mem_bitInsert_iff.mp hq with rfl | hqW
  · exact hp
  · exact delta0NodeOk_mono (susbset_insert p W) (hW q hqW)

private lemma delta0Closed_singleton {c d nF offF fv p : V}
    (hp : Delta0NodeOk c d nF offF fv {p} p) :
    Delta0Closed c d nF offF fv {p} := by
  intro q hq
  rcases mem_singleton_iff.mp hq with rfl
  exact hp

private lemma formStruct_sr_zero_ball {c d nT nF offF i : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 8) (hsr : dagF c d offF i 5 = 0) :
    dagF c d offF i 1 < i ∧
    IsBallBodyV c d nT nF offF (dagF c d offF i 1) ∧
    dagF c d offF (dagF c d offF i 1) 2 < dagF c d offF i 1 := by
  have hok := hF i hi
  unfold FormStructOkV at hok
  rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ |
      ⟨_, ha1, _, _, ⟨hball, _, _⟩ | ⟨_, _, hsr'⟩⟩ | ⟨h, _⟩
  all_goals try (rw [ht] at h; norm_num at h)
  · have ha1_lt : dagF c d offF i 1 < nF := lt_trans ha1 hi
    have hok1 := hF (dagF c d offF i 1) ha1_lt
    have ht7 : dagF c d offF (dagF c d offF i 1) 0 = 7 := hball.1
    unfold FormStructOkV at hok1
    rcases hok1.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, _, hfb2, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht7] at h; norm_num at h)
    exact ⟨ha1, hball, hfb2⟩
  · rw [hsr] at hsr'
    exact (zero_ne_add_one _ hsr').elim

private lemma formStruct_sr_zero_bex {c d nT nF offF i : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 9) (hsr : dagF c d offF i 5 = 0) :
    dagF c d offF i 1 < i ∧
    IsBexBodyV c d nT nF offF (dagF c d offF i 1) ∧
    dagF c d offF (dagF c d offF i 1) 2 < dagF c d offF i 1 := by
  have hok := hF i hi
  unfold FormStructOkV at hok
  rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ |
      ⟨h, _⟩ | ⟨_, ha1, _, _, ⟨hbex, _, _⟩ | ⟨_, hmax, _⟩⟩
  all_goals try (rw [ht] at h; norm_num at h)
  · have ha1_lt : dagF c d offF i 1 < nF := lt_trans ha1 hi
    have hok1 := hF (dagF c d offF i 1) ha1_lt
    have ht6 : dagF c d offF (dagF c d offF i 1) 0 = 6 := hbex.1
    unfold FormStructOkV at hok1
    rcases hok1.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, _, hfb2, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht6] at h; norm_num at h)
    exact ⟨ha1, hbex, hfb2⟩
  · have h1le : (1 : V) ≤ dagF c d offF i 5 := isMaxV_le_left hmax
    rw [hsr] at h1le
    exact (not_lt_of_ge h1le one_pos).elim

private lemma delta0AtomOk_tag_lt {c d offF fv j e : V}
    (h : Delta0AtomOk c d offF fv j e) : dagF c d offF j 0 < 6 := by
  rcases h with ht | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [ht] <;> norm_num

private lemma delta0BoolOk_tag_bounds {c d offF W j e : V}
    (h : Delta0BoolOk c d offF W j e) : dagF c d offF j 0 = 6 ∨ dagF c d offF j 0 = 7 := by
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩
  · exact Or.inl ht
  · exact Or.inr ht

private lemma delta0QuantOk_tag_bounds {c d offF fv W j e : V}
    (h : Delta0QuantOk c d offF fv W j e) : dagF c d offF j 0 = 8 ∨ dagF c d offF j 0 = 9 := by
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩
  · exact Or.inl ht
  · exact Or.inr ht

private lemma delta0Sat_verum {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 0) :
    Delta0Sat c d nF offF i e fv := by
  refine ⟨{⟪i, e⟫}, by simp, delta0Closed_singleton ?_⟩
  unfold Delta0NodeOk Delta0AtomOk; simp only [pi₁_pair, pi₂_pair]
  exact ⟨hi, hsr, hpr, Or.inl (Or.inl ht)⟩

private lemma delta0Sat_falsum {c d nF offF i e fv : V}
    (ht : dagF c d offF i 0 = 1) :
    ¬ Delta0Sat c d nF offF i e fv := by
  rintro ⟨W, hm, hW⟩
  have hn := hW _ hm
  unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
  rcases hn.2.2.2 with ha | hb | hq
  · rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [ht] at h <;> norm_num at h
  · rcases delta0BoolOk_tag_bounds hb with h | h <;> rw [ht] at h <;> norm_num at h
  · rcases delta0QuantOk_tag_bounds hq with h | h <;> rw [ht] at h <;> norm_num at h

private lemma delta0Sat_eq {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 2) :
    Delta0Sat c d nF offF i e fv ↔
      termValV c d e fv (dagF c d offF i 1) = termValV c d e fv (dagF c d offF i 2) := by
  constructor
  · rintro ⟨W, hm, hW⟩
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · rcases ha with h | ⟨_, heq⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht] at h; norm_num at h)
      exact heq
    · rcases delta0BoolOk_tag_bounds hb with h | h <;> rw [ht] at h <;> norm_num at h
    · rcases delta0QuantOk_tag_bounds hq with h | h <;> rw [ht] at h <;> norm_num at h
  · intro heq
    refine ⟨{⟪i, e⟫}, by simp, delta0Closed_singleton ?_⟩
    unfold Delta0NodeOk Delta0AtomOk; simp only [pi₁_pair, pi₂_pair]
    exact ⟨hi, hsr, hpr, Or.inl (Or.inr (Or.inl ⟨ht, heq⟩))⟩

private lemma delta0Sat_neq {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 3) :
    Delta0Sat c d nF offF i e fv ↔
      termValV c d e fv (dagF c d offF i 1) ≠ termValV c d e fv (dagF c d offF i 2) := by
  constructor
  · rintro ⟨W, hm, hW⟩
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · rcases ha with h | ⟨h, _⟩ | ⟨_, hne⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht] at h; norm_num at h)
      exact hne
    · rcases delta0BoolOk_tag_bounds hb with h | h <;> rw [ht] at h <;> norm_num at h
    · rcases delta0QuantOk_tag_bounds hq with h | h <;> rw [ht] at h <;> norm_num at h
  · intro hne
    refine ⟨{⟪i, e⟫}, by simp, delta0Closed_singleton ?_⟩
    unfold Delta0NodeOk Delta0AtomOk; simp only [pi₁_pair, pi₂_pair]
    exact ⟨hi, hsr, hpr, Or.inl (Or.inr (Or.inr (Or.inl ⟨ht, hne⟩)))⟩

private lemma delta0Sat_lt {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 4) :
    Delta0Sat c d nF offF i e fv ↔
      termValV c d e fv (dagF c d offF i 1) < termValV c d e fv (dagF c d offF i 2) := by
  constructor
  · rintro ⟨W, hm, hW⟩
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨h, _⟩
      all_goals try (rw [ht] at h; norm_num at h)
      exact hlt
    · rcases delta0BoolOk_tag_bounds hb with h | h <;> rw [ht] at h <;> norm_num at h
    · rcases delta0QuantOk_tag_bounds hq with h | h <;> rw [ht] at h <;> norm_num at h
  · intro hlt
    refine ⟨{⟪i, e⟫}, by simp, delta0Closed_singleton ?_⟩
    unfold Delta0NodeOk Delta0AtomOk; simp only [pi₁_pair, pi₂_pair]
    exact ⟨hi, hsr, hpr, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hlt⟩))))⟩

private lemma delta0Sat_nlt {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 5) :
    Delta0Sat c d nF offF i e fv ↔
      ¬ termValV c d e fv (dagF c d offF i 1) < termValV c d e fv (dagF c d offF i 2) := by
  constructor
  · rintro ⟨W, hm, hW⟩
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · rcases ha with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hnlt⟩
      all_goals try (rw [ht] at h; norm_num at h)
      exact hnlt
    · rcases delta0BoolOk_tag_bounds hb with h | h <;> rw [ht] at h <;> norm_num at h
    · rcases delta0QuantOk_tag_bounds hq with h | h <;> rw [ht] at h <;> norm_num at h
  · intro hnlt
    refine ⟨{⟪i, e⟫}, by simp, delta0Closed_singleton ?_⟩
    unfold Delta0NodeOk Delta0AtomOk; simp only [pi₁_pair, pi₂_pair]
    exact ⟨hi, hsr, hpr, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hnlt⟩))))⟩

private lemma delta0Sat_and {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 6) :
    Delta0Sat c d nF offF i e fv ↔
      Delta0Sat c d nF offF (dagF c d offF i 1) e fv ∧
      Delta0Sat c d nF offF (dagF c d offF i 2) e fv := by
  constructor
  · rintro ⟨W, hm, hW⟩
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · have hlt := delta0AtomOk_tag_lt ha; rw [ht] at hlt; norm_num at hlt
    · rcases hb with ⟨_, h1, h2⟩ | ⟨h7, _⟩
      · exact ⟨⟨W, h1, hW⟩, ⟨W, h2, hW⟩⟩
      · rw [ht] at h7; norm_num at h7
    · rcases delta0QuantOk_tag_bounds hq with h | h <;> rw [ht] at h <;> norm_num at h
  · rintro ⟨⟨W1, hm1, hW1⟩, ⟨W2, hm2, hW2⟩⟩
    refine ⟨insert ⟪i, e⟫ (W1 ∪ W2), by simp,
      delta0Closed_insert (delta0Closed_union hW1 hW2) ?_⟩
    unfold Delta0NodeOk Delta0BoolOk; simp only [pi₁_pair, pi₂_pair]
    exact ⟨hi, hsr, hpr, Or.inr (Or.inl (Or.inl ⟨ht,
      mem_bitInsert_iff.mpr (Or.inr (mem_cup_iff.mpr (Or.inl hm1))),
      mem_bitInsert_iff.mpr (Or.inr (mem_cup_iff.mpr (Or.inr hm2)))⟩))⟩

private lemma delta0Sat_or {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 7) :
    Delta0Sat c d nF offF i e fv ↔
      Delta0Sat c d nF offF (dagF c d offF i 1) e fv ∨
      Delta0Sat c d nF offF (dagF c d offF i 2) e fv := by
  constructor
  · rintro ⟨W, hm, hW⟩
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · have hlt := delta0AtomOk_tag_lt ha; rw [ht] at hlt; norm_num at hlt
    · rcases hb with ⟨h6, _⟩ | ⟨_, h1 | h2⟩
      · rw [ht] at h6; norm_num at h6
      · exact Or.inl ⟨W, h1, hW⟩
      · exact Or.inr ⟨W, h2, hW⟩
    · rcases delta0QuantOk_tag_bounds hq with h | h <;> rw [ht] at h <;> norm_num at h
  · rintro (⟨W1, hm1, hW1⟩ | ⟨W2, hm2, hW2⟩)
    · refine ⟨insert ⟪i, e⟫ W1, by simp, delta0Closed_insert hW1 ?_⟩
      unfold Delta0NodeOk Delta0BoolOk; simp only [pi₁_pair, pi₂_pair]
      exact ⟨hi, hsr, hpr, Or.inr (Or.inl (Or.inr ⟨ht, Or.inl (mem_bitInsert_iff.mpr (Or.inr hm1))⟩))⟩
    · refine ⟨insert ⟪i, e⟫ W2, by simp, delta0Closed_insert hW2 ?_⟩
      unfold Delta0NodeOk Delta0BoolOk; simp only [pi₁_pair, pi₂_pair]
      exact ⟨hi, hsr, hpr, Or.inr (Or.inl (Or.inr ⟨ht, Or.inr (mem_bitInsert_iff.mpr (Or.inr hm2))⟩))⟩

private lemma delta0Sat_ball {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 8) :
    Delta0Sat c d nF offF i e fv ↔
      ∀ x < termValV c d (0 ∷ e) fv (dagF c d offF (dagF c d offF (dagF c d offF i 1) 1) 2),
        Delta0Sat c d nF offF (dagF c d offF (dagF c d offF i 1) 2) (x ∷ e) fv := by
  have : 𝚺ᴬ₁.DefinableRel (Delta0Closed c d nF offF : V → V → Prop) :=
    delta0Closed_definable 𝚺 0 c d nF offF
  constructor
  · rintro ⟨W, hm, hW⟩ x hx
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · have hlt := delta0AtomOk_tag_lt ha; rw [ht] at hlt; norm_num at hlt
    · rcases delta0BoolOk_tag_bounds hb with h | h <;> rw [ht] at h <;> norm_num at h
    · rcases hq with ⟨_, hall⟩ | ⟨h9, _⟩
      · exact ⟨W, hall x hx, hW⟩
      · rw [ht] at h9; norm_num at h9
  · intro hall
    set fb_a2 := dagF c d offF (dagF c d offF i 1) 2
    set bound := termValV c d (0 ∷ e) fv (dagF c d offF (dagF c d offF (dagF c d offF i 1) 1) 2)
    have hR : 𝚺ᴬ₁-Relation (fun x Wx : V =>
        ⟪fb_a2, x ∷ e⟫ ∈ Wx ∧ Delta0Closed c d nF offF fv Wx) := by
      definability
    obtain ⟨S, hSeq, hlh, hS⟩ := sigmaOne_skolem_seq hR (l := bound) hall
    set U := ⋃ʰᶠ (range S)
    have hU : Delta0Closed c d nF offF fv U := delta0Closed_sUnion fun Wx hWx => by
      rcases mem_range_iff.mp hWx with ⟨x, hx⟩
      exact (hS x Wx hx).2
    refine ⟨insert ⟪i, e⟫ U, by simp, delta0Closed_insert hU ?_⟩
    unfold Delta0NodeOk Delta0QuantOk; simp only [pi₁_pair, pi₂_pair]
    refine ⟨hi, hsr, hpr, Or.inr (Or.inr (Or.inl ⟨ht, fun x hx => ?_⟩))⟩
    have hmemS : ⟪x, znth S x⟫ ∈ S := hSeq.znth (hlh.symm ▸ hx)
    have hmemWx : ⟪fb_a2, x ∷ e⟫ ∈ znth S x := (hS x (znth S x) hmemS).1
    exact mem_bitInsert_iff.mpr (Or.inr (mem_sUnion_iff.mpr
      ⟨znth S x, mem_range_iff.mpr ⟨x, hmemS⟩, hmemWx⟩))

private lemma delta0Sat_bex {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0)
    (ht : dagF c d offF i 0 = 9) :
    Delta0Sat c d nF offF i e fv ↔
      ∃ x < termValV c d (0 ∷ e) fv (dagF c d offF (dagF c d offF (dagF c d offF i 1) 1) 2),
        Delta0Sat c d nF offF (dagF c d offF (dagF c d offF i 1) 2) (x ∷ e) fv := by
  constructor
  · rintro ⟨W, hm, hW⟩
    have hn := hW _ hm
    unfold Delta0NodeOk at hn; simp only [pi₁_pair, pi₂_pair] at hn
    rcases hn.2.2.2 with ha | hb | hq
    · have hlt := delta0AtomOk_tag_lt ha; rw [ht] at hlt; norm_num at hlt
    · rcases delta0BoolOk_tag_bounds hb with h | h <;> rw [ht] at h <;> norm_num at h
    · rcases hq with ⟨h8, _⟩ | ⟨_, x, hx, hmem⟩
      · rw [ht] at h8; norm_num at h8
      · exact ⟨x, hx, W, hmem, hW⟩
  · rintro ⟨x, hx, Wx, hmWx, hWx⟩
    refine ⟨insert ⟪i, e⟫ Wx, by simp, delta0Closed_insert hWx ?_⟩
    unfold Delta0NodeOk Delta0QuantOk; simp only [pi₁_pair, pi₂_pair]
    exact ⟨hi, hsr, hpr, Or.inr (Or.inr (Or.inr ⟨ht, x, hx, mem_bitInsert_iff.mpr (Or.inr hmWx)⟩))⟩

/-- De Morgan duality for `Delta0Sat` on `sr = 0 ∧ pr = 0` nodes. -/
private lemma delta0Sat_dual {c d nT nF offF : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j) :
    ∀ i < nF, dagF c d offF i 5 = 0 → dagF c d offF i 6 = 0 →
      ∀ e fv, Delta0Sat c d nF offF (dagF c d offF i 4) e fv ↔
        ¬ Delta0Sat c d nF offF i e fv := by
  have : 𝚫ᴬ_[2].DefinableRel₃ (Delta0Sat c d nF offF : V → V → V → Prop) :=
    (delta0Sat_definable 0 c d nF offF).of_lt (by decide)
  refine pa_order_induction 𝚷 2 (P := fun i =>
      i < nF → dagF c d offF i 5 = 0 → dagF c d offF i 6 = 0 →
        ∀ e fv, Delta0Sat c d nF offF (dagF c d offF i 4) e fv ↔
          ¬ Delta0Sat c d nF offF i e fv) (by definability) ?_
  intro i ih hi hsr hpr e fv
  have hnok := hN i hi
  unfold FormNegOkV at hnok
  rcases hnok with ⟨hneg_lt, _, _, hneg_sr, hneg_pr, hncase⟩
  have hneg_sr0 : dagF c d offF (dagF c d offF i 4) 5 = 0 := hneg_sr.trans hpr
  have hneg_pr0 : dagF c d offF (dagF c d offF i 4) 6 = 0 := hneg_pr.trans hsr
  rcases hncase with ⟨ht0, hnt1⟩ | ⟨ht1, hnt0⟩ |
      ⟨ht2, hnt3, hna1, hna2⟩ | ⟨ht3, hnt2, hna1, hna2⟩ |
      ⟨ht4, hnt5, hna1, hna2⟩ | ⟨ht5, hnt4, hna1, hna2⟩ |
      ⟨ht6, hnt7, ha1_lt, ha2_lt, hna1, hna2⟩ | ⟨ht7, hnt6, ha1_lt, ha2_lt, hna1, hna2⟩ |
      ⟨ht8, hnt9, ha1_lt, hna1⟩ | ⟨ht9, hnt8, ha1_lt, hna1⟩
  · simp [delta0Sat_verum hi hsr hpr ht0, delta0Sat_falsum hnt1]
  · simp [delta0Sat_verum hneg_lt hneg_sr0 hneg_pr0 hnt0, delta0Sat_falsum ht1]
  · rw [delta0Sat_neq hneg_lt hneg_sr0 hneg_pr0 hnt3, delta0Sat_eq hi hsr hpr ht2, hna1, hna2]
  · rw [delta0Sat_eq hneg_lt hneg_sr0 hneg_pr0 hnt2, delta0Sat_neq hi hsr hpr ht3, hna1, hna2]
    exact not_not.symm
  · rw [delta0Sat_nlt hneg_lt hneg_sr0 hneg_pr0 hnt5, delta0Sat_lt hi hsr hpr ht4, hna1, hna2]
  · rw [delta0Sat_lt hneg_lt hneg_sr0 hneg_pr0 hnt4, delta0Sat_nlt hi hsr hpr ht5, hna1, hna2]
    exact not_not.symm
  · have hok := hF i hi
    unfold FormStructOkV at hok
    have ⟨h1lt, h2lt, hms, hmp⟩ :
        dagF c d offF i 1 < i ∧ dagF c d offF i 2 < i ∧
        IsMaxV (dagF c d offF i 5) (dagF c d offF (dagF c d offF i 1) 5)
          (dagF c d offF (dagF c d offF i 2) 5) ∧
        IsMaxV (dagF c d offF i 6) (dagF c d offF (dagF c d offF i 1) 6)
          (dagF c d offF (dagF c d offF i 2) 6) := by
      rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _, _, hs, hp⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht6] at h; norm_num at h)
      exact ⟨h1, h2, hs, hp⟩
    have ⟨hs1, hs2⟩ := (isMaxV_eq_zero_iff hms).mp hsr
    have ⟨hp1, hp2⟩ := (isMaxV_eq_zero_iff hmp).mp hpr
    rw [delta0Sat_or hneg_lt hneg_sr0 hneg_pr0 hnt7, delta0Sat_and hi hsr hpr ht6, hna1, hna2,
        ih _ h1lt ha1_lt hs1 hp1 e fv, ih _ h2lt ha2_lt hs2 hp2 e fv]
    exact not_and_or.symm
  · have hok := hF i hi
    unfold FormStructOkV at hok
    have ⟨h1lt, h2lt, hms, hmp⟩ :
        dagF c d offF i 1 < i ∧ dagF c d offF i 2 < i ∧
        IsMaxV (dagF c d offF i 5) (dagF c d offF (dagF c d offF i 1) 5)
          (dagF c d offF (dagF c d offF i 2) 5) ∧
        IsMaxV (dagF c d offF i 6) (dagF c d offF (dagF c d offF i 1) 6)
          (dagF c d offF (dagF c d offF i 2) 6) := by
      rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _, _, hs, hp⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht7] at h; norm_num at h)
      exact ⟨h1, h2, hs, hp⟩
    have ⟨hs1, hs2⟩ := (isMaxV_eq_zero_iff hms).mp hsr
    have ⟨hp1, hp2⟩ := (isMaxV_eq_zero_iff hmp).mp hpr
    rw [delta0Sat_and hneg_lt hneg_sr0 hneg_pr0 hnt6, delta0Sat_or hi hsr hpr ht7, hna1, hna2,
        ih _ h1lt ha1_lt hs1 hp1 e fv, ih _ h2lt ha2_lt hs2 hp2 e fv]
    exact not_or.symm
  · obtain ⟨h1lt, hball, hfb2_lt⟩ := formStruct_sr_zero_ball hF hi ht8 hsr
    set a1 := dagF c d offF i 1
    set fb_a1 := dagF c d offF a1 1
    set fb_a2 := dagF c d offF a1 2
    have hna1_ok := hN a1 ha1_lt
    unfold FormNegOkV at hna1_ok
    have ⟨hnfb1, hnfb2⟩ :
        dagF c d offF (dagF c d offF a1 4) 1 = dagF c d offF fb_a1 4 ∧
        dagF c d offF (dagF c d offF a1 4) 2 = dagF c d offF fb_a2 4 := by
      have ht7a : dagF c d offF a1 0 = 7 := hball.1
      rcases hna1_ok.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht7a] at h; norm_num at h)
      exact ⟨h1, h2⟩
    have hfb1_lt : fb_a1 < nF := hball.2.1
    have hfb2_lt_nF : fb_a2 < nF := hball.2.2.1
    have hnfb1_ok := hN fb_a1 hfb1_lt
    unfold FormNegOkV at hnfb1_ok
    have hfl2_eq : dagF c d offF (dagF c d offF fb_a1 4) 2 = dagF c d offF fb_a1 2 := by
      have ht5b : dagF c d offF fb_a1 0 = 5 := hball.2.2.2.1
      rcases hnfb1_ok.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, _, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht5b] at h; norm_num at h)
      exact h2
    rw [delta0Sat_bex hneg_lt hneg_sr0 hneg_pr0 hnt9, delta0Sat_ball hi hsr hpr ht8]
    rw [hna1, hnfb1, hnfb2, hfl2_eq]
    have hsr_fb2 : dagF c d offF fb_a2 5 = 0 := hball.2.2.2.2.1
    have hpr_fb2 : dagF c d offF fb_a2 6 = 0 := hball.2.2.2.2.2.1
    have hlt_fb2 : fb_a2 < i := lt_trans hfb2_lt h1lt
    have heq_body : ∀ x, Delta0Sat c d nF offF (dagF c d offF fb_a2 4) (x ∷ e) fv ↔
        ¬ Delta0Sat c d nF offF fb_a2 (x ∷ e) fv := fun x =>
      ih fb_a2 hlt_fb2 hfb2_lt_nF hsr_fb2 hpr_fb2 (x ∷ e) fv
    simp only [heq_body, not_forall]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩
  · obtain ⟨h1lt, hbex, hfb2_lt⟩ := formStruct_sr_zero_bex hF hi ht9 hsr
    set a1 := dagF c d offF i 1
    set fb_a1 := dagF c d offF a1 1
    set fb_a2 := dagF c d offF a1 2
    have hna1_ok := hN a1 ha1_lt
    unfold FormNegOkV at hna1_ok
    have ⟨hnfb1, hnfb2⟩ :
        dagF c d offF (dagF c d offF a1 4) 1 = dagF c d offF fb_a1 4 ∧
        dagF c d offF (dagF c d offF a1 4) 2 = dagF c d offF fb_a2 4 := by
      have ht6a : dagF c d offF a1 0 = 6 := hbex.1
      rcases hna1_ok.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, _, _, h1, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht6a] at h; norm_num at h)
      exact ⟨h1, h2⟩
    have hfb1_lt : fb_a1 < nF := hbex.2.1
    have hfb2_lt_nF : fb_a2 < nF := hbex.2.2.1
    have hnfb1_ok := hN fb_a1 hfb1_lt
    unfold FormNegOkV at hnfb1_ok
    have hfl2_eq : dagF c d offF (dagF c d offF fb_a1 4) 2 = dagF c d offF fb_a1 2 := by
      have ht4b : dagF c d offF fb_a1 0 = 4 := hbex.2.2.2.1
      rcases hnfb1_ok.2.2.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, _, h2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht4b] at h; norm_num at h)
      exact h2
    rw [delta0Sat_ball hneg_lt hneg_sr0 hneg_pr0 hnt8, delta0Sat_bex hi hsr hpr ht9]
    rw [hna1, hnfb1, hnfb2, hfl2_eq]
    have hsr_fb2 : dagF c d offF fb_a2 5 = 0 := hbex.2.2.2.2.1
    have hpr_fb2 : dagF c d offF fb_a2 6 = 0 := hbex.2.2.2.2.2.1
    have hlt_fb2 : fb_a2 < i := lt_trans hfb2_lt h1lt
    have heq_body : ∀ x, Delta0Sat c d nF offF (dagF c d offF fb_a2 4) (x ∷ e) fv ↔
        ¬ Delta0Sat c d nF offF fb_a2 (x ∷ e) fv := fun x =>
      ih fb_a2 hlt_fb2 hfb2_lt_nF hsr_fb2 hpr_fb2 (x ∷ e) fv
    simp only [heq_body, not_exists, not_and]
    exact Iff.rfl

/-! #### Rank Invariants of Valid Formula DAGs -/

private lemma formStruct_sr_zero_iff_pr_zero {c d nT nF offF : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j) :
    ∀ i < nF, dagF c d offF i 5 = 0 ↔ dagF c d offF i 6 = 0 := by
  refine pa_order_induction 𝚷 1 (P := fun i =>
      i < nF → (dagF c d offF i 5 = 0 ↔ dagF c d offF i 6 = 0)) (by definability) ?_
  intro i ih hi
  have hok := hF i hi
  unfold FormStructOkV at hok
  rcases hok.2.2 with ⟨_, _, _, hsr, hpr⟩ | ⟨_, _, _, hsr, hpr, _⟩ |
      ⟨_, h1, h2, _, _, hms, hmp⟩ |
      ⟨_, _, _, _, ⟨_, hsr, hpr⟩ | ⟨_, hmp, hsr⟩⟩ |
      ⟨_, _, _, _, ⟨_, hsr, hpr⟩ | ⟨_, hms, hpr⟩⟩
  · simp [hsr, hpr]
  · simp [hsr, hpr]
  · rw [isMaxV_eq_zero_iff hms, isMaxV_eq_zero_iff hmp,
        ih _ h1 (lt_trans h1 hi), ih _ h2 (lt_trans h2 hi)]
  · simp [hsr, hpr]
  · have h1le : (1 : V) ≤ dagF c d offF i 6 := isMaxV_le_left hmp
    have hprne : dagF c d offF i 6 ≠ 0 := fun h => by rw [h] at h1le; exact not_lt_of_ge h1le one_pos
    have hsrne : dagF c d offF i 5 ≠ 0 := by rw [hsr]; exact (zero_ne_add_one _).symm
    simp [hsrne, hprne]
  · simp [hsr, hpr]
  · have h1le : (1 : V) ≤ dagF c d offF i 5 := isMaxV_le_left hms
    have hsrne : dagF c d offF i 5 ≠ 0 := fun h => by rw [h] at h1le; exact not_lt_of_ge h1le one_pos
    have hprne : dagF c d offF i 6 ≠ 0 := by rw [hpr]; exact (zero_ne_add_one _).symm
    simp [hsrne, hprne]

private lemma formStruct_rank_diff_le_one {c d nT nF offF : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j) :
    ∀ i < nF, dagF c d offF i 5 ≤ dagF c d offF i 6 + 1 ∧
              dagF c d offF i 6 ≤ dagF c d offF i 5 + 1 := by
  refine pa_order_induction 𝚷 1 (P := fun i =>
      i < nF → dagF c d offF i 5 ≤ dagF c d offF i 6 + 1 ∧
        dagF c d offF i 6 ≤ dagF c d offF i 5 + 1) (by definability) ?_
  intro i ih hi
  have hok := hF i hi
  unfold FormStructOkV at hok
  rcases hok.2.2 with ⟨_, _, _, hsr, hpr⟩ | ⟨_, _, _, hsr, hpr, _⟩ |
      ⟨_, h1, h2, _, _, hms, hmp⟩ |
      ⟨_, _, _, _, ⟨_, hsr, hpr⟩ | ⟨_, _, hsr⟩⟩ |
      ⟨_, _, _, _, ⟨_, hsr, hpr⟩ | ⟨_, _, hpr⟩⟩
  · simp [hsr, hpr]
  · simp [hsr, hpr]
  · have ih1 := ih _ h1 (lt_trans h1 hi)
    have ih2 := ih _ h2 (lt_trans h2 hi)
    exact ⟨isMaxV_le_of_le hms
        (le_trans ih1.1 (add_le_add (isMaxV_le_left hmp) (le_refl 1)))
        (le_trans ih2.1 (add_le_add (isMaxV_le_right hmp) (le_refl 1))),
      isMaxV_le_of_le hmp
        (le_trans ih1.2 (add_le_add (isMaxV_le_left hms) (le_refl 1)))
        (le_trans ih2.2 (add_le_add (isMaxV_le_right hms) (le_refl 1)))⟩
  · simp [hsr, hpr]
  · rw [hsr]; exact ⟨le_refl _, le_trans le_self_add le_self_add⟩
  · simp [hsr, hpr]
  · rw [hpr]; exact ⟨le_trans le_self_add le_self_add, le_refl _⟩

/-! #### Stratified `SigSat k` and `PiSat k` (`k : ℕ`) -/

/-- Parameterized closure predicate for `SigSat (k + 1)` using a lower-level `Πₖ` oracle `P`. -/
private def SigClosedOf (k : ℕ) (P : V → V → V → Prop) (c d nF offF fv W : V) : Prop :=
  ∀ p ∈ W,
    π₁ p < nF ∧ dagF c d offF (π₁ p) 5 ≤ (k + 1 : V) ∧
    ((dagF c d offF (π₁ p) 5 = 0 ∧ dagF c d offF (π₁ p) 6 = 0 ∧
        Delta0Sat c d nF offF (π₁ p) (π₂ p) fv) ∨
     (dagF c d offF (π₁ p) 5 ≠ 0 ∧
      ((dagF c d offF (π₁ p) 0 = 6 ∧
          ⟪dagF c d offF (π₁ p) 1, π₂ p⟫ ∈ W ∧ ⟪dagF c d offF (π₁ p) 2, π₂ p⟫ ∈ W) ∨
       (dagF c d offF (π₁ p) 0 = 7 ∧
          (⟪dagF c d offF (π₁ p) 1, π₂ p⟫ ∈ W ∨ ⟪dagF c d offF (π₁ p) 2, π₂ p⟫ ∈ W)) ∨
       (dagF c d offF (π₁ p) 0 = 9 ∧
          ∃ x < W, ⟪dagF c d offF (π₁ p) 1, x ∷ π₂ p⟫ ∈ W) ∨
       (dagF c d offF (π₁ p) 0 = 8 ∧ P (π₁ p) (π₂ p) fv))))

/-- Stratified `Σₖ` satisfaction by simple structural recursion on standard `k : ℕ`. -/
private def SigSat (c d nF offF : V) : ℕ → V → V → V → Prop
  | 0, i, e, fv => Delta0Sat c d nF offF i e fv
  | 1, i, e, fv =>
      ∃ W, ⟪i, e⟫ ∈ W ∧ SigClosedOf 0 (Delta0Sat c d nF offF) c d nF offF fv W
  | k + 2, i, e, fv =>
      ∃ W, ⟪i, e⟫ ∈ W ∧
        SigClosedOf (k + 1)
          (fun j e' fv' => ¬ SigSat c d nF offF (k + 1) (dagF c d offF j 4) e' fv')
          c d nF offF fv W

/-- Stratified `Πₖ` satisfaction (`Delta0Sat` at `k = 0`, dual of `SigSat (k + 1)` above `0`). -/
private def PiSat (c d nF offF : V) : ℕ → V → V → V → Prop
  | 0, i, e, fv => Delta0Sat c d nF offF i e fv
  | k + 1, i, e, fv => ¬ SigSat c d nF offF (k + 1) (dagF c d offF i 4) e fv

private lemma sigSat_succ_eq (c d nF offF : V) (k : ℕ) (i e fv : V) :
    SigSat c d nF offF (k + 1) i e fv =
      ∃ W, ⟪i, e⟫ ∈ W ∧ SigClosedOf k (PiSat c d nF offF k) c d nF offF fv W := by
  cases k <;> rfl

private lemma sigClosedOf_definable (k : ℕ) (c d nF offF : V) {P : V → V → V → Prop}
    (hP : 𝚺ᴬ_[k + 1].DefinableRel₃ P) :
    𝚺ᴬ_[k + 1].DefinableRel (SigClosedOf k P c d nF offF : V → V → Prop) := by
  have : 𝚺ᴬ_[k + 1].DefinableRel₃ (Delta0Sat c d nF offF : V → V → V → Prop) :=
    delta0Sat_definable k c d nF offF
  have : 𝚺ᴬ_[k + 1].DefinableRel₃ P := hP
  unfold SigClosedOf
  definability

private lemma sigSat_and_piSat_definable (c d nF offF : V) :
    ∀ k : ℕ,
      𝚺ᴬ_[k + 1].DefinableRel₃ (SigSat c d nF offF (k + 1) : V → V → V → Prop) ∧
      𝚷ᴬ_[k + 1].DefinableRel₃ (PiSat c d nF offF (k + 1) : V → V → V → Prop) := by
  intro k
  induction k with
  | zero =>
    have hC : 𝚺ᴬ₁.DefinableRel (SigClosedOf 0 (Delta0Sat c d nF offF) c d nF offF : V → V → Prop) :=
      sigClosedOf_definable 0 c d nF offF (delta0Sat_definable 0 c d nF offF)
    have hSig : 𝚺ᴬ₁.DefinableRel₃ (SigSat c d nF offF 1 : V → V → V → Prop) := by
      have h' : 𝚺ᴬ₁.DefinableRel₃ (fun i e fv =>
          ∃ W, ⟪i, e⟫ ∈ W ∧ SigClosedOf 0 (Delta0Sat c d nF offF) c d nF offF fv W) := by
        definability
      exact h'.of_iff fun w => by rw [sigSat_succ_eq (k := 0)]; rfl
    have hPi : 𝚷ᴬ₁.DefinableRel₃ (PiSat c d nF offF 1 : V → V → V → Prop) := by
      have h' : 𝚷ᴬ₁.DefinableRel₃ (fun i e fv => ¬ SigSat c d nF offF 1 (dagF c d offF i 4) e fv) := by
        definability
      exact h'.of_iff fun _ => Iff.rfl
    exact ⟨hSig, hPi⟩
  | succ k ih =>
    have hPiLower : 𝚺ᴬ_[k + 2].DefinableRel₃ (PiSat c d nF offF (k + 1) : V → V → V → Prop) :=
      ih.2.of_lt (Nat.lt_succ_self (k + 1))
    have hC : 𝚺ᴬ_[k + 2].DefinableRel
        (SigClosedOf (k + 1) (PiSat c d nF offF (k + 1)) c d nF offF : V → V → Prop) :=
      sigClosedOf_definable (k + 1) c d nF offF hPiLower
    have hSig : 𝚺ᴬ_[k + 2].DefinableRel₃ (SigSat c d nF offF (k + 2) : V → V → V → Prop) := by
      have h' : 𝚺ᴬ_[k + 2].DefinableRel₃ (fun i e fv =>
          ∃ W, ⟪i, e⟫ ∈ W ∧ SigClosedOf (k + 1) (PiSat c d nF offF (k + 1)) c d nF offF fv W) := by
        definability
      exact h'.of_iff fun w => by rw [sigSat_succ_eq]
    have hPi : 𝚷ᴬ_[k + 2].DefinableRel₃ (PiSat c d nF offF (k + 2) : V → V → V → Prop) := by
      have h' : 𝚷ᴬ_[k + 2].DefinableRel₃ (fun i e fv =>
          ¬ SigSat c d nF offF (k + 2) (dagF c d offF i 4) e fv) := by
        definability
      exact h'.of_iff fun _ => Iff.rfl
    exact ⟨hSig, hPi⟩

private lemma sigSat_definable (k : ℕ) (c d nF offF : V) :
    𝚺ᴬ_[k + 1].DefinableRel₃ (SigSat c d nF offF (k + 1) : V → V → V → Prop) :=
  (sigSat_and_piSat_definable c d nF offF k).1

private lemma piSat_definable (k : ℕ) (c d nF offF : V) :
    𝚷ᴬ_[k + 1].DefinableRel₃ (PiSat c d nF offF (k + 1) : V → V → V → Prop) :=
  (sigSat_and_piSat_definable c d nF offF k).2

private lemma sigClosedOf_mono {k : ℕ} {P : V → V → V → Prop} {c d nF offF fv W₁ W₂ : V}
    (hsub : W₁ ⊆ W₂) (h : SigClosedOf k P c d nF offF fv W₁) :
    ∀ p ∈ W₁,
      π₁ p < nF ∧ dagF c d offF (π₁ p) 5 ≤ (k + 1 : V) ∧
      ((dagF c d offF (π₁ p) 5 = 0 ∧ dagF c d offF (π₁ p) 6 = 0 ∧
          Delta0Sat c d nF offF (π₁ p) (π₂ p) fv) ∨
       (dagF c d offF (π₁ p) 5 ≠ 0 ∧
        ((dagF c d offF (π₁ p) 0 = 6 ∧
            ⟪dagF c d offF (π₁ p) 1, π₂ p⟫ ∈ W₂ ∧ ⟪dagF c d offF (π₁ p) 2, π₂ p⟫ ∈ W₂) ∨
         (dagF c d offF (π₁ p) 0 = 7 ∧
            (⟪dagF c d offF (π₁ p) 1, π₂ p⟫ ∈ W₂ ∨ ⟪dagF c d offF (π₁ p) 2, π₂ p⟫ ∈ W₂)) ∨
         (dagF c d offF (π₁ p) 0 = 9 ∧
            ∃ x < W₂, ⟪dagF c d offF (π₁ p) 1, x ∷ π₂ p⟫ ∈ W₂) ∨
         (dagF c d offF (π₁ p) 0 = 8 ∧ P (π₁ p) (π₂ p) fv)))) := by
  intro p hp
  have hW₁_le : W₁ ≤ W₂ := le_of_subset hsub
  rcases h p hp with ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  rcases h3 with hd0 | ⟨hne, c6 | c7 | ⟨ht9, x, hx, hmem⟩ | c8⟩
  · exact Or.inl hd0
  · exact Or.inr ⟨hne, Or.inl ⟨c6.1, hsub c6.2.1, hsub c6.2.2⟩⟩
  · exact Or.inr ⟨hne, Or.inr (Or.inl ⟨c7.1, c7.2.imp (fun h => hsub h) (fun h => hsub h)⟩)⟩
  · exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inl ⟨ht9, x, lt_of_lt_of_le hx hW₁_le, hsub hmem⟩))⟩
  · exact Or.inr ⟨hne, Or.inr (Or.inr (Or.inr c8))⟩

private lemma sigClosedOf_union {k : ℕ} {P : V → V → V → Prop} {c d nF offF fv W₁ W₂ : V}
    (h₁ : SigClosedOf k P c d nF offF fv W₁) (h₂ : SigClosedOf k P c d nF offF fv W₂) :
    SigClosedOf k P c d nF offF fv (W₁ ∪ W₂) := by
  intro p hp
  rcases mem_cup_iff.mp hp with hp₁ | hp₂
  · exact sigClosedOf_mono (union_succ_union_left W₁ W₂) h₁ p hp₁
  · exact sigClosedOf_mono (union_succ_union_right W₁ W₂) h₂ p hp₂

private lemma sigSat_succ_delta0 {k : ℕ} {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0) :
    SigSat c d nF offF (k + 1) i e fv ↔ Delta0Sat c d nF offF i e fv := by
  rw [sigSat_succ_eq]
  constructor
  · rintro ⟨W, hm, hW⟩
    have hp := hW ⟪i, e⟫ hm
    simp only [pi₁_pair, pi₂_pair, hsr, ne_eq, not_true_eq_false, false_and, or_false] at hp
    exact hp.2.2.2.2
  · intro hd0
    refine ⟨{⟪i, e⟫}, by simp, fun p hp => ?_⟩
    rcases mem_singleton_iff.mp hp with rfl
    simp only [pi₁_pair, pi₂_pair, hi, hsr, hpr, hd0, Arithmetic.zero_le, and_self, true_or]

private lemma sigSat_succ_and {k : ℕ} {c d nF offF i e fv : V}
    (hi : i < nF) (hsr_le : dagF c d offF i 5 ≤ (k + 1 : V)) (hsr_ne : dagF c d offF i 5 ≠ 0)
    (ht : dagF c d offF i 0 = 6) :
    SigSat c d nF offF (k + 1) i e fv ↔
      SigSat c d nF offF (k + 1) (dagF c d offF i 1) e fv ∧
      SigSat c d nF offF (k + 1) (dagF c d offF i 2) e fv := by
  simp only [sigSat_succ_eq]
  constructor
  · rintro ⟨W, hm, hW⟩
    have hp := hW ⟪i, e⟫ hm
    simp only [pi₁_pair, pi₂_pair, hsr_ne, false_and, false_or, ht,
      show (6 : V) ≠ 7 by norm_num, show (6 : V) ≠ 8 by norm_num,
      show (6 : V) ≠ 9 by norm_num, or_false, true_and] at hp
    exact ⟨⟨W, hp.2.2.2.1, hW⟩, ⟨W, hp.2.2.2.2, hW⟩⟩
  · rintro ⟨⟨W1, hm1, hW1⟩, ⟨W2, hm2, hW2⟩⟩
    set W := insert ⟪i, e⟫ (W1 ∪ W2)
    refine ⟨W, by simp [W], fun p hp => ?_⟩
    rcases mem_bitInsert_iff.mp hp with rfl | hp'
    · simp only [pi₁_pair, pi₂_pair]
      exact ⟨hi, hsr_le, Or.inr ⟨hsr_ne, Or.inl ⟨ht,
        mem_bitInsert_iff.mpr (Or.inr (mem_cup_iff.mpr (Or.inl hm1))),
        mem_bitInsert_iff.mpr (Or.inr (mem_cup_iff.mpr (Or.inr hm2)))⟩⟩⟩
    · exact sigClosedOf_mono (susbset_insert ⟪i, e⟫ (W1 ∪ W2)) (sigClosedOf_union hW1 hW2) p hp'

private lemma sigSat_succ_or {k : ℕ} {c d nF offF i e fv : V}
    (hi : i < nF) (hsr_le : dagF c d offF i 5 ≤ (k + 1 : V)) (hsr_ne : dagF c d offF i 5 ≠ 0)
    (ht : dagF c d offF i 0 = 7) :
    SigSat c d nF offF (k + 1) i e fv ↔
      SigSat c d nF offF (k + 1) (dagF c d offF i 1) e fv ∨
      SigSat c d nF offF (k + 1) (dagF c d offF i 2) e fv := by
  simp only [sigSat_succ_eq]
  constructor
  · rintro ⟨W, hm, hW⟩
    have hp := hW ⟪i, e⟫ hm
    simp only [pi₁_pair, pi₂_pair, hsr_ne, false_and, false_or, ht,
      show (7 : V) ≠ 6 by norm_num, show (7 : V) ≠ 8 by norm_num,
      show (7 : V) ≠ 9 by norm_num, or_false, true_and] at hp
    exact hp.2.2.2.imp (fun h => ⟨W, h, hW⟩) (fun h => ⟨W, h, hW⟩)
  · rintro (⟨W1, hm1, hW1⟩ | ⟨W2, hm2, hW2⟩)
    · refine ⟨insert ⟪i, e⟫ W1, by simp, fun p hp => ?_⟩
      rcases mem_bitInsert_iff.mp hp with rfl | hp'
      · simp only [pi₁_pair, pi₂_pair]
        exact ⟨hi, hsr_le,
          Or.inr ⟨hsr_ne, Or.inr (Or.inl ⟨ht, Or.inl (mem_bitInsert_iff.mpr (Or.inr hm1))⟩)⟩⟩
      · exact sigClosedOf_mono (susbset_insert ⟪i, e⟫ W1) hW1 p hp'
    · refine ⟨insert ⟪i, e⟫ W2, by simp, fun p hp => ?_⟩
      rcases mem_bitInsert_iff.mp hp with rfl | hp'
      · simp only [pi₁_pair, pi₂_pair]
        exact ⟨hi, hsr_le,
          Or.inr ⟨hsr_ne, Or.inr (Or.inl ⟨ht, Or.inr (mem_bitInsert_iff.mpr (Or.inr hm2))⟩)⟩⟩
      · exact sigClosedOf_mono (susbset_insert ⟪i, e⟫ W2) hW2 p hp'

private lemma sigSat_succ_exs {k : ℕ} {c d nF offF i e fv : V}
    (hi : i < nF) (hsr_le : dagF c d offF i 5 ≤ (k + 1 : V)) (hsr_ne : dagF c d offF i 5 ≠ 0)
    (ht : dagF c d offF i 0 = 9) :
    SigSat c d nF offF (k + 1) i e fv ↔
      ∃ x, SigSat c d nF offF (k + 1) (dagF c d offF i 1) (x ∷ e) fv := by
  simp only [sigSat_succ_eq]
  constructor
  · rintro ⟨W, hm, hW⟩
    have hp := hW ⟪i, e⟫ hm
    simp only [pi₁_pair, pi₂_pair, hsr_ne, false_and, false_or, ht,
      show (9 : V) ≠ 6 by norm_num, show (9 : V) ≠ 7 by norm_num,
      show (9 : V) ≠ 8 by norm_num, or_false, true_and] at hp
    rcases hp.2.2.2 with ⟨x, _, hmem⟩
    exact ⟨x, W, hmem, hW⟩
  · rintro ⟨x, W1, hm1, hW1⟩
    set W := insert ⟪i, e⟫ W1
    have hmemW : ⟪dagF c d offF i 1, x ∷ e⟫ ∈ W := mem_bitInsert_iff.mpr (Or.inr hm1)
    have hxW : x < W := lt_trans (lt_adjoin x e) (lt_of_mem_rng hmemW)
    refine ⟨W, by simp [W], fun p hp => ?_⟩
    rcases mem_bitInsert_iff.mp hp with rfl | hp'
    · simp only [pi₁_pair, pi₂_pair]
      exact ⟨hi, hsr_le, Or.inr ⟨hsr_ne, Or.inr (Or.inr (Or.inl ⟨ht, x, hxW, hmemW⟩))⟩⟩
    · exact sigClosedOf_mono (susbset_insert ⟪i, e⟫ W1) hW1 p hp'

private lemma sigSat_succ_all {k : ℕ} {c d nF offF i e fv : V}
    (hi : i < nF) (hsr_le : dagF c d offF i 5 ≤ (k + 1 : V)) (hsr_ne : dagF c d offF i 5 ≠ 0)
    (ht : dagF c d offF i 0 = 8) :
    SigSat c d nF offF (k + 1) i e fv ↔ PiSat c d nF offF k i e fv := by
  rw [sigSat_succ_eq]
  constructor
  · rintro ⟨W, hm, hW⟩
    have hp := hW ⟪i, e⟫ hm
    simp only [pi₁_pair, pi₂_pair, hsr_ne, false_and, false_or, ht,
      show (8 : V) ≠ 6 by norm_num, show (8 : V) ≠ 7 by norm_num,
      show (8 : V) ≠ 9 by norm_num, true_and] at hp
    exact hp.2.2.2
  · intro hpi
    refine ⟨{⟪i, e⟫}, by simp, fun p hp => ?_⟩
    rcases mem_singleton_iff.mp hp with rfl
    simp only [pi₁_pair, pi₂_pair]
    exact ⟨hi, hsr_le, Or.inr ⟨hsr_ne, Or.inr (Or.inr (Or.inr ⟨ht, hpi⟩))⟩⟩

private lemma sigSat_coherence_dual {c d nT nF offF : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j) (k : ℕ)
    (ih_mono : ∀ i < nF, dagF c d offF i 5 ≤ (k : V) →
      ∀ e fv, SigSat c d nF offF (k + 1) i e fv ↔ SigSat c d nF offF k i e fv) :
    ∀ i < nF, dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) →
      dagF c d offF i 6 ≤ ((k + 1 : ℕ) : V) →
      ∀ e fv, SigSat c d nF offF (k + 1) (dagF c d offF i 4) e fv ↔
        ¬ SigSat c d nF offF (k + 1) i e fv := by
  have : 𝚫ᴬ_[k + 3].DefinableRel₃ (SigSat c d nF offF (k + 1) : V → V → V → Prop) :=
    (sigSat_definable k c d nF offF).of_lt (by dsimp; omega)
  refine pa_order_induction 𝚷 (k + 3) (P := fun i =>
      i < nF → dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) →
        dagF c d offF i 6 ≤ ((k + 1 : ℕ) : V) →
        ∀ e fv, SigSat c d nF offF (k + 1) (dagF c d offF i 4) e fv ↔
          ¬ SigSat c d nF offF (k + 1) i e fv) (by definability) ?_
  intro i ih_i hi hsr_le hpr_le e fv
  have hsr_le' : dagF c d offF i 5 ≤ (k : V) + 1 := by simpa using hsr_le
  have hpr_le' : dagF c d offF i 6 ≤ (k : V) + 1 := by simpa using hpr_le
  have hnok := hN i hi
  unfold FormNegOkV at hnok
  rcases hnok with ⟨hneg_lt, hneg_inv, _, hneg_sr, hneg_pr, hncase⟩
  by_cases hsr0 : dagF c d offF i 5 = 0
  · have hpr0 : dagF c d offF i 6 = 0 := (formStruct_sr_zero_iff_pr_zero hF i hi).mp hsr0
    rw [sigSat_succ_delta0 hneg_lt (hneg_sr.trans hpr0) (hneg_pr.trans hsr0),
        sigSat_succ_delta0 hi hsr0 hpr0]
    exact delta0Sat_dual hF hN i hi hsr0 hpr0 e fv
  · have hpr0 : dagF c d offF i 6 ≠ 0 := fun h => hsr0 ((formStruct_sr_zero_iff_pr_zero hF i hi).mpr h)
    have hneg_sr_ne : dagF c d offF (dagF c d offF i 4) 5 ≠ 0 := hneg_sr ▸ hpr0
    have hneg_sr_le : dagF c d offF (dagF c d offF i 4) 5 ≤ (k : V) + 1 := hneg_sr ▸ hpr_le'
    have hok := hF i hi
    unfold FormStructOkV at hok
    rcases hok.2.2 with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ |
        ⟨ht6 | ht7, h1, h2, _, _, hms, hmp⟩ |
        ⟨ht8, _, _, _, ⟨_, h0, _⟩ | ⟨_, hmp, hsr_eq⟩⟩ |
        ⟨ht9, _, _, _, ⟨_, h0, _⟩ | ⟨_, hms, hpr_eq⟩⟩
    · exact (hsr0 h0).elim
    · exact (hsr0 h0).elim
    · have ⟨hnt7, hna1, hna2⟩ :
          dagF c d offF (dagF c d offF i 4) 0 = 7 ∧
          dagF c d offF (dagF c d offF i 4) 1 = dagF c d offF (dagF c d offF i 1) 4 ∧
          dagF c d offF (dagF c d offF i 4) 2 = dagF c d offF (dagF c d offF i 2) 4 := by
        rcases hncase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, hnt, _, _, h1', h2'⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (rw [ht6] at h; norm_num at h)
        exact ⟨hnt, h1', h2'⟩
      rw [sigSat_succ_or hneg_lt hneg_sr_le hneg_sr_ne hnt7,
          sigSat_succ_and hi hsr_le' hsr0 ht6, hna1, hna2,
          ih_i _ h1 (lt_trans h1 hi) (le_trans (isMaxV_le_left hms) hsr_le)
            (le_trans (isMaxV_le_left hmp) hpr_le) e fv,
          ih_i _ h2 (lt_trans h2 hi) (le_trans (isMaxV_le_right hms) hsr_le)
            (le_trans (isMaxV_le_right hmp) hpr_le) e fv]
      exact not_and_or.symm
    · have ⟨hnt6, hna1, hna2⟩ :
          dagF c d offF (dagF c d offF i 4) 0 = 6 ∧
          dagF c d offF (dagF c d offF i 4) 1 = dagF c d offF (dagF c d offF i 1) 4 ∧
          dagF c d offF (dagF c d offF i 4) 2 = dagF c d offF (dagF c d offF i 2) 4 := by
        rcases hncase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨h, _⟩ | ⟨_, hnt, _, _, h1', h2'⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (rw [ht7] at h; norm_num at h)
        exact ⟨hnt, h1', h2'⟩
      rw [sigSat_succ_and hneg_lt hneg_sr_le hneg_sr_ne hnt6,
          sigSat_succ_or hi hsr_le' hsr0 ht7, hna1, hna2,
          ih_i _ h1 (lt_trans h1 hi) (le_trans (isMaxV_le_left hms) hsr_le)
            (le_trans (isMaxV_le_left hmp) hpr_le) e fv,
          ih_i _ h2 (lt_trans h2 hi) (le_trans (isMaxV_le_right hms) hsr_le)
            (le_trans (isMaxV_le_right hmp) hpr_le) e fv]
      exact not_or.symm
    · exact (hsr0 h0).elim
    · have hpr_le_k : dagF c d offF i 6 ≤ (k : V) :=
        le_of_add_one_le (hsr_eq ▸ hsr_le')
      have h1_le_pr : (1 : V) ≤ dagF c d offF i 6 := isMaxV_le_left hmp
      cases k with
      | zero =>
        exact (not_lt_of_ge (le_trans h1_le_pr hpr_le_k) one_pos).elim
      | succ m =>
        rw [sigSat_succ_all hi hsr_le' hsr0 ht8]
        change SigSat c d nF offF (m + 2) (dagF c d offF i 4) e fv ↔
          ¬ ¬ SigSat c d nF offF (m + 1) (dagF c d offF i 4) e fv
        rw [not_not]
        exact ih_mono (dagF c d offF i 4) hneg_lt (hneg_sr.trans_le hpr_le_k) e fv
    · exact (hsr0 h0).elim
    · have hsr_le_k : dagF c d offF i 5 ≤ (k : V) :=
        le_of_add_one_le (hpr_eq ▸ hpr_le')
      have h1_le_sr : (1 : V) ≤ dagF c d offF i 5 := isMaxV_le_left hms
      have hnt8 : dagF c d offF (dagF c d offF i 4) 0 = 8 := by
        rcases hncase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hnt, _⟩
        all_goals try (rw [ht9] at h; norm_num at h)
        exact hnt
      cases k with
      | zero =>
        exact (not_lt_of_ge (le_trans h1_le_sr hsr_le_k) one_pos).elim
      | succ m =>
        rw [sigSat_succ_all hneg_lt hneg_sr_le hneg_sr_ne hnt8]
        change (¬ SigSat c d nF offF (m + 1) (dagF c d offF (dagF c d offF i 4) 4) e fv) ↔
          ¬ SigSat c d nF offF (m + 2) i e fv
        rw [hneg_inv]
        exact not_congr (ih_mono i hi hsr_le_k e fv).symm

private lemma sigSat_coherence_mono {c d nT nF offF : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j) (k : ℕ)
    (ih_mono : ∀ i < nF, dagF c d offF i 5 ≤ (k : V) →
      ∀ e fv, SigSat c d nF offF (k + 1) i e fv ↔ SigSat c d nF offF k i e fv) :
    ∀ i < nF, dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) →
      ∀ e fv, SigSat c d nF offF (k + 2) i e fv ↔ SigSat c d nF offF (k + 1) i e fv := by
  have : 𝚫ᴬ_[k + 4].DefinableRel₃ (SigSat c d nF offF (k + 2) : V → V → V → Prop) :=
    (sigSat_definable (k + 1) c d nF offF).of_lt (by dsimp; omega)
  have : 𝚫ᴬ_[k + 4].DefinableRel₃ (SigSat c d nF offF (k + 1) : V → V → V → Prop) :=
    (sigSat_definable k c d nF offF).of_lt (by dsimp; omega)
  refine pa_order_induction 𝚷 (k + 4) (P := fun i =>
      i < nF → dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) →
        ∀ e fv, SigSat c d nF offF (k + 2) i e fv ↔ SigSat c d nF offF (k + 1) i e fv)
    (by definability) ?_
  intro i ih_i hi hsr_le e fv
  have hsr_le1 : dagF c d offF i 5 ≤ (k : V) + 1 := by simpa using hsr_le
  have hsr_le2 : dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) + 1 :=
    le_trans hsr_le le_self_add
  by_cases hsr0 : dagF c d offF i 5 = 0
  · have hpr0 : dagF c d offF i 6 = 0 := (formStruct_sr_zero_iff_pr_zero hF i hi).mp hsr0
    rw [sigSat_succ_delta0 hi hsr0 hpr0, sigSat_succ_delta0 hi hsr0 hpr0]
  · have hok := hF i hi
    unfold FormStructOkV at hok
    rcases hok.2.2 with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ |
        ⟨ht6 | ht7, h1, h2, _, _, hms, _⟩ |
        ⟨ht8, _, _, _, ⟨_, h0, _⟩ | ⟨_, hmp, hsr_eq⟩⟩ |
        ⟨ht9, h1, _, _, ⟨_, h0, _⟩ | ⟨_, hms, _⟩⟩
    · exact (hsr0 h0).elim
    · exact (hsr0 h0).elim
    · rw [sigSat_succ_and hi hsr_le2 hsr0 ht6, sigSat_succ_and hi hsr_le1 hsr0 ht6,
          ih_i _ h1 (lt_trans h1 hi) (le_trans (isMaxV_le_left hms) hsr_le) e fv,
          ih_i _ h2 (lt_trans h2 hi) (le_trans (isMaxV_le_right hms) hsr_le) e fv]
    · rw [sigSat_succ_or hi hsr_le2 hsr0 ht7, sigSat_succ_or hi hsr_le1 hsr0 ht7,
          ih_i _ h1 (lt_trans h1 hi) (le_trans (isMaxV_le_left hms) hsr_le) e fv,
          ih_i _ h2 (lt_trans h2 hi) (le_trans (isMaxV_le_right hms) hsr_le) e fv]
    · exact (hsr0 h0).elim
    · have hpr_le_k : dagF c d offF i 6 ≤ (k : V) :=
        le_of_add_one_le (hsr_eq ▸ hsr_le1)
      have h1_le_pr : (1 : V) ≤ dagF c d offF i 6 := isMaxV_le_left hmp
      have hnok := hN i hi
      unfold FormNegOkV at hnok
      cases k with
      | zero =>
        exact (not_lt_of_ge (le_trans h1_le_pr hpr_le_k) one_pos).elim
      | succ m =>
        rw [sigSat_succ_all hi hsr_le2 hsr0 ht8, sigSat_succ_all hi hsr_le1 hsr0 ht8]
        exact not_congr (ih_mono (dagF c d offF i 4) hnok.1 (hnok.2.2.2.1.trans_le hpr_le_k) e fv)
    · exact (hsr0 h0).elim
    · rw [sigSat_succ_exs hi hsr_le2 hsr0 ht9, sigSat_succ_exs hi hsr_le1 hsr0 ht9]
      exact exists_congr fun x =>
        ih_i _ h1 (lt_trans h1 hi) (le_trans (isMaxV_le_right hms) hsr_le) (x ∷ e) fv

private lemma sigSat_coherence_pi {c d nT nF offF : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j) (k : ℕ)
    (hdual : ∀ i < nF, dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) →
      dagF c d offF i 6 ≤ ((k + 1 : ℕ) : V) →
      ∀ e fv, SigSat c d nF offF (k + 1) (dagF c d offF i 4) e fv ↔
        ¬ SigSat c d nF offF (k + 1) i e fv)
    (hmono : ∀ i < nF, dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) →
      ∀ e fv, SigSat c d nF offF (k + 2) i e fv ↔ SigSat c d nF offF (k + 1) i e fv) :
    ∀ i < nF, dagF c d offF i 6 ≤ ((k + 1 : ℕ) : V) →
      ∀ e fv, SigSat c d nF offF (k + 2) i e fv ↔ PiSat c d nF offF (k + 1) i e fv := by
  have : 𝚫ᴬ_[k + 4].DefinableRel₃ (SigSat c d nF offF (k + 2) : V → V → V → Prop) :=
    (sigSat_definable (k + 1) c d nF offF).of_lt (by dsimp; omega)
  have : 𝚫ᴬ_[k + 4].DefinableRel₃ (PiSat c d nF offF (k + 1) : V → V → V → Prop) :=
    (piSat_definable k c d nF offF).of_lt (by dsimp; omega)
  refine pa_order_induction 𝚷 (k + 4) (P := fun i =>
      i < nF → dagF c d offF i 6 ≤ ((k + 1 : ℕ) : V) →
        ∀ e fv, SigSat c d nF offF (k + 2) i e fv ↔ PiSat c d nF offF (k + 1) i e fv)
    (by definability) ?_
  intro i ih_i hi hpr_le e fv
  have hsr_le2 : dagF c d offF i 5 ≤ ((k + 1 : ℕ) : V) + 1 :=
    le_trans (formStruct_rank_diff_le_one hF i hi).1 (add_le_add hpr_le (le_refl 1))
  rcases le_or_gt (dagF c d offF i 5) ((k + 1 : ℕ) : V) with hsr_le1 | hsr_gt
  · rw [hmono i hi hsr_le1 e fv]
    exact ((not_congr (hdual i hi hsr_le1 hpr_le e fv)).trans not_not).symm
  · have hsr_ne : dagF c d offF i 5 ≠ 0 :=
      ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) hsr_gt)
    have hpr_ne : dagF c d offF i 6 ≠ 0 :=
      fun h => hsr_ne ((formStruct_sr_zero_iff_pr_zero hF i hi).mpr h)
    have hnok := hN i hi
    unfold FormNegOkV at hnok
    rcases hnok with ⟨hneg_lt, _, _, hneg_sr, _, hncase⟩
    have hneg_sr_le : dagF c d offF (dagF c d offF i 4) 5 ≤ (k : V) + 1 := by
      rw [hneg_sr]; simpa using hpr_le
    have hneg_sr_ne : dagF c d offF (dagF c d offF i 4) 5 ≠ 0 := hneg_sr ▸ hpr_ne
    have hok := hF i hi
    unfold FormStructOkV at hok
    rcases hok.2.2 with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ |
        ⟨ht6 | ht7, h1, h2, _, _, _, hmp⟩ |
        ⟨ht8, _, _, _, ⟨_, h0, _⟩ | ⟨_, _, _⟩⟩ |
        ⟨ht9, _, _, _, ⟨_, h0, _⟩ | ⟨_, _, hpr_eq⟩⟩
    · exact (hsr_ne h0).elim
    · exact (hsr_ne h0).elim
    · have ⟨hnt7, hna1, hna2⟩ :
          dagF c d offF (dagF c d offF i 4) 0 = 7 ∧
          dagF c d offF (dagF c d offF i 4) 1 = dagF c d offF (dagF c d offF i 1) 4 ∧
          dagF c d offF (dagF c d offF i 4) 2 = dagF c d offF (dagF c d offF i 2) 4 := by
        rcases hncase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, hnt, _, _, h1', h2'⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (rw [ht6] at h; norm_num at h)
        exact ⟨hnt, h1', h2'⟩
      rw [sigSat_succ_and hi hsr_le2 hsr_ne ht6,
          ih_i _ h1 (lt_trans h1 hi) (le_trans (isMaxV_le_left hmp) hpr_le) e fv,
          ih_i _ h2 (lt_trans h2 hi) (le_trans (isMaxV_le_right hmp) hpr_le) e fv]
      change (¬ SigSat c d nF offF (k + 1) (dagF c d offF (dagF c d offF i 1) 4) e fv ∧
              ¬ SigSat c d nF offF (k + 1) (dagF c d offF (dagF c d offF i 2) 4) e fv) ↔
        ¬ SigSat c d nF offF (k + 1) (dagF c d offF i 4) e fv
      rw [sigSat_succ_or hneg_lt hneg_sr_le hneg_sr_ne hnt7, hna1, hna2]
      exact not_or.symm
    · have ⟨hnt6, hna1, hna2⟩ :
          dagF c d offF (dagF c d offF i 4) 0 = 6 ∧
          dagF c d offF (dagF c d offF i 4) 1 = dagF c d offF (dagF c d offF i 1) 4 ∧
          dagF c d offF (dagF c d offF i 4) 2 = dagF c d offF (dagF c d offF i 2) 4 := by
        rcases hncase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨h, _⟩ | ⟨_, hnt, _, _, h1', h2'⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (rw [ht7] at h; norm_num at h)
        exact ⟨hnt, h1', h2'⟩
      rw [sigSat_succ_or hi hsr_le2 hsr_ne ht7,
          ih_i _ h1 (lt_trans h1 hi) (le_trans (isMaxV_le_left hmp) hpr_le) e fv,
          ih_i _ h2 (lt_trans h2 hi) (le_trans (isMaxV_le_right hmp) hpr_le) e fv]
      change (¬ SigSat c d nF offF (k + 1) (dagF c d offF (dagF c d offF i 1) 4) e fv ∨
              ¬ SigSat c d nF offF (k + 1) (dagF c d offF (dagF c d offF i 2) 4) e fv) ↔
        ¬ SigSat c d nF offF (k + 1) (dagF c d offF i 4) e fv
      rw [sigSat_succ_and hneg_lt hneg_sr_le hneg_sr_ne hnt6, hna1, hna2]
      exact not_and_or.symm
    · exact (hsr_ne h0).elim
    · exact sigSat_succ_all hi hsr_le2 hsr_ne ht8
    · exact (hsr_ne h0).elim
    · have hcontra : ((k + 1 : ℕ) : V) < dagF c d offF i 6 :=
        lt_trans hsr_gt (hpr_eq.symm ▸ lt_add_one _)
      exact (not_lt_of_ge hpr_le hcontra).elim

/-- Simultaneous coherence, monotonicity, and De Morgan duality across all finite levels `k : ℕ`. -/
private lemma sigSat_coherence {c d nT nF offF : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j) :
    ∀ k : ℕ,
      (∀ i < nF, dagF c d offF i 5 ≤ (k : V) → dagF c d offF i 6 ≤ (k : V) →
        ∀ e fv, SigSat c d nF offF k (dagF c d offF i 4) e fv ↔
          ¬ SigSat c d nF offF k i e fv) ∧
      (∀ i < nF, dagF c d offF i 5 ≤ (k : V) →
        ∀ e fv, SigSat c d nF offF (k + 1) i e fv ↔ SigSat c d nF offF k i e fv) ∧
      (∀ i < nF, dagF c d offF i 6 ≤ (k : V) →
        ∀ e fv, SigSat c d nF offF (k + 1) i e fv ↔ PiSat c d nF offF k i e fv) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hsr hpr e fv
      exact delta0Sat_dual hF hN i hi (nonpos_iff_eq_zero.mp hsr) (nonpos_iff_eq_zero.mp hpr) e fv
    · intro i hi hsr e fv
      have hsr0 : dagF c d offF i 5 = 0 := nonpos_iff_eq_zero.mp hsr
      have hpr0 : dagF c d offF i 6 = 0 := (formStruct_sr_zero_iff_pr_zero hF i hi).mp hsr0
      exact sigSat_succ_delta0 hi hsr0 hpr0
    · intro i hi hpr e fv
      have hpr0 : dagF c d offF i 6 = 0 := nonpos_iff_eq_zero.mp hpr
      have hsr0 : dagF c d offF i 5 = 0 := (formStruct_sr_zero_iff_pr_zero hF i hi).mpr hpr0
      exact sigSat_succ_delta0 hi hsr0 hpr0
  | succ k ih =>
    have hdual := sigSat_coherence_dual hF hN k ih.2.1
    have hmono := sigSat_coherence_mono hF hN k ih.2.1
    have hpi := sigSat_coherence_pi hF hN k hdual hmono
    exact ⟨hdual, hmono, hpi⟩

/-! #### Top-Level Satisfaction Predicate `SatV` (`SigSat 10`) and Full Tarski Clauses -/

/-- Full satisfaction predicate for rank-`≤ 10` DAG formulas (`𝗜𝚺₁` proofs). -/
private abbrev SatV (c d nF offF i e fv : V) : Prop :=
  SigSat c d nF offF 10 i e fv

private lemma satV_definable (c d nF offF : V) :
    𝚺ᴬ_[10].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
  sigSat_definable 9 c d nF offF

private lemma satV_delta0 {c d nF offF i e fv : V}
    (hi : i < nF) (hsr : dagF c d offF i 5 = 0) (hpr : dagF c d offF i 6 = 0) :
    SatV c d nF offF i e fv ↔ Delta0Sat c d nF offF i e fv :=
  sigSat_succ_delta0 hi hsr hpr

private lemma satV_neg {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j)
    (hRk : ∀ j < nF, dagF c d offF j 5 ≤ 10 ∧ dagF c d offF j 6 ≤ 10)
    (hi : i < nF) :
    SatV c d nF offF (dagF c d offF i 4) e fv ↔ ¬ SatV c d nF offF i e fv :=
  (sigSat_coherence hF hN 10).1 i hi (by simpa using (hRk i hi).1) (by simpa using (hRk i hi).2) e fv

private lemma satV_verum {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 0) :
    SatV c d nF offF i e fv := by
  have hok := hF i hi
  unfold FormStructOkV at hok
  have ⟨hsr, hpr⟩ : dagF c d offF i 5 = 0 ∧ dagF c d offF i 6 = 0 := by
    rcases hok.2.2 with ⟨_, _, _, hs, hp⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht] at h; norm_num at h)
    exact ⟨hs, hp⟩
  exact (satV_delta0 hi hsr hpr).mpr (delta0Sat_verum hi hsr hpr ht)

private lemma satV_falsum {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 1) :
    ¬ SatV c d nF offF i e fv := by
  have hok := hF i hi
  unfold FormStructOkV at hok
  have ⟨hsr, hpr⟩ : dagF c d offF i 5 = 0 ∧ dagF c d offF i 6 = 0 := by
    rcases hok.2.2 with ⟨_, _, _, hs, hp⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht] at h; norm_num at h)
    exact ⟨hs, hp⟩
  rw [satV_delta0 hi hsr hpr]
  exact delta0Sat_falsum ht

private lemma satV_eq {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 2) :
    SatV c d nF offF i e fv ↔
      termValV c d e fv (dagF c d offF i 1) = termValV c d e fv (dagF c d offF i 2) := by
  have hok := hF i hi; unfold FormStructOkV at hok
  have ⟨hsr, hpr⟩ : dagF c d offF i 5 = 0 ∧ dagF c d offF i 6 = 0 := by
    rcases hok.2.2 with ⟨h | h, _⟩ | ⟨_, _, _, hs, hp, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht] at h; norm_num at h)
    exact ⟨hs, hp⟩
  rw [satV_delta0 hi hsr hpr, delta0Sat_eq hi hsr hpr ht]

private lemma satV_neq {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 3) :
    SatV c d nF offF i e fv ↔
      termValV c d e fv (dagF c d offF i 1) ≠ termValV c d e fv (dagF c d offF i 2) := by
  have hok := hF i hi; unfold FormStructOkV at hok
  have ⟨hsr, hpr⟩ : dagF c d offF i 5 = 0 ∧ dagF c d offF i 6 = 0 := by
    rcases hok.2.2 with ⟨h | h, _⟩ | ⟨_, _, _, hs, hp, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht] at h; norm_num at h)
    exact ⟨hs, hp⟩
  rw [satV_delta0 hi hsr hpr, delta0Sat_neq hi hsr hpr ht]

private lemma satV_lt {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 4) :
    SatV c d nF offF i e fv ↔
      termValV c d e fv (dagF c d offF i 1) < termValV c d e fv (dagF c d offF i 2) := by
  have hok := hF i hi; unfold FormStructOkV at hok
  have ⟨hsr, hpr⟩ : dagF c d offF i 5 = 0 ∧ dagF c d offF i 6 = 0 := by
    rcases hok.2.2 with ⟨h | h, _⟩ | ⟨_, _, _, hs, hp, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht] at h; norm_num at h)
    exact ⟨hs, hp⟩
  rw [satV_delta0 hi hsr hpr, delta0Sat_lt hi hsr hpr ht]

private lemma satV_nlt {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hi : i < nF) (ht : dagF c d offF i 0 = 5) :
    SatV c d nF offF i e fv ↔
      ¬ termValV c d e fv (dagF c d offF i 1) < termValV c d e fv (dagF c d offF i 2) := by
  have hok := hF i hi; unfold FormStructOkV at hok
  have ⟨hsr, hpr⟩ : dagF c d offF i 5 = 0 ∧ dagF c d offF i 6 = 0 := by
    rcases hok.2.2 with ⟨h | h, _⟩ | ⟨_, _, _, hs, hp, _⟩ | ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht] at h; norm_num at h)
    exact ⟨hs, hp⟩
  rw [satV_delta0 hi hsr hpr, delta0Sat_nlt hi hsr hpr ht]

private lemma satV_and {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hRk : ∀ j < nF, dagF c d offF j 5 ≤ 10 ∧ dagF c d offF j 6 ≤ 10)
    (hi : i < nF) (ht : dagF c d offF i 0 = 6) :
    SatV c d nF offF i e fv ↔
      SatV c d nF offF (dagF c d offF i 1) e fv ∧
      SatV c d nF offF (dagF c d offF i 2) e fv := by
  by_cases hsr0 : dagF c d offF i 5 = 0
  · have hpr0 : dagF c d offF i 6 = 0 := (formStruct_sr_zero_iff_pr_zero hF i hi).mp hsr0
    have hok := hF i hi; unfold FormStructOkV at hok
    have ⟨h1, h2, hms, hmp⟩ :
        dagF c d offF i 1 < i ∧ dagF c d offF i 2 < i ∧
        IsMaxV (dagF c d offF i 5) (dagF c d offF (dagF c d offF i 1) 5)
          (dagF c d offF (dagF c d offF i 2) 5) ∧
        IsMaxV (dagF c d offF i 6) (dagF c d offF (dagF c d offF i 1) 6)
          (dagF c d offF (dagF c d offF i 2) 6) := by
      rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _, _, hs, hp⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht] at h; norm_num at h)
      exact ⟨h1, h2, hs, hp⟩
    have ⟨hs1, hs2⟩ := (isMaxV_eq_zero_iff hms).mp hsr0
    have ⟨hp1, hp2⟩ := (isMaxV_eq_zero_iff hmp).mp hpr0
    rw [satV_delta0 hi hsr0 hpr0, satV_delta0 (lt_trans h1 hi) hs1 hp1,
        satV_delta0 (lt_trans h2 hi) hs2 hp2, delta0Sat_and hi hsr0 hpr0 ht]
  · have hle : dagF c d offF i 5 ≤ ((9 : ℕ) : V) + 1 := by
      have h10 : ((9 : ℕ) : V) + 1 = 10 := by norm_num
      rw [h10]; exact (hRk i hi).1
    exact sigSat_succ_and (k := 9) hi hle hsr0 ht

private lemma satV_or {c d nT nF offF i e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hRk : ∀ j < nF, dagF c d offF j 5 ≤ 10 ∧ dagF c d offF j 6 ≤ 10)
    (hi : i < nF) (ht : dagF c d offF i 0 = 7) :
    SatV c d nF offF i e fv ↔
      SatV c d nF offF (dagF c d offF i 1) e fv ∨
      SatV c d nF offF (dagF c d offF i 2) e fv := by
  by_cases hsr0 : dagF c d offF i 5 = 0
  · have hpr0 : dagF c d offF i 6 = 0 := (formStruct_sr_zero_iff_pr_zero hF i hi).mp hsr0
    have hok := hF i hi; unfold FormStructOkV at hok
    have ⟨h1, h2, hms, hmp⟩ :
        dagF c d offF i 1 < i ∧ dagF c d offF i 2 < i ∧
        IsMaxV (dagF c d offF i 5) (dagF c d offF (dagF c d offF i 1) 5)
          (dagF c d offF (dagF c d offF i 2) 5) ∧
        IsMaxV (dagF c d offF i 6) (dagF c d offF (dagF c d offF i 1) 6)
          (dagF c d offF (dagF c d offF i 2) 6) := by
      rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, h1, h2, _, _, hs, hp⟩ |
          ⟨h, _⟩ | ⟨h, _⟩
      all_goals try (rw [ht] at h; norm_num at h)
      exact ⟨h1, h2, hs, hp⟩
    have ⟨hs1, hs2⟩ := (isMaxV_eq_zero_iff hms).mp hsr0
    have ⟨hp1, hp2⟩ := (isMaxV_eq_zero_iff hmp).mp hpr0
    rw [satV_delta0 hi hsr0 hpr0, satV_delta0 (lt_trans h1 hi) hs1 hp1,
        satV_delta0 (lt_trans h2 hi) hs2 hp2, delta0Sat_or hi hsr0 hpr0 ht]
  · have hle : dagF c d offF i 5 ≤ ((9 : ℕ) : V) + 1 := by
      have h10 : ((9 : ℕ) : V) + 1 = 10 := by norm_num
      rw [h10]; exact (hRk i hi).1
    exact sigSat_succ_or (k := 9) hi hle hsr0 ht

private lemma satV_all {c d nT nF offF i e fv : V}
    (hT : ∀ j < nT, TermRecOkV c d j)
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j)
    (hRk : ∀ j < nF, dagF c d offF j 5 ≤ 10 ∧ dagF c d offF j 6 ≤ 10)
    (hi : i < nF) (ht : dagF c d offF i 0 = 8) :
    SatV c d nF offF i e fv ↔
      ∀ x, SatV c d nF offF (dagF c d offF i 1) (x ∷ e) fv := by
  by_cases hsr0 : dagF c d offF i 5 = 0
  · have hpr0 : dagF c d offF i 6 = 0 := (formStruct_sr_zero_iff_pr_zero hF i hi).mp hsr0
    obtain ⟨ha1_lt, hball, _⟩ := formStruct_sr_zero_ball hF hi ht hsr0
    set a1 := dagF c d offF i 1
    set fb_a1 := dagF c d offF a1 1
    set fb_a2 := dagF c d offF a1 2
    set fl_a1 := dagF c d offF fb_a1 1
    set fl_a2 := dagF c d offF fb_a1 2
    rcases hball with ⟨ht7a, hfb1_lt, hfb2_lt, ht5b, hfb2_sr, hfb2_pr, _, hfl2_lt, hfl1_t, hfl1_a, hfl2_pos⟩
    rw [satV_delta0 hi hsr0 hpr0, delta0Sat_ball hi hsr0 hpr0 ht]
    refine forall_congr' fun x => ?_
    rw [satV_or hF hRk (lt_trans ha1_lt hi) ht7a,
        satV_nlt hF hfb1_lt ht5b,
        satV_delta0 hfb2_lt hfb2_sr hfb2_pr]
    have htv1 : termValV c d (x ∷ e) fv fl_a1 = x := by
      rw [termValV_bvar hfl1_t, hfl1_a, nth_adjoin_zero]
    have htv2 : termValV c d (x ∷ e) fv fl_a2 = termValV c d (0 ∷ e) fv fl_a2 :=
      termValV_pos_indep hT fl_a2 hfl2_lt hfl2_pos x 0 e fv
    rw [htv1, htv2]
    exact imp_iff_not_or
  · have hsr_le10 : dagF c d offF i 5 ≤ ((9 : ℕ) : V) + 1 := by
      have h10 : ((9 : ℕ) : V) + 1 = 10 := by norm_num
      rw [h10]; exact (hRk i hi).1
    have hok := hF i hi; unfold FormStructOkV at hok
    have ⟨ha1_lt, hmp, hsr_eq⟩ :
        dagF c d offF i 1 < i ∧
        IsMaxV (dagF c d offF i 6) 1 (dagF c d offF (dagF c d offF i 1) 6) ∧
        dagF c d offF i 5 = dagF c d offF i 6 + 1 := by
      rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ |
          ⟨_, h1, _, _, ⟨_, h0, _⟩ | ⟨_, hm, heq⟩⟩ | ⟨h, _⟩
      all_goals try (rw [ht] at h; norm_num at h)
      · exact (hsr0 h0).elim
      · exact ⟨h1, hm, heq⟩
    have hpr_le9 : dagF c d offF i 6 ≤ ((9 : ℕ) : V) :=
      le_of_add_one_le (hsr_eq ▸ hsr_le10)
    have hpr_a1_le9 : dagF c d offF (dagF c d offF i 1) 6 ≤ ((9 : ℕ) : V) :=
      le_trans (isMaxV_le_right hmp) hpr_le9
    have h1_le_pr : (1 : V) ≤ dagF c d offF i 6 := isMaxV_le_left hmp
    have hpr_ne : dagF c d offF i 6 ≠ 0 :=
      fun h => by rw [h] at h1_le_pr; exact not_lt_of_ge h1_le_pr one_pos
    have hnok := hN i hi; unfold FormNegOkV at hnok
    rcases hnok with ⟨hneg_lt, _, _, hneg_sr, _, hncase⟩
    have ⟨hnt9, hna1⟩ :
        dagF c d offF (dagF c d offF i 4) 0 = 9 ∧
        dagF c d offF (dagF c d offF i 4) 1 = dagF c d offF (dagF c d offF i 1) 4 := by
      rcases hncase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hnt, _, h1'⟩ | ⟨h, _⟩
      all_goals try (rw [ht] at h; norm_num at h)
      exact ⟨hnt, h1'⟩
    have hall9 := sigSat_succ_all (k := 9) (c := c) (d := d) (nF := nF) (offF := offF)
      (e := e) (fv := fv) hi hsr_le10 hsr0 ht
    change SatV c d nF offF i e fv ↔ PiSat c d nF offF 9 i e fv at hall9
    rw [hall9]
    change (¬ SigSat c d nF offF 9 (dagF c d offF i 4) e fv) ↔ _
    have hneg_le9 : dagF c d offF (dagF c d offF i 4) 5 ≤ ((8 : ℕ) : V) + 1 := by
      have h9 : ((8 : ℕ) : V) + 1 = ((9 : ℕ) : V) := by norm_num
      rw [h9]; exact hneg_sr.trans_le hpr_le9
    have hex9 := sigSat_succ_exs (k := 8) (c := c) (d := d) (nF := nF) (offF := offF)
      (e := e) (fv := fv) hneg_lt hneg_le9 (hneg_sr ▸ hpr_ne) hnt9
    change SigSat c d nF offF 9 (dagF c d offF i 4) e fv ↔
      ∃ x, SigSat c d nF offF 9 (dagF c d offF (dagF c d offF i 4) 1) (x ∷ e) fv at hex9
    rw [hex9, hna1, not_exists]
    refine forall_congr' fun x => ?_
    exact ((sigSat_coherence hF hN 9).2.2 (dagF c d offF i 1) (lt_trans ha1_lt hi)
      hpr_a1_le9 (x ∷ e) fv).symm

private lemma satV_exs {c d nT nF offF i e fv : V}
    (hT : ∀ j < nT, TermRecOkV c d j)
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j)
    (hRk : ∀ j < nF, dagF c d offF j 5 ≤ 10 ∧ dagF c d offF j 6 ≤ 10)
    (hi : i < nF) (ht : dagF c d offF i 0 = 9) :
    SatV c d nF offF i e fv ↔
      ∃ x, SatV c d nF offF (dagF c d offF i 1) (x ∷ e) fv := by
  have hnok := hN i hi; unfold FormNegOkV at hnok
  rcases hnok with ⟨hneg_lt, _, _, _, _, hncase⟩
  have ⟨hnt8, ha1_lt, hna1⟩ :
      dagF c d offF (dagF c d offF i 4) 0 = 8 ∧
      dagF c d offF i 1 < nF ∧
      dagF c d offF (dagF c d offF i 4) 1 = dagF c d offF (dagF c d offF i 1) 4 := by
    rcases hncase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hnt, h1l, h1'⟩
    all_goals try (rw [ht] at h; norm_num at h)
    exact ⟨hnt, h1l, h1'⟩
  have h1 : SatV c d nF offF i e fv ↔ ¬ SatV c d nF offF (dagF c d offF i 4) e fv := by
    rw [satV_neg hF hN hRk hi, not_not]
  rw [h1, satV_all hT hF hN hRk hneg_lt hnt8, hna1]
  simp only [satV_neg hF hN hRk ha1_lt, not_forall, not_not]

private lemma satV_unwrapImp {c d nT nF offF idx p q e fv : V}
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j)
    (hRk : ∀ j < nF, dagF c d offF j 5 ≤ 10 ∧ dagF c d offF j 6 ≤ 10)
    (hu : UnwrapImpV c d nF offF idx p q) :
    p < nF ∧ q < nF ∧
    (SatV c d nF offF idx e fv ↔ (SatV c d nF offF p e fv → SatV c d nF offF q e fv)) := by
  rcases hu with ⟨hidx, ht7, ha1_lt, rfl, rfl⟩
  have hok := hF idx hidx; unfold FormStructOkV at hok
  have ha2_lt : dagF c d offF idx 2 < nF := by
    rcases hok.2.2 with ⟨h | h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨_, _, h2, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals try (rw [ht7] at h; norm_num at h)
    exact lt_trans h2 hidx
  have hnok := hN (dagF c d offF idx 1) ha1_lt
  refine ⟨hnok.1, ha2_lt, ?_⟩
  rw [satV_or hF hRk hidx ht7, satV_neg hF hN hRk ha1_lt]
  tauto

end StratifiedSat

/-! ### 3. Rewrite Soundness (`RwRecOkV_sound`) -/

section RewriteSound

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Environment relation for `kind = 0` (`subst0` at `depth` by value `tval`). -/
private def EnvSubst0 (depth tval e_dst e_src : V) : Prop :=
  (∀ k < depth, e_src.[k] = e_dst.[k]) ∧
  e_src.[depth] = tval ∧
  (∀ k, e_src.[depth + 1 + k] = e_dst.[depth + k])

/-- Environment relation for `kind = 1` (`substSucc` incrementing bound variable `#depth`). -/
private def EnvSubstSucc (depth e_dst e_src : V) : Prop :=
  e_src.[depth] = e_dst.[depth] + 1 ∧
  (∀ k, k ≠ depth → e_src.[k] = e_dst.[k])

/-- Environment agreement below `depth` (for `kind = 2` `fix` and `kind = 3` `bShift0`). -/
private def EnvAgreeLt (depth e_dst e_src : V) : Prop :=
  ∀ k < depth, e_src.[k] = e_dst.[k]

private lemma envSubst0_definable :
    𝚷ᴬ₁.Definable (fun w : Fin 4 → V => EnvSubst0 (w 0) (w 1) (w 2) (w 3)) := by
  unfold EnvSubst0
  definability

private lemma envSubstSucc_definable :
    𝚷ᴬ₁.DefinableRel₃ (EnvSubstSucc : V → V → V → Prop) := by
  unfold EnvSubstSucc
  definability

private lemma envAgreeLt_definable (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableRel₃ (EnvAgreeLt : V → V → V → Prop) := by
  unfold EnvAgreeLt
  definability

private lemma envSubst0_push {depth tval e_dst e_src x : V}
    (h : EnvSubst0 depth tval e_dst e_src) :
    EnvSubst0 (depth + 1) tval (x ∷ e_dst) (x ∷ e_src) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases zero_or_succ k with rfl | ⟨k', rfl⟩
    · simp [nth_adjoin_zero]
    · rw [nth_adjoin_succ, nth_adjoin_succ]
      exact h.1 k' (lt_of_add_lt_add_right hk)
  · rw [nth_adjoin_succ]; exact h.2.1
  · intro k
    have h1 : depth + 1 + 1 + k = (depth + 1 + k) + 1 := by ring
    have h2 : depth + 1 + k = (depth + k) + 1 := by ring
    show (x ∷ e_src).[depth + 1 + 1 + k] = (x ∷ e_dst).[depth + 1 + k]
    conv_lhs => rw [h1, nth_adjoin_succ]
    conv_rhs => rw [h2, nth_adjoin_succ]
    exact h.2.2 k

private lemma envSubst0_zero (tval e : V) :
    EnvSubst0 0 tval e (tval ∷ e) := by
  refine ⟨fun _ hk => (not_lt_zero hk).elim, nth_adjoin_zero tval e, fun k => ?_⟩
  have h1 : (0 : V) + 1 + k = k + 1 := by ring
  rw [h1, zero_add, nth_adjoin_succ]

private lemma envSubstSucc_push {depth e_dst e_src x : V}
    (h : EnvSubstSucc depth e_dst e_src) :
    EnvSubstSucc (depth + 1) (x ∷ e_dst) (x ∷ e_src) := by
  refine ⟨by rw [nth_adjoin_succ, nth_adjoin_succ]; exact h.1, ?_⟩
  intro k hk
  rcases zero_or_succ k with rfl | ⟨k', rfl⟩
  · simp [nth_adjoin_zero]
  · rw [nth_adjoin_succ, nth_adjoin_succ]
    exact h.2 k' (fun heq => hk (by rw [heq]))

private lemma envSubstSucc_zero (x e : V) :
    EnvSubstSucc 0 (x ∷ e) ((x + 1) ∷ e) := by
  refine ⟨by simp [nth_adjoin_zero], ?_⟩
  intro k hk
  rcases zero_or_succ k with rfl | ⟨k', rfl⟩
  · exact (hk rfl).elim
  · simp [nth_adjoin_succ]

private lemma envAgreeLt_push {depth e_dst e_src x : V}
    (h : EnvAgreeLt depth e_dst e_src) :
    EnvAgreeLt (depth + 1) (x ∷ e_dst) (x ∷ e_src) := by
  intro k hk
  rcases zero_or_succ k with rfl | ⟨k', rfl⟩
  · simp [nth_adjoin_zero]
  · rw [nth_adjoin_succ, nth_adjoin_succ]
    exact h k' (lt_of_add_lt_add_right hk)

private lemma envAgreeLt_zero (e_dst e_src : V) :
    EnvAgreeLt 0 e_dst e_src :=
  fun _ hk => (not_lt_zero hk).elim

private def RwTermSoundAt (c d offR e : V) : Prop :=
  dagR c d offR e 0 = 0 →
    (dagR c d offR e 1 = 0 → ∀ e_dst e_src fv,
      EnvSubst0 (dagR c d offR e 3) (termValV c d 0 fv (dagR c d offR e 2)) e_dst e_src →
        termValV c d e_dst fv (dagR c d offR e 5) = termValV c d e_src fv (dagR c d offR e 4)) ∧
    (dagR c d offR e 1 = 1 → ∀ e_dst e_src fv,
      EnvSubstSucc (dagR c d offR e 3) e_dst e_src →
        termValV c d e_dst fv (dagR c d offR e 5) = termValV c d e_src fv (dagR c d offR e 4)) ∧
    (dagR c d offR e 1 = 2 → ∀ e_dst e_src fv,
      EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
        termValV c d e_dst fv (dagR c d offR e 5) =
          termValV c d e_src (e_dst.[dagR c d offR e 3] ∷ fv) (dagR c d offR e 4)) ∧
    (dagR c d offR e 1 = 3 → ∀ e_dst e_src fv,
      EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
        termValV c d e_dst fv (dagR c d offR e 5) = termValV c d e_src fv (dagR c d offR e 4))

private def RwFormSoundAt (c d nF offF offR e : V) : Prop :=
  dagR c d offR e 0 = 1 →
    (dagR c d offR e 1 = 0 → ∀ e_dst e_src fv,
      EnvSubst0 (dagR c d offR e 3) (termValV c d 0 fv (dagR c d offR e 2)) e_dst e_src →
        (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
          SatV c d nF offF (dagR c d offR e 4) e_src fv)) ∧
    (dagR c d offR e 1 = 1 → ∀ e_dst e_src fv,
      EnvSubstSucc (dagR c d offR e 3) e_dst e_src →
        (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
          SatV c d nF offF (dagR c d offR e 4) e_src fv)) ∧
    (dagR c d offR e 1 = 2 → ∀ e_dst e_src fv,
      EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
        (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
          SatV c d nF offF (dagR c d offR e 4) e_src (e_dst.[dagR c d offR e 3] ∷ fv))) ∧
    (dagR c d offR e 1 = 3 → ∀ e_dst e_src fv,
      EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
        (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
          SatV c d nF offF (dagR c d offR e 4) e_src fv))

private lemma rwTermSoundAt_k0_definable (c d offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 0 → ∀ e_dst e_src fv,
        EnvSubst0 (dagR c d offR e 3) (termValV c d 0 fv (dagR c d offR e 2)) e_dst e_src →
          termValV c d e_dst fv (dagR c d offR e 5) = termValV c d e_src fv (dagR c d offR e 4)) := by
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  have : 𝚫ᴬ_[11].Definable (fun w : Fin 4 → V => EnvSubst0 (w 0) (w 1) (w 2) (w 3)) :=
    envSubst0_definable.of_lt (by dsimp; omega)
  definability

private lemma rwTermSoundAt_k1_definable (c d offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 1 → ∀ e_dst e_src fv,
        EnvSubstSucc (dagR c d offR e 3) e_dst e_src →
          termValV c d e_dst fv (dagR c d offR e 5) = termValV c d e_src fv (dagR c d offR e 4)) := by
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  have : 𝚫ᴬ_[11].DefinableRel₃ (EnvSubstSucc : V → V → V → Prop) :=
    envSubstSucc_definable.of_lt (by dsimp; omega)
  definability

private lemma rwTermSoundAt_k2_definable (c d offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 2 → ∀ e_dst e_src fv,
        EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
          termValV c d e_dst fv (dagR c d offR e 5) =
            termValV c d e_src (e_dst.[dagR c d offR e 3] ∷ fv) (dagR c d offR e 4)) := by
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  have : 𝚫ᴬ_[11].DefinableRel₃ (EnvAgreeLt : V → V → V → Prop) :=
    envAgreeLt_definable 𝚫 10
  have hbody : 𝚷ᴬ_[11].Definable (fun w : Fin 4 → V =>
      EnvAgreeLt (dagR c d offR (w 3) 3) (w 2) (w 1) →
        termValV c d (w 2) (w 0) (dagR c d offR (w 3) 5) =
          termValV c d (w 1) ((w 2).[dagR c d offR (w 3) 3] ∷ w 0) (dagR c d offR (w 3) 4)) := by
    apply Definable.imp (by definability)
    definability
  have hall : 𝚷ᴬ_[11].DefinablePred (fun e : V =>
      ∀ e_dst e_src fv, EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
        termValV c d e_dst fv (dagR c d offR e 5) =
          termValV c d e_src (e_dst.[dagR c d offR e 3] ∷ fv) (dagR c d offR e 4)) :=
    Definable.all (Definable.all (Definable.all hbody))
  exact Definable.imp (by definability) hall

private lemma rwTermSoundAt_k3_definable (c d offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 3 → ∀ e_dst e_src fv,
        EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
          termValV c d e_dst fv (dagR c d offR e 5) = termValV c d e_src fv (dagR c d offR e 4)) := by
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  have : 𝚫ᴬ_[11].DefinableRel₃ (EnvAgreeLt : V → V → V → Prop) :=
    envAgreeLt_definable 𝚫 10
  definability

private lemma rwTermSoundAt_definable (c d offR : V) :
    𝚷ᴬ_[11].DefinablePred (RwTermSoundAt c d offR : V → Prop) := by
  unfold RwTermSoundAt
  exact Definable.imp (by definability)
    (Definable.and (rwTermSoundAt_k0_definable c d offR)
      (Definable.and (rwTermSoundAt_k1_definable c d offR)
        (Definable.and (rwTermSoundAt_k2_definable c d offR)
          (rwTermSoundAt_k3_definable c d offR))))

private lemma rwFormSoundAt_k0_definable (c d nF offF offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 0 → ∀ e_dst e_src fv,
        EnvSubst0 (dagR c d offR e 3) (termValV c d 0 fv (dagR c d offR e 2)) e_dst e_src →
          (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
            SatV c d nF offF (dagR c d offR e 4) e_src fv)) := by
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  have : 𝚫ᴬ_[11].Definable (fun w : Fin 4 → V => EnvSubst0 (w 0) (w 1) (w 2) (w 3)) :=
    envSubst0_definable.of_lt (by dsimp; omega)
  have : 𝚫ᴬ_[11].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
    (satV_definable c d nF offF).of_lt (by dsimp; omega)
  definability

private lemma rwFormSoundAt_k1_definable (c d nF offF offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 1 → ∀ e_dst e_src fv,
        EnvSubstSucc (dagR c d offR e 3) e_dst e_src →
          (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
            SatV c d nF offF (dagR c d offR e 4) e_src fv)) := by
  have : 𝚫ᴬ_[11].DefinableRel₃ (EnvSubstSucc : V → V → V → Prop) :=
    envSubstSucc_definable.of_lt (by dsimp; omega)
  have : 𝚫ᴬ_[11].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
    (satV_definable c d nF offF).of_lt (by dsimp; omega)
  definability

private lemma rwFormSoundAt_k2_definable (c d nF offF offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 2 → ∀ e_dst e_src fv,
        EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
          (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
            SatV c d nF offF (dagR c d offR e 4) e_src (e_dst.[dagR c d offR e 3] ∷ fv))) := by
  have : 𝚫ᴬ_[11].DefinableRel₃ (EnvAgreeLt : V → V → V → Prop) :=
    envAgreeLt_definable 𝚫 10
  have : 𝚫ᴬ_[11].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
    (satV_definable c d nF offF).of_lt (by dsimp; omega)
  have hbody : 𝚷ᴬ_[11].Definable (fun w : Fin 4 → V =>
      EnvAgreeLt (dagR c d offR (w 3) 3) (w 2) (w 1) →
        (SatV c d nF offF (dagR c d offR (w 3) 5) (w 2) (w 0) ↔
          SatV c d nF offF (dagR c d offR (w 3) 4) (w 1) ((w 2).[dagR c d offR (w 3) 3] ∷ w 0))) := by
    apply Definable.imp (by definability)
    have himp1 : 𝚷ᴬ_[11].Definable (fun w : Fin 4 → V =>
        SatV c d nF offF (dagR c d offR (w 3) 5) (w 2) (w 0) →
          SatV c d nF offF (dagR c d offR (w 3) 4) (w 1) ((w 2).[dagR c d offR (w 3) 3] ∷ w 0)) := by
      definability
    have himp2 : 𝚷ᴬ_[11].Definable (fun w : Fin 4 → V =>
        SatV c d nF offF (dagR c d offR (w 3) 4) (w 1) ((w 2).[dagR c d offR (w 3) 3] ∷ w 0) →
          SatV c d nF offF (dagR c d offR (w 3) 5) (w 2) (w 0)) := by
      definability
    exact (Definable.and himp1 himp2).of_iff fun _ => iff_iff_implies_and_implies
  have hall : 𝚷ᴬ_[11].DefinablePred (fun e : V =>
      ∀ e_dst e_src fv, EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
        (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
          SatV c d nF offF (dagR c d offR e 4) e_src (e_dst.[dagR c d offR e 3] ∷ fv))) :=
    Definable.all (Definable.all (Definable.all hbody))
  exact Definable.imp (by definability) hall

private lemma rwFormSoundAt_k3_definable (c d nF offF offR : V) :
    𝚷ᴬ_[11].DefinablePred (fun e : V =>
      dagR c d offR e 1 = 3 → ∀ e_dst e_src fv,
        EnvAgreeLt (dagR c d offR e 3) e_dst e_src →
          (SatV c d nF offF (dagR c d offR e 5) e_dst fv ↔
            SatV c d nF offF (dagR c d offR e 4) e_src fv)) := by
  have : 𝚫ᴬ_[11].DefinableRel₃ (EnvAgreeLt : V → V → V → Prop) :=
    envAgreeLt_definable 𝚫 10
  have : 𝚫ᴬ_[11].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
    (satV_definable c d nF offF).of_lt (by dsimp; omega)
  definability

private lemma rwFormSoundAt_definable (c d nF offF offR : V) :
    𝚷ᴬ_[11].DefinablePred (RwFormSoundAt c d nF offF offR : V → Prop) := by
  unfold RwFormSoundAt
  exact Definable.imp (by definability)
    (Definable.and (rwFormSoundAt_k0_definable c d nF offF offR)
      (Definable.and (rwFormSoundAt_k1_definable c d nF offF offR)
        (Definable.and (rwFormSoundAt_k2_definable c d nF offF offR)
          (rwFormSoundAt_k3_definable c d nF offF offR))))

/-- Semantic soundness of all four rewrite witness kinds (`subst0`, `substSucc`, `fix`, `bShift0`). -/
private lemma rwRecOkV_sound {c d nT nF nR offF offR : V}
    (hT : ∀ j < nT, TermRecOkV c d j)
    (hF : ∀ j < nF, FormStructOkV c d nT nF offF j)
    (hN : ∀ j < nF, FormNegOkV c d nF offF j)
    (hRk : ∀ j < nF, dagF c d offF j 5 ≤ 10 ∧ dagF c d offF j 6 ≤ 10)
    (hR : ∀ e < nR, RwRecOkV c d nT nF offF offR e) :
    ∀ e < nR, RwTermSoundAt c d offR e ∧ RwFormSoundAt c d nF offF offR e := by
  have hTdef := rwTermSoundAt_definable c d offR
  have hFdef := rwFormSoundAt_definable c d nF offF offR
  refine pa_order_induction 𝚷 11
    (P := fun e => e < nR → RwTermSoundAt c d offR e ∧ RwFormSoundAt c d nF offF offR e)
    (Definable.imp (by definability) (Definable.and hTdef hFdef)) ?_
  intro e ih he
  have hok := hR e he
  unfold RwRecOkV at hok
  rcases hok with ⟨_, _, htIdxOk, hTermCase | hFormCase⟩
  · -- Term rewrite case (`isForm = 0`)
    rcases hTermCase with ⟨his0, hsrc_lt, hdst_lt, htcase⟩
    refine ⟨fun _ => ?_, fun his1 => by rw [his0] at his1; exact (_root_.zero_ne_one his1).elim⟩
    have hbin_children : ∀ {t : V}, (dagT c d t 0 = 4 ∨ dagT c d t 0 = 5) → t < nT →
        dagT c d t 1 < t ∧ dagT c d t 2 < t := by
      intro t ht hlt
      have htok := hT t hlt; unfold TermRecOkV at htok
      rcases htok with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
      · rcases ht with ht' | ht' <;> rw [ht'] at h <;> norm_num at h
      · rcases ht with ht' | ht' <;> rw [ht'] at h <;> norm_num at h
      · rcases ht with ht' | ht' <;> rw [ht'] at h <;> norm_num at h
      · rcases ht with ht' | ht' <;> rw [ht'] at h <;> norm_num at h
      · exact ⟨h1, h2⟩
    rcases htcase with ⟨ht0 | ht1, _, _, htd⟩ | ⟨ht2, _, _, hvar⟩ | ⟨ht3, _, _, hfvar⟩ |
        ⟨ht4 | ht5, htd, hc1_lt, hc2_lt, hcm1, hcm2⟩
    · -- `0` or `1`
      refine ⟨fun _ e_dst e_src fv _ => by rw [termValV_zero (htd.trans ht0), termValV_zero ht0],
              fun _ e_dst e_src fv _ => by rw [termValV_zero (htd.trans ht0), termValV_zero ht0],
              fun _ e_dst e_src fv _ => by rw [termValV_zero (htd.trans ht0), termValV_zero ht0],
              fun _ e_dst e_src fv _ => by rw [termValV_zero (htd.trans ht0), termValV_zero ht0]⟩
    · refine ⟨fun _ e_dst e_src fv _ => by rw [termValV_one (htd.trans ht1), termValV_one ht1],
              fun _ e_dst e_src fv _ => by rw [termValV_one (htd.trans ht1), termValV_one ht1],
              fun _ e_dst e_src fv _ => by rw [termValV_one (htd.trans ht1), termValV_one ht1],
              fun _ e_dst e_src fv _ => by rw [termValV_one (htd.trans ht1), termValV_one ht1]⟩
    · -- Bound variable `#ts_a1`
      refine ⟨fun hk0 e_dst e_src fv henv => ?_,
              fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_,
              fun hk3 e_dst e_src fv henv => ?_⟩
      · rcases hvar with ⟨_, ⟨hlt, htd2, hta1⟩ | ⟨heq, hdst_eq⟩ | ⟨hgt, htd2, hta1⟩⟩ |
            ⟨hk, _⟩ | ⟨hk | hk, _⟩
        · rw [termValV_bvar htd2, termValV_bvar ht2, hta1]; exact (henv.1 _ hlt).symm
        · rw [hdst_eq, termValV_bvar ht2, heq, henv.2.1]
          rcases htIdxOk with ⟨_, htIdx_lt, hmb0⟩ | ⟨hne, _⟩
          · exact termValV_env_congr hT _ htIdx_lt e_dst 0 fv
              (fun _ hk => by rw [hmb0] at hk; exact (not_lt_zero hk).elim)
          · exact (hne hk0).elim
        · rw [termValV_bvar htd2, termValV_bvar ht2]
          have hle : dagR c d offR e 3 ≤ dagT c d (dagR c d offR e 5) 1 :=
            lt_succ_iff_le.mp (hta1 ▸ hgt)
          set k := dagT c d (dagR c d offR e 5) 1 - dagR c d offR e 3
          have hadd : dagR c d offR e 3 + k = dagT c d (dagR c d offR e 5) 1 :=
            add_tsub_self_of_le hle
          have hadd1 : dagR c d offR e 3 + 1 + k = dagT c d (dagR c d offR e 4) 1 := by
            rw [← hta1, ← hadd]; ring
          have hk' := henv.2.2 k
          rw [hadd1, hadd] at hk'
          exact hk'.symm
        · rw [hk0] at hk; norm_num at hk
        · rw [hk0] at hk; norm_num at hk
        · rw [hk0] at hk; norm_num at hk
      · rcases hvar with ⟨hk, _⟩ |
            ⟨_, ⟨heq, htd4, _, _, hta1_2, hta1_d, hta2_1⟩ | ⟨hne, htd2, hta1⟩⟩ |
            ⟨hk | hk, _⟩
        · rw [hk1] at hk; norm_num at hk
        · have ⟨h1_lt, h2_lt⟩ := hbin_children (Or.inl htd4) hdst_lt
          rw [termValV_add htd4 h1_lt h2_lt, termValV_bvar hta1_2, hta1_d,
              termValV_one hta2_1, termValV_bvar ht2, heq, henv.1]
        · rw [termValV_bvar htd2, termValV_bvar ht2, hta1]; exact (henv.2 _ hne).symm
        · rw [hk1] at hk; norm_num at hk
        · rw [hk1] at hk; norm_num at hk
      · rcases hvar with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, hlt, htd2, hta1⟩
        · rw [hk2] at hk; norm_num at hk
        · rw [hk2] at hk; norm_num at hk
        · rw [termValV_bvar htd2, termValV_bvar ht2, hta1]; exact (henv _ hlt).symm
      · rcases hvar with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, hlt, htd2, hta1⟩
        · rw [hk3] at hk; norm_num at hk
        · rw [hk3] at hk; norm_num at hk
        · rw [termValV_bvar htd2, termValV_bvar ht2, hta1]; exact (henv _ hlt).symm
    · -- Free variable `&ts_a1`
      refine ⟨fun hk0 e_dst e_src fv _ => ?_,
              fun hk1 e_dst e_src fv _ => ?_,
              fun hk2 e_dst e_src fv _ => ?_,
              fun hk3 e_dst e_src fv _ => ?_⟩
      · rcases hfvar with ⟨hk, _⟩ | ⟨_, htd3, hta1⟩
        · rw [hk0] at hk; norm_num at hk
        · rw [termValV_fvar htd3, termValV_fvar ht3, hta1]
      · rcases hfvar with ⟨hk, _⟩ | ⟨_, htd3, hta1⟩
        · rw [hk1] at hk; norm_num at hk
        · rw [termValV_fvar htd3, termValV_fvar ht3, hta1]
      · rcases hfvar with ⟨_, ⟨h0, htd2, hta1⟩ | ⟨hne, htd3, hta1⟩⟩ | ⟨hne, _⟩
        · rw [termValV_bvar htd2, hta1, termValV_fvar ht3, h0, nth_adjoin_zero]
        · rw [termValV_fvar htd3, termValV_fvar ht3, ← hta1, nth_adjoin_succ]
        · exact (hne hk2).elim
      · rcases hfvar with ⟨hk, _⟩ | ⟨_, htd3, hta1⟩
        · rw [hk3] at hk; norm_num at hk
        · rw [termValV_fvar htd3, termValV_fvar ht3, hta1]
    · -- Addition (`tag = 4`)
      have ⟨hs1, hs2⟩ := hbin_children (Or.inl ht4) hsrc_lt
      have ⟨hd1, hd2⟩ := hbin_children (Or.inl (htd.trans ht4)) hdst_lt
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).1 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).1 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_,
              fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_,
              fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [termValV_add (htd.trans ht4) hd1 hd2, termValV_add ht4 hs1 hs2]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [termValV_add (htd.trans ht4) hd1 hd2, termValV_add ht4 hs1 hs2]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [termValV_add (htd.trans ht4) hd1 hd2, termValV_add ht4 hs1 hs2]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; rw [v1, v2]
      · rw [termValV_add (htd.trans ht4) hd1 hd2, termValV_add ht4 hs1 hs2]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
    · -- Multiplication (`tag = 5`)
      have ⟨hs1, hs2⟩ := hbin_children (Or.inr ht5) hsrc_lt
      have ⟨hd1, hd2⟩ := hbin_children (Or.inr (htd.trans ht5)) hdst_lt
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).1 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).1 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_,
              fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_,
              fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [termValV_mul (htd.trans ht5) hd1 hd2, termValV_mul ht5 hs1 hs2]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [termValV_mul (htd.trans ht5) hd1 hd2, termValV_mul ht5 hs1 hs2]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [termValV_mul (htd.trans ht5) hd1 hd2, termValV_mul ht5 hs1 hs2]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; rw [v1, v2]
      · rw [termValV_mul (htd.trans ht5) hd1 hd2, termValV_mul ht5 hs1 hs2]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
  · -- Formula rewrite case (`isForm = 1`)
    rcases hFormCase with ⟨his1, hsrc_lt, hdst_lt, _, hfd_tag, hfcase⟩
    refine ⟨fun his0 => by rw [his1] at his0; exact (_root_.one_ne_zero his0).elim, fun _ => ?_⟩
    rcases hfcase with ⟨ht0 | ht1, _, _⟩ |
        ⟨ht2 | ht3 | ht4 | ht5, hc1_lt, hc2_lt, hcm1, hcm2⟩ |
        ⟨ht6 | ht7, hc1_lt, hc2_lt, hcm1, hcm2⟩ |
        ⟨ht8 | ht9, hc1_lt, _, hcm1⟩
    · -- `⊤`
      refine ⟨fun _ e_dst e_src fv _ => ⟨fun _ => satV_verum hF hsrc_lt ht0, fun _ => satV_verum hF hdst_lt (hfd_tag.trans ht0)⟩,
              fun _ e_dst e_src fv _ => ⟨fun _ => satV_verum hF hsrc_lt ht0, fun _ => satV_verum hF hdst_lt (hfd_tag.trans ht0)⟩,
              fun _ e_dst e_src fv _ => ⟨fun _ => satV_verum hF hsrc_lt ht0, fun _ => satV_verum hF hdst_lt (hfd_tag.trans ht0)⟩,
              fun _ e_dst e_src fv _ => ⟨fun _ => satV_verum hF hsrc_lt ht0, fun _ => satV_verum hF hdst_lt (hfd_tag.trans ht0)⟩⟩
    · -- `⊥`
      refine ⟨fun _ e_dst e_src fv _ => ⟨fun h => (satV_falsum hF hdst_lt (hfd_tag.trans ht1) h).elim, fun h => (satV_falsum hF hsrc_lt ht1 h).elim⟩,
              fun _ e_dst e_src fv _ => ⟨fun h => (satV_falsum hF hdst_lt (hfd_tag.trans ht1) h).elim, fun h => (satV_falsum hF hsrc_lt ht1 h).elim⟩,
              fun _ e_dst e_src fv _ => ⟨fun h => (satV_falsum hF hdst_lt (hfd_tag.trans ht1) h).elim, fun h => (satV_falsum hF hsrc_lt ht1 h).elim⟩,
              fun _ e_dst e_src fv _ => ⟨fun h => (satV_falsum hF hdst_lt (hfd_tag.trans ht1) h).elim, fun h => (satV_falsum hF hsrc_lt ht1 h).elim⟩⟩
    · -- `=`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).1 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).1 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_eq hF hdst_lt (hfd_tag.trans ht2), satV_eq hF hsrc_lt ht2]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_eq hF hdst_lt (hfd_tag.trans ht2), satV_eq hF hsrc_lt ht2]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_eq hF hdst_lt (hfd_tag.trans ht2), satV_eq hF hsrc_lt ht2]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; rw [v1, v2]
      · rw [satV_eq hF hdst_lt (hfd_tag.trans ht2), satV_eq hF hsrc_lt ht2]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
    · -- `≠`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).1 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).1 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_neq hF hdst_lt (hfd_tag.trans ht3), satV_neq hF hsrc_lt ht3]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_neq hF hdst_lt (hfd_tag.trans ht3), satV_neq hF hsrc_lt ht3]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_neq hF hdst_lt (hfd_tag.trans ht3), satV_neq hF hsrc_lt ht3]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; rw [v1, v2]
      · rw [satV_neq hF hdst_lt (hfd_tag.trans ht3), satV_neq hF hsrc_lt ht3]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
    · -- `<`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).1 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).1 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_lt hF hdst_lt (hfd_tag.trans ht4), satV_lt hF hsrc_lt ht4]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_lt hF hdst_lt (hfd_tag.trans ht4), satV_lt hF hsrc_lt ht4]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_lt hF hdst_lt (hfd_tag.trans ht4), satV_lt hF hsrc_lt ht4]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; rw [v1, v2]
      · rw [satV_lt hF hdst_lt (hfd_tag.trans ht4), satV_lt hF hsrc_lt ht4]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
    · -- `≮`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).1 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).1 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_nlt hF hdst_lt (hfd_tag.trans ht5), satV_nlt hF hsrc_lt ht5]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_nlt hF hdst_lt (hfd_tag.trans ht5), satV_nlt hF hsrc_lt ht5]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
      · rw [satV_nlt hF hdst_lt (hfd_tag.trans ht5), satV_nlt hF hsrc_lt ht5]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; rw [v1, v2]
      · rw [satV_nlt hF hdst_lt (hfd_tag.trans ht5), satV_nlt hF hsrc_lt ht5]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; rw [v1, v2]
    · -- `⋏`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).2 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).2 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_and hF hRk hdst_lt (hfd_tag.trans ht6), satV_and hF hRk hsrc_lt ht6]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; exact and_congr v1 v2
      · rw [satV_and hF hRk hdst_lt (hfd_tag.trans ht6), satV_and hF hRk hsrc_lt ht6]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; exact and_congr v1 v2
      · rw [satV_and hF hRk hdst_lt (hfd_tag.trans ht6), satV_and hF hRk hsrc_lt ht6]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; exact and_congr v1 v2
      · rw [satV_and hF hRk hdst_lt (hfd_tag.trans ht6), satV_and hF hRk hsrc_lt ht6]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; exact and_congr v1 v2
    · -- `⋎`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).2 hcm1.1
      have ih2 := (ih _ hc2_lt (lt_trans hc2_lt he)).2 hcm2.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      rcases hcm2 with ⟨_, hk2', ht2', hd2', hs2', hdst2'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_or hF hRk hdst_lt (hfd_tag.trans ht7), satV_or hF hRk hsrc_lt ht7]
        have v1 := ih1.1 (hk1'.trans hk0) e_dst e_src fv (by rwa [hd1', ht1'])
        have v2 := ih2.1 (hk2'.trans hk0) e_dst e_src fv (by rwa [hd2', ht2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; exact or_congr v1 v2
      · rw [satV_or hF hRk hdst_lt (hfd_tag.trans ht7), satV_or hF hRk hsrc_lt ht7]
        have v1 := ih1.2.1 (hk1'.trans hk1) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.1 (hk2'.trans hk1) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; exact or_congr v1 v2
      · rw [satV_or hF hRk hdst_lt (hfd_tag.trans ht7), satV_or hF hRk hsrc_lt ht7]
        have v1 := ih1.2.2.1 (hk1'.trans hk2) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.1 (hk2'.trans hk2) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1', hd1'] at v1; rw [hdst2', hs2', hd2'] at v2; exact or_congr v1 v2
      · rw [satV_or hF hRk hdst_lt (hfd_tag.trans ht7), satV_or hF hRk hsrc_lt ht7]
        have v1 := ih1.2.2.2 (hk1'.trans hk3) e_dst e_src fv (by rwa [hd1'])
        have v2 := ih2.2.2.2 (hk2'.trans hk3) e_dst e_src fv (by rwa [hd2'])
        rw [hdst1', hs1'] at v1; rw [hdst2', hs2'] at v2; exact or_congr v1 v2
    · -- `∀¹`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).2 hcm1.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_all hT hF hN hRk hdst_lt (hfd_tag.trans ht8), satV_all hT hF hN hRk hsrc_lt ht8]
        refine forall_congr' fun x => ?_
        have v1 := ih1.1 (hk1'.trans hk0) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1', ht1']; exact envSubst0_push henv)
        rwa [hdst1', hs1'] at v1
      · rw [satV_all hT hF hN hRk hdst_lt (hfd_tag.trans ht8), satV_all hT hF hN hRk hsrc_lt ht8]
        refine forall_congr' fun x => ?_
        have v1 := ih1.2.1 (hk1'.trans hk1) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1']; exact envSubstSucc_push henv)
        rwa [hdst1', hs1'] at v1
      · rw [satV_all hT hF hN hRk hdst_lt (hfd_tag.trans ht8), satV_all hT hF hN hRk hsrc_lt ht8]
        refine forall_congr' fun x => ?_
        have v1 := ih1.2.2.1 (hk1'.trans hk2) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1']; exact envAgreeLt_push henv)
        rw [hdst1', hs1', hd1', nth_adjoin_succ] at v1
        exact v1
      · rw [satV_all hT hF hN hRk hdst_lt (hfd_tag.trans ht8), satV_all hT hF hN hRk hsrc_lt ht8]
        refine forall_congr' fun x => ?_
        have v1 := ih1.2.2.2 (hk1'.trans hk3) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1']; exact envAgreeLt_push henv)
        rwa [hdst1', hs1'] at v1
    · -- `∃¹`
      have ih1 := (ih _ hc1_lt (lt_trans hc1_lt he)).2 hcm1.1
      rcases hcm1 with ⟨_, hk1', ht1', hd1', hs1', hdst1'⟩
      refine ⟨fun hk0 e_dst e_src fv henv => ?_, fun hk1 e_dst e_src fv henv => ?_,
              fun hk2 e_dst e_src fv henv => ?_, fun hk3 e_dst e_src fv henv => ?_⟩
      · rw [satV_exs hT hF hN hRk hdst_lt (hfd_tag.trans ht9), satV_exs hT hF hN hRk hsrc_lt ht9]
        refine exists_congr fun x => ?_
        have v1 := ih1.1 (hk1'.trans hk0) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1', ht1']; exact envSubst0_push henv)
        rwa [hdst1', hs1'] at v1
      · rw [satV_exs hT hF hN hRk hdst_lt (hfd_tag.trans ht9), satV_exs hT hF hN hRk hsrc_lt ht9]
        refine exists_congr fun x => ?_
        have v1 := ih1.2.1 (hk1'.trans hk1) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1']; exact envSubstSucc_push henv)
        rwa [hdst1', hs1'] at v1
      · rw [satV_exs hT hF hN hRk hdst_lt (hfd_tag.trans ht9), satV_exs hT hF hN hRk hsrc_lt ht9]
        refine exists_congr fun x => ?_
        have v1 := ih1.2.2.1 (hk1'.trans hk2) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1']; exact envAgreeLt_push henv)
        rw [hdst1', hs1', hd1', nth_adjoin_succ] at v1
        exact v1
      · rw [satV_exs hT hF hN hRk hdst_lt (hfd_tag.trans ht9), satV_exs hT hF hN hRk hsrc_lt ht9]
        refine exists_congr fun x => ?_
        have v1 := ih1.2.2.2 (hk1'.trans hk3) (x ∷ e_dst) (x ∷ e_src) fv
          (by rw [hd1']; exact envAgreeLt_push henv)
        rwa [hdst1', hs1'] at v1

end RewriteSound

/-! ### 4. Horner Suffix-Code Extraction & Polish Parse Soundness -/

section HornerAndParse

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private lemma parseRecOkV_tok_lt_17 {c d nT nF nP offF offP j : V}
    (h : ParseRecOkV c d nT nF nP offF offP j) : dagP c d offP j 0 < 17 := by
  unfold ParseRecOkV at h
  rcases h.2.2 with ⟨_, _, ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht | ht, _⟩⟩ |
      ⟨_, _, ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht | ht | ht | ht, _⟩ | ⟨ht | ht, _⟩ | ⟨ht | ht, _⟩⟩
  all_goals rw [ht]; norm_num

private lemma parseRecOkV_tok_lt_32 {c d nT nF nP offF offP j : V}
    (h : ParseRecOkV c d nT nF nP offF offP j) : dagP c d offP j 0 < 32 :=
  lt_trans (parseRecOkV_tok_lt_17 h) (by norm_num)

/-- Token sequence match at parse table offset `j`: `parse[j + r].tok = ts[r]` for all `r < ts.length`. -/
private def TokSegMatch (c d offP j : V) (ts : List ℕ) : Prop :=
  ∀ (r : ℕ) (hr : r < ts.length), dagP c d offP (j + (r : V)) 0 = (ts[r] : V)

private lemma tokSegMatch_head {c d offP j : V} {t : ℕ} {ts : List ℕ}
    (h : TokSegMatch c d offP j (t :: ts)) : dagP c d offP j 0 = (t : V) := by
  simpa using h 0 (Nat.zero_lt_succ ts.length)

private lemma tokSegMatch_tail {c d offP j : V} {t : ℕ} {ts : List ℕ}
    (h : TokSegMatch c d offP j (t :: ts)) : TokSegMatch c d offP (j + 1) ts := by
  intro r hr
  have h1 : (j + 1) + (r : V) = j + ((r + 1 : ℕ) : V) := by simp; ring
  rw [h1]
  simpa using h (r + 1) (Nat.succ_lt_succ hr)

private lemma tokSegMatch_append_left {c d offP j : V} {ts₁ ts₂ : List ℕ}
    (h : TokSegMatch c d offP j (ts₁ ++ ts₂)) : TokSegMatch c d offP j ts₁ := by
  intro r hr
  have h2 := h r (by simp; omega)
  rwa [List.getElem_append_left hr] at h2

private lemma tokSegMatch_append_right {c d offP j : V} {ts₁ ts₂ : List ℕ}
    (h : TokSegMatch c d offP j (ts₁ ++ ts₂)) :
    TokSegMatch c d offP (j + (ts₁.length : V)) ts₂ := by
  intro r hr
  have h1 : j + (ts₁.length : V) + (r : V) = j + ((ts₁.length + r : ℕ) : V) := by simp; ring
  rw [h1]
  have h2 := h (ts₁.length + r) (by simp; omega)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at h2
  simpa using h2

private lemma horner_extract_std {c d nT nF nP offF offP offH offD offPow : V}
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j)
    (hH : ∀ j < nP, HornerOkV c d offP offH offD offPow j) :
    ∀ (ts : List ℕ), (∀ t ∈ ts, t < 32) →
      ∀ j : V, j + (ts.length : V) ≤ nP →
        dagH c d offH j = (encodeTokens ts : V) +
          dagP32 c d offPow (ts.length : V) * dagH c d offH (j + (ts.length : V)) →
        TokSegMatch c d offP j ts := by
  intro ts
  induction ts with
  | nil =>
    intro _ j _ _ r hr; simp at hr
  | cons t ts ih =>
    intro hlt32 j hjle hH_eq r hr
    have ht32 : (t : V) < 32 := by exact_mod_cast (hlt32 t (List.mem_cons_self ..))
    have hlen_cast : (((t :: ts).length : ℕ) : V) = (ts.length : V) + 1 := by simp
    have hj_lt : j < nP := by
      have h1 : j < j + ((ts.length : V) + 1) := by simp
      exact lt_of_lt_of_le (hlen_cast ▸ h1) hjle
    have hlen_lt : (ts.length : V) < nP := by
      have h1 : (ts.length : V) < (ts.length : V) + 1 := lt_add_one _
      have h2 : (ts.length : V) + 1 ≤ j + ((ts.length : V) + 1) := le_add_self
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (hlen_cast ▸ hjle)
    have hHj := (hH j hj_lt).1
    have hPow := (hH (ts.length : V) hlen_lt).2.2
    have henc : ((encodeTokens (t :: ts) : ℕ) : V) = (t : V) + 32 * (encodeTokens ts : V) := by
      simp [encodeTokens, TOK_BASE]
    have hshift : j + (((t :: ts).length : ℕ) : V) = (j + 1) + (ts.length : V) := by
      rw [hlen_cast]; ring
    have heq' : dagP c d offP j 0 + 32 * dagH c d offH (j + 1) =
        (t : V) + 32 * ((encodeTokens ts : V) +
          dagP32 c d offPow (ts.length : V) * dagH c d offH ((j + 1) + (ts.length : V))) := by
      rw [← hHj, hH_eq, henc, hlen_cast, hPow, ← hlen_cast, hshift]
      ring
    have ⟨htok0, hH_next⟩ := mod32_unique (parseRecOkV_tok_lt_32 (hP j hj_lt)) ht32 heq'
    cases r with
    | zero => simpa using htok0
    | succ r' =>
      have hj1_le : (j + 1) + (ts.length : V) ≤ nP := by rwa [← hshift]
      have hidx : j + ((r' + 1 : ℕ) : V) = (j + 1) + (r' : V) := by simp; ring
      rw [hidx]
      exact ih (fun x hx => hlt32 x (List.mem_cons_of_mem t hx)) (j + 1) hj1_le hH_next
        r' (Nat.lt_of_succ_lt_succ hr)

/-- Agreement between a standard environment `Fin n → V` and an HFS vector `e : V`. -/
private def EnvMatches {n : ℕ} (e_fn : Fin n → V) (e : V) : Prop :=
  ∀ k : Fin n, e.[(k.val : V)] = e_fn k

private lemma envMatches_nil : EnvMatches (![] : Fin 0 → V) (0 : V) :=
  fun k => Fin.elim0 k

private lemma envMatches_cons {n : ℕ} {e_fn : Fin n → V} {e : V}
    (h : EnvMatches e_fn e) (x : V) :
    EnvMatches (x :> e_fn) (x ∷ e) := by
  intro k
  refine Fin.cases ?_ ?_ k
  · simp [nth_adjoin_zero]
  · intro k'
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, nth_adjoin_succ, Matrix.cons_val_succ]
    exact h k'

private lemma parse_bvar_std {c d nT nF nP offF offP : V}
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j) :
    ∀ (k : ℕ) (j : V),
      j + ((toksOfBvar k).length : V) ≤ nP →
      TokSegMatch c d offP j (toksOfBvar k) →
      dagP c d offP j 3 = 0 →
      dagP c d offP j 1 = j + ((toksOfBvar k).length : V) ∧
      dagP c d offP j 2 < nT ∧
      dagT c d (dagP c d offP j 2) 0 = 2 ∧
      dagT c d (dagP c d offP j 2) 1 = (k : V) := by
  intro k
  induction k with
  | zero =>
    intro j hjle htoks his0
    have hlen : (toksOfBvar 0).length = 1 := rfl
    have hj_lt : j < nP := lt_of_lt_of_le (by simp [hlen]) hjle
    have ht5 : dagP c d offP j 0 = 5 := by
      have hhd := tokSegMatch_head (t := TOK_BVAR0) (ts := []) htoks
      simpa [TOK_BVAR0] using hhd
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hend, htn2, hta1⟩ | ⟨h, _⟩ | ⟨h | h, _⟩⟩ | ⟨his1, _⟩
    all_goals try (rw [ht5] at h; norm_num at h)
    · exact ⟨by simpa [hlen] using hend, hn_lt, htn2, by simpa using hta1⟩
    · rw [his0] at his1; exact (_root_.zero_ne_one his1).elim
  | succ k ih =>
    intro j hjle htoks his0
    have hlen_v : (((toksOfBvar (k + 1)).length : ℕ) : V) = ((toksOfBvar k).length : V) + 1 := by
      simp [toksOfBvar]
    have hj_lt : j < nP := by
      have h1 : j < j + (((toksOfBvar k).length : V) + 1) := by simp
      exact lt_of_lt_of_le (hlen_v ▸ h1) hjle
    have ht6 : dagP c d offP j 0 = 6 := by
      have hhd := tokSegMatch_head (t := TOK_BVARS) (ts := toksOfBvar k) htoks
      simpa [TOK_BVARS] using hhd
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, his0', hend, htn2, _, _, hta1⟩ | ⟨h | h, _⟩⟩ | ⟨his1, _⟩
    all_goals try (rw [ht6] at h; norm_num at h)
    · have hj1_le : (j + 1) + ((toksOfBvar k).length : V) ≤ nP := by
        have h1 : (j + 1) + ((toksOfBvar k).length : V) = j + ((toksOfBvar (k + 1)).length : V) := by
          rw [hlen_v]; ring
        rwa [h1]
      have ⟨hend', _, _, hta1'⟩ := ih (j + 1) hj1_le
        (tokSegMatch_tail (t := TOK_BVARS) (ts := toksOfBvar k) htoks) his0'
      refine ⟨by rw [hend, hend', hlen_v]; ring, hn_lt, htn2, ?_⟩
      rw [hta1, hta1']; simp
    · rw [his0] at his1; exact (_root_.zero_ne_one his1).elim

private lemma parse_term_std {c d nT nF nP offF offP : V}
    (hT : ∀ i < nT, TermRecOkV c d i)
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j) :
    ∀ {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) (j : V),
      j + ((toksOfTerm t).length : V) ≤ nP →
      TokSegMatch c d offP j (toksOfTerm t) →
      dagP c d offP j 3 = 0 →
      dagP c d offP j 1 = j + ((toksOfTerm t).length : V) ∧
      dagP c d offP j 2 < nT ∧
      (∀ (e_fn : Fin n → V) (e fv : V), EnvMatches e_fn e →
        termValV c d e fv (dagP c d offP j 2) = t.valb e_fn) := by
  intro n t
  induction t with
  | bvar x =>
    intro j hjle htoks his0
    have ⟨hend, hn_lt, htn2, hta1⟩ := parse_bvar_std hP x.val j hjle htoks his0
    refine ⟨hend, hn_lt, fun e_fn e fv hm => ?_⟩
    rw [termValV_bvar htn2, hta1, hm x]; simp [Semiterm.valb]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      intro j hjle htoks his0
      have hlen : (toksOfTerm (Semiterm.func Language.ORing.Func.zero v)).length = 1 := rfl
      have hj_lt : j < nP := lt_of_lt_of_le (by simp [hlen]) hjle
      have ht1 : dagP c d offP j 0 = 1 := by
        have hhd := tokSegMatch_head (t := TOK_ZERO) (ts := []) htoks
        simpa [TOK_ZERO] using hhd
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨_, hn_lt, ⟨_, hend, htn0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩⟩ | ⟨his1, _⟩
      all_goals try (rw [ht1] at h; norm_num at h)
      · refine ⟨by simpa [hlen] using hend, hn_lt, fun e_fn e fv _ => ?_⟩
        rw [termValV_zero htn0]
        change (0 : V) = (Semiterm.func Language.Zero.zero v).valb e_fn
        simp [Semiterm.valb, Semiterm.val_func]
      · rw [his0] at his1; exact (_root_.zero_ne_one his1).elim
    | 0, .one =>
      intro j hjle htoks his0
      have hlen : (toksOfTerm (Semiterm.func Language.ORing.Func.one v)).length = 1 := rfl
      have hj_lt : j < nP := lt_of_lt_of_le (by simp [hlen]) hjle
      have ht2 : dagP c d offP j 0 = 2 := by
        have hhd := tokSegMatch_head (t := TOK_ONE) (ts := []) htoks
        simpa [TOK_ONE] using hhd
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨_, hn_lt, ⟨h, _⟩ | ⟨_, hend, htn1⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩⟩ | ⟨his1, _⟩
      all_goals try (rw [ht2] at h; norm_num at h)
      · refine ⟨by simpa [hlen] using hend, hn_lt, fun e_fn e fv _ => ?_⟩
        rw [termValV_one htn1]
        change (1 : V) = (Semiterm.func Language.One.one v).valb e_fn
        simp [Semiterm.valb, Semiterm.val_func]
      · rw [his0] at his1; exact (_root_.zero_ne_one his1).elim
    | 2, .add =>
      intro j hjle htoks his0
      have htok_def : toksOfTerm (Semiterm.func Language.ORing.Func.add v) =
          TOK_ADD :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) := rfl
      have hlen_v : (((toksOfTerm (Semiterm.func Language.ORing.Func.add v)).length : ℕ) : V) =
          1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) := by
        simp [htok_def]; ring
      have hj_lt : j < nP := by
        have hpos : (0 : V) < 1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) :=
          lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
        exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
      have htoks_rw : TokSegMatch c d offP j (TOK_ADD :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))) :=
        htok_def ▸ htoks
      have ht3 : dagP c d offP j 0 = 3 := by simpa [TOK_ADD] using tokSegMatch_head htoks_rw
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, his1', _, his2', hend, htn, hta1, hta2⟩⟩ | ⟨his1, _⟩
      all_goals try (rw [ht3] at h; norm_num at h)
      · have htn4 : dagT c d (dagP c d offP j 2) 0 = 4 := by rw [htn, ht3]; norm_num
        have hj1_le : (j + 1) + ((toksOfTerm (v 0)).length : V) ≤ nP := by
          refine le_trans ?_ hjle
          rw [hlen_v]
          have h1 : (j + 1) + ((toksOfTerm (v 0)).length : V) = j + (1 + ((toksOfTerm (v 0)).length : V)) := by ring
          have h2 : j + (1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V)) =
              j + (1 + ((toksOfTerm (v 0)).length : V)) + ((toksOfTerm (v 1)).length : V) := by ring
          rw [h1, h2]; exact le_self_add
        have htail := tokSegMatch_tail htoks_rw
        have ⟨hend1, _, hval1⟩ := ih 0 (j + 1) hj1_le (tokSegMatch_append_left htail) his1'
        have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) ≤ nP := by
          have h1 : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) =
              j + (((toksOfTerm (Semiterm.func Language.ORing.Func.add v)).length : ℕ) : V) := by
            rw [hend1, hlen_v]; ring
          rwa [h1]
        have ⟨hend2, _, hval2⟩ := ih 1 (dagP c d offP (j + 1) 1) hj2_le
          (hend1 ▸ tokSegMatch_append_right htail) his2'
        have htok_node := hT (dagP c d offP j 2) hn_lt
        have ⟨hc1_lt, hc2_lt⟩ : dagT c d (dagP c d offP j 2) 1 < dagP c d offP j 2 ∧
            dagT c d (dagP c d offP j 2) 2 < dagP c d offP j 2 := by
          unfold TermRecOkV at htok_node
          rcases htok_node with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
          all_goals try (rw [htn4] at h; norm_num at h)
          exact ⟨h1, h2⟩
        refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
        rw [termValV_add htn4 hc1_lt hc2_lt, hta1, hta2, hval1 e_fn e fv hm, hval2 e_fn e fv hm]
        change (v 0).valb e_fn + (v 1).valb e_fn = (Semiterm.func Language.Add.add v).valb e_fn
        simp [Semiterm.valb, Semiterm.val_func]
      · rw [his0] at his1; exact (_root_.zero_ne_one his1).elim
    | 2, .mul =>
      intro j hjle htoks his0
      have htok_def : toksOfTerm (Semiterm.func Language.ORing.Func.mul v) =
          TOK_MUL :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) := rfl
      have hlen_v : (((toksOfTerm (Semiterm.func Language.ORing.Func.mul v)).length : ℕ) : V) =
          1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) := by
        simp [htok_def]; ring
      have hj_lt : j < nP := by
        have hpos : (0 : V) < 1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) :=
          lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
        exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
      have htoks_rw : TokSegMatch c d offP j (TOK_MUL :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))) :=
        htok_def ▸ htoks
      have ht4 : dagP c d offP j 0 = 4 := by simpa [TOK_MUL] using tokSegMatch_head htoks_rw
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
          ⟨_, _, his1', _, his2', hend, htn, hta1, hta2⟩⟩ | ⟨his1, _⟩
      all_goals try (rw [ht4] at h; norm_num at h)
      · have htn5 : dagT c d (dagP c d offP j 2) 0 = 5 := by rw [htn, ht4]; norm_num
        have hj1_le : (j + 1) + ((toksOfTerm (v 0)).length : V) ≤ nP := by
          refine le_trans ?_ hjle
          rw [hlen_v]
          have h1 : (j + 1) + ((toksOfTerm (v 0)).length : V) = j + (1 + ((toksOfTerm (v 0)).length : V)) := by ring
          have h2 : j + (1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V)) =
              j + (1 + ((toksOfTerm (v 0)).length : V)) + ((toksOfTerm (v 1)).length : V) := by ring
          rw [h1, h2]; exact le_self_add
        have htail := tokSegMatch_tail htoks_rw
        have ⟨hend1, _, hval1⟩ := ih 0 (j + 1) hj1_le (tokSegMatch_append_left htail) his1'
        have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) ≤ nP := by
          have h1 : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) =
              j + (((toksOfTerm (Semiterm.func Language.ORing.Func.mul v)).length : ℕ) : V) := by
            rw [hend1, hlen_v]; ring
          rwa [h1]
        have ⟨hend2, _, hval2⟩ := ih 1 (dagP c d offP (j + 1) 1) hj2_le
          (hend1 ▸ tokSegMatch_append_right htail) his2'
        have htok_node := hT (dagP c d offP j 2) hn_lt
        have ⟨hc1_lt, hc2_lt⟩ : dagT c d (dagP c d offP j 2) 1 < dagP c d offP j 2 ∧
            dagT c d (dagP c d offP j 2) 2 < dagP c d offP j 2 := by
          unfold TermRecOkV at htok_node
          rcases htok_node with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
          all_goals try (rw [htn5] at h; norm_num at h)
          exact ⟨h1, h2⟩
        refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
        rw [termValV_mul htn5 hc1_lt hc2_lt, hta1, hta2, hval1 e_fn e fv hm, hval2 e_fn e fv hm]
        change (v 0).valb e_fn * (v 1).valb e_fn = (Semiterm.func Language.Mul.mul v).valb e_fn
        simp [Semiterm.valb, Semiterm.val_func]
      · rw [his0] at his1; exact (_root_.zero_ne_one his1).elim

private lemma parse_form_std {c d nT nF nP offF offP : V}
    (hT : ∀ i < nT, TermRecOkV c d i)
    (hF : ∀ i < nF, FormStructOkV c d nT nF offF i)
    (hN : ∀ i < nF, FormNegOkV c d nF offF i)
    (hRk : ∀ i < nF, dagF c d offF i 5 ≤ 10 ∧ dagF c d offF i 6 ≤ 10)
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j) :
    ∀ {n : ℕ} (φ : ArithmeticSemisentence n) (j : V),
      j + ((toksOfForm φ).length : V) ≤ nP →
      TokSegMatch c d offP j (toksOfForm φ) →
      dagP c d offP j 3 = 1 →
      dagP c d offP j 1 = j + ((toksOfForm φ).length : V) ∧
      dagP c d offP j 2 < nF ∧
      (∀ (e_fn : Fin n → V) (e fv : V), EnvMatches e_fn e →
        (SatV c d nF offF (dagP c d offP j 2) e fv ↔ V ⊧/e_fn φ)) := by
  intro n φ
  induction φ with
  | @verum m =>
    intro j hjle htoks his1
    have hlen : (toksOfForm (Semiformula.verum : ArithmeticSemisentence m)).length = 1 := rfl
    have hj_lt : j < nP := lt_of_lt_of_le (by simp [hlen]) hjle
    have ht7 : dagP c d offP j 0 = 7 := by
      have hhd := tokSegMatch_head (t := TOK_VERUM) (ts := []) htoks
      simpa [TOK_VERUM] using hhd
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨his0, _⟩ |
        ⟨_, hn_lt, ⟨_, hend, hfn0⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩⟩
    all_goals try (rw [ht7] at h; norm_num at h)
    · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
    · exact ⟨by simpa [hlen] using hend, hn_lt, fun e_fn e fv _ => by
        change SatV c d nF offF (dagP c d offP j 2) e fv ↔ V ⊧/e_fn ⊤
        simp [satV_verum hF hn_lt hfn0]⟩
  | @falsum m =>
    intro j hjle htoks his1
    have hlen : (toksOfForm (Semiformula.falsum : ArithmeticSemisentence m)).length = 1 := rfl
    have hj_lt : j < nP := lt_of_lt_of_le (by simp [hlen]) hjle
    have ht8 : dagP c d offP j 0 = 8 := by
      have hhd := tokSegMatch_head (t := TOK_FALSUM) (ts := []) htoks
      simpa [TOK_FALSUM] using hhd
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨his0, _⟩ |
        ⟨_, hn_lt, ⟨h, _⟩ | ⟨_, hend, hfn1⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩⟩
    all_goals try (rw [ht8] at h; norm_num at h)
    · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
    · exact ⟨by simpa [hlen] using hend, hn_lt, fun e_fn e fv _ => by
        change SatV c d nF offF (dagP c d offP j 2) e fv ↔ V ⊧/e_fn ⊥
        simp [satV_falsum hF hn_lt hfn1]⟩
  | @rel n ar relSym v =>
    match ar, relSym with
    | 2, .eq =>
      intro j hjle htoks his1
      have htok_def : toksOfForm (Semiformula.rel Language.ORing.Rel.eq v : ArithmeticSemisentence n) =
          TOK_EQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) := rfl
      have hlen_v : (((toksOfForm (Semiformula.rel Language.ORing.Rel.eq v : ArithmeticSemisentence n)).length : ℕ) : V) =
          1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) := by
        simp [htok_def]; ring
      have hj_lt : j < nP := by
        have hpos : (0 : V) < 1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) :=
          lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
        exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
      have htoks_rw : TokSegMatch c d offP j (TOK_EQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))) :=
        htok_def ▸ htoks
      have ht9 : dagP c d offP j 0 = 9 := by simpa [TOK_EQ] using tokSegMatch_head htoks_rw
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨his0, _⟩ |
          ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, his1', _, his2', hend, hfn, hfa1, hfa2⟩ |
          ⟨h | h, _⟩ | ⟨h | h, _⟩⟩
      all_goals try (rw [ht9] at h; norm_num at h)
      · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
      · have hfn2 : dagF c d offF (dagP c d offP j 2) 0 = 2 :=
          add_right_cancel (by rw [hfn, ht9]; norm_num : _ + 7 = (2 : V) + 7)
        have hj1_le : (j + 1) + ((toksOfTerm (v 0)).length : V) ≤ nP := by
          refine le_trans ?_ hjle
          rw [hlen_v]
          have h1 : (j + 1) + ((toksOfTerm (v 0)).length : V) = j + (1 + ((toksOfTerm (v 0)).length : V)) := by ring
          have h2 : j + (1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V)) =
              j + (1 + ((toksOfTerm (v 0)).length : V)) + ((toksOfTerm (v 1)).length : V) := by ring
          rw [h1, h2]; exact le_self_add
        have htail := tokSegMatch_tail htoks_rw
        have ⟨hend1, _, hval1⟩ := parse_term_std hT hP (v 0) (j + 1) hj1_le
          (tokSegMatch_append_left htail) his1'
        have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) ≤ nP := by
          have h1 : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) =
              j + (((toksOfForm (Semiformula.rel Language.ORing.Rel.eq v : ArithmeticSemisentence n)).length : ℕ) : V) := by
            rw [hend1, hlen_v]; ring
          rwa [h1]
        have ⟨hend2, _, hval2⟩ := parse_term_std hT hP (v 1) (dagP c d offP (j + 1) 1) hj2_le
          (hend1 ▸ tokSegMatch_append_right htail) his2'
        refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
        rw [satV_eq hF hn_lt hfn2, hfa1, hfa2, hval1 e_fn e fv hm, hval2 e_fn e fv hm]
        change ((v 0).valb e_fn = (v 1).valb e_fn) ↔ V ⊧/e_fn (Semiformula.rel Language.Eq.eq v)
        simp [Semiformula.Evalb, Semiterm.valb]
    | 2, .lt =>
      intro j hjle htoks his1
      have htok_def : toksOfForm (Semiformula.rel Language.ORing.Rel.lt v : ArithmeticSemisentence n) =
          TOK_LT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) := rfl
      have hlen_v : (((toksOfForm (Semiformula.rel Language.ORing.Rel.lt v : ArithmeticSemisentence n)).length : ℕ) : V) =
          1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) := by
        simp [htok_def]; ring
      have hj_lt : j < nP := by
        have hpos : (0 : V) < 1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) :=
          lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
        exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
      have htoks_rw : TokSegMatch c d offP j (TOK_LT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))) :=
        htok_def ▸ htoks
      have ht11 : dagP c d offP j 0 = 11 := by simpa [TOK_LT] using tokSegMatch_head htoks_rw
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨his0, _⟩ |
          ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, his1', _, his2', hend, hfn, hfa1, hfa2⟩ |
          ⟨h | h, _⟩ | ⟨h | h, _⟩⟩
      all_goals try (rw [ht11] at h; norm_num at h)
      · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
      · have hfn4 : dagF c d offF (dagP c d offP j 2) 0 = 4 :=
          add_right_cancel (by rw [hfn, ht11]; norm_num : _ + 7 = (4 : V) + 7)
        have hj1_le : (j + 1) + ((toksOfTerm (v 0)).length : V) ≤ nP := by
          refine le_trans ?_ hjle
          rw [hlen_v]
          have h1 : (j + 1) + ((toksOfTerm (v 0)).length : V) = j + (1 + ((toksOfTerm (v 0)).length : V)) := by ring
          have h2 : j + (1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V)) =
              j + (1 + ((toksOfTerm (v 0)).length : V)) + ((toksOfTerm (v 1)).length : V) := by ring
          rw [h1, h2]; exact le_self_add
        have htail := tokSegMatch_tail htoks_rw
        have ⟨hend1, _, hval1⟩ := parse_term_std hT hP (v 0) (j + 1) hj1_le
          (tokSegMatch_append_left htail) his1'
        have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) ≤ nP := by
          have h1 : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) =
              j + (((toksOfForm (Semiformula.rel Language.ORing.Rel.lt v : ArithmeticSemisentence n)).length : ℕ) : V) := by
            rw [hend1, hlen_v]; ring
          rwa [h1]
        have ⟨hend2, _, hval2⟩ := parse_term_std hT hP (v 1) (dagP c d offP (j + 1) 1) hj2_le
          (hend1 ▸ tokSegMatch_append_right htail) his2'
        refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
        rw [satV_lt hF hn_lt hfn4, hfa1, hfa2, hval1 e_fn e fv hm, hval2 e_fn e fv hm]
        change ((v 0).valb e_fn < (v 1).valb e_fn) ↔ V ⊧/e_fn (Semiformula.rel Language.LT.lt v)
        simp [Semiformula.Evalb, Semiterm.valb]
  | @nrel n ar relSym v =>
    match ar, relSym with
    | 2, .eq =>
      intro j hjle htoks his1
      have htok_def : toksOfForm (Semiformula.nrel Language.ORing.Rel.eq v : ArithmeticSemisentence n) =
          TOK_NEQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) := rfl
      have hlen_v : (((toksOfForm (Semiformula.nrel Language.ORing.Rel.eq v : ArithmeticSemisentence n)).length : ℕ) : V) =
          1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) := by
        simp [htok_def]; ring
      have hj_lt : j < nP := by
        have hpos : (0 : V) < 1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) :=
          lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
        exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
      have htoks_rw : TokSegMatch c d offP j (TOK_NEQ :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))) :=
        htok_def ▸ htoks
      have ht10 : dagP c d offP j 0 = 10 := by simpa [TOK_NEQ] using tokSegMatch_head htoks_rw
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨his0, _⟩ |
          ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, his1', _, his2', hend, hfn, hfa1, hfa2⟩ |
          ⟨h | h, _⟩ | ⟨h | h, _⟩⟩
      all_goals try (rw [ht10] at h; norm_num at h)
      · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
      · have hfn3 : dagF c d offF (dagP c d offP j 2) 0 = 3 :=
          add_right_cancel (by rw [hfn, ht10]; norm_num : _ + 7 = (3 : V) + 7)
        have hj1_le : (j + 1) + ((toksOfTerm (v 0)).length : V) ≤ nP := by
          refine le_trans ?_ hjle
          rw [hlen_v]
          have h1 : (j + 1) + ((toksOfTerm (v 0)).length : V) = j + (1 + ((toksOfTerm (v 0)).length : V)) := by ring
          have h2 : j + (1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V)) =
              j + (1 + ((toksOfTerm (v 0)).length : V)) + ((toksOfTerm (v 1)).length : V) := by ring
          rw [h1, h2]; exact le_self_add
        have htail := tokSegMatch_tail htoks_rw
        have ⟨hend1, _, hval1⟩ := parse_term_std hT hP (v 0) (j + 1) hj1_le
          (tokSegMatch_append_left htail) his1'
        have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) ≤ nP := by
          have h1 : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) =
              j + (((toksOfForm (Semiformula.nrel Language.ORing.Rel.eq v : ArithmeticSemisentence n)).length : ℕ) : V) := by
            rw [hend1, hlen_v]; ring
          rwa [h1]
        have ⟨hend2, _, hval2⟩ := parse_term_std hT hP (v 1) (dagP c d offP (j + 1) 1) hj2_le
          (hend1 ▸ tokSegMatch_append_right htail) his2'
        refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
        rw [satV_neq hF hn_lt hfn3, hfa1, hfa2, hval1 e_fn e fv hm, hval2 e_fn e fv hm]
        change ((v 0).valb e_fn ≠ (v 1).valb e_fn) ↔ V ⊧/e_fn (Semiformula.nrel Language.Eq.eq v)
        simp [Semiformula.Evalb, Semiterm.valb]
    | 2, .lt =>
      intro j hjle htoks his1
      have htok_def : toksOfForm (Semiformula.nrel Language.ORing.Rel.lt v : ArithmeticSemisentence n) =
          TOK_NLT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1)) := rfl
      have hlen_v : (((toksOfForm (Semiformula.nrel Language.ORing.Rel.lt v : ArithmeticSemisentence n)).length : ℕ) : V) =
          1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) := by
        simp [htok_def]; ring
      have hj_lt : j < nP := by
        have hpos : (0 : V) < 1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V) :=
          lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
        exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
      have htoks_rw : TokSegMatch c d offP j (TOK_NLT :: (toksOfTerm (v 0) ++ toksOfTerm (v 1))) :=
        htok_def ▸ htoks
      have ht12 : dagP c d offP j 0 = 12 := by simpa [TOK_NLT] using tokSegMatch_head htoks_rw
      have hok := hP j hj_lt; unfold ParseRecOkV at hok
      rcases hok.2.2 with ⟨his0, _⟩ |
          ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, his1', _, his2', hend, hfn, hfa1, hfa2⟩ |
          ⟨h | h, _⟩ | ⟨h | h, _⟩⟩
      all_goals try (rw [ht12] at h; norm_num at h)
      · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
      · have hfn5 : dagF c d offF (dagP c d offP j 2) 0 = 5 :=
          add_right_cancel (by rw [hfn, ht12]; norm_num : _ + 7 = (5 : V) + 7)
        have hj1_le : (j + 1) + ((toksOfTerm (v 0)).length : V) ≤ nP := by
          refine le_trans ?_ hjle
          rw [hlen_v]
          have h1 : (j + 1) + ((toksOfTerm (v 0)).length : V) = j + (1 + ((toksOfTerm (v 0)).length : V)) := by ring
          have h2 : j + (1 + ((toksOfTerm (v 0)).length : V) + ((toksOfTerm (v 1)).length : V)) =
              j + (1 + ((toksOfTerm (v 0)).length : V)) + ((toksOfTerm (v 1)).length : V) := by ring
          rw [h1, h2]; exact le_self_add
        have htail := tokSegMatch_tail htoks_rw
        have ⟨hend1, _, hval1⟩ := parse_term_std hT hP (v 0) (j + 1) hj1_le
          (tokSegMatch_append_left htail) his1'
        have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) ≤ nP := by
          have h1 : dagP c d offP (j + 1) 1 + ((toksOfTerm (v 1)).length : V) =
              j + (((toksOfForm (Semiformula.nrel Language.ORing.Rel.lt v : ArithmeticSemisentence n)).length : ℕ) : V) := by
            rw [hend1, hlen_v]; ring
          rwa [h1]
        have ⟨hend2, _, hval2⟩ := parse_term_std hT hP (v 1) (dagP c d offP (j + 1) 1) hj2_le
          (hend1 ▸ tokSegMatch_append_right htail) his2'
        refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
        rw [satV_nlt hF hn_lt hfn5, hfa1, hfa2, hval1 e_fn e fv hm, hval2 e_fn e fv hm]
        change (¬ (v 0).valb e_fn < (v 1).valb e_fn) ↔ V ⊧/e_fn (Semiformula.nrel Language.LT.lt v)
        simp [Semiformula.Evalb, Semiterm.valb]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro j hjle htoks his1
    have htok_def : toksOfForm (φ₁.and φ₂) = TOK_AND :: (toksOfForm φ₁ ++ toksOfForm φ₂) := rfl
    have hlen_v : (((toksOfForm (φ₁.and φ₂)).length : ℕ) : V) =
        1 + ((toksOfForm φ₁).length : V) + ((toksOfForm φ₂).length : V) := by
      simp [htok_def]; ring
    have hj_lt : j < nP := by
      have hpos : (0 : V) < 1 + ((toksOfForm φ₁).length : V) + ((toksOfForm φ₂).length : V) :=
        lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
      exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
    have htoks_rw : TokSegMatch c d offP j (TOK_AND :: (toksOfForm φ₁ ++ toksOfForm φ₂)) :=
      htok_def ▸ htoks
    have ht13 : dagP c d offP j 0 = 13 := by simpa [TOK_AND] using tokSegMatch_head htoks_rw
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨his0, _⟩ |
        ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ |
        ⟨_, _, his1', _, his2', hend, hfn, hfa1, hfa2⟩ | ⟨h | h, _⟩⟩
    all_goals try (rw [ht13] at h; norm_num at h)
    · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
    · have hfn6 : dagF c d offF (dagP c d offP j 2) 0 = 6 :=
        add_right_cancel (by rw [hfn, ht13]; norm_num : _ + 7 = (6 : V) + 7)
      have hj1_le : (j + 1) + ((toksOfForm φ₁).length : V) ≤ nP := by
        refine le_trans ?_ hjle
        rw [hlen_v]
        have h1 : (j + 1) + ((toksOfForm φ₁).length : V) = j + (1 + ((toksOfForm φ₁).length : V)) := by ring
        have h2 : j + (1 + ((toksOfForm φ₁).length : V) + ((toksOfForm φ₂).length : V)) =
            j + (1 + ((toksOfForm φ₁).length : V)) + ((toksOfForm φ₂).length : V) := by ring
        rw [h1, h2]; exact le_self_add
      have htail := tokSegMatch_tail htoks_rw
      have ⟨hend1, _, hsat1⟩ := ih₁ (j + 1) hj1_le (tokSegMatch_append_left htail) his1'
      have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfForm φ₂).length : V) ≤ nP := by
        have h1 : dagP c d offP (j + 1) 1 + ((toksOfForm φ₂).length : V) =
            j + (((toksOfForm (φ₁.and φ₂)).length : ℕ) : V) := by rw [hend1, hlen_v]; ring
        rwa [h1]
      have ⟨hend2, _, hsat2⟩ := ih₂ (dagP c d offP (j + 1) 1) hj2_le
        (hend1 ▸ tokSegMatch_append_right htail) his2'
      refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
      rw [satV_and hF hRk hn_lt hfn6, hfa1, hfa2, hsat1 e_fn e fv hm, hsat2 e_fn e fv hm]
      change (V ⊧/e_fn φ₁ ∧ V ⊧/e_fn φ₂) ↔ V ⊧/e_fn (φ₁ ⋏ φ₂)
      simp [Semiformula.Evalb]
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro j hjle htoks his1
    have htok_def : toksOfForm (φ₁.or φ₂) = TOK_OR :: (toksOfForm φ₁ ++ toksOfForm φ₂) := rfl
    have hlen_v : (((toksOfForm (φ₁.or φ₂)).length : ℕ) : V) =
        1 + ((toksOfForm φ₁).length : V) + ((toksOfForm φ₂).length : V) := by
      simp [htok_def]; ring
    have hj_lt : j < nP := by
      have hpos : (0 : V) < 1 + ((toksOfForm φ₁).length : V) + ((toksOfForm φ₂).length : V) :=
        lt_of_lt_of_le one_pos (le_trans le_self_add le_self_add)
      exact lt_of_lt_of_le (hlen_v ▸ (by simp [hpos])) hjle
    have htoks_rw : TokSegMatch c d offP j (TOK_OR :: (toksOfForm φ₁ ++ toksOfForm φ₂)) :=
      htok_def ▸ htoks
    have ht14 : dagP c d offP j 0 = 14 := by simpa [TOK_OR] using tokSegMatch_head htoks_rw
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨his0, _⟩ |
        ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ |
        ⟨_, _, his1', _, his2', hend, hfn, hfa1, hfa2⟩ | ⟨h | h, _⟩⟩
    all_goals try (rw [ht14] at h; norm_num at h)
    · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
    · have hfn7 : dagF c d offF (dagP c d offP j 2) 0 = 7 :=
        add_right_cancel (by rw [hfn, ht14]; norm_num : _ + 7 = (7 : V) + 7)
      have hj1_le : (j + 1) + ((toksOfForm φ₁).length : V) ≤ nP := by
        refine le_trans ?_ hjle
        rw [hlen_v]
        have h1 : (j + 1) + ((toksOfForm φ₁).length : V) = j + (1 + ((toksOfForm φ₁).length : V)) := by ring
        have h2 : j + (1 + ((toksOfForm φ₁).length : V) + ((toksOfForm φ₂).length : V)) =
            j + (1 + ((toksOfForm φ₁).length : V)) + ((toksOfForm φ₂).length : V) := by ring
        rw [h1, h2]; exact le_self_add
      have htail := tokSegMatch_tail htoks_rw
      have ⟨hend1, _, hsat1⟩ := ih₁ (j + 1) hj1_le (tokSegMatch_append_left htail) his1'
      have hj2_le : dagP c d offP (j + 1) 1 + ((toksOfForm φ₂).length : V) ≤ nP := by
        have h1 : dagP c d offP (j + 1) 1 + ((toksOfForm φ₂).length : V) =
            j + (((toksOfForm (φ₁.or φ₂)).length : ℕ) : V) := by rw [hend1, hlen_v]; ring
        rwa [h1]
      have ⟨hend2, _, hsat2⟩ := ih₂ (dagP c d offP (j + 1) 1) hj2_le
        (hend1 ▸ tokSegMatch_append_right htail) his2'
      refine ⟨by rw [hend, hend2, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
      rw [satV_or hF hRk hn_lt hfn7, hfa1, hfa2, hsat1 e_fn e fv hm, hsat2 e_fn e fv hm]
      change (V ⊧/e_fn φ₁ ∨ V ⊧/e_fn φ₂) ↔ V ⊧/e_fn (φ₁ ⋎ φ₂)
      simp [Semiformula.Evalb]
  | all φ₁ ih =>
    intro j hjle htoks his1
    have htok_def : toksOfForm φ₁.all = TOK_ALL :: toksOfForm φ₁ := rfl
    have hlen_v : (((toksOfForm φ₁.all).length : ℕ) : V) = ((toksOfForm φ₁).length : V) + 1 := by
      simp [htok_def]
    have hj_lt : j < nP := by
      have h1 : j < j + (((toksOfForm φ₁).length : V) + 1) := by simp
      exact lt_of_lt_of_le (hlen_v ▸ h1) hjle
    have htoks_rw : TokSegMatch c d offP j (TOK_ALL :: toksOfForm φ₁) := htok_def ▸ htoks
    have ht15 : dagP c d offP j 0 = 15 := by simpa [TOK_ALL] using tokSegMatch_head htoks_rw
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨his0, _⟩ |
        ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ |
        ⟨_, _, his1', hend, hfn, hfa1⟩⟩
    all_goals try (rw [ht15] at h; norm_num at h)
    · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
    · have hfn8 : dagF c d offF (dagP c d offP j 2) 0 = 8 :=
        add_right_cancel (by rw [hfn, ht15]; norm_num : _ + 7 = (8 : V) + 7)
      have hj1_le : (j + 1) + ((toksOfForm φ₁).length : V) ≤ nP := by
        have h1 : (j + 1) + ((toksOfForm φ₁).length : V) = j + (((toksOfForm φ₁.all).length : ℕ) : V) := by
          rw [hlen_v]; ring
        rwa [h1]
      have ⟨hend1, _, hsat1⟩ := ih (j + 1) hj1_le (tokSegMatch_tail htoks_rw) his1'
      refine ⟨by rw [hend, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
      rw [satV_all hT hF hN hRk hn_lt hfn8, hfa1]
      change (∀ x, SatV c d nF offF (dagP c d offP (j + 1) 2) (x ∷ e) fv) ↔
        V ⊧/e_fn (∀¹ φ₁)
      simp only [Semiformula.Evalb, Semiformula.eval_all]
      exact forall_congr' fun x => hsat1 (x :> e_fn) (x ∷ e) fv (envMatches_cons hm x)
  | exs φ₁ ih =>
    intro j hjle htoks his1
    have htok_def : toksOfForm φ₁.exs = TOK_EXS :: toksOfForm φ₁ := rfl
    have hlen_v : (((toksOfForm φ₁.exs).length : ℕ) : V) = ((toksOfForm φ₁).length : V) + 1 := by
      simp [htok_def]
    have hj_lt : j < nP := by
      have h1 : j < j + (((toksOfForm φ₁).length : V) + 1) := by simp
      exact lt_of_lt_of_le (hlen_v ▸ h1) hjle
    have htoks_rw : TokSegMatch c d offP j (TOK_EXS :: toksOfForm φ₁) := htok_def ▸ htoks
    have ht16 : dagP c d offP j 0 = 16 := by simpa [TOK_EXS] using tokSegMatch_head htoks_rw
    have hok := hP j hj_lt; unfold ParseRecOkV at hok
    rcases hok.2.2 with ⟨his0, _⟩ |
        ⟨_, hn_lt, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ |
        ⟨_, _, his1', hend, hfn, hfa1⟩⟩
    all_goals try (rw [ht16] at h; norm_num at h)
    · rw [his1] at his0; exact (_root_.one_ne_zero his0).elim
    · have hfn9 : dagF c d offF (dagP c d offP j 2) 0 = 9 :=
        add_right_cancel (by rw [hfn, ht16]; norm_num : _ + 7 = (9 : V) + 7)
      have hj1_le : (j + 1) + ((toksOfForm φ₁).length : V) ≤ nP := by
        have h1 : (j + 1) + ((toksOfForm φ₁).length : V) = j + (((toksOfForm φ₁.exs).length : ℕ) : V) := by
          rw [hlen_v]; ring
        rwa [h1]
      have ⟨hend1, _, hsat1⟩ := ih (j + 1) hj1_le (tokSegMatch_tail htoks_rw) his1'
      refine ⟨by rw [hend, hend1, hlen_v]; ring, hn_lt, fun e_fn e fv hm => ?_⟩
      rw [satV_exs hT hF hN hRk hn_lt hfn9, hfa1]
      change (∃ x, SatV c d nF offF (dagP c d offP (j + 1) 2) (x ∷ e) fv) ↔
        V ⊧/e_fn (∃¹ φ₁)
      simp only [Semiformula.Evalb, Semiformula.eval_ex]
      exact exists_congr fun x => hsat1 (x :> e_fn) (x ∷ e) fv (envMatches_cons hm x)

/-- Soundness of Horner-verified standard sentence parsing (used for `𝗣𝗔⁻` axioms in Rule 7). -/
private lemma parse_sent_horner_sound {c d nT nF nP offF offP offH offD offPow : V}
    (hT : ∀ i < nT, TermRecOkV c d i)
    (hF : ∀ i < nF, FormStructOkV c d nT nF offF i)
    (hN : ∀ i < nF, FormNegOkV c d nF offF i)
    (hRk : ∀ i < nF, dagF c d offF i 5 ≤ 10 ∧ dagF c d offF i 6 ≤ 10)
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j)
    (hH : ∀ j < nP, HornerOkV c d offP offH offD offPow j)
    (σ : ArithmeticSentence) {j : V} (hj : j < nP)
    (his1 : dagP c d offP j 3 = 1)
    (hend : dagP c d offP j 1 = j + ((toksOfForm σ).length : V))
    (hHorner : dagH c d offH j = (sentCode σ : V) +
      dagP32 c d offPow ((toksOfForm σ).length : V) * dagH c d offH (dagP c d offP j 1))
    (fv : V) :
    SatV c d nF offF (dagP c d offP j 2) 0 fv ↔ V↓[ℒₒᵣ] ⊧ σ := by
  have hjle : j + ((toksOfForm σ).length : V) ≤ nP := hend ▸ (hP j hj).2.1
  have hlt32 : ∀ t ∈ toksOfForm σ, t < 32 := fun t ht => by
    have := toksOfForm_mem σ ht; omega
  have htoks := horner_extract_std hP hH (toksOfForm σ) hlt32 j hjle (hend ▸ hHorner)
  have ⟨_, _, hsat⟩ := parse_form_std hT hF hN hRk hP σ j hjle htoks his1
  exact hsat ![] 0 fv envMatches_nil

/-! #### Dual Horner Segment Extraction & Soundness (for Rule 11 `ParseMP`) -/

private lemma flipTokRelV_definable (Γ : SigmaPiDelta) (s : ℕ) :
    Γᴬ_[s + 1].DefinableRel (FlipTokRelV : V → V → Prop) := by
  unfold FlipTokRelV
  definability

private lemma flipTokRelV_of_lt7 {t ft : V} (hlt : t < 7) (h : FlipTokRelV t ft) : ft = t := by
  unfold FlipTokRelV at h
  rcases h with ⟨_, rfl⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ |
      ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩
  · rfl
  all_goals first
    | (rw [heq] at hlt; norm_num at hlt)
    | (exact (not_lt_of_ge (le_trans (show (7 : V) ≤ 16 by norm_num) (le_of_lt hgt)) hlt).elim)

/-- Equal-length dual Horner segments have `FlipTokRelV`-paired tokens at every offset `r < len`. -/
private lemma horner_dual_tokens {c d nT nF nP offF offP offH offD offPow : V}
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j)
    (hH : ∀ j < nP, HornerOkV c d offP offH offD offPow j) :
    ∀ len j₁ j₂ : V, j₁ + len ≤ nP → j₂ + len ≤ nP →
      dagH c d offH j₁ + dagP32 c d offPow len * dagDH c d offD (j₂ + len) =
        dagDH c d offD j₂ + dagP32 c d offPow len * dagH c d offH (j₁ + len) →
      ∀ r < len, FlipTokRelV (dagP c d offP (j₂ + r) 0) (dagP c d offP (j₁ + r) 0) := by
  have : 𝚷ᴬ₁.DefinableRel (FlipTokRelV : V → V → Prop) := flipTokRelV_definable 𝚷 0
  refine pa_succ_induction 𝚷 1 (P := fun len =>
      ∀ j₁ j₂ : V, j₁ + len ≤ nP → j₂ + len ≤ nP →
        dagH c d offH j₁ + dagP32 c d offPow len * dagDH c d offD (j₂ + len) =
          dagDH c d offD j₂ + dagP32 c d offPow len * dagH c d offH (j₁ + len) →
        ∀ r < len, FlipTokRelV (dagP c d offP (j₂ + r) 0) (dagP c d offP (j₁ + r) 0))
    (by definability) ?_ ?_
  · intro j₁ j₂ _ _ _ r hr; exact (not_lt_zero hr).elim
  · intro len ih j₁ j₂ hj1le hj2le heq r hr
    have hj1_lt : j₁ < nP := lt_of_lt_of_le (by simp) hj1le
    have hj2_lt : j₂ < nP := lt_of_lt_of_le (by simp) hj2le
    have hlen_lt : len < nP :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one len) le_add_self) hj1le
    have hH1 := (hH j₁ hj1_lt).1
    rcases (hH j₂ hj2_lt).2.1 with ⟨ft₂, hft2_lt17, hft2_rel, hD2⟩
    have hPow := (hH len hlen_lt).2.2
    have hsh1 : j₁ + (len + 1) = (j₁ + 1) + len := by ring
    have hsh2 : j₂ + (len + 1) = (j₂ + 1) + len := by ring
    have heq' : dagP c d offP j₁ 0 +
          32 * (dagH c d offH (j₁ + 1) + dagP32 c d offPow len * dagDH c d offD ((j₂ + 1) + len)) =
        ft₂ +
          32 * (dagDH c d offD (j₂ + 1) + dagP32 c d offPow len * dagH c d offH ((j₁ + 1) + len)) := by
      have hL : dagP c d offP j₁ 0 +
          32 * (dagH c d offH (j₁ + 1) + dagP32 c d offPow len * dagDH c d offD ((j₂ + 1) + len)) =
          dagH c d offH j₁ + dagP32 c d offPow (len + 1) * dagDH c d offD (j₂ + (len + 1)) := by
        rw [hH1, hPow, hsh2]; ring
      have hR : ft₂ +
          32 * (dagDH c d offD (j₂ + 1) + dagP32 c d offPow len * dagH c d offH ((j₁ + 1) + len)) =
          dagDH c d offD j₂ + dagP32 c d offPow (len + 1) * dagH c d offH (j₁ + (len + 1)) := by
        rw [hD2, hPow, hsh1]; ring
      rw [hL, hR, heq]
    have ⟨htok0, heq_next⟩ := mod32_unique (parseRecOkV_tok_lt_32 (hP j₁ hj1_lt))
      (lt_trans hft2_lt17 (by norm_num)) heq'
    rcases zero_or_succ r with rfl | ⟨r', rfl⟩
    · simpa [htok0] using hft2_rel
    · have hr' : r' < len := lt_of_add_lt_add_right hr
      have h1 : j₁ + (r' + 1) = (j₁ + 1) + r' := by ring
      have h2 : j₂ + (r' + 1) = (j₂ + 1) + r' := by ring
      rw [h1, h2]
      exact ih (j₁ + 1) (j₂ + 1) (hsh1 ▸ hj1le) (hsh2 ▸ hj2le) heq_next r' hr'

private def ParseSegHyp (c d nP offP wantIsForm m j₁ j₂ len : V) : Prop :=
  j₁ < nP ∧ j₂ < nP ∧
  dagP c d offP j₁ 3 = wantIsForm ∧ dagP c d offP j₂ 3 = wantIsForm ∧
  j₁ + len ≤ nP ∧ j₂ + len ≤ nP ∧
  dagP c d offP j₁ 1 ≤ j₁ + len ∧ dagP c d offP j₁ 1 ≤ j₁ + m ∧
  (∀ r < len, FlipTokRelV (dagP c d offP (j₂ + r) 0) (dagP c d offP (j₁ + r) 0))

private lemma parseSegHyp_definable (Γ : SigmaPiDelta) (s : ℕ) (c d nP offP wantIsForm : V) :
    Γᴬ_[s + 1].Definable (fun w : Fin 4 → V =>
      ParseSegHyp c d nP offP wantIsForm (w 3) (w 2) (w 1) (w 0)) := by
  have : Γᴬ_[s + 1].DefinableRel (FlipTokRelV : V → V → Prop) := flipTokRelV_definable Γ s
  have h1 : Γᴬ_[s + 1].Definable (fun w : Fin 4 → V =>
      w 2 < nP ∧ w 1 < nP ∧ dagP c d offP (w 2) 3 = wantIsForm ∧ dagP c d offP (w 1) 3 = wantIsForm) := by
    definability
  have h2 : Γᴬ_[s + 1].Definable (fun w : Fin 4 → V =>
      w 2 + w 0 ≤ nP ∧ w 1 + w 0 ≤ nP ∧
      dagP c d offP (w 2) 1 ≤ w 2 + w 0 ∧ dagP c d offP (w 2) 1 ≤ w 2 + w 3) := by
    definability
  have h3 : Γᴬ_[s + 1].Definable (fun w : Fin 4 → V =>
      ∀ r < w 0, FlipTokRelV (dagP c d offP (w 1 + r) 0) (dagP c d offP (w 2 + r) 0)) := by
    definability
  have h123 := Definable.and h1 (Definable.and h2 h3)
  exact h123.of_iff fun _ => by simp only [ParseSegHyp, and_assoc]

private lemma parseTermEqPred_definable (c d nP offP : V) :
    𝚷ᴬ_[2].DefinablePred (fun m : V =>
      ∀ j₁ j₂ len : V, ParseSegHyp c d nP offP 0 m j₁ j₂ len →
        dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ ∧
        (dagT c d (dagP c d offP j₁ 2) 0 = 2 →
          dagT c d (dagP c d offP j₂ 2) 0 = 2 ∧
          dagT c d (dagP c d offP j₁ 2) 1 = dagT c d (dagP c d offP j₂ 2) 1) ∧
        (∀ e fv, termValV c d e fv (dagP c d offP j₁ 2) = termValV c d e fv (dagP c d offP j₂ 2))) := by
  have (Γ : SigmaPiDelta) (s : ℕ) : Γᴬ_[s + 1]-Function₃ (termValV c d : V → V → V → V) :=
    termValV_definable' Γ s c d
  have hHyp : 𝚺ᴬ_[2].Definable (fun w : Fin 4 → V =>
      ParseSegHyp c d nP offP 0 (w 3) (w 2) (w 1) (w 0)) :=
    parseSegHyp_definable 𝚺 1 c d nP offP 0
  have hC1 : 𝚷ᴬ_[2].Definable (fun w : Fin 4 → V =>
      dagP c d offP (w 2) 1 + w 1 = dagP c d offP (w 1) 1 + w 2 ∧
      (dagT c d (dagP c d offP (w 2) 2) 0 = 2 →
        dagT c d (dagP c d offP (w 1) 2) 0 = 2 ∧
        dagT c d (dagP c d offP (w 2) 2) 1 = dagT c d (dagP c d offP (w 1) 2) 1)) := by
    definability
  have hC2 : 𝚷ᴬ_[2].Definable (fun w : Fin 4 → V =>
      ∀ e fv, termValV c d e fv (dagP c d offP (w 2) 2) =
        termValV c d e fv (dagP c d offP (w 1) 2)) := by
    definability
  have hC : 𝚷ᴬ_[2].Definable (fun w : Fin 4 → V =>
      dagP c d offP (w 2) 1 + w 1 = dagP c d offP (w 1) 1 + w 2 ∧
      (dagT c d (dagP c d offP (w 2) 2) 0 = 2 →
        dagT c d (dagP c d offP (w 1) 2) 0 = 2 ∧
        dagT c d (dagP c d offP (w 2) 2) 1 = dagT c d (dagP c d offP (w 1) 2) 1) ∧
      (∀ e fv, termValV c d e fv (dagP c d offP (w 2) 2) =
        termValV c d e fv (dagP c d offP (w 1) 2))) :=
    (Definable.and hC1 hC2).of_iff fun _ => by simp only [and_assoc]
  exact Definable.all (Definable.all (Definable.all (Definable.imp hHyp hC)))

private lemma parse_term_eq_sound {c d nT nF nP offF offP : V}
    (hT : ∀ i < nT, TermRecOkV c d i)
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j) :
    ∀ m j₁ j₂ len : V, ParseSegHyp c d nP offP 0 m j₁ j₂ len →
      dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ ∧
      (dagT c d (dagP c d offP j₁ 2) 0 = 2 →
        dagT c d (dagP c d offP j₂ 2) 0 = 2 ∧
        dagT c d (dagP c d offP j₁ 2) 1 = dagT c d (dagP c d offP j₂ 2) 1) ∧
      (∀ e fv, termValV c d e fv (dagP c d offP j₁ 2) = termValV c d e fv (dagP c d offP j₂ 2)) := by
  refine pa_order_induction 𝚷 2
    (P := fun m => ∀ j₁ j₂ len : V, ParseSegHyp c d nP offP 0 m j₁ j₂ len →
      dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ ∧
      (dagT c d (dagP c d offP j₁ 2) 0 = 2 →
        dagT c d (dagP c d offP j₂ 2) 0 = 2 ∧
        dagT c d (dagP c d offP j₁ 2) 1 = dagT c d (dagP c d offP j₂ 2) 1) ∧
      (∀ e fv, termValV c d e fv (dagP c d offP j₁ 2) = termValV c d e fv (dagP c d offP j₂ 2)))
    (parseTermEqPred_definable c d nP offP) ?_
  intro m ih j₁ j₂ len hhyp
  rcases hhyp with ⟨hj1, hj2, his1, his2, hj1le, hj2le, hend_len, hend_m, hflip⟩
  have hok1 := hP j₁ hj1; unfold ParseRecOkV at hok1
  have hok2 := hP j₂ hj2; unfold ParseRecOkV at hok2
  have h0_lt_len : 0 < len := by
    have h1 : j₁ + 0 < j₁ + len := lt_of_lt_of_le (by simpa using hok1.1) hend_len
    exact lt_of_add_lt_add_left h1
  have htok2_lt7 : dagP c d offP j₂ 0 < 7 := by
    rcases hok2.2.2 with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩⟩ | ⟨h, _⟩
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [his2] at h; exact (_root_.zero_ne_one h).elim
  have htok_eq : dagP c d offP j₁ 0 = dagP c d offP j₂ 0 :=
    flipTokRelV_of_lt7 htok2_lt7 (by simpa using hflip 0 h0_lt_len)
  rcases hok1.2.2 with ⟨_, hn1_lt, ht1case⟩ | ⟨h, _⟩
  · rcases hok2.2.2 with ⟨_, hn2_lt, ht2case⟩ | ⟨h, _⟩
    · rcases ht1case with ⟨ht, hend1, htn1⟩ | ⟨ht, hend1, htn1⟩ | ⟨ht, hend1, htn1, hta1⟩ |
          ⟨ht, hj1_1, his1_1, hend1, htn1, _, _, hta1⟩ |
          ⟨ht | ht, hj1_1, his1_1, hp1_lt, his1_2, hend1, htn1, hta1_1, hta1_2⟩
      · -- tok = 1 (`0`)
        rcases ht2case with ⟨_, hend2, htn2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩
        all_goals try (rw [← htok_eq, ht] at h; norm_num at h)
        exact ⟨by rw [hend1, hend2]; ring,
          fun h2 => by rw [htn1] at h2; norm_num at h2,
          fun e fv => by rw [termValV_zero htn1, termValV_zero htn2]⟩
      · -- tok = 2 (`1`)
        rcases ht2case with ⟨h, _⟩ | ⟨_, hend2, htn2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩
        all_goals try (rw [← htok_eq, ht] at h; norm_num at h)
        exact ⟨by rw [hend1, hend2]; ring,
          fun h2 => by rw [htn1] at h2; norm_num at h2,
          fun e fv => by rw [termValV_one htn1, termValV_one htn2]⟩
      · -- tok = 5 (`#0`)
        rcases ht2case with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hend2, htn2, hta2⟩ | ⟨h, _⟩ | ⟨h | h, _⟩
        all_goals try (rw [← htok_eq, ht] at h; norm_num at h)
        exact ⟨by rw [hend1, hend2]; ring,
          fun _ => ⟨htn2, by rw [hta1, hta2]⟩,
          fun e fv => by rw [termValV_bvar htn1, termValV_bvar htn2, hta1, hta2]⟩
      · -- tok = 6 (`BVARS`)
        rcases ht2case with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, hj2_1, his2_1, hend2, htn2, _, _, hta2⟩ | ⟨h | h, _⟩
        all_goals try (rw [← htok_eq, ht] at h; norm_num at h)
        set len' := len - 1
        have hlen_eq : len' + 1 = len := sub_one_add_one h0_lt_len
        have hm_pos : 0 < m := by
          have : j₁ + 0 < j₁ + m := lt_of_lt_of_le (by simpa using hok1.1) hend_m
          exact lt_of_add_lt_add_left this
        set m' := m - 1
        have hm_eq : m' + 1 = m := sub_one_add_one hm_pos
        have hm'_lt : m' < m := hm_eq ▸ lt_add_one m'
        have hsh1 : (j₁ + 1) + len' = j₁ + len := by rw [← hlen_eq]; ring
        have hsh2 : (j₂ + 1) + len' = j₂ + len := by rw [← hlen_eq]; ring
        have hshm : (j₁ + 1) + m' = j₁ + m := by rw [← hm_eq]; ring
        have hflip' : ∀ r < len',
            FlipTokRelV (dagP c d offP ((j₂ + 1) + r) 0) (dagP c d offP ((j₁ + 1) + r) 0) := by
          intro r hr
          have h1 : (j₁ + 1) + r = j₁ + (r + 1) := by ring
          have h2 : (j₂ + 1) + r = j₂ + (r + 1) := by ring
          rw [h1, h2]
          exact hflip (r + 1) (hlen_eq ▸ add_lt_add_left hr 1)
        have ⟨he_c, hb_c, _⟩ := ih m' hm'_lt (j₁ + 1) (j₂ + 1) len'
          ⟨hj1_1, hj2_1, his1_1, his2_1, hsh1.symm ▸ hj1le, hsh2.symm ▸ hj2le,
           by rw [← hend1, hsh1]; exact hend_len, by rw [← hend1, hshm]; exact hend_m, hflip'⟩
        have hc1_tag2 : dagT c d (dagP c d offP (j₁ + 1) 2) 0 = 2 := by
          have hok1' := hP j₁ hj1; unfold ParseRecOkV at hok1'
          rcases hok1'.2.2 with ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, _, _, htag2, _⟩ | ⟨h | h, _⟩⟩ | ⟨h, _⟩
          all_goals try (rw [ht] at h; norm_num at h)
          · exact htag2
          · rw [his1] at h; exact (_root_.zero_ne_one h).elim
        have ⟨_, hca_eq⟩ := hb_c hc1_tag2
        have hend_eq : dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ := by
          have h1 : (dagP c d offP j₁ 1 + j₂) + 1 = (dagP c d offP j₂ 1 + j₁) + 1 := by
            rw [hend1, hend2]
            have : dagP c d offP (j₁ + 1) 1 + (j₂ + 1) = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := he_c
            calc dagP c d offP (j₁ + 1) 1 + j₂ + 1 = dagP c d offP (j₁ + 1) 1 + (j₂ + 1) := by ring
              _ = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := this
              _ = dagP c d offP (j₂ + 1) 1 + j₁ + 1 := by ring
          exact add_right_cancel h1
        refine ⟨hend_eq, fun _ => ⟨htn2, by rw [hta1, hta2, hca_eq]⟩, fun e fv => ?_⟩
        rw [termValV_bvar htn1, termValV_bvar htn2, hta1, hta2, hca_eq]
      · -- tok = 3 (`+`)
        rcases ht2case with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, hj2_1, his2_1, hp2_lt, his2_2, hend2, htn2, hta2_1, hta2_2⟩
        all_goals try (rw [← htok_eq, ht] at h; norm_num at h)
        have htn1_4 : dagT c d (dagP c d offP j₁ 2) 0 = 4 := by rw [htn1, ht]; norm_num
        have htn2_4 : dagT c d (dagP c d offP j₂ 2) 0 = 4 := by rw [htn2, ← htok_eq, ht]; norm_num
        set len' := len - 1
        have hlen_eq : len' + 1 = len := sub_one_add_one h0_lt_len
        have hm_pos : 0 < m := by
          have : j₁ + 0 < j₁ + m := lt_of_lt_of_le (by simpa using hok1.1) hend_m
          exact lt_of_add_lt_add_left this
        set m' := m - 1
        have hm_eq : m' + 1 = m := sub_one_add_one hm_pos
        have hm'_lt : m' < m := hm_eq ▸ lt_add_one m'
        have hsh1 : (j₁ + 1) + len' = j₁ + len := by rw [← hlen_eq]; ring
        have hsh2 : (j₂ + 1) + len' = j₂ + len := by rw [← hlen_eq]; ring
        have hshm : (j₁ + 1) + m' = j₁ + m := by rw [← hm_eq]; ring
        have hp1_lt_end : dagP c d offP (j₁ + 1) 1 < dagP c d offP j₁ 1 := by
          rw [hend1]; exact (hP _ hp1_lt).1
        have hflip1 : ∀ r < len',
            FlipTokRelV (dagP c d offP ((j₂ + 1) + r) 0) (dagP c d offP ((j₁ + 1) + r) 0) := by
          intro r hr
          have h1 : (j₁ + 1) + r = j₁ + (r + 1) := by ring
          have h2 : (j₂ + 1) + r = j₂ + (r + 1) := by ring
          rw [h1, h2]; exact hflip (r + 1) (hlen_eq ▸ add_lt_add_left hr 1)
        have ⟨he_L, _, hv_L⟩ := ih m' hm'_lt (j₁ + 1) (j₂ + 1) len'
          ⟨hj1_1, hj2_1, his1_1, his2_1, hsh1.symm ▸ hj1le, hsh2.symm ▸ hj2le,
           le_trans (le_of_lt hp1_lt_end) (hsh1.symm ▸ hend_len),
           le_trans (le_of_lt hp1_lt_end) (hshm.symm ▸ hend_m), hflip1⟩
        set d₁ := dagP c d offP (j₁ + 1) 1 - (j₁ + 1)
        have hp1_eq : (j₁ + 1) + d₁ = dagP c d offP (j₁ + 1) 1 :=
          add_tsub_self_of_le (le_of_lt (hP (j₁ + 1) hj1_1).1)
        have hp2_eq : (j₂ + 1) + d₁ = dagP c d offP (j₂ + 1) 1 := by
          have h1 : ((j₂ + 1) + d₁) + (j₁ + 1) = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := by
            calc ((j₂ + 1) + d₁) + (j₁ + 1) = ((j₁ + 1) + d₁) + (j₂ + 1) := by ring
              _ = dagP c d offP (j₁ + 1) 1 + (j₂ + 1) := by rw [hp1_eq]
              _ = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := he_L
          exact add_right_cancel h1
        have hd1_le_len' : d₁ ≤ len' := by
          have h1 : (j₁ + 1) + d₁ ≤ (j₁ + 1) + len' := by
            rw [hp1_eq, hsh1]; exact le_trans (le_of_lt hp1_lt_end) hend_len
          exact le_of_add_le_add_left h1
        set len'' := len' - d₁
        have hlen''_eq : d₁ + len'' = len' := add_tsub_self_of_le hd1_le_len'
        have hd1_le_m' : d₁ ≤ m' := by
          have h1 : (j₁ + 1) + d₁ ≤ (j₁ + 1) + m' := by
            rw [hp1_eq, hshm]; exact le_trans (le_of_lt hp1_lt_end) hend_m
          exact le_of_add_le_add_left h1
        set m'' := m' - d₁
        have hm''_eq : d₁ + m'' = m' := add_tsub_self_of_le hd1_le_m'
        have hm''_lt : m'' < m := lt_of_le_of_lt (by rw [← hm''_eq]; exact le_add_self) hm'_lt
        have hsh1R : dagP c d offP (j₁ + 1) 1 + len'' = j₁ + len := by
          rw [← hp1_eq, ← hsh1, ← hlen''_eq]; ring
        have hsh2R : dagP c d offP (j₂ + 1) 1 + len'' = j₂ + len := by
          rw [← hp2_eq, ← hsh2, ← hlen''_eq]; ring
        have hshmR : dagP c d offP (j₁ + 1) 1 + m'' = j₁ + m := by
          rw [← hp1_eq, ← hshm, ← hm''_eq]; ring
        have hflip2 : ∀ r < len'',
            FlipTokRelV (dagP c d offP (dagP c d offP (j₂ + 1) 1 + r) 0)
              (dagP c d offP (dagP c d offP (j₁ + 1) 1 + r) 0) := by
          intro r hr
          have h1 : dagP c d offP (j₁ + 1) 1 + r = j₁ + (1 + d₁ + r) := by rw [← hp1_eq]; ring
          have h2 : dagP c d offP (j₂ + 1) 1 + r = j₂ + (1 + d₁ + r) := by rw [← hp2_eq]; ring
          have hlt : 1 + d₁ + r < len := by
            rw [← hlen_eq, ← hlen''_eq]
            have : 1 + d₁ + r = (d₁ + r) + 1 := by ring
            rw [this]
            exact add_lt_add_left (add_lt_add_right hr d₁) 1
          rw [h1, h2]; exact hflip (1 + d₁ + r) hlt
        have ⟨he_R, _, hv_R⟩ := ih m'' hm''_lt _ _ len''
          ⟨hp1_lt, hp2_lt, his1_2, his2_2, hsh1R.symm ▸ hj1le, hsh2R.symm ▸ hj2le,
           by rw [← hend1, hsh1R]; exact hend_len, by rw [← hend1, hshmR]; exact hend_m, hflip2⟩
        have hend_eq : dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ := by
          have h1 : (dagP c d offP j₁ 1 + j₂) + (1 + d₁) = (dagP c d offP j₂ 1 + j₁) + (1 + d₁) := by
            rw [hend1, hend2]
            calc dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + j₂ + (1 + d₁)
                = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + ((j₂ + 1) + d₁) := by ring
              _ = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + dagP c d offP (j₂ + 1) 1 := by rw [hp2_eq]
              _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + dagP c d offP (j₁ + 1) 1 := he_R
              _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + ((j₁ + 1) + d₁) := by rw [← hp1_eq]
              _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + j₁ + (1 + d₁) := by ring
          exact add_right_cancel h1
        have hch1 : dagT c d (dagP c d offP j₁ 2) 1 < dagP c d offP j₁ 2 ∧
            dagT c d (dagP c d offP j₁ 2) 2 < dagP c d offP j₁ 2 := by
          have htok := hT _ hn1_lt; unfold TermRecOkV at htok
          rcases htok with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
          all_goals try (rw [htn1_4] at h; norm_num at h)
          exact ⟨h1, h2⟩
        have hch2 : dagT c d (dagP c d offP j₂ 2) 1 < dagP c d offP j₂ 2 ∧
            dagT c d (dagP c d offP j₂ 2) 2 < dagP c d offP j₂ 2 := by
          have htok := hT _ hn2_lt; unfold TermRecOkV at htok
          rcases htok with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
          all_goals try (rw [htn2_4] at h; norm_num at h)
          exact ⟨h1, h2⟩
        refine ⟨hend_eq, fun h2 => by rw [htn1_4] at h2; norm_num at h2, fun e fv => ?_⟩
        rw [termValV_add htn1_4 hch1.1 hch1.2, termValV_add htn2_4 hch2.1 hch2.2,
            hta1_1, hta1_2, hta2_1, hta2_2, hv_L e fv, hv_R e fv]
      · -- tok = 4 (`*`)
        rcases ht2case with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨_, hj2_1, his2_1, hp2_lt, his2_2, hend2, htn2, hta2_1, hta2_2⟩
        all_goals try (rw [← htok_eq, ht] at h; norm_num at h)
        have htn1_5 : dagT c d (dagP c d offP j₁ 2) 0 = 5 := by rw [htn1, ht]; norm_num
        have htn2_5 : dagT c d (dagP c d offP j₂ 2) 0 = 5 := by rw [htn2, ← htok_eq, ht]; norm_num
        set len' := len - 1
        have hlen_eq : len' + 1 = len := sub_one_add_one h0_lt_len
        have hm_pos : 0 < m := by
          have : j₁ + 0 < j₁ + m := lt_of_lt_of_le (by simpa using hok1.1) hend_m
          exact lt_of_add_lt_add_left this
        set m' := m - 1
        have hm_eq : m' + 1 = m := sub_one_add_one hm_pos
        have hm'_lt : m' < m := hm_eq ▸ lt_add_one m'
        have hsh1 : (j₁ + 1) + len' = j₁ + len := by rw [← hlen_eq]; ring
        have hsh2 : (j₂ + 1) + len' = j₂ + len := by rw [← hlen_eq]; ring
        have hshm : (j₁ + 1) + m' = j₁ + m := by rw [← hm_eq]; ring
        have hp1_lt_end : dagP c d offP (j₁ + 1) 1 < dagP c d offP j₁ 1 := by
          rw [hend1]; exact (hP _ hp1_lt).1
        have hflip1 : ∀ r < len',
            FlipTokRelV (dagP c d offP ((j₂ + 1) + r) 0) (dagP c d offP ((j₁ + 1) + r) 0) := by
          intro r hr
          have h1 : (j₁ + 1) + r = j₁ + (r + 1) := by ring
          have h2 : (j₂ + 1) + r = j₂ + (r + 1) := by ring
          rw [h1, h2]; exact hflip (r + 1) (hlen_eq ▸ add_lt_add_left hr 1)
        have ⟨he_L, _, hv_L⟩ := ih m' hm'_lt (j₁ + 1) (j₂ + 1) len'
          ⟨hj1_1, hj2_1, his1_1, his2_1, hsh1.symm ▸ hj1le, hsh2.symm ▸ hj2le,
           le_trans (le_of_lt hp1_lt_end) (hsh1.symm ▸ hend_len),
           le_trans (le_of_lt hp1_lt_end) (hshm.symm ▸ hend_m), hflip1⟩
        set d₁ := dagP c d offP (j₁ + 1) 1 - (j₁ + 1)
        have hp1_eq : (j₁ + 1) + d₁ = dagP c d offP (j₁ + 1) 1 :=
          add_tsub_self_of_le (le_of_lt (hP (j₁ + 1) hj1_1).1)
        have hp2_eq : (j₂ + 1) + d₁ = dagP c d offP (j₂ + 1) 1 := by
          have h1 : ((j₂ + 1) + d₁) + (j₁ + 1) = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := by
            calc ((j₂ + 1) + d₁) + (j₁ + 1) = ((j₁ + 1) + d₁) + (j₂ + 1) := by ring
              _ = dagP c d offP (j₁ + 1) 1 + (j₂ + 1) := by rw [hp1_eq]
              _ = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := he_L
          exact add_right_cancel h1
        have hd1_le_len' : d₁ ≤ len' := by
          have h1 : (j₁ + 1) + d₁ ≤ (j₁ + 1) + len' := by
            rw [hp1_eq, hsh1]; exact le_trans (le_of_lt hp1_lt_end) hend_len
          exact le_of_add_le_add_left h1
        set len'' := len' - d₁
        have hlen''_eq : d₁ + len'' = len' := add_tsub_self_of_le hd1_le_len'
        have hd1_le_m' : d₁ ≤ m' := by
          have h1 : (j₁ + 1) + d₁ ≤ (j₁ + 1) + m' := by
            rw [hp1_eq, hshm]; exact le_trans (le_of_lt hp1_lt_end) hend_m
          exact le_of_add_le_add_left h1
        set m'' := m' - d₁
        have hm''_eq : d₁ + m'' = m' := add_tsub_self_of_le hd1_le_m'
        have hm''_lt : m'' < m := lt_of_le_of_lt (by rw [← hm''_eq]; exact le_add_self) hm'_lt
        have hsh1R : dagP c d offP (j₁ + 1) 1 + len'' = j₁ + len := by
          rw [← hp1_eq, ← hsh1, ← hlen''_eq]; ring
        have hsh2R : dagP c d offP (j₂ + 1) 1 + len'' = j₂ + len := by
          rw [← hp2_eq, ← hsh2, ← hlen''_eq]; ring
        have hshmR : dagP c d offP (j₁ + 1) 1 + m'' = j₁ + m := by
          rw [← hp1_eq, ← hshm, ← hm''_eq]; ring
        have hflip2 : ∀ r < len'',
            FlipTokRelV (dagP c d offP (dagP c d offP (j₂ + 1) 1 + r) 0)
              (dagP c d offP (dagP c d offP (j₁ + 1) 1 + r) 0) := by
          intro r hr
          have h1 : dagP c d offP (j₁ + 1) 1 + r = j₁ + (1 + d₁ + r) := by rw [← hp1_eq]; ring
          have h2 : dagP c d offP (j₂ + 1) 1 + r = j₂ + (1 + d₁ + r) := by rw [← hp2_eq]; ring
          have hlt : 1 + d₁ + r < len := by
            rw [← hlen_eq, ← hlen''_eq]
            have : 1 + d₁ + r = (d₁ + r) + 1 := by ring
            rw [this]
            exact add_lt_add_left (add_lt_add_right hr d₁) 1
          rw [h1, h2]; exact hflip (1 + d₁ + r) hlt
        have ⟨he_R, _, hv_R⟩ := ih m'' hm''_lt _ _ len''
          ⟨hp1_lt, hp2_lt, his1_2, his2_2, hsh1R.symm ▸ hj1le, hsh2R.symm ▸ hj2le,
           by rw [← hend1, hsh1R]; exact hend_len, by rw [← hend1, hshmR]; exact hend_m, hflip2⟩
        have hend_eq : dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ := by
          have h1 : (dagP c d offP j₁ 1 + j₂) + (1 + d₁) = (dagP c d offP j₂ 1 + j₁) + (1 + d₁) := by
            rw [hend1, hend2]
            calc dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + j₂ + (1 + d₁)
                = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + ((j₂ + 1) + d₁) := by ring
              _ = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + dagP c d offP (j₂ + 1) 1 := by rw [hp2_eq]
              _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + dagP c d offP (j₁ + 1) 1 := he_R
              _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + ((j₁ + 1) + d₁) := by rw [← hp1_eq]
              _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + j₁ + (1 + d₁) := by ring
          exact add_right_cancel h1
        have hch1 : dagT c d (dagP c d offP j₁ 2) 1 < dagP c d offP j₁ 2 ∧
            dagT c d (dagP c d offP j₁ 2) 2 < dagP c d offP j₁ 2 := by
          have htok := hT _ hn1_lt; unfold TermRecOkV at htok
          rcases htok with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
          all_goals try (rw [htn1_5] at h; norm_num at h)
          exact ⟨h1, h2⟩
        have hch2 : dagT c d (dagP c d offP j₂ 2) 1 < dagP c d offP j₂ 2 ∧
            dagT c d (dagP c d offP j₂ 2) 2 < dagP c d offP j₂ 2 := by
          have htok := hT _ hn2_lt; unfold TermRecOkV at htok
          rcases htok with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2, _⟩
          all_goals try (rw [htn2_5] at h; norm_num at h)
          exact ⟨h1, h2⟩
        refine ⟨hend_eq, fun h2 => by rw [htn1_5] at h2; norm_num at h2, fun e fv => ?_⟩
        rw [termValV_mul htn1_5 hch1.1 hch1.2, termValV_mul htn2_5 hch2.1 hch2.2,
            hta1_1, hta1_2, hta2_1, hta2_2, hv_L e fv, hv_R e fv]
    · rw [his2] at h; exact (_root_.zero_ne_one h).elim
  · rw [his1] at h; exact (_root_.zero_ne_one h).elim

private lemma flipTokRelV_pair_val {a b : V} (h : FlipTokRelV a b) :
    (a = 7 → b = 8) ∧ (a = 8 → b = 7) ∧
    (a = 9 → b = 10) ∧ (a = 10 → b = 9) ∧
    (a = 11 → b = 12) ∧ (a = 12 → b = 11) ∧
    (a = 13 → b = 14) ∧ (a = 14 → b = 13) ∧
    (a = 15 → b = 16) ∧ (a = 16 → b = 15) := by
  unfold FlipTokRelV at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro ha
    rcases h with ⟨hlt, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ |
        ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨heq, rfl⟩ | ⟨hgt, rfl⟩
    all_goals first | rfl | (rw [ha] at hlt; norm_num at hlt) | (rw [ha] at heq; norm_num at heq) |
      (rw [ha] at hgt; norm_num at hgt)

private lemma parseFormDualPred_definable (c d nF nP offF offP : V) :
    𝚷ᴬ_[11].DefinablePred (fun m : V =>
      ∀ j₁ j₂ len : V, ParseSegHyp c d nP offP 1 m j₁ j₂ len →
        dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ ∧
        (∀ e fv, SatV c d nF offF (dagP c d offP j₁ 2) e fv ↔
          ¬ SatV c d nF offF (dagP c d offP j₂ 2) e fv)) := by
  have : 𝚫ᴬ_[11].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
    (satV_definable c d nF offF).of_lt (by dsimp; omega)
  have hHyp : 𝚺ᴬ_[11].Definable (fun w : Fin 4 → V =>
      ParseSegHyp c d nP offP 1 (w 3) (w 2) (w 1) (w 0)) :=
    parseSegHyp_definable 𝚺 10 c d nP offP 1
  have hC1 : 𝚷ᴬ_[11].Definable (fun w : Fin 4 → V =>
      dagP c d offP (w 2) 1 + w 1 = dagP c d offP (w 1) 1 + w 2) := by
    definability
  have hC2 : 𝚷ᴬ_[11].Definable (fun w : Fin 4 → V =>
      ∀ e fv, SatV c d nF offF (dagP c d offP (w 2) 2) e fv ↔
        ¬ SatV c d nF offF (dagP c d offP (w 1) 2) e fv) := by
    definability
  exact Definable.all (Definable.all (Definable.all (Definable.imp hHyp (Definable.and hC1 hC2))))

/-- Dual-token formula parse segments have equal lengths and opposite `SatV` truth values. -/
private lemma parse_form_dual_sound {c d nT nF nP offF offP : V}
    (hT : ∀ i < nT, TermRecOkV c d i)
    (hF : ∀ i < nF, FormStructOkV c d nT nF offF i)
    (hN : ∀ i < nF, FormNegOkV c d nF offF i)
    (hRk : ∀ i < nF, dagF c d offF i 5 ≤ 10 ∧ dagF c d offF i 6 ≤ 10)
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j) :
    ∀ m j₁ j₂ len : V, ParseSegHyp c d nP offP 1 m j₁ j₂ len →
      dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ ∧
      (∀ e fv, SatV c d nF offF (dagP c d offP j₁ 2) e fv ↔
        ¬ SatV c d nF offF (dagP c d offP j₂ 2) e fv) := by
  refine pa_order_induction 𝚷 11
    (P := fun m => ∀ j₁ j₂ len : V, ParseSegHyp c d nP offP 1 m j₁ j₂ len →
      dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ ∧
      (∀ e fv, SatV c d nF offF (dagP c d offP j₁ 2) e fv ↔
        ¬ SatV c d nF offF (dagP c d offP j₂ 2) e fv))
    (parseFormDualPred_definable c d nF nP offF offP) ?_
  intro m ih j₁ j₂ len hhyp
  rcases hhyp with ⟨hj1, hj2, his1, his2, hj1le, hj2le, hend_len, hend_m, hflip⟩
  have hok1 := hP j₁ hj1; unfold ParseRecOkV at hok1
  have hok2 := hP j₂ hj2; unfold ParseRecOkV at hok2
  have h0_lt_len : 0 < len :=
    lt_of_add_lt_add_left (lt_of_lt_of_le (by simpa using hok1.1) hend_len)
  have hflip0 : FlipTokRelV (dagP c d offP j₂ 0) (dagP c d offP j₁ 0) := by
    simpa using hflip 0 h0_lt_len
  have hfp := flipTokRelV_pair_val hflip0
  rcases hok1.2.2 with ⟨h, _⟩ | ⟨_, hn1_lt, hf1case⟩
  · rw [his1] at h; exact (_root_.one_ne_zero h).elim
  rcases hok2.2.2 with ⟨h, _⟩ | ⟨_, hn2_lt, hf2case⟩
  · rw [his2] at h; exact (_root_.one_ne_zero h).elim
  rcases hf2case with ⟨ht2, hend2, hfn2⟩ | ⟨ht2, hend2, hfn2⟩ |
      ⟨ht2_rel, hj2_1, his2_1, hp2_lt, his2_2, hend2, hfn2, hfa2_1, hfa2_2⟩ |
      ⟨ht2_bin, hj2_1, his2_1, hp2_lt, his2_2, hend2, hfn2, hfa2_1, hfa2_2⟩ |
      ⟨ht2_q, hj2_1, his2_1, hend2, hfn2, hfa2_1⟩
  · -- `tok₂ = 7` (`⊤`) → `tok₁ = 8` (`⊥`)
    have ht1 : dagP c d offP j₁ 0 = 8 := hfp.1 ht2
    rcases hf1case with ⟨h, _⟩ | ⟨_, hend1, hfn1⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩
    all_goals try (rw [ht1] at h; norm_num at h)
    exact ⟨by rw [hend1, hend2]; ring, fun e fv => by
      simp [satV_falsum hF hn1_lt hfn1, satV_verum hF hn2_lt hfn2]⟩
  · -- `tok₂ = 8` (`⊥`) → `tok₁ = 7` (`⊤`)
    have ht1 : dagP c d offP j₁ 0 = 7 := hfp.2.1 ht2
    rcases hf1case with ⟨_, hend1, hfn1⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩
    all_goals try (rw [ht1] at h; norm_num at h)
    exact ⟨by rw [hend1, hend2]; ring, fun e fv => by
      simp [satV_verum hF hn1_lt hfn1, satV_falsum hF hn2_lt hfn2]⟩
  · -- `tok₂ ∈ {9, 10, 11, 12}` (atomic relations with two term children)
    have ht1_rel : dagP c d offP j₁ 0 = 9 ∨ dagP c d offP j₁ 0 = 10 ∨
        dagP c d offP j₁ 0 = 11 ∨ dagP c d offP j₁ 0 = 12 := by
      rcases ht2_rel with h | h | h | h
      · exact Or.inr (Or.inl (hfp.2.2.1 h))
      · exact Or.inl (hfp.2.2.2.1 h)
      · exact Or.inr (Or.inr (Or.inr (hfp.2.2.2.2.1 h)))
      · exact Or.inr (Or.inr (Or.inl (hfp.2.2.2.2.2.1 h)))
    have ⟨hj1_1, his1_1, hp1_lt, his1_2, hend1, hfn1, hfa1_1, hfa1_2⟩ :
        j₁ + 1 < nP ∧ dagP c d offP (j₁ + 1) 3 = 0 ∧
        dagP c d offP (j₁ + 1) 1 < nP ∧ dagP c d offP (dagP c d offP (j₁ + 1) 1) 3 = 0 ∧
        dagP c d offP j₁ 1 = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 ∧
        dagF c d offF (dagP c d offP j₁ 2) 0 + 7 = dagP c d offP j₁ 0 ∧
        dagF c d offF (dagP c d offP j₁ 2) 1 = dagP c d offP (j₁ + 1) 2 ∧
        dagF c d offF (dagP c d offP j₁ 2) 2 = dagP c d offP (dagP c d offP (j₁ + 1) 1) 2 := by
      rcases hf1case with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, a, b, c', d', e', f', g', h'⟩ |
          ⟨h | h, _⟩ | ⟨h | h, _⟩
      · rcases ht1_rel with ht | ht | ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_rel with ht | ht | ht | ht <;> rw [ht] at h <;> norm_num at h
      · exact ⟨a, b, c', d', e', f', g', h'⟩
      · rcases ht1_rel with ht | ht | ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_rel with ht | ht | ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_rel with ht | ht | ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_rel with ht | ht | ht | ht <;> rw [ht] at h <;> norm_num at h
    set len' := len - 1
    have hlen_eq : len' + 1 = len := sub_one_add_one h0_lt_len
    have hsh1 : (j₁ + 1) + len' = j₁ + len := by rw [← hlen_eq]; ring
    have hsh2 : (j₂ + 1) + len' = j₂ + len := by rw [← hlen_eq]; ring
    have hp1_lt_end : dagP c d offP (j₁ + 1) 1 < dagP c d offP j₁ 1 := by
      rw [hend1]; exact (hP _ hp1_lt).1
    have hflip1 : ∀ r < len',
        FlipTokRelV (dagP c d offP ((j₂ + 1) + r) 0) (dagP c d offP ((j₁ + 1) + r) 0) := by
      intro r hr
      have h1 : (j₁ + 1) + r = j₁ + (r + 1) := by ring
      have h2 : (j₂ + 1) + r = j₂ + (r + 1) := by ring
      rw [h1, h2]; exact hflip (r + 1) (hlen_eq ▸ add_lt_add_left hr 1)
    have ⟨he_L, _, hv_L⟩ := parse_term_eq_sound hT hP len' (j₁ + 1) (j₂ + 1) len'
      ⟨hj1_1, hj2_1, his1_1, his2_1, hsh1.symm ▸ hj1le, hsh2.symm ▸ hj2le,
       le_trans (le_of_lt hp1_lt_end) (hsh1.symm ▸ hend_len),
       le_trans (le_of_lt hp1_lt_end) (hsh1.symm ▸ hend_len), hflip1⟩
    set d₁ := dagP c d offP (j₁ + 1) 1 - (j₁ + 1)
    have hp1_eq : (j₁ + 1) + d₁ = dagP c d offP (j₁ + 1) 1 :=
      add_tsub_self_of_le (le_of_lt (hP (j₁ + 1) hj1_1).1)
    have hp2_eq : (j₂ + 1) + d₁ = dagP c d offP (j₂ + 1) 1 := by
      have h1 : ((j₂ + 1) + d₁) + (j₁ + 1) = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := by
        calc ((j₂ + 1) + d₁) + (j₁ + 1) = ((j₁ + 1) + d₁) + (j₂ + 1) := by ring
          _ = dagP c d offP (j₁ + 1) 1 + (j₂ + 1) := by rw [hp1_eq]
          _ = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := he_L
      exact add_right_cancel h1
    have hd1_le_len' : d₁ ≤ len' := by
      have h1 : (j₁ + 1) + d₁ ≤ (j₁ + 1) + len' := by
        rw [hp1_eq, hsh1]; exact le_trans (le_of_lt hp1_lt_end) hend_len
      exact le_of_add_le_add_left h1
    set len'' := len' - d₁
    have hlen''_eq : d₁ + len'' = len' := add_tsub_self_of_le hd1_le_len'
    have hsh1R : dagP c d offP (j₁ + 1) 1 + len'' = j₁ + len := by
      rw [← hp1_eq, ← hsh1, ← hlen''_eq]; ring
    have hsh2R : dagP c d offP (j₂ + 1) 1 + len'' = j₂ + len := by
      rw [← hp2_eq, ← hsh2, ← hlen''_eq]; ring
    have hflip2 : ∀ r < len'',
        FlipTokRelV (dagP c d offP (dagP c d offP (j₂ + 1) 1 + r) 0)
          (dagP c d offP (dagP c d offP (j₁ + 1) 1 + r) 0) := by
      intro r hr
      have h1 : dagP c d offP (j₁ + 1) 1 + r = j₁ + (1 + d₁ + r) := by rw [← hp1_eq]; ring
      have h2 : dagP c d offP (j₂ + 1) 1 + r = j₂ + (1 + d₁ + r) := by rw [← hp2_eq]; ring
      have hlt : 1 + d₁ + r < len := by
        rw [← hlen_eq, ← hlen''_eq]
        have : 1 + d₁ + r = (d₁ + r) + 1 := by ring
        rw [this]; exact add_lt_add_left (add_lt_add_right hr d₁) 1
      rw [h1, h2]; exact hflip (1 + d₁ + r) hlt
    have ⟨he_R, _, hv_R⟩ := parse_term_eq_sound hT hP len'' _ _ len''
      ⟨hp1_lt, hp2_lt, his1_2, his2_2, hsh1R.symm ▸ hj1le, hsh2R.symm ▸ hj2le,
       by rw [← hend1, hsh1R]; exact hend_len, by rw [← hend1, hsh1R]; exact hend_len, hflip2⟩
    have hend_eq : dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ := by
      have h1 : (dagP c d offP j₁ 1 + j₂) + (1 + d₁) = (dagP c d offP j₂ 1 + j₁) + (1 + d₁) := by
        rw [hend1, hend2]
        calc dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + j₂ + (1 + d₁)
            = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + ((j₂ + 1) + d₁) := by ring
          _ = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + dagP c d offP (j₂ + 1) 1 := by rw [hp2_eq]
          _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + dagP c d offP (j₁ + 1) 1 := he_R
          _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + ((j₁ + 1) + d₁) := by rw [← hp1_eq]
          _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + j₁ + (1 + d₁) := by ring
      exact add_right_cancel h1
    refine ⟨hend_eq, fun e fv => ?_⟩
    rcases ht2_rel with h9 | h10 | h11 | h12
    · have h1_10 : dagP c d offP j₁ 0 = 10 := hfp.2.2.1 h9
      have hf2_2 : dagF c d offF (dagP c d offP j₂ 2) 0 = 2 :=
        add_right_cancel (by rw [hfn2, h9]; norm_num : _ + 7 = (2 : V) + 7)
      have hf1_3 : dagF c d offF (dagP c d offP j₁ 2) 0 = 3 :=
        add_right_cancel (by rw [hfn1, h1_10]; norm_num : _ + 7 = (3 : V) + 7)
      rw [satV_neq hF hn1_lt hf1_3, satV_eq hF hn2_lt hf2_2,
          hfa1_1, hfa1_2, hfa2_1, hfa2_2, hv_L e fv, hv_R e fv]
    · have h1_9 : dagP c d offP j₁ 0 = 9 := hfp.2.2.2.1 h10
      have hf2_3 : dagF c d offF (dagP c d offP j₂ 2) 0 = 3 :=
        add_right_cancel (by rw [hfn2, h10]; norm_num : _ + 7 = (3 : V) + 7)
      have hf1_2 : dagF c d offF (dagP c d offP j₁ 2) 0 = 2 :=
        add_right_cancel (by rw [hfn1, h1_9]; norm_num : _ + 7 = (2 : V) + 7)
      rw [satV_eq hF hn1_lt hf1_2, satV_neq hF hn2_lt hf2_3,
          hfa1_1, hfa1_2, hfa2_1, hfa2_2, hv_L e fv, hv_R e fv, not_not]
    · have h1_12 : dagP c d offP j₁ 0 = 12 := hfp.2.2.2.2.1 h11
      have hf2_4 : dagF c d offF (dagP c d offP j₂ 2) 0 = 4 :=
        add_right_cancel (by rw [hfn2, h11]; norm_num : _ + 7 = (4 : V) + 7)
      have hf1_5 : dagF c d offF (dagP c d offP j₁ 2) 0 = 5 :=
        add_right_cancel (by rw [hfn1, h1_12]; norm_num : _ + 7 = (5 : V) + 7)
      rw [satV_nlt hF hn1_lt hf1_5, satV_lt hF hn2_lt hf2_4,
          hfa1_1, hfa1_2, hfa2_1, hfa2_2, hv_L e fv, hv_R e fv]
    · have h1_11 : dagP c d offP j₁ 0 = 11 := hfp.2.2.2.2.2.1 h12
      have hf2_5 : dagF c d offF (dagP c d offP j₂ 2) 0 = 5 :=
        add_right_cancel (by rw [hfn2, h12]; norm_num : _ + 7 = (5 : V) + 7)
      have hf1_4 : dagF c d offF (dagP c d offP j₁ 2) 0 = 4 :=
        add_right_cancel (by rw [hfn1, h1_11]; norm_num : _ + 7 = (4 : V) + 7)
      rw [satV_lt hF hn1_lt hf1_4, satV_nlt hF hn2_lt hf2_5,
          hfa1_1, hfa1_2, hfa2_1, hfa2_2, hv_L e fv, hv_R e fv, not_not]
  · -- `tok₂ ∈ {13, 14}` (`⋏` / `⋎`)
    have ht1_bin : dagP c d offP j₁ 0 = 13 ∨ dagP c d offP j₁ 0 = 14 := by
      rcases ht2_bin with h | h
      · exact Or.inr (hfp.2.2.2.2.2.2.1 h)
      · exact Or.inl (hfp.2.2.2.2.2.2.2.1 h)
    have ⟨hj1_1, his1_1, hp1_lt, his1_2, hend1, hfn1, hfa1_1, hfa1_2⟩ :
        j₁ + 1 < nP ∧ dagP c d offP (j₁ + 1) 3 = 1 ∧
        dagP c d offP (j₁ + 1) 1 < nP ∧ dagP c d offP (dagP c d offP (j₁ + 1) 1) 3 = 1 ∧
        dagP c d offP j₁ 1 = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 ∧
        dagF c d offF (dagP c d offP j₁ 2) 0 + 7 = dagP c d offP j₁ 0 ∧
        dagF c d offF (dagP c d offP j₁ 2) 1 = dagP c d offP (j₁ + 1) 2 ∧
        dagF c d offF (dagP c d offP j₁ 2) 2 = dagP c d offP (dagP c d offP (j₁ + 1) 1) 2 := by
      rcases hf1case with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ |
          ⟨_, a, b, c', d', e', f', g', h'⟩ | ⟨h | h, _⟩
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
      · exact ⟨a, b, c', d', e', f', g', h'⟩
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_bin with ht | ht <;> rw [ht] at h <;> norm_num at h
    set len' := len - 1
    have hlen_eq : len' + 1 = len := sub_one_add_one h0_lt_len
    have hm_pos : 0 < m :=
      lt_of_add_lt_add_left (lt_of_lt_of_le (by simpa using hok1.1) hend_m)
    set m' := m - 1
    have hm_eq : m' + 1 = m := sub_one_add_one hm_pos
    have hm'_lt : m' < m := hm_eq ▸ lt_add_one m'
    have hsh1 : (j₁ + 1) + len' = j₁ + len := by rw [← hlen_eq]; ring
    have hsh2 : (j₂ + 1) + len' = j₂ + len := by rw [← hlen_eq]; ring
    have hshm : (j₁ + 1) + m' = j₁ + m := by rw [← hm_eq]; ring
    have hp1_lt_end : dagP c d offP (j₁ + 1) 1 < dagP c d offP j₁ 1 := by
      rw [hend1]; exact (hP _ hp1_lt).1
    have hflip1 : ∀ r < len',
        FlipTokRelV (dagP c d offP ((j₂ + 1) + r) 0) (dagP c d offP ((j₁ + 1) + r) 0) := by
      intro r hr
      have h1 : (j₁ + 1) + r = j₁ + (r + 1) := by ring
      have h2 : (j₂ + 1) + r = j₂ + (r + 1) := by ring
      rw [h1, h2]; exact hflip (r + 1) (hlen_eq ▸ add_lt_add_left hr 1)
    have ⟨he_L, hsat_L⟩ := ih m' hm'_lt (j₁ + 1) (j₂ + 1) len'
      ⟨hj1_1, hj2_1, his1_1, his2_1, hsh1.symm ▸ hj1le, hsh2.symm ▸ hj2le,
       le_trans (le_of_lt hp1_lt_end) (hsh1.symm ▸ hend_len),
       le_trans (le_of_lt hp1_lt_end) (hshm.symm ▸ hend_m), hflip1⟩
    set d₁ := dagP c d offP (j₁ + 1) 1 - (j₁ + 1)
    have hp1_eq : (j₁ + 1) + d₁ = dagP c d offP (j₁ + 1) 1 :=
      add_tsub_self_of_le (le_of_lt (hP (j₁ + 1) hj1_1).1)
    have hp2_eq : (j₂ + 1) + d₁ = dagP c d offP (j₂ + 1) 1 := by
      have h1 : ((j₂ + 1) + d₁) + (j₁ + 1) = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := by
        calc ((j₂ + 1) + d₁) + (j₁ + 1) = ((j₁ + 1) + d₁) + (j₂ + 1) := by ring
          _ = dagP c d offP (j₁ + 1) 1 + (j₂ + 1) := by rw [hp1_eq]
          _ = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := he_L
      exact add_right_cancel h1
    have hd1_le_len' : d₁ ≤ len' := by
      have h1 : (j₁ + 1) + d₁ ≤ (j₁ + 1) + len' := by
        rw [hp1_eq, hsh1]; exact le_trans (le_of_lt hp1_lt_end) hend_len
      exact le_of_add_le_add_left h1
    set len'' := len' - d₁
    have hlen''_eq : d₁ + len'' = len' := add_tsub_self_of_le hd1_le_len'
    have hd1_le_m' : d₁ ≤ m' := by
      have h1 : (j₁ + 1) + d₁ ≤ (j₁ + 1) + m' := by
        rw [hp1_eq, hshm]; exact le_trans (le_of_lt hp1_lt_end) hend_m
      exact le_of_add_le_add_left h1
    set m'' := m' - d₁
    have hm''_eq : d₁ + m'' = m' := add_tsub_self_of_le hd1_le_m'
    have hm''_lt : m'' < m := lt_of_le_of_lt (by rw [← hm''_eq]; exact le_add_self) hm'_lt
    have hsh1R : dagP c d offP (j₁ + 1) 1 + len'' = j₁ + len := by
      rw [← hp1_eq, ← hsh1, ← hlen''_eq]; ring
    have hsh2R : dagP c d offP (j₂ + 1) 1 + len'' = j₂ + len := by
      rw [← hp2_eq, ← hsh2, ← hlen''_eq]; ring
    have hshmR : dagP c d offP (j₁ + 1) 1 + m'' = j₁ + m := by
      rw [← hp1_eq, ← hshm, ← hm''_eq]; ring
    have hflip2 : ∀ r < len'',
        FlipTokRelV (dagP c d offP (dagP c d offP (j₂ + 1) 1 + r) 0)
          (dagP c d offP (dagP c d offP (j₁ + 1) 1 + r) 0) := by
      intro r hr
      have h1 : dagP c d offP (j₁ + 1) 1 + r = j₁ + (1 + d₁ + r) := by rw [← hp1_eq]; ring
      have h2 : dagP c d offP (j₂ + 1) 1 + r = j₂ + (1 + d₁ + r) := by rw [← hp2_eq]; ring
      have hlt : 1 + d₁ + r < len := by
        rw [← hlen_eq, ← hlen''_eq]
        have : 1 + d₁ + r = (d₁ + r) + 1 := by ring
        rw [this]; exact add_lt_add_left (add_lt_add_right hr d₁) 1
      rw [h1, h2]; exact hflip (1 + d₁ + r) hlt
    have ⟨he_R, hsat_R⟩ := ih m'' hm''_lt _ _ len''
      ⟨hp1_lt, hp2_lt, his1_2, his2_2, hsh1R.symm ▸ hj1le, hsh2R.symm ▸ hj2le,
       by rw [← hend1, hsh1R]; exact hend_len, by rw [← hend1, hshmR]; exact hend_m, hflip2⟩
    have hend_eq : dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ := by
      have h1 : (dagP c d offP j₁ 1 + j₂) + (1 + d₁) = (dagP c d offP j₂ 1 + j₁) + (1 + d₁) := by
        rw [hend1, hend2]
        calc dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + j₂ + (1 + d₁)
            = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + ((j₂ + 1) + d₁) := by ring
          _ = dagP c d offP (dagP c d offP (j₁ + 1) 1) 1 + dagP c d offP (j₂ + 1) 1 := by rw [hp2_eq]
          _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + dagP c d offP (j₁ + 1) 1 := he_R
          _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + ((j₁ + 1) + d₁) := by rw [← hp1_eq]
          _ = dagP c d offP (dagP c d offP (j₂ + 1) 1) 1 + j₁ + (1 + d₁) := by ring
      exact add_right_cancel h1
    refine ⟨hend_eq, fun e fv => ?_⟩
    rcases ht2_bin with h13 | h14
    · have h1_14 : dagP c d offP j₁ 0 = 14 := hfp.2.2.2.2.2.2.1 h13
      have hf2_6 : dagF c d offF (dagP c d offP j₂ 2) 0 = 6 :=
        add_right_cancel (by rw [hfn2, h13]; norm_num : _ + 7 = (6 : V) + 7)
      have hf1_7 : dagF c d offF (dagP c d offP j₁ 2) 0 = 7 :=
        add_right_cancel (by rw [hfn1, h1_14]; norm_num : _ + 7 = (7 : V) + 7)
      rw [satV_or hF hRk hn1_lt hf1_7, satV_and hF hRk hn2_lt hf2_6,
          hfa1_1, hfa1_2, hfa2_1, hfa2_2, hsat_L e fv, hsat_R e fv]
      exact not_and_or.symm
    · have h1_13 : dagP c d offP j₁ 0 = 13 := hfp.2.2.2.2.2.2.2.1 h14
      have hf2_7 : dagF c d offF (dagP c d offP j₂ 2) 0 = 7 :=
        add_right_cancel (by rw [hfn2, h14]; norm_num : _ + 7 = (7 : V) + 7)
      have hf1_6 : dagF c d offF (dagP c d offP j₁ 2) 0 = 6 :=
        add_right_cancel (by rw [hfn1, h1_13]; norm_num : _ + 7 = (6 : V) + 7)
      rw [satV_and hF hRk hn1_lt hf1_6, satV_or hF hRk hn2_lt hf2_7,
          hfa1_1, hfa1_2, hfa2_1, hfa2_2, hsat_L e fv, hsat_R e fv]
      exact not_or.symm
  · -- `tok₂ ∈ {15, 16}` (`∀¹` / `∃¹`)
    have ht1_q : dagP c d offP j₁ 0 = 15 ∨ dagP c d offP j₁ 0 = 16 := by
      rcases ht2_q with h | h
      · exact Or.inr (hfp.2.2.2.2.2.2.2.2.1 h)
      · exact Or.inl (hfp.2.2.2.2.2.2.2.2.2 h)
    have ⟨hj1_1, his1_1, hend1, hfn1, hfa1_1⟩ :
        j₁ + 1 < nP ∧ dagP c d offP (j₁ + 1) 3 = 1 ∧
        dagP c d offP j₁ 1 = dagP c d offP (j₁ + 1) 1 ∧
        dagF c d offF (dagP c d offP j₁ 2) 0 + 7 = dagP c d offP j₁ 0 ∧
        dagF c d offF (dagP c d offP j₁ 2) 1 = dagP c d offP (j₁ + 1) 2 := by
      rcases hf1case with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ |
          ⟨_, a, b, c', d', e'⟩
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · rcases ht1_q with ht | ht <;> rw [ht] at h <;> norm_num at h
      · exact ⟨a, b, c', d', e'⟩
    set len' := len - 1
    have hlen_eq : len' + 1 = len := sub_one_add_one h0_lt_len
    have hm_pos : 0 < m :=
      lt_of_add_lt_add_left (lt_of_lt_of_le (by simpa using hok1.1) hend_m)
    set m' := m - 1
    have hm_eq : m' + 1 = m := sub_one_add_one hm_pos
    have hm'_lt : m' < m := hm_eq ▸ lt_add_one m'
    have hsh1 : (j₁ + 1) + len' = j₁ + len := by rw [← hlen_eq]; ring
    have hsh2 : (j₂ + 1) + len' = j₂ + len := by rw [← hlen_eq]; ring
    have hshm : (j₁ + 1) + m' = j₁ + m := by rw [← hm_eq]; ring
    have hflip' : ∀ r < len',
        FlipTokRelV (dagP c d offP ((j₂ + 1) + r) 0) (dagP c d offP ((j₁ + 1) + r) 0) := by
      intro r hr
      have h1 : (j₁ + 1) + r = j₁ + (r + 1) := by ring
      have h2 : (j₂ + 1) + r = j₂ + (r + 1) := by ring
      rw [h1, h2]; exact hflip (r + 1) (hlen_eq ▸ add_lt_add_left hr 1)
    have ⟨he_c, hsat_c⟩ := ih m' hm'_lt (j₁ + 1) (j₂ + 1) len'
      ⟨hj1_1, hj2_1, his1_1, his2_1, hsh1.symm ▸ hj1le, hsh2.symm ▸ hj2le,
       by rw [← hend1, hsh1]; exact hend_len, by rw [← hend1, hshm]; exact hend_m, hflip'⟩
    have hend_eq : dagP c d offP j₁ 1 + j₂ = dagP c d offP j₂ 1 + j₁ := by
      have h1 : (dagP c d offP j₁ 1 + j₂) + 1 = (dagP c d offP j₂ 1 + j₁) + 1 := by
        rw [hend1, hend2]
        calc dagP c d offP (j₁ + 1) 1 + j₂ + 1 = dagP c d offP (j₁ + 1) 1 + (j₂ + 1) := by ring
          _ = dagP c d offP (j₂ + 1) 1 + (j₁ + 1) := he_c
          _ = dagP c d offP (j₂ + 1) 1 + j₁ + 1 := by ring
      exact add_right_cancel h1
    refine ⟨hend_eq, fun e fv => ?_⟩
    rcases ht2_q with h15 | h16
    · have h1_16 : dagP c d offP j₁ 0 = 16 := hfp.2.2.2.2.2.2.2.2.1 h15
      have hf2_8 : dagF c d offF (dagP c d offP j₂ 2) 0 = 8 :=
        add_right_cancel (by rw [hfn2, h15]; norm_num : _ + 7 = (8 : V) + 7)
      have hf1_9 : dagF c d offF (dagP c d offP j₁ 2) 0 = 9 :=
        add_right_cancel (by rw [hfn1, h1_16]; norm_num : _ + 7 = (9 : V) + 7)
      rw [satV_exs hT hF hN hRk hn1_lt hf1_9, satV_all hT hF hN hRk hn2_lt hf2_8,
          hfa1_1, hfa2_1]
      simp only [hsat_c _ fv]
      exact not_forall.symm
    · have h1_15 : dagP c d offP j₁ 0 = 15 := hfp.2.2.2.2.2.2.2.2.2 h16
      have hf2_9 : dagF c d offF (dagP c d offP j₂ 2) 0 = 9 :=
        add_right_cancel (by rw [hfn2, h16]; norm_num : _ + 7 = (9 : V) + 7)
      have hf1_8 : dagF c d offF (dagP c d offP j₁ 2) 0 = 8 :=
        add_right_cancel (by rw [hfn1, h1_15]; norm_num : _ + 7 = (8 : V) + 7)
      rw [satV_all hT hF hN hRk hn1_lt hf1_8, satV_exs hT hF hN hRk hn2_lt hf2_9,
          hfa1_1, hfa2_1]
      simp only [hsat_c _ fv]
      exact not_exists.symm

end HornerAndParse

/-! ### 5. Step Soundness, Model-Theoretic Consistency, and `𝗣𝗔` Provability -/

section StepSoundnessAndMain

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Soundness of all 12 proof step rules in `ValidDAGVAt true` inside any model `V ⊧* 𝗣𝗔`. -/
private lemma stepRecOkV_sound
    {c d nT nF nR nS nP offF offR offS offP offH offD offPow : V}
    (hT : ∀ i < nT, TermRecOkV c d i)
    (hF : ∀ i < nF, FormStructOkV c d nT nF offF i)
    (hN : ∀ i < nF, FormNegOkV c d nF offF i)
    (hRk : ∀ i < nF, dagF c d offF i 5 ≤ 10 ∧ dagF c d offF i 6 ≤ 10)
    (hR : ∀ e < nR, RwRecOkV c d nT nF offF offR e)
    (hP : ∀ j < nP, ParseRecOkV c d nT nF nP offF offP j)
    (hH : ∀ j < nP, HornerOkV c d offP offH offD offPow j)
    (hS : ∀ i < nS, StepRecOkV true c d nT nF nR nP offF offR offS offP offH offD offPow i) :
    ∀ i < nS, ∀ fv, SatV c d nF offF (dagS c d offS i 0) 0 fv := by
  have : 𝚫ᴬ_[11].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
    (satV_definable c d nF offF).of_lt (by dsimp; omega)
  refine pa_order_induction 𝚷 11
    (P := fun i => i < nS → ∀ fv, SatV c d nF offF (dagS c d offS i 0) 0 fv)
    (by definability) ?_
  intro i ih hi fv
  have hok := hS i hi
  unfold StepRecOkV at hok
  rcases hok with ⟨hform_lt, _, _, hrule⟩
  rcases hrule with
      ⟨_, _, _, ht0⟩ |
      ⟨_, _, _, p, rhs, q, p', hu1, hu2, rfl⟩ |
      ⟨_, _, _, lhs, rhs, p1, qr, pq, pr, q1, r1, p2, q2, p3, r2,
        hu1, hu2, hu3, hu4, hu5, hu6, rfl, rfl, rfl, rfl⟩ |
      ⟨_, _, _, lhs, rhs, np, nq, q, p, hu1, hu2, hu3, hp_lt, hq_lt, rfl, rfl⟩ |
      ⟨_, _, ha1_lt, lhs, rhs, hu1, hlhs_lt, ht8, hrf, hrk, hrd, hrs, hrdst⟩ |
      ⟨_, _, _, lhs, rhs, ap, aq, p1, q1, hu1, hlhs_lt, hu2, ht8l, hu3,
        hap_lt, haq_lt, ht8p, ht8q, hap1, haq1⟩ |
      ⟨_, _, ha1_lt, lhs, rhs, hu1, hrhs_lt, ht8, hrf, hrk, hrd, hrs, hrdst⟩ |
      ⟨_, ha2_lt, hp3, hp2, m, _, hend, hHorner⟩ |
      ⟨_, ha1_lt, ha2_lt, phi0, rhs, stepAll, conclAll, phi1, phiS,
        hu1, hu2, hstep_lt, hconcl_lt, ht8s, ht8c, hu3, _, _, hphi1_eq,
        hr1f, hr1k, ht0_z, hr1d, hr1s, hr1dst, hr2f, hr2k, hr2d, hr2s, hr2dst, _⟩ |
      ⟨_, ha1_lt, ha2_lt, p, q, hu1, rfl, rfl⟩ |
      ⟨_, ha1_lt, ha2_lt, ht8, hrf, hrk, hrd, hrs, hrdst⟩ |
      ⟨_, ha1_lt, ha2_lt, ha3_lt, ha4_lt, ha31_lt, hp3_f, hp3_n, hp3_14, hp4_f, hp4_n,
        hpL_lt, hpL_n, len, _, hL_eq, hA_eq, hHorner⟩
  · -- Rule 0: `⊤`
    exact satV_verum hF hform_lt ht0
  · -- Rule 1: `p → (q → p)`
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    have ⟨_, _, h2⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu2
    rw [h1, h2]
    exact fun hp _ => hp
  · -- Rule 2: `(p → (q → r)) → ((p → q) → (p → r))`
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    have ⟨_, _, h2⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu2
    have ⟨_, _, h3⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu3
    have ⟨_, _, h4⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu4
    have ⟨_, _, h5⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu5
    have ⟨_, _, h6⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu6
    rw [h1, h2, h3, h4, h5, h6]
    exact fun h1' h2' hp => h1' hp (h2' hp)
  · -- Rule 3: `(∼p → ∼q) → (q → p)`
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    have ⟨_, _, h2⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu2
    have ⟨_, _, h3⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu3
    rw [h1, h2, h3, satV_neg hF hN hRk hp_lt, satV_neg hF hN hRk hq_lt]
    intro himp hq
    by_contra hnp
    exact himp hnp hq
  · -- Rule 4: `(∀¹ φ) → φ[t/#0]`
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    rw [h1, satV_all hT hF hN hRk hlhs_lt ht8]
    intro hall
    have hrw := (rwRecOkV_sound hT hF hN hRk hR _ ha1_lt).2 hrf |>.1 hrk
      0 (termValV c d 0 fv (dagR c d offR (dagS c d offS i 2) 2) ∷ 0) fv
      (by rw [hrd]; exact envSubst0_zero _ 0)
    rw [hrdst, hrs] at hrw
    exact hrw.mpr (hall _)
  · -- Rule 5: `(∀¹ (p₁ → q₁)) → ((∀¹ p₁) → (∀¹ q₁))`
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    have ⟨_, _, h2⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu2
    rw [h1, h2, satV_all hT hF hN hRk hlhs_lt ht8l,
        satV_all hT hF hN hRk hap_lt ht8p, satV_all hT hF hN hRk haq_lt ht8q,
        hap1, haq1]
    intro hall1 hall2 x
    have ⟨_, _, h3⟩ := satV_unwrapImp hF hN hRk (e := x ∷ 0) (fv := fv) hu3
    exact h3.mp (hall1 x) (hall2 x)
  · -- Rule 6: `lhs → (∀¹ lhs↑)`
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    rw [h1, satV_all hT hF hN hRk hrhs_lt ht8]
    intro hlhs x
    have hrw := (rwRecOkV_sound hT hF hN hRk hR _ ha1_lt).2 hrf |>.2.2.2 hrk
      (x ∷ 0) 0 fv (by rw [hrd]; exact envAgreeLt_zero (x ∷ 0) 0)
    rw [hrdst, hrs] at hrw
    exact hrw.mpr hlhs
  · -- Rule 7: `𝗣𝗔⁻` axiom via Horner Polish code
    have hmem_list : paMinusAxioms[m.val]'(by rw [paMinusAxioms_length]; exact m.isLt) ∈ paMinusAxioms :=
      List.getElem_mem _
    have hmem_pa : paMinusAxioms[m.val]'(by rw [paMinusAxioms_length]; exact m.isLt) ∈ 𝗣𝗔⁻ :=
      (mem_paMinusAxioms_iff _).mp hmem_list
    have hmod : V↓[ℒₒᵣ] ⊧ paMinusAxioms[m.val]'(by rw [paMinusAxioms_length]; exact m.isLt) :=
      Semantics.modelsSet_iff.mp (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻) hmem_pa
    rw [← hp2]
    exact (parse_sent_horner_sound hT hF hN hRk hP hH _ ha2_lt hp3 hend hHorner fv).mpr hmod
  · -- Rule 8: Induction axiom
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    have ⟨_, _, h2⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu2
    rw [h1, h2, satV_all hT hF hN hRk hstep_lt ht8s, satV_all hT hF hN hRk hconcl_lt ht8c,
        ← hphi1_eq]
    intro hbase hstep
    have : 𝚺ᴬ_[10].DefinableRel₃ (SatV c d nF offF : V → V → V → Prop) :=
      satV_definable c d nF offF
    refine pa_succ_induction 𝚺 10
      (P := fun x => SatV c d nF offF phi1 (x ∷ 0) fv) (by definability) ?_ ?_
    · have hz : termValV c d 0 fv (dagR c d offR (dagS c d offS i 2) 2) = 0 :=
        termValV_zero ht0_z
      have hrw := (rwRecOkV_sound hT hF hN hRk hR _ ha1_lt).2 hr1f |>.1 hr1k
        0 (0 ∷ 0) fv (by rw [hr1d, hz]; exact envSubst0_zero 0 0)
      rw [hr1dst, hr1s] at hrw
      exact hrw.mp hbase
    · intro x hx
      have ⟨_, _, h3⟩ := satV_unwrapImp hF hN hRk (e := x ∷ 0) (fv := fv) hu3
      have hphiS : SatV c d nF offF phiS (x ∷ 0) fv := h3.mp (hstep x) hx
      have hrw := (rwRecOkV_sound hT hF hN hRk hR _ ha2_lt).2 hr2f |>.2.1 hr2k
        (x ∷ 0) ((x + 1) ∷ 0) fv (by rw [hr2d]; exact envSubstSucc_zero x 0)
      rw [hr2dst, hr2s] at hrw
      exact hrw.mp hphiS
  · -- Rule 9: Modus Ponens
    have ⟨_, _, h1⟩ := satV_unwrapImp hF hN hRk (e := 0) (fv := fv) hu1
    exact (h1.mp (ih _ ha1_lt (lt_trans ha1_lt hi) fv)) (ih _ ha2_lt (lt_trans ha2_lt hi) fv)
  · -- Rule 10: Generalization
    rw [satV_all hT hF hN hRk hform_lt ht8]
    intro x
    have hrw := (rwRecOkV_sound hT hF hN hRk hR _ ha2_lt).2 hrf |>.2.2.1 hrk
      (x ∷ 0) 0 fv (by rw [hrd]; exact envAgreeLt_zero (x ∷ 0) 0)
    rw [hrdst, hrs] at hrw
    exact hrw.mpr (ih _ ha1_lt (lt_trans ha1_lt hi) _)
  · -- Rule 11: `ParseMP`
    have hok3 := hP _ ha3_lt; unfold ParseRecOkV at hok3
    have ⟨hn3_lt, hisL, hfn7, hfa1, hfa2⟩ :
        dagP c d offP (dagS c d offS i 4) 2 < nF ∧
        dagP c d offP (dagS c d offS i 4 + 1) 3 = 1 ∧
        dagF c d offF (dagP c d offP (dagS c d offS i 4) 2) 0 = 7 ∧
        dagF c d offF (dagP c d offP (dagS c d offS i 4) 2) 1 =
          dagP c d offP (dagS c d offS i 4 + 1) 2 ∧
        dagF c d offF (dagP c d offP (dagS c d offS i 4) 2) 2 =
          dagP c d offP (dagP c d offP (dagS c d offS i 4 + 1) 1) 2 := by
      rcases hok3.2.2 with ⟨h, _⟩ |
          ⟨_, hn, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ |
            ⟨_, _, hl, _, _, _, hfn, ha1', ha2'⟩ | ⟨h | h, _⟩⟩
      all_goals try (rw [hp3_14] at h; norm_num at h)
      · rw [hp3_f] at h; exact (_root_.one_ne_zero h).elim
      · have hf7 : dagF c d offF (dagP c d offP (dagS c d offS i 4) 2) 0 = 7 :=
          add_right_cancel (by rw [hfn, hp3_14]; norm_num : _ + 7 = (7 : V) + 7)
        exact ⟨hn, hl, hf7, ha1', ha2'⟩
    have h1 := ih _ ha1_lt (lt_trans ha1_lt hi) fv
    have h2 := ih _ ha2_lt (lt_trans ha2_lt hi) fv
    rw [← hp3_n, satV_or hF hRk hn3_lt hfn7, hfa1, hfa2, hpL_n] at h1
    rw [← hp4_n] at h2
    have hL_le : (dagS c d offS i 4 + 1) + len ≤ nP := by rw [hL_eq]; exact le_of_lt hpL_lt
    have hA_le : dagS c d offS i 5 + len ≤ nP := by rw [hA_eq]; exact (hP _ ha4_lt).2.1
    have hdual_toks := horner_dual_tokens hP hH len (dagS c d offS i 4 + 1) (dagS c d offS i 5)
      hL_le hA_le (by rw [hL_eq, hA_eq]; exact hHorner)
    have ⟨_, hdual_sat⟩ := parse_form_dual_sound hT hF hN hRk hP len
      (dagS c d offS i 4 + 1) (dagS c d offS i 5) len
      ⟨ha31_lt, ha4_lt, hisL, hp4_f, hL_le, hA_le,
       le_of_eq hL_eq.symm, le_of_eq hL_eq.symm, hdual_toks⟩
    rcases h1 with hL | hR
    · exact ((hdual_sat 0 fv).mp hL h2).elim
    · exact hR

/-- Model-theoretic bounded consistency of `𝗜𝚺₁` in every model of `𝗣𝗔`. -/
theorem not_boxCoreV_isigma1_bot {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : V) :
    ¬ BoxCoreV true k (sentCode ⊥ : V) := by
  rintro ⟨c, d, nT, _, nF, _, nR, _, nS, _, nP, _, conclP, hconclP_lt, hv⟩
  unfold ValidDAGVAt at hv
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT_all, hF_all, hR, hP_all, hS, hConcl⟩
  have hT : ∀ i < nT, TermRecOkV c d i := fun i hi => (hT_all i hi).1
  have hF : ∀ i < nF, FormStructOkV c d nT nF (dagOffF nT) i := fun i hi => (hF_all i hi).1
  have hN : ∀ i < nF, FormNegOkV c d nF (dagOffF nT) i := fun i hi => (hF_all i hi).2.1
  have hRk : ∀ i < nF, dagF c d (dagOffF nT) i 5 ≤ 10 ∧ dagF c d (dagOffF nT) i 6 ≤ 10 :=
    fun i hi => (hF_all i hi).2.2
  have hP : ∀ j < nP, ParseRecOkV c d nT nF nP (dagOffF nT) (dagOffP nT nF nR nS) j :=
    fun j hj => (hP_all j hj).1
  have hH : ∀ j < nP, HornerOkV c d (dagOffP nT nF nR nS) (dagOffH nT nF nR nS nP)
      (dagOffD nT nF nR nS nP) (dagOffPow nT nF nR nS nP) j :=
    fun j hj => (hP_all j hj).2
  rcases hConcl with ⟨lastIdx, hlast_lt, _, hEFQ | hNorm⟩
  · have hsat := stepRecOkV_sound hT hF hN hRk hR hP hH hS lastIdx hlast_lt 0
    exact satV_falsum hF hEFQ.1 hEFQ.2 hsat
  · rcases hNorm with ⟨hp3, hp2, len, _, hlen_eq, hHorner⟩
    have hokP := hP conclP hconclP_lt
    have h0_lt_len : 0 < len :=
      lt_of_add_lt_add_left (by simpa [hlen_eq] using hokP.1 : conclP + 0 < conclP + len)
    set len' := len - 1
    have hlen'_eq : len' + 1 = len := sub_one_add_one h0_lt_len
    have hlen'_lt : len' < nP := by
      have h1 : len' < len := hlen'_eq ▸ lt_add_one len'
      have h2 : len ≤ conclP + len := le_add_self
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (hlen_eq ▸ hokP.2.1)
    have hHc := (hH conclP hconclP_lt).1
    have hPow := (hH len' hlen'_lt).2.2
    have hcode_bot : ((sentCode ⊥ : ℕ) : V) = 8 := by
      have : sentCode ⊥ = 8 := rfl
      rw [this]; norm_num
    have heq : dagP c d (dagOffP nT nF nR nS) conclP 0 +
          32 * dagH c d (dagOffH nT nF nR nS nP) (conclP + 1) =
        8 + 32 * (dagP32 c d (dagOffPow nT nF nR nS nP) len' *
          dagH c d (dagOffH nT nF nR nS nP) (dagP c d (dagOffP nT nF nR nS) conclP 1)) := by
      rw [← hHc, hHorner, hcode_bot, ← hlen'_eq, hPow]; ring
    have htok8 : dagP c d (dagOffP nT nF nR nS) conclP 0 = 8 :=
      (mod32_unique (parseRecOkV_tok_lt_32 hokP) (by norm_num) heq).1
    have ⟨hn_lt, hfn1⟩ :
        dagP c d (dagOffP nT nF nR nS) conclP 2 < nF ∧
        dagF c d (dagOffF nT) (dagP c d (dagOffP nT nF nR nS) conclP 2) 0 = 1 := by
      unfold ParseRecOkV at hokP
      rcases hokP.2.2 with ⟨h, _⟩ |
          ⟨_, hn, ⟨h, _⟩ | ⟨_, _, hf1⟩ | ⟨h | h | h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩⟩
      all_goals try (rw [htok8] at h; norm_num at h)
      · rw [hp3] at h; exact (_root_.one_ne_zero h).elim
      · exact ⟨hn, hf1⟩
    rw [hp2] at hn_lt hfn1
    have hsat := stepRecOkV_sound hT hF hN hRk hR hP hH hS lastIdx hlast_lt 0
    exact satV_falsum hF hn_lt hfn1 hsat

/-- `1`-ary arithmetic semisentence stating that `𝗜𝚺₁` has no DAG proof of `⊥` of length `≤ #0`. -/
def conISigma1Body : ArithmeticSemisentence 1 :=
  ∼ Semiformula.subst boxISigma1Semi ![#0, bnumAt 1 (sentCode ⊥)]

/-- Substituting the binary numeral `bnum k` into `conISigma1Body` yields `∼ boxISigma1 k ⊥`. -/
theorem subst_conISigma1Body (k : ℕ) :
    Semiformula.subst conISigma1Body ![bnum k] = ∼ boxISigma1 k ⊥ := by
  change Semiformula.rew (Rew.subst ![bnum k])
      (∼ (Rew.subst ![#0, bnumAt 1 (sentCode ⊥)] ▹ boxISigma1Semi)) =
    ∼ (Rew.subst ![bnum k, bnum (sentCode ⊥)] ▹ boxISigma1Semi)
  rw [LogicalConnective.HomClass.map_neg]
  congr 1
  change (Rew.subst ![bnum k] ▹ (Rew.subst ![#0, bnumAt 1 (sentCode ⊥)] ▹ boxISigma1Semi)) = _
  rw [← TransitiveRewriting.comp_app]
  have hrew : (Rew.subst ![bnum k]).comp (Rew.subst ![#0, bnumAt 1 (sentCode ⊥)]) =
      Rew.subst ![bnum k, bnum (sentCode ⊥)] := by
    ext x
    · fin_cases x
      · simp [Rew.comp_app, Rew.subst]
      · simp only [Rew.comp_app, bnumAt, bnum]
        exact rew_bnumAux (Rew.subst ![bnum k]) (sentCode ⊥)
    · exact Empty.elim x
  rw [hrew]

/-- `𝗣𝗔` proves the universal bounded consistency of `𝗜𝚺₁`. -/
theorem pa_proves_forall_not_boxISigma1_bot :
    𝗣𝗔 ⊢ ∀¹ conISigma1Body := by
  apply Arithmetic.complete.{0} 𝗣𝗔
  intro V _ _
  simp only [Semantics.Models, Semiformula.eval_all, conISigma1Body,
    LogicalConnective.HomClass.map_neg, Semiformula.subst, Semiformula.eval_substs]
  intro k
  have hv : Semiterm.val ![k] Empty.elim ∘ ![#0, bnumAt 1 (sentCode ⊥)] =
      ![k, (sentCode ⊥ : V)] := by
    funext i; fin_cases i
    · simp
    · simp [bnumAt, bnumAux_val]
  rw [hv]
  exact fun h => not_boxCoreV_isigma1_bot k ((boxISigma1Semi_eval k (sentCode ⊥ : V)).mp h)

end StepSoundnessAndMain

end SOA.Logic.ArithPA
