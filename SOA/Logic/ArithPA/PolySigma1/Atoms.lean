import SOA.Logic.ArithPA.PolySigma1.NumArith

set_option autoImplicit false

/-!
# Atomic formulas at numerals

* `box_lt_num`, `box_neq_num`, `box_nlt_num`, `box_refl_num`: comparisons of numerals.
* `box_term`: every term at numerals equals the numeral of its value.
* `box_atom_eq`, `box_atom_neq`, `box_atom_lt`, `box_atom_nlt`: a true atomic formula at numerals
  is boxed at a length polynomial in the bit lengths.
* `compile_atom_eq`: the equational case in the form of the compilation theorem.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Composition of polynomial bounds -/

/-- The index of the bound of a power. -/
def plPow (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => plPow j m * j + plPow j m + j

lemma PL.pow {L a : V} {j : ℕ} (hL : 1 ≤ L) (h : PL L a j) : ∀ m : ℕ, PL L (a ^ m) (plPow j m)
  | 0 => by
    show PL L (a ^ 0) 1
    simpa using PL.nat hL 1
  | m + 1 => by rw [pow_succ]; exact PL.mul hL (PL.pow hL h m) h

/-- A bound in `M`, where `M` is bounded in `L`. -/
lemma PL.comp {L M a : V} {j k : ℕ} (hL : 1 ≤ L) (hM : PL L M j) (h : PL M a k) :
    PL L a (k * plPow j k + k + plPow j k) :=
  (PL.mul hL (PL.nat hL k) (PL.pow hL hM k)).le h

lemma PL.succ {L : V} (hL : 1 ≤ L) : PL L (L + 1) (1 + 1) := by
  have h := PL.add hL (PL.self (L := L)) (PL.nat hL 1)
  simpa using h

lemma PL.one {L : V} (hL : 1 ≤ L) : PL L (1 : V) 1 := by simpa using PL.nat hL 1

lemma PL.rfl' (L : V) (k : ℕ) : PL L ((k : V) * L ^ k) k := le_refl _

lemma termIs_bvar' {n : ℕ} {E : Fin n → V} {x : Fin n} {a : V} (h : E x = a) : TermIs #x E a :=
  h ▸ TermIs.bvar E x

/-! ### Comparisons of numerals -/

/-- `#0 = #1`. -/
def eqF2 : SmallD0 2 := .eq #0 #1
/-- `#0 ≠ #1`. -/
def neqF2 : SmallD0 2 := .neq #0 #1
/-- `#0 < #1`. -/
def ltF2 : SmallD0 2 := .lt #0 #1
/-- `#0 ≮ #1`. -/
def nltF2 : SmallD0 2 := .nlt #0 #1

theorem box_add_M : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y M : V),
    1 ≤ M → ‖x‖ ≤ M → ‖y‖ ≤ M → BoxCoreV true ((k : V) * M ^ k) (sb addEq ![x, y, x + y]) := by
  obtain ⟨K, hK⟩ := box_add
  exact ⟨_, fun {V} _ _ x y M h1 hx hy =>
    box_of_PL (PL.comp h1 (PL.add h1 (PL.add h1 PL.self PL.self) (PL.nat h1 2)) (le_refl _))
      (hK x y (M + M + ((2 : ℕ) : V)) (by
        push_cast; exact add_le_add (add_le_add hx hy) (le_refl _)))⟩

theorem box_mul_M : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y M : V),
    1 ≤ M → ‖x‖ ≤ M → ‖y‖ ≤ M → BoxCoreV true ((k : V) * M ^ k) (sb mulEq ![x, y, x * y]) := by
  obtain ⟨K, hK⟩ := box_mul
  exact ⟨_, fun {V} _ _ x y M h1 hx hy =>
    box_of_PL (PL.comp h1 (PL.add h1 (PL.add h1 PL.self PL.self) (PL.nat h1 2)) (le_refl _))
      (hK x y (M + M + ((2 : ℕ) : V)) (by
        push_cast; exact add_le_add (add_le_add hx hy) (le_refl _)))⟩

theorem box_succ_M : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y M : V),
    1 ≤ M → ‖y‖ ≤ M → BoxCoreV true ((k : V) * M ^ k) (sb succEq ![y, y + 1]) := by
  obtain ⟨K, hK⟩ := box_succ
  exact ⟨_, fun {V} _ _ y M h1 hy =>
    box_of_PL (PL.comp h1 (PL.succ h1) (le_refl _))
      (hK y (M + 1) (add_le_add hy (le_refl _)))⟩

theorem box_refl_num : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x M : V),
    1 ≤ M → ‖x‖ ≤ M → BoxCoreV true ((k : V) * M ^ k) (sb eqF2 ![x, x]) := by
  obtain ⟨c, hc⟩ := d0_inst (eqF2.subst (![#0, #0] : Fin 2 → ArithTerm 1))
    (fun V _ _ e => by simp [SmallD0.eval_subst, eqF2])
  exact ⟨_, fun {V} _ _ x M h1 hx =>
    have e1 : sb (eqF2.subst (![#0, #0] : Fin 2 → ArithTerm 1)) ![x] = sb eqF2 ![x, x] :=
      sb_subst eqF2 (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.bvar _ 0) termIs_nil))
    box_of_PL (PL.mul h1 (PL.nat h1 c) (PL.succ h1))
      (by simpa [e1] using hc ![x] M (len_vcons hx len_vnil))⟩

theorem box_lt_num : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y M : V),
    1 ≤ M → ‖x‖ ≤ M → ‖y‖ ≤ M → x < y → BoxCoreV true ((k : V) * M ^ k) (sb ltF2 ![x, y]) := by
  obtain ⟨ks, hs⟩ := box_succ_M
  obtain ⟨ka, ha⟩ := box_add_M
  obtain ⟨c, hc⟩ := d0_rule2 (succEq.subst (![#2, #3] : Fin 2 → ArithTerm 4))
    (addEq.subst (![#0, #3, #1] : Fin 3 → ArithTerm 4))
    (ltF2.subst (![#0, #1] : Fin 2 → ArithTerm 4)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, succEq, addEq, ltF2]
      intro h h'; rw [← h', ← h]; exact lt_add_of_pos_right _ (by simp))
  refine ⟨c * (1 + 1) + c + (1 + 1) + (ks + ka), fun {V} _ _ x y M h1 hx hy hxy => ?_⟩
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp hxy)
  have hy' : y = x + (d + 1) := by rw [hd]; ring
  have hdl : ‖d‖ ≤ M := le_trans (length_monotone (by rw [hd]; exact le_add_self)) hy
  have hsl : ‖d + 1‖ ≤ M := le_trans (length_monotone (by rw [hy']; exact le_add_self)) hy
  have e1 : sb (succEq.subst (![#2, #3] : Fin 2 → ArithTerm 4)) ![x, y, d, d + 1] =
      sb succEq ![d, d + 1] :=
    sb_subst succEq (termIs_cons (TermIs.bvar _ 2) (termIs_cons (TermIs.bvar _ 3) termIs_nil))
  have e2 : sb (addEq.subst (![#0, #3, #1] : Fin 3 → ArithTerm 4)) ![x, y, d, d + 1] =
      sb addEq ![x, d + 1, x + (d + 1)] := by
    rw [← hy']
    exact sb_subst addEq (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.bvar _ 3)
      (termIs_cons (TermIs.bvar _ 1) termIs_nil)))
  have e3 : sb (ltF2.subst (![#0, #1] : Fin 2 → ArithTerm 4)) ![x, y, d, d + 1] =
      sb ltF2 ![x, y] :=
    sb_subst ltF2 (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.bvar _ 1) termIs_nil))
  have h := hc ![x, y, d, d + 1] M _ _
    (len_vcons hx (len_vcons hy (len_vcons hdl (len_vcons hsl len_vnil))))
    (by rw [e1]; exact hs d M h1 hdl) (by rw [e2]; exact ha x (d + 1) M h1 hx hsl)
  rw [e3] at h
  exact box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.succ h1))
    (PL.add h1 (le_refl _) (le_refl _))) h

theorem box_neq_num : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y M : V),
    1 ≤ M → ‖x‖ ≤ M → ‖y‖ ≤ M → x ≠ y → BoxCoreV true ((k : V) * M ^ k) (sb neqF2 ![x, y]) := by
  obtain ⟨kl, hl⟩ := box_lt_num
  obtain ⟨c₁, h₁⟩ := d0_rule1 ltF2 neqF2 (fun V _ _ e => by
    simp [ltF2, neqF2]; exact fun h => ne_of_lt h)
  obtain ⟨c₂, h₂⟩ := d0_rule1 (ltF2.subst (![#1, #0] : Fin 2 → ArithTerm 2)) neqF2
    (fun V _ _ e => by
      simp [SmallD0.eval_subst, ltF2, neqF2]; exact fun h => ne_of_gt h)
  refine ⟨(c₁ + c₂) * (1 + 1) + (c₁ + c₂) + (1 + 1) + kl,
    fun {V} _ _ x y M h1 hx hy hxy => ?_⟩
  have hp : ∀ c : ℕ, c ≤ c₁ + c₂ → PL M ((c : V) * (M + 1) + (kl : V) * M ^ kl)
      ((c₁ + c₂) * (1 + 1) + (c₁ + c₂) + (1 + 1) + kl) := fun c hcc =>
    (PL.add h1 (PL.mul h1 (PL.nat h1 (c₁ + c₂)) (PL.succ h1)) (le_refl _)).le
      (add_le_add (mul_le_mul (Nat.cast_le.mpr hcc) (le_refl _) (by simp) (by simp)) (le_refl _))
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact box_of_PL (hp c₁ (Nat.le_add_right _ _))
      (h₁ ![x, y] M _ (len_vcons hx (len_vcons hy len_vnil)) (hl x y M h1 hx hy hlt))
  · have e1 : sb (ltF2.subst (![#1, #0] : Fin 2 → ArithTerm 2)) ![x, y] = sb ltF2 ![y, x] :=
      sb_subst ltF2 (termIs_cons (TermIs.bvar _ 1) (termIs_cons (TermIs.bvar _ 0) termIs_nil))
    exact box_of_PL (hp c₂ (Nat.le_add_left _ _))
      (h₂ ![x, y] M _ (len_vcons hx (len_vcons hy len_vnil))
        (by rw [e1]; exact hl y x M h1 hy hx hgt))

theorem box_nlt_num : ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y M : V),
    1 ≤ M → ‖x‖ ≤ M → ‖y‖ ≤ M → ¬x < y → BoxCoreV true ((k : V) * M ^ k) (sb nltF2 ![x, y]) := by
  obtain ⟨ka, ha⟩ := box_add_M
  obtain ⟨c, hc⟩ := d0_rule1 (addEq.subst (![#1, #2, #0] : Fin 3 → ArithTerm 3))
    (nltF2.subst (![#0, #1] : Fin 2 → ArithTerm 3)) (fun V _ _ e => by
      simp [SmallD0.eval_subst, addEq, nltF2]
      intro h; rw [← h]; exact le_self_add)
  refine ⟨c * (1 + 1) + c + (1 + 1) + ka, fun {V} _ _ x y M h1 hx hy hxy => ?_⟩
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp (not_lt.mp hxy)
  have hdl : ‖d‖ ≤ M := le_trans (length_monotone (by rw [hd]; exact le_add_self)) hx
  have e1 : sb (addEq.subst (![#1, #2, #0] : Fin 3 → ArithTerm 3)) ![x, y, d] =
      sb addEq ![y, d, y + d] := by
    rw [← hd]
    exact sb_subst addEq (termIs_cons (TermIs.bvar _ 1) (termIs_cons (TermIs.bvar _ 2)
      (termIs_cons (TermIs.bvar _ 0) termIs_nil)))
  have e3 : sb (nltF2.subst (![#0, #1] : Fin 2 → ArithTerm 3)) ![x, y, d] = sb nltF2 ![x, y] :=
    sb_subst nltF2 (termIs_cons (TermIs.bvar _ 0) (termIs_cons (TermIs.bvar _ 1) termIs_nil))
  have h := hc ![x, y, d] M _ (len_vcons hx (len_vcons hy (len_vcons hdl len_vnil)))
    (by rw [e1]; exact ha y d M h1 hy hdl)
  rw [e3] at h
  exact box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.succ h1))
    (le_refl _)) h

/-! ### Terms at numerals -/

/-- `t = #0`, in the variables of `t` behind a new one. -/
def evalEq {n : ℕ} (t : ArithTerm n) : SmallD0 (n + 1) := .eq (Rew.bShift t) #0

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma eval_evalEq_subst {n m : ℕ} (t : ArithTerm n) (a : ArithTerm m) (w : Fin n → ArithTerm m)
    (e : Fin m → V) :
    V ⊧/e ((evalEq t).subst (a :> w)).toForm ↔ t.valb (fun i => (w i).valb e) = a.valb e := by
  rw [SmallD0.eval_subst, comp_vecCons, evalEq, SmallD0.eval_eq, valb_bShift]
  simp [Function.comp_def]

lemma nat_mul_le {d D : ℕ} (h : d ≤ D) (L : V) : (d : V) * L ≤ (D : V) * L :=
  mul_le_mul (Nat.cast_le.mpr h) (le_refl _) (by simp) (by simp)

/-- The value of a term has length linear in the lengths of its arguments. -/
theorem valb_len {n : ℕ} (t : ArithTerm n) :
    ∃ d : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → ‖t.valb e‖ ≤ (d : V) * L := by
  induction t with
  | bvar x => exact ⟨1, fun {V} _ _ e L _ he => by simpa using he x⟩
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      have hv : v = ![] := Matrix.empty_eq v
      subst hv
      refine ⟨0, fun {V} _ _ e L _ _ => ?_⟩
      change ‖(tZero : ArithTerm n).valb e‖ ≤ _
      simp
    | 0, .one =>
      have hv : v = ![] := Matrix.empty_eq v
      subst hv
      refine ⟨1, fun {V} _ _ e L h1 _ => ?_⟩
      change ‖(tOne : ArithTerm n).valb e‖ ≤ _
      simpa using h1
    | 2, .add =>
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      obtain ⟨d₁, h₁⟩ := ih 0
      obtain ⟨d₂, h₂⟩ := ih 1
      refine ⟨d₁ + d₂ + 1, fun {V} _ _ e L h1 he => ?_⟩
      rw [hv]
      change ‖(tAdd (v 0) (v 1)).valb e‖ ≤ _
      rw [tAdd_valb]
      calc ‖(v 0).valb e + (v 1).valb e‖ ≤ ‖(v 0).valb e‖ + ‖(v 1).valb e‖ + 1 :=
            length_add_le' _ _
        _ ≤ (d₁ : V) * L + (d₂ : V) * L + L :=
            add_le_add (add_le_add (h₁ e L h1 he) (h₂ e L h1 he)) h1
        _ = ((d₁ + d₂ + 1 : ℕ) : V) * L := by push_cast; ring
    | 2, .mul =>
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      obtain ⟨d₁, h₁⟩ := ih 0
      obtain ⟨d₂, h₂⟩ := ih 1
      refine ⟨d₁ + d₂, fun {V} _ _ e L h1 he => ?_⟩
      rw [hv]
      change ‖(tMul (v 0) (v 1)).valb e‖ ≤ _
      rw [tMul_valb]
      calc ‖(v 0).valb e * (v 1).valb e‖ ≤ ‖(v 0).valb e‖ + ‖(v 1).valb e‖ := length_mul_le _ _
        _ ≤ (d₁ : V) * L + (d₂ : V) * L := add_le_add (h₁ e L h1 he) (h₂ e L h1 he)
        _ = ((d₁ + d₂ : ℕ) : V) * L := by push_cast; ring

/-- A binary operation applied to two evaluated terms. -/
theorem box_op_of {n : ℕ} (t₁ t₂ t : ArithTerm n) (opF : SmallD0 3)
    (hop : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (c : V),
      V ⊧/![t₁.valb e, t₂.valb e, c] opF.toForm → t.valb e = c) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V)
      (z M a₁ a₂ a₃ : V), (∀ i, ‖e i‖ ≤ M) → ‖t₁.valb e‖ ≤ M → ‖t₂.valb e‖ ≤ M → ‖z‖ ≤ M →
      BoxCoreV true a₁ (sb (evalEq t₁) (t₁.valb e :> e)) →
      BoxCoreV true a₂ (sb (evalEq t₂) (t₂.valb e :> e)) →
      BoxCoreV true a₃ (sb opF ![t₁.valb e, t₂.valb e, z]) →
      BoxCoreV true ((c : V) * (M + 1) + (a₁ + a₂ + a₃)) (sb (evalEq t) (z :> e)) := by
  obtain ⟨c, hc⟩ := d0_rule3
    ((evalEq t₁).subst ((#0 : ArithTerm (n + 3)) :> fun i => #i.succ.succ.succ))
    ((evalEq t₂).subst ((#1 : ArithTerm (n + 3)) :> fun i => #i.succ.succ.succ))
    (opF.subst (![#0, #1, #2] : Fin 3 → ArithTerm (n + 3)))
    ((evalEq t).subst ((#2 : ArithTerm (n + 3)) :> fun i => #i.succ.succ.succ))
    (fun V _ _ e h1 h2 h3 => by
      rw [eval_evalEq_subst] at h1 h2 ⊢
      rw [SmallD0.eval_subst] at h3
      simp only [valb_bvar] at h1 h2 ⊢
      refine hop V (fun i => e i.succ.succ.succ) (e 2) ?_
      rw [h1, h2]
      have hv : Semiterm.valb e ∘ (![#0, #1, #2] : Fin 3 → ArithTerm (n + 3)) =
          ![e 0, e 1, e 2] := by
        funext i; fin_cases i <;> rfl
      rw [hv] at h3; exact h3)
  refine ⟨c, fun {V} _ _ e z M a₁ a₂ a₃ he hv₁ hv₂ hz b₁ b₂ b₃ => ?_⟩
  have e1 : sb ((evalEq t₁).subst ((#0 : ArithTerm (n + 3)) :> fun i => #i.succ.succ.succ))
      (t₁.valb e :> t₂.valb e :> z :> e) = sb (evalEq t₁) (t₁.valb e :> e) :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (fun i => termIs_bvar' (by simp)))
  have e2 : sb ((evalEq t₂).subst ((#1 : ArithTerm (n + 3)) :> fun i => #i.succ.succ.succ))
      (t₁.valb e :> t₂.valb e :> z :> e) = sb (evalEq t₂) (t₂.valb e :> e) :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (fun i => termIs_bvar' (by simp)))
  have e3 : sb (opF.subst (![#0, #1, #2] : Fin 3 → ArithTerm (n + 3)))
      (t₁.valb e :> t₂.valb e :> z :> e) = sb opF ![t₁.valb e, t₂.valb e, z] :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (termIs_cons (termIs_bvar' (by simp))
      (termIs_cons (termIs_bvar' (by simp)) termIs_nil)))
  have e4 : sb ((evalEq t).subst ((#2 : ArithTerm (n + 3)) :> fun i => #i.succ.succ.succ))
      (t₁.valb e :> t₂.valb e :> z :> e) = sb (evalEq t) (z :> e) :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (fun i => termIs_bvar' (by simp)))
  have h := hc (t₁.valb e :> t₂.valb e :> z :> e) M a₁ a₂ a₃
    (len_vcons hv₁ (len_vcons hv₂ (len_vcons hz he)))
    (by rw [e1]; exact b₁) (by rw [e2]; exact b₂) (by rw [e3]; exact b₃)
  rw [e4] at h
  exact h

/-- A binary relation between two evaluated terms. -/
theorem box_rel_of {n : ℕ} (t u : ArithTerm n) (relF : SmallD0 2) (φ : SmallD0 n)
    (hrel : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V),
      V ⊧/![t.valb e, u.valb e] relF.toForm → V ⊧/e φ.toForm) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V)
      (M a₁ a₂ a₃ : V), (∀ i, ‖e i‖ ≤ M) → ‖t.valb e‖ ≤ M → ‖u.valb e‖ ≤ M →
      BoxCoreV true a₁ (sb (evalEq t) (t.valb e :> e)) →
      BoxCoreV true a₂ (sb (evalEq u) (u.valb e :> e)) →
      BoxCoreV true a₃ (sb relF ![t.valb e, u.valb e]) →
      BoxCoreV true ((c : V) * (M + 1) + (a₁ + a₂ + a₃)) (sb φ e) := by
  obtain ⟨c, hc⟩ := d0_rule3
    ((evalEq t).subst ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
    ((evalEq u).subst ((#1 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
    (relF.subst (![#0, #1] : Fin 2 → ArithTerm (n + 2)))
    (φ.subst (fun i => (#i.succ.succ : ArithTerm (n + 2))))
    (fun V _ _ e h1 h2 h3 => by
      rw [eval_evalEq_subst] at h1 h2
      rw [SmallD0.eval_subst] at h3 ⊢
      simp only [valb_bvar] at h1 h2
      have hv : Semiterm.valb e ∘ (![#0, #1] : Fin 2 → ArithTerm (n + 2)) = ![e 0, e 1] := by
        funext i; fin_cases i <;> rfl
      rw [hv, ← h1, ← h2] at h3
      exact hrel V (fun i => e i.succ.succ) h3)
  refine ⟨c, fun {V} _ _ e M a₁ a₂ a₃ he hv₁ hv₂ b₁ b₂ b₃ => ?_⟩
  have e1 : sb ((evalEq t).subst ((#0 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
      (t.valb e :> u.valb e :> e) = sb (evalEq t) (t.valb e :> e) :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (fun i => termIs_bvar' (by simp)))
  have e2 : sb ((evalEq u).subst ((#1 : ArithTerm (n + 2)) :> fun i => #i.succ.succ))
      (t.valb e :> u.valb e :> e) = sb (evalEq u) (u.valb e :> e) :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (fun i => termIs_bvar' (by simp)))
  have e3 : sb (relF.subst (![#0, #1] : Fin 2 → ArithTerm (n + 2)))
      (t.valb e :> u.valb e :> e) = sb relF ![t.valb e, u.valb e] :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (termIs_cons (termIs_bvar' (by simp))
      termIs_nil))
  have e4 : sb (φ.subst (fun i => (#i.succ.succ : ArithTerm (n + 2))))
      (t.valb e :> u.valb e :> e) = sb φ e :=
    sb_subst _ (fun i => termIs_bvar' (by simp))
  have h := hc (t.valb e :> u.valb e :> e) M a₁ a₂ a₃ (len_vcons hv₁ (len_vcons hv₂ he))
    (by rw [e1]; exact b₁) (by rw [e2]; exact b₂) (by rw [e3]; exact b₃)
  rw [e4] at h
  exact h

universe u

/-! ### Every term is the numeral of its value -/

lemma bShift_tZero {n : ℕ} : Rew.bShift (tZero : ArithTerm n) = tZero := by
  unfold tZero; rw [Rew.func]; congr 1; exact Matrix.empty_eq _

lemma bShift_tOne {n : ℕ} : Rew.bShift (tOne : ArithTerm n) = tOne := by
  unfold tOne; rw [Rew.func]; congr 1; exact Matrix.empty_eq _

theorem box_term_bvar {n : ℕ} (x : Fin n) :
    ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) →
      BoxCoreV true ((k : V) * L ^ k)
        (sb (evalEq (#x : ArithTerm n)) ((#x : ArithTerm n).valb e :> e)) := by
  obtain ⟨k, hk⟩ := box_refl_num
  refine ⟨k, fun {V} _ _ e L h1 he => ?_⟩
  have hf : evalEq (#x : ArithTerm n) = eqF2.subst (![#x.succ, #0] : Fin 2 → ArithTerm (n + 1)) := by
    simp [evalEq, eqF2, SmallD0.subst]
  have e1 : sb (eqF2.subst (![#x.succ, #0] : Fin 2 → ArithTerm (n + 1))) (e x :> e) =
      sb eqF2 ![e x, e x] :=
    sb_subst _ (termIs_cons (termIs_bvar' (by simp)) (termIs_cons (termIs_bvar' (by simp))
      termIs_nil))
  rw [valb_bvar, hf, e1]
  exact hk (e x) L h1 (he x)

theorem box_term_zero {n : ℕ} :
    ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) →
      BoxCoreV true ((k : V) * L ^ k)
        (sb (evalEq (tZero : ArithTerm n)) ((tZero : ArithTerm n).valb e :> e)) := by
  obtain ⟨k, hk⟩ := box_refl_num
  refine ⟨k, fun {V} _ _ e L h1 he => ?_⟩
  have hf : evalEq (tZero : ArithTerm n) = eqF2.subst (![tZero, #0] : Fin 2 → ArithTerm (n + 1)) := by
    rw [evalEq, bShift_tZero]; simp [eqF2, SmallD0.subst, tZero]
  have e1 : sb (eqF2.subst (![tZero, #0] : Fin 2 → ArithTerm (n + 1))) ((0 : V) :> e) =
      sb eqF2 ![(0 : V), 0] :=
    sb_subst _ (termIs_cons (TermIs.zero _) (termIs_cons (termIs_bvar' (by simp)) termIs_nil))
  rw [tZero_valb, hf, e1]
  exact hk 0 L h1 (by simp)

theorem box_term_one {n : ℕ} :
    ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) →
      BoxCoreV true ((k : V) * L ^ k)
        (sb (evalEq (tOne : ArithTerm n)) ((tOne : ArithTerm n).valb e :> e)) := by
  obtain ⟨k, hk⟩ := box_refl_num
  refine ⟨k, fun {V} _ _ e L h1 he => ?_⟩
  have hf : evalEq (tOne : ArithTerm n) = eqF2.subst (![tOne, #0] : Fin 2 → ArithTerm (n + 1)) := by
    rw [evalEq, bShift_tOne]; simp [eqF2, SmallD0.subst, tOne]
  have e1 : sb (eqF2.subst (![tOne, #0] : Fin 2 → ArithTerm (n + 1))) ((1 : V) :> e) =
      sb eqF2 ![(1 : V), 1] :=
    sb_subst _ (termIs_cons (TermIs.one _) (termIs_cons (termIs_bvar' (by simp)) termIs_nil))
  rw [tOne_valb, hf, e1]
  exact hk 1 L h1 (by simpa using h1)

theorem box_term_add {n : ℕ} (t₁ t₂ : ArithTerm n)
    (h₁ : ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → BoxCoreV true ((k : V) * L ^ k) (sb (evalEq t₁) (t₁.valb e :> e)))
    (h₂ : ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → BoxCoreV true ((k : V) * L ^ k) (sb (evalEq t₂) (t₂.valb e :> e))) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) →
      BoxCoreV true ((k : V) * L ^ k) (sb (evalEq (tAdd t₁ t₂)) ((tAdd t₁ t₂).valb e :> e)) := by
  obtain ⟨k₁, b₁⟩ := h₁
  obtain ⟨k₂, b₂⟩ := h₂
  obtain ⟨d₁, l₁⟩ := valb_len t₁
  obtain ⟨d₂, l₂⟩ := valb_len t₂
  obtain ⟨d, l⟩ := valb_len (tAdd t₁ t₂)
  obtain ⟨ka, ha⟩ := box_add_M
  obtain ⟨c, hc⟩ := box_op_of t₁ t₂ (tAdd t₁ t₂) addEq (fun V _ _ e c h => by
    simpa [addEq] using h)
  exact ⟨_, fun {V} _ _ e L h1 he =>
    have hLM : L ≤ ((d₁ + d₂ + d + 1 : ℕ) : V) * L := by
      simpa using nat_mul_le (by omega : 1 ≤ d₁ + d₂ + d + 1) L
    have pM : PL L (((d₁ + d₂ + d + 1 : ℕ) : V) * L) _ := PL.mul h1 (PL.nat h1 _) PL.self
    have hv₁ := le_trans (l₁ e L h1 he) (nat_mul_le (by omega : d₁ ≤ d₁ + d₂ + d + 1) L)
    have hv₂ := le_trans (l₂ e L h1 he) (nat_mul_le (by omega : d₂ ≤ d₁ + d₂ + d + 1) L)
    have hz : ‖(tAdd t₁ t₂).valb e‖ ≤ ((d₁ + d₂ + d + 1 : ℕ) : V) * L := by
      have := le_trans (l e L h1 he) (nat_mul_le (by omega : d ≤ d₁ + d₂ + d + 1) L)
      simpa using this
    box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.add h1 pM (PL.one h1)))
      (PL.add h1 (PL.add h1 (PL.rfl' L k₁) (PL.rfl' L k₂))
        (PL.comp h1 pM (PL.rfl' (((d₁ + d₂ + d + 1 : ℕ) : V) * L) ka))))
      (by
        rw [tAdd_valb]
        exact hc e _ _ _ _ _ (fun i => le_trans (he i) hLM) hv₁ hv₂ hz (b₁ e L h1 he)
          (b₂ e L h1 he) (ha _ _ _ (le_trans h1 hLM) hv₁ hv₂))⟩

theorem box_term_mul {n : ℕ} (t₁ t₂ : ArithTerm n)
    (h₁ : ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → BoxCoreV true ((k : V) * L ^ k) (sb (evalEq t₁) (t₁.valb e :> e)))
    (h₂ : ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → BoxCoreV true ((k : V) * L ^ k) (sb (evalEq t₂) (t₂.valb e :> e))) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) →
      BoxCoreV true ((k : V) * L ^ k) (sb (evalEq (tMul t₁ t₂)) ((tMul t₁ t₂).valb e :> e)) := by
  obtain ⟨k₁, b₁⟩ := h₁
  obtain ⟨k₂, b₂⟩ := h₂
  obtain ⟨d₁, l₁⟩ := valb_len t₁
  obtain ⟨d₂, l₂⟩ := valb_len t₂
  obtain ⟨d, l⟩ := valb_len (tMul t₁ t₂)
  obtain ⟨ka, ha⟩ := box_mul_M
  obtain ⟨c, hc⟩ := box_op_of t₁ t₂ (tMul t₁ t₂) mulEq (fun V _ _ e c h => by
    simpa [mulEq] using h)
  exact ⟨_, fun {V} _ _ e L h1 he =>
    have hLM : L ≤ ((d₁ + d₂ + d + 1 : ℕ) : V) * L := by
      simpa using nat_mul_le (by omega : 1 ≤ d₁ + d₂ + d + 1) L
    have pM : PL L (((d₁ + d₂ + d + 1 : ℕ) : V) * L) _ := PL.mul h1 (PL.nat h1 _) PL.self
    have hv₁ := le_trans (l₁ e L h1 he) (nat_mul_le (by omega : d₁ ≤ d₁ + d₂ + d + 1) L)
    have hv₂ := le_trans (l₂ e L h1 he) (nat_mul_le (by omega : d₂ ≤ d₁ + d₂ + d + 1) L)
    have hz : ‖(tMul t₁ t₂).valb e‖ ≤ ((d₁ + d₂ + d + 1 : ℕ) : V) * L := by
      have := le_trans (l e L h1 he) (nat_mul_le (by omega : d ≤ d₁ + d₂ + d + 1) L)
      simpa using this
    box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.add h1 pM (PL.one h1)))
      (PL.add h1 (PL.add h1 (PL.rfl' L k₁) (PL.rfl' L k₂))
        (PL.comp h1 pM (PL.rfl' (((d₁ + d₂ + d + 1 : ℕ) : V) * L) ka))))
      (by
        rw [tMul_valb]
        exact hc e _ _ _ _ _ (fun i => le_trans (he i) hLM) hv₁ hv₂ hz (b₁ e L h1 he)
          (b₂ e L h1 he) (ha _ _ _ (le_trans h1 hLM) hv₁ hv₂))⟩

/-- Every term at numerals is, provably at a polynomial length, the numeral of its value. -/
theorem box_term {n : ℕ} (t : ArithTerm n) :
    ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) →
      BoxCoreV true ((k : V) * L ^ k) (sb (evalEq t) (t.valb e :> e)) := by
  induction t with
  | bvar x => exact box_term_bvar x
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    match ar, f with
    | 0, .zero =>
      have hv : v = ![] := Matrix.empty_eq v
      subst hv
      exact box_term_zero
    | 0, .one =>
      have hv : v = ![] := Matrix.empty_eq v
      subst hv
      exact box_term_one
    | 2, .add =>
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv]
      exact box_term_add (v 0) (v 1) (ih 0) (ih 1)
    | 2, .mul =>
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv]
      exact box_term_mul (v 0) (v 1) (ih 0) (ih 1)

/-! ### Atomic formulas -/

/-- A relation between two terms that holds of their values, from the relation on numerals. -/
theorem box_atom_of {n : ℕ} (t u : ArithTerm n) (relF : SmallD0 2) (φ : SmallD0 n)
    (R : ∀ (V : Type u) [ORingStructure V], V → V → Prop)
    (hrel : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V),
      V ⊧/![t.valb e, u.valb e] relF.toForm → V ⊧/e φ.toForm)
    (hnum : ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y M : V),
      1 ≤ M → ‖x‖ ≤ M → ‖y‖ ≤ M → R V x y → BoxCoreV true ((k : V) * M ^ k) (sb relF ![x, y])) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → R V (t.valb e) (u.valb e) →
      BoxCoreV true ((k : V) * L ^ k) (sb φ e) := by
  obtain ⟨k₁, b₁⟩ := box_term t
  obtain ⟨k₂, b₂⟩ := box_term u
  obtain ⟨d₁, l₁⟩ := valb_len t
  obtain ⟨d₂, l₂⟩ := valb_len u
  obtain ⟨kr, hr⟩ := hnum
  obtain ⟨c, hc⟩ := box_rel_of t u relF φ hrel
  exact ⟨_, fun {V} _ _ e L h1 he hR =>
    have hLM : L ≤ ((d₁ + d₂ + 1 : ℕ) : V) * L := by
      simpa using nat_mul_le (by omega : 1 ≤ d₁ + d₂ + 1) L
    have pM : PL L (((d₁ + d₂ + 1 : ℕ) : V) * L) _ := PL.mul h1 (PL.nat h1 _) PL.self
    have hv₁ := le_trans (l₁ e L h1 he) (nat_mul_le (by omega : d₁ ≤ d₁ + d₂ + 1) L)
    have hv₂ := le_trans (l₂ e L h1 he) (nat_mul_le (by omega : d₂ ≤ d₁ + d₂ + 1) L)
    box_of_PL (PL.add h1 (PL.mul h1 (PL.nat h1 c) (PL.add h1 pM (PL.one h1)))
      (PL.add h1 (PL.add h1 (PL.rfl' L k₁) (PL.rfl' L k₂))
        (PL.comp h1 pM (PL.rfl' (((d₁ + d₂ + 1 : ℕ) : V) * L) kr))))
      (hc e _ _ _ _ (fun i => le_trans (he i) hLM) hv₁ hv₂ (b₁ e L h1 he) (b₂ e L h1 he)
        (hr _ _ _ (le_trans h1 hLM) hv₁ hv₂ hR))⟩

/-- A true equation between terms at numerals. -/
theorem box_atom_eq {n : ℕ} (t u : ArithTerm n) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → t.valb e = u.valb e →
      BoxCoreV true ((k : V) * L ^ k) (sb (.eq t u) e) :=
  box_atom_of t u eqF2 (.eq t u) (fun V _ x y => x = y)
    (fun V _ _ e h => by simpa [eqF2] using h)
    (by
      obtain ⟨k, hk⟩ := box_refl_num
      exact ⟨k, fun {V} _ _ x y M h1 hx _ hxy => by subst hxy; exact hk x M h1 hx⟩)

/-- A true inequation between terms at numerals. -/
theorem box_atom_neq {n : ℕ} (t u : ArithTerm n) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → t.valb e ≠ u.valb e →
      BoxCoreV true ((k : V) * L ^ k) (sb (.neq t u) e) :=
  box_atom_of t u neqF2 (.neq t u) (fun V _ x y => x ≠ y)
    (fun V _ _ e h => by simpa [neqF2] using h) box_neq_num

/-- A true strict inequality between terms at numerals. -/
theorem box_atom_lt {n : ℕ} (t u : ArithTerm n) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → t.valb e < u.valb e →
      BoxCoreV true ((k : V) * L ^ k) (sb (.lt t u) e) :=
  box_atom_of t u ltF2 (.lt t u) (fun V _ x y => x < y)
    (fun V _ _ e h => by simpa [ltF2] using h) box_lt_num

/-- A true negated strict inequality between terms at numerals. -/
theorem box_atom_nlt {n : ℕ} (t u : ArithTerm n) :
    ∃ k : ℕ, ∀ {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin n → V) (L : V),
      1 ≤ L → (∀ i, ‖e i‖ ≤ L) → ¬t.valb e < u.valb e →
      BoxCoreV true ((k : V) * L ^ k) (sb (.nlt t u) e) :=
  box_atom_of t u nltF2 (.nlt t u) (fun V _ x y => ¬x < y)
    (fun V _ _ e h => by simpa [nltF2] using h) box_nlt_num

/-- The bound `k * L ^ k` at `L = ‖W‖ + 1`, in the form of the compilation theorem. -/
lemma compile_shape {k : ℕ} {B W x : V} (h : BoxCoreV true ((k : V) * (‖W‖ + 1) ^ k) x) :
    BoxCoreV true ((k : V) * (B + 1) * (‖W‖ + 1) ^ k) x := by
  refine boxCoreV_mono (mul_le_mul ?_ (le_refl _) (by simp) (by simp)) h
  calc (k : V) = (k : V) * 1 := by simp
    _ ≤ (k : V) * (B + 1) := mul_le_mul (le_refl _) le_add_self (by simp) (by simp)

/-- **Atomic compilation.** A true equation between terms at numerals has, in every model of
`𝗜𝚺₁`, a rank-bounded proof of length polynomial in the bit length of a bound on the numbers. -/
theorem compile_atom_eq {n : ℕ} (t u : ArithTerm n) :
    ∃ C D : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (B W : V) (e : Fin n → V),
      (∀ i : Fin n, e i ≤ W) → (SmallD0.eq t u).EvalBounded B W e →
      BoxCoreV true ((C : V) * (B + 1) * (‖W‖ + 1) ^ D)
        (substBnumVecV (SmallD0.eq t u).toForm e) := by
  obtain ⟨k, hk⟩ := box_atom_eq t u
  exact ⟨k, k, fun {V} _ _ B W e he h => compile_shape
    (hk e (‖W‖ + 1) le_add_self (fun i => le_trans (length_monotone (he i)) le_self_add) h)⟩

end SOA.Logic.ArithPA
