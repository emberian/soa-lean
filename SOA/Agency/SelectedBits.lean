import SOA.Stream.Death
import SOA.Stream.UniversalSemicomputable
import SOA.Solomonoff.Randomness.Prediction

set_option autoImplicit false

/-!
# Universal Prediction of Selected Bits (Lempp–Miller–Ng–Turetsky & Lattimore–Hutter–Gavane)

This file formalises the core positive theorems of Lattimore, Hutter & Gavane (ALT 2011,
arXiv:1107.5531), which power Wyeth & Hutter's Theorem 10 and Theorem 11 (`arXiv:2505.17882`) on
Solomonoff-normalised joint AIXI:

1. **Lempp–Miller–Ng–Turetsky Theorem (`Universal.tendsto_discrete_div_M_zero`, LHG11 Theorem 9)**:
   For every universal monotone machine `U` over a finite alphabet `α`, every lower-semicomputable
   discrete semimeasure `m : List α → ℝ≥0∞` (`∑' x, m x ≤ 1`), and every infinite sequence
   `ω : ℕ → α`,
   `(m (seqTake ω n)).toReal / (M U (seqTake ω n)).toReal → 0` as `n → ∞`
   (specialised to `ω : Tape` as `Universal.tendsto_discrete_div_M_tape_zero`).

2. **Selected-Bits Convergence for `normPred (M U)` (`Universal.tendsto_normPred_selected_bits`,
   LHG11 Theorem 10 / Wyeth–Hutter Theorem 10)**:
   Let `f : List α → Option α` be a total computable partial predictor on a finite alphabet, and let `ω : ℕ → α`
   satisfy `ω n = b` whenever `f (seqTake ω n) = some b`. Along any strictly increasing sequence of
   selected indices `idx : ℕ → ℕ` where `f (seqTake ω (idx i)) = some (ω (idx i))`,
   `(normPred (M U) (seqTake ω (idx i)) (ω (idx i))).toReal → 1` as `i → ∞` for every universal `U`.

## References

* T. Lattimore, M. Hutter, V. Gavane, *Universal Prediction of Selected Bits*, ALT 2011,
  arXiv:1107.5531, Theorems 9 and 10.
* S. Lempp, J. S. Miller, K. M. Ng, D. Turetsky (2010), discrete-to-monotone semimeasure ratio
  theorem (LHG11 Theorem 9).
* C. Wyeth, M. Hutter, *Formalizing Embeddedness Failures in Universal Artificial Intelligence*,
  arXiv:2505.17882 (2025), Theorem 10.
-/

open Finset Filter Topology MeasureTheory
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream

/-! ## Stagewise stream-semimeasure approximations to `M U` -/

namespace SelectedBits

section ApproxM

variable {α : Type} [Primcodable α]

/-- Rational `(num, den)` pair for stage `t` of `M U`: at `t = 0`, `1` on `[]` and `0` on nonempty
words; at `t = s + 1`, `(prefixCount U x s, 2 ^ s)`. -/
def approxMPair (U : MonoMachine α) (t : ℕ) (x : List α) : ℕ × ℕ :=
  if t = 0 then
    if x.isEmpty then (1, 1) else (0, 1)
  else
    (prefixCount U x (t - 1), 2 ^ (t - 1))

theorem approxMPair_snd_ne_zero (U : MonoMachine α) (t : ℕ) (x : List α) :
    (approxMPair U t x).2 ≠ 0 := by
  unfold approxMPair
  split_ifs <;> positivity

theorem computable_approxMPair (U : MonoMachine α) :
    Computable₂ (approxMPair U) := by
  unfold approxMPair
  computable_tac [computable_prefixCount U]

/-- Value in `ℝ≥0∞` of `approxMPair U t x`. -/
noncomputable def approxM (U : MonoMachine α) (t : ℕ) (x : List α) : ℝ≥0∞ :=
  ((approxMPair U t x).1 : ℝ≥0∞) / (approxMPair U t x).2

@[simp] theorem approxM_zero_nil (U : MonoMachine α) : approxM U 0 [] = 1 := by
  simp [approxM, approxMPair]

theorem approxM_zero_of_ne_nil (U : MonoMachine α) {x : List α} (hx : x ≠ []) :
    approxM U 0 x = 0 := by
  simp [approxM, approxMPair, hx]

theorem approxM_succ (U : MonoMachine α) (s : ℕ) (x : List α) :
    approxM U (s + 1) x = (prefixCount U x s : ℝ≥0∞) * 2⁻¹ ^ s := by
  simp [approxM, approxMPair, div_eq_mul_inv, ENNReal.inv_pow]

theorem approxM_succ_eq_tapeMeasure (U : MonoMachine α) (s : ℕ) (x : List α) :
    approxM U (s + 1) x = tapeMeasure {ω : Tape | ω.take s ∈ {p | x <+: U.run p}} := by
  rw [approxM_succ, tapeMeasure_prefix_run]

theorem monotone_approxM (U : MonoMachine α) (x : List α) :
    Monotone fun t => approxM U t x := by
  refine monotone_nat_of_le_succ fun t => ?_
  cases t with
  | zero =>
    by_cases hx : x = []
    · subst hx
      rw [approxM_zero_nil, approxM_succ_eq_tapeMeasure]
      simp
    · rw [approxM_zero_of_ne_nil U hx]
      exact zero_le
  | succ s =>
    rw [approxM_succ, approxM_succ]
    exact monotone_prefixCount_mul U x (Nat.le_succ s)

theorem approxM_le_M (U : MonoMachine α) (t : ℕ) (x : List α) :
    approxM U t x ≤ M U x := by
  cases t with
  | zero =>
    by_cases hx : x = []
    · subst hx; simp [M_nil]
    · rw [approxM_zero_of_ne_nil U hx]; exact zero_le
  | succ s =>
    rw [approxM_succ, M_eq_iSup_prefixCount]
    exact le_iSup (fun n => (prefixCount U x n : ℝ≥0∞) * 2⁻¹ ^ n) s

theorem iSup_approxM (U : MonoMachine α) (x : List α) :
    (⨆ t, approxM U t x) = M U x := by
  refine le_antisymm (iSup_le fun t => approxM_le_M U t x) ?_
  rw [M_eq_iSup_prefixCount]
  refine iSup_le fun s => ?_
  rw [← approxM_succ]
  exact le_iSup (fun t => approxM U t x) (s + 1)

theorem sum_approxM_append_le [Fintype α] (U : MonoMachine α) (t : ℕ) (x : List α) :
    ∑ a : α, approxM U t (x ++ [a]) ≤ approxM U t x := by
  cases t with
  | zero =>
    have h0 : ∀ a : α, approxM U 0 (x ++ [a]) = 0 :=
      fun a => approxM_zero_of_ne_nil U (by simp)
    simp [h0]
  | succ s =>
    simp only [approxM_succ_eq_tapeMeasure]
    let S : α → Set Tape := fun a => {ω : Tape | ω.take s ∈ {p | x ++ [a] <+: U.run p}}
    change ∑ a ∈ Finset.univ, tapeMeasure (S a) ≤ _
    rw [← measure_biUnion_finset]
    · refine measure_mono fun ω hω => ?_
      simp only [Set.mem_iUnion, S] at hω
      obtain ⟨a, _, ha⟩ := hω
      exact (List.prefix_append x [a]).trans ha
    · intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro ω ha hb
      have hsame := (List.prefix_of_prefix_length_le ha hb (by simp)).eq_of_length (by simp)
      exact hab (by simpa using List.append_cancel_left hsame)
    · intro a _
      exact measurableSet_take_mem s _

end ApproxM

/-! ## Bounded-credit cascade semimeasure for Lempp–Miller–Ng–Turetsky -/

section Cascade

variable {α : Type} [Primcodable α]

/-- Stage `t` is admissible for `y` at outer horizon `T` when `approxM U t y ≤ B * mApprox T y`. -/
def stageOK (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y : List α) (T t : ℕ) : Bool :=
  decide ((approxMPair U t y).1 * (qm y T).2 ≤ B * (qm y T).1 * (approxMPair U t y).2)

theorem stageOK_iff (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0) (B : ℕ) (y : List α) (T t : ℕ) :
    stageOK U qm B y T t = true ↔
      approxM U t y ≤ (B : ℝ≥0∞) * (((qm y T).1 : ℝ≥0∞) / (qm y T).2) := by
  simp only [stageOK, decide_eq_true_eq, approxM]
  set n1 := (approxMPair U t y).1
  set d1 := (approxMPair U t y).2
  set n2 := (qm y T).1
  set d2 := (qm y T).2
  have hd1 : (d1 : ℝ≥0∞) ≠ 0 := by exact_mod_cast approxMPair_snd_ne_zero U t y
  have hd2 : (d2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hqm_pos y T
  have hd1_top : (d1 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d1
  have hd2_top : (d2 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d2
  have hswap : ((B : ℝ≥0∞) * n2 / d2) * d1 = ((B : ℝ≥0∞) * n2 * d1) / d2 := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [mul_div_assoc', ENNReal.div_le_iff_le_mul (Or.inl hd1) (Or.inl hd1_top),
    hswap, ENNReal.le_div_iff_mul_le (Or.inl hd2) (Or.inl hd2_top)]
  norm_cast

/-- Largest stage `t ≤ T` satisfying `stageOK U qm B y T t`. -/
def activeStage (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y : List α) (T : ℕ) : ℕ :=
  Nat.findGreatest (fun t => stageOK U qm B y T t = true) T

theorem computable_activeStage (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm : Computable₂ qm) (B : ℕ) :
    Computable₂ (activeStage U qm B) := by
  unfold activeStage stageOK
  computable_tac [computable_approxMPair U]

theorem approxM_activeStage_le (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0) (B : ℕ) {y : List α} (hy : y ≠ []) (T : ℕ) :
    approxM U (activeStage U qm B y T) y ≤ (B : ℝ≥0∞) * (((qm y T).1 : ℝ≥0∞) / (qm y T).2) := by
  rw [← stageOK_iff U hqm_pos B y T]
  have h0 : stageOK U qm B y T 0 = true := by
    rw [stageOK_iff U hqm_pos B y T 0, approxM_zero_of_ne_nil U hy]
    exact zero_le
  exact Nat.findGreatest_spec (P := fun t => stageOK U qm B y T t = true) (Nat.zero_le T) h0

theorem monotone_activeStage (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (B : ℕ) (y : List α) :
    Monotone (activeStage U qm B y) := by
  refine monotone_nat_of_le_succ fun T => ?_
  have hPQ : ∀ t, stageOK U qm B y T t = true → stageOK U qm B y (T + 1) t = true := by
    intro t ht
    rw [stageOK_iff U hqm_pos] at ht ⊢
    exact ht.trans (mul_le_mul_right (hqm_mono y (Nat.le_succ T)) _)
  exact Nat.findGreatest_mono hPQ (Nat.le_succ T)

theorem le_activeStage_of_M_lt (U : MonoMachine α) {m : List α → ℝ≥0∞}
    {qm : List α → ℕ → ℕ × ℕ} (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (hqm_sup : ∀ y, m y = ⨆ T, ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (B : ℕ) {y : List α} (hlt : M U y < (B : ℝ≥0∞) * m y) :
    ∃ T₀ : ℕ, ∀ T, T₀ ≤ T → T ≤ activeStage U qm B y T := by
  rw [hqm_sup y, ENNReal.mul_iSup, lt_iSup_iff] at hlt
  obtain ⟨T₀, hT₀⟩ := hlt
  refine ⟨T₀, fun T hT => ?_⟩
  have hok : stageOK U qm B y T T = true := by
    rw [stageOK_iff U hqm_pos]
    exact (approxM_le_M U T y).trans
      (hT₀.le.trans (mul_le_mul_right (hqm_mono y hT) _))
  exact Nat.le_findGreatest le_rfl hok

/-- Stage-`T` credit contributed by proper nonempty prefix `y` to `z`. -/
noncomputable def creditStage (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y z : List α) (T : ℕ) : ℝ≥0∞ :=
  approxM U (activeStage U qm B y T) z / B

/-- Limiting credit contributed by `y` to `z`. -/
noncomputable def credit (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y z : List α) : ℝ≥0∞ :=
  ⨆ T, creditStage U qm B y z T

theorem monotone_creditStage (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (B : ℕ) (y z : List α) :
    Monotone (creditStage U qm B y z) :=
  fun _ _ h => ENNReal.div_le_div_right
    (monotone_approxM U z (monotone_activeStage U hqm_pos hqm_mono B y h)) _

theorem credit_eq_M_div_of_lt (U : MonoMachine α) {m : List α → ℝ≥0∞}
    {qm : List α → ℕ → ℕ × ℕ} (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (hqm_sup : ∀ y, m y = ⨆ T, ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (B : ℕ) {y : List α} (hlt : M U y < (B : ℝ≥0∞) * m y) (z : List α) :
    credit U qm B y z = M U z / B := by
  obtain ⟨T₀, hT₀⟩ := le_activeStage_of_M_lt U hqm_pos hqm_mono hqm_sup B hlt
  refine le_antisymm (iSup_le fun T => ENNReal.div_le_div_right (approxM_le_M U _ z) _) ?_
  rw [← iSup_approxM U z, ENNReal.iSup_div]
  refine iSup_le fun t => ?_
  refine le_trans ?_ (le_iSup (creditStage U qm B y z) (max T₀ t))
  exact ENNReal.div_le_div_right
    (monotone_approxM U z ((le_max_right T₀ t).trans (hT₀ _ (le_max_left T₀ t)))) _

theorem sum_credit_self_append_le [Fintype α] (U : MonoMachine α) {m : List α → ℝ≥0∞}
    {qm : List α → ℕ → ℕ × ℕ} (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (hqm_sup : ∀ y, m y = ⨆ T, ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    {B : ℕ} (hB : B ≠ 0) {y : List α} (hy : y ≠ []) :
    ∑ a : α, credit U qm B y (y ++ [a]) ≤ m y := by
  simp only [credit]
  rw [ENNReal.finsetSum_iSup_of_monotone
    (fun a => monotone_creditStage U hqm_pos hqm_mono B y (y ++ [a]))]
  rw [hqm_sup y]
  refine iSup_le fun T => le_trans ?_ (le_iSup _ T)
  simp only [creditStage, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hsum := sum_approxM_append_le U (activeStage U qm B y T) y
  have hact := approxM_activeStage_le U hqm_pos B hy T
  have hB0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB
  have hBtop : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
  calc (∑ a : α, approxM U (activeStage U qm B y T) (y ++ [a])) * (B : ℝ≥0∞)⁻¹
      ≤ approxM U (activeStage U qm B y T) y * (B : ℝ≥0∞)⁻¹ := mul_le_mul_left hsum _
    _ ≤ ((B : ℝ≥0∞) * (((qm y T).1 : ℝ≥0∞) / (qm y T).2)) * (B : ℝ≥0∞)⁻¹ :=
        mul_le_mul_left hact _
    _ = ((qm y T).1 : ℝ≥0∞) / (qm y T).2 := by
        rw [mul_comm (B : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hB0 hBtop, mul_one]

theorem sum_credit_append_le [Fintype α] (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (B : ℕ) (y z : List α) :
    ∑ a : α, credit U qm B y (z ++ [a]) ≤ credit U qm B y z := by
  simp only [credit]
  rw [ENNReal.finsetSum_iSup_of_monotone
    (fun a => monotone_creditStage U hqm_pos hqm_mono B y (z ++ [a]))]
  refine iSup_le fun T => le_trans ?_ (le_iSup (creditStage U qm B y z) T)
  simp only [creditStage, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (sum_approxM_append_le U (activeStage U qm B y T) z) _

/-- Bounded-credit cascade semimeasure for Lempp–Miller–Ng–Turetsky. -/
noncomputable def cascade (U : MonoMachine α) (m : List α → ℝ≥0∞)
    (qm : List α → ℕ → ℕ × ℕ) (B : ℕ) (z : List α) : ℝ≥0∞ :=
  if z.isEmpty then 1
  else
    (∑' w : List α, m (z ++ w)) +
      ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z

@[simp] theorem cascade_nil (U : MonoMachine α) (m : List α → ℝ≥0∞)
    (qm : List α → ℕ → ℕ × ℕ) (B : ℕ) :
    cascade U m qm B [] = 1 := by
  simp [cascade]

theorem sum_cascade_append_le [Fintype α] (U : MonoMachine α) {m : List α → ℝ≥0∞}
    (hm_sum : ∑' x : List α, m x ≤ 1)
    {qm : List α → ℕ → ℕ × ℕ} (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (hqm_sup : ∀ y, m y = ⨆ T, ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    {B : ℕ} (hB : B ≠ 0) (z : List α) :
    ∑ a : α, cascade U m qm B (z ++ [a]) ≤ cascade U m qm B z := by
  classical
  have htail_split : ∀ u : List α,
      m u + ∑ a : α, ∑' w : List α, m ((u ++ [a]) ++ w) = ∑' w : List α, m (u ++ w) := by
    intro u
    rw [tsum_eq_add_tsum_ite ([] : List α), List.append_nil]
    congr 1
    let S := {l : List α // l ≠ []}
    let e : (α × List α) ≃ S :=
      { toFun := fun p => ⟨p.1 :: p.2, by simp⟩
        invFun := fun s =>
          match s with
          | ⟨a :: w, _⟩ => (a, w)
        left_inv := fun ⟨a, w⟩ => rfl
        right_inv := fun ⟨l, hl⟩ => by cases l with | nil => contradiction | cons a w => rfl }
    have hfintype : (∑' a : α, ∑' w : List α, m (u ++ a :: w)) =
        ∑ a : α, ∑' w : List α, m (u ++ a :: w) :=
      tsum_fintype fun a => ∑' w : List α, m (u ++ a :: w)
    convert calc (∑ a : α, ∑' w : List α, m ((u ++ [a]) ++ w))
        = ∑ a : α, ∑' w : List α, m (u ++ a :: w) := by simp [List.append_assoc]
      _ = ∑' a : α, ∑' w : List α, m (u ++ a :: w) := hfintype.symm
      _ = ∑' p : α × List α, m (u ++ p.1 :: p.2) :=
          (tsum_prod' (f := fun p : α × List α => m (u ++ p.1 :: p.2))).symm
      _ = ∑' s : S, m (u ++ s.1) := e.tsum_eq (fun s : S => m (u ++ s.1))
      _ = ∑' x : List α, ({l : List α | l ≠ []}).indicator (fun l => m (u ++ l)) x :=
          tsum_subtype ({l : List α | l ≠ []}) (fun l => m (u ++ l))
      _ = ∑' w : List α, if w = [] then 0 else m (u ++ w) := by
          refine tsum_congr fun w => ?_
          by_cases hw : w = [] <;> simp [Set.indicator, hw]
  by_cases hz : z = []
  · subst hz
    rw [cascade_nil]
    have h1 : ∀ a : α, cascade U m qm B ([] ++ [a]) = ∑' w : List α, m ([a] ++ w) := by
      intro a
      simp [cascade]
    simp only [h1]
    calc ∑ a : α, ∑' w : List α, m ([a] ++ w)
        ≤ m [] + ∑ a : α, ∑' w : List α, m (([] ++ [a]) ++ w) := by
          simp only [List.nil_append]
          exact le_add_self
      _ = ∑' w : List α, m ([] ++ w) := htail_split []
      _ = ∑' w : List α, m w := by simp
      _ ≤ 1 := hm_sum
  · have herase_succ : (Finset.range (z.length + 1)).erase 0 =
        insert z.length ((Finset.range z.length).erase 0) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
      have hz_pos : 0 < z.length := List.length_pos_iff.2 hz
      omega
    have hnotmem : z.length ∉ (Finset.range z.length).erase 0 := by simp
    have heach_a : ∀ a : α, cascade U m qm B (z ++ [a]) =
        (∑' w : List α, m ((z ++ [a]) ++ w)) +
          (credit U qm B z (z ++ [a]) +
            ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) (z ++ [a])) := by
      intro a
      have hne : (z ++ [a]).isEmpty = false := by simp
      simp only [cascade, hne, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton,
        herase_succ, Finset.sum_insert hnotmem, List.take_left]
      congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < z.length := Finset.mem_range.1 (Finset.mem_of_mem_erase hk)
      rw [List.take_append_of_le_length hklt.le]
    simp only [heach_a, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.range z.length).erase 0)]
    have hself := sum_credit_self_append_le U hqm_pos hqm_mono hqm_sup hB hz
    have hprev : ∑ k ∈ (Finset.range z.length).erase 0, ∑ a : α, credit U qm B (z.take k) (z ++ [a]) ≤
        ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z :=
      Finset.sum_le_sum fun k _ => sum_credit_append_le U hqm_pos hqm_mono B (z.take k) z
    have hcascade_z : cascade U m qm B z =
        (∑' w : List α, m (z ++ w)) +
          ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z := by
      simp [cascade, hz]
    rw [hcascade_z, ← htail_split z]
    calc (∑ a : α, ∑' w : List α, m ((z ++ [a]) ++ w)) +
          ((∑ a : α, credit U qm B z (z ++ [a])) +
            ∑ x ∈ (Finset.range z.length).erase 0, ∑ y : α, credit U qm B (z.take x) (z ++ [y]))
        ≤ (∑ a : α, ∑' w : List α, m ((z ++ [a]) ++ w)) +
            (m z + ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z) :=
          add_le_add le_rfl (add_le_add hself hprev)
      _ = (m z + ∑ a : α, ∑' w : List α, m ((z ++ [a]) ++ w)) +
            ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z := by
          ac_rfl

theorem lowerSemicomputable_cascade (U : MonoMachine α) {m : List α → ℝ≥0∞}
    (hm : LowerSemicomputable m) {qm : List α → ℕ → ℕ × ℕ}
    (hqm : Computable₂ qm) (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    {B : ℕ} (hB : B ≠ 0) :
    LowerSemicomputable (cascade U m qm B) := by
  have htail : LowerSemicomputable fun z : List α => ∑' w : List α, m (z ++ w) := by
    have hpair : LowerSemicomputable fun p : List α × List α => m (p.1 ++ p.2) := by
      exact hm.comp (by computable_tac)

    exact hpair.tsum
  let cTerm (zT : List α × ℕ) (j : ℕ) : ℕ × ℕ :=
    let p := approxMPair U (activeStage U qm B (zT.1.take (j + 1)) zT.2) zT.1
    (p.1, B * p.2)
  have hcTerm_pos : ∀ z T j, (cTerm (z, T) j).2 ≠ 0 :=
    fun z _ _ => mul_ne_zero hB (approxMPair_snd_ne_zero U _ z)
  have hcTerm_val : ∀ z T j,
      ((cTerm (z, T) j).1 : ℝ≥0∞) / (cTerm (z, T) j).2 =
        creditStage U qm B (z.take (j + 1)) z T := by
    intro z T j
    simp only [cTerm, creditStage, approxM, Nat.cast_mul, div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast hB)) (Or.inl (ENNReal.natCast_ne_top B))]
    ac_rfl
  have hcTerm_comp : Computable₂ cTerm := by
    have htake : Computable fun u : (List α × ℕ) × ℕ => u.1.1.take (u.2 + 1) :=
      Primrec.list_take.to_comp.comp
        (Computable.succ.comp Computable.snd)
        (Computable.fst.comp Computable.fst)
    have hact : Computable fun u : (List α × ℕ) × ℕ =>
        activeStage U qm B (u.1.1.take (u.2 + 1)) u.1.2 :=
      (computable_activeStage U hqm B).comp htake (Computable.snd.comp Computable.fst)
    have hp : Computable fun u : (List α × ℕ) × ℕ =>
        approxMPair U (activeStage U qm B (u.1.1.take (u.2 + 1)) u.1.2) u.1.1 :=
      (computable_approxMPair U).comp hact (Computable.fst.comp Computable.fst)
    exact (Computable.pair (Computable.fst.comp hp)
      (Primrec.nat_mul.to_comp.comp (Computable.const B) (Computable.snd.comp hp))).to₂
  have hcreditSum : LowerSemicomputable fun z : List α =>
      ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z := by
    have hpSum : Computable₂ fun (z : List α) (T : ℕ) => pairSum (cTerm (z, T)) (z.length - 1) :=
      ((computable₂_pairSum hcTerm_comp).comp Computable.id
        ((Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst)
          (Primrec.const 1)).to_comp)).to₂
    refine LowerSemicomputable.of_iSup hpSum
      (fun z T => pairSum_snd_ne_zero (hcTerm_pos z T) (z.length - 1)) fun z => ?_
    have herase_eq : (Finset.range z.length).erase 0 =
        (Finset.range (z.length - 1)).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hk0, hkl⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [herase_eq, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, credit]
    rw [ENNReal.finsetSum_iSup_of_monotone
      (fun j => monotone_creditStage U hqm_pos hqm_mono B (z.take (j + 1)) z)]
    refine iSup_congr fun T => ?_
    rw [pairSum_div (hcTerm_pos z T) (z.length - 1)]
    exact Finset.sum_congr rfl fun j _ => (hcTerm_val z T j).symm
  have hcond : Computable (@List.isEmpty α) := by computable_tac
  refine LowerSemicomputable.congr
    (LowerSemicomputable.ite hcond
      LowerSemicomputable.const_one (htail.add hcreditSum))
    fun z => ?_
  by_cases hz : z = [] <;> simp [cascade, hz]

end Cascade

end SelectedBits

/-! ## Theorem 9 (Lempp–Miller–Ng–Turetsky 2010) -/

/-- **Lempp–Miller–Ng–Turetsky Theorem (LHG11 Theorem 9)**: for every universal monotone machine
`U` over a finite alphabet `α`, every lower-semicomputable discrete semimeasure `m : List α → ℝ≥0∞`
(`∑' x, m x ≤ 1`), and every infinite stream `ω : ℕ → α`,
`(m (seqTake ω n)).toReal / (M U (seqTake ω n)).toReal → 0` as `n → ∞`. -/
theorem _root_.SOA.Solomonoff.Universal.tendsto_discrete_div_M_zero
    {α : Type} [Primcodable α] [Fintype α]
    {U : MonoMachine α} (hU : Universal U) {m : List α → ℝ≥0∞}
    (hm : LowerSemicomputable m) (hm_sum : ∑' x : List α, m x ≤ 1) (ω : ℕ → α) :
    Tendsto (fun n => (m (seqTake ω n)).toReal / (M U (seqTake ω n)).toReal)
      atTop (𝓝 0) := by
  have hfin_hits : ∀ (B : ℕ), B ≠ 0 →
      ∀ᶠ n in atTop, (B : ℝ≥0∞) * m (seqTake ω n) ≤ M U (seqTake ω n) := by
    intro B hB
    obtain ⟨qm, hqm, hqm_pos, hqm_mono, hqm_sup⟩ := hm.standard
    have hcasc_lsc := SelectedBits.lowerSemicomputable_cascade U hm hqm hqm_pos hqm_mono hB
    have hcasc_sum := SelectedBits.sum_cascade_append_le U hm_sum hqm_pos hqm_mono hqm_sup hB
    obtain ⟨T_casc, hT_casc⟩ := exists_monoMachine_M_eq_of_sum_le hcasc_lsc
      (SelectedBits.cascade_nil U m qm B) hcasc_sum
    obtain ⟨c, hc0, hdom⟩ := hU.dominates T_casc
    have hdom' : ∀ z, c * SelectedBits.cascade U m qm B z ≤ M U z := by
      intro z
      simpa [hT_casc] using hdom z
    by_contra hnot_ev
    rw [Filter.not_eventually] at hnot_ev
    have hc_real_pos : 0 < c.toReal := by
      have hle1 : c ≤ 1 := by
        simpa [M_nil] using hdom' []
      exact ENNReal.toReal_pos hc0 (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)
    obtain ⟨K, hK⟩ : ∃ K : ℕ, (B : ℝ) / c.toReal < K := exists_nat_gt _
    have hex_finset : ∀ r : ℕ, ∃ S : Finset ℕ, S.card = r ∧
        ∀ k ∈ S, 1 ≤ k ∧ M U (seqTake ω k) < (B : ℝ≥0∞) * m (seqTake ω k) := by
      intro r
      induction r with
      | zero => exact ⟨∅, rfl, by simp⟩
      | succ r ih =>
        obtain ⟨S, hcard, hS⟩ := ih
        let bound := S.sup id + 1
        have hev_ge : ∀ᶠ n in atTop, bound ≤ n := eventually_ge_atTop bound
        obtain ⟨k, hk_bad, hk_ge⟩ := (hnot_ev.and_eventually hev_ge).exists
        have hk_not_mem : k ∉ S := by
          intro hmem
          have hle : id k ≤ S.sup id := Finset.le_sup (f := id) hmem
          change k ≤ S.sup id at hle
          omega
        refine ⟨insert k S, by simp [Finset.card_insert_of_notMem hk_not_mem, hcard], ?_⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hjS
        · exact ⟨by omega, not_le.1 hk_bad⟩
        · exact hS j hjS
    obtain ⟨S, hScard, hS⟩ := hex_finset K
    let N := S.sup id + 1
    have hS_sub : S ⊆ (Finset.range N).erase 0 := by
      intro k hk
      have hk1 := (hS k hk).1
      have hkle : id k ≤ S.sup id := Finset.le_sup (f := id) hk
      change k ≤ S.sup id at hkle
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    let z := seqTake ω N
    have hz_ne : z ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [z, length_seqTake, List.length_nil] at this
      omega
    have hz_len : z.length = N := length_seqTake ω N
    have hcredit_S : (K : ℝ≥0∞) * (M U z / B) ≤ SelectedBits.cascade U m qm B z := by
      have hsum_eq : ∑ k ∈ S, SelectedBits.credit U qm B (z.take k) z =
          (K : ℝ≥0∞) * (M U z / B) := by
        calc ∑ k ∈ S, SelectedBits.credit U qm B (z.take k) z
            = ∑ _k ∈ S, (M U z / B) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkle : k ≤ N := by
                have h : id k ≤ S.sup id := Finset.le_sup (f := id) hk
                change k ≤ S.sup id at h
                omega
              rw [seqTake_take ω hkle]
              exact SelectedBits.credit_eq_M_div_of_lt U hqm_pos hqm_mono hqm_sup B (hS k hk).2 z
          _ = S.card • (M U z / B) := Finset.sum_const _
          _ = (K : ℝ≥0∞) * (M U z / B) := by rw [hScard, nsmul_eq_mul]
      rw [← hsum_eq]
      calc ∑ k ∈ S, SelectedBits.credit U qm B (z.take k) z
          ≤ ∑ k ∈ (Finset.range z.length).erase 0, SelectedBits.credit U qm B (z.take k) z := by
            rw [hz_len]
            exact Finset.sum_le_sum_of_subset hS_sub
        _ ≤ SelectedBits.cascade U m qm B z := by
            simp [SelectedBits.cascade, hz_ne]
    have hineq : c * ((K : ℝ≥0∞) * (M U z / B)) ≤ M U z :=
      (mul_le_mul_right hcredit_S c).trans (hdom' z)
    have hMz_pos : 0 < M U z := hU.M_pos z
    have hMz_top : M U z ≠ ⊤ := M_ne_top U z
    have hB0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB
    have hBtop : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top B
    have hcK_le : c * (K : ℝ≥0∞) ≤ B := by
      have h1 : (c * (K : ℝ≥0∞) / B) * M U z ≤ 1 * M U z := by
        rw [one_mul]
        calc (c * (K : ℝ≥0∞) / B) * M U z
            = c * ((K : ℝ≥0∞) * (M U z / B)) := by
              simp only [div_eq_mul_inv]
              ac_rfl
          _ ≤ M U z := hineq
      have h2 : c * (K : ℝ≥0∞) / B ≤ 1 :=
        (ENNReal.mul_le_mul_iff_left hMz_pos.ne' hMz_top).1 h1
      rwa [ENNReal.div_le_iff_le_mul (Or.inl hB0) (Or.inl hBtop), one_mul] at h2
    have hcK_real := ENNReal.toReal_mono hBtop hcK_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hcK_real
    have hdiv_le : (K : ℝ) ≤ (B : ℝ) / c.toReal := by
      rw [le_div_iff₀ hc_real_pos, mul_comm]
      exact hcK_real
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hBgt⟩ := exists_nat_gt (1 / ε)
  have hB_pos : 0 < B := by
    have : (0 : ℝ) < 1 / ε := by positivity
    exact Nat.cast_pos.1 (this.trans hBgt)
  have hev := hfin_hits B hB_pos.ne'
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have hle := hN n hn
  have hMn_pos : 0 < M U (seqTake ω n) := hU.M_pos _
  have hMn_top : M U (seqTake ω n) ≠ ⊤ := M_ne_top U _
  have hMr_pos : 0 < (M U (seqTake ω n)).toReal := ENNReal.toReal_pos hMn_pos.ne' hMn_top
  have hreal_le : (B : ℝ) * (m (seqTake ω n)).toReal ≤ (M U (seqTake ω n)).toReal := by
    have h := ENNReal.toReal_mono hMn_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  have hratio_le : (m (seqTake ω n)).toReal / (M U (seqTake ω n)).toReal ≤ 1 / (B : ℝ) := by
    rw [div_le_div_iff₀ hMr_pos (by exact_mod_cast hB_pos), one_mul, mul_comm]
    exact hreal_le
  have hratio_nonneg : 0 ≤ (m (seqTake ω n)).toReal / (M U (seqTake ω n)).toReal :=
    div_nonneg ENNReal.toReal_nonneg hMr_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
  refine hratio_le.trans_lt ?_
  have h1 : 1 / (B : ℝ) < 1 / (1 / ε) :=
    one_div_lt_one_div_of_lt (by positivity) hBgt
  simpa using h1

/-- Specialisation of `Universal.tendsto_discrete_div_M_zero` to binary `Tape`s. -/
theorem _root_.SOA.Solomonoff.Universal.tendsto_discrete_div_M_tape_zero
    {U : MonoMachine Bool} (hU : Universal U)
    {m : List Bool → ℝ≥0∞} (hm : LowerSemicomputable m)
    (hm_sum : ∑' x : List Bool, m x ≤ 1) (ω : Tape) :
    Tendsto (fun n => (m (ω.take n)).toReal / (M U (ω.take n)).toReal) atTop (𝓝 0) :=
  hU.tendsto_discrete_div_M_zero hm hm_sum ω

/-! ## Theorem 10 (Lattimore–Hutter–Gavane 2011 / Wyeth–Hutter 2025) -/

namespace SelectedBits

variable {α : Type} [DecidableEq α]

/-- All predictions made on the strict prefixes of a word agree with its symbols. -/
def noErrBefore (f : List α → Option α) (x : List α) : Bool :=
  (List.range x.length).all fun j =>
    (f (x.take j)).elim true fun b => decide (x[j]? = some b)

/-- A word ends in the first erroneous prediction of `f`. -/
def isFirstErr (f : List α → Option α) (z : List α) : Bool :=
  !z.isEmpty && noErrBefore f z.dropLast &&
    (f z.dropLast).elim false (fun b => decide (z.reverse.head? ≠ some b))

@[simp] theorem isFirstErr_nil (f : List α → Option α) : isFirstErr f [] = false := rfl

theorem isFirstErr_append_singleton (f : List α → Option α) (x : List α) (a : α) :
    isFirstErr f (x ++ [a]) = (noErrBefore f x &&
      (f x).elim false (fun b => decide (a ≠ b))) := by
  cases hf : f x <;> simp [isFirstErr, hf]

theorem computable_isFirstErr [Primcodable α] {f : List α → Option α} (hf : Computable f) :
    Computable (isFirstErr f) := by
  unfold isFirstErr noErrBefore
  computable_tac [Levin.primrec_dropLast]

/-- Minimal `f`-error strings form a prefix-free set. -/
theorem isPrefixFree_isFirstErr (f : List α → Option α) :
    InformationTheory.IsPrefixFree {z : List α | isFirstErr f z = true} := by
  intro z₁ hz₁ z₂ hz₂ hpre
  rcases List.eq_nil_or_concat' z₁ with rfl | ⟨x₁, b₁, rfl⟩
  · simp [isFirstErr_nil] at hz₁
  rcases List.eq_nil_or_concat' z₂ with rfl | ⟨x₂, b₂, rfl⟩
  · simp [isFirstErr_nil] at hz₂
  by_contra hne
  have hlt : (x₁ ++ [b₁]).length < (x₂ ++ [b₂]).length :=
    lt_of_le_of_ne hpre.length_le fun hlen => hne (hpre.eq_of_length hlen)
  simp only [List.length_append, List.length_singleton] at hlt
  have hx₁_len : x₁.length < x₂.length := by omega
  have hpre_x : x₁ ++ [b₁] <+: x₂ := by
    obtain ⟨t, ht⟩ := hpre
    rcases List.eq_nil_or_concat' t with rfl | ⟨t', c, rfl⟩
    · rw [List.append_nil] at ht
      exact absurd ht hne
    · rw [← List.append_assoc] at ht
      exact ⟨t', (List.append_singleton_inj.1 ht).1⟩
  have htake_x₂ : x₂.take x₁.length = x₁ := by
    have := List.prefix_iff_eq_take.1 ((List.prefix_append x₁ [b₁]).trans hpre_x)
    simpa using this.symm
  have hget : x₂[x₁.length]? = some b₁ := by
    obtain ⟨tail, rfl⟩ := hpre_x
    simp [List.append_assoc]
  rw [Set.mem_ofPred_eq, isFirstErr_append_singleton, Bool.and_eq_true] at hz₁ hz₂
  have hno := List.all_eq_true.1 hz₂.1 x₁.length (List.mem_range.2 hx₁_len)
  rw [htake_x₂] at hno
  cases hf : f x₁ <;> simp_all

/-- Total `M U` mass over all minimal `f`-error strings is at most `1`. -/
theorem tsum_M_isFirstErr_le_one [Primcodable α] (U : MonoMachine α) (f : List α → Option α) :
    (∑' z : List α, if isFirstErr f z = true then M U z else 0) ≤ 1 := by
  let E : Set (List α) := {z | isFirstErr f z = true}
  have hpf := isPrefixFree_isFirstErr f
  have hdisj : Pairwise (Function.onFun Disjoint fun z : E => Produces U z.1) := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hn₁' := hn₁.trans (U.run_take_prefix ω (le_max_left n₁ n₂))
    have hn₂' := hn₂.trans (U.run_take_prefix ω (le_max_right n₁ n₂))
    rcases le_total z₁.length z₂.length with hle | hle
    · exact hne (Subtype.ext (hpf _ hz₁ _ hz₂ (List.prefix_of_prefix_length_le hn₁' hn₂' hle)))
    · exact hne (Subtype.ext (hpf _ hz₂ _ hz₁ (List.prefix_of_prefix_length_le hn₂' hn₁' hle)).symm)
  have hind : (∑' z : List α, if isFirstErr f z = true then M U z else 0) =
      ∑' z : E, M U z.1 := by
    rw [tsum_subtype E (fun z => M U z)]
    refine tsum_congr fun z => ?_
    by_cases hz : isFirstErr f z = true <;> simp [E, Set.indicator, hz]
  rw [hind]
  simp only [M]
  rw [← measure_iUnion hdisj (fun z => measurableSet_produces U z.1)]
  exact prob_le_one

/-- Sum a discrete mass supported on nonempty words by its parent and final symbol. -/
private theorem tsum_snoc {β : Type} [Fintype β] (m : List β → ℝ≥0∞) (h : m [] = 0) :
    ∑' z, m z = ∑' x : List β, ∑ b : β, m (x ++ [b]) := by
  let g (p : List β × β) := p.1 ++ [p.2]
  have hi : Function.Injective g := fun _ _ he => Prod.ext
    (List.append_singleton_inj.mp he).1 (List.append_singleton_inj.mp he).2
  have hs : Function.support m ⊆ Set.range g := by
    intro z hz
    rcases List.eq_nil_or_concat' z with rfl | ⟨x,b,rfl⟩
    · exact False.elim (hz h)
    · exact ⟨(x,b), rfl⟩
  rw [← hi.tsum_eq hs, tsum_prod']
  simp only [g, tsum_fintype]

private noncomputable def firstErrMass [Primcodable α] (U : MonoMachine α) (f : List α → Option α)
    (z : List α) : ℝ≥0∞ := if isFirstErr f z then M U z else 0

/-- At a predicting prefix, put the total mass of its first-error children on the
predicted child. Each erroneous cylinder is charged exactly once. -/
noncomputable def mErr [Primcodable α] [Fintype α] (U : MonoMachine α) (f : List α → Option α)
    (z : List α) : ℝ≥0∞ :=
  if !z.isEmpty && decide (f z.dropLast = z.reverse.head?) then
    ∑ b : α, firstErrMass U f (z.dropLast ++ [b])
  else 0

private theorem mErr_append [Primcodable α] [Fintype α] (U : MonoMachine α) (f : List α → Option α)
    (x : List α) (a : α) : mErr U f (x ++ [a]) =
      if f x = some a then ∑ b : α, firstErrMass U f (x ++ [b]) else 0 := by simp [mErr]

private theorem mErr_sum_le_one [Primcodable α] [Fintype α] (U : MonoMachine α) (f : List α → Option α) :
    ∑' x, mErr U f x ≤ 1 := by
  apply le_trans _ (tsum_M_isFirstErr_le_one U f)
  change _ ≤ ∑' x, firstErrMass U f x
  rw [tsum_snoc (mErr U f) (by simp [mErr]), tsum_snoc (firstErrMass U f) (by simp [firstErrMass])]
  apply tsum_le_tsum
  intro x
  cases h : f x <;> simp [mErr_append, h]

private theorem lowerSemicomputable_mErr [Primcodable α] [Fintype α]
    (U : MonoMachine α) {f : List α → Option α} (hf : Computable f) : LowerSemicomputable (mErr U f) := by
  have he : LowerSemicomputable (firstErrMass U f) := LowerSemicomputable.ite
    (computable_isFirstErr hf) (lowerSemicomputable_M U) LowerSemicomputable.const_zero
  have hs := LowerSemicomputable.tsum (f := fun (z : List α) (b : α) =>
    firstErrMass U f (z.dropLast ++ [b])) (he.comp (by computable_tac [Levin.primrec_dropLast]))
  simp only [tsum_fintype] at hs
  exact LowerSemicomputable.ite
    (c := fun z : List α => !z.isEmpty && decide (f z.dropLast = z.reverse.head?))
    (by computable_tac [Levin.primrec_dropLast]) hs LowerSemicomputable.const_zero

private theorem tendsto_error_ratio [Primcodable α] [Fintype α]
    {U : MonoMachine α} (hU : Universal U) {f : List α → Option α} (hf : Computable f)
    {ω : ℕ → α} (hcons : ∀ n b, f (seqTake ω n) = some b → ω n = b)
    {idx : ℕ → ℕ} (hmono : StrictMono idx) (hsel : ∀ i, f (seqTake ω (idx i)) = some (ω (idx i))) :
    Tendsto (fun i => ∑ b : α, if b = ω (idx i) then 0 else
      (M U (seqTake ω (idx i) ++ [b])).toReal / (M U (seqTake ω (idx i + 1))).toReal)
      atTop (𝓝 0) := by
  have hc := hU.tendsto_discrete_div_M_zero (lowerSemicomputable_mErr U hf) (mErr_sum_le_one U f) ω
  have hsub : StrictMono fun i => idx i + 1 := fun _ _ hij => Nat.add_lt_add_right (hmono hij) 1
  refine (hc.comp hsub.tendsto_atTop).congr ?_
  intro i
  have hno : noErrBefore f (seqTake ω (idx i)) = true := by
    rw [noErrBefore, List.all_eq_true]
    intro j hj
    have hj' : j < idx i := by simpa using hj
    rw [seqTake_take ω hj'.le]
    cases hfj : f (seqTake ω j) with
    | none => rfl
    | some a => simp [seqTake, hj', hcons j a hfj]
  have hfin (x : List α) : firstErrMass U f x ≠ ⊤ := by
    unfold firstErrMass
    split <;> simp [M_ne_top]
  simp only [Function.comp_apply, seqTake_succ, mErr_append, hsel, ↓reduceIte,
    ENNReal.toReal_sum (fun b _ => hfin _), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b = ω (idx i) <;> simp [firstErrMass, isFirstErr_append_singleton, hno, hsel i, hb]

end SelectedBits

/-- For a computable selector that is correct along a sequence over a finite alphabet,
normalised universal prediction converges to one at its selected indices. -/
theorem _root_.SOA.Solomonoff.Universal.tendsto_normPred_selected_bits
    {α : Type} [Primcodable α] [Fintype α] [DecidableEq α]
    {U : MonoMachine α} (hU : Universal U) {f : List α → Option α} (hf : Computable f)
    {ω : ℕ → α} (hcons : ∀ n b, f (seqTake ω n) = some b → ω n = b)
    {idx : ℕ → ℕ} (hmono : StrictMono idx) (hsel : ∀ i, f (seqTake ω (idx i)) = some (ω (idx i))) :
    Tendsto (fun i => (normPred (M U) (seqTake ω (idx i)) (ω (idx i))).toReal) atTop (𝓝 1) := by
  let mass i b := (M U (seqTake ω (idx i) ++ [b])).toReal
  let a i := ω (idx i)
  have hpos i : 0 < mass i (a i) := ENNReal.toReal_pos (hU.M_pos _).ne' (M_ne_top U _)
  have hzero : Tendsto (fun i => ∑ b, if b = a i then 0 else mass i b / mass i (a i))
      atTop (𝓝 0) := by
    simpa only [seqTake_succ] using SelectedBits.tendsto_error_ratio hU hf hcons hmono hsel
  have hsum : Tendsto (fun i => ∑ b, mass i b / mass i (a i)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add hzero
    rw [add_zero] at h
    refine h.congr fun i => ?_
    calc 1 + _ =
        (∑ b : α, if b = a i then (1 : ℝ) else 0) +
        ∑ b, if b = a i then 0 else mass i b / mass i (a i) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by
          by_cases hb : b = a i <;> simp [hb, (hpos i).ne']
  refine (by simpa using hsum.inv₀ one_ne_zero : Tendsto (fun i => (∑ b, mass i b / mass i (a i))⁻¹)
    atTop (𝓝 1)).congr fun i => ?_
  rw [normPred_eq_div (isSemimeasure_M U), ENNReal.toReal_div,
    ENNReal.toReal_sum (fun _ _ => M_ne_top U _), ← Finset.sum_div, inv_div]

/-! ## Non-vacuity witness and sharpness / negative test -/

/-- **Non-vacuity witness** for `SelectedBits`: instantiates Theorem 10 with `universalMachine Bool`
on the echo rule `f x = if x.length % 2 == 1 then some (x.getLastD false) else none` and the
all-`true` tape, showing `normPred` converges to `1` at all odd indices `2 * i + 1`. -/
theorem selectedBits_echo_witness :
    ∃ (U : MonoMachine Bool) (f : List Bool → Option Bool) (ω : Tape) (idx : ℕ → ℕ),
      Universal U ∧ Computable f ∧ StrictMono idx ∧
      (∀ i, f (seqTake ω (idx i)) = some (ω (idx i))) ∧
      Tendsto (fun i => (normPred (M U) (seqTake ω (idx i)) (ω (idx i))).toReal) atTop (𝓝 1) := by
  let f : List Bool → Option Bool := fun x =>
    if x.length % 2 = 1 then some (x.getLastD false) else none
  have hf : Computable f := by
    computable_tac
  let ω : Tape := fun _ => true
  let idx : ℕ → ℕ := fun i => 2 * i + 1
  have hmono : StrictMono idx := fun i j hij => by dsimp [idx]; omega
  have hcons : ∀ n b, f (seqTake ω n) = some b → ω n = b := by
    intro n b hfn
    dsimp only [f] at hfn
    split_ifs at hfn with hodd
    simp only [Option.some.injEq] at hfn
    have hlen_n : (seqTake ω n).length = n := length_seqTake ω n
    have hne : n ≠ 0 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [seqTake_succ, List.getLastD_concat] at hfn
    simpa [ω] using hfn.symm
  have hsel : ∀ i, f (seqTake ω (idx i)) = some (ω (idx i)) := by
    intro i
    have hodd : (seqTake ω (2 * i + 1)).length % 2 = 1 := by
      rw [length_seqTake]
      omega
    simp only [f, idx, hodd, ↓reduceIte, Option.some.injEq]
    rw [seqTake_succ, List.getLastD_concat]
  exact ⟨universalMachine Bool, f, ω, idx, universalMachine_universal Bool, hf, hmono, hsel,
    (universalMachine_universal Bool).tendsto_normPred_selected_bits hf hcons hmono hsel⟩

/-- **Negative / sharpness test**: computability of the selector/predictor `f` in Theorem 10 cannot
be dropped. For `U = universalMachine Bool`, there exists an infinite tape `ω` (fair-coin random!)
such that along `idx i = i` (where an uncomputable oracle `f_ω (ω.take i) = some (ω i)` predicts
every bit), `normPred (M U) (ω.take i) (ω i)` converges to `1/2 ≠ 1`. -/
theorem not_tendsto_normPred_one_without_computable_predictor :
    ∃ (U : MonoMachine Bool) (ω : Tape), Universal U ∧
      ¬ Tendsto (fun i => (normPred (M U) (ω.take i) (ω i)).toReal) atTop (𝓝 1) := by
  let U := universalMachine Bool
  have hU := universalMachine_universal Bool
  have hae := hU.ae_isMLRandom_and_tendsto
  obtain ⟨ω, _, hconv⟩ := hae.exists
  refine ⟨U, ω, hU, fun h1 => ?_⟩
  have h0_f : Tendsto (fun i => (SOA.Solomonoff.cond U (ω.take i) [false]).toReal) atTop (𝓝 (2⁻¹ ^ 1)) :=
    hconv [false]
  have h0_t : Tendsto (fun i => (SOA.Solomonoff.cond U (ω.take i) [true]).toReal) atTop (𝓝 (2⁻¹ ^ 1)) :=
    hconv [true]
  simp only [pow_one] at h0_f h0_t
  have hhalf : Tendsto (fun i => (normPred (M U) (ω.take i) (ω i)).toReal) atTop (𝓝 (2⁻¹ : ℝ)) := by
    have hsurv : Tendsto
        (fun i => (SOA.Solomonoff.cond U (ω.take i) [false]).toReal +
          (SOA.Solomonoff.cond U (ω.take i) [true]).toReal)
        atTop (𝓝 (2⁻¹ + 2⁻¹)) := h0_f.add h0_t
    have h1eq : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    rw [h1eq] at hsurv
    have hnum : Tendsto (fun i => (SOA.Solomonoff.cond U (ω.take i) [ω i]).toReal) atTop (𝓝 2⁻¹) := by
      rw [Metric.tendsto_atTop] at h0_f h0_t ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := h0_f ε hε
      obtain ⟨N₂, hN₂⟩ := h0_t ε hε
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      cases hω : ω n
      · simpa [hω] using hN₁ n ((le_max_left _ _).trans hn)
      · simpa [hω] using hN₂ n ((le_max_right _ _).trans hn)
    have hdiv := hnum.div hsurv one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun i => ?_
    have hf_top := ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U (ω.take i) [false])
    have ht_top := ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U (ω.take i) [true])
    have hc_eq : ∀ b : Bool, SOA.Stream.cond (M U) (ω.take i) [b] = SOA.Solomonoff.cond U (ω.take i) [b] :=
      fun _ => rfl
    change (SOA.Solomonoff.cond U (ω.take i) [ω i]).toReal /
        ((SOA.Solomonoff.cond U (ω.take i) [false]).toReal +
          (SOA.Solomonoff.cond U (ω.take i) [true]).toReal) = _
    simp only [normPred, survNext, Fintype.sum_bool, hc_eq]
    rw [ENNReal.toReal_div, ENNReal.toReal_add ht_top hf_top, add_comm]
  have heq : (1 : ℝ) = 2⁻¹ := tendsto_nhds_unique h1 hhalf
  norm_num at heq

end SOA.Agency

#print axioms SOA.Solomonoff.Universal.tendsto_discrete_div_M_zero
#print axioms SOA.Solomonoff.Universal.tendsto_discrete_div_M_tape_zero
#print axioms SOA.Solomonoff.Universal.tendsto_normPred_selected_bits
#print axioms SOA.Agency.selectedBits_echo_witness
#print axioms SOA.Agency.not_tendsto_normPred_one_without_computable_predictor
