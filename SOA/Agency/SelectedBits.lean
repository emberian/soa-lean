import SOA.Stream.Death
import SOA.Stream.UniversalSemicomputable
import SOA.Solomonoff.Levin
import SOA.Solomonoff.Randomness.Prediction

/-!
# Universal Prediction of Selected Bits (Lempp–Miller–Ng–Turetsky & Lattimore–Hutter–Gavane)

This file formalises the core positive theorems of Lattimore, Hutter & Gavane (ALT 2011,
arXiv:1107.5531), which power Wyeth & Hutter's Theorem 10 and Theorem 11 (`arXiv:2505.17882`) on
Solomonoff-normalised joint AIXI:

1. **Lempp–Miller–Ng–Turetsky Theorem (`Universal.tendsto_discrete_div_M_zero`, LHG11 Theorem 9)**:
   For every universal monotone machine `U` over a finite alphabet `α`, every lower-semicomputable
   discrete semimeasure `m : List α → ℝ≥0∞` (`∑' x, m x ≤ 1`), and every infinite sequence
   `ω : ℕ → α`,
   `(m (List.ofFn fun i : Fin n => ω i)).toReal / (M U (List.ofFn fun i : Fin n => ω i)).toReal → 0`
   as `n → ∞` (specialised to `ω : Tape` as `Universal.tendsto_discrete_div_M_tape_zero`).
   The proof constructs, for each integer multiplier `B ≥ 1`, an explicit bounded-credit cascade
   stream semimeasure `cascade` that recycles dead mass `m y` at every proper prefix `y` into
   stage-clamped copies of `M U / B`, bounding the total number of indices `n` where
   `M U (ω_{<n}) < B * m (ω_{<n})`.

2. **Selected-Bits Convergence for `normPred (M U)` (`Universal.tendsto_normPred_selected_bits`,
   LHG11 Theorem 10 / Wyeth–Hutter Theorem 10)**:
   Let `f : List Bool → Option Bool` be a total computable partial predictor, and let `ω : Tape`
   satisfy `ω n = b` whenever `f (ω.take n) = some b`. Along any strictly increasing sequence of
   selected indices `idx : ℕ → ℕ` where `f (ω.take (idx i)) = some (ω (idx i))`,
   `(normPred (M U) (ω.take (idx i)) (ω (idx i))).toReal → 1` as `i → ∞` for every universal `U`.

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

/-! ## Helper closure properties for `LowerSemicomputable` -/

section LSCClosure

variable {β : Type} [Primcodable β]

theorem lowerSemicomputable_add {f g : β → ℝ≥0∞}
    (hf : LowerSemicomputable f) (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => f b + g b := by
  obtain ⟨qf, hqf, hpf, hmf, hsf⟩ := hf.standard
  obtain ⟨qg, hqg, hpg, hmg, hsg⟩ := hg.standard
  have hcomp : Computable₂ fun b n => addFrac (qf b n) (qg b n) := by
    have hF : Computable fun p : β × ℕ => qf p.1 p.2 := hqf
    have hG : Computable fun p : β × ℕ => qg p.1 p.2 := hqg
    exact (Computable.pair
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hF) (Computable.snd.comp hG))
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hG) (Computable.snd.comp hF)))
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hF) (Computable.snd.comp hG))).to₂
  refine LowerSemicomputable.of_iSup hcomp
    (fun b n => mul_ne_zero (hpf b n) (hpg b n)) fun b => ?_
  have heq : ∀ n, ((addFrac (qf b n) (qg b n)).1 : ℝ≥0∞) / (addFrac (qf b n) (qg b n)).2 =
      ((qf b n).1 : ℝ≥0∞) / (qf b n).2 + ((qg b n).1 : ℝ≥0∞) / (qg b n).2 :=
    fun n => (natCast_div_add_div _ _ (hpf b n) (hpg b n)).symm
  simp only [heq]
  rw [hsf b, hsg b]
  refine le_antisymm ?_ (iSup_le fun n => add_le_add (le_iSup _ n) (le_iSup _ n))
  rw [ENNReal.iSup_add]
  refine iSup_le fun i => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun j => ?_
  exact (add_le_add (hmf b (le_max_left i j)) (hmg b (le_max_right i j))).trans
    (le_iSup (fun n => ((qf b n).1 : ℝ≥0∞) / (qf b n).2 + ((qg b n).1 : ℝ≥0∞) / (qg b n).2)
      (max i j))

theorem lowerSemicomputable_cond {c : β → Bool} (hc : Computable c)
    {f g : β → ℝ≥0∞} (hf : LowerSemicomputable f) (hg : LowerSemicomputable g) :
    LowerSemicomputable fun b => bif c b then f b else g b := by
  obtain ⟨qf, hqf, hmf, hsf⟩ := hf
  obtain ⟨qg, hqg, hmg, hsg⟩ := hg
  refine ⟨fun b n => bif c b then qf b n else qg b n,
    (Computable.cond (hc.comp Computable.fst) hqf hqg).to₂,
    fun b => ?_, fun b => ?_⟩
  · cases h : c b
    · simpa [h] using hmg b
    · simpa [h] using hmf b
  · cases h : c b
    · simpa [h] using hsg b
    · simpa [h] using hsf b

theorem lowerSemicomputable_const (c : ℕ) (d : ℕ) :
    LowerSemicomputable fun _ : β => (c : ℝ≥0∞) / d :=
  ⟨fun _ _ => (c, d), Computable.const (c, d), fun _ => monotone_const, fun _ => by simp⟩

end LSCClosure

/-! ## Stagewise stream-semimeasure approximations to `M U` -/

namespace SelectedBits

section ApproxM

variable {α : Type} [Primcodable α] [Fintype α]

/-- Rational `(num, den)` pair for stage `t` of `M U`: at `t = 0`, `1` on `[]` and `0` on nonempty
words; at `t = s + 1`, `(prefixCount U x s, 2 ^ s)`. -/
def approxMPair (U : MonoMachine α) (t : ℕ) (x : List α) : ℕ × ℕ :=
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  if t = 0 then
    if x = [] then (1, 1) else (0, 1)
  else
    (prefixCount U x (t - 1), 2 ^ (t - 1))

omit [Fintype α] in
theorem approxMPair_snd_ne_zero (U : MonoMachine α) (t : ℕ) (x : List α) :
    (approxMPair U t x).2 ≠ 0 := by
  unfold approxMPair
  split_ifs <;> positivity

omit [Fintype α] in
theorem computable_approxMPair (U : MonoMachine α) :
    Computable fun p : ℕ × List α => approxMPair U p.1 p.2 := by
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have ht0 : Computable fun p : ℕ × List α => decide (p.1 = 0) :=
    (Primrec.eq.decide.comp Primrec.fst (Primrec.const 0)).to_comp
  have hxnil : Computable fun p : ℕ × List α => decide (p.2 = []) :=
    (Primrec.eq.decide.comp Primrec.snd (Primrec.const ([] : List α))).to_comp
  have hbranch0 : Computable fun p : ℕ × List α =>
      if p.2 = [] then (1, 1) else (0, 1) :=
    (Computable.cond hxnil (Computable.const (1, 1)) (Computable.const (0, 1))).of_eq
      fun p => by simp [Bool.cond_decide]
  have hsub : Computable fun p : ℕ × List α => p.1 - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hbranchS : Computable fun p : ℕ × List α =>
      (prefixCount U p.2 (p.1 - 1), 2 ^ (p.1 - 1)) :=
    Computable.pair
      ((computable_prefixCount U).comp Computable.snd hsub)
      (hpow.to_comp.comp (Computable.const 2) hsub)
  refine (Computable.cond ht0 hbranch0 hbranchS).of_eq fun p => ?_
  simp [approxMPair, Bool.cond_decide]

/-- Value in `ℝ≥0∞` of `approxMPair U t x`. -/
noncomputable def approxM (U : MonoMachine α) (t : ℕ) (x : List α) : ℝ≥0∞ :=
  ((approxMPair U t x).1 : ℝ≥0∞) / (approxMPair U t x).2

omit [Fintype α] in
@[simp] theorem approxM_zero_nil (U : MonoMachine α) : approxM U 0 [] = 1 := by
  simp [approxM, approxMPair]

omit [Fintype α] in
theorem approxM_zero_of_ne_nil (U : MonoMachine α) {x : List α} (hx : x ≠ []) :
    approxM U 0 x = 0 := by
  simp [approxM, approxMPair, hx]

omit [Fintype α] in
theorem approxM_succ (U : MonoMachine α) (s : ℕ) (x : List α) :
    approxM U (s + 1) x = (prefixCount U x s : ℝ≥0∞) * 2⁻¹ ^ s := by
  simp [approxM, approxMPair, div_eq_mul_inv, ENNReal.inv_pow]

omit [Fintype α] in
theorem approxM_succ_eq_tapeMeasure (U : MonoMachine α) (s : ℕ) (x : List α) :
    approxM U (s + 1) x = tapeMeasure {ω : Tape | ω.take s ∈ {p | x <+: U.run p}} := by
  rw [approxM_succ, tapeMeasure_prefix_run]

omit [Fintype α] in
theorem monotone_approxM (U : MonoMachine α) (x : List α) :
    Monotone fun t => approxM U t x := by
  refine monotone_nat_of_le_succ fun t => ?_
  cases t with
  | zero =>
    by_cases hx : x = []
    · subst hx
      rw [approxM_zero_nil, approxM_succ_eq_tapeMeasure]
      have huniv : {ω : Tape | ω.take 0 ∈ {p : List Bool | ([] : List α) <+: U.run p}} = Set.univ := by
        ext ω; simp
      simp [huniv]
    · rw [approxM_zero_of_ne_nil U hx]
      exact zero_le _
  | succ s =>
    rw [approxM_succ, approxM_succ]
    exact monotone_prefixCount_mul U x (Nat.le_succ s)

omit [Fintype α] in
theorem approxM_le_M (U : MonoMachine α) (t : ℕ) (x : List α) :
    approxM U t x ≤ M U x := by
  cases t with
  | zero =>
    by_cases hx : x = []
    · subst hx; simp [M_nil]
    · rw [approxM_zero_of_ne_nil U hx]; exact zero_le _
  | succ s =>
    rw [approxM_succ, M_eq_iSup_prefixCount]
    exact le_iSup (fun n => (prefixCount U x n : ℝ≥0∞) * 2⁻¹ ^ n) s

omit [Fintype α] in
theorem iSup_approxM (U : MonoMachine α) (x : List α) :
    (⨆ t, approxM U t x) = M U x := by
  refine le_antisymm (iSup_le fun t => approxM_le_M U t x) ?_
  rw [M_eq_iSup_prefixCount]
  refine iSup_le fun s => ?_
  rw [← approxM_succ]
  exact le_iSup (fun t => approxM U t x) (s + 1)

theorem sum_approxM_append_le (U : MonoMachine α) (t : ℕ) (x : List α) :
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
      simp only [Set.mem_iUnion, Finset.mem_univ, true_and, S] at hω
      obtain ⟨a, ha⟩ := hω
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

variable {α : Type} [Primcodable α] [Fintype α]

/-- Stage `t` is admissible for `y` at outer horizon `T` when `approxM U t y ≤ B * mApprox T y`. -/
def stageOK (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y : List α) (T t : ℕ) : Bool :=
  decide ((approxMPair U t y).1 * (qm y T).2 ≤ B * (qm y T).1 * (approxMPair U t y).2)

omit [Fintype α] in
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
  rw [mul_div_assoc', ENNReal.div_le_iff_le_mul (Or.inl hd1) (Or.inl hd1_top),
    div_mul_eq_mul_div, ENNReal.le_div_iff_mul_le (Or.inl hd2) (Or.inl hd2_top)]
  norm_cast
  rw [mul_assoc]

/-- Largest stage `t ≤ T` satisfying `stageOK U qm B y T t`. -/
def activeStage (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y : List α) (T : ℕ) : ℕ :=
  (List.range (T + 1)).foldl
    (fun best t => if stageOK U qm B y T t then max best t else best) 0

omit [Fintype α] in
theorem computable_activeStage (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm : Computable₂ qm) (B : ℕ) :
    Computable₂ (activeStage U qm B) := by
  have hok : Computable₂ fun (yT : List α × ℕ) (bt : ℕ × ℕ) =>
      if stageOK U qm B yT.1 yT.2 bt.1 then max bt.2 bt.1 else bt.2 := by
    let Z := (List α × ℕ) × (ℕ × ℕ)
    have hpairM : Computable fun z : Z => approxMPair U z.2.1 z.1.1 :=
      (computable_approxMPair U).comp
        (Computable.pair (Computable.fst.comp Computable.snd) (Computable.fst.comp Computable.fst))
    have hpairQ : Computable fun z : Z => qm z.1.1 z.1.2 :=
      hqm.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
    have hcond : Computable fun z : Z => stageOK U qm B z.1.1 z.1.2 z.2.1 :=
      Primrec.nat_le.decide.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hpairM) (Computable.snd.comp hpairQ))
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const B) (Computable.fst.comp hpairQ))
          (Computable.snd.comp hpairM))
    have hmax : Computable fun z : Z => max z.2.2 z.2.1 :=
      Primrec.nat_max.to_comp.comp
        (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)
    refine (Computable.cond hcond hmax (Computable.snd.comp Computable.snd)).of_eq
      (g := fun z : Z => if stageOK U qm B z.1.1 z.1.2 z.2.1 then max z.2.2 z.2.1 else z.2.2)
      (fun z => by cases stageOK U qm B z.1.1 z.1.2 z.2.1 <;> rfl) |>.to₂
  have hrec : ∀ (y : List α) (T k : ℕ),
      (List.range k).foldl
        (fun best t => if stageOK U qm B y T t then max best t else best) 0 =
      Nat.rec 0 (fun t best => if stageOK U qm B y T t then max best t else best) k := by
    intro y T k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
  exact ((Computable.nat_rec (Computable.succ.comp Computable.snd) (Computable.const 0) hok).of_eq
    (g := fun p : List α × ℕ => activeStage U qm B p.1 p.2)
    fun ⟨y, T⟩ => (hrec y T (T + 1)).symm).to₂

omit [Primcodable α] [Fintype α] in
private theorem foldl_cond_max_prop {P : ℕ → Bool} {l : List ℕ} {init : ℕ}
    (hinit : P init = true) :
    P (l.foldl (fun best t => if P t then max best t else best) init) = true := by
  induction l generalizing init with
  | nil => exact hinit
  | cons t l ih =>
    simp only [List.foldl_cons]
    by_cases ht : P t = true
    · rw [ite_eq_left ht]
      refine ih ?_
      rcases max_choice init t with h | h <;> rw [h] <;> assumption
    · rw [ite_eq_right ht]
      exact ih hinit

omit [Primcodable α] [Fintype α] in
private theorem le_foldl_cond_max {P : ℕ → Bool} :
    ∀ (l : List ℕ) (init t : ℕ), t ∈ l → P t = true →
      t ≤ l.foldl (fun best s => if P s then max best s else best) init
  | [], _, _, h, _ => by simp at h
  | s :: l, init, t, hmem, ht => by
    have hmono_init : ∀ a b : ℕ, a ≤ b →
        l.foldl (fun best u => if P u then max best u else best) a ≤
          l.foldl (fun best u => if P u then max best u else best) b := by
      intro a b hab
      induction l generalizing a b with
      | nil => exact hab
      | cons u l' ih =>
        simp only [List.foldl_cons]
        split_ifs
        · exact ih _ _ (max_le_max_right u hab)
        · exact ih a b hab
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hmem with rfl | htail
    · rw [ite_eq_left ht]
      have hself : ∀ (l' : List ℕ) (v : ℕ),
          v ≤ l'.foldl (fun best u => if P u then max best u else best) v := by
        intro l' v
        induction l' generalizing v with
        | nil => exact le_rfl
        | cons u l'' ih =>
          simp only [List.foldl_cons]
          split_ifs
          · exact (le_max_left v u).trans (ih _)
          · exact ih v
      exact (le_max_right init t).trans (hself l _)
    · exact le_foldl_cond_max l _ t htail ht

omit [Primcodable α] [Fintype α] in
private theorem foldl_cond_max_mono_pred {P Q : ℕ → Bool} (hPQ : ∀ t, P t = true → Q t = true) :
    ∀ (l : List ℕ) {a b : ℕ}, a ≤ b →
      l.foldl (fun best t => if P t then max best t else best) a ≤
        l.foldl (fun best t => if Q t then max best t else best) b
  | [], _, _, hab => hab
  | t :: l, a, b, hab => by
    simp only [List.foldl_cons]
    by_cases ht : P t = true
    · rw [ite_eq_left ht, ite_eq_left (hPQ t ht)]
      exact foldl_cond_max_mono_pred hPQ l (max_le_max_right t hab)
    · rw [ite_eq_right ht]
      by_cases hqt : Q t = true
      · rw [ite_eq_left hqt]
        exact foldl_cond_max_mono_pred hPQ l (hab.trans (le_max_left b t))
      · rw [ite_eq_right hqt]
        exact foldl_cond_max_mono_pred hPQ l hab

omit [Fintype α] in
theorem approxM_activeStage_le (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0) (B : ℕ) {y : List α} (hy : y ≠ []) (T : ℕ) :
    approxM U (activeStage U qm B y T) y ≤ (B : ℝ≥0∞) * (((qm y T).1 : ℝ≥0∞) / (qm y T).2) := by
  rw [← stageOK_iff U hqm_pos B y T]
  have h0 : stageOK U qm B y T 0 = true := by
    rw [stageOK_iff U hqm_pos B y T 0, approxM_zero_of_ne_nil U hy]
    exact zero_le _
  exact foldl_cond_max_prop h0

omit [Fintype α] in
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
  calc activeStage U qm B y T
      ≤ (List.range (T + 1)).foldl
          (fun best t => if stageOK U qm B y (T + 1) t then max best t else best) 0 :=
        foldl_cond_max_mono_pred hPQ (List.range (T + 1)) le_rfl
    _ ≤ activeStage U qm B y (T + 1) := by
        rw [activeStage, List.range_succ (n := T + 1), List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl

omit [Fintype α] in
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
  exact le_foldl_cond_max (List.range (T + 1)) 0 T (List.mem_range.2 (Nat.lt_succ_self T)) hok

/-- Stage-`T` credit contributed by proper nonempty prefix `y` to `z`. -/
noncomputable def creditStage (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y z : List α) (T : ℕ) : ℝ≥0∞ :=
  approxM U (activeStage U qm B y T) z / B

/-- Limiting credit contributed by `y` to `z`. -/
noncomputable def credit (U : MonoMachine α) (qm : List α → ℕ → ℕ × ℕ) (B : ℕ)
    (y z : List α) : ℝ≥0∞ :=
  ⨆ T, creditStage U qm B y z T

omit [Fintype α] in
theorem monotone_creditStage (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (B : ℕ) (y z : List α) :
    Monotone (creditStage U qm B y z) :=
  fun _ _ h => ENNReal.div_le_div_right
    (monotone_approxM U z (monotone_activeStage U hqm_pos hqm_mono B y h)) _

omit [Fintype α] in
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

theorem sum_credit_self_append_le (U : MonoMachine α) {m : List α → ℝ≥0∞}
    {qm : List α → ℕ → ℕ × ℕ} (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (hqm_sup : ∀ y, m y = ⨆ T, ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    {B : ℕ} (hB : B ≠ 0) {y : List α} (hy : y ≠ []) :
    ∑ a : α, credit U qm B y (y ++ [a]) ≤ m y := by
  simp only [credit]
  rw [← ENNReal.finsetSum_iSup_of_monotone
    (fun a _ => monotone_creditStage U hqm_pos hqm_mono B y (y ++ [a]))]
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

theorem sum_credit_append_le (U : MonoMachine α) {qm : List α → ℕ → ℕ × ℕ}
    (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (B : ℕ) (y z : List α) :
    ∑ a : α, credit U qm B y (z ++ [a]) ≤ credit U qm B y z := by
  simp only [credit]
  rw [← ENNReal.finsetSum_iSup_of_monotone
    (fun a _ => monotone_creditStage U hqm_pos hqm_mono B y (z ++ [a]))]
  refine iSup_le fun T => le_trans ?_ (le_iSup (creditStage U qm B y z) T)
  simp only [creditStage, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_le_mul_left (sum_approxM_append_le U (activeStage U qm B y T) z) _

/-- Bounded-credit cascade semimeasure for Lempp–Miller–Ng–Turetsky. -/
noncomputable def cascade (U : MonoMachine α) (m : List α → ℝ≥0∞)
    (qm : List α → ℕ → ℕ × ℕ) (B : ℕ) (z : List α) : ℝ≥0∞ :=
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  if z = [] then 1
  else
    (∑' w : List α, m (z ++ w)) +
      ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z

@[simp] theorem cascade_nil (U : MonoMachine α) (m : List α → ℝ≥0∞)
    (qm : List α → ℕ → ℕ × ℕ) (B : ℕ) :
    cascade U m qm B [] = 1 := by
  simp [cascade]

theorem sum_cascade_append_le (U : MonoMachine α) {m : List α → ℝ≥0∞}
    (hm_sum : ∑' x : List α, m x ≤ 1)
    {qm : List α → ℕ → ℕ × ℕ} (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    (hqm_sup : ∀ y, m y = ⨆ T, ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    {B : ℕ} (hB : B ≠ 0) (z : List α) :
    ∑ a : α, cascade U m qm B (z ++ [a]) ≤ cascade U m qm B z := by
  have htail_split : ∀ u : List α,
      m u + ∑ a : α, ∑' w : List α, m ((u ++ [a]) ++ w) = ∑' w : List α, m (u ++ w) := by
    intro u
    let e : Option (α × List α) ≃ List α :=
      { toFun := fun o => match o with | none => [] | some (a, w) => a :: w
        invFun := fun l => match l with | [] => none | a :: w => some (a, w)
        left_inv := fun o => by rcases o with _ | ⟨a, w⟩ <;> rfl
        right_inv := fun l => by rcases l with _ | ⟨a, w⟩ <;> rfl }
    rw [← e.tsum_eq (fun w => m (u ++ w)), ENNReal.tsum_option, ENNReal.tsum_prod, tsum_fintype]
    simp [e, List.append_assoc]
  by_cases hz : z = []
  · subst hz
    rw [cascade_nil]
    have h1 : ∀ a : α, cascade U m qm B ([] ++ [a]) = ∑' w : List α, m ([a] ++ w) := by
      intro a
      have herase : (Finset.range ([a] : List α).length).erase 0 = ∅ := by ext k; simp; omega
      simp [cascade, herase]
    simp only [h1]
    calc ∑ a : α, ∑' w : List α, m ([a] ++ w)
        ≤ m [] + ∑ a : α, ∑' w : List α, m (([] ++ [a]) ++ w) := by
          simp only [List.nil_append]
          exact le_self_add
      _ = ∑' w : List α, m ([] ++ w) := htail_split []
      _ = ∑' w : List α, m w := by simp
      _ ≤ 1 := hm_sum
  · have hz_pos : 0 < z.length := List.length_pos_iff.2 hz
    have herase_succ : (Finset.range (z.length + 1)).erase 0 =
        insert z.length ((Finset.range z.length).erase 0) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
      omega
    have hnotmem : z.length ∉ (Finset.range z.length).erase 0 := by simp
    have heach_a : ∀ a : α, cascade U m qm B (z ++ [a]) =
        (∑' w : List α, m ((z ++ [a]) ++ w)) +
          (credit U qm B z (z ++ [a]) +
            ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) (z ++ [a])) := by
      intro a
      have hne : z ++ [a] ≠ [] := by simp
      simp only [cascade, hne, ↓reduceIte, List.length_append, List.length_singleton,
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

omit [Fintype α] in
theorem lowerSemicomputable_cascade (U : MonoMachine α) {m : List α → ℝ≥0∞}
    (hm : LowerSemicomputable m) {qm : List α → ℕ → ℕ × ℕ}
    (hqm : Computable₂ qm) (hqm_pos : ∀ y T, (qm y T).2 ≠ 0)
    (hqm_mono : ∀ y, Monotone fun T => ((qm y T).1 : ℝ≥0∞) / (qm y T).2)
    {B : ℕ} (hB : B ≠ 0) :
    LowerSemicomputable (cascade U m qm B) := by
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  -- First part: `z ↦ ∑' w, m (z ++ w)` is l.s.c. via `LowerSemicomputable.tsum_fst`:
  have htail : LowerSemicomputable fun z : List α => ∑' w : List α, m (z ++ w) := by
    have hpair : LowerSemicomputable fun p : List α × List α => m (p.2 ++ p.1) := by
      obtain ⟨q0, hq0, hm0, hs0⟩ := hm
      exact ⟨fun p n => q0 (p.2 ++ p.1) n,
        (hq0.comp (Computable.list_append.comp (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.fst)) Computable.snd).to₂,
        fun p => hm0 (p.2 ++ p.1), fun p => hs0 (p.2 ++ p.1)⟩
    exact hpair.tsum_fst
  -- Second part: finite sum of `creditStage` at stage `T`:
  let cTerm (z : List α) (T j : ℕ) : ℕ × ℕ :=
    let p := approxMPair U (activeStage U qm B (z.take (j + 1)) T) z
    (p.1, B * p.2)
  have hcTerm_pos : ∀ z T j, (cTerm z T j).2 ≠ 0 :=
    fun z T j => mul_ne_zero hB (approxMPair_snd_ne_zero U _ z)
  have hcTerm_val : ∀ z T j,
      ((cTerm z T j).1 : ℝ≥0∞) / (cTerm z T j).2 =
        creditStage U qm B (z.take (j + 1)) z T := by
    intro z T j
    simp only [cTerm, creditStage, approxM, Nat.cast_mul, div_div, mul_comm (B : ℝ≥0∞)]
  have hcreditSum : LowerSemicomputable fun z : List α =>
      ∑ k ∈ (Finset.range z.length).erase 0, credit U qm B (z.take k) z := by
    let g (z : List α) (T : ℕ) : ℕ × ℕ := fracSum (cTerm z T) (z.length - 1)
    have hg_pos : ∀ z T, (g z T).2 ≠ 0 :=
      fun z T => fracSum_snd_ne_zero (hcTerm_pos z T) (z.length - 1)
    have hg_comp : Computable₂ g := by
      have hstep : Computable₂ fun (zT : List α × ℕ) (ja : ℕ × (ℕ × ℕ)) =>
          addFrac ja.2 (cTerm zT.1 zT.2 ja.1) := by
        let Z := (List α × ℕ) × (ℕ × (ℕ × ℕ))
        have htake : Computable fun u : Z => u.1.1.take (u.2.1 + 1) :=
          Primrec.list_take.to_comp.comp
            (Computable.succ.comp (Computable.fst.comp Computable.snd))
            (Computable.fst.comp Computable.fst)
        have hact : Computable fun u : Z => activeStage U qm B (u.1.1.take (u.2.1 + 1)) u.1.2 :=
          (computable_activeStage U hqm B).comp htake (Computable.snd.comp Computable.fst)
        have hp : Computable fun u : Z =>
            approxMPair U (activeStage U qm B (u.1.1.take (u.2.1 + 1)) u.1.2) u.1.1 :=
          (computable_approxMPair U).comp
            (Computable.pair hact (Computable.fst.comp Computable.fst))
        have hct : Computable fun u : Z => cTerm u.1.1 u.1.2 u.2.1 :=
          Computable.pair (Computable.fst.comp hp)
            (Primrec.nat_mul.to_comp.comp (Computable.const B) (Computable.snd.comp hp))
        have hacc : Computable fun u : Z => u.2.2 := Computable.snd.comp Computable.snd
        exact (Computable.pair
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hacc) (Computable.snd.comp hct))
            (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hct) (Computable.snd.comp hacc)))
          (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hacc) (Computable.snd.comp hct))).to₂
      have hlen1 : Computable fun zT : List α × ℕ => zT.1.length - 1 :=
        Primrec.nat_sub.to_comp.comp
          (Computable.list_length.comp Computable.fst) (Computable.const 1)
      refine ((Computable.nat_rec hlen1 (Computable.const (0, 1)) hstep).of_eq
        (g := fun zT : List α × ℕ => g zT.1 zT.2) fun ⟨z, T⟩ => ?_).to₂
      dsimp only [g]
      generalize z.length - 1 = k
      induction k with
      | zero => rfl
      | succ k ih => simp only [fracSum]; rw [← ih]
    refine LowerSemicomputable.of_iSup hg_comp hg_pos fun z => ?_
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
    rw [← ENNReal.finsetSum_iSup_of_monotone
      (fun j _ => monotone_creditStage U hqm_pos hqm_mono B (z.take (j + 1)) z)]
    refine iSup_congr fun T => ?_
    rw [fracSum_eq (hcTerm_pos z T) (z.length - 1)]
    exact Finset.sum_congr rfl fun j _ => (hcTerm_val z T j).symm
  have hcond : Computable fun z : List α => decide (z = []) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const ([] : List α))).to_comp
  refine (lowerSemicomputable_cond hcond
    (lowerSemicomputable_const 1 1) (lowerSemicomputable_add htail hcreditSum)).of_eq ?_
  ext z
  by_cases hz : z = [] <;> simp [cascade, hz]

end Cascade

end SelectedBits

/-! ## Theorem 9 (Lempp–Miller–Ng–Turetsky 2010) -/

/-- Prefix of length `n` of an infinite stream `ω : ℕ → α`. On `Tape = ℕ → Bool`, this is
definitionally `Tape.take ω n`. -/
def streamTake {α : Type*} (ω : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => ω i

@[simp] theorem length_streamTake {α : Type*} (ω : ℕ → α) (n : ℕ) :
    (streamTake ω n).length = n := by
  simp [streamTake]

theorem streamTake_take {α : Type*} (ω : ℕ → α) {k n : ℕ} (h : k ≤ n) :
    (streamTake ω n).take k = streamTake ω k := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [streamTake]

/-- **Lempp–Miller–Ng–Turetsky Theorem (LHG11 Theorem 9)**: for every universal monotone machine
`U` over a finite alphabet `α`, every lower-semicomputable discrete semimeasure `m : List α → ℝ≥0∞`
(`∑' x, m x ≤ 1`), and every infinite stream `ω : ℕ → α`,
`(m (streamTake ω n)).toReal / (M U (streamTake ω n)).toReal → 0` as `n → ∞`. -/
theorem Universal.tendsto_discrete_div_M_zero {α : Type} [Primcodable α] [Fintype α]
    {U : MonoMachine α} (hU : Universal U) {m : List α → ℝ≥0∞}
    (hm : LowerSemicomputable m) (hm_sum : ∑' x : List α, m x ≤ 1) (ω : ℕ → α) :
    Tendsto (fun n => (m (streamTake ω n)).toReal / (M U (streamTake ω n)).toReal)
      atTop (𝓝 0) := by
  -- Suffices to show that for every integer `B ≥ 1`, eventually `M U (streamTake ω n) ≥ B * m (...)`:
  have hfin_hits : ∀ (B : ℕ), B ≠ 0 →
      ∀ᶠ n in atTop, (B : ℝ≥0∞) * m (streamTake ω n) ≤ M U (streamTake ω n) := by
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
    -- Extract a finite set `S` of arbitrary size `K` of positive indices `k` with `M U < B * m`:
    have hc_real_pos : 0 < c.toReal := by
      have hle1 : c ≤ 1 := by
        simpa [M_nil] using hdom' []
      exact ENNReal.toReal_pos hc0 (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)
    obtain ⟨K, hK⟩ : ∃ K : ℕ, (B : ℝ) / c.toReal < K := exists_nat_gt _
    have hex_finset : ∀ r : ℕ, ∃ S : Finset ℕ, S.card = r ∧
        ∀ k ∈ S, 1 ≤ k ∧ M U (streamTake ω k) < (B : ℝ≥0∞) * m (streamTake ω k) := by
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
          have hle : k ≤ S.sup id := Finset.le_sup (f := id) hmem
          omega
        refine ⟨insert k S, Finset.card_insert_of_notMem hk_not_mem ▸ congrArg (· + 1) hcard, ?_⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hjS
        · exact ⟨by omega, not_le.1 hk_bad⟩
        · exact hS j hjS
    obtain ⟨S, hScard, hS⟩ := hex_finset K
    let N := S.sup id + 1
    have hN_pos : 0 < N := by omega
    have hS_sub : S ⊆ (Finset.range N).erase 0 := by
      intro k hk
      have hk1 := (hS k hk).1
      have hkle : k ≤ S.sup id := Finset.le_sup (f := id) hk
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    let z := streamTake ω N
    have hz_ne : z ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [z] at this
      omega
    have hz_len : z.length = N := length_streamTake ω N
    have hcredit_S : (K : ℝ≥0∞) * (M U z / B) ≤ SelectedBits.cascade U m qm B z := by
      have hsum_eq : ∑ k ∈ S, SelectedBits.credit U qm B (z.take k) z =
          (K : ℝ≥0∞) * (M U z / B) := by
        calc ∑ k ∈ S, SelectedBits.credit U qm B (z.take k) z
            = ∑ _k ∈ S, (M U z / B) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkle : k ≤ N := by
                have := Finset.le_sup (f := id) hk
                omega
              rw [streamTake_take ω hkle]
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
    have hc_ne_top : c ≠ ⊤ := by
      have hle1 : c ≤ 1 := by simpa [M_nil] using hdom' []
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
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
  have hMn_pos : 0 < M U (streamTake ω n) := hU.M_pos _
  have hMn_top : M U (streamTake ω n) ≠ ⊤ := M_ne_top U _
  have hmn_top : m (streamTake ω n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum (CompleteLattice.summable) _).trans hm_sum)
  have hMr_pos : 0 < (M U (streamTake ω n)).toReal := ENNReal.toReal_pos hMn_pos.ne' hMn_top
  have hreal_le : (B : ℝ) * (m (streamTake ω n)).toReal ≤ (M U (streamTake ω n)).toReal := by
    have h := ENNReal.toReal_mono hMn_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  have hratio_le : (m (streamTake ω n)).toReal / (M U (streamTake ω n)).toReal ≤ 1 / (B : ℝ) := by
    rw [div_le_div_iff₀ hMr_pos (by exact_mod_cast hB_pos), one_mul, mul_comm]
    exact hreal_le
  have hratio_nonneg : 0 ≤ (m (streamTake ω n)).toReal / (M U (streamTake ω n)).toReal :=
    div_nonneg ENNReal.toReal_nonneg hMr_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
  refine hratio_le.trans_lt ?_
  have h1 : 1 / (B : ℝ) < 1 / (1 / ε) :=
    one_div_lt_one_div_of_lt (by positivity) hBgt
  simpa using h1

/-- Specialisation of `Universal.tendsto_discrete_div_M_zero` to binary `Tape`s. -/
theorem Universal.tendsto_discrete_div_M_tape_zero {U : MonoMachine Bool} (hU : Universal U)
    {m : List Bool → ℝ≥0∞} (hm : LowerSemicomputable m)
    (hm_sum : ∑' x : List Bool, m x ≤ 1) (ω : Tape) :
    Tendsto (fun n => (m (ω.take n)).toReal / (M U (ω.take n)).toReal) atTop (𝓝 0) :=
  hU.tendsto_discrete_div_M_zero hm hm_sum ω

/-! ## Theorem 10 (Lattimore–Hutter–Gavane 2011 / Wyeth–Hutter 2025) -/

namespace SelectedBits

/-- Flip the last bit of a binary string (`[]` stays `[]`). -/
def flipLast : List Bool → List Bool
  | [] => []
  | [b] => [!b]
  | a :: b :: xs => a :: flipLast (b :: xs)

@[simp] theorem flipLast_nil : flipLast [] = [] := rfl

theorem flipLast_append_singleton (x : List Bool) (b : Bool) :
    flipLast (x ++ [b]) = x ++ [!b] := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons c rest =>
      simp only [List.cons_append] at ih ⊢
      rw [flipLast, ih]

theorem flipLast_involutive : Function.Involutive flipLast := by
  intro x
  rcases List.eq_nil_or_concat' x with rfl | ⟨xs, b, rfl⟩
  · rfl
  · rw [flipLast_append_singleton, flipLast_append_singleton, Bool.not_not]

theorem primrec_flipLast : Primrec flipLast := by
  have heq : ∀ x : List Bool,
      flipLast x = if x = [] then [] else x.dropLast ++ [!x.getLastD false] := by
    intro x
    rcases List.eq_nil_or_concat' x with rfl | ⟨xs, b, rfl⟩
    · rfl
    · simp [flipLast_append_singleton]
  have hlast : Primrec fun x : List Bool => x.getLastD false :=
    ((Primrec.list_getD false).comp Primrec.id
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))).of_eq fun x => by
      rcases List.eq_nil_or_concat' x with rfl | ⟨xs, b, rfl⟩ <;>
        simp [List.getD_eq_getElem?_getD]
  exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const ([] : List Bool)))
    (Primrec.const ([] : List Bool))
    (Primrec.list_concat.comp Levin.primrec_dropLast (Primrec.not.comp hlast))).of_eq
    fun x => (heq x).symm

/-- `noErrBefore f x` holds when `f` makes no prediction error on any prefix of `x`:
for every `j < x.length`, if `f (x.take j) = some b`, then `x.getI j = b`. -/
def noErrBefore (f : List Bool → Option Bool) (x : List Bool) : Bool :=
  (List.range x.length).all fun j =>
    match f (x.take j) with
    | none => true
    | some b => b == x.getI j

/-- `isFirstErr f z` holds when `z = x ++ [b]` makes its very first `f`-prediction mistake at its
final bit (`noErrBefore f x` and `f x = some (!b)`). -/
def isFirstErr (f : List Bool → Option Bool) (z : List Bool) : Bool :=
  !decide (z = []) &&
    noErrBefore f z.dropLast &&
    (f z.dropLast == some (!z.getLastD false))

theorem isFirstErr_nil (f : List Bool → Option Bool) : isFirstErr f [] = false := rfl

theorem isFirstErr_append_singleton (f : List Bool → Option Bool) (x : List Bool) (b : Bool) :
    isFirstErr f (x ++ [b]) = (noErrBefore f x && (f x == some (!b))) := by
  simp [isFirstErr]

theorem computable_isFirstErr {f : List Bool → Option Bool} (hf : Computable f) :
    Computable (isFirstErr f) := by
  -- Express `noErrBefore f u` via `Computable.list_countP` on `List.range u.length`:
  have hstep_ok : Computable₂ fun (u : List Bool) (j : ℕ) =>
      match f (u.take j) with
      | none => true
      | some b => b == u.getI j := by
    have hfj : Computable fun p : List Bool × ℕ => f (p.1.take p.2) :=
      hf.comp (Primrec.list_take.to_comp.comp Computable.snd Computable.fst)
    have hsome : Computable₂ fun (p : List Bool × ℕ) (b : Bool) => b == p.1.getI p.2 :=
      (Primrec.beq.to_comp.comp Computable.snd
        (Primrec.list_getI.to_comp.comp
          (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))).to₂
    refine ((Computable.option_casesOn hfj (Computable.const true) hsome).of_eq
      (g := fun p : List Bool × ℕ =>
        match f (p.1.take p.2) with | none => true | some b => b == p.1.getI p.2)
      fun ⟨u, j⟩ => ?_).to₂
    rcases f (u.take j) <;> rfl
  have hnoErr : Computable (noErrBefore f) := by
    have hcnt := Computable.list_countP
      (f := fun u : List Bool => List.range u.length)
      (Primrec.list_range.to_comp.comp Computable.list_length) hstep_ok
    refine (Primrec.eq.decide.to_comp.comp hcnt Computable.list_length).of_eq fun u => ?_
    rw [Bool.eq_iff_iff]
    simp [noErrBefore, List.countP_eq_length, List.all_eq_true]
  have hlast : Primrec fun z : List Bool => z.getLastD false :=
    ((Primrec.list_getD false).comp Primrec.id
      (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))).of_eq fun z => by
      rcases List.eq_nil_or_concat' z with rfl | ⟨xs, b, rfl⟩ <;>
        simp [List.getD_eq_getElem?_getD]
  have hc1 : Computable fun z : List Bool => !decide (z = []) :=
    Primrec.not.to_comp.comp (Primrec.eq.decide.comp Primrec.id (Primrec.const ([] : List Bool))).to_comp
  have hc2 : Computable fun z : List Bool => noErrBefore f z.dropLast :=
    hnoErr.comp Levin.primrec_dropLast.to_comp
  have hc3 : Computable fun z : List Bool => f z.dropLast == some (!z.getLastD false) :=
    Primrec.beq.to_comp.comp (hf.comp Levin.primrec_dropLast.to_comp)
      (Primrec.option_some.to_comp.comp (Primrec.not.to_comp.comp hlast.to_comp))
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hc1 hc2) hc3

/-- Minimal `f`-error strings form a prefix-free set. -/
theorem isPrefixFree_isFirstErr (f : List Bool → Option Bool) :
    InformationTheory.IsPrefixFree {z : List Bool | isFirstErr f z = true} := by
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
    · exact absurd ht.symm hne
    · rw [← List.append_assoc] at ht
      exact ⟨t', (List.append_inj_left' ht rfl).1⟩
  have htake_x₂ : x₂.take x₁.length = x₁ := by
    have := List.prefix_iff_eq_take.1 ((List.prefix_append x₁ [b₁]).trans hpre_x)
    simpa using this.symm
  have hget_x₂ : x₂.getI x₁.length = b₁ := by
    obtain ⟨t', rfl⟩ := hpre_x
    rw [List.getI_eq_getElem _ hx₁_len]
    simp [List.getElem_append_right]
  rw [Set.mem_setOf_eq, isFirstErr_append_singleton, Bool.and_eq_true, beq_iff_eq] at hz₁ hz₂
  have hno := List.all_eq_true.1 hz₂.1 x₁.length (List.mem_range.2 hx₁_len)
  rw [htake_x₂, hz₁.2, hget_x₂] at hno
  simp at hno

/-- Total `M U` mass over all minimal `f`-error strings is at most `1`. -/
theorem tsum_M_isFirstErr_le_one (U : MonoMachine Bool) (f : List Bool → Option Bool) :
    (∑' z : List Bool, if isFirstErr f z = true then M U z else 0) ≤ 1 := by
  let E : Set (List Bool) := {z | isFirstErr f z = true}
  have hpf := isPrefixFree_isFirstErr f
  have hdisj : Pairwise (Disjoint on fun z : E => Produces U z.1) := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hn₁' := hn₁.trans (U.run_take_prefix ω (le_max_left n₁ n₂))
    have hn₂' := hn₂.trans (U.run_take_prefix ω (le_max_right n₁ n₂))
    rcases le_total z₁.length z₂.length with hle | hle
    · exact hne (Subtype.ext (hpf _ hz₁ _ hz₂ (List.prefix_of_prefix_length_le hn₁' hn₂' hle)))
    · exact hne (Subtype.ext (hpf _ hz₂ _ hz₁ (List.prefix_of_prefix_length_le hn₂' hn₁' hle)).symm)
  have hind : (∑' z : List Bool, if isFirstErr f z = true then M U z else 0) =
      ∑' z : E, M U z.1 := by
    rw [← tsum_subtype E (fun z => M U z)]
    congr 1; ext z
    by_cases hz : z ∈ E <;> simp [E, Set.indicator, hz]
  rw [hind]
  simp only [M]
  rw [← measure_iUnion hdisj (fun z => measurableSet_produces U z.1)]
  exact prob_le_one

end SelectedBits

/-- **Selected-Bits Convergence Theorem (`LHG11 Theorem 10` / `Wyeth–Hutter Theorem 10`)**:
Let `f : List Bool → Option Bool` be a total computable partial prediction rule, and let `ω : Tape`
satisfy `ω n = b` whenever `f (ω.take n) = some b`. Along any strictly increasing sequence of
indices `idx : ℕ → ℕ` where `f (ω.take (idx i)) = some (ω (idx i))`, the Solomonoff-normalised
predictor `normPred (M U) (ω.take (idx i)) (ω (idx i))` converges to `1` as `i → ∞` for every
universal monotone machine `U`. -/
theorem Universal.tendsto_normPred_selected_bits {U : MonoMachine Bool} (hU : Universal U)
    {f : List Bool → Option Bool} (hf : Computable f) {ω : Tape}
    (hcons : ∀ n b, f (ω.take n) = some b → ω n = b)
    {idx : ℕ → ℕ} (hmono : StrictMono idx)
    (hsel : ∀ i, f (ω.take (idx i)) = some (ω (idx i))) :
    Tendsto (fun i => (normPred (M U) (ω.take (idx i)) (ω (idx i))).toReal)
      atTop (𝓝 1) := by
  let mErr : List Bool → ℝ≥0∞ := fun x =>
    bif SelectedBits.isFirstErr f (SelectedBits.flipLast x) then
      M U (SelectedBits.flipLast x)
    else 0
  have hm_lsc : LowerSemicomputable mErr := by
    have hfl : LowerSemicomputable fun x : List Bool => M U (SelectedBits.flipLast x) := by
      obtain ⟨q, hq, hqm, hqs⟩ := lowerSemicomputable_M U
      exact ⟨fun x n => q (SelectedBits.flipLast x) n,
        (hq.comp (SelectedBits.primrec_flipLast.to_comp.comp Computable.fst) Computable.snd).to₂,
        fun x => hqm _, fun x => hqs _⟩
    exact lowerSemicomputable_cond
      ((SelectedBits.computable_isFirstErr hf).comp SelectedBits.primrec_flipLast.to_comp)
      hfl (lowerSemicomputable_const 0 1) |>.of_eq (by ext x; cases SelectedBits.isFirstErr _ _ <;> simp [mErr])
  have hm_sum : (∑' x : List Bool, mErr x) ≤ 1 := by
    let e : List Bool ≃ List Bool :=
      SelectedBits.flipLast_involutive.toPerm
    calc (∑' x : List Bool, mErr x)
        = ∑' z : List Bool, mErr (e z) := (e.tsum_eq mErr).symm
      _ = ∑' z : List Bool,
            if SelectedBits.isFirstErr f z = true then M U z else 0 := by
          refine tsum_congr fun z => ?_
          have hz : SelectedBits.flipLast (e z) = z := SelectedBits.flipLast_involutive z
          simp only [mErr, hz]
          cases SelectedBits.isFirstErr f z <;> rfl
      _ ≤ 1 := SelectedBits.tsum_M_isFirstErr_le_one U f
  -- At `x_i = ω.take (idx i + 1)`, `flipLast x_i = ω.take (idx i) ++ [!ω (idx i)]` is a first error:
  have hm_at_idx : ∀ i,
      mErr (ω.take (idx i + 1)) = M U (ω.take (idx i) ++ [!ω (idx i)]) := by
    intro i
    rw [Tape.take_succ, mErr, SelectedBits.flipLast_append_singleton]
    have hno : SelectedBits.noErrBefore f (ω.take (idx i)) = true := by
      rw [SelectedBits.noErrBefore, List.all_eq_true]
      intro j hj
      rw [List.mem_range, Tape.length_take] at hj
      rw [Tape.take_take ω hj.le]
      rcases hfj : f (ω.take j) with _ | b
      · rfl
      · simp only [beq_iff_eq]
        rw [List.getI_eq_getElem _ (by simpa using hj), Tape.getElem_take]
        exact (hcons j b hfj).symm
    have herr : SelectedBits.isFirstErr f (ω.take (idx i) ++ [!ω (idx i)]) = true := by
      rw [SelectedBits.isFirstErr_append_singleton, hno, Bool.true_and, beq_iff_eq, hsel i,
        Bool.not_not]
    simp [herr]
  -- Apply Lempp–Miller–Ng–Turetsky along `i ↦ idx i + 1`:
  have hsubseq : StrictMono fun i => idx i + 1 := fun i j hij => Nat.add_lt_add_right (hmono hij) 1
  have hratio0 : Tendsto
      (fun i => (M U (ω.take (idx i) ++ [!ω (idx i)])).toReal /
        (M U (ω.take (idx i) ++ [ω (idx i)])).toReal)
      atTop (𝓝 0) := by
    have h0 := (hU.tendsto_discrete_div_M_tape_zero hm_lsc hm_sum ω).comp hsubseq.tendsto_atTop
    refine h0.congr fun i => ?_
    simp only [Function.comp_apply, hm_at_idx i, Tape.take_succ]
  -- Express `(normPred (M U) (ω.take (idx i)) (ω (idx i))).toReal` as `1 / (1 + ratio_i)`:
  have h1 : Tendsto
      (fun i => (1 : ℝ) / (1 + (M U (ω.take (idx i) ++ [!ω (idx i)])).toReal /
        (M U (ω.take (idx i) ++ [ω (idx i)])).toReal))
      atTop (𝓝 1) := by
    have hadd : Tendsto
        (fun i => (1 : ℝ) + (M U (ω.take (idx i) ++ [!ω (idx i)])).toReal /
          (M U (ω.take (idx i) ++ [ω (idx i)])).toReal)
        atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hratio0
    rw [add_zero] at hadd
    simpa using tendsto_const_nhds.div hadd one_ne_zero
  refine h1.congr fun i => ?_
  set x := ω.take (idx i)
  set b := ω (idx i)
  have hnorm := normPred_eq_div (isSemimeasure_M U) x b
  have hsum_b : ∑ b' : Bool, M U (x ++ [b']) = M U (x ++ [b]) + M U (x ++ [!b]) := by
    cases b <;> simp [Fintype.sum_bool, add_comm]
  rw [hsum_b] at hnorm
  have hA_pos : 0 < M U (x ++ [b]) := hU.M_pos _
  have hA_top : M U (x ++ [b]) ≠ ⊤ := M_ne_top U _
  have hB_top : M U (x ++ [!b]) ≠ ⊤ := M_ne_top U _
  have hAr_pos : 0 < (M U (x ++ [b])).toReal := ENNReal.toReal_pos hA_pos.ne' hA_top
  rw [hnorm, ENNReal.toReal_div, ENNReal.toReal_add hA_top hB_top]
  set A := (M U (x ++ [b])).toReal
  set B := (M U (x ++ [!b])).toReal
  have hAB_pos : 0 < A + B := add_pos_of_pos_of_nonneg hAr_pos ENNReal.toReal_nonneg
  field_simp [hAr_pos.ne', hAB_pos.ne']

/-! ## Non-vacuity witness and sharpness / negative test -/

/-- **Non-vacuity witness** for `SelectedBits`: instantiates Theorem 10 with `universalMachine Bool`
on the echo rule `f x = if x.length % 2 == 1 then some (x.getLastD false) else none` and the
all-`true` tape, showing `normPred` converges to `1` at all odd indices `2 * i + 1`. -/
theorem selectedBits_echo_witness :
    ∃ (U : MonoMachine Bool) (f : List Bool → Option Bool) (ω : Tape) (idx : ℕ → ℕ),
      Universal U ∧ Computable f ∧ StrictMono idx ∧
      (∀ i, f (ω.take (idx i)) = some (ω (idx i))) ∧
      Tendsto (fun i => (normPred (M U) (ω.take (idx i)) (ω (idx i))).toReal) atTop (𝓝 1) := by
  let f : List Bool → Option Bool := fun x =>
    if x.length % 2 = 1 then some (x.getLastD false) else none
  have hf : Computable f := by
    have hlast : Primrec fun x : List Bool => x.getLastD false :=
      ((Primrec.list_getD false).comp Primrec.id
        (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))).of_eq fun x => by
        rcases List.eq_nil_or_concat' x with rfl | ⟨xs, b, rfl⟩ <;>
          simp [List.getD_eq_getElem?_getD]
    have hodd : Primrec fun x : List Bool => decide (x.length % 2 = 1) :=
      Primrec.eq.decide.comp
        (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
        (Primrec.const 1)
    exact (Primrec.ite hodd (Primrec.option_some.comp hlast) (Primrec.const none)).to_comp.of_eq
      fun x => by simp [f]
  let ω : Tape := fun _ => true
  let idx : ℕ → ℕ := fun i => 2 * i + 1
  have hmono : StrictMono idx := fun i j hij => by dsimp [idx]; omega
  have hcons : ∀ n b, f (ω.take n) = some b → ω n = b := by
    intro n b hfn
    dsimp only [f] at hfn
    split_ifs at hfn with hodd
    simp only [Option.some.injEq] at hfn
    have hne : n ≠ 0 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [Tape.take_succ, List.getLastD_concat] at hfn
    exact hfn.symm
  have hsel : ∀ i, f (ω.take (idx i)) = some (ω (idx i)) := by
    intro i
    have hodd : (ω.take (2 * i + 1)).length % 2 = 1 := by simp; omega
    simp only [f, idx, hodd, ↓reduceIte, Option.some.injEq]
    rw [Tape.take_succ, List.getLastD_concat]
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
  -- Almost every fair-coin tape has `M U` predictions (and hence `normPred (M U)`) converge to `1/2`:
  have hae := hU.ae_isMLRandom_and_tendsto
  obtain ⟨ω, _, hconv⟩ := hae.exists
  refine ⟨U, ω, hU, fun h1 => ?_⟩
  -- Compare `normPred (M U) (ω.take i) (ω i)` with `cond U (ω.take i) [ω i] / survNext`:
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
    simp only [normPred, survNext, Fintype.sum_bool, hc_eq]
    rw [ENNReal.toReal_div, ENNReal.toReal_add ht_top hf_top, add_comm]
  have heq : (1 : ℝ) = 2⁻¹ := tendsto_nhds_unique h1 hhalf
  norm_num at heq

end SOA.Agency

#print axioms SOA.Agency.Universal.tendsto_discrete_div_M_zero
#print axioms SOA.Agency.Universal.tendsto_discrete_div_M_tape_zero
#print axioms SOA.Agency.Universal.tendsto_normPred_selected_bits
#print axioms SOA.Agency.selectedBits_echo_witness
#print axioms SOA.Agency.not_tendsto_normPred_one_without_computable_predictor
