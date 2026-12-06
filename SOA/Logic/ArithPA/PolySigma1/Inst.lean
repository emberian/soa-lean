import SOA.Logic.ArithPA.PolySigma1
import SOA.Logic.ArithPA.PolySigma1.AllElim
import SOA.Logic.ArithPA.BoxBasics

set_option autoImplicit false

/-!
# Instances of valid schemas at numerals, in every model

* `PL L a k`: the polynomial bound `a ≤ k * L ^ k`, closed under sums and products.
* `boxCoreV_definable`: the box is a `𝚺₁` relation.
* `TermIs t e a`: at the numerals of `e` the term `t` is the numeral of `a`; `subst_termIs` replaces
  the variables of a formula by such terms.
* `inst_box`: a valid low-rank semisentence is boxed at every tuple of numerals, at a length linear
  in their bit lengths; `box_rule1`, `box_rule2`, `box_rule3` are the derived rules.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Polynomial bounds -/

/-- `a` is at most `k * L ^ k`. -/
def PL (L a : V) (k : ℕ) : Prop := a ≤ (k : V) * L ^ k

lemma one_le_pow' {L : V} (hL : 1 ≤ L) (k : ℕ) : 1 ≤ L ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; calc (1 : V) = 1 * 1 := by simp
      _ ≤ L ^ k * L := mul_le_mul ih hL (by simp) (by simp)

lemma pow_le_pow_add {L : V} (hL : 1 ≤ L) (j k : ℕ) : L ^ j ≤ L ^ (j + k) := by
  rw [pow_add]
  calc L ^ j = L ^ j * 1 := by simp
    _ ≤ L ^ j * L ^ k := mul_le_mul (le_refl _) (one_le_pow' hL k) (by simp) (by simp)

lemma pow_le_pow_of_le' {L : V} (hL : 1 ≤ L) {j k : ℕ} (h : j ≤ k) : L ^ j ≤ L ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  exact pow_le_pow_add hL j i

lemma pow_le_pow_base {L L' : V} (h : L ≤ L') (k : ℕ) : L ^ k ≤ L' ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact mul_le_mul ih h (by simp) (by simp)

namespace PL

variable {L a b : V} {j k : ℕ}

lemma le (h : PL L b k) (hab : a ≤ b) : PL L a k := le_trans hab h

lemma mono (hL : 1 ≤ L) (h : PL L a j) (hjk : j ≤ k) : PL L a k :=
  le_trans h (mul_le_mul (by exact_mod_cast hjk) (pow_le_pow_of_le' hL hjk) (by simp) (by simp))

lemma add (hL : 1 ≤ L) (ha : PL L a j) (hb : PL L b k) : PL L (a + b) (j + k) := by
  have h1 := ha.mono hL (Nat.le_add_right j k)
  have h2 : b ≤ (k : V) * L ^ (j + k) :=
    le_trans hb (mul_le_mul (le_refl _) (pow_le_pow_of_le' hL (Nat.le_add_left k j)) (by simp) (by simp))
  have h3 : a ≤ (j : V) * L ^ (j + k) :=
    le_trans ha (mul_le_mul (le_refl _) (pow_le_pow_add hL j k) (by simp) (by simp))
  show a + b ≤ ((j + k : ℕ) : V) * L ^ (j + k)
  rw [Nat.cast_add, add_mul]
  exact add_le_add h3 h2

lemma mul (hL : 1 ≤ L) (ha : PL L a j) (hb : PL L b k) : PL L (a * b) (j * k + j + k) := by
  have h1 : a * b ≤ ((j : V) * L ^ j) * ((k : V) * L ^ k) := mul_le_mul ha hb (by simp) (by simp)
  have e : ((j : V) * L ^ j) * ((k : V) * L ^ k) = ((j * k : ℕ) : V) * L ^ (j + k) := by
    rw [pow_add]; push_cast; ring
  rw [e] at h1
  exact le_trans h1 (mul_le_mul (by exact_mod_cast (by omega : j * k ≤ j * k + j + k))
    (pow_le_pow_of_le' hL (by omega)) (by simp) (by simp))

lemma nat (hL : 1 ≤ L) (c : ℕ) : PL L (c : V) c := by
  show (c : V) ≤ (c : V) * L ^ c
  calc (c : V) = (c : V) * 1 := by simp
    _ ≤ (c : V) * L ^ c := mul_le_mul (le_refl _) (one_le_pow' hL c) (by simp) (by simp)

lemma self : PL L L 1 := by simp [PL]

lemma base {L' : V} (h : PL L a k) (hLL : L ≤ L') : PL L' a k :=
  le_trans h (mul_le_mul (le_refl _) (pow_le_pow_base hLL k) (by simp) (by simp))

end PL

lemma sum_len_le : ∀ {m : ℕ} (e : Fin m → V) (M : V), (∀ i, ‖e i‖ ≤ M) →
    (∑ i, ‖e i‖) ≤ (m : V) * M
  | 0, _, _, _ => by simp
  | m + 1, e, M, h => by
    rw [Fin.sum_univ_succ]
    have := sum_len_le (fun i : Fin m => e i.succ) M (fun i => h i.succ)
    calc ‖e 0‖ + ∑ i : Fin m, ‖e i.succ‖ ≤ M + (m : V) * M := add_le_add (h 0) this
      _ = ((m + 1 : ℕ) : V) * M := by push_cast; ring

/-! ### The box is a `𝚺₁` relation -/

@[definability] instance boxCoreV_definable (r : Bool) :
    𝚺ᴬ₁-Relation (BoxCoreV r : V → V → Prop) :=
  ⟨.mkSigma (Rew.emb ▹ boxCoreSemi r)
      (by simpa using hierarchy_sigma1_of_sigRank_le_one _ (bpRanks_boxCoreSemi r).1), by
    intro v
    have hv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
    show _ ↔ BoxCoreV r (v 0) (v 1)
    rw [← boxCoreSemi_eval, hv]; simp⟩

lemma def_box (r : Bool) {f g : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (hg : 𝚺ᴬ₁-Function₁ g) :
    𝚺ᴬ₁-Predicate (fun x : V => BoxCoreV r (f x) (g x)) := by definability

/-! ### Terms that are numerals -/

/-- At the numerals of `e`, the term `t` is the numeral of `a`. -/
def TermIs {n : ℕ} (t : ArithTerm n) (e : Fin n → V) (a : V) : Prop :=
  evalChunksPairV (chunksOfTerm n 0 t) e = (bnumCodeV a, bnumLenV a)

/-- `(1 + 1) * t`. -/
def tDbl {n : ℕ} (t : ArithTerm n) : ArithTerm n := tMul (tAdd tOne tOne) t

/-- `(1 + 1) * t + 1`. -/
def tOdd {n : ℕ} (t : ArithTerm n) : ArithTerm n := tAdd (tDbl t) tOne

lemma chunksOfTerm_bvar_zero {n : ℕ} (x : Fin n) :
    chunksOfTerm n 0 (#x : ArithTerm n) = [.param x] := by
  simp [chunksOfTerm]

lemma TermIs.bvar {n : ℕ} (e : Fin n → V) (x : Fin n) : TermIs (#x) e (e x) := by
  simp [TermIs, chunksOfTerm_bvar_zero, evalChunksPairV]

lemma TermIs.zero {n : ℕ} (e : Fin n → V) : TermIs (tZero : ArithTerm n) e 0 := by
  simp [TermIs, tZero, chunksOfTerm, evalChunksPairV, TOK_ZERO]

lemma TermIs.one {n : ℕ} (e : Fin n → V) : TermIs (tOne : ArithTerm n) e 1 := by
  simp [TermIs, tOne, chunksOfTerm, evalChunksPairV, TOK_ONE]

lemma TermIs.dbl {n : ℕ} {t : ArithTerm n} {e : Fin n → V} {a : V} (h : TermIs t e a)
    (ha : 0 < a) : TermIs (tDbl t) e (2 * a) := by
  simp only [TermIs] at h ⊢
  simp only [tDbl, tMul, tAdd, tOne, chunksOfTerm, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.cons_append, List.nil_append, evalChunksPairV, h, bnumCodeV_even ha, bnumLenV_even ha,
    TOK_MUL, TOK_ADD, TOK_ONE]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

lemma TermIs.odd {n : ℕ} {t : ArithTerm n} {e : Fin n → V} {a : V} (h : TermIs t e a)
    (ha : 0 < a) : TermIs (tOdd t) e (2 * a + 1) := by
  simp only [TermIs] at h ⊢
  have happ := evalChunksPairV_append (chunksOfTerm n 0 t) [SubstChunk.const 2] e
  simp only [h, evalChunksPairV] at happ
  simp only [tOdd, tDbl, tMul, tAdd, tOne, chunksOfTerm, Matrix.cons_val_zero, Matrix.cons_val_one,
    List.cons_append, List.nil_append, evalChunksPairV, bnumCodeV_odd ha, bnumLenV_odd ha,
    TOK_MUL, TOK_ADD, TOK_ONE]
  refine Prod.ext ?_ ?_ <;> simp [happ.1, happ.2, bnumPowV] <;> ring

lemma termIs_nil {n : ℕ} {e : Fin n → V} {w : Fin 0 → ArithTerm n} {e' : Fin 0 → V} :
    ∀ i, TermIs (w i) e (e' i) := fun i => i.elim0

lemma termIs_cons {n m : ℕ} {e : Fin n → V} {t : ArithTerm n} {a : V} {w : Fin m → ArithTerm n}
    {e' : Fin m → V} (h0 : TermIs t e a) (h : ∀ i, TermIs (w i) e (e' i)) :
    ∀ i, TermIs ((t :> w) i) e ((a :> e') i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using h0
  | succ i => simpa using h i

/-! ### Substituting numeral terms for the variables of a formula -/

/-- The chunks of a term substituted for a parameter. -/
def substChunk {m n : ℕ} (w : Fin m → ArithTerm n) : SubstChunk m → List (SubstChunk n)
  | .const t => [.const t]
  | .param i => chunksOfTerm n 0 (w i)

lemma flatMap_substChunk_const {m n : ℕ} (w : Fin m → ArithTerm n) (l : List ℕ) :
    (l.map SubstChunk.const).flatMap (substChunk w) = l.map SubstChunk.const := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [substChunk, ih]

/-- A term shifted under `d` binders. -/
def shiftN {n : ℕ} : (d : ℕ) → ArithTerm n → ArithTerm (n + d)
  | 0, t => t
  | d + 1, t => Rew.bShift (shiftN d t)

lemma shiftN_bvar {n : ℕ} (d : ℕ) (x : Fin n) :
    shiftN d (#x : ArithTerm n) = #⟨x.val + d, by omega⟩ := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [shiftN, ih]; rfl

lemma shiftN_func {n : ℕ} (d : ℕ) {ar : ℕ} (f : (ℒₒᵣ).Func ar) (v : Fin ar → ArithTerm n) :
    shiftN d (Semiterm.func f v) = Semiterm.func f (fun i => shiftN d (v i)) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [shiftN, ih, Rew.func]; rfl

lemma chunksOfTerm_shiftN {n : ℕ} (d : ℕ) (t : ArithTerm n) :
    chunksOfTerm n d (shiftN d t) = chunksOfTerm n 0 t := by
  induction t with
  | bvar x =>
    rw [shiftN_bvar]
    simp [chunksOfTerm]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    rw [shiftN_func]
    match ar, f with
    | 0, .zero => simp [chunksOfTerm]
    | 0, .one => simp [chunksOfTerm]
    | 2, .add => simp [chunksOfTerm, ih]
    | 2, .mul => simp [chunksOfTerm, ih]

/-- Under `d` binders, `ω` fixes the bound variables and substitutes `w` for the parameters. -/
def SubstOk {m n k : ℕ} (w : Fin m → ArithTerm n) (d : ℕ)
    (ω : Rew ℒₒᵣ Empty k Empty (n + d)) : Prop :=
  ∀ x : Fin k, (∀ hx : x.val < d, ω #x = #⟨x.val, by omega⟩) ∧
    (d ≤ x.val → ∃ h : x.val - d < m, ω #x = shiftN d (w ⟨x.val - d, h⟩))

lemma SubstOk.zero {m n : ℕ} (w : Fin m → ArithTerm n) :
    SubstOk w 0 (Rew.subst w : Rew ℒₒᵣ Empty m Empty (n + 0)) := by
  intro x
  exact ⟨fun hx => absurd hx (Nat.not_lt_zero _), fun _ => ⟨by simp, by simp [shiftN]⟩⟩

lemma SubstOk.q {m n k d : ℕ} {w : Fin m → ArithTerm n} {ω : Rew ℒₒᵣ Empty k Empty (n + d)}
    (h : SubstOk w d ω) : SubstOk w (d + 1) (ω.q : Rew ℒₒᵣ Empty (k + 1) Empty (n + (d + 1))) := by
  intro x
  cases x using Fin.cases with
  | zero => exact ⟨fun _ => by simp, fun h0 => absurd h0 (by simp)⟩
  | succ y =>
    obtain ⟨h1, h2⟩ := h y
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have := h1 (by simpa using hx)
      rw [Rew.q_bvar_succ, this]
      rfl
    · obtain ⟨hm, he⟩ := h2 (by simpa using hx)
      refine ⟨by simpa using hm, ?_⟩
      rw [Rew.q_bvar_succ, he]
      simp only [shiftN, Fin.val_succ, Nat.add_sub_add_right]

lemma chunksOfTerm_substOk {m n k d : ℕ} {w : Fin m → ArithTerm n}
    {ω : Rew ℒₒᵣ Empty k Empty (n + d)} (h : SubstOk w d ω) (t : ArithTerm k) :
    chunksOfTerm n d (ω t) = (chunksOfTerm m d t).flatMap (substChunk w) := by
  induction t with
  | bvar x =>
    obtain ⟨h1, h2⟩ := h x
    by_cases hx : x.val < d
    · rw [h1 hx]
      simp [chunksOfTerm, hx, flatMap_substChunk_const]
    · obtain ⟨hm, he⟩ := h2 (not_lt.mp hx)
      rw [he, chunksOfTerm_shiftN]
      simp [chunksOfTerm, hx, hm, substChunk]
  | fvar x => exact Empty.elim x
  | @func ar f v ih =>
    rw [Rew.func]
    match ar, f with
    | 0, .zero => simp [chunksOfTerm, substChunk]
    | 0, .one => simp [chunksOfTerm, substChunk]
    | 2, .add => simp [chunksOfTerm, substChunk, ih]
    | 2, .mul => simp [chunksOfTerm, substChunk, ih]

lemma chunksOfForm_substOk {m n : ℕ} (w : Fin m → ArithTerm n) :
    ∀ {k : ℕ} (φ : ArithmeticSemisentence k) (d : ℕ) (ω : Rew ℒₒᵣ Empty k Empty (n + d)),
      SubstOk w d ω →
      chunksOfForm n d (ω ▹ φ) = (chunksOfForm m d φ).flatMap (substChunk w)
  | _, ⊤, _, _, _ => by simp [chunksOfForm, substChunk]
  | _, ⊥, _, _, _ => by simp [chunksOfForm, substChunk]
  | _, .rel (arity := 2) .eq v, d, ω, h => by
      rw [Semiformula.rew_rel]
      simp [chunksOfForm, substChunk, chunksOfTerm_substOk h]
  | _, .nrel (arity := 2) .eq v, d, ω, h => by
      rw [Semiformula.rew_nrel]
      simp [chunksOfForm, substChunk, chunksOfTerm_substOk h]
  | _, .rel (arity := 2) .lt v, d, ω, h => by
      rw [Semiformula.rew_rel]
      simp [chunksOfForm, substChunk, chunksOfTerm_substOk h]
  | _, .nrel (arity := 2) .lt v, d, ω, h => by
      rw [Semiformula.rew_nrel]
      simp [chunksOfForm, substChunk, chunksOfTerm_substOk h]
  | _, φ ⋏ ψ, d, ω, h => by
      have e : ω ▹ (φ ⋏ ψ) = (ω ▹ φ) ⋏ (ω ▹ ψ) := by simp
      rw [e]
      simp [chunksOfForm, substChunk, chunksOfForm_substOk w φ d ω h,
        chunksOfForm_substOk w ψ d ω h]
  | _, φ ⋎ ψ, d, ω, h => by
      have e : ω ▹ (φ ⋎ ψ) = (ω ▹ φ) ⋎ (ω ▹ ψ) := by simp
      rw [e]
      simp [chunksOfForm, substChunk, chunksOfForm_substOk w φ d ω h,
        chunksOfForm_substOk w ψ d ω h]
  | _, ∀¹ φ, d, ω, h => by
      have e : ω ▹ (∀¹ φ) = ∀¹ (ω.q ▹ φ) := by simp
      rw [e]
      simp [chunksOfForm, substChunk, chunksOfForm_substOk w φ (d + 1) ω.q h.q]
  | _, ∃¹ φ, d, ω, h => by
      have e : ω ▹ (∃¹ φ) = ∃¹ (ω.q ▹ φ) := by simp
      rw [e]
      simp [chunksOfForm, substChunk, chunksOfForm_substOk w φ (d + 1) ω.q h.q]

lemma evalChunks_flatMap {m n : ℕ} {w : Fin m → ArithTerm n} {e : Fin n → V} {e' : Fin m → V}
    (h : ∀ i, TermIs (w i) e (e' i)) (cs : List (SubstChunk m)) :
    evalChunksPairV (cs.flatMap (substChunk w)) e = evalChunksPairV cs e' := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | const t => simp [substChunk, evalChunksPairV, ih]
    | param i =>
      have happ := evalChunksPairV_append (chunksOfTerm n 0 (w i))
        (cs.flatMap (substChunk w)) e
      have hi := h i
      simp only [TermIs] at hi
      rw [List.flatMap_cons]
      refine Prod.ext ?_ ?_
      · show (evalChunksPairV (chunksOfTerm n 0 (w i) ++ _) e).1 = _
        rw [happ.1, hi, ih]; rfl
      · show (evalChunksPairV (chunksOfTerm n 0 (w i) ++ _) e).2 = _
        rw [happ.2, hi, ih]; rfl

/-- Substituting terms that are numerals for the variables of `φ`. -/
theorem subst_termIs {m n : ℕ} (φ : ArithmeticSemisentence m) {w : Fin m → ArithTerm n}
    {e : Fin n → V} {e' : Fin m → V} (h : ∀ i, TermIs (w i) e (e' i)) :
    substBnumVecV (Semiformula.subst φ w) e = substBnumVecV φ e' := by
  show (evalChunksPairV (chunksOfForm n 0 (Rew.subst w ▹ φ)) e).1 = _
  rw [chunksOfForm_substOk w φ 0 (Rew.subst w) (SubstOk.zero w), evalChunks_flatMap h]
  rfl

/-! ### Valid schemas at numerals -/

/-- A semisentence of ranks at most `(8, 7)` that holds in every model of `𝗜𝚺₁` is boxed, in every
model, at every tuple of numerals, at a length linear in their bit lengths. -/
theorem inst_box : ∀ {m : ℕ} (φ : ArithmeticSemisentence m), sigRank φ ≤ 8 → piRank φ ≤ 7 →
    (∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V), V ⊧/e φ) →
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V),
      BoxCoreV true ((c : V) * ((∑ i, ‖e i‖) + 1)) (substBnumVecV φ e)
  | 0, φ, hs, hp, h => by
    have hprov : 𝗜𝚺₁ ⊢ φ := by
      apply Arithmetic.complete.{0} 𝗜𝚺₁
      intro V _ _
      simpa [models_iff, Matrix.empty_eq] using h V ![]
    obtain ⟨k, hk⟩ := boxCoreV_of_provable (σ := φ) (by simp only [bpRank]; omega) hprov
    refine ⟨k, fun {V} _ _ e => ?_⟩
    have he : e = ![] := Matrix.empty_eq e
    subst he
    rw [substBnumVecV_closed]
    simpa using hk (V := V)
  | m + 1, φ, hs, hp, h => by
    obtain ⟨c₁, h₁⟩ := inst_box (∀¹ φ)
      (by simp only [sigRank, bpRanks]; split_ifs <;> simp only [piRank] at hp <;> omega)
      (by simp only [piRank, bpRanks]; split_ifs <;> simp only [piRank] at hp <;> omega)
      (fun V _ _ e => by
        simp only [Semiformula.Evalb, Semiformula.eval_all]
        exact fun x => h V (x :> e))
    obtain ⟨C, hC⟩ := boxCoreV_allElim_bnum φ ⟨hs, by omega⟩
    refine ⟨C + c₁ + 1, fun {V} _ _ e => ?_⟩
    have he : e = (e 0 :> fun i => e i.succ) := by
      funext i; cases i using Fin.cases <;> simp
    have hd := boxCoreV_dist (hC (e 0) (fun i => e i.succ)) (h₁ (fun i => e i.succ))
    rw [← he] at hd
    refine boxCoreV_mono ?_ hd
    rw [Fin.sum_univ_succ]
    have e1 : ((C + c₁ + 1 : ℕ) : V) * (‖e 0‖ + ∑ i : Fin m, ‖e i.succ‖ + 1) =
        (C : V) * (‖e 0‖ + (∑ i : Fin m, ‖e i.succ‖) + 1) +
          ((c₁ : V) * ((∑ i : Fin m, ‖e i.succ‖) + 1) + (c₁ : V) * ‖e 0‖ +
            (‖e 0‖ + ∑ i : Fin m, ‖e i.succ‖) + 1) := by
      push_cast; ring
    rw [e1, add_assoc]
    exact add_le_add (le_refl _) (add_le_add (le_trans le_self_add le_self_add) (le_refl _))

/-- A valid rule with one premise. -/
theorem box_rule1 {m : ℕ} {A B : ArithmeticSemisentence m} (hA : LowRank A) (hB : LowRank B)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V),
      V ⊧/e A → V ⊧/e B) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V) (a : V),
      BoxCoreV true a (substBnumVecV A e) →
      BoxCoreV true ((c : V) * ((∑ i, ‖e i‖) + 1) + a + 1) (substBnumVecV B e) := by
  have hr := hA.imp hB
  obtain ⟨c, hc⟩ := inst_box (A 🡒 B) (hr.1.trans (by omega)) (hr.2.trans (by omega))
    (fun V _ _ e => by simpa using h V e)
  refine ⟨c, fun {V} _ _ e a ha => ?_⟩
  have := hc e
  rw [substBnumVecV_imp] at this
  exact boxCoreV_dist this ha

/-- A valid rule with two premises. -/
theorem box_rule2 {m : ℕ} {A₁ A₂ B : ArithmeticSemisentence m} (h₁ : LowRank A₁)
    (h₂ : LowRank A₂) (hB : LowRank B)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V),
      V ⊧/e A₁ → V ⊧/e A₂ → V ⊧/e B) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V) (a₁ a₂ : V),
      BoxCoreV true a₁ (substBnumVecV A₁ e) → BoxCoreV true a₂ (substBnumVecV A₂ e) →
      BoxCoreV true ((c : V) * ((∑ i, ‖e i‖) + 1) + a₁ + 1 + a₂ + 1) (substBnumVecV B e) := by
  have hr := h₁.imp (h₂.imp hB)
  obtain ⟨c, hc⟩ := inst_box (A₁ 🡒 A₂ 🡒 B) (hr.1.trans (by omega)) (hr.2.trans (by omega))
    (fun V _ _ e => by simpa using h V e)
  refine ⟨c, fun {V} _ _ e a₁ a₂ ha₁ ha₂ => ?_⟩
  have := hc e
  rw [substBnumVecV_imp, substBnumVecV_imp] at this
  exact boxCoreV_dist (boxCoreV_dist this ha₁) ha₂

/-- A valid rule with three premises. -/
theorem box_rule3 {m : ℕ} {A₁ A₂ A₃ B : ArithmeticSemisentence m} (h₁ : LowRank A₁)
    (h₂ : LowRank A₂) (h₃ : LowRank A₃) (hB : LowRank B)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V),
      V ⊧/e A₁ → V ⊧/e A₂ → V ⊧/e A₃ → V ⊧/e B) :
    ∃ c : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V) (a₁ a₂ a₃ : V),
      BoxCoreV true a₁ (substBnumVecV A₁ e) → BoxCoreV true a₂ (substBnumVecV A₂ e) →
      BoxCoreV true a₃ (substBnumVecV A₃ e) →
      BoxCoreV true ((c : V) * ((∑ i, ‖e i‖) + 1) + a₁ + 1 + a₂ + 1 + a₃ + 1)
        (substBnumVecV B e) := by
  have hr := h₁.imp (h₂.imp (h₃.imp hB))
  obtain ⟨c, hc⟩ := inst_box (A₁ 🡒 A₂ 🡒 A₃ 🡒 B) (hr.1.trans (by omega)) (hr.2.trans (by omega))
    (fun V _ _ e => by simpa using h V e)
  refine ⟨c, fun {V} _ _ e a₁ a₂ a₃ ha₁ ha₂ ha₃ => ?_⟩
  have := hc e
  rw [substBnumVecV_imp, substBnumVecV_imp, substBnumVecV_imp] at this
  exact boxCoreV_dist (boxCoreV_dist (boxCoreV_dist this ha₁) ha₂) ha₃

end SOA.Logic.ArithPA
