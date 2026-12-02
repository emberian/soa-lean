import SOA.Agency.LogicalInduction.Market

set_option autoImplicit false

/-!
# Budgeted accounts and the trading firm

The budgeter uses opening capital as the positive denominator at every world. A closed
account contributes no further holdings. The firm admits new accounts only after their
entry day and funds each by a summable geometric weight.
-/

open Finset SOA.Solomonoff

namespace SOA.Agency.LogicalInduction

/-- The largest admissible fraction of a position at one world when opening capital is
`u > 0` and today's change in liquidation value is `v`. -/
def budgetFraction {R : Type} [Field R] [LinearOrder R] (u v : R) : R :=
  u / max u (-v)

theorem budgetFraction_mem_Icc {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u : R} (hu : 0 < u) (v : R) : budgetFraction u v ∈ Set.Icc (0:R) 1 :=
  ⟨div_nonneg hu.le (hu.le.trans (le_max_left _ _)),
   (div_le_one (hu.trans_le (le_max_left _ _))).2 (le_max_left _ _)⟩

theorem budgetFraction_eq_one {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u v : R} (hu : 0 < u) (h : 0 ≤ u+v) : budgetFraction u v = 1 := by
  rw [budgetFraction, max_eq_left (by linarith), div_self hu.ne']

theorem continuous_budgetFraction {P : Type} [TopologicalSpace P] {u : ℝ} (hu : 0 < u)
    {v : P → ℝ} (hv : Continuous v) : Continuous fun p => budgetFraction u (v p) :=
  continuous_const.div (continuous_const.max hv.neg) fun _ => (hu.trans_le (le_max_left _ _)).ne'

/-- The common scale applied to all shares today. The list contains the opening capital and gain
in each currently plausible world. -/
def budgeter {R : Type} [Field R] [LinearOrder R] (uv : List (R × R)) : R :=
  uv.foldr (fun t b => min (budgetFraction t.1 t.2) b) 1

private theorem budgeter_cons {R : Type} [Field R] [LinearOrder R] (u v : R) (rest : List (R × R)) :
    budgeter ((u,v)::rest) = min (budgetFraction u v) (budgeter rest) := rfl

theorem budgeter_mem_Icc {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (uv : List (R × R)) (hu : ∀ t ∈ uv, 0 < t.1) :
    budgeter uv ∈ Set.Icc (0:R) 1 := by
  induction uv with
  | nil => simp [budgeter]
  | cons t l ih =>
    rw [show t = (t.1,t.2) from rfl, budgeter_cons]
    have h₁ := budgetFraction_mem_Icc (hu t List.mem_cons_self) t.2
    have h₂ := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    exact ⟨le_min h₁.1 h₂.1, (min_le_right _ _).trans h₂.2⟩

private theorem budgeter_le {R : Type} [Field R] [LinearOrder R] {uv : List (R × R)}
    {t : R × R} (ht : t ∈ uv) : budgeter uv ≤ budgetFraction t.1 t.2 := by
  induction uv with
  | nil => simp at ht
  | cons a l ih =>
    rw [show a = (a.1,a.2) from rfl, budgeter_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

/-- Even a loss exhausting one possible world's capital leaves every world solvent. -/
theorem budgeter_solvent {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {uv : List (R × R)} (hu : ∀ t ∈ uv, 0 < t.1) {t : R × R} (ht : t ∈ uv) :
    0 ≤ t.1 + budgeter uv * t.2 := by
  have hpos := hu t ht
  have hnn := (budgeter_mem_Icc uv hu).1
  have hb := budgeter_le ht
  have hd : 0 < max t.1 (-t.2) := hpos.trans_le (le_max_left _ _)
  have hl := (le_div_iff₀ hd).mp hb
  have h := mul_le_mul_of_nonneg_left (le_max_right t.1 (-t.2)) hnn
  linarith

theorem budgeter_eq_one {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {uv : List (R × R)} (hu : ∀ t ∈ uv, 0 < t.1 ∧ 0 ≤ t.1+t.2) : budgeter uv = 1 := by
  induction uv with
  | nil => rfl
  | cons t l ih =>
    rw [show t = (t.1,t.2) from rfl, budgeter_cons,
      budgetFraction_eq_one (hu t List.mem_cons_self).1 (hu t List.mem_cons_self).2,
      ih (fun a ha => hu a (List.mem_cons_of_mem _ ha)), min_self]

theorem continuous_budgeter {P : Type} [TopologicalSpace P] {W : Type} (ws : List W)
    (u : W → ℝ) (v : P → W → ℝ) (hu : ∀ w ∈ ws, 0 < u w)
    (hv : ∀ w ∈ ws, Continuous fun p => v p w) :
    Continuous fun p => budgeter (ws.map fun w => (u w, v p w)) := by
  induction ws with
  | nil => exact continuous_const
  | cons w ws ih =>
    exact (continuous_budgetFraction (hu _ List.mem_cons_self) (hv _ List.mem_cons_self)).min
      (ih (fun a ha => hu _ (List.mem_cons_of_mem _ ha)) (fun a ha => hv _ (List.mem_cons_of_mem _ ha)))

/-- Ignore all trades through the entry date. -/
def afterDay {Atom : Type} (m : ℕ) (T : ℕ → Trade Atom) (n : ℕ) : Trade Atom :=
  if m < n then T n else []

def accountWeight (k m : ℕ) : ℚ := (2:ℚ)⁻¹^(k+1) * (2:ℚ)⁻¹^(m+1)

/-- Normalize by the largest absolute past liquidation value across earlier dates and worlds. -/
def entryCapital (pastWealth : List ℚ) : ℚ := 1 + pastWealth.foldr (fun z m => max |z| m) 0

theorem entryCapital_ge_one (xs : List ℚ) : 1 ≤ entryCapital xs := by
  cases xs with
  | nil => simp [entryCapital]
  | cons x xs => exact le_add_of_nonneg_right ((abs_nonneg x).trans (le_max_left _ _))

theorem abs_lt_entryCapital {x : ℚ} {xs : List ℚ} (hx : x ∈ xs) : |x| < entryCapital xs := by
  suffices h : |x| ≤ xs.foldr (fun z m => max |z| m) 0 by unfold entryCapital; linarith
  induction xs with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def accountScale (m : ℕ) (pastWealth : List ℚ) : ℚ :=
  (2 * entryCapital pastWealth * (m+1))⁻¹

theorem accountScale_pos (m : ℕ) (xs : List ℚ) : 0 < accountScale m xs := by
  have hx : 0 < entryCapital xs := zero_lt_one.trans_le (entryCapital_ge_one xs)
  unfold accountScale
  positivity

/-- A trader with global downside at most the entry day has strictly positive capital after
discarding its pre-entry holdings and applying the fixed entry scale. -/
theorem normalized_capital_pos {m : ℕ} {xs : List ℚ} {opening later : ℚ}
    (ho : opening ∈ xs) (hl : -(m:ℚ) ≤ later) :
    0 < 1 + accountScale m xs * (later-opening) := by
  have hL := entryCapital_ge_one xs
  have hO := (le_abs_self opening).trans_lt (abs_lt_entryCapital ho)
  have hd : 0 < 2 * entryCapital xs * ((m:ℚ)+1) := by positivity
  rw [accountScale, inv_mul_eq_div, ← neg_lt_iff_pos_add', lt_div_iff₀ hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg (α := ℚ) m)]

private theorem sum_half (n : ℕ) : (∑ k ∈ range n, (2:ℚ)⁻¹^(k+1)) = 1-(2:ℚ)⁻¹^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem sum_accountWeight_le_one (n : ℕ) :
    (∑ m ∈ range n, ∑ k ∈ range (m+1), accountWeight k m) ≤ 1 := by
  calc
    _ ≤ ∑ m ∈ range n, (2:ℚ)⁻¹^(m+1) := by
      apply sum_le_sum
      intro m _
      simp only [accountWeight, ← sum_mul, sum_half]
      exact mul_le_of_le_one_left (by positivity) (by linarith [show 0 ≤ (2:ℚ)⁻¹^(m+1) by positivity])
    _ ≤ 1 := by rw [sum_half]; linarith [show 0 ≤ (2:ℚ)⁻¹^n by positivity]

namespace PriceExpr

variable {Atom : Type}

def literal (q : ℚ) : PriceExpr Atom := [.inl (Fraction.ofRat q)]
def observe (n : ℕ) (s : Sent Atom) : PriceExpr Atom := [.inr (.inl (n,s))]
def binary (i : Fin 5) (a b : PriceExpr Atom) : PriceExpr Atom := a ++ b ++ [.inr (.inr (if i=4 then 3 else i))]
def reciprocal (a : PriceExpr Atom) : PriceExpr Atom := a ++ [.inr (.inr 4)]

/-- Make a program independent of the stack below its operands. This is needed when
a trader-supplied program (which may read an empty stack) is embedded in another expression. -/
def normalize (e : PriceExpr Atom) : PriceExpr Atom :=
  run (literal 0) (fun c => [.inl c]) (fun q => [.inr (.inl q)]) reciprocal binary e

def minimum (a b : PriceExpr Atom) : PriceExpr Atom :=
  binary 1 (literal 0) (binary 3 (binary 1 (literal 0) a) (binary 1 (literal 0) b))

def combine (i : Fin 5) (y x : ℚ) : ℚ :=
  if i=0 then y+x else if i=1 then y-x else if i=2 then y*x else max y x

private def step (n : ℕ) (p : ℕ → Sent Atom → ℚ) (st : List ℚ) :
    (ℕ × ℕ × ℕ) ⊕ ((ℕ × Sent Atom) ⊕ Fin 5) → List ℚ
  | .inl f => Fraction.val f :: st
  | .inr (.inl q) => p (min q.1 n) q.2 :: st
  | .inr (.inr i) => if i=4 then (max 1 (st.headD 0))⁻¹ :: st.tail
      else combine i (st.tail.headD 0) (st.headD 0) :: st.tail.tail

/-- An expression leaves one result on the stack and preserves all earlier operands. -/
def Produces (e : PriceExpr Atom) (n : ℕ) (p : ℕ → Sent Atom → ℚ) (v : ℚ) : Prop :=
  ∀ st, e.foldl (step n p) st = v :: st

theorem Produces.value_eq {e : PriceExpr Atom} {n p v} (he : Produces e n p v) :
    e.value n p = v := congrArg (fun st : List ℚ => st.headD 0) (he [])

theorem produces_literal (v : ℚ) (n : ℕ) (p : ℕ → Sent Atom → ℚ) :
    Produces (literal v) n p v := by intro st; simp [literal, step]

theorem produces_binary {e f : PriceExpr Atom} {n p x y} (he : Produces e n p y)
    (hf : Produces f n p x) (i : Fin 5) : Produces (binary i e f) n p (combine i y x) := by
  intro st
  rw [binary, List.foldl_append, List.foldl_append, he, hf]
  by_cases hi : i=4 <;> simp [hi, step, combine]

theorem produces_reciprocal {e : PriceExpr Atom} {n p x} (he : Produces e n p x) :
    Produces (reciprocal e) n p (max 1 x)⁻¹ := by
  intro st
  rw [reciprocal, List.foldl_append, he]
  rfl

/-- Normalization preserves the original price-dependent value for arbitrary input programs. -/
theorem produces_normalize (e : PriceExpr Atom) (n : ℕ) (p : ℕ → Sent Atom → ℚ) :
    Produces e.normalize n p (e.value n p) := by
  let S := {a : PriceExpr Atom × ℚ // Produces a.1 n p a.2}
  let z : S := ⟨(literal 0,0), produces_literal 0 n p⟩
  let l (f : Fraction) : S := ⟨([.inl f],f.val),fun _ => rfl⟩
  let q (j : ℕ × Sent Atom) : S := ⟨([.inr (.inl j)],p (min j.1 n) j.2),fun _ => rfl⟩
  let u (a : S) : S := ⟨(reciprocal a.val.1,(max 1 a.val.2)⁻¹), produces_reciprocal a.property⟩
  let b (i : Fin 5) (a c : S) : S :=
    ⟨(binary i a.val.1 c.val.1,combine i a.val.2 c.val.2),produces_binary a.property c.property i⟩
  let a := run z l q u b e
  have hc : a.val.1 = e.normalize :=
    map_run (fun f : S => f.val.1) z l q u b reciprocal binary (fun _ => rfl) (fun _ _ _ => rfl) e
  have hv : a.val.2 = e.value n p :=
    map_run (fun f : S => f.val.2) z l q u b (fun x => (max 1 x)⁻¹) combine
      (fun _ => rfl) (fun _ _ _ => rfl) e
  exact hc ▸ hv ▸ a.property

theorem produces_minimum {e f : PriceExpr Atom} {n p x y} (he : Produces e n p x)
    (hf : Produces f n p y) : Produces (minimum e f) n p (min x y) := by
  let h := produces_literal 0 n p
  have H := produces_binary h (produces_binary (produces_binary h he 1) (produces_binary h hf 1) 3) 1
  simpa [combine, minimum, max_neg_neg] using H

end PriceExpr

variable {Atom : Type} [Primcodable Atom] [DecidableEq Atom]

/-- All traded securities through date `j`. Their truth values determine the liquidation
value of the entire history, including positions on previously inactive securities. -/
def heldThrough (T : ℕ → Trade Atom) (j : ℕ) : List (Sent Atom) :=
  (List.range (j+1)).flatMap fun i => (T i).map Prod.fst

def wealthWorlds (D : ℕ → List (Sent Atom)) (T : ℕ → Trade Atom) (j : ℕ) : List (List Atom) :=
  PC D j (heldThrough T j)

private def valueAt (h : PriceHistory Atom) (j : ℕ) (e : PriceExpr Atom) : ℚ := e.value j (pastPrice h)

private def worldTruth (v : List Atom) (s : Sent Atom) := s.eval (fun a => decide (a ∈ v))

private def liquidation (h : PriceHistory Atom) (v : List Atom) (j : ℕ) (τ : Trade Atom) : ℚ :=
  (τ.map fun t => valueAt h j t.2 * ((worldTruth v t.1).toNat - pastPrice h j t.1)).sum

private def rawWealth (k : ℕ) (h : PriceHistory Atom) (v : List Atom) (j : ℕ) : ℚ :=
  ((List.range (j+1)).map fun i => liquidation h v i (primTrader k i)).sum

/-- The raw trader's historical liquidation values used to size an entering account. -/
def entryWealths (D : ℕ → List (Sent Atom)) (h : PriceHistory Atom) (k m : ℕ) : List ℚ :=
  (List.range (m+1)).flatMap fun j => (wealthWorlds D (primTrader k) j).map fun v =>
    rawWealth k h v j

/-- Raw wealth since the close of the entry day, at fixed position size `c`. -/
def accountWealth (h : PriceHistory Atom) (k m : ℕ) (c : ℚ) (j : ℕ) (v : List Atom) : ℚ :=
  if m < j then c * (rawWealth k h v j - rawWealth k h v m) else 0

/-- Expression for the change in liquidation value at today's candidate prices. -/
def profitExpr (v : List Atom) (n : ℕ) (τ : Trade Atom) : PriceExpr Atom :=
  τ.foldr (fun t acc => PriceExpr.binary 0 (PriceExpr.binary 2 t.2.normalize
    (PriceExpr.binary 1 (PriceExpr.literal (((worldTruth v t.1).toNat):ℚ))
      (PriceExpr.observe n t.1))) acc) (PriceExpr.literal 0)

def exhausted (D : ℕ → List (Sent Atom)) (h : PriceHistory Atom) (k m : ℕ) (c : ℚ) : Bool :=
  (List.range h.length).any fun j => (wealthWorlds D (primTrader k) j).any fun v =>
    decide (accountWealth h k m c j v ≤ -1)

/-- One account in the daily order. Closed accounts submit the empty portfolio. For an
open account the scale for world `w` is `1 / max 1 (-change / openingCapital)`. -/
def accountOrder (D : ℕ → List (Sent Atom)) (h : PriceHistory Atom) (k m : ℕ) : Trade Atom :=
  let T := primTrader (Atom := Atom) k
  let c := accountScale m (entryWealths D h k m)
  afterDay m (fun n => if !exhausted D h k m c then
    let τ := T n
    let reserve := fun v : List Atom => 1 + accountWealth h k m c (h.length-1) v
    let b := (wealthWorlds D T h.length).foldr (fun v acc =>
      PriceExpr.minimum (PriceExpr.reciprocal (PriceExpr.binary 2 (PriceExpr.literal (-c / reserve v))
        (profitExpr v h.length τ))) acc) (PriceExpr.literal 1)
    τ.map fun t => (t.1, PriceExpr.binary 2 (PriceExpr.literal (accountWeight k m * c))
      (PriceExpr.binary 2 b t.2.normalize))
  else []) h.length

/-- The finite joint order for today contains all accounts admitted before today. -/
def tradingFirm (D : ℕ → List (Sent Atom)) (h : PriceHistory Atom) : Trade Atom :=
  (List.range h.length).flatMap fun m => (List.range (m+1)).flatMap fun k => accountOrder D h k m

def dailyBook (D : ℕ → List (Sent Atom)) (h : PriceHistory Atom) : OrderBook Atom :=
  let τ := tradingFirm D h
  let active := tradeScope τ
  ((dayScope D h.length active).dedup, PC D h.length active, h, τ)

/-- Tables for all completed days, in chronological order. -/
def priceHistory (D : ℕ → List (Sent Atom)) : ℕ → PriceHistory Atom :=
  Nat.rec [] fun _ h => h ++ [(dailyBook D h).quotes]

/-- The market price on date `n` is determined by clearing the funded aggregate order
against that day's finite set of consistent worlds. -/
def logicalInductor (D : ℕ → List (Sent Atom)) (n : ℕ) (s : Sent Atom) : ℚ :=
  tablePrice ((dailyBook D (priceHistory D n)).quotes) s

@[simp] theorem length_priceHistory (D : ℕ → List (Sent Atom)) (n : ℕ) :
    (priceHistory D n).length = n := by
  induction n <;> simp_all [priceHistory]

theorem logicalInductor_mem_Icc (D : ℕ → List (Sent Atom)) (n : ℕ) (s : Sent Atom) :
    logicalInductor D n s ∈ Set.Icc (0:ℚ) 1 := by
  let b := dailyBook D (priceHistory D n)
  suffices hh : ∀ l : List (Sent Atom), tablePrice
      (l.map fun a => (a, OrderBook.mark b (fun i => (gridPrice b.clear i).val) a)) s ∈
        Set.Icc (0:ℚ) 1 from hh b.1
  intro l
  induction l with
  | nil => simp [tablePrice]
  | cons a l ih =>
    by_cases h : a=s
    · subst a
      simp only [List.map_cons, tablePrice, List.foldr_cons, ↓reduceIte]
      dsimp [OrderBook.mark]
      split
      · exact gridPrice_mem_Icc _ _
      · simp
    · simpa [tablePrice,h] using ih

private theorem computable_subRat : Computable₂ (fun x y : ℚ => x-y) :=
  (Fraction.computable_add.comp Computable.fst (Fraction.computable_neg.comp Computable.snd)).of_eq
    fun _ => (sub_eq_add_neg ..).symm

private theorem computable_divRat : Computable₂ (fun x y : ℚ => x/y) :=
  (Fraction.computable_mul.comp Computable.fst (Fraction.computable_inv.comp Computable.snd)).of_eq
    fun _ => (div_eq_mul_inv ..).symm

private theorem computable_maxRat : Computable₂ (max : ℚ → ℚ → ℚ) :=
  (Primrec.ite (Fraction.primrec_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to_comp.of_eq
    fun x => by simp [max_def]

private theorem computable_absRat : Computable (fun x : ℚ => |x|) :=
  (computable_maxRat.comp Computable.id Fraction.computable_neg).of_eq fun _ => rfl

private theorem computable_weight : Computable₂ accountWeight := by
  have he : Computable fun n : ℕ => (2:ℚ)⁻¹^(n+1) := by
    have hn : Computable fun n : ℕ => ((2^(n+1) : ℕ) : ℚ) := by
      computable_tac [Fraction.computable_natCast]
    exact (Fraction.computable_inv.comp hn).of_eq fun _ => by simp
  unfold accountWeight
  computable_tac [Fraction.computable_mul]

private theorem computable_scale : Computable₂ accountScale := by
  unfold accountScale entryCapital
  computable_tac [computable_absRat, computable_maxRat, Fraction.computable_add, Fraction.computable_mul,
    Fraction.computable_inv, Fraction.computable_natCast]

private theorem primrec_member {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ fun (v : List α) (a : α) => decide (a ∈ v) :=
  (show PrimrecRel fun (v : List α) a => a ∈ v from Primrec.eq.exists_mem_list.of_eq (by simp)).decide

private theorem primrec_truth : Primrec₂ (worldTruth (Atom := Atom)) :=
  Sent.primrec_eval Primrec.snd (primrec_member.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

private theorem computable_tablePrice : Computable₂ (tablePrice (Atom := Atom)) := by
  unfold tablePrice
  computable_tac

private theorem computable_pastPrice : Computable fun t : PriceHistory Atom × ℕ × Sent Atom =>
    pastPrice t.1 t.2.1 t.2.2 := by
  unfold pastPrice
  computable_tac [computable_tablePrice]

private theorem computable_valueAt : Computable fun t : PriceHistory Atom × ℕ × PriceExpr Atom =>
    valueAt t.1 t.2.1 t.2.2 := by
  refine PriceExpr.computable_value (e := fun t : PriceHistory Atom × ℕ × PriceExpr Atom => t.2.2)
    (by computable_tac) (n := fun t => t.2.1) (by computable_tac) (p := fun t => pastPrice t.1) ?_
  unfold pastPrice
  computable_tac [computable_tablePrice]

private theorem computable_tradeValueAt : Computable fun t : PriceHistory Atom × List Atom × ℕ × Trade Atom =>
    liquidation t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  unfold liquidation
  simp only [List.sum_eq_foldr]
  computable_tac [computable_valueAt, primrec_truth.to_comp, computable_pastPrice, Fraction.computable_natCast,
    Fraction.computable_add, Fraction.computable_mul, computable_subRat]

private theorem computable_wealthAt : Computable fun t : ℕ × PriceHistory Atom × List Atom × ℕ =>
    rawWealth t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  unfold rawWealth
  simp only [List.sum_eq_foldr]
  computable_tac [Fraction.computable_add, computable_tradeValueAt, computable_primTrader]

omit [DecidableEq Atom] in
private theorem computable_heldThrough : Computable₂ fun k j => heldThrough (primTrader (Atom := Atom) k) j := by
  unfold heldThrough
  computable_tac [computable_primTrader]

private theorem computable_worlds {D : ℕ → List (Sent Atom)} (hD : Primrec D) :
    Computable₂ fun k j => wealthWorlds D (primTrader k) j := by
  unfold wealthWorlds
  computable_tac [(primrec_PC hD).to_comp, computable_heldThrough]

private theorem computable_entryWealths {D : ℕ → List (Sent Atom)} (hD : Primrec D) :
    Computable fun t : PriceHistory Atom × ℕ × ℕ => entryWealths D t.1 t.2.1 t.2.2 := by
  unfold entryWealths
  computable_tac [computable_worlds hD, computable_wealthAt]

private theorem computable_exhausted {D : ℕ → List (Sent Atom)} (hD : Primrec D) :
    Computable fun t : PriceHistory Atom × ℕ × ℕ × ℚ =>
      exhausted D t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  unfold exhausted accountWealth
  computable_tac [Fraction.primrec_le.decide.to_comp, computable_wealthAt, computable_subRat,
    Fraction.computable_mul, computable_worlds hD]

omit [DecidableEq Atom] in
private theorem computable_normalize : Computable (PriceExpr.normalize (Atom := Atom)) := by
  unfold PriceExpr.normalize PriceExpr.run PriceExpr.binary PriceExpr.reciprocal
  computable_tac

private theorem computable_profitExpr : Computable fun t : List Atom × ℕ × Trade Atom =>
    profitExpr t.1 t.2.1 t.2.2 := by
  unfold profitExpr PriceExpr.binary PriceExpr.literal PriceExpr.observe
  computable_tac [Fraction.primrec_ofRat.to_comp, Fraction.computable_natCast,
    primrec_truth.to_comp, computable_normalize]

private theorem computable_accountOrder {D : ℕ → List (Sent Atom)} (hD : Primrec D) :
    Computable fun t : PriceHistory Atom × ℕ × ℕ => accountOrder D t.1 t.2.1 t.2.2 := by
  unfold accountOrder accountWealth afterDay PriceExpr.minimum PriceExpr.binary PriceExpr.reciprocal PriceExpr.literal
  computable_tac [computable_primTrader, computable_worlds hD, computable_wealthAt, computable_subRat,
    computable_exhausted hD, computable_scale, computable_entryWealths hD, computable_weight,
    Fraction.computable_add, Fraction.computable_mul, computable_divRat, Fraction.computable_neg,
    computable_profitExpr, Fraction.primrec_ofRat.to_comp, computable_normalize]

private theorem computable_dailyBook {D : ℕ → List (Sent Atom)} (hD : Primrec D) :
    Computable (dailyBook D) := by
  have hf : Computable (tradingFirm D) := by
    unfold tradingFirm
    computable_tac [computable_accountOrder hD]
  have hscope : Primrec (tradeScope (Atom := Atom)) := by unfold tradeScope; primrec_tac
  unfold dailyBook dayScope
  computable_tac [hscope.to_comp, (primrec_cumThms hD).to_comp, primrec_dedup.to_comp, (primrec_PC hD).to_comp]

/-- Uniform computability in the trading day and the quoted sentence. The input deductive
process is given by its primitive recursiveness proof. -/
theorem computable_logicalInductor {D : ℕ → List (Sent Atom)} (hD : Primrec D) :
    Computable₂ (logicalInductor D) := by
  have hstep := OrderBook.computable_quotes.comp (computable_dailyBook hD)
  have hhist : Computable (priceHistory D) := by
    unfold priceHistory
    apply Computable.nat_rec (f := id) (g := fun _ => []) (h := fun _ t => t.2 ++ [(dailyBook D t.2).quotes])
      Computable.id (Computable.const [])
    computable_tac [OrderBook.computable_quotes, computable_dailyBook hD]
  unfold logicalInductor
  computable_tac [computable_tablePrice, OrderBook.computable_quotes, computable_dailyBook hD]

theorem pastPrice_priceHistory (D : ℕ → List (Sent Atom)) {j n : ℕ} (hj : j < n) (s : Sent Atom) :
    pastPrice (priceHistory D n) j s = logicalInductor D j s := by
  induction n with
  | zero => omega
  | succ n ih =>
    change pastPrice (priceHistory D n ++ [(dailyBook D (priceHistory D n)).quotes]) j s = _
    by_cases h : j < n
    · simpa only [pastPrice, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show j < (priceHistory D n).length by simpa using h)] using ih h
    · have he : j = n := by omega
      subst j
      simp [pastPrice, List.getD_eq_getElem?_getD,
        logicalInductor]

omit [Primcodable Atom] [DecidableEq Atom] in
private theorem value_congr {p q : ℕ → Sent Atom → ℚ} {n : ℕ}
    (hp : ∀ j ≤ n, ∀ s, p j s = q j s) (e : PriceExpr Atom) : e.value n p = e.value n q := by
  unfold PriceExpr.value
  rw [show (fun j : ℕ × Sent Atom => p (min j.1 n) j.2) = (fun j => q (min j.1 n) j.2)
    from funext fun j => hp _ (min_le_right ..) _]

omit [Primcodable Atom] [DecidableEq Atom] in
private theorem tradeValue_congr {p q : ℕ → Sent Atom → ℚ} {w v : Atom → Bool} {n : ℕ}
    (τ : Trade Atom) (hp : ∀ j ≤ n, ∀ s, p j s = q j s)
    (hw : ∀ t ∈ τ, t.1.eval w = t.1.eval v) :
    tradeValue w n p τ = tradeValue v n q τ := by
  unfold tradeValue
  congr 1
  apply List.map_congr_left
  rintro ⟨s,e⟩ ht
  simp only [value_congr hp, hp n le_rfl, hw (s,e) ht]

omit [DecidableEq Atom] in
private theorem held_mem_scope (D : ℕ → List (Sent Atom)) (n : ℕ) (τ : Trade Atom)
    {t : Sent Atom × PriceExpr Atom} (ht : t ∈ τ) : t.1 ∈ dayScope D n (tradeScope τ) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,List.mem_cons_self⟩)

/-- The actual recursive price process clears the firm's daily order in every consistent world. -/
theorem logicalInductor_clears (D : ℕ → List (Sent Atom)) (n : ℕ) {w : Atom → Bool}
    (hw : IsWorld D n w) :
    tradeValue w n (logicalInductor D) (tradingFirm D (priceHistory D n)) ≤ (2:ℚ)⁻¹^(n+1) := by
  let h := priceHistory D n
  let b := dailyBook D h
  have hn : h.length = n := length_priceHistory D n
  obtain ⟨v,hv,he⟩ := exists_mem_PC hw (tradeScope (tradingFirm D h))
  have hv' : v ∈ b.2.1 := by
    change v ∈ PC D h.length _
    rwa [hn]
  have hs : ∀ t ∈ b.2.2.2, t.1 ∈ b.1 := fun t ht =>
    List.mem_dedup.mpr (held_mem_scope D h.length (tradingFirm D h) ht)
  have hc := OrderBook.clears_orders b v hv' hs
  change tradeValue _ h.length _ (tradingFirm D h) ≤ (2:ℚ)⁻¹^(h.length+1) at hc
  rw [hn] at hc
  refine (tradeValue_congr _ (q := OrderBook.price b (fun i => (gridPrice b.clear i).val))
    (v := fun a => decide (a ∈ v)) ?_ ?_).le.trans hc
  · intro j hj s
    by_cases heq : j=n
    · subst j
      simp only [OrderBook.price, show b.2.2.1.length = n from hn, ↓reduceIte]
      exact OrderBook.tablePrice_quotes b s
    · simp only [OrderBook.price, show b.2.2.1.length = n from hn, heq, ↓reduceIte, Rat.cast_id]
      exact (pastPrice_priceHistory D (lt_of_le_of_ne hj heq) s).symm
  · intro t ht
    exact (he _ (held_mem_scope D n _ ht)).symm

theorem sum_range_eq (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [List.range_succ, sum_range_succ]

/-- The world's cumulative liquidation value for the whole firm is at most one. -/
theorem logicalInductor_firm_wealth_le (D : ℕ → List (Sent Atom)) (n : ℕ) {w : Atom → Bool}
    (hw : IsWorld D n w) :
    wealth w (logicalInductor D) (fun j => tradingFirm D (priceHistory D j)) n ≤ 1 := by
  rw [wealth, sum_range_eq]
  refine (sum_le_sum fun i hi => logicalInductor_clears D i (hw.anti (Nat.le_of_lt_succ (mem_range.mp hi)) )).trans ?_
  rw [sum_half]
  exact sub_le_self _ (by positivity)

omit [Primcodable Atom] [DecidableEq Atom] in
private theorem tradeValue_world {p : ℕ → Sent Atom → ℚ} {w v : Atom → Bool} {i : ℕ}
    (τ : Trade Atom) (hw : ∀ t ∈ τ, t.1.eval w = t.1.eval v) :
    tradeValue w i p τ = tradeValue v i p τ := tradeValue_congr τ (fun _ _ _ => rfl) hw

private theorem wealth_cover {D : ℕ → List (Sent Atom)} (T : ℕ → Trade Atom) {n : ℕ}
    {w : Atom → Bool} (hw : IsWorld D n w) :
    ∃ v ∈ wealthWorlds D T n, ∀ j ≤ n, ∀ p : ℕ → Sent Atom → ℚ,
      wealth (fun a => decide (a ∈ v)) p T j = wealth w p T j ∧
      tradeValue (fun a => decide (a ∈ v)) j p (T j) = tradeValue w j p (T j) := by
  obtain ⟨v,hv,he⟩ := exists_mem_PC hw (heldThrough T n)
  have ht {i : ℕ} (hi : i ≤ n) (p : ℕ → Sent Atom → ℚ) :
      tradeValue (fun a => decide (a ∈ v)) i p (T i) = tradeValue w i p (T i) := by
    apply tradeValue_world
    intro t ht
    exact he _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨t,ht,rfl⟩⟩))
  refine ⟨v,hv,fun j hj p => ⟨?_,ht hj p⟩⟩
  unfold wealth
  congr 1
  apply List.map_congr_left
  intro i hi
  exact ht ((Nat.le_of_lt_succ (List.mem_range.mp hi)).trans hj) p

private theorem rawWealth_history {D : ℕ → List (Sent Atom)} {n j : ℕ} (hj : j < n)
    (k : ℕ) (v : List Atom) :
    rawWealth k (priceHistory D n) v j = wealth (fun a => decide (a ∈ v))
      (logicalInductor D) (primTrader k) j := by
  unfold rawWealth wealth
  congr 1
  apply List.map_congr_left
  intro i hi
  apply tradeValue_congr (primTrader k i) _ (fun _ _ => rfl)
  intro l hl s
  apply pastPrice_priceHistory
  exact lt_of_le_of_lt (hl.trans (Nat.le_of_lt_succ (List.mem_range.mp hi))) hj

private theorem entryWealths_stable (D : ℕ → List (Sent Atom)) {m n : ℕ} (hm : m < n) (k : ℕ) :
    entryWealths D (priceHistory D n) k m = entryWealths D (priceHistory D (m+1)) k m := by
  unfold entryWealths
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j hj
  have h := Nat.le_of_lt_succ (List.mem_range.mp hj)
  apply List.map_congr_left
  intro v _
  rw [rawWealth_history (lt_of_le_of_lt h hm),rawWealth_history (Nat.lt_succ_of_le h)]

private theorem entry_mem {D : ℕ → List (Sent Atom)} {m j : ℕ} (hj : j ≤ m) (k : ℕ)
    {w : Atom → Bool} (hw : IsWorld D j w) :
    wealth w (logicalInductor D) (primTrader k) j ∈ entryWealths D (priceHistory D (m+1)) k m := by
  obtain ⟨v,hv,he⟩ := wealth_cover (primTrader k) hw
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨v,hv,?_⟩⟩
  exact (rawWealth_history (Nat.lt_succ_of_le hj) k v).trans (he j le_rfl _).1

private def initialScale (D : ℕ → List (Sent Atom)) (k m : ℕ) : ℚ :=
  accountScale m (entryWealths D (priceHistory D (m+1)) k m)

private def rawAccount (D : ℕ → List (Sent Atom)) (k m j : ℕ) (w : Atom → Bool) : ℚ :=
  if m < j then initialScale D k m *
    (wealth w (logicalInductor D) (primTrader k) j - wealth w (logicalInductor D) (primTrader k) m)
  else 0

private def safeBefore (D : ℕ → List (Sent Atom)) (k m n : ℕ) : Prop :=
  ∀ j < n, ∀ w, IsWorld D j w → -1 < rawAccount D k m j w

private theorem accountWealth_history (D : ℕ → List (Sent Atom)) (k m : ℕ) {n j : ℕ}
    (hj : j < n) (v : List Atom) :
    accountWealth (priceHistory D n) k m (initialScale D k m) j v =
      rawAccount D k m j (fun a => decide (a ∈ v)) := by
  by_cases h : m < j
  · simp only [accountWealth, rawAccount,h,↓reduceIte,rawWealth_history hj,rawWealth_history (h.trans hj)]
  · simp only [accountWealth,rawAccount,h,↓reduceIte]

private theorem exhausted_iff (D : ℕ → List (Sent Atom)) (k m n : ℕ) :
    exhausted D (priceHistory D n) k m (initialScale D k m) = false ↔ safeBefore D k m n := by
  simp only [exhausted, List.any_eq_false, List.any_eq_true, List.mem_range, length_priceHistory,
    decide_eq_true_eq, not_exists, not_and, not_le, safeBefore]
  constructor
  · intro hf j hj w hw
    obtain ⟨v,hv,he⟩ := wealth_cover (primTrader k) hw
    have hn := hf j hj v hv
    rw [accountWealth_history _ _ _ hj] at hn
    by_cases hm : m < j
    · simpa only [rawAccount, hm, ↓reduceIte, (he j le_rfl _).1, (he m hm.le _).1] using hn
    · simp [rawAccount,hm]
  · intro hw j hj v hv
    rw [accountWealth_history _ _ _ hj]
    exact hw j hj _ (mem_PC_world hv)

omit [Primcodable Atom] [DecidableEq Atom] in
private theorem wealth_succ (w : Atom → Bool) (p : ℕ → Sent Atom → ℚ) (T : ℕ → Trade Atom) (j : ℕ) :
    wealth w p T (j+1) = wealth w p T j + tradeValue w (j+1) p (T (j+1)) := by
  simp only [wealth, List.range_succ (n := j+1), List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

private theorem rawAccount_step (D : ℕ → List (Sent Atom)) (k : ℕ) {m n : ℕ} (hm : m < n)
    (w : Atom → Bool) :
    rawAccount D k m n w = rawAccount D k m (n-1) w +
      initialScale D k m * tradeValue w n (logicalInductor D) (primTrader k n) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one,rawAccount,hm,↓reduceIte,wealth_succ]
  by_cases hj : m < j
  · simp only [hj,↓reduceIte]; ring
  · have h : m=j := by omega
    subst m
    simp

omit [Primcodable Atom] in
theorem produces_profit (v : List Atom) (n : ℕ) (p : ℕ → Sent Atom → ℚ) (τ : Trade Atom) :
    (profitExpr v n τ).Produces n p (tradeValue (fun a => decide (a ∈ v)) n p τ) := by
  induction τ with
  | nil => exact PriceExpr.produces_literal 0 n p
  | cons t l ih =>
    have ho : (PriceExpr.observe n t.1).Produces n p (p n t.1) := by
      intro st
      simp [PriceExpr.observe,PriceExpr.step]
    have H := PriceExpr.produces_binary (PriceExpr.produces_binary (PriceExpr.produces_normalize t.2 n p)
      (PriceExpr.produces_binary (PriceExpr.produces_literal ((worldTruth v t.1).toNat : ℚ) n p) ho 1) 2) ih 0
    simpa [profitExpr,PriceExpr.combine,tradeValue,worldTruth] using H

private theorem reciprocal_loss_eq {c u v : ℚ} (hu : 0 < u) :
    (max 1 ((-c / u) * v))⁻¹ = budgetFraction u (c*v) := by
  by_cases h : -(c*v) ≤ u
  · rw [budgetFraction, max_eq_left h, div_self hu.ne',max_eq_left, inv_one]
    rw [div_mul_eq_mul_div, div_le_iff₀ hu]
    linarith
  · have hv : 1 ≤ -c/u*v := by rw [div_mul_eq_mul_div,le_div_iff₀ hu]; linarith
    rw [budgetFraction,max_eq_right (le_of_not_ge h),max_eq_right hv,div_mul_eq_mul_div,inv_div]
    ring_nf

private def outcomes (D : ℕ → List (Sent Atom)) (k m n : ℕ) : List (ℚ × ℚ) :=
  (wealthWorlds D (primTrader k) n).map fun v =>
    let w := fun a => decide (a ∈ v)
    (1 + rawAccount D k m (n-1) w, initialScale D k m * tradeValue w n (logicalInductor D) (primTrader k n))

private noncomputable def fraction (D : ℕ → List (Sent Atom)) (k m n : ℕ) : ℚ := by
  classical exact if m < n ∧ safeBefore D k m n then budgeter (outcomes D k m n) else 0

private def gain (D : ℕ → List (Sent Atom)) (k m n : ℕ) (w : Atom → Bool) : ℚ :=
  initialScale D k m * tradeValue w n (logicalInductor D) (primTrader k n)

private noncomputable def realized (D : ℕ → List (Sent Atom)) (k m n : ℕ) (w : Atom → Bool) : ℚ :=
  ∑ i ∈ range (n+1), fraction D k m i * gain D k m i w

private theorem outcome_mem (D : ℕ → List (Sent Atom)) (k : ℕ) {m n : ℕ} (hm : m < n)
    {w : Atom → Bool} (hw : IsWorld D n w) :
    (1 + rawAccount D k m (n-1) w, gain D k m n w) ∈ outcomes D k m n := by
  obtain ⟨v,hv,he⟩ := wealth_cover (primTrader k) hw
  refine List.mem_map.mpr ⟨v,hv,?_⟩
  dsimp only
  simp only [rawAccount,gain,(he (n-1) (Nat.sub_le ..) _).1,(he m hm.le _).1,(he n le_rfl _).2]

private theorem opening_positive (D : ℕ → List (Sent Atom)) (k : ℕ) {m n : ℕ} (hm : m < n)
    (hs : safeBefore D k m n) : ∀ t ∈ outcomes D k m n, 0 < t.1 := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  dsimp only
  have hw := (mem_PC_world hv).anti (Nat.sub_le n 1)
  linarith [hs (n-1) (by omega) _ hw]

private theorem fraction_passes (D : ℕ → List (Sent Atom)) (k : ℕ) {m n : ℕ} (hm : m < n)
    (hs : safeBefore D k m (n+1)) : fraction D k m n = 1 := by
  have hs' : safeBefore D k m n := fun j hj => hs j (by omega)
  rw [fraction,ite_eq_left ⟨hm,hs'⟩]
  apply budgeter_eq_one
  intro t ht
  refine ⟨opening_positive D k hm hs' t ht,?_⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  dsimp only
  have h := hs n (by omega) _ (mem_PC_world hv)
  rw [rawAccount_step D k hm] at h
  linarith

private theorem realized_before_entry (D : ℕ → List (Sent Atom)) (k : ℕ) {m n : ℕ}
    (hm : n ≤ m) (w : Atom → Bool) : realized D k m n w = 0 := by
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp hj
  simp [fraction,show ¬m<j by omega]

private theorem realized_step (D : ℕ → List (Sent Atom)) (k m n : ℕ) (w : Atom → Bool) :
    realized D k m (n+1) w = realized D k m n w + fraction D k m (n+1) * gain D k m (n+1) w :=
  sum_range_succ ..

private theorem realized_eq_raw (D : ℕ → List (Sent Atom)) (k m n : ℕ)
    (hs : safeBefore D k m (n+1)) (w : Atom → Bool) : realized D k m n w = rawAccount D k m n w := by
  induction n with
  | zero => rw [realized_before_entry _ _ (Nat.zero_le _)]; simp [rawAccount]
  | succ n ih =>
    by_cases hm : m < n+1
    · rw [realized_step, ih (fun j hj => hs j (by omega)),fraction_passes D k hm hs,
        one_mul,rawAccount_step D k hm]
      rfl
    · rw [realized_before_entry _ _ (by omega)]; simp [rawAccount,hm]

private theorem realized_solvent (D : ℕ → List (Sent Atom)) (k m n : ℕ) {w : Atom → Bool}
    (hw : IsWorld D n w) : -1 ≤ realized D k m n w := by
  induction n with
  | zero => rw [realized_before_entry _ _ (Nat.zero_le _)]; norm_num
  | succ n ih =>
    by_cases h : m < n+1 ∧ safeBefore D k m (n+1)
    · rw [realized_step, realized_eq_raw D k m n h.2, fraction, ite_eq_left h]
      have hb := budgeter_solvent (opening_positive D k h.1 h.2) (outcome_mem D k h.1 hw)
      simp only [Nat.add_sub_cancel] at hb
      linarith
    · simpa only [realized_step,fraction,ite_eq_right h,zero_mul,add_zero] using ih (hw.anti (by omega))

omit [Primcodable Atom] in
theorem produces_budget (vs : List (List Atom)) (n : ℕ) (p : ℕ → Sent Atom → ℚ)
    (τ : Trade Atom) (c : ℚ) (u : List Atom → ℚ) (hu : ∀ v ∈ vs, 0 < u v) :
    PriceExpr.Produces (vs.foldr (fun v acc => PriceExpr.minimum
      (PriceExpr.reciprocal (PriceExpr.binary 2 (PriceExpr.literal (-c/u v)) (profitExpr v n τ))) acc)
      (PriceExpr.literal 1)) n p (budgeter (vs.map fun v =>
        (u v,c*tradeValue (fun a => decide (a ∈ v)) n p τ))) := by
  induction vs with
  | nil => exact PriceExpr.produces_literal 1 n p
  | cons v vs ih =>
    simp only [List.foldr_cons,List.map_cons,budgeter_cons]
    apply PriceExpr.produces_minimum _ (ih (fun w hw => hu w (List.mem_cons_of_mem _ hw)))
    rw [← reciprocal_loss_eq (hu v List.mem_cons_self)]
    apply PriceExpr.produces_reciprocal
    exact PriceExpr.produces_binary (PriceExpr.produces_literal _ n p) (produces_profit v n p τ) 2

omit [Primcodable Atom] [DecidableEq Atom] in
theorem value_scaled_order (p : ℕ → Sent Atom → ℚ) (n : ℕ) (w : Atom → Bool)
    (τ : Trade Atom) (c b : ℚ) (f : PriceExpr Atom) (hf : f.Produces n p b) :
    tradeValue w n p (τ.map fun t => (t.1,PriceExpr.binary 2 (PriceExpr.literal c)
      (PriceExpr.binary 2 f t.2.normalize))) = c * b * tradeValue w n p τ := by
  induction τ with
  | nil => simp [tradeValue]
  | cons t l ih =>
    have he := (PriceExpr.produces_binary (PriceExpr.produces_literal c n p)
      (PriceExpr.produces_binary hf (PriceExpr.produces_normalize t.2 n p) 2) 2).value_eq
    simp only [List.map_cons,tradeValue,List.sum_cons,List.map_map] at ih ⊢
    rw [mul_add, ← ih]
    rw [he]
    change c * (b * _) * _ + _ = _
    ring

private theorem accountOrder_value (D : ℕ → List (Sent Atom)) (k m n : ℕ) (w : Atom → Bool) :
    tradeValue w n (logicalInductor D) (accountOrder D (priceHistory D n) k m) =
      accountWeight k m * (fraction D k m n * gain D k m n w) := by
  let h := priceHistory D n
  let c := initialScale D k m
  let p := logicalInductor D
  let T := primTrader (Atom := Atom) k
  have hn : h.length = n := length_priceHistory D n
  by_cases hm : m < n
  · have hc : accountScale m (entryWealths D h k m) = c :=
      congrArg (accountScale m) (entryWealths_stable D hm k)
    by_cases hs : safeBefore D k m n
    · have hx : exhausted D h k m c = false := (exhausted_iff D k m n).mpr hs
      let vs := wealthWorlds D T n
      let u (v : List Atom) := 1 + accountWealth h k m c (n-1) v
      have hu (v : List Atom) : u v = 1 + rawAccount D k m (n-1) (fun a => decide (a ∈ v)) := by
        rw [show u v = 1 + accountWealth h k m c (n-1) v from rfl,accountWealth_history _ _ _ (by omega)]
      have hp (v : List Atom) (hv : v ∈ vs) : 0 < u v := by
        rw [hu]
        have hh := hs (n-1) (by omega) _ ((mem_PC_world hv).anti (Nat.sub_le n 1))
        linarith
      have hb := produces_budget vs n p (T n) c u hp
      have he : (vs.map fun v => (u v,c * tradeValue (fun a => decide (a ∈ v)) n p (T n))) =
          outcomes D k m n := by simp only [outcomes,hu,vs,T,c,p]
      rw [he] at hb
      change tradeValue w n p (accountOrder D h k m) = _
      unfold accountOrder afterDay
      simp only [hn,hc,hm,hx,Bool.not_false,↓reduceIte]
      rw [value_scaled_order _ _ _ _ _ _ _ hb, fraction,ite_eq_left ⟨hm,hs⟩]
      dsimp only [gain,p,c,T]
      ring
    · have hx : exhausted D h k m c = true := Bool.eq_true_of_not_eq_false
        (fun hh => hs ((exhausted_iff D k m n).mp hh))
      change tradeValue w n p (accountOrder D h k m) = _
      simp only [accountOrder,afterDay,hn,hc,hm,hx,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,tradeValue,List.map_nil,List.sum_nil,
        fraction,ite_eq_right (show ¬(m<n ∧ safeBefore D k m n) from fun hh => hs hh.2),zero_mul,mul_zero]
  · simp [accountOrder,afterDay,hm,fraction,tradeValue]

omit [Primcodable Atom] [DecidableEq Atom] in
theorem tradeValue_flatMap {α : Type} (w : Atom → Bool) (p : ℕ → Sent Atom → ℚ)
    (n : ℕ) (f : α → Trade Atom) (l : List α) :
    tradeValue w n p (l.flatMap f) = (l.map fun a => tradeValue w n p (f a)).sum := by
  induction l <;> simp_all [tradeValue]

private theorem firm_value (D : ℕ → List (Sent Atom)) {n N : ℕ} (hn : n ≤ N) (w : Atom → Bool) :
    tradeValue w n (logicalInductor D) (tradingFirm D (priceHistory D n)) =
      ∑ m ∈ range N, ∑ k ∈ range (m+1), accountWeight k m * (fraction D k m n * gain D k m n w) := by
  simp only [tradingFirm,length_priceHistory,tradeValue_flatMap,sum_range_eq,accountOrder_value]
  apply sum_subset (range_mono hn)
  intro m _ hm
  have h : ¬m<n := fun ht => hm (mem_range.mpr ht)
  simp [fraction,h]

private theorem firm_wealth (D : ℕ → List (Sent Atom)) (n : ℕ) (w : Atom → Bool) :
    wealth w (logicalInductor D) (fun i => tradingFirm D (priceHistory D i)) n =
      ∑ m ∈ range n, ∑ k ∈ range (m+1), accountWeight k m * realized D k m n w := by
  rw [wealth,sum_range_eq]
  calc
    _ = ∑ i ∈ range (n+1), ∑ m ∈ range n, ∑ k ∈ range (m+1),
        accountWeight k m * (fraction D k m i * gain D k m i w) := by
      exact sum_congr rfl fun i hi => firm_value D (Nat.le_of_lt_succ (mem_range.mp hi)) w
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp only [realized,mul_sum]

private theorem single_account_bound (D : ℕ → List (Sent Atom)) {k m n : ℕ} (hk : k ≤ m)
    (hm : m < n) {w : Atom → Bool} (hw : IsWorld D n w) :
    accountWeight k m * realized D k m n w ≤ 2 := by
  let f (k m : ℕ) := accountWeight k m * (realized D k m n w + 1)
  have hn (a b : ℕ) : 0 ≤ f a b := mul_nonneg (by unfold accountWeight; positivity)
    (by linarith [realized_solvent D a b n hw])
  have hs : f k m ≤ ∑ b ∈ range n, ∑ a ∈ range (b+1), f a b :=
    (single_le_sum (f := fun a => f a m) (fun a _ => hn a _) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (single_le_sum (f := fun b => ∑ a ∈ range (b+1), f a b)
        (fun b _ => sum_nonneg fun a _ => hn a b) (mem_range.mpr hm))
  have hb := logicalInductor_firm_wealth_le D n hw
  rw [firm_wealth] at hb
  simp only [f,mul_add,mul_one,sum_add_distrib] at hs
  linarith [sum_accountWeight_le_one n,show 0 ≤ accountWeight k m by unfold accountWeight; positivity]

/-- Every primitive recursive trader with a uniform lower wealth bound has a uniform
upper wealth bound at the prices produced by the computable market. -/
theorem isLogicalInductor_logicalInductor (D : ℕ → List (Sent Atom)) :
    IsLogicalInductor D (logicalInductor D) := by
  refine ⟨logicalInductor_mem_Icc D,?_⟩
  intro T hT hP
  obtain ⟨k,rfl⟩ := exists_primTrader hT
  obtain ⟨b,hb⟩ := hP
  obtain ⟨d,hd⟩ := exists_nat_ge (-b)
  let m := max k d
  have hk : k ≤ m := le_max_left ..
  have hd' : (d : ℚ) ≤ m := by exact_mod_cast (le_max_right k d)
  let xs := entryWealths D (priceHistory D (m+1)) k m
  let c := initialScale D k m
  let a := accountWeight k m
  have hc : 0 < c := accountScale_pos m xs
  have ha : 0 < a := by dsimp [a,accountWeight]; positivity
  have hsafe (n : ℕ) : safeBefore D k m n := by
    intro j _ w hw
    by_cases hj : m < j
    · have hmem := entry_mem (m := m) le_rfl k (hw.anti hj.le)
      have hlow : -(m:ℚ) ≤ wealth w (logicalInductor D) (primTrader k) j := by linarith [hb j w hw]
      have h := normalized_capital_pos hmem hlow
      simp only [rawAccount,hj,↓reduceIte,initialScale]
      linarith
    · simp [rawAccount,hj]
  refine ⟨entryCapital xs + 2 / (a*c),?_⟩
  intro n w hw
  by_cases hm : m < n
  · have h := single_account_bound D hk hm hw
    rw [realized_eq_raw D k m n (hsafe _) w,rawAccount,ite_eq_left hm] at h
    have hO := (le_abs_self _).trans_lt (abs_lt_entryCapital (entry_mem (m := m) le_rfl k (hw.anti hm.le)))
    have h' : wealth w (logicalInductor D) (primTrader k) n - wealth w (logicalInductor D) (primTrader k) m
        ≤ 2/(a*c) := by
      apply (le_div_iff₀ (mul_pos ha hc)).mpr
      simpa only [a,c,mul_assoc,mul_comm,mul_left_comm] using h
    linarith
  · have hO := (le_abs_self _).trans_lt (abs_lt_entryCapital (entry_mem (m := m) (le_of_not_gt hm) k hw))
    have h' : 0 ≤ 2/(a*c) := by positivity
    linarith

end SOA.Agency.LogicalInduction
