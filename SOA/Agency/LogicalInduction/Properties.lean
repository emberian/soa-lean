import SOA.Agency.LogicalInduction.Inductor
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false

/-!
# Consequences of the logical induction criterion

The Dutch books used here are actual primitive recursive traders. Their gains on a date
are independent of the world whenever the relevant propositional identity is known.
-/

namespace SOA.Agency.LogicalInduction

open Finset Filter _root_.Topology Encodable Denumerable SOA.Solomonoff
open Nat.Partrec (Code)

variable {Atom : Type} [Primcodable Atom]
variable {D : ℕ → List (Sent Atom)} {p : ℕ → Sent Atom → ℚ}

omit [Primcodable Atom] in
private theorem wealth_eq_sum (w : Atom → Bool) (T : ℕ → Trade Atom) (n : ℕ) :
    wealth w p T n = ∑ j ∈ range (n+1), tradeValue w j p (T j) := by
  rw [wealth, ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext
  simp

/-- If a primitive recursive trader earns a predictable nonnegative amount at every
date in every world still possible at the terminal date, its daily gains tend to zero. -/
theorem tendsto_gain_zero (hcons : Consistent D) (hLI : IsLogicalInductor D p)
    {T : ℕ → Trade Atom} (hT : Primrec T) (g : ℕ → ℚ) (hg : ∀ n, 0 ≤ g n)
    (hgain : ∀ n w, IsWorld D n w → ∀ j ≤ n, tradeValue w j p (T j) = g j) :
    Tendsto (fun n => (g n : ℝ)) atTop (𝓝 0) := by
  have hwealth n w (hw : IsWorld D n w) :
      wealth w p T n = ∑ j ∈ range (n+1), g j := by
    rw [wealth_eq_sum]
    exact sum_congr rfl fun j hj => hgain _ _ hw _ (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨B,hB⟩ := hLI.2 T hT ⟨0, fun n w hw => (hwealth n w hw).symm ▸ sum_nonneg (fun j _ => hg j)⟩
  have bound (n : ℕ) : ∑ j ∈ range n, g j ≤ B := by
    obtain ⟨w,hw⟩ := hcons n
    have h := hB n w hw
    rw [hwealth n w hw, sum_range_succ] at h
    linarith [hg n]
  apply Summable.tendsto_atTop_zero
  exact summable_of_sum_range_le (fun n => by exact_mod_cast hg n)
    (c := (B:ℝ)) fun n => by exact_mod_cast bound n

private def buyOnce (s : Sent Atom) : Trade Atom := [(s,[.inl (1,0,0)])]

/-- Every sentence issued by the deductive process has limiting price one. -/
theorem tendsto_one_of_provable (hcons : Consistent D) (hLI : IsLogicalInductor D p)
    {φ : Sent Atom} (hprov : ∃ n, φ ∈ D n) : Tendsto (fun n => (p n φ : ℝ)) atTop (𝓝 1) := by
  obtain ⟨k,hk⟩ := hprov
  let T (n : ℕ) := if k ≤ n then buyOnce φ else []
  let g (n : ℕ) := if k ≤ n then 1-p n φ else 0
  have hT : Primrec T := by unfold T; primrec_tac
  have hpos (n) : 0 ≤ g n := by dsimp [g]; split <;> first | exact sub_nonneg.mpr (hLI.1 _ _).2 | rfl
  have hl := tendsto_gain_zero hcons hLI hT g hpos (by
    intro n w hw j hj
    by_cases h : k ≤ j
    · have hs := hw φ (mem_cumThms_iff.mpr ⟨k,h.trans hj,hk⟩)
      simp [T, g, h, buyOnce, tradeValue, PriceExpr.value, PriceExpr.run, hs]
    · simp [T, g, h, tradeValue])
  apply (show Tendsto (fun n => (1:ℝ) - g n) atTop (𝓝 1) by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hl).congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [g, hn]

private abbrev ref (n : ℕ) (s : Sent Atom) :
    (ℕ × ℕ × ℕ) ⊕ ((ℕ × Sent Atom) ⊕ Fin 5) := .inr (.inl (n,s))

private abbrev op (j : Fin 5) : (ℕ × ℕ × ℕ) ⊕ ((ℕ × Sent Atom) ⊕ Fin 5) := .inr (.inr j)

private theorem tendsto_of_sq_gain (hcons : Consistent D) (hLI : IsLogicalInductor D p)
    {T : ℕ → Trade Atom} (hT : Primrec T) (g : ℕ → ℚ)
    (H : ∀ j w, tradeValue w j p (T j) = g j ^ 2) :
    Tendsto (fun j => (g j : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_gain_zero hcons hLI hT (fun j => g j ^ 2) (fun _ => sq_nonneg _)
    (fun _ w _ j _ => H j w)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.continuousAt.tendsto.comp h)

/-- Limiting complementarity and inclusion-exclusion, witnessed by trades whose payoffs
are the squared discrepancies on each date. -/
theorem coherence_not_and_or (hcons : Consistent D) (hLI : IsLogicalInductor D p)
    (φ ψ : Sent Atom) :
    Tendsto (fun n => (p n φ : ℝ) + (p n (.not φ) : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (p n (.or φ ψ) : ℝ) + (p n (.and φ ψ) : ℝ) -
      (p n φ : ℝ) - (p n ψ : ℝ)) atTop (𝓝 0) := by
  constructor
  · let e (j : ℕ) : PriceExpr Atom := [.inl (1,0,0),ref j φ,op 1,ref j (.not φ),op 1]
    let T (j : ℕ) : Trade Atom := [(φ,e j),(.not φ,e j)]
    have hT : Primrec T := by unfold T e; primrec_tac
    have h := tendsto_of_sq_gain hcons hLI hT (fun j => 1-p j φ-p j (.not φ)) (by
      intro j w
      cases he : φ.eval w <;>
        norm_num [tradeValue, T, e, PriceExpr.value, PriceExpr.run, Sent.eval, he] <;> ring)
    have H : Tendsto (fun n => (1:ℝ) - (1-p n φ-p n (.not φ) : ℚ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
    exact H.congr fun n => by push_cast; ring
  · let e (j : ℕ) : PriceExpr Atom := [ref j (.or φ ψ),ref j (.and φ ψ),op 0,
      ref j φ,op 1,ref j ψ,op 1]
    let f (j : ℕ) : PriceExpr Atom := .inl (0,0,0) :: e j ++ [op 1]
    let T (j : ℕ) : Trade Atom := [(φ,e j),(ψ,e j),(.or φ ψ,f j),(.and φ ψ,f j)]
    have hT : Primrec T := by unfold T f e; primrec_tac
    have h := tendsto_of_sq_gain hcons hLI hT (fun j => p j (.or φ ψ) + p j (.and φ ψ) -
      p j φ-p j ψ) (by
      intro j w
      cases ha : φ.eval w <;> cases hb : ψ.eval w <;>
        norm_num [T, e, f, tradeValue, PriceExpr.value, PriceExpr.run, Sent.eval, ha, hb] <;> ring)
    simpa using h

/-- Atom `(c,x,y)` asserts that machine `c` returns `y` on input `x`. -/
abbrev EvalAtom := Code × ℕ × ℕ

instance : DecidableEq EvalAtom :=
  letI : DecidableEq Code := Encodable.decidableEqOfEncodable _
  inferInstanceAs (DecidableEq (Code × ℕ × ℕ))

private def traceSentence (r : ℕ × EvalAtom) : List (Sent EvalAtom) :=
  ((r.2.1.evaln r.1 r.2.2.1).map fun y => if y = r.2.2.2 then Sent.atom r.2 else .not (.atom r.2)).toList

/-- A bounded trace enumeration, including negative output facts certified by a different
observed return value. Each day also tests a candidate propositional tautology. -/
def D_eval (n : ℕ) : List (Sent EvalAtom) :=
  let r := ofNat (ℕ × EvalAtom) n
  let s := (decode (α := Sent EvalAtom) n).getD .bot
  traceSentence r ++ (if (assignments s.atoms.dedup).all
    (fun v => s.eval (fun a => decide (a ∈ v))) then [s] else [])

theorem primrec_D_eval : Primrec D_eval := by
  have ht : Primrec traceSentence := by unfold traceSentence; primrec_tac [Sent.primrec_atom, Sent.primrec_not]
  have ha : Primrec (assignments (Atom := EvalAtom)) := by unfold assignments; primrec_tac
  have he : Primrec₂ fun (s : Sent EvalAtom) (v : List EvalAtom) => s.eval (fun a => decide (a ∈ v)) := by
    apply Sent.primrec_eval Primrec.fst
    have hm : PrimrecRel fun (v : List EvalAtom) a => a ∈ v := Primrec.eq.exists_mem_list.of_eq (by simp)
    exact (hm.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide
  unfold D_eval
  primrec_tac [Sent.primrec_atoms, primrec_dedup]

open Classical in
noncomputable def trueVal (a : EvalAtom) : Bool := decide (a.2.2 ∈ a.1.eval a.2.1)

private theorem traceSentence_sound (r : ℕ × EvalAtom) {s : Sent EvalAtom}
    (h : s ∈ traceSentence r) : s.eval trueVal = true := by
  unfold traceSentence at h
  cases hh : r.2.1.evaln r.1 r.2.2.1 with
  | none => simp [hh] at h
  | some y =>
    have hv := Code.evaln_sound (x := y) (by simp [hh] : y ∈ r.2.1.evaln r.1 r.2.2.1)
    by_cases he : y = r.2.2.2
    · subst y
      simp [hh] at h
      subst s
      simp [Sent.eval, trueVal, hv]
    · have hne : r.2.2.2 ∉ r.2.1.eval r.2.2.1 := fun ht => he (Part.mem_unique hv ht)
      simp [hh, he] at h
      subst s
      simp [Sent.eval, trueVal, hne]

theorem isWorld_D_eval (n : ℕ) : IsWorld D_eval n trueVal := by
  intro s hs
  obtain ⟨j,_,hj⟩ := mem_cumThms_iff.mp hs
  unfold D_eval at hj
  rcases List.mem_append.mp hj with ht | ht
  · exact traceSentence_sound _ ht
  · split at ht
    next h =>
      simp only [List.mem_singleton] at ht
      subst s
      let φ := (decode (α := Sent EvalAtom) j).getD .bot
      have hh := List.all_eq_true.mp h _ (filter_mem_assignments φ.atoms.dedup trueVal)
      apply Eq.trans _ hh
      exact φ.eval_congr fun a ha => by simp [ha]
    next => simp at ht

theorem consistent_D_eval : Consistent D_eval := fun n => ⟨trueVal, isWorld_D_eval n⟩

theorem provable_eval_output {c : Code} {x y : ℕ} (h : y ∈ c.eval x) :
    ∃ n, Sent.atom (c,x,y) ∈ D_eval n := by
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp h
  refine ⟨encode (k,c,x,y), List.mem_append_left _ ?_⟩
  simp [ofNat_encode, traceSentence, show c.evaln k x = some y from hk]

theorem complete_D_eval {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ x, ∃ n, Sent.atom (c,x,f x) ∈ D_eval n := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun x => provable_eval_output (hc ▸ Part.mem_some _)⟩

theorem disprovable_other_eval_output {c : Code} {x y z : ℕ} (h : y ∈ c.eval x) (hz : y ≠ z) :
    ∃ n, Sent.not (.atom (c,x,z)) ∈ D_eval n := by
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp h
  refine ⟨encode (k,c,x,z), List.mem_append_left _ ?_⟩
  simp [traceSentence, show c.evaln k x = some y from hk, hz]

private def thresholdTest (s : ℕ) : ℕ :=
  let a := ((decode (α := ℚ) s.unpair.1).getD 0)
  let p := ((decode (α := ℚ) s.unpair.2).getD 0)
  (decide (¬ a ≤ p)).toNat

private theorem exists_thresholdCode : ∃ c : Code, c.eval = (fun s => Part.some (thresholdTest s)) := by
  have hc : Primrec thresholdTest := by
    have hle := Fraction.primrec_le.decide
    unfold thresholdTest
    primrec_tac
  exact Code.exists_code.mp (Partrec.nat_iff.mp hc.to_comp.partrec)

private noncomputable def thresholdCode : Code := Classical.choose exists_thresholdCode

private theorem thresholdCode_spec (a p : ℚ) :
    thresholdCode.eval (Nat.pair (encode a)
      (encode p)) =
      Part.some (decide (p < a)).toNat := by
  rw [show thresholdCode.eval = _ from Classical.choose_spec exists_thresholdCode]
  simp [thresholdTest]

/-- The sentence that a price machine's output at a given date and sentence is below `a`. -/
noncomputable def quotePriceLt (c : Code) (m : ℕ) (s : Sent EvalAtom) (a : ℚ) : Sent EvalAtom :=
  .atom ((thresholdCode.curry (encode a)).comp c,
    Nat.pair m (encode s), 1)

theorem primrec_quotePriceLt : Primrec fun x : Code × ℕ × Sent EvalAtom × ℚ =>
    quotePriceLt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold quotePriceLt
  primrec_tac [Sent.primrec_atom]

/-- Both sides of the comparison can be settled after a finite trace of the price machine. -/
theorem quotePriceLt_decided {c : Code} {m : ℕ} {s : Sent EvalAtom} {p a : ℚ}
    (hc : c.eval (Nat.pair m (encode s)) =
      Part.some (encode p)) :
    (p < a → ∃ n, quotePriceLt c m s a ∈ D_eval n) ∧
    (a ≤ p → ∃ n, .not (quotePriceLt c m s a) ∈ D_eval n) := by
  let C := (thresholdCode.curry (encode a)).comp c
  let x := Nat.pair m (encode s)
  have H : C.eval x = Part.some (decide (p < a)).toNat := by
    change (c.eval _).bind (fun j => (thresholdCode.curry _).eval j) = _
    rw [hc, Part.bind_some, Code.eval_curry, thresholdCode_spec]
  constructor
  · intro h
    exact provable_eval_output (c := C) (x := x) (by simp [H,h])
  · intro h
    exact disprovable_other_eval_output (c := C) (x := x) (y := 0) (by simp [H,not_lt.mpr h]) (by decide)

/-- Fixed quoted comparisons about a total price computation become correctly priced. -/
theorem tendsto_quotePriceLt {P : ℕ → Sent EvalAtom → ℚ} (hLI : IsLogicalInductor D_eval P)
    {c : Code} {m : ℕ} {s : Sent EvalAtom} {p a : ℚ}
    (hc : c.eval (Nat.pair m (encode s)) =
      Part.some (encode p)) :
    Tendsto (fun n => (P n (quotePriceLt c m s a) : ℝ)) atTop (𝓝 (if p < a then 1 else 0)) := by
  by_cases h : p < a
  · simpa [h] using tendsto_one_of_provable consistent_D_eval hLI ((quotePriceLt_decided hc).1 h)
  · have hn := tendsto_one_of_provable consistent_D_eval hLI ((quotePriceLt_decided hc).2 (le_of_not_gt h))
    have hsum := (coherence_not_and_or consistent_D_eval hLI (quotePriceLt c m s a) .bot).1
    simpa [h] using hsum.sub hn

/-- Share count in the future hedge at forecast price `x`. -/
def reflectionWedge (a ε x : ℚ) : ℚ := min 1 (max 0 ((a-x)/ε))

/-- Terminal liquidation of the hedge after both threshold comparisons settle. The
opening prices of the two comparison securities are accounted for separately. -/
theorem reflectionWedge_payoff_nonneg (a ε x : ℚ) (hε : 0 < ε)
    (hx : x ∈ Set.Icc (0:ℚ) 1) (truth : Bool) :
    0 ≤ -(if x < a-ε then (truth.toNat : ℚ) else 0) + (if x < a then a else 0) +
      reflectionWedge a ε x * (truth.toNat-x) := by
  by_cases hlow : x < a-ε
  · have hlt : x < a := by linarith
    have hratio : 1 ≤ (a-x)/ε := (one_le_div hε).mpr (by linarith)
    have hw : reflectionWedge a ε x = 1 := min_eq_left (hratio.trans (le_max_right _ _))
    simp only [hlow, hlt, ↓reduceIte, hw, one_mul]
    linarith
  · by_cases hmid : x < a
    · have hw : reflectionWedge a ε x ∈ Set.Icc (0:ℚ) 1 :=
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      simp only [hlow, hmid, ↓reduceIte, neg_zero, zero_add]
      have hcost := mul_le_of_le_one_left hx.1 hw.2
      have hreturn := mul_nonneg hw.1 (Nat.cast_nonneg (α := ℚ) truth.toNat)
      linarith only [hmid, hcost, hreturn, mul_sub (reflectionWedge a ε x) (truth.toNat : ℚ) x]
    · have ht : (a-x)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp [hlow, hmid, reflectionWedge, max_eq_left ht]

namespace StagedBet

open PriceExpr

variable {N : ℕ → ℕ} {settled : ℕ → ℕ → Bool} {edge : ℕ → PriceExpr Atom}

/-- Reserve the shares of earlier bets until the information certifying their payoffs arrives. -/
def pending (settled : ℕ → ℕ → Bool) (day : ℕ) (xs : List (PriceExpr Atom)) : PriceExpr Atom :=
  (List.range xs.length).foldr (fun i acc => if settled i day then acc else
    binary 0 (xs.getD i (literal 0)) acc) (literal 0)

def next (settled : ℕ → ℕ → Bool) (day : ℕ) (e : PriceExpr Atom) (δ : ℚ)
    (xs : List (PriceExpr Atom)) : PriceExpr Atom :=
  binary 2 (minimum (literal 1) (binary 3 (literal 0) (binary 1 e (literal δ))))
    (binary 3 (literal 0) (binary 1 (literal 1) (pending settled day xs)))

def book (N : ℕ → ℕ) (settled : ℕ → ℕ → Bool) (edge : ℕ → PriceExpr Atom) (δ : ℚ) :
    ℕ → List (PriceExpr Atom) := Nat.rec [] fun i xs => xs ++ [next settled (N i) (edge i) δ xs]

def order (N : ℕ → ℕ) (settled : ℕ → ℕ → Bool) (edge : ℕ → PriceExpr Atom) (δ : ℚ) (i : ℕ) :=
  next settled (N i) (edge i) δ (book N settled edge δ i)

omit [Primcodable Atom] in
private theorem length_book (δ : ℚ) (n : ℕ) : (book N settled edge δ n).length = n := by
  induction n <;> simp_all [book]

omit [Primcodable Atom] in
private theorem get_book (δ : ℚ) {i n : ℕ} (hi : i < n) :
    (book N settled edge δ n).getD i (literal 0) = order N settled edge δ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (book N settled edge δ n ++ [order N settled edge δ n]).getD i (literal 0) = _
    by_cases h : i < n
    · simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa [length_book] using h : i < (book N settled edge δ n).length)]
        using ih h
    · have hh : i=n := by omega
      subst i
      simp [List.getD_eq_getElem?_getD,length_book]

theorem primrec_order (hN : Primrec N) (hs : Primrec₂ settled) (he : Primrec edge) (δ : ℚ) :
    Primrec (order N settled edge δ) := by
  have hp : Primrec₂ fun day (xs : List (PriceExpr Atom)) => pending settled day xs := by
    unfold pending binary literal
    primrec_tac
  have hn : Primrec₂ fun i (xs : List (PriceExpr Atom)) => next settled (N i) (edge i) δ xs := by
    unfold next minimum binary literal
    primrec_tac
  have hb : Primrec (book N settled edge δ) := by
    apply Primrec.nat_rec₁
    primrec_tac
  exact hn.comp Primrec.id hb

private def openMass (s : ℕ → ℚ) (settled : ℕ → ℕ → Bool) (k t : ℕ) : ℚ :=
  ∑ i ∈ range k, if settled i t then 0 else s i

omit [Primcodable Atom] in
theorem pending_produces (xs : List (PriceExpr Atom)) (t day : ℕ) (p : ℕ → Sent Atom → ℚ)
    (settled : ℕ → ℕ → Bool) (s : ℕ → ℚ)
    (hx : ∀ i < xs.length, (xs.getD i (literal 0)).Produces t p (s i)) :
    (pending settled day xs).Produces t p
      (∑ i ∈ range xs.length, if settled i day then 0 else s i) := by
  have hh (l : List ℕ) (hl : ∀ i ∈ l, i < xs.length) :
      Produces (l.foldr (fun i acc => if settled i day then acc else
        binary 0 (xs.getD i (literal 0)) acc) (literal 0)) t p
        ((l.map fun i => if settled i day then 0 else s i).sum) := by
    induction l with
    | nil => exact produces_literal 0 t p
    | cons i l ih =>
      have h := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      cases he : settled i day
      · exact (by simpa [he,combine] using produces_binary (hx i (hl i List.mem_cons_self)) h 0)
      · simpa [he] using h
  simpa only [pending,sum_range_eq] using hh (List.range xs.length) (fun _ => List.mem_range.mp)

private def stake (N : ℕ → ℕ) (settled : ℕ → ℕ → Bool) (edge : ℕ → PriceExpr Atom) (δ : ℚ)
    (p : ℕ → Sent Atom → ℚ) (i : ℕ) : ℚ := (order N settled edge δ i).value (N i) p

omit [Primcodable Atom] in
private theorem stake_spec {g : ℕ → ℚ} (hN : StrictMono N)
    (he : ∀ i t, N i ≤ t → (edge i).Produces t p (g i)) (δ : ℚ) (i : ℕ) :
    let s := stake N settled edge δ p
    let a := min 1 (max 0 (g i-δ)) * max 0 (1 - openMass s settled i (N i))
    s i = a ∧ ∀ t, N i ≤ t → (order N settled edge δ i).Produces t p (s i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    dsimp only
    have h (t : ℕ) (ht : N i ≤ t) : (order N settled edge δ i).Produces t p
        (min 1 (max 0 (g i-δ)) * max 0 (1-openMass (stake N settled edge δ p) settled i (N i))) := by
      have hp := pending_produces (book N settled edge δ i) t (N i) p settled (stake N settled edge δ p)
        (fun j hj => by
          rw [length_book] at hj
          rw [get_book _ hj]
          exact (ih j hj).2 t ((hN hj).le.trans ht))
      rw [length_book] at hp
      exact produces_binary (produces_minimum (produces_literal 1 t p)
        (produces_binary (produces_literal 0 t p) (produces_binary (he i t ht) (produces_literal δ t p) 1) 3))
        (produces_binary (produces_literal 0 t p) (produces_binary (produces_literal 1 t p) hp 1) 3) 2
    have hh : stake N settled edge δ p i = _ := (h _ le_rfl).value_eq
    exact ⟨hh,fun t ht => by rw [hh]; exact h t ht⟩

/-- On each date combine all active legs using the share count chosen at each bet's opening. -/
def Defer (N : ℕ → ℕ) (settled : ℕ → ℕ → Bool) (edge : ℕ → PriceExpr Atom) (δ : ℚ)
    (leg : ℕ → ℕ → Trade Atom) (t : ℕ) : Trade Atom :=
  (List.range (t+1)).flatMap fun i => if N i ≤ t then
    (leg i t).map fun v => (v.1,binary 2 (literal 1) (binary 2 (order N settled edge δ i) v.2.normalize))
    else []

theorem primrec_Defer (hN : Primrec N) (hs : Primrec₂ settled) (he : Primrec edge)
    (δ : ℚ) {leg : ℕ → ℕ → Trade Atom} (hl : Primrec₂ leg) :
    Primrec (Defer N settled edge δ leg) := by
  have hnorm : Primrec (PriceExpr.normalize (Atom := Atom)) := by unfold PriceExpr.normalize run reciprocal binary; primrec_tac
  unfold Defer binary literal
  primrec_tac [primrec_order hN hs he δ]

private def exposure (N : ℕ → ℕ) (settled : ℕ → ℕ → Bool) (s : ℕ → ℚ) (K t : ℕ) :=
  ∑ i ∈ range K, if N i ≤ t ∧ settled i t = false then s i else 0

omit [Primcodable Atom] in
private theorem exposure_le {s g : ℕ → ℚ} {δ : ℚ} (hN : StrictMono N)
    (hm : ∀ i j t, j ≤ t → settled i j = true → settled i t = true)
    (hr : ∀ i, s i = min 1 (max 0 (g i-δ)) * max 0 (1-openMass s settled i (N i)))
    (k t : ℕ) : exposure N settled s k t ≤ 1 := by
  have hpos (i : ℕ) : 0 ≤ s i := by
    rw [hr i]
    exact mul_nonneg (le_min zero_le_one (le_max_left ..)) (le_max_left ..)
  induction k generalizing t with
  | zero => simp [exposure]
  | succ k ih =>
    rw [exposure,sum_range_succ]
    by_cases h : N k ≤ t
    · have hE : exposure N settled s k (N k) = openMass s settled k (N k) := by
        apply sum_congr rfl
        intro i hi
        have hh := (hN (mem_range.mp hi)).le
        cases settled i (N k) <;> simp [hh]
      have hR := ih (N k)
      rw [hE] at hR
      have hsmall : s k ≤ 1-openMass s settled k (N k) := by
        rw [hr k,max_eq_right (sub_nonneg.mpr hR)]
        exact mul_le_of_le_one_left (sub_nonneg.mpr hR) (min_le_left ..)
      have hprior : exposure N settled s k t ≤ openMass s settled k (N k) := by
        apply sum_le_sum
        intro i hi
        have hle := (hN (mem_range.mp hi)).le.trans h
        cases ht : settled i t <;> cases hj : settled i (N k) <;> simp [hle,hpos]
        have hh := hm i _ _ h hj
        simp_all
      have hcur : (if N k ≤ t ∧ settled k t = false then s k else 0) ≤ s k := by
        split <;> first | rfl | exact hpos k
      change exposure N settled s k t + _ ≤ _
      linarith
    · simpa [h,exposure] using ih t

omit [Primcodable Atom] in
private theorem trader_wealth {g : ℕ → ℚ} (hN : StrictMono N)
    (he : ∀ i t, N i ≤ t → (edge i).Produces t p (g i)) (δ : ℚ)
    {leg : ℕ → ℕ → Trade Atom} (hstart : ∀ i t, t < N i → leg i t = [])
    (w : Atom → Bool) (n : ℕ) :
    wealth w p (Defer N settled edge δ leg) n =
      ∑ i ∈ range (n+1), stake N settled edge δ p i * wealth w p (leg i) n := by
  let s := stake N settled edge δ p
  have hd {j : ℕ} (hj : j ≤ n) : tradeValue w j p (Defer N settled edge δ leg j) =
      ∑ i ∈ range (n+1), s i * tradeValue w j p (leg i j) := by
    rw [Defer,tradeValue_flatMap,sum_range_eq]
    calc
      _ = ∑ i ∈ range (j+1), s i * tradeValue w j p (leg i j) := by
        apply sum_congr rfl
        intro i _
        by_cases h : N i ≤ j
        · simp only [h,↓reduceIte]
          rw [value_scaled_order _ _ _ _ _ _ _ ((stake_spec (settled := settled) hN he δ i).2 j h),one_mul]
        · simp [h,hstart i j (lt_of_not_ge h),tradeValue]
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro i hi hh
        have hji : j < i := by simp only [mem_range] at hh; omega
        simp [hstart i j (hji.trans_le (hN.id_le i)),tradeValue]
  rw [wealth_eq_sum]
  calc
    _ = ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), s i * tradeValue w j p (leg i j) :=
      sum_congr rfl fun j hj => hd (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_comm]; simp only [wealth_eq_sum,mul_sum,s]

omit [Primcodable Atom] in
private theorem gain_lower {g s : ℕ → ℚ} {δ C : ℚ} (hδ : 0 < δ)
    {leg : ℕ → ℕ → Trade Atom} (hstart : ∀ i t, t < N i → leg i t = [])
    (hs : ∀ i, 0 ≤ s i) (hbuy : ∀ i, 0 < s i → δ ≤ g i)
    (hloss : ∀ n w, IsWorld D n w → ∀ i, -C ≤ wealth w p (leg i) n)
    (hwin : ∀ n w, IsWorld D n w → ∀ i, settled i n = true → g i ≤ wealth w p (leg i) n)
    {n K : ℕ} (hK : K ≤ n+1) (hsett : ∀ i < K, settled i n = true) (w : Atom → Bool) (hw : IsWorld D n w) :
    δ * (∑ i ∈ range K, s i) - C * exposure N settled s (n+1) n ≤
      ∑ i ∈ range (n+1), s i * wealth w p (leg i) n := by
  have hsum : ∑ i ∈ range K, s i = ∑ i ∈ range (n+1), if i < K then s i else 0 := by
    calc
      _ = ∑ i ∈ range K, (if i < K then s i else 0) :=
        sum_congr rfl fun i hi => (ite_eq_left (mem_range.mp hi)).symm
      _ = _ := sum_subset (range_mono hK) (fun i _ hi => ite_eq_right (fun h => hi (mem_range.mpr h)))
  rw [hsum,exposure,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hzero : s i = 0
  · simp [hzero]
  have hδi := hbuy i (lt_of_le_of_ne (hs i) (Ne.symm hzero))
  by_cases h : settled i n = true
  · have hwin' := hwin n w hw i h
    by_cases hi : i < K
    · simpa [h,hi,mul_comm] using mul_le_mul_of_nonneg_left (hδi.trans hwin') (hs i)
    · simp [h,hi]
      -- With a positive threshold, all purchased settled positions are profitable.
      exact mul_nonneg (hs i) (by linarith)
  · have hi : ¬i<K := fun hh => h (hsett i hh)
    by_cases hj : N i ≤ n
    · have hb := hloss n w hw i
      have hh := mul_le_mul_of_nonneg_left hb (hs i)
      simpa [hi,hj,h,mul_comm] using hh
    · have hz : wealth w p (leg i) n = 0 := by
        rw [wealth_eq_sum]
        apply sum_eq_zero
        intro j hmem
        have hle := Nat.le_of_lt_succ (mem_range.mp hmem)
        simp [hstart i j (lt_of_le_of_lt hle (lt_of_not_ge hj)),tradeValue]
      simp [hi,hj,hz]

/-- A repeatable price discrepancy vanishes if its bounded-risk hedge earns the discrepancy
once an effectively recognizable, eventually available settlement certificate appears. -/
theorem tendsto_positive_edge (hcons : Consistent D) (hLI : IsLogicalInductor D p)
    (hN : StrictMono N) (hcN : Primrec N) (hcs : Primrec₂ settled) (hce : Primrec edge)
    (hm : ∀ i j t, j ≤ t → settled i j = true → settled i t = true)
    (hend : ∀ i, ∃ t, settled i t = true)
    {g : ℕ → ℚ} (he : ∀ i t, N i ≤ t → (edge i).Produces t p (g i))
    {leg : ℕ → ℕ → Trade Atom} (hcleg : Primrec₂ leg) (hstart : ∀ i t, t < N i → leg i t = [])
    {C : ℚ} (hC : 0 ≤ C)
    (hloss : ∀ n w, IsWorld D n w → ∀ i, -C ≤ wealth w p (leg i) n)
    (hwin : ∀ n w, IsWorld D n w → ∀ i, settled i n = true → g i ≤ wealth w p (leg i) n) :
    Tendsto (fun i => max 0 (g i : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_rat_btwn (half_pos hε)
  have hδ' : (0:ℚ) < δ := by exact_mod_cast hδ
  let s := stake N settled edge δ p
  have hr := fun i => (stake_spec (settled := settled) hN he δ i).1
  have hs (i : ℕ) : 0 ≤ s i := by
    change 0 ≤ stake N settled edge δ p i
    rw [hr i]
    exact mul_nonneg (le_min zero_le_one (le_max_left ..)) (le_max_left ..)
  have hbuy (i : ℕ) (hi : 0 < s i) : δ ≤ g i := by
    by_contra! hn
    have hh := hr i
    rw [max_eq_left (sub_nonpos.mpr hn.le),min_eq_right zero_le_one,zero_mul] at hh
    exact hi.ne' hh
  have hP : Plausible D p (Defer N settled edge δ leg) := by
    refine ⟨-C,fun n w hw => ?_⟩
    rw [trader_wealth hN he δ hstart]
    have hh := gain_lower (N := N) hδ' hstart hs hbuy hloss hwin (K := 0)
      (Nat.zero_le _) (by simp) w hw
    have hE := mul_le_mul_of_nonneg_left (exposure_le (settled := settled) hN hm hr (n+1) n) hC
    simp only [range_zero,sum_empty,mul_zero,zero_sub] at hh
    change -C ≤ ∑ i ∈ range (n+1), s i * wealth w p (leg i) n
    change C * exposure N settled s (n+1) n ≤ C * 1 at hE
    linarith
  obtain ⟨B,hB⟩ := hLI.2 _ (primrec_Defer hcN hcs hce δ hcleg) hP
  have hsum (K : ℕ) : ∑ i ∈ range K, s i ≤ (B+C)/δ := by
    choose endDay hday using hend
    let n := max K ((range K).sup endDay)
    obtain ⟨w,hw⟩ := hcons n
    have hKn : K ≤ n := le_max_left ..
    have hsett (i : ℕ) (hi : i < K) := hm i _ n
      ((le_sup (f := endDay) (mem_range.mpr hi)).trans (le_max_right ..)) (hday i)
    have hh := gain_lower (N := N) hδ' hstart hs hbuy hloss hwin (K := K) (by omega) hsett w hw
    have hb := hB n w hw
    rw [trader_wealth hN he δ hstart] at hb
    have hE := mul_le_mul_of_nonneg_left (exposure_le (settled := settled) hN hm hr (n+1) n) hC
    apply (le_div_iff₀ hδ').mpr
    change _ ≤ ∑ i ∈ range (n+1), s i * wealth w p (leg i) n at hh
    change (∑ i ∈ range (n+1), s i * wealth w p (leg i) n) ≤ _ at hb
    linarith
  have hS : Summable fun i => (s i : ℝ) := summable_of_sum_range_le (fun i => by exact_mod_cast hs i)
    (c := (((B+C)/δ : ℚ):ℝ)) fun n => by exact_mod_cast hsum n
  let f (k i : ℕ) : ℝ := if i < k ∧ settled i (N k) = false then (s i : ℝ) else 0
  have hf (i : ℕ) : Tendsto (fun k => f k i) atTop (𝓝 0) := by
    obtain ⟨t,ht⟩ := hend i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop t] with k hk
    simp [f,hm i t _ (hk.trans (hN.id_le k)) ht]
  have hd (k i : ℕ) : ‖f k i‖ ≤ (s i : ℝ) := by
    have h : 0 ≤ (s i : ℝ) := by exact_mod_cast hs i
    simp only [f,Real.norm_eq_abs]
    split <;> simp [abs_of_nonneg h,h]
  have H := tendsto_tsum_of_dominated_convergence hS hf (Eventually.of_forall hd)
  have hmass : Tendsto (fun k => (openMass s settled k (N k) : ℝ)) atTop (𝓝 0) := by
    simp only [tsum_zero] at H
    apply H.congr
    intro k
    rw [tsum_eq_sum (s := range k) (fun i hi => by simp [f,show ¬i<k from fun h => hi (mem_range.mpr h)]),
      openMass,Rat.cast_sum]
    apply sum_congr rfl
    intro i hi
    cases h : settled i (N k) <;> simp [f,mem_range.mp hi,h]
  have hsmall := hS.tendsto_atTop_zero.eventually_lt_const
    (show 0 < min 1 (δ : ℝ)/2 from half_pos (lt_min zero_lt_one hδ))
  have hopen := hmass.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [hsmall,hopen] with k hk ho
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_left (0:ℝ) (g k : ℝ))]
  apply max_lt hε
  by_contra! hh
  have hv : δ ≤ g k-δ := by
    have : (δ : ℝ) ≤ (g k : ℝ)-δ := by linarith
    exact_mod_cast this
  have hgate : min (1:ℚ) δ ≤ min 1 (max 0 (g k-δ)) := min_le_min_left _ (hv.trans (le_max_right ..))
  have hcapital : (1:ℚ)/2 ≤ max 0 (1-openMass s settled k (N k)) := by
    apply le_trans _ (le_max_right ..)
    have hc : ((openMass s settled k (N k) : ℚ) : ℝ) < ((1/2 : ℚ):ℝ) := by push_cast; exact ho
    have h : openMass s settled k (N k) < 1/2 := Rat.cast_lt.mp hc
    linarith
  have H' := mul_le_mul hgate hcapital (by norm_num) (le_min zero_le_one (le_max_left ..))
  have hsk : min 1 δ / 2 ≤ s k := by
    change _ ≤ stake N settled edge δ p k
    rw [hr]
    linarith
  exact hk.not_ge (by exact_mod_cast hsk)

end StagedBet

export StagedBet (Defer primrec_Defer)

/-- A settlement is witnessed by a deduction of either sign of the named sentence. -/
def decidedAt [DecidableEq Atom] (D : ℕ → List (Sent Atom)) (s : Sent Atom) (t : ℕ) : Bool :=
  (cumThms D t).contains s || (cumThms D t).contains (.not s)

theorem primrec_decidedAt [DecidableEq Atom] (hD : Primrec D) : Primrec₂ (decidedAt D) := by
  have hm : Primrec₂ fun (xs : List (Sent Atom)) a => xs.contains a :=
    (show PrimrecRel fun (xs : List (Sent Atom)) a => a ∈ xs from Primrec.eq.exists_mem_list.of_eq (by simp)).decide.of_eq
      fun _ _ => by simp
  unfold decidedAt
  primrec_tac [primrec_cumThms hD,Sent.primrec_not]

omit [Primcodable Atom] in
theorem decidedAt_mono [DecidableEq Atom] (D : ℕ → List (Sent Atom)) (s : Sent Atom)
    {j n : ℕ} (hj : j ≤ n) (h : decidedAt D s j = true) : decidedAt D s n = true := by
  have hp (s : Sent Atom) (hs : s ∈ cumThms D j) : s ∈ cumThms D n := by
    obtain ⟨l,hl,hs⟩ := mem_cumThms_iff.mp hs
    exact mem_cumThms_iff.mpr ⟨l,hl.trans hj,hs⟩
  simp [decidedAt] at h ⊢
  exact h.imp (hp _) (hp _)

omit [Primcodable Atom] in
theorem decidedAt_agree [DecidableEq Atom] {s : Sent Atom} {n : ℕ} {w v : Atom → Bool}
    (hw : IsWorld D n w) (hv : IsWorld D n v) (hs : decidedAt D s n = true) : s.eval w = s.eval v := by
  simp [decidedAt] at hs
  rcases hs with h | h
  · rw [hw _ h,hv _ h]
  · have h₁ := hw _ h
    have h₂ := hv _ h
    simpa [Sent.eval] using h₁.trans h₂.symm

private theorem exists_priceCode : ∃ c : Code, ∀ m s, c.eval (Nat.pair m (encode s)) =
    Part.some (encode (logicalInductor D_eval m s)) := by
  let f (n : ℕ) := encode
    (logicalInductor D_eval n.unpair.1 ((decode (α := Sent EvalAtom) n.unpair.2).getD .bot))
  have h : Computable f := by
    unfold f
    computable_tac [computable_logicalInductor primrec_D_eval]
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  exact ⟨c,fun m s => by simp [hc,f]⟩

/-- A program computing the canonical market with the same rational coding as its price queries. -/
noncomputable def chooseCode_logicalInductor : Code := Classical.choose exists_priceCode

theorem chooseCode_logicalInductor_spec (m : ℕ) (s : Sent EvalAtom) :
    chooseCode_logicalInductor.eval (Nat.pair m (encode s)) = Part.some
      (encode (logicalInductor D_eval m s)) :=
  Classical.choose_spec exists_priceCode m s

private theorem quote_eventually_decided {c : Code} {m : ℕ} {s : Sent EvalAtom} {p : ℚ}
    (hc : c.eval (Nat.pair m (encode s)) = Part.some (encode p)) (a : ℚ) :
    ∃ n, decidedAt D_eval (quotePriceLt c m s a) n = true := by
  let H := quotePriceLt_decided (a := a) hc
  rcases lt_or_ge p a with h | h
  · obtain ⟨n,hn⟩ := H.1 h
    exact ⟨n,by simp [decidedAt,mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩]⟩
  · obtain ⟨n,hn⟩ := H.2 h
    exact ⟨n,by simp [decidedAt,mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩]⟩

private theorem quote_truth {c : Code} {m : ℕ} {s : Sent EvalAtom} {p : ℚ}
    (hc : c.eval (Nat.pair m (encode s)) = Part.some (encode p)) (a : ℚ) :
    (quotePriceLt c m s a).eval trueVal = decide (p < a) := by
  have H := quotePriceLt_decided (a := a) hc
  by_cases h : p < a
  · obtain ⟨n,hn⟩ := H.1 h
    simpa [h] using isWorld_D_eval n _ (mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩)
  · obtain ⟨n,hn⟩ := H.2 (le_of_not_gt h)
    simpa [Sent.eval,h] using isWorld_D_eval n _ (mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩)

namespace Reflection

open PriceExpr

private def edge {Atom : Type} (n : ℕ) (s t : Sent Atom) (b d : ℚ) : PriceExpr Atom :=
  binary 0 (binary 2 (literal (-b)) (observe n s)) (binary 2 (literal (-d)) (observe n t))

private def hedge {Atom : Type} (m : ℕ) (ψ : Sent Atom) (a ε : ℚ) : PriceExpr Atom :=
  minimum (literal 1) (binary 3 (literal 0) (binary 2 (binary 1 (literal a) (observe m ψ)) (literal ε⁻¹)))

omit [Primcodable Atom] in
theorem observe_produces (n t : ℕ) (hn : n ≤ t) (s : Sent Atom) (p : ℕ → Sent Atom → ℚ) :
    (observe n s).Produces t p (p n s) := by
  intro st
  change p (min n t) s :: st = _
  rw [min_eq_left hn]

omit [Primcodable Atom] in
private theorem edge_produces (n j : ℕ) (hj : n ≤ j) (s t : Sent Atom) (b d : ℚ)
    (p : ℕ → Sent Atom → ℚ) :
    (edge n s t b d).Produces j p (-b * p n s + -d * p n t) :=
  produces_binary (produces_binary (produces_literal _ j p) (observe_produces n j hj s p) 2)
    (produces_binary (produces_literal _ j p) (observe_produces n j hj t p) 2) 0

omit [Primcodable Atom] in
private theorem hedge_produces (m : ℕ) (ψ : Sent Atom) (a ε : ℚ) (p : ℕ → Sent Atom → ℚ) :
    (hedge m ψ a ε).Produces m p (reflectionWedge a ε (p m ψ)) := by
  simp only [reflectionWedge,div_eq_mul_inv]
  exact produces_minimum (produces_literal 1 m p) (produces_binary (produces_literal 0 m p)
    (produces_binary (produces_binary (produces_literal a m p) (observe_produces m m le_rfl ψ p) 1)
    (produces_literal ε⁻¹ m p) 2) 3)

/-- Buy the two comparison securities on day n and hedge the underlying sentence on day m. -/
private def legs {Atom : Type} (n m : ℕ) (s t ψ : Sent Atom) (b d side a width : ℚ) (j : ℕ) : Trade Atom :=
  (if j = n then [(s,literal b),(t,literal d)] else []) ++
  (if j = m then [(ψ,binary 2 (literal side) (hedge m ψ a width))] else [])

omit [Primcodable Atom] in
private theorem legs_wealth (n m j : ℕ) (s t ψ : Sent Atom) (b d side a width : ℚ)
    (w : Atom → Bool) (p : ℕ → Sent Atom → ℚ) :
    wealth w p (legs n m s t ψ b d side a width) j =
      (if n ≤ j then b*((s.eval w).toNat-p n s) + d*((t.eval w).toNat-p n t) else 0) +
      (if m ≤ j then side*reflectionWedge a width (p m ψ)*((ψ.eval w).toNat-p m ψ) else 0) := by
  rw [wealth_eq_sum]
  have hv (k : ℕ) : tradeValue w k p (legs n m s t ψ b d side a width k) =
      (if k=n then b*((s.eval w).toNat-p n s) + d*((t.eval w).toNat-p n t) else 0) +
      (if k=m then side*reflectionWedge a width (p m ψ)*((ψ.eval w).toNat-p m ψ) else 0) := by
    have hL (q : ℚ) := (produces_literal q k p).value_eq
    unfold legs tradeValue
    simp only [List.map_append,List.sum_append]
    congr 1
    · split_ifs with h
      · subst k
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hL]
      · rfl
    · split_ifs with h
      · subst k
        have h := (produces_binary (produces_literal side m p) (hedge_produces m ψ a width p) 2).value_eq
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,h]
        rfl
      · rfl
  simp only [hv,sum_add_distrib,sum_ite_eq',mem_range,Nat.lt_succ_iff]

private theorem abs_gain_le (b x : ℚ) (truth : Bool) (hx : x ∈ Set.Icc (0:ℚ) 1) :
    |b * (truth.toNat - x)| ≤ |b| := by
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  cases truth <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.cast_zero,Nat.cast_one] <;>
    exact abs_le.mpr ⟨by linarith [hx.1,hx.2], by linarith [hx.1,hx.2]⟩

private theorem primrec_edge {N : ℕ → ℕ} {s t : ℕ → Sent EvalAtom}
    (hN : Primrec N) (hs : Primrec s) (ht : Primrec t) (b d : ℚ) :
    Primrec fun i => edge (N i) (s i) (t i) b d := by
  unfold edge binary observe literal
  primrec_tac

private theorem primrec_legs {N M : ℕ → ℕ} {s t ψ : ℕ → Sent EvalAtom}
    (hN : Primrec N) (hM : Primrec M) (hs : Primrec s) (ht : Primrec t) (hψ : Primrec ψ)
    (b d side a width : ℚ) :
    Primrec₂ fun i => legs (N i) (M i) (s i) (t i) (ψ i) b d side a width := by
  unfold legs hedge binary minimum observe literal
  primrec_tac

private theorem legs_wealth_lower_bound {P : ℕ → Sent EvalAtom → ℚ}
    (hp : ∀ n s, P n s ∈ Set.Icc (0:ℚ) 1) (n m j : ℕ) (s t ψ : Sent EvalAtom)
    (b d side a width : ℚ) (w : EvalAtom → Bool) :
    -(|b|+|d|+|side|) ≤ wealth w P (legs n m s t ψ b d side a width) j := by
  rw [legs_wealth]
  have h₁ := (abs_le.mp (abs_gain_le b _ (s.eval w) (hp n s))).1
  have h₂ := (abs_le.mp (abs_gain_le d _ (t.eval w) (hp n t))).1
  let x := P m ψ
  have hW : |side*reflectionWedge a width x| ≤ |side| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ reflectionWedge a width x from le_min zero_le_one (le_max_left ..))]
    exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left ..)
  have h₃ := (abs_le.mp ((abs_gain_le _ x (ψ.eval w) (hp m ψ)).trans hW)).1
  dsimp only [x] at h₃
  split_ifs <;> linarith only [h₁,h₂,h₃,abs_nonneg b,abs_nonneg d,abs_nonneg side]

/-- A pair of quoted thresholds certifies settlement for either direction of the hedge.
The opening and hedging trades may occur on the same date. -/
private theorem tendsto_edge {P : ℕ → Sent EvalAtom → ℚ} (hLI : IsLogicalInductor D_eval P)
    {c : Code} (hc : ∀ m s, c.eval (Nat.pair m (encode s)) = Part.some (encode (P m s)))
    {N M : ℕ → ℕ} {ψ s t : ℕ → Sent EvalAtom}
    (hN : Primrec N) (hM : Primrec M) (hψ : Primrec ψ) (hs : Primrec s) (ht : Primrec t)
    (hle : ∀ k, N k ≤ M k) (hmono : StrictMono N) (b d side a width l u : ℚ)
    (hpay : ∀ i w,
      (quotePriceLt c (M i) (ψ i) l).eval w = decide (P (M i) (ψ i) < l) →
      (quotePriceLt c (M i) (ψ i) u).eval w = decide (P (M i) (ψ i) < u) →
      0 ≤ b*((s i).eval w).toNat + d*((t i).eval w).toNat +
        side*reflectionWedge a width (P (M i) (ψ i))*(((ψ i).eval w).toNat - P (M i) (ψ i))) :
    Tendsto (fun i => max (0:ℝ) (((-b*P (N i) (s i) + -d*P (N i) (t i)) : ℚ) : ℝ)) atTop (𝓝 0) := by
  let q (v : ℚ) (i : ℕ) := quotePriceLt c (M i) (ψ i) v
  let settled (i j : ℕ) := decide (M i ≤ j) && decidedAt D_eval (q l i) j && decidedAt D_eval (q u i) j
  let E (i : ℕ) := edge (N i) (s i) (t i) b d
  let L (i : ℕ) := legs (N i) (M i) (s i) (t i) (ψ i) b d side a width
  have hq (v : ℚ) : Primrec (q v) := primrec_quotePriceLt.comp
    (Primrec.pair (Primrec.const c) (hM.pair (hψ.pair (Primrec.const v))))
  have hdec (v : ℚ) : Primrec (fun z : ℕ × ℕ => decidedAt D_eval (q v z.1) z.2) :=
    (primrec_decidedAt primrec_D_eval).comp ((hq v).comp Primrec.fst) Primrec.snd
  have hS : Primrec₂ settled :=
    (Primrec.and.comp (Primrec.and.comp (Primrec.nat_le.decide.comp (hM.comp Primrec.fst) Primrec.snd)
      (hdec l)) (hdec u)).to₂
  have hE : Primrec E := primrec_edge hN hs ht b d
  have hL : Primrec₂ L := primrec_legs hN hM hs ht hψ b d side a width
  have cert (i j : ℕ) : settled i j = true ↔ (M i ≤ j ∧ decidedAt D_eval (q l i) j = true) ∧
      decidedAt D_eval (q u i) j = true := by simp only [settled,Bool.and_eq_true,decide_eq_true_eq]
  apply StagedBet.tendsto_positive_edge consistent_D_eval hLI hmono hN hS hE
    (g := fun i => -b * P (N i) (s i) + -d * P (N i) (t i)) (leg := L) (C := |b| + |d| + |side|)
  · intro i j k hj h
    obtain ⟨⟨hm,hl⟩,hu⟩ := (cert ..).mp h
    exact (cert ..).mpr ⟨⟨hm.trans hj,decidedAt_mono _ _ hj hl⟩,decidedAt_mono _ _ hj hu⟩
  · intro i
    obtain ⟨j,hj⟩ := quote_eventually_decided (hc (M i) (ψ i)) l
    obtain ⟨k,hk⟩ := quote_eventually_decided (hc (M i) (ψ i)) u
    refine ⟨max (M i) (max j k),(cert ..).mpr ⟨⟨le_max_left ..,?_⟩,?_⟩⟩
    · exact decidedAt_mono _ _ ((le_max_left ..).trans (le_max_right ..)) hj
    · exact decidedAt_mono _ _ ((le_max_right ..).trans (le_max_right ..)) hk
  · exact fun i j hj => edge_produces _ _ hj _ _ _ _ P
  · exact hL
  · intro i j hj
    simp [L,legs,hj.ne,(hj.trans_le (hle i)).ne]
  · positivity
  · exact fun j w _ i => legs_wealth_lower_bound hLI.1 (N i) (M i) j (s i) (t i) (ψ i) b d side a width w
  · intro j w hw i hj
    obtain ⟨⟨hm,hl⟩,hu⟩ := (cert ..).mp hj
    have H := hpay i w
      ((decidedAt_agree hw (isWorld_D_eval j) hl).trans (quote_truth (hc (M i) (ψ i)) l))
      ((decidedAt_agree hw (isWorld_D_eval j) hu).trans (quote_truth (hc (M i) (ψ i)) u))
    dsimp only [L]
    rw [legs_wealth,ite_eq_left hm,ite_eq_left ((hle i).trans hm)]
    linarith only [H]

end Reflection

private theorem primrec_quoteAlong (c : Code) {M : ℕ → ℕ} {ψ : ℕ → Sent EvalAtom}
    (hM : Primrec M) (hψ : Primrec ψ) (a : ℚ) : Primrec fun k => quotePriceLt c (M k) (ψ k) a :=
  primrec_quotePriceLt.comp (Primrec.pair (Primrec.const c) (hM.pair (hψ.pair (Primrec.const a))))

private theorem and_decide_payout (v : Bool) (q : Prop) [Decidable q] :
    (((v && decide q).toNat : ℕ) : ℚ) = if q then (v.toNat : ℚ) else 0 := by
  by_cases h : q <;> simp [h]

private theorem weighted_decide_payout (a : ℚ) (q : Prop) [Decidable q] :
    a * (decide q).toNat = if q then a else 0 := by
  by_cases h : q <;> simp [h]

/-- Upper self-trust. A low quoted future price bounds the present price of the conjunction
with that quote. The same inequality holds when the two dates coincide. -/
theorem garrabrant_self_trust {P : ℕ → Sent EvalAtom → ℚ} (hLI : IsLogicalInductor D_eval P)
    {c : Code} (hc : ∀ m s, c.eval (Nat.pair m (encode s)) = Part.some (encode (P m s)))
    {N M : ℕ → ℕ} {ψ : ℕ → Sent EvalAtom} (hN : Primrec N) (hM : Primrec M) (hψ : Primrec ψ)
    (hle : ∀ k, N k ≤ M k) (hmono : StrictMono N) (a ε : ℚ) (hε : 0 < ε) :
    Tendsto (fun k => max (0:ℝ) ((P (N k) (.and (ψ k) (quotePriceLt c (M k) (ψ k) (a-ε))) : ℝ) -
      (a:ℝ) * (P (N k) (quotePriceLt c (M k) (ψ k) a) : ℝ))) atTop (𝓝 0) := by
  have H := Reflection.tendsto_edge hLI hc hN hM hψ
    (Sent.primrec_and.comp hψ (primrec_quoteAlong c hM hψ (a-ε))) (primrec_quoteAlong c hM hψ a)
    hle hmono (-1) a 1 a ε (a-ε) a
  apply (H ?_).congr
  · intro i
    push_cast
    ring_nf
  intro i w hlo hhi
  simp only [Sent.eval,hlo,hhi,neg_one_mul,one_mul,and_decide_payout,weighted_decide_payout]
  exact reflectionWedge_payoff_nonneg a ε _ hε (hLI.1 ..) ((ψ i).eval w)

/-- The increasing continuous hedge for lower self-trust. -/
def reflectionWedgeGE (a ε x : ℚ) : ℚ := min 1 (max 0 ((x-a)/ε))

theorem reflectionWedgeGE_payoff_nonneg (a ε x : ℚ) (hε : 0 < ε)
    (hx : x ∈ Set.Icc (0:ℚ) 1) (truth : Bool) :
    0 ≤ (if a ≤ x then (truth.toNat : ℚ) else 0) - (if a+ε ≤ x then a else 0) +
      reflectionWedgeGE a ε x * (x-truth.toNat) := by
  by_cases hh : a+ε ≤ x
  · have hl : a ≤ x := by linarith
    have hw : reflectionWedgeGE a ε x = 1 :=
      min_eq_left (((one_le_div hε).mpr (by linarith)).trans (le_max_right _ _))
    simp only [hh,hl,↓reduceIte,hw,one_mul]
    linarith
  · by_cases hl : a ≤ x
    · simp only [hh,hl,↓reduceIte,sub_zero]
      have hw : reflectionWedgeGE a ε x ∈ Set.Icc (0:ℚ) 1 :=
        ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
      have hcost := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℚ) truth.toNat) hw.2
      have hreturn := mul_nonneg hw.1 hx.1
      linarith only [hcost,hreturn,mul_sub (reflectionWedgeGE a ε x) x (truth.toNat : ℚ)]
    · have hz : (x-a)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp [hh,hl,reflectionWedgeGE,max_eq_left hz]

/-- Lower self-trust. A high quoted future price gives a lower bound on the present
price of the sentence conjoined with the weaker high-price comparison. -/
theorem garrabrant_self_trust_ge {P : ℕ → Sent EvalAtom → ℚ} (hLI : IsLogicalInductor D_eval P)
    {c : Code} (hc : ∀ m s, c.eval (Nat.pair m (encode s)) = Part.some (encode (P m s)))
    {N M : ℕ → ℕ} {ψ : ℕ → Sent EvalAtom} (hN : Primrec N) (hM : Primrec M) (hψ : Primrec ψ)
    (hle : ∀ k, N k ≤ M k) (hmono : StrictMono N) (a ε : ℚ) (hε : 0 < ε) :
    Tendsto (fun k => max (0:ℝ) ((a:ℝ) * (P (N k) (.not (quotePriceLt c (M k) (ψ k) (a+ε))) : ℝ) -
      (P (N k) (.and (ψ k) (.not (quotePriceLt c (M k) (ψ k) a))) : ℝ))) atTop (𝓝 0) := by
  have H := Reflection.tendsto_edge hLI hc hN hM hψ
    (Sent.primrec_and.comp hψ (Sent.primrec_not.comp (primrec_quoteAlong c hM hψ a)))
    (Sent.primrec_not.comp (primrec_quoteAlong c hM hψ (a+ε)))
    hle hmono 1 (-a) (-1) a (-ε) a (a+ε)
  apply (H ?_).congr
  · intro i
    push_cast
    ring_nf
  intro i w hlo hhi
  simp only [Sent.eval,hlo,hhi,one_mul,← decide_not,not_lt,and_decide_payout,
    neg_mul,weighted_decide_payout]
  let x := P (M i) (ψ i)
  have he : reflectionWedge a (-ε) x = reflectionWedgeGE a ε x := by
    rw [reflectionWedge,reflectionWedgeGE,div_neg,← neg_div,neg_sub]
  have h := reflectionWedgeGE_payoff_nonneg a ε x hε (hLI.1 ..) ((ψ i).eval w)
  dsimp only [x] at h he
  rw [he]
  linarith only [h]

/-- Upper self-trust for the explicitly constructed market and its price program. -/
theorem logicalInductor_self_trust
    {N M : ℕ → ℕ} {ψ : ℕ → Sent EvalAtom} (hN : Primrec N) (hM : Primrec M) (hψ : Primrec ψ)
    (hle : ∀ k, N k ≤ M k) (hmono : StrictMono N) (a ε : ℚ) (hε : 0 < ε) :
    let P := logicalInductor D_eval
    let c := chooseCode_logicalInductor
    Tendsto (fun k => max (0:ℝ) ((P (N k) (.and (ψ k) (quotePriceLt c (M k) (ψ k) (a-ε))) : ℝ) -
      (a:ℝ) * (P (N k) (quotePriceLt c (M k) (ψ k) a) : ℝ))) atTop (𝓝 0) :=
  garrabrant_self_trust (isLogicalInductor_logicalInductor D_eval) chooseCode_logicalInductor_spec
    hN hM hψ hle hmono a ε hε

namespace Calibration

private def signedError (buy : Bool) (y x : ℚ) : ℚ := if buy then y-x else x-y

private theorem signedError_bounds (buy : Bool) (truth : Bool) {x : ℚ} (hx : x ∈ Set.Icc (0:ℚ) 1) :
    signedError buy truth.toNat x ∈ Set.Icc (-1:ℚ) 1 := by
  obtain ⟨hl,hu⟩ := hx
  cases buy <;> cases truth <;> norm_num [signedError] <;> constructor <;> linarith

/-- A packet purchases equal-sized signed positions in a finite block of forecasts. -/
private def packet (N : ℕ → ℕ) (φ : ℕ → Sent Atom) (buy : Bool) (k H t : ℕ) : Trade Atom :=
  (List.range H).flatMap fun j => if k ≤ j ∧ t = N j then
    [(φ j,[.inl (if buy then (1,0,H-1) else (0,1,H-1))])] else []

omit [Primcodable Atom] in
private theorem packet_wealth (N : ℕ → ℕ) (φ : ℕ → Sent Atom) (buy : Bool) (k H t : ℕ)
    (hH : 0 < H) (w : Atom → Bool) (p : ℕ → Sent Atom → ℚ) :
    wealth w p (packet N φ buy k H) t =
      (∑ j ∈ range H, if k ≤ j ∧ N j ≤ t then signedError buy ((φ j).eval w).toNat (p (N j) (φ j)) else 0) / H := by
  rw [wealth_eq_sum]
  simp only [packet,tradeValue_flatMap,sum_range_eq]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  have hh : H-1+1 = H := by omega
  have hv (i : ℕ) : tradeValue w i p (if k ≤ j ∧ i = N j then
      [(φ j,[.inl (if buy then (1,0,H-1) else (0,1,H-1))])] else []) =
      if i=N j then (if k ≤ j then signedError buy ((φ j).eval w).toNat (p (N j) (φ j))/H else 0) else 0 := by
    by_cases ht : i=N j <;> by_cases hj : k≤j
    all_goals try subst i
    all_goals cases buy <;> simp [*,tradeValue,PriceExpr.value,PriceExpr.run,signedError] <;> ring
  simp only [hv,sum_ite_eq',mem_range,Nat.lt_succ_iff]
  split_ifs <;> simp_all

private theorem frequently_small_mean {N : ℕ → ℕ} {φ : ℕ → Sent Atom} [DecidableEq Atom]
    (hN : StrictMono N) (hNc : Primrec N) (hφ : Primrec φ) (hD : Primrec D)
    (hLI : IsLogicalInductor D p) {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hend : ∀ j, ∃ n, decidedAt D (φ j) n = true) (buy : Bool) {δ : ℚ} (hδ : 0 < δ) :
    ∃ᶠ n in atTop, (∑ j ∈ range n, signedError buy ((φ j).eval v).toNat (p (N j) (φ j))) < δ*n := by
  let y (w : Atom → Bool) (j : ℕ) := signedError buy ((φ j).eval w).toNat (p (N j) (φ j))
  by_contra! hf
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hf
  obtain ⟨d,hd⟩ := exists_nat_ge (2/δ)
  let H (k : ℕ) := (d+1)*(k+n₀+1)
  have hH (k : ℕ) : 0 < H k := Nat.mul_pos (by omega) (by omega)
  have hlo (k : ℕ) : k+n₀+1 ≤ H k := Nat.le_mul_of_pos_left _ (by omega)
  have hkH (k : ℕ) : (k:ℚ) ≤ δ/2 * (H k:ℕ) := by
    have hmul := (div_le_iff₀ hδ).mp hd
    have hd' : (1:ℚ) ≤ δ/2 * ((d:ℚ)+1) := by linarith
    have h := mul_le_mul_of_nonneg_right hd' (by positivity : (0:ℚ) ≤ (k:ℚ)+n₀+1)
    dsimp only [H]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) n₀, mul_assoc (δ/2) ((d:ℚ)+1) ((k:ℚ)+n₀+1)]
  let S (k t : ℕ) := decide (N (H k) ≤ t) && (List.range (H k)).all (fun j => decidedAt D (φ j) t)
  have hs (k t : ℕ) : S k t = true ↔ N (H k) ≤ t ∧ ∀ j < H k, decidedAt D (φ j) t = true := by
    simp [S,List.all_eq_true]
  have hsc : Primrec₂ S := by unfold S H; primrec_tac [primrec_decidedAt hD]
  have hsm (k j t : ℕ) (hjt : j ≤ t) (h : S k j = true) := (hs k t).mpr
    ⟨((hs k j).mp h).1.trans hjt,fun i hi => decidedAt_mono _ _ hjt (((hs k j).mp h).2 i hi)⟩
  have hsd (k : ℕ) : ∃ t, S k t = true := by
    choose day hd using hend
    let t := max (N (H k)) ((range (H k)).sup day)
    exact ⟨t,(hs k t).mpr ⟨le_max_left ..,fun j hj => decidedAt_mono D _
      ((le_sup (f := day) (mem_range.mpr hj)).trans (le_max_right ..)) (hd j)⟩⟩
  let L (k t : ℕ) := packet N φ buy k (H k) t
  have hcL : Primrec₂ L := by unfold L packet H; primrec_tac
  have hstart (k t : ℕ) (ht : t < N k) : L k t = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro j _
    have hh : ¬(k ≤ j ∧ t = N j) := fun h => ht.not_ge (h.2 ▸ hN.monotone h.1)
    simp [hh]
  let b : ℚ := δ/2
  have hb : 0 < b := half_pos hδ
  have hcons : Consistent D := fun n => ⟨v,hv n⟩
  have hlim := StagedBet.tendsto_positive_edge hcons hLI hN hNc hsc
    (Primrec.const (PriceExpr.literal (Atom := Atom) b)) hsm hsd (g := fun _ => b)
    (fun _ t _ => PriceExpr.produces_literal b t p) hcL hstart (C := 1) zero_le_one
  have hy (w : Atom → Bool) (j : ℕ) : y w j ∈ Set.Icc (-1:ℚ) 1 := signedError_bounds buy _ (hLI.1 ..)
  have hlow (t : ℕ) (w : Atom → Bool) (_ : IsWorld D t w) (k : ℕ) : -1 ≤ wealth w p (L k) t := by
    rw [show L k = packet N φ buy k (H k) from rfl,packet_wealth _ _ _ _ _ _ (hH k)]
    apply (le_div_iff₀ (by exact_mod_cast hH k)).mpr
    calc
      _ = ∑ _j ∈ range (H k), (-1:ℚ) := by simp
      _ ≤ _ := sum_le_sum fun j _ => by split <;> first | exact (hy w j).1 | norm_num
  have hwin (t : ℕ) (w : Atom → Bool) (hw : IsWorld D t w) (k : ℕ) (hst : S k t = true) :
      b ≤ wealth w p (L k) t := by
    rw [show L k = packet N φ buy k (H k) from rfl,packet_wealth _ _ _ _ _ _ (hH k)]
    apply (le_div_iff₀ (by exact_mod_cast hH k)).mpr
    obtain ⟨ht,he⟩ := (hs k t).mp hst
    have hsplit : ∑ j ∈ range (H k), y v j ≤
        (∑ j ∈ range (H k), if k≤j ∧ N j≤t then y w j else 0) + k := by
      have hpre : (∑ j ∈ range (H k), if j<k then (1:ℚ) else 0) = k := by
        have heq : (range (H k)).filter (· < k) = range k := by
          ext j
          simp only [mem_filter,mem_range]
          have hh := hlo k
          omega
        rw [← sum_filter,heq]; simp
      rw [← hpre,← sum_add_distrib]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hn := (hN hj').le.trans ht
      have hh := decidedAt_agree hw (hv t) (he j hj')
      by_cases h : k ≤ j
      · simp [h,hn,not_lt_of_ge h,y,hh]
      · simpa [h,lt_of_not_ge h] using (hy v j).2
    have hn := hn₀ (H k) (by have := hlo k; omega)
    change δ * (H k : ℕ) ≤ ∑ j ∈ range (H k), y v j at hn
    change δ/2 * (H k : ℕ) ≤ ∑ j ∈ range (H k), if k ≤ j ∧ N j ≤ t then y w j else 0
    linarith [hkH k]
  have hz := tendsto_nhds_unique (tendsto_const_nhds (x := max (0:ℝ) (b:ℝ))) (hlim hlow hwin)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  linarith [le_max_right (0:ℝ) (b:ℝ)]

/-- Zero is an accumulation point of the empirical calibration error on any primitive
recursive subsequence of eventually settled forecasts, even if no empirical mean converges. -/
theorem frequently_calibrated [DecidableEq Atom] {N : ℕ → ℕ} {φ : ℕ → Sent Atom}
    (hN : StrictMono N) (hNc : Primrec N) (hφ : Primrec φ) (hD : Primrec D)
    (hLI : IsLogicalInductor D p) {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hend : ∀ j, ∃ n, decidedAt D (φ j) n = true) {δ : ℚ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop, |(∑ j ∈ range n, ((((φ j).eval v).toNat : ℚ) - p (N j) (φ j))) / n| < δ := by
  let e (j : ℕ) := (((φ j).eval v).toNat : ℚ) - p (N j) (φ j)
  let s (n : ℕ) := ∑ j ∈ range n, e j
  have hlo : ∃ᶠ n : ℕ in atTop, s n < δ*(n:ℚ) := by
    simpa only [s,e,signedError,↓reduceIte] using frequently_small_mean hN hNc hφ hD hLI hv hend true hδ
  have hhi : ∃ᶠ n : ℕ in atTop, -(δ*(n:ℚ)) < s n := by
    have hh := frequently_small_mean hN hNc hφ hD hLI hv hend false hδ
    apply hh.mono
    intro n hn
    simp only [signedError,Bool.false_eq_true,↓reduceIte,sum_sub_distrib] at hn
    dsimp only [s,e]
    rw [sum_sub_distrib]
    linarith
  have hstep (n : ℕ) : s (n+1) ≤ s n + 1 := by
    dsimp only [s]
    rw [sum_range_succ]
    exact add_le_add_right (signedError_bounds true ((φ n).eval v) (hLI.1 (N n) (φ n))).2 _
  change ∃ᶠ n : ℕ in atTop, |s n / n| < δ
  by_contra! hbad
  obtain ⟨n₀,hafter⟩ := eventually_atTop.mp hbad
  obtain ⟨b,hb⟩ := exists_nat_gt (1/δ)
  obtain ⟨m,hm,hm₀,hmb⟩ := (hlo.and_eventually ((eventually_ge_atTop n₀).and (eventually_ge_atTop b))).exists
  have sep {n : ℕ} (hn : m ≤ n) : δ*(n:ℚ) > 1 := by
    have H := hb.trans_le (show (b:ℚ) ≤ n by exact_mod_cast hmb.trans hn)
    have H' := (div_lt_iff₀ hδ).mp H
    linarith [mul_comm δ (n:ℚ)]
  have dich {n : ℕ} (hn : m ≤ n) (h : s n < δ*n) : s n ≤ -(δ*n) := by
    have hn' : 0 < (n:ℚ) := by by_contra! H; linarith only [sep hn,mul_nonpos_of_nonneg_of_nonpos hδ.le H]
    have h₁ := hafter n (hm₀.trans hn)
    rw [abs_div,abs_of_pos hn',le_div_iff₀ hn',le_abs] at h₁
    rcases h₁ with h₁ | h₁ <;> linarith
  have keep (n : ℕ) (hn : m ≤ n) : s n ≤ -(δ*n) := by
    induction n,hn using Nat.le_induction with
    | base => exact dich le_rfl hm
    | succ k hk ih =>
      apply dich (Nat.le_succ_of_le hk)
      push_cast
      linarith only [ih,hstep k,sep hk,hδ,mul_add δ (k:ℚ) 1,mul_one δ]
  obtain ⟨n,hn,hnm⟩ := (hhi.and_eventually (eventually_ge_atTop m)).exists
  exact (not_lt_of_ge (keep n hnm)) hn

/-- If every price on a primitive recursive subsequence lies in an interval, the
empirical truth frequency returns arbitrarily close to that interval. -/
theorem frequently_in_price_interval [DecidableEq Atom] {N : ℕ → ℕ} {φ : ℕ → Sent Atom}
    (hN : StrictMono N) (hNc : Primrec N) (hφ : Primrec φ) (hD : Primrec D)
    (hLI : IsLogicalInductor D p) {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hend : ∀ j, ∃ n, decidedAt D (φ j) n = true) {a b : ℚ}
    (hp : ∀ j, p (N j) (φ j) ∈ Set.Icc a b) {δ : ℚ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop, (∑ j ∈ range n, (((φ j).eval v).toNat : ℚ)) / n ∈ Set.Ioo (a-δ) (b+δ) := by
  apply ((frequently_calibrated hN hNc hφ hD hLI hv hend hδ).and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨he,hn⟩
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  rw [sum_sub_distrib,sub_div,abs_lt] at he
  have hc : (∑ j ∈ range n, p (N j) (φ j)) / n ∈ Set.Icc a b := by
    constructor
    · apply (le_div_iff₀ hn').mpr
      simpa [mul_comm] using (sum_le_sum (s := range n) fun j _ => (hp j).1)
    · apply (div_le_iff₀ hn').mpr
      simpa [mul_comm] using (sum_le_sum (s := range n) fun j _ => (hp j).2)
  exact ⟨by linarith [he.1,hc.1],by linarith [he.2,hc.2]⟩

/-- If forecasts on a primitive recursive sequence lie in an interval and the frequency
of its decided truths converges, the limiting frequency belongs to that interval. -/
theorem provable_calibration [DecidableEq Atom] {N : ℕ → ℕ} {φ : ℕ → Sent Atom}
    (hN : StrictMono N) (hNc : Primrec N) (hφ : Primrec φ) (hD : Primrec D)
    (hLI : IsLogicalInductor D p) {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hend : ∀ j, ∃ n, decidedAt D (φ j) n = true) {a b : ℚ}
    (hp : ∀ j, p (N j) (φ j) ∈ Set.Icc a b) {f : ℝ}
    (hf : Tendsto (fun n : ℕ => (∑ j ∈ range n, (((φ j).eval v).toNat : ℝ)) / n) atTop (𝓝 f)) :
    f ∈ Set.Icc (a:ℝ) (b:ℝ) := by
  constructor
  · by_contra! h
    obtain ⟨δ,h0,hδ⟩ := exists_rat_btwn (sub_pos.mpr h)
    have hr := hf.eventually_lt_const (show f < (a:ℝ)-(δ:ℝ) by linarith)
    obtain ⟨n,hn,ht⟩ := ((frequently_in_price_interval hN hNc hφ hD hLI hv hend hp (δ := δ)
      (by exact_mod_cast h0)).and_eventually hr).exists
    have H : (a:ℝ)-δ < (∑ j ∈ range n, (((φ j).eval v).toNat : ℝ))/n := by
      simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr hn.1
    linarith
  · by_contra! h
    obtain ⟨δ,h0,hδ⟩ := exists_rat_btwn (sub_pos.mpr h)
    have hr := hf.eventually_const_lt (show (b:ℝ)+(δ:ℝ) < f by linarith)
    obtain ⟨n,hn,ht⟩ := ((frequently_in_price_interval hN hNc hφ hD hLI hv hend hp (δ := δ)
      (by exact_mod_cast h0)).and_eventually hr).exists
    have H : (∑ j ∈ range n, (((φ j).eval v).toNat : ℝ))/n < (b:ℝ)+δ := by
      simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr hn.2
    linarith

end Calibration

end SOA.Agency.LogicalInduction
