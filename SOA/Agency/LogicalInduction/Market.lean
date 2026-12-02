import SOA.Agency.LogicalInduction.Basic
import SOA.Solomonoff.Rat
import SOA.Topology.Brouwer

set_option autoImplicit false

/-!
# Clearing a finite market

Prices are expectations of the securities under a distribution on the day's possible
worlds. The distribution is chosen by increasing the weight of worlds in which the
trader makes a positive profit. At a fixed point, the self-financing condition makes the trader’s gain nonpositive in every world.
-/

open Finset Filter Topology
open SOA.Solomonoff SOA.Topology

namespace SOA.Agency.LogicalInduction

abbrev PriceCube (S : Type) := S → Set.Icc (0 : ℝ) 1

variable {W S : Type} [Fintype W] [Fintype S]

/-- A vector of coherent prices from the settlement values and a distribution on worlds. -/
def coherentPrice (v : W → S → Bool) (μ : W → ℝ) (s : S) : ℝ :=
  ∑ w, μ w * (v w s).toNat

/-- Payoff after purchasing the chosen holdings at current prices. -/
def marketProfit (v : W → S → Bool) (d : (S → ℝ) → S → ℝ) (p : S → ℝ) (w : W) : ℝ :=
  ∑ s, d p s * ((v w s).toNat - p s)

private theorem sum_marketProfit (v : W → S → Bool) (d : (S → ℝ) → S → ℝ)
    (μ : W → ℝ) (hμ : ∑ w, μ w = 1) :
    ∑ w, μ w * marketProfit v d (coherentPrice v μ) w = 0 := by
  simp only [marketProfit, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  let p := coherentPrice v μ
  change ∑ w, μ w * (d p s * ((v w s).toNat - p s)) = 0
  simp_rw [show ∀ w, μ w * (d p s * ((v w s).toNat - p s)) =
    d p s * (μ w * (v w s).toNat - μ w * p s) by intro w; ring]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul]
  simp [p, coherentPrice]

variable [DecidableEq W]

private noncomputable def marketGain (w₀ : W) (v : W → S → Bool) (d : (S → ℝ) → S → ℝ)
    (x : PriceCube W) (w : W) : ℝ :=
  max 0 (marketProfit v d (coherentPrice v (fun j => (cubeToSimplex w₀ x j : ℝ))) w)

/-- Brouwer map on world weights, adding each world's positive gain then normalizing. -/
noncomputable def marketMap (w₀ : W) (v : W → S → Bool) (d : (S → ℝ) → S → ℝ)
    (x : PriceCube W) : PriceCube W := fun w =>
  let g := marketGain w₀ v d x
  have hg (j) : 0 ≤ g j := le_max_left _ _
  have hden : 0 < 1 + ∑ j, g j := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hg j)
  ⟨((cubeToSimplex w₀ x w : ℝ) + g w) / (1 + ∑ j, g j),
   div_nonneg (add_nonneg (cubeToSimplex w₀ x w).2.1 (hg w)) hden.le,
   (div_le_one hden).2 (add_le_add (cubeToSimplex w₀ x w).2.2
      (Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ w)))⟩

/-- Exact simultaneous clearing for arbitrary continuous holdings on finitely many securities. -/
theorem exists_clearing_distribution (w₀ : W) (v : W → S → Bool) (d : (S → ℝ) → S → ℝ)
    (hd : ∀ s, Continuous fun p => d p s) :
    ∃ μ : PriceCube W, (∑ w, (μ w : ℝ)) = 1 ∧
      ∀ w, marketProfit v d (coherentPrice v (fun j => (μ j : ℝ))) w ≤ 0 := by
  let μ (x : PriceCube W) (w : W) := (cubeToSimplex w₀ x w : ℝ)
  let p (x : PriceCube W) := coherentPrice v (μ x)
  let g := marketGain w₀ v d
  have hμ (w : W) : Continuous (fun x => μ x w) :=
    continuous_subtype_val.comp ((continuous_apply w).comp (continuous_cubeToSimplex w₀))
  have hp : Continuous p := continuous_pi fun s => continuous_finsetSum _ fun w _ =>
    (hμ w).mul continuous_const
  have hg (w : W) : Continuous fun x => g x w :=
    continuous_const.max (continuous_finsetSum _ fun s _ =>
      ((hd s).comp hp).mul (continuous_const.sub ((continuous_apply s).comp hp)))
  have hg0 (x : PriceCube W) (w : W) : 0 ≤ g x w := le_max_left _ _
  have hden (x : PriceCube W) : 0 < 1 + ∑ w, g x w :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun w _ => hg0 x w)
  have hmap : Continuous (marketMap w₀ v d) := by
    refine continuous_pi fun w => Continuous.subtype_mk ?_ _
    exact ((hμ w).add (hg w)).div (continuous_const.add (continuous_finsetSum _ fun j _ => hg j))
      fun x => (hden x).ne'
  obtain ⟨x, hx⟩ := exists_fixedPoint_pi_icc _ hmap
  let G := ∑ w, g x w
  have hxw (w : W) : (x w : ℝ) = (μ x w + g x w) / (1+G) :=
    (congrArg (fun y : PriceCube W => (y w : ℝ)) hx).symm
  have hx1 : ∑ w, (x w : ℝ) = 1 := by
    simp_rw [hxw]
    rw [← Finset.sum_div, Finset.sum_add_distrib, show ∑ w, μ x w = 1 from sum_cubeToSimplex w₀ x]
    exact div_self (hden x).ne'
  have hret := cubeToSimplex_retract w₀ hx1
  have hgfix (w : W) : g x w = (x w : ℝ) * G := by
    have h := (eq_div_iff (hden x).ne').mp (hxw w)
    dsimp only [μ] at h
    rw [hret] at h
    linarith
  have hmean := sum_marketProfit v d (μ x) (sum_cubeToSimplex w₀ x)
  have hw : ∃ w, 0 < μ x w ∧ marketProfit v d (p x) w ≤ 0 := by
    by_contra! hn
    obtain ⟨j, hj, hpos⟩ : ∃ j ∈ (univ : Finset W), 0 < μ x j := by
      by_contra! h
      have := Finset.sum_nonpos h
      linarith [show ∑ j, μ x j = 1 from sum_cubeToSimplex w₀ x]
    have ht (w : W) : 0 ≤ μ x w * marketProfit v d (p x) w := by
      rcases (cubeToSimplex w₀ x w).2.1.eq_or_lt with hz | hpos
      · change 0 ≤ (cubeToSimplex w₀ x w : ℝ) * _
        rw [← hz, zero_mul]
      · exact mul_nonneg hpos.le (hn _ hpos).le
    exact (Finset.sum_pos' (fun j _ => ht j) ⟨j, hj, mul_pos hpos (hn _ hpos)⟩).ne' hmean
  obtain ⟨w, hw, hprofit⟩ := hw
  have gz : g x w = 0 := max_eq_left hprofit
  have hxpos : 0 < (x w : ℝ) := by simpa only [μ, hret] using hw
  have hG : G = 0 := (mul_eq_zero.mp ((hgfix w).symm.trans gz)).resolve_left hxpos.ne'
  refine ⟨cubeToSimplex w₀ x, sum_cubeToSimplex w₀ x, fun j => ?_⟩
  exact (le_max_right _ _).trans ((hgfix j).trans (by rw [hG, mul_zero])).le

omit [Fintype S] [DecidableEq W] in
theorem coherentPrice_mem_Icc (v : W → S → Bool) (μ : PriceCube W) (hm : ∑ w, (μ w : ℝ) = 1)
    (s : S) : coherentPrice v (fun j => (μ j : ℝ)) s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (μ w).2.1 (Nat.cast_nonneg _), ?_⟩
  apply le_trans _ hm.le
  apply Finset.sum_le_sum
  intro w _
  cases v w s <;> simp [(μ w).2.1]

/-- Approximate clearing on a common dyadic grid, including boundary prices zero and one. -/
theorem exists_dyadic_clearing (w₀ : W) (v : W → S → Bool) (d : (S → ℝ) → S → ℝ)
    (hd : ∀ s, Continuous fun p => d p s) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (a : S → ℕ), (∀ s, a s ≤ 2^k) ∧
      ∀ w, marketProfit v d (fun s => (a s : ℝ) / 2^k) w ≤ ε := by
  obtain ⟨μ, hm, hclear⟩ := exists_clearing_distribution w₀ v d hd
  let p := coherentPrice v (fun j => (μ j : ℝ))
  let a (k : ℕ) (s : S) := ⌊p s * (2:ℝ)^k⌋₊
  have hi (s) : p s ∈ Set.Icc (0:ℝ) 1 := coherentPrice_mem_Icc v μ hm s
  have lim : Tendsto (fun k s => (a k s : ℝ) / 2^k) atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro s
    exact (tendsto_nat_floor_mul_div_atTop (hi s).1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hcont (w : W) : Continuous fun p => marketProfit v d p w :=
    continuous_finsetSum _ fun s _ => (hd s).mul (continuous_const.sub (continuous_apply s))
  have hev (w : W) := ((hcont w).continuousAt.tendsto.comp lim).eventually
    (gt_mem_nhds ((hclear w).trans_lt hε))
  obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr hev).exists
  refine ⟨k, a k, fun s => ?_, fun w => (hk w).le⟩
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_left (by positivity) (hi s).2

namespace PriceExpr

/-- Evaluating the same price expression over real and rational prices commutes with casting. -/
theorem cast_value {Atom : Type} (e : PriceExpr Atom) (n : ℕ) (p : ℕ → Sent Atom → ℚ) :
    ((e.value n p : ℚ) : ℝ) = e.value n (fun j s => (p j s : ℝ)) := by
  unfold value
  rw [map_run (fun x : ℚ => (x:ℝ)) _ _ _ _ _
    (fun x : ℝ => (max 1 x)⁻¹)
    (fun i (y x : ℝ) => if i=0 then y+x else if i=1 then y-x else if i=2 then y*x else max y x)]
  · simp [Function.comp_def]
  · intro x
    push_cast
    rfl
  · intro i x y
    split_ifs <;> push_cast <;> rfl

/-- The current price dependence is continuous, even at the clipping threshold. -/
theorem continuous_value {X Atom : Type} [TopologicalSpace X] (e : PriceExpr Atom) (n : ℕ)
    (p : X → ℕ → Sent Atom → ℝ) (hp : ∀ j s, Continuous fun x => p x j s) :
    Continuous fun x => e.value n (p x) := by
  let l (c : ℕ × ℕ × ℕ) := ContinuousMap.const X (((c.1:ℝ)-c.2.1)/(c.2.2+1:ℕ))
  let q (t : ℕ × Sent Atom) : C(X,ℝ) := ⟨_,hp (min t.1 n) t.2⟩
  let u (f : C(X,ℝ)) : C(X,ℝ) := ⟨fun x => (max 1 (f x))⁻¹,
    (continuous_const.max f.continuous).inv₀ fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'⟩
  let b (i : Fin 5) (y x : C(X,ℝ)) : C(X,ℝ) :=
    if i=0 then y+x else if i=1 then y-x else if i=2 then y*x else y⊔x
  let F := run (0 : C(X,ℝ)) l q u b e
  refine F.continuous.congr fun t => ?_
  apply map_run (fun f : C(X,ℝ) => f t) _ _ _ _ _ _ _ _ _ e
  · intro x; rfl
  · intro i y x
    dsimp [b]
    split_ifs <;> rfl

theorem computable_value {X Atom : Type} [Primcodable X] [Primcodable Atom]
    {e : X → PriceExpr Atom} (he : Computable e) {n : X → ℕ} (hn : Computable n)
    {p : X → ℕ → Sent Atom → ℚ} (hp : Computable fun t : X × ℕ × Sent Atom => p t.1 t.2.1 t.2.2) :
    Computable fun x => (e x).value (n x) (p x) := by
  have hs : Computable₂ (fun x y : ℚ => x-y) :=
    (Fraction.computable_add.comp Computable.fst (Fraction.computable_neg.comp Computable.snd)).of_eq
      fun _ => (sub_eq_add_neg ..).symm
  have hmax : Computable₂ (max : ℚ → ℚ → ℚ) :=
    (Primrec.ite (Fraction.primrec_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to_comp.of_eq
      fun x => by simp [max_def]
  have hdiv : Computable₂ (fun x y : ℚ => x/y) :=
    (Fraction.computable_mul.comp Computable.fst (Fraction.computable_inv.comp Computable.snd)).of_eq
      fun _ => (div_eq_mul_inv ..).symm
  unfold value run
  computable_tac [Fraction.computable_natCast, Fraction.computable_inv,
    Fraction.computable_add, Fraction.computable_mul]

end PriceExpr

/-- Common dyadic denominator exponent and the numerators in security order. -/
abbrev DyadicGrid := ℕ × List ℕ

def gridPrice (q : DyadicGrid) (i : ℕ) : Fraction :=
  (min (q.2.getD i 0) (2^q.1), 0, 2^q.1 - 1)

theorem gridPrice_mem_Icc (q : DyadicGrid) (i : ℕ) : (gridPrice q i).val ∈ Set.Icc (0:ℚ) 1 := by
  have hd : 0 < 2^q.1 := by positivity
  simp only [gridPrice, Fraction.val, Fraction.den, Nat.sub_add_cancel hd, Nat.cast_zero, sub_zero,
    Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast min_le_right _ _)⟩

variable {X : Type}

/-- A finite market with variable numbers of securities and worlds. The holdings evaluator
returns a rational share count for each security after observing the candidate grid. -/
structure FiniteMarket (X : Type) where
  day : X → ℕ
  securities : X → ℕ
  worlds : X → ℕ
  payout : X → ℕ → ℕ → Bool
  holdings : X → DyadicGrid → ℕ → Fraction

namespace FiniteMarket

def profit (M : FiniteMarket X) (x : X) (q : DyadicGrid) (w : ℕ) : Fraction :=
  ((List.range (M.securities x)).map fun i => Fraction.times (M.holdings x q i)
    (Fraction.plus ((M.payout x w i).toNat, 0, 0) (Fraction.neg (gridPrice q i)))).foldr
      Fraction.plus (0,0,0)

theorem profit_val (M : FiniteMarket X) (x : X) (q : DyadicGrid) (w : ℕ) :
    (M.profit x q w).val = ∑ i ∈ range (M.securities x), (M.holdings x q i).val *
      ((M.payout x w i).toNat - (gridPrice q i).val) := by
  have fold (l : List Fraction) : (l.foldr Fraction.plus (0,0,0)).val = (l.map Fraction.val).sum := by
    induction l with
    | nil => simp [Fraction.val, Fraction.den]
    | cons a l ih => simp [ih]
  rw [profit, fold, List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
  have hval (n : ℕ) : Fraction.val (n,0,0) = n := by simp [Fraction.val, Fraction.den]
  simp [hval, sub_eq_add_neg, show (List.range (M.securities x)).toFinset = range (M.securities x) by ext; simp]

def test (M : FiniteMarket X) (x : X) (q : DyadicGrid) : Bool :=
  (List.range (M.worlds x)).all fun w =>
    Fraction.leTest (M.profit x q w) (1,0,2^(M.day x+1)-1)

theorem test_iff (M : FiniteMarket X) (x : X) (q : DyadicGrid) : M.test x q = true ↔
    ∀ w < M.worlds x, (M.profit x q w).val ≤ (2:ℚ)⁻¹^(M.day x+1) := by
  have hp : 0 < 2^(M.day x+1) := by positivity
  simp [test, Fraction.val, Fraction.den, Nat.sub_add_cancel hp, inv_pow, one_div]

/-- The evaluator on dyadic inputs is the restriction of a continuous finite-dimensional demand. -/
def ContinuousDemand (M : FiniteMarket X) : Prop :=
  ∀ x, ∃ d : (Fin (M.securities x) → ℝ) → Fin (M.securities x) → ℝ,
    (∀ i, Continuous fun p => d p i) ∧ ∀ q (i : Fin (M.securities x)), ((M.holdings x q i).val : ℝ) =
      d (fun j => ((gridPrice q j).val : ℝ)) i

theorem exists_grid (M : FiniteMarket X) (hc : M.ContinuousDemand) (x : X) :
    ∃ q, M.test x q = true := by
  obtain ⟨d, hd, hv⟩ := hc x
  by_cases hW : M.worlds x = 0
  · exact ⟨(0,[]), (M.test_iff _ _).2 (by simp [hW])⟩
  let v (w : Fin (M.worlds x)) (i : Fin (M.securities x)) := M.payout x w i
  obtain ⟨k, a, ha, hw⟩ := exists_dyadic_clearing (⟨0, Nat.pos_of_ne_zero hW⟩ : Fin (M.worlds x))
    v d hd ((2:ℝ)⁻¹^(M.day x+1)) (by positivity)
  let q : DyadicGrid := (k,List.ofFn a)
  have he (i : Fin (M.securities x)) : ((gridPrice q i).val : ℝ) = (a i : ℝ) / 2^k := by
    have hp : 0 < 2^k := by positivity
    simp [q, gridPrice, min_eq_left (ha i), Fraction.val, Fraction.den, Nat.sub_add_cancel hp]
  refine ⟨q, (M.test_iff x q).2 fun w h => ?_⟩
  rw [profit_val, ← Fin.sum_univ_eq_sum_range]
  apply Rat.cast_le (K := ℝ) |>.mp
  push_cast
  simpa only [marketProfit, v, hv, he] using hw ⟨w,h⟩

/-- The effective operations needed to check one candidate grid. -/
structure Effective [Primcodable X] (M : FiniteMarket X) : Prop where
  day : Computable M.day
  securities : Computable M.securities
  worlds : Computable M.worlds
  payout : Computable fun t : X × ℕ × ℕ => M.payout t.1 t.2.1 t.2.2
  holdings : Computable fun t : X × DyadicGrid × ℕ => M.holdings t.1 t.2.1 t.2.2

theorem computable_test [Primcodable X] {M : FiniteMarket X} (h : M.Effective) :
    Computable₂ M.test := by
  have ⟨hd, hs, hw, hp, hh⟩ := h
  have hplus : Primrec₂ Fraction.plus := by unfold Fraction.plus Fraction.den; primrec_tac
  have hneg : Primrec Fraction.neg := by unfold Fraction.neg; primrec_tac
  have htimes : Primrec₂ Fraction.times := by unfold Fraction.times Fraction.den; primrec_tac
  have hle : Primrec₂ Fraction.leTest := by unfold Fraction.leTest Fraction.den; primrec_tac
  have hg : Primrec₂ gridPrice := by unfold gridPrice; primrec_tac
  have hprofit : Computable fun t : X × DyadicGrid × ℕ => M.profit t.1 t.2.1 t.2.2 := by
    unfold profit
    computable_tac [hplus.to_comp, hneg.to_comp, htimes.to_comp, hg.to_comp]
  unfold test
  computable_tac [hle.to_comp]

end FiniteMarket

open Encodable

private def gridSearch (M : FiniteMarket X) (x : X) : Part ℕ :=
  Nat.rfind fun j => Part.some (M.test x ((decode (α := DyadicGrid) j).getD (0,[])))

private theorem gridSearch_dom (M : FiniteMarket X) (hc : M.ContinuousDemand) (x : X) :
    (gridSearch M x).Dom := by
  obtain ⟨q, h⟩ := M.exists_grid hc x
  apply Nat.rfind_dom.mpr
  refine ⟨encode q, ?_, fun _ => trivial⟩
  rw [encodek]
  exact Part.mem_some_iff.mpr h.symm

/-- Enumerate rational grids until every world's liquidation value is within the day's tolerance. -/
def marketMaker (M : FiniteMarket X) (hc : M.ContinuousDemand) (x : X) : DyadicGrid :=
  (decode ((gridSearch M x).get (gridSearch_dom M hc x))).getD (0,[])

theorem marketMaker_clears (M : FiniteMarket X) (hc : M.ContinuousDemand) (x : X) :
    ∀ w < M.worlds x, (M.profit x (marketMaker M hc x) w).val ≤ (2:ℚ)⁻¹^(M.day x+1) := by
  apply (M.test_iff _ _).mp
  have h := Nat.rfind_spec (p := fun j => Part.some (M.test x ((decode j).getD (0,[]))))
    (Part.get_mem (gridSearch_dom M hc x))
  exact (Part.mem_some_iff.mp h).symm

theorem computable_marketMaker [Primcodable X] (M : FiniteMarket X) (hc : M.ContinuousDemand)
    (h : M.Effective) : Computable (marketMaker M hc) := by
  have ht := M.computable_test h
  have hp : Computable₂ fun x j => M.test x ((decode (α := DyadicGrid) j).getD (0,[])) := by
    computable_tac
  have hs := (Partrec.rfind (p := fun x j => Part.some (M.test x ((decode j).getD (0,[])))) hp.partrec).of_eq_tot fun x => Part.get_mem (gridSearch_dom M hc x)
  unfold marketMaker
  computable_tac

variable {Atom : Type}

abbrev PriceTable (Atom : Type) := List (Sent Atom × ℚ)
abbrev PriceHistory (Atom : Type) := List (PriceTable Atom)

/-- Finite table with price zero outside its quoted securities. -/
def tablePrice [DecidableEq Atom] (t : PriceTable Atom) (s : Sent Atom) : ℚ :=
  t.foldr (fun a q => if a.1 = s then a.2 else q) 0

def pastPrice [DecidableEq Atom] (h : PriceHistory Atom) (j : ℕ) (s : Sent Atom) : ℚ :=
  tablePrice (h.getD j []) s

/-- Securities whose current or historical prices can enter a portfolio. -/
def tradeScope (τ : Trade Atom) : List (Sent Atom) :=
  τ.flatMap fun t => t.1 :: t.2.filterMap (Sum.elim (fun _ => none) (Sum.elim (fun q => some q.2) (fun _ => none)))

/-- A dated order book contains the list of quoted securities, the admissible worlds,
the previous price tables, and the net order. -/
abbrev OrderBook (Atom : Type) :=
  List (Sent Atom) × List (List Atom) × PriceHistory Atom × Trade Atom

namespace OrderBook

abbrev quoted (book : OrderBook Atom) := book.1
abbrev worlds (book : OrderBook Atom) := book.2.1
abbrev history (book : OrderBook Atom) := book.2.2.1
abbrev orders (book : OrderBook Atom) := book.2.2.2

variable [DecidableEq Atom]

def mark {R : Type} [Zero R] (book : OrderBook Atom) (v : ℕ → R) (s : Sent Atom) : R :=
  let i := book.quoted.idxOf s
  if i < book.quoted.length then v i else 0

def price {R : Type} [Field R] [CharZero R] (book : OrderBook Atom) (v : ℕ → R)
    (j : ℕ) (s : Sent Atom) : R :=
  if j = book.history.length then mark book v s else (pastPrice book.history j s : R)

def shares {R : Type} [Field R] [LinearOrder R] [CharZero R] (book : OrderBook Atom)
    (v : ℕ → R) (i : ℕ) : R :=
  (book.orders.map (fun t => if book.quoted.idxOf t.1 = i then
    t.2.value book.history.length (price book v) else 0)).sum

def finiteMarket (Atom : Type) [DecidableEq Atom] : FiniteMarket (OrderBook Atom) where
  day b := b.history.length
  securities b := b.quoted.length
  worlds b := b.worlds.length
  payout b w i := (b.quoted.getD i .bot).eval fun a => decide (a ∈ b.worlds.getD w [])
  holdings b q i := Fraction.ofRat (shares b (fun j => (gridPrice q j).val) i)

theorem continuousDemand : (finiteMarket Atom).ContinuousDemand := by
  intro book
  dsimp only [finiteMarket]
  let extend (v : Fin book.quoted.length → ℝ) (j : ℕ) := if h : j < book.quoted.length then v ⟨j,h⟩ else 0
  refine ⟨fun v i => shares book (extend v) i, fun i => ?_, fun q i => ?_⟩
  · have hp (j : ℕ) (s : Sent Atom) : Continuous fun v => price book (extend v) j s := by
      by_cases hj : j = book.history.length <;> by_cases hs : book.quoted.idxOf s < book.quoted.length <;>
        simp only [price, mark, extend, hj, hs, ↓reduceIte, ↓reduceDIte] <;>
        first | exact continuous_const | exact continuous_apply _
    unfold shares
    induction book.orders with
    | nil => exact continuous_const
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases he : book.quoted.idxOf a.1 = i
      · simp only [he, ↓reduceIte]
        apply Continuous.add
        · exact PriceExpr.continuous_value a.2 _ _ hp
        · exact ih
      · simpa only [he, ↓reduceIte, zero_add] using ih
  · simp only [Fraction.val_ofRat]
    have hprice (j : ℕ) (s : Sent Atom) :
        ((price book (fun j => (gridPrice q j).val) j s : ℚ) : ℝ) =
        price book (extend fun j => ((gridPrice q j).val : ℝ)) j s := by
      by_cases hj : j = book.history.length <;> by_cases hs : book.quoted.idxOf s < book.quoted.length <;>
        simp [price, mark, extend, hj, hs]
    unfold shares
    induction book.orders with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
      split_ifs <;> simp [PriceExpr.cast_value, hprice]

theorem effective [Primcodable Atom] : (finiteMarket Atom).Effective := by
  constructor
  · change Computable fun b : OrderBook Atom => b.history.length
    computable_tac
  · change Computable fun b : OrderBook Atom => b.quoted.length
    computable_tac
  · change Computable fun b : OrderBook Atom => b.worlds.length
    computable_tac
  · apply Primrec.to_comp
    apply Sent.primrec_eval (by change Primrec fun t : OrderBook Atom × ℕ × ℕ =>
                                         t.1.quoted.getD t.2.2 .bot
                                primrec_tac)
    have hm : PrimrecRel fun (v : List Atom) a => a ∈ v := Primrec.eq.exists_mem_list.of_eq (by simp)
    apply hm.decide.comp _ Primrec.snd
    primrec_tac
  · change Computable fun t : OrderBook Atom × DyadicGrid × ℕ =>
      Fraction.ofRat (shares t.1 (fun j => (gridPrice t.2.1 j).val) t.2.2)
    have ht : Computable₂ (tablePrice (Atom := Atom)) := by unfold tablePrice; computable_tac
    have hg : Primrec₂ gridPrice := by unfold gridPrice; primrec_tac
    have he : Computable fun t : ((OrderBook Atom × DyadicGrid × ℕ) × (Sent Atom × PriceExpr Atom)) =>
        t.2.2.value t.1.1.history.length (price t.1.1 (fun j => (gridPrice t.1.2.1 j).val)) := by
      let Y := (OrderBook Atom × DyadicGrid × ℕ) × (Sent Atom × PriceExpr Atom)
      refine PriceExpr.computable_value (X := Y) (Atom := Atom)
        (e := fun t => t.2.2) (Computable.snd.comp Computable.snd)
        (n := fun t => t.1.1.history.length) ?_
        (p := fun t j s => price t.1.1 (fun i => (gridPrice t.1.2.1 i).val) j s) ?_
      · exact Computable.list_length.comp
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
            (Computable.fst.comp Computable.fst))))
      · dsimp only [Y]
        simp only [price, Rat.cast_id]
        unfold mark pastPrice
        computable_tac [hg.to_comp, Fraction.computable_val]
    unfold shares
    apply Fraction.primrec_ofRat.to_comp.comp
    simp only [List.sum_eq_foldr]
    computable_tac [Fraction.computable_add]

/-- The concrete market search for a portfolio of price expressions. -/
def clear (book : OrderBook Atom) : DyadicGrid := marketMaker (finiteMarket Atom) continuousDemand book

theorem computable_clear [Primcodable Atom] : Computable (clear (Atom := Atom)) :=
  computable_marketMaker _ continuousDemand effective

def quotes (book : OrderBook Atom) : PriceTable Atom :=
  let q := clear book
  book.quoted.map fun s => (s,mark book (fun j => (gridPrice q j).val) s)

theorem computable_quotes [Primcodable Atom] : Computable (quotes (Atom := Atom)) := by
  have hg : Primrec₂ gridPrice := by unfold gridPrice; primrec_tac
  unfold quotes mark
  computable_tac [computable_clear, hg.to_comp, Fraction.computable_val]

private theorem sum_by_security {α : Type} (l : List α) (N : ℕ) (index : α → ℕ)
    (f : α → ℚ) (v : ℕ → ℚ) (hi : ∀ t ∈ l, index t < N) :
    ∑ i ∈ range N, (l.map fun t => if index t = i then f t else 0).sum * v i =
      (l.map fun t => f t * v (index t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t ht => hi t (List.mem_cons_of_mem _ ht))]
    simp [ite_mul, Finset.mem_range.mpr (hi a List.mem_cons_self)]

theorem profit_eq_tradeValue (book : OrderBook Atom) (q : DyadicGrid) (w : ℕ)
    (hs : ∀ t ∈ book.orders, t.1 ∈ book.quoted) :
    ((finiteMarket Atom).profit book q w).val = tradeValue
      (fun a => decide (a ∈ book.worlds.getD w [])) book.history.length
      (price book (fun j => (gridPrice q j).val)) book.orders := by
  let p := fun j => (gridPrice q j).val
  let W := fun a => decide (a ∈ book.worlds.getD w [])
  let n := book.history.length
  rw [FiniteMarket.profit_val]
  simp only [finiteMarket, Fraction.val_ofRat, shares]
  rw [sum_by_security (hi := fun t ht => List.idxOf_lt_length_of_mem (hs t ht))]
  unfold tradeValue
  congr 1
  apply List.map_congr_left
  intro t ht
  rcases t with ⟨s,e⟩
  have h := hs _ ht
  simp [List.getD_eq_getElem?_getD, price, mark, List.idxOf_lt_length_of_mem h]

private theorem tablePrice_map (ss : List (Sent Atom)) (p : Sent Atom → ℚ) (s : Sent Atom) :
    tablePrice (ss.map fun a => (a,p a)) s = if s ∈ ss then p s else 0 := by
  induction ss with
  | nil => simp [tablePrice]
  | cons a l ih =>
    by_cases h : a=s
    · subst a; simp [tablePrice]
    · simp [tablePrice, h, Ne.symm h] at ih ⊢
      exact ih

theorem tablePrice_quotes (book : OrderBook Atom) (s : Sent Atom) :
    tablePrice book.quotes s = mark book (fun i => (gridPrice book.clear i).val) s := by
  rw [quotes, tablePrice_map]
  by_cases hs : s ∈ book.quoted
  · simp [hs]
  · simp [hs, mark]

theorem clears_orders (book : OrderBook Atom) (v : List Atom) (hv : v ∈ book.worlds)
    (hs : ∀ t ∈ book.orders, t.1 ∈ book.quoted) :
    tradeValue (fun a => decide (a ∈ v)) book.history.length
      (price book (fun i => (gridPrice book.clear i).val)) book.orders ≤ (2:ℚ)⁻¹^(book.history.length+1) := by
  have H := marketMaker_clears (finiteMarket Atom) continuousDemand book
    _ (List.idxOf_lt_length_of_mem hv)
  rw [profit_eq_tradeValue _ _ _ hs] at H
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_idxOf hv, Option.getD_some, clear, show (finiteMarket Atom).day book = book.history.length from rfl] using H

end OrderBook

end SOA.Agency.LogicalInduction
