import SOA.Agency.LogicalInduction.Properties
import SOA.Agency.ReflectiveOracle.Machine
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-!
# Calibration, limiting probabilities and diagonal forecasts

The product of the closed price intervals contains a cluster point. Portfolios with
identical liquidation values in every remaining world give the limiting probability laws.
For execution atoms, settling a trace determines its limiting price, including when the
program inspected the price of its own output on an earlier date.

For price-dependent weights of divergent total mass, the empirical bias returns arbitrarily
close to zero. Feedback by the next sampled date gives convergence. A canonical-market
diagonal example separates these conclusions even for constant weights.

## Main definitions

* `CoherentProbability` gives the Boolean probability laws on sentences.
* `Calibration.ExpressibleWeight` represents unary price filters by trading expressions.

## Main results

* Every price cluster point is coherent. Halting computations and fixed-day diagonal forecasts
  have the limiting prices certified by their traces.
* Expressible weights give recurring unbiasedness. Causal feedback on a recognizable
  schedule gives convergence, with an interior-interval example for the canonical market.

## References

* S. Garrabrant et al., [Logical Induction](https://arxiv.org/abs/1609.03543),
  §§4.1 and 4.3, especially Theorems 4.3.3, 4.3.6 and 4.3.8 and Appendix D.5.
  The trading language here uses primitive recursive traders.
* B. Fallenstein, J. Taylor and P. Christiano,
  [Reflective Oracles](https://arxiv.org/abs/1508.04145), §2.
-/

namespace SOA.Agency.LogicalInduction

open Filter Finset _root_.Topology Encodable SOA.Solomonoff
open Nat.Partrec (Code)

variable {Atom : Type} [Primcodable Atom] {D : ℕ → List (Sent Atom)} {P : ℕ → Sent Atom → ℚ}

/-- A probability valuation on sentences, respecting every implication entailed at a finite
deduction stage. In particular equivalent sentences have equal probability. -/
structure CoherentProbability (D : ℕ → List (Sent Atom)) (μ : Sent Atom → ℝ) : Prop where
  bounds (s) : μ s ∈ Set.Icc 0 1
  bot : μ .bot = 0
  compl (s) : μ (.not s) = 1 - μ s
  add (s t) : μ (.or s t) + μ (.and s t) = μ s + μ t
  provable (s) : (∃ n, s ∈ D n) → μ s = 1
  mono (s t) : (∃ n, ∀ w, IsWorld D n w → s.eval w = true → t.eval w = true) → μ s ≤ μ t

omit [Primcodable Atom] in
theorem CoherentProbability.le_of_provable_imp {μ : Sent Atom → ℝ} (h : CoherentProbability D μ)
    {s t : Sent Atom} (hp : ∃ n, .imp s t ∈ D n) : μ s ≤ μ t := by
  obtain ⟨n,hn⟩ := hp
  apply h.mono s t ⟨n,?_⟩
  intro w hw hs
  simpa [Sent.eval,hs] using hw _ (mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩)

omit [Primcodable Atom] in
/-- Events that cannot occur together in any world remaining at a finite stage have
additive probabilities. Iteration gives additivity for finite disjoint families. -/
theorem CoherentProbability.add_of_disjoint {μ : Sent Atom → ℝ} (h : CoherentProbability D μ)
    {s t : Sent Atom} (hd : ∃ n, ∀ w, IsWorld D n w → ¬(s.eval w = true ∧ t.eval w = true)) :
    μ (.or s t) = μ s + μ t := by
  obtain ⟨n,hn⟩ := hd
  have hz := h.mono (.and s t) .bot ⟨n,fun w hw hs =>
    (hn w hw (by simpa [Sent.eval] using hs)).elim⟩
  rw [h.bot] at hz
  linarith [h.add s t,(h.bounds (.and s t)).1]

/-- Tychonoff compactness for the product of the closed price intervals. -/
theorem exists_price_clusterPt (hLI : IsLogicalInductor D P) :
    ∃ μ, ClusterPt μ (map (fun n s => (P n s : ℝ)) atTop) := by
  let K := Set.univ.pi (fun _ : Sent Atom => Set.Icc (0:ℝ) 1)
  have hc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨μ,_,hμ⟩ := hc.exists_clusterPt (f := map (fun n s => (P n s : ℝ)) atTop)
    (le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall fun n s _ => by
      change (0:ℝ) ≤ (P n s : ℝ) ∧ (P n s : ℝ) ≤ 1
      exact ⟨by exact_mod_cast (hLI.1 n s).1, by exact_mod_cast (hLI.1 n s).2⟩)))
  exact ⟨μ,hμ⟩

private abbrev quoteOp (n : ℕ) (s : Sent Atom) :
    (ℕ × ℕ × ℕ) ⊕ ((ℕ × Sent Atom) ⊕ Fin 5) := .inr (.inl (n,s))

private abbrev binaryOp (i : Fin 5) : (ℕ × ℕ × ℕ) ⊕ ((ℕ × Sent Atom) ⊕ Fin 5) := .inr (.inr i)

/-- Once the world set entails `s → t`, the remaining security pays the difference
between the two indicators. Trade the three legs in proportion to the price discrepancy. -/
private theorem tendsto_entailment_gap (hcons : Consistent D) (hLI : IsLogicalInductor D P)
    {s t : Sent Atom} {k : ℕ} (H : ∀ w, IsWorld D k w → s.eval w = true → t.eval w = true) :
    Tendsto (fun n => (P n t : ℝ) - P n s - P n (.and t (.not s))) atTop (𝓝 0) := by
  let u := Sent.and t (.not s)
  let e (n : ℕ) : PriceExpr Atom := [quoteOp n t, quoteOp n s,binaryOp 1,quoteOp n u,binaryOp 1]
  let neg (n : ℕ) : PriceExpr Atom := .inl (0,0,0) :: e n ++ [binaryOp 1]
  let T (n : ℕ) : Trade Atom := if k ≤ n then [(s,e n),(u,e n),(t,neg n)] else []
  let g (n : ℕ) := if k ≤ n then P n t - P n s - P n u else 0
  have hT : Primrec T := by unfold T e neg; primrec_tac
  have hl := tendsto_gain_zero hcons hLI hT (fun j => g j ^ 2) (fun _ => sq_nonneg _) (by
    intro n w hw j hj
    by_cases hk : k ≤ j
    · have he := H w (hw.anti (hk.trans hj))
      cases hs : s.eval w <;> cases ht : t.eval w <;>
        first | exact False.elim (Bool.noConfusion ((he hs).symm.trans ht)) |
          (norm_num [T,hk,e,neg,g,tradeValue,PriceExpr.value,PriceExpr.run,u,Sent.eval,hs,ht]; ring)
    · simp [T,g,hk,tradeValue])
  have hlim : Tendsto (fun n => (g n : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hl
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [g,hn,u]

/-- Every cluster point satisfies the probability calculus, even for a deductive process
that enumerates only a generating set of assertions. -/
theorem coherentProbability_of_clusterPt (hcons : Consistent D) (hLI : IsLogicalInductor D P)
    {μ : Sent Atom → ℝ} (hμ : ClusterPt μ (map (fun n s => (P n s : ℝ)) atTop)) :
    CoherentProbability D μ := by
  obtain ⟨N,hN,hl⟩ := (show MapClusterPt μ atTop (fun n s => (P n s : ℝ)) from hμ).tendsto_subseq
  have lim (s : Sent Atom) : Tendsto (fun j => (P (N j) s : ℝ)) atTop (𝓝 (μ s)) :=
    (continuous_apply s).continuousAt.tendsto.comp hl
  have bound (s : Sent Atom) : μ s ∈ Set.Icc 0 1 := isClosed_Icc.mem_of_tendsto (lim s)
    (Eventually.of_forall fun n => ⟨by exact_mod_cast (hLI.1 (N n) s).1,
      by exact_mod_cast (hLI.1 (N n) s).2⟩)
  refine ⟨bound,?_,?_,?_,?_,?_⟩
  · let T (_ : ℕ) : Trade Atom := [(.bot,[.inl (0,1,0)])]
    have hz := tendsto_gain_zero hcons hLI (Primrec.const (T 0)) (fun j => P j .bot)
      (fun j => (hLI.1 j _).1) (by
        intros; simp [T,tradeValue,PriceExpr.value,PriceExpr.run,Sent.eval])
    exact tendsto_nhds_unique (lim .bot) (hz.comp hN.tendsto_atTop)
  · intro s
    have h := tendsto_nhds_unique ((lim s).add (lim (.not s)))
      (((coherence_not_and_or hcons hLI s .bot).1).comp hN.tendsto_atTop)
    linarith
  · intro s t
    have h := tendsto_nhds_unique ((((lim (.or s t)).add (lim (.and s t))).sub (lim s)).sub (lim t))
      (((coherence_not_and_or hcons hLI s t).2).comp hN.tendsto_atTop)
    linarith
  · intro s hs
    exact tendsto_nhds_unique (lim s) ((tendsto_one_of_provable hcons hLI hs).comp hN.tendsto_atTop)
  · rintro s t ⟨k,hk⟩
    have h := tendsto_nhds_unique (((lim t).sub (lim s)).sub (lim (.and t (.not s))))
      ((tendsto_entailment_gap hcons hLI hk).comp hN.tendsto_atTop)
    linarith [(bound (.and t (.not s))).1]

/-- Every consistent logical inductor has a coherent finitely additive cluster valuation. -/
theorem exists_coherent_price_clusterPt (hcons : Consistent D) (hLI : IsLogicalInductor D P) :
    ∃ μ, ClusterPt μ (map (fun n s => (P n s : ℝ)) atTop) ∧ CoherentProbability D μ := by
  obtain ⟨μ,hμ⟩ := exists_price_clusterPt hLI
  exact ⟨μ,hμ,coherentProbability_of_clusterPt hcons hLI hμ⟩

omit [Primcodable Atom] in
theorem CoherentProbability.eq_of_equiv {μ : Sent Atom → ℝ} (h : CoherentProbability D μ)
    {s t : Sent Atom} (he : ∃ n, ∀ w, IsWorld D n w → s.eval w = t.eval w) : μ s = μ t := by
  obtain ⟨n,hn⟩ := he
  exact le_antisymm (h.mono _ _ ⟨n,fun w hw hs => (hn w hw).symm.trans hs⟩)
    (h.mono _ _ ⟨n,fun w hw ht => (hn w hw).trans ht⟩)

omit [Primcodable Atom] in
theorem CoherentProbability.top {μ : Sent Atom → ℝ} (h : CoherentProbability D μ) :
    μ (.not .bot) = 1 := by simp [h.compl,h.bot]

omit [Primcodable Atom] in
theorem CoherentProbability.eq_zero_of_disprovable {μ : Sent Atom → ℝ}
    (h : CoherentProbability D μ) {s : Sent Atom} (hs : ∃ n, .not s ∈ D n) : μ s = 0 := by
  linarith [h.compl s,h.provable _ hs]

theorem tendsto_zero_of_disprovable (hcons : Consistent D) (hLI : IsLogicalInductor D P)
    {s : Sent Atom} (hs : ∃ n, .not s ∈ D n) : Tendsto (fun n => (P n s : ℝ)) atTop (𝓝 0) := by
  simpa using ((coherence_not_and_or hcons hLI s .bot).1).sub (tendsto_one_of_provable hcons hLI hs)

/-- Every halting oracle-free computation receives asymptotically correct prices for
its actual output and for every incompatible output. -/
theorem halting_limit_coherence {P : ℕ → Sent EvalAtom → ℚ} (hLI : IsLogicalInductor D_eval P)
    {c : Code} {x y : ℕ} (hc : y ∈ c.eval x) :
    Tendsto (fun n => (P n (.atom (c,x,y)) : ℝ)) atTop (𝓝 1) ∧
    ∀ z ≠ y, Tendsto (fun n => (P n (.atom (c,x,z)) : ℝ)) atTop (𝓝 0) := by
  refine ⟨tendsto_one_of_provable consistent_D_eval hLI (provable_eval_output hc),fun z hz => ?_⟩
  exact tendsto_zero_of_disprovable consistent_D_eval hLI (disprovable_other_eval_output hc hz.symm)

/-- For a machine that returns a Boolean halt command before requesting a draw, the
limiting price of its acceptance atom agrees with an oracle reflective on this query at any
threshold strictly between zero and one.
The same bounded execution witnesses both the oracle inequality and the deductive trace. -/
theorem halting_limit_eq_reflective_query {P : ℕ → Sent EvalAtom → ℚ}
    (hLI : IsLogicalInductor D_eval P) {O : Query → ℝ} {M : Code} {x : ℕ} {b : Bool}
    {t : RatThresh} (ht0 : 0 < threshVal t) (ht1 : threshVal t < 1)
    (hO : IsReflectiveOracleOn {⟨M,x,t⟩} O)
    (hh : encode (OracleCmd.halt b) ∈ M.eval (encode (x, ([] : List Bool)))) :
    Tendsto (fun n => (P n (.atom (M, encode (x, ([] : List Bool)),
      encode (OracleCmd.halt true))) : ℝ))
      atTop (𝓝 (O ⟨M,x,t⟩)) := by
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp hh
  have hstep : M.evaln (k+1) (encode (x, ([] : List Bool))) = some (encode (OracleCmd.halt b)) :=
    Code.evaln_mono k.le_succ hk
  have hd : (M.evaln (k+1) (encode (x, ([] : List Bool))) >>= decode (α := OracleCmd)) =
      some (OracleCmd.halt b) := by rw [hstep]; exact encodek (OracleCmd.halt b)
  have hm := halting_limit_coherence hLI hh
  cases b with
  | false =>
    have h : 1 ≤ rejectProb M x O := (show haltProbFalse M x O (k+1) = 1 by
      simp only [haltProbFalse,evalTree_succ,hd]).ge.trans
        (le_ciSup (bddAbove_haltProbFalse M x O) _)
    have hq : O ⟨M,x,t⟩ = 0 := hO.lt_imp_zero (Set.mem_singleton _) (by
      change 1 - threshVal t < rejectProb M x O
      linarith)
    rw [hq]
    exact hm.2 _ (fun he => OracleCmd.halt.inj (encode_injective he) |> Bool.noConfusion)
  | true =>
    have h : 1 ≤ acceptProb M x O := (show haltProbTrue M x O (k+1) = 1 by
      simp only [haltProbTrue,evalTree_succ,hd]).ge.trans (le_ciSup (bddAbove_haltProbTrue M x O) _)
    have hq : O ⟨M,x,t⟩ = 1 := hO.gt_imp_one (Set.mem_singleton _) (by
      change threshVal t < acceptProb M x O
      linarith)
    rw [hq]
    exact hm.1

/-- A Kleene fixed point commits to the below-half threshold decision about its own day-`day`
forecast. The canonical market eventually prices the resulting trace. -/
theorem fixed_day_diagonal_limit (day : ℕ) :
    let P := logicalInductor D_eval
    ∃ c : Code, let s : Sent EvalAtom := .atom (c,0,1)
      let b := decide (P day s < 1/2)
      c.eval 0 = Part.some b.toNat ∧
      Tendsto (fun n => (P n s : ℝ)) atTop (𝓝 (b.toNat : ℝ)) := by
  intro P
  let run (c : Code) (_ : ℕ) := (decide (P day (.atom (c,0,1)) < 1/2)).toNat
  have hr : Computable₂ run := by
    unfold run P
    simp only [lt_iff_not_ge]
    have hle := Fraction.primrec_le.decide.to_comp
    computable_tac [computable_logicalInductor primrec_D_eval, Sent.primrec_atom.to_comp]
  obtain ⟨c,hc⟩ := Code.fixed_point₂ hr.partrec₂
  refine ⟨c,congrFun hc 0,?_⟩
  have h := halting_limit_coherence (isLogicalInductor_logicalInductor D_eval)
    (c := c) (x := 0) (y := run c 0) (by rw [congrFun hc]; exact Part.mem_some _)
  dsimp only [run] at h
  cases hb : decide (P day (.atom (c,0,1)) < 1/2) <;>
    rw [hb] at h <;>
      simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at h ⊢
  · exact h.2 1 (by decide)
  · exact h.1

/-- Even pointwise limits of deterministic answers cannot solve the instantaneous
reflective liar query. Its reflective probability is exactly one half. -/
theorem reflective_liar_no_deterministic_limit {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    O liarQuery = 1/2 ∧ ∀ d : ℕ → Bool,
      ¬ Tendsto (fun n => ((d n).toNat : ℝ)) atTop (𝓝 (O liarQuery)) := by
  refine ⟨reflective_liar_eq_half hO,fun d h => ?_⟩
  rw [reflective_liar_eq_half hO] at h
  have he := h.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)
    (by norm_num : (1:ℝ)/2 < 3/4))
  obtain ⟨n,hn⟩ := he.exists
  cases hd : d n <;> norm_num [hd,Set.mem_Ioo] at hn

namespace Calibration

private def blockTotal (c : Code) (k : ℕ) : ℚ :=
  ((List.range (15*16^k)).map fun i =>
    logicalInductor D_eval (16^k+i) (.atom (c,k,1))).sum

private theorem computable_blockTotal : Computable₂ blockTotal := by
  unfold blockTotal
  simp only [List.sum_eq_foldr]
  computable_tac [Fraction.computable_add,computable_logicalInductor primrec_D_eval,
    Sent.primrec_atom.to_comp]

/-- In each geometric block, every forecast concerns the same eventually decided atom.
The program returns true exactly when the mean of its own forecasts is below one half. -/
private theorem diagonal_blocks :
    ∃ (φ : ℕ → Sent EvalAtom) (bit : ℕ → Bool), Primrec φ ∧
      (∀ j, ∃ n, decidedAt D_eval (φ j) n = true) ∧ ∀ k,
      let m := 16^k
      let total := ∑ i ∈ range (15*m), logicalInductor D_eval (m+i) (φ (m+i))
      (∀ i < 15*m, (φ (m+i)).eval trueVal = bit k) ∧
      (bit k = true ↔ total < (15*m : ℕ)/ (2:ℚ)) := by
  let out (c : Code) (k : ℕ) := decide (¬ ((15*16^k : ℕ) : ℚ) * (1/2) ≤ blockTotal c k)
  have hrun : Computable₂ (fun c k => (out c k).toNat) := by
    unfold out
    have hle := Fraction.primrec_le.decide.to_comp
    computable_tac [computable_blockTotal,Fraction.computable_mul,Fraction.computable_natCast]
  obtain ⟨c,hc⟩ := Code.fixed_point₂ hrun.partrec₂
  let s (k : ℕ) : Sent EvalAtom := .atom (c,k,1)
  let φ (j : ℕ) := s ((j.size-1)/4)
  have ht (k : ℕ) : (s k).eval trueVal = out c k := by
    classical
    change decide (1 ∈ c.eval k) = out c k
    rw [show c.eval k = Part.some (out c k).toNat from congrFun hc k]
    cases out c k <;> simp
  refine ⟨φ,out c,by unfold φ s; primrec_tac [Sent.primrec_atom],?_,?_⟩
  · intro j
    let k := (j.size-1)/4
    have h : (out c k).toNat ∈ c.eval k := by rw [congrFun hc]; exact Part.mem_some _
    cases hb : out c k with
    | true =>
      obtain ⟨n,hn⟩ := provable_eval_output (by simpa [hb] using h : 1 ∈ c.eval k)
      exact ⟨n,by simp [decidedAt,φ,s, ← show k = (j.size-1)/4 from rfl,
        mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩]⟩
    | false =>
      obtain ⟨n,hn⟩ := disprovable_other_eval_output (by simpa [hb] using h : 0 ∈ c.eval k)
        (show (0:ℕ) ≠ 1 by decide)
      exact ⟨n,by simp [decidedAt,φ,s, ← show k = (j.size-1)/4 from rfl,
        mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩]⟩
  · intro k m total
    have hs (i : ℕ) (hi : i < 15*m) : φ (m+i) = s k := by
      have hm : 2^(4*k) = m := by simp [m,pow_mul]
      have h₁ : 4*k < (m+i).size := Nat.lt_size.mpr (hm ▸ Nat.le_add_right _ _)
      have h₂ : (m+i).size ≤ 4*k+4 := Nat.size_le.mpr (by rw [pow_add,hm]; omega)
      exact congrArg s (by omega)
    have htotal : total = blockTotal c k := by
      unfold total blockTotal
      rw [sum_range_eq]
      exact sum_congr rfl fun i hi => congrArg _ (hs i (mem_range.mp hi))
    refine ⟨fun i hi => (congrArg (Sent.eval trueVal) (hs i hi)).trans (ht k),?_⟩
    simp [out,htotal,m,div_eq_mul_inv]

/-- Eventual decision does not suffice for convergence, even at consecutive dates with
constant unit weights. A program decides the atom for a geometric block by inspecting the
mean of the canonical market's forecasts for that very atom throughout the block. -/
theorem eventually_decided_bias_need_not_tendsto_zero :
    ∃ φ : ℕ → Sent EvalAtom, Primrec φ ∧
      (∀ j, ∃ n, decidedAt D_eval (φ j) n = true) ∧
      ¬ Tendsto (fun n : ℕ => (∑ j ∈ range n,
        ((((φ j).eval trueVal).toNat : ℚ) - logicalInductor D_eval j (φ j))) / n) atTop (𝓝 0) := by
  obtain ⟨φ,bit,hφ,hd,hblocks⟩ := diagonal_blocks
  refine ⟨φ,hφ,hd,?_⟩
  let err (j : ℕ) := (((φ j).eval trueVal).toNat : ℚ) - logicalInductor D_eval j (φ j)
  let avg (n : ℕ) := (∑ j ∈ range n, err j) / n
  intro hlim
  change Tendsto avg atTop (𝓝 0) at hlim
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (16:ℕ))
  have hblock : Tendsto (fun k : ℕ => (16:ℚ)*avg (16^(k+1)) - avg (16^k)) atTop (𝓝 0) := by
    simpa using
      (((hlim.comp (hpow.comp (tendsto_add_atTop_nat 1))).const_mul 16).sub (hlim.comp hpow))
  obtain ⟨k,hk⟩ := (hblock.eventually (Ioo_mem_nhds (by norm_num : -(1:ℚ) < 0)
    (by norm_num : (0:ℚ) < 1))).exists
  let m : ℕ := 16^k
  have hm : (0:ℚ) < m := by positivity
  let total := ∑ i ∈ range (15*m), logicalInductor D_eval (m+i) (φ (m+i))
  obtain ⟨htruth,hbit⟩ := hblocks k
  change ∀ i < 15*m, (φ (m+i)).eval trueVal = bit k at htruth
  change bit k = true ↔ total < (15*m : ℕ) / (2:ℚ) at hbit
  push_cast at hbit
  have hsum : (∑ i ∈ range (15*m), err (m+i)) = ((15*m : ℕ):ℚ) * (bit k).toNat - total := by
    unfold total
    rw [← show (∑ _i ∈ range (15*m), ((bit k).toNat : ℚ)) =
        ((15*m : ℕ) : ℚ) * (bit k).toNat by simp,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by simp [err,htruth i (mem_range.mp hi)]
  have hnext : 16^(k+1) = m+15*m := by rw [pow_succ]; change m*16 = m+15*m; omega
  have hid : (16:ℚ)*avg (16^(k+1)) - avg m = (((15*m : ℕ):ℚ) * (bit k).toNat - total) / m := by
    rw [← hsum,hnext]
    simp only [avg,sum_range_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  change -(1:ℚ) < 16*avg (16^(k+1)) - avg m ∧ 16*avg (16^(k+1)) - avg m < 1 at hk
  rw [hid] at hk
  obtain ⟨hlo,hhi⟩ := hk
  rw [lt_div_iff₀ hm] at hlo
  rw [div_lt_iff₀ hm] at hhi
  cases H : bit k <;> simp [H] at hbit hlo hhi <;> linarith

/-! ### A trader for recurring unbiasedness

The trader buys a fixed side. Its stake is the forecast weight times a positive,
nonincreasing multiplier. The protected reciprocal reduces the next multiplier when
too many earlier shares still await settlement. This bounds exposure even with arbitrary
delays. If total stakes were finite, pending exposure would vanish, leaving the
multiplier constant and contradicting divergence of the weights.
-/

open PriceExpr

variable {N : ℕ → ℕ} {φ : ℕ → Sent Atom} {W : ℕ → ℚ} {weight : ℕ → PriceExpr Atom}

/-- Schedule one expression-valued holding per forecast date. -/
private def scheduled (N : ℕ → ℕ) (φ : ℕ → Sent Atom) (shares : ℕ → PriceExpr Atom)
    (t : ℕ) : Trade Atom :=
  (List.range (t+1)).flatMap fun i => if N i = t then [(φ i,shares i)] else []

private theorem primrec_scheduled (hN : Primrec N) (hφ : Primrec φ)
    {s : ℕ → PriceExpr Atom} (hs : Primrec s) : Primrec (scheduled N φ s) := by
  unfold scheduled
  primrec_tac

private def cutoff (N : ℕ → ℕ) (hN : StrictMono N) (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, n < N k from ⟨n+1, (Nat.lt_succ_self n).trans_le (hN.id_le _)⟩)

private theorem before_cutoff (hN : StrictMono N) (n i : ℕ) :
    i < cutoff N hN n ↔ N i ≤ n := by
  constructor
  · intro h
    by_contra! hh
    exact (Nat.find_min (p := fun k => n < N k) _ h) hh
  · intro h
    by_contra! H
    have hh := (Nat.find_spec (show ∃ k, n < N k from
      ⟨n+1,(Nat.lt_succ_self n).trans_le (hN.id_le _)⟩))
    exact hh.not_ge ((hN.monotone H).trans h)

omit [Primcodable Atom] in
private theorem wealth_scheduled (hN : StrictMono N) (v : Atom → Bool) (n : ℕ)
    (shares : ℕ → PriceExpr Atom) :
    wealth v P (scheduled N φ shares) n = ∑ i ∈ range (cutoff N hN n),
      (shares i).value (N i) P * (((φ i).eval v).toNat - P (N i) (φ i)) := by
  let gain i := (shares i).value (N i) P * (((φ i).eval v).toNat - P (N i) (φ i))
  have day (j : ℕ) (hj : j ≤ n) : tradeValue v j P (scheduled N φ shares j) =
      ∑ i ∈ range (n+1), if N i = j then gain i else 0 := by
    rw [scheduled,tradeValue_flatMap,sum_range_eq]
    calc
      _ = ∑ i ∈ range (j+1), if N i = j then gain i else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases h : N i = j <;> simp [h,tradeValue,gain]
      _ = _ := sum_subset (range_mono (by omega)) fun i _ hi => by
        have h : N i ≠ j := by have hiN : i ≤ N i := hN.id_le i; simp at hi; omega
        simp [h]
  rw [wealth,sum_range_eq,sum_congr rfl (fun j hj => day j (by simpa using hj)),sum_comm]
  simp only [sum_ite_eq,mem_range,Nat.lt_succ_iff]
  change (∑ i ∈ range (n+1), if N i ≤ n then gain i else 0) = _
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range,before_cutoff]
  have hiN : i ≤ N i := hN.id_le i
  omega

private def pendingMass (s : ℕ → ℚ) (settled : ℕ → ℕ → Bool) (k day : ℕ) : ℚ :=
  ∑ i ∈ range k, if settled i day then 0 else s i

private def reserveBook (N : ℕ → ℕ) (settled : ℕ → ℕ → Bool) (weight : ℕ → PriceExpr Atom) :
    ℕ → PriceExpr Atom × List (PriceExpr Atom) := Nat.rec (literal 1,[]) fun i B =>
  (binary 2 B.1 (reciprocal (binary 2 (literal 2) (StagedBet.pending settled (N i) B.2))),
    B.2 ++ [binary 2 B.1 (weight i)])

private theorem primrec_book (hN : Primrec N) {S : ℕ → ℕ → Bool} (hS : Primrec₂ S)
    (hw : Primrec weight) : Primrec (reserveBook N S weight) := by
  unfold reserveBook
  apply Primrec.nat_rec₁
  unfold StagedBet.pending binary reciprocal literal
  primrec_tac

variable {S : ℕ → ℕ → Bool}

private def multiplier (N : ℕ → ℕ) (S : ℕ → ℕ → Bool) (weight : ℕ → PriceExpr Atom)
    (P : ℕ → Sent Atom → ℚ) (i : ℕ) : ℚ := (reserveBook N S weight i).1.value (N i) P

omit [Primcodable Atom] in
private theorem reserve_spec (hN : StrictMono N)
    (hw : ∀ i t, N i ≤ t → (weight i).Produces t P (W i)) :
    let B := reserveBook N S weight
    let a := multiplier N S weight P
    ∀ i, (∀ t, N i ≤ t → (B i).1.Produces t P (a i)) ∧
      (B i).2.length = i ∧
      (∀ j < i, ∀ t, N j ≤ t → ((B i).2.getD j (literal 0)).Produces t P (a j * W j)) ∧
      a (i+1) = a i * (max 1 (2 * pendingMass (fun j => a j * W j) S i (N i)))⁻¹ := by
  intro B a i
  have step (i : ℕ)
      (hA : ∀ t, N i ≤ t → (B i).1.Produces t P (a i))
      (hlen : (B i).2.length = i)
      (hxs : ∀ j < i, ∀ t, N j ≤ t → ((B i).2.getD j (literal 0)).Produces t P (a j * W j)) :
      ∀ t, N i ≤ t → (B (i+1)).1.Produces t P
        (a i * (max 1 (2 * pendingMass (fun j => a j * W j) S i (N i)))⁻¹) := by
    intro t ht
    have h := StagedBet.pending_produces (B i).2 t (N i) P S (fun j => a j * W j)
      (fun j hj => hxs j (hlen ▸ hj) t ((hN (hlen ▸ hj)).le.trans ht))
    rw [hlen] at h
    exact produces_binary (hA t ht)
      (produces_reciprocal (produces_binary (produces_literal 2 t P) h 2)) 2
  suffices H : ∀ i, (∀ t, N i ≤ t → (B i).1.Produces t P (a i)) ∧ (B i).2.length = i ∧
      (∀ j < i, ∀ t, N j ≤ t → ((B i).2.getD j (literal 0)).Produces t P (a j * W j)) by
    obtain ⟨ha,hl,hj⟩ := H i
    exact ⟨ha,hl,hj,(step i ha hl hj _ (hN.monotone (Nat.le_succ _))).value_eq⟩
  intro i
  induction i with
  | zero =>
    have hz : a 0 = 1 := (produces_literal (Atom := Atom) 1 (N 0) P).value_eq
    exact ⟨fun t _ => hz ▸ produces_literal 1 t P,rfl,by omega⟩
  | succ i ih =>
    obtain ⟨ha,hl,hj⟩ := ih
    have step' := step i ha hl hj
    have hnext := (step' (N (i+1)) (hN.monotone (Nat.le_succ i))).value_eq
    change a (i+1) = _ at hnext
    refine ⟨fun t ht => hnext ▸ step' t ((hN.monotone (Nat.le_succ i)).trans ht),?_,?_⟩
    · change ((B i).2 ++ [_]).length = _
      simp [hl]
    · intro j hj' t ht
      change (((B i).2 ++ [binary 2 (B i).1 (weight i)]).getD j _).Produces _ _ _
      by_cases h : j < i
      · have hlen : j < (B i).2.length := hl.symm ▸ h
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left hlen]
          using hj j h t ht
      · obtain rfl : j = i := by omega
        simpa [List.getD_eq_getElem?_getD,hl,combine] using produces_binary (ha t ht) (hw j t ht) 2

private theorem reserve_bounds {a : ℕ → ℚ} (h0 : a 0 = 1)
    (ha : ∀ i, a (i+1) = a i * (max 1 (2 * pendingMass (fun j => a j * W j) S i (N i)))⁻¹) :
    (∀ i, 0 < a i) ∧ Antitone a := by
  have hpos : ∀ i, 0 < a i := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      rw [ha]
      exact mul_pos ih (inv_pos.mpr (zero_lt_one.trans_le (le_max_left ..)))
  refine ⟨hpos,antitone_nat_of_succ_le fun i => ?_⟩
  rw [ha]
  exact mul_le_of_le_one_right (hpos i).le (inv_le_one_of_one_le₀ (le_max_left ..))

private theorem pending_anti {q : ℕ → ℚ} (hq : ∀ i, 0 ≤ q i)
    (hm : ∀ i j n, j ≤ n → S i j = true → S i n = true) (k : ℕ) {m n : ℕ} (h : m ≤ n) :
    pendingMass q S k n ≤ pendingMass q S k m := by
  apply sum_le_sum
  intro i _
  cases he : S i m
  · cases S i n <;> simp [hq]
  · simp [hm i m n h he]

private theorem pending_bound (hN : StrictMono N) (hw : ∀ i, W i ∈ Set.Icc 0 1)
    (hm : ∀ i j n, j ≤ n → S i j = true → S i n = true)
    {a : ℕ → ℚ} (h0 : a 0 = 1)
    (ha : ∀ i, a (i+1) = a i * (max 1 (2 * pendingMass (fun j => a j * W j) S i (N i)))⁻¹)
    (k n : ℕ) (hn : ∀ j < k, N j ≤ n) :
    pendingMass (fun j => a j * W j) S k n + 2 * a k ≤ 4 := by
  obtain ⟨hpos,hanti⟩ := reserve_bounds h0 ha
  let q i := a i * W i
  have hq (i) : 0 ≤ q i := mul_nonneg (hpos i).le (hw i).1
  induction k generalizing n with
  | zero => simp [pendingMass,h0]; norm_num
  | succ k ih =>
    let M := pendingMass q S k (N k)
    have hprev : M + 2*a k ≤ 4 := ih (N k) (fun j hj => (hN hj).le)
    have hopen := pending_anti hq hm k (hn k k.lt_succ_self)
    have htotal : pendingMass q S (k+1) n ≤ M + a k := by
      rw [pendingMass,sum_range_succ]
      exact add_le_add hopen (by split <;> first | exact (hpos k).le |
        exact mul_le_of_le_one_right (hpos k).le (hw k).2)
    have h1 : a k ≤ 1 := (hanti (Nat.zero_le k)).trans_eq h0
    change pendingMass q S (k+1) n + 2*a (k+1) ≤ 4
    by_cases H : 1 ≤ M
    · have half : a (k+1) ≤ a k / 2 := by
        rw [ha,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (hpos k).le (by norm_num)
          ((show 2 ≤ 2*M by linarith).trans (le_max_right ..))
      linarith
    · linarith [hanti k.le_succ]

/-- Divergence survives the reserve discount. A summable stake sequence would leave
less than half a unit pending eventually, freezing the multiplier at a positive value. -/
private theorem stakes_unbounded (hN : StrictMono N) (hw : ∀ i, 0 ≤ W i)
    (hW : Tendsto (fun k => ∑ j ∈ range k, W j) atTop atTop)
    (hm : ∀ i j n, j ≤ n → S i j = true → S i n = true) (hend : ∀ i, ∃ t, S i t = true)
    {a : ℕ → ℚ} (h0 : a 0 = 1)
    (ha : ∀ i, a (i+1) = a i * (max 1 (2 * pendingMass (fun j => a j * W j) S i (N i)))⁻¹)
    (B : ℚ) : ∃ n, B < ∑ i ∈ range n, a i * W i := by
  by_contra! hB
  obtain ⟨hpos,hanti⟩ := reserve_bounds h0 ha
  let q i := a i * W i
  have hq i : 0 ≤ q i := mul_nonneg (hpos i).le (hw i)
  have hb (n) : (∑ i ∈ range n, (q i : ℝ)) ≤ (B : ℝ) := by exact_mod_cast hB n
  have hsum := summable_of_sum_range_le (fun i => (by exact_mod_cast hq i : (0:ℝ) ≤ q i)) hb
  let f (k i : ℕ) : ℝ := if i < k ∧ S i (N k) = false then (q i : ℝ) else 0
  have hf (i : ℕ) : Tendsto (fun k => f k i) atTop (𝓝 0) := by
    obtain ⟨t,ht⟩ := hend i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop t] with k hk
    simp [f,hm i t _ (hk.trans (hN.id_le k)) ht]
  have hd (k i : ℕ) : ‖f k i‖ ≤ (q i : ℝ) := by
    have h : 0 ≤ (q i : ℝ) := by exact_mod_cast hq i
    simp only [f,Real.norm_eq_abs]
    split <;> simp [abs_of_nonneg h,h]
  have H := tendsto_tsum_of_dominated_convergence hsum hf (Eventually.of_forall hd)
  have hmass : Tendsto (fun k => (pendingMass q S k (N k) : ℝ)) atTop (𝓝 0) := by
    simp only [tsum_zero] at H
    apply H.congr
    intro k
    rw [tsum_eq_sum (s := range k) (fun i hi => by
      simp [f,show ¬i<k from fun h => hi (mem_range.mpr h)]),
      pendingMass,Rat.cast_sum]
    apply sum_congr rfl
    intro i hi
    cases h : S i (N k) <;> simp [f,mem_range.mp hi,h]
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hmass.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))
  have heq {k : ℕ} (hk : K ≤ k) : a k = a K := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h : (pendingMass q S k (N k) : ℚ) < 1/2 := by
        apply Rat.cast_lt (K := ℝ) |>.mp
        push_cast
        exact hK k hk
      rw [ha,max_eq_left (show 2*pendingMass q S k (N k) ≤ 1 by linarith)]
      simpa using ih
  obtain ⟨n,hn⟩ := (hW.eventually_gt_atTop (B/a K)).exists
  have hlo (i) : a K ≤ a i := (le_total i K).elim (fun h => hanti h) (fun h => (heq h).ge)
  have hh : a K * (∑ i ∈ range n, W i) ≤ B := by
    rw [mul_sum]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (hw i)).trans (hB n)
  linarith [(div_lt_iff₀ (hpos K)).mp hn]

/-- Abel's inequality in the form needed for a decreasing sequence of stake multipliers. -/
private theorem discounted_lower {a d : ℕ → ℚ} (hpos : ∀ i, 0 ≤ a i) (hanti : Antitone a)
    (h0 : a 0 = 1) {C : ℚ} (hC : ∀ k, 0 ≤ C + ∑ i ∈ range k, d i) (k : ℕ) :
    -C ≤ ∑ i ∈ range k, a i * d i := by
  have H (n : ℕ) : a n * (C + ∑ i ∈ range n, d i) ≤ C + ∑ i ∈ range n, a i*d i := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_right (hanti n.le_succ) (hC (n+1))
      rw [sum_range_succ] at h ⊢
      rw [sum_range_succ (f := fun i => a i * d i)]
      linarith
  linarith [H k,mul_nonneg (hpos k) (hC k)]

private theorem signed_small [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hcN : Primrec N) (hcφ : Primrec φ) (hcD : Primrec D)
    (hcw : Primrec weight) (hw : ∀ i t, N i ≤ t → (weight i).Produces t P (W i))
    (hW : ∀ i, W i ∈ Set.Icc 0 1) (hdiv : Tendsto (fun k => ∑ i ∈ range k, W i) atTop atTop)
    {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hend : ∀ i, ∃ n, decidedAt D (φ i) n = true) {δ : ℚ} (hδ : 0 < δ)
    {z : ℚ} (hz : |z| ≤ 1) :
    ∃ᶠ k in atTop, (∑ i ∈ range k, W i * (z * ((((φ i).eval v).toNat : ℚ) - P (N i) (φ i)))) <
      δ * ∑ i ∈ range k, W i := by
  by_contra! hbad
  let S i := decidedAt D (φ i)
  let B := reserveBook N S weight
  let a := multiplier N S weight P
  let q i := a i * W i
  let gain (u : Atom → Bool) i := z * ((((φ i).eval u).toNat : ℚ) - P (N i) (φ i))
  let d i := W i * gain v i - δ * W i
  have spec := reserve_spec (S := S) hN hw
  have ha := fun i => (spec i).2.2.2
  have h0 : a 0 = 1 := (produces_literal (Atom := Atom) 1 (N 0) P).value_eq
  have apos := (reserve_bounds h0 ha).1
  have hq i : 0 ≤ q i := mul_nonneg (apos i).le (hW i).1
  have hm (i j n : ℕ) (h : j ≤ n) : S i j = true → S i n = true := decidedAt_mono _ _ h
  obtain ⟨K,hK⟩ := eventually_atTop.mp hbad
  let C := ∑ k ∈ range K, |∑ i ∈ range k, d i|
  have hC k : 0 ≤ C + ∑ i ∈ range k, d i := by
    have hC0 : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
    by_cases h : k < K
    · have hp : |∑ i ∈ range k, d i| ≤ C := single_le_sum
        (fun j (_ : j ∈ range K) => abs_nonneg (∑ i ∈ range j, d i)) (mem_range.mpr h)
      linarith [neg_le_of_abs_le hp]
    · have hh := hK k (le_of_not_gt h)
      simpa only [d,sum_sub_distrib,← mul_sum] using add_nonneg hC0 (sub_nonneg.mpr hh)
  have profit k : δ * (∑ i ∈ range k, q i) - C ≤ ∑ i ∈ range k, q i * gain v i := by
    have h := discounted_lower (fun i => (apos i).le) (reserve_bounds h0 ha).2 h0 hC k
    have he i : a i*d i = q i*gain v i - δ*q i := by dsimp [d,q]; ring
    simp only [he,sum_sub_distrib,← mul_sum] at h
    linarith
  let shares i := binary 2 (literal z) (binary 2 (B i).1 (weight i))
  let T := scheduled N φ shares
  have hS : Primrec₂ S := (primrec_decidedAt hcD).comp (hcφ.comp Primrec.fst) Primrec.snd
  have hB := primrec_book hcN hS hcw
  have hT : Primrec T := primrec_scheduled hcN hcφ (by unfold shares B binary; primrec_tac)
  have hwealth (w : Atom → Bool) (n) :
      wealth w P T n = ∑ i ∈ range (cutoff N hN n), q i * gain w i := by
    rw [show T = scheduled N φ shares from rfl,wealth_scheduled hN]
    apply sum_congr rfl
    intro i _
    have hval : (shares i).value (N i) P = z*q i :=
      (produces_binary (produces_literal z _ _)
        (produces_binary ((spec i).1 _ le_rfl) (hw i _ le_rfl) 2) 2).value_eq
    rw [hval]
    dsimp [gain]
    ring
  have plausible : Plausible D P T := by
    refine ⟨-C-4,fun n w hn => ?_⟩
    let k := cutoff N hN n
    have hp := pending_bound hN hW hm h0 ha k n (fun i => (before_cutoff hN n i).mp)
    have hdiff : (∑ i ∈ range k, q i * gain v i) ≤
        (∑ i ∈ range k, q i * gain w i) + pendingMass q S k n := by
      rw [pendingMass,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      cases he : S i n
      · simp only [Bool.false_eq_true,↓reduceIte]
        have hgap : gain v i - gain w i ≤ 1 := by
          dsimp [gain]
          obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
          cases (φ i).eval v <;> cases (φ i).eval w <;> norm_num <;> linarith
        linarith [mul_le_mul_of_nonneg_left hgap (hq i)]
      · simp [gain,decidedAt_agree (hv n) hn he]
    rw [hwealth]
    have hsum := mul_nonneg hδ.le (sum_nonneg (s := range k) (fun i _ => hq i))
    change pendingMass q S k n + 2*a k ≤ 4 at hp
    linarith [profit k,apos k]
  obtain ⟨M,hM⟩ := hLI.2 T hT plausible
  obtain ⟨k,hk⟩ := stakes_unbounded hN (fun i => (hW i).1) hdiv hm hend h0 ha ((M+C)/δ)
  have hcut : cutoff N hN (N k) = k+1 := by
    have h1 := (before_cutoff hN (N k) k).mpr le_rfl
    have h2 : ¬ k+1 < cutoff N hN (N k) := fun h => (hN k.lt_succ_self).not_ge
      ((before_cutoff hN (N k) (k+1)).mp h)
    omega
  have htop := hM (N k) v (hv _)
  rw [hwealth,hcut] at htop
  have hh := (profit (k+1)).trans htop
  rw [sum_range_succ] at hh
  change (M+C)/δ < ∑ i ∈ range k, q i at hk
  linarith [(div_lt_iff₀ hδ).mp hk,mul_nonneg hδ.le (hq k)]

/-- A unary weight expressible in the continuous arithmetic of the trading language.
The compiler operates on a price expression and preserves the rest of its operand stack. -/
structure ExpressibleWeight (Atom : Type) [Primcodable Atom] (w : ℚ → ℚ) where
  compile : PriceExpr Atom → PriceExpr Atom
  primrec : Primrec compile
  produces {e t P x} : Produces e t P x → Produces (compile e) t P (w x)
  bounds {x} : x ∈ Set.Icc 0 1 → w x ∈ Set.Icc 0 1

/-- A constant filter in the unit interval. -/
def ExpressibleWeight.const (q : ℚ) (hq : q ∈ Set.Icc 0 1) :
    ExpressibleWeight Atom (fun _ => q) where
  compile _ := literal q
  primrec := Primrec.const _
  produces _ := produces_literal q _ _
  bounds _ := hq

/-- Use the quoted probability itself as the weight. -/
def ExpressibleWeight.id : ExpressibleWeight Atom (fun x => x) where
  compile e := e
  primrec := Primrec.id
  produces he := he
  bounds hx := hx

/-- Multiply two filters pointwise. -/
def ExpressibleWeight.mul {w u : ℚ → ℚ} (a : ExpressibleWeight Atom w)
    (b : ExpressibleWeight Atom u) : ExpressibleWeight Atom (fun x => w x * u x) where
  compile e := binary 2 (a.compile e) (b.compile e)
  primrec := by unfold binary; primrec_tac [a.primrec,b.primrec]
  produces he := produces_binary (a.produces he) (b.produces he) 2
  bounds hx := ⟨mul_nonneg (a.bounds hx).1 (b.bounds hx).1,
    (mul_le_of_le_one_right (a.bounds hx).1 (b.bounds hx).2).trans (a.bounds hx).2⟩

/-- Complement a filter within the unit interval. -/
def ExpressibleWeight.one_sub {w : ℚ → ℚ} (a : ExpressibleWeight Atom w) :
    ExpressibleWeight Atom (fun x => 1-w x) where
  compile e := binary 1 (literal 1) (a.compile e)
  primrec := by unfold binary; primrec_tac [a.primrec]
  produces he := produces_binary (produces_literal 1 _ _) (a.produces he) 1
  bounds hx := ⟨sub_nonneg.mpr (a.bounds hx).2,sub_le_self _ (a.bounds hx).1⟩

/-- Empirical weighted mean through the first `k` observations. -/
def weightedMean (W x : ℕ → ℚ) (k : ℕ) : ℚ :=
  (∑ i ∈ range k, W i * x i) / ∑ i ∈ range k, W i

theorem weightedMean_sub (W x y : ℕ → ℚ) (k : ℕ) :
    weightedMean W (fun i => x i - y i) k = weightedMean W x k - weightedMean W y k := by
  simp only [weightedMean,mul_sub,sum_sub_distrib,sub_div]

theorem weightedMean_const (W : ℕ → ℚ) (c : ℚ) (k : ℕ) (hk : (∑ i ∈ range k, W i) ≠ 0) :
    weightedMean W (fun _ => c) k = c := by
  rw [weightedMean,← sum_mul,div_eq_iff hk,mul_comm]

/-- Recurring unbiasedness for arbitrary primitive recursive sequences of weight expressions
(Garrabrant et al., Theorem 4.3.6). The block example above shows why recurrence is sharp. -/
theorem frequently_expressible_weighted_calibration [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hcN : Primrec N) (hcφ : Primrec φ) (hcD : Primrec D)
    {v : Atom → Bool} (hv : ∀ n, IsWorld D n v) (hend : ∀ i, ∃ n, decidedAt D (φ i) n = true)
    (hc : Primrec weight) (hp : ∀ i t, N i ≤ t → (weight i).Produces t P (W i))
    (hb : ∀ i, W i ∈ Set.Icc 0 1) (hdiv : Tendsto (fun k => ∑ i ∈ range k, W i) atTop atTop)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, |weightedMean W
      (fun i => (((φ i).eval v).toNat : ℚ) - P (N i) (φ i)) k| < ε := by
  let e i := (((φ i).eval v).toNat : ℚ) - P (N i) (φ i)
  let m n := ∑ i ∈ range n, W i
  let s n := ∑ i ∈ range n, W i * e i
  have side (z : ℚ) (hz : |z| ≤ 1) := signed_small hLI hN hcN hcφ hcD hc hp hb hdiv hv hend hε hz
  have low : ∃ᶠ k in atTop, s k < ε*m k := by simpa [s,e,m] using side (z := 1) (by norm_num)
  have high : ∃ᶠ k in atTop, -(ε*m k) < s k := by
    apply (side (z := -1) (by norm_num)).mono
    intro k h
    change (∑ i ∈ range k, W i * (-1 * e i)) < ε*m k at h
    simp only [neg_one_mul,mul_neg,sum_neg_distrib] at h
    change -(ε*m k) < ∑ i ∈ range k, W i * e i
    linarith
  have incr (k) : s (k+1) ≤ s k + 1 := by
    rw [show s (k+1) = s k + W k * e k from sum_range_succ ..]
    have he : e k ≤ 1 := by
      dsimp [e]
      have h := (hLI.1 (N k) (φ k)).1
      cases (φ k).eval v <;> norm_num <;> linarith
    linarith [mul_le_mul_of_nonneg_left he (hb k).1,(hb k).2]
  change ∃ᶠ k in atTop, |s k / m k| < ε
  by_contra! hbad
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hbad.and (hdiv.eventually_gt_atTop (1/ε)))
  have gap k (hk : K ≤ k) : 1 < ε * m k := by
    linarith [(div_lt_iff₀ hε).mp (hK k hk).2]
  have dich k (hk : K ≤ k) (H : s k < ε*m k) : s k ≤ -(ε*m k) := by
    have hm : 0 < m k := (div_pos zero_lt_one hε).trans (hK k hk).2
    have h := (hK k hk).1
    rw [abs_div,abs_of_pos hm,le_div_iff₀ hm,le_abs] at h
    rcases h with h | h <;> linarith
  obtain ⟨k,hlo,hk⟩ := (low.and_eventually (eventually_ge_atTop K)).exists
  have keep n (hn : k ≤ n) : s n ≤ -(ε*m n) := by
    induction n,hn using Nat.le_induction with
    | base => exact dich k hk hlo
    | succ n hn ih =>
      apply dich _ (hk.trans (hn.trans n.le_succ))
      linarith [incr n,gap n (hk.trans hn),gap (n+1) (hk.trans (hn.trans n.le_succ))]
  obtain ⟨n,hhi,hn⟩ := (high.and_eventually (eventually_ge_atTop k)).exists
  exact hhi.not_ge (keep n hn)

/-- Recurring unbiasedness for continuous weights selected by the market's own prices
(Garrabrant et al., Theorem 4.3.6). The block example above shows why recurrence is sharp. -/
theorem frequently_dynamic_weighted_calibration [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hcN : Primrec N) (hcφ : Primrec φ) (hcD : Primrec D)
    {v : Atom → Bool} (hv : ∀ n, IsWorld D n v) (hend : ∀ i, ∃ n, decidedAt D (φ i) n = true)
    {w : ℚ → ℚ} (hw : ExpressibleWeight Atom w)
    (hdiv : Tendsto (fun k => ∑ i ∈ range k, w (P (N i) (φ i))) atTop atTop)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, |weightedMean (fun i => w (P (N i) (φ i)))
      (fun i => (((φ i).eval v).toNat : ℚ) - P (N i) (φ i)) k| < ε := by
  apply frequently_expressible_weighted_calibration hLI hN hcN hcφ hcD hv hend
    (weight := fun i => hw.compile (observe (N i) (φ i)))
    (hw.primrec.comp (by unfold observe; primrec_tac)) _ (fun i => hw.bounds (hLI.1 ..)) hdiv hε
  exact fun i t ht => hw.produces (Reflection.observe_produces _ _ ht _ _)

/-- The first `t` days determine all elapsed sampling dates. -/
private theorem primrec_elapsed
    (hr : Primrec₂ fun i t => decide (N i ≤ t)) : Primrec₂ fun i t => min (N i) t := by
  let seen i t := decide (N i ≤ t)
  have hs : Primrec₂ seen := hr
  let d (i t : ℕ) : ℕ := Nat.rec 0 (fun s a => if seen i s then a else a+1) t
  have hd : Primrec₂ d := by
    apply Primrec.nat_rec (g := fun i p => if seen i p.1 then p.2 else p.2+1) (Primrec.const 0)
    clear_value seen
    primrec_tac
  apply hd.of_eq
  intro i t
  induction t with
  | zero => simp [d]
  | succ t ih =>
    change (if decide (N i ≤ t) then d i t else d i t + 1) = _
    rw [ih]
    split <;> simp_all <;> omega

/-- Compile a scheduled holding by bounded date recognition. Its two arguments are
the forecast index and today's date. -/
private theorem primrec_scheduled_on (hr : Primrec₂ fun i t => decide (N i ≤ t))
    (hφ : Primrec φ) {e : ℕ → ℕ → PriceExpr Atom} (he : Primrec₂ e) :
    Primrec (scheduled N φ (fun i => e i (N i))) := by
  let d i t := min (N i) t
  have hd : Primrec₂ d := primrec_elapsed hr
  let seen i t := decide (N i ≤ t)
  have hs : Primrec₂ seen := hr
  let T (t : ℕ) : Trade Atom := (List.range (t+1)).flatMap fun i =>
    if seen i t && decide (d i t = t) then [(φ i,e i t)] else []
  have hT : Primrec T := by
    unfold T
    clear_value seen d
    primrec_tac
  apply hT.of_eq
  intro t
  unfold T scheduled seen
  congr 1
  funext i
  by_cases h : N i = t
  · simp [h,d]
  · by_cases hh : N i ≤ t <;> simp [h,hh,d]

private def sampledPrice (N : ℕ → ℕ) (φ : ℕ → Sent Atom) (i t : ℕ) : PriceExpr Atom :=
  observe (min (N i) t) (φ i)

private theorem primrec_sampledPrice (hr : Primrec₂ fun i t => decide (N i ≤ t))
    (hφ : Primrec φ) : Primrec₂ (sampledPrice N φ) :=
  (show Primrec₂ (observe (Atom := Atom)) by unfold observe; primrec_tac).comp
    (primrec_elapsed hr) (hφ.comp Primrec.fst)

omit [Primcodable Atom] in
private theorem sampledPrice_produces (i t : ℕ) (ht : N i ≤ t) :
    (sampledPrice N φ i t).Produces t P (P (N i) (φ i)) := by
  simpa only [sampledPrice,min_eq_left ht] using Reflection.observe_produces (N i) t ht (φ i) P

private def feedbackFactor (stake : ℚ) (w price : PriceExpr Atom) (truth : Bool) : PriceExpr Atom :=
  binary 0 (literal 1) (binary 2 (binary 2 (literal stake) w)
    (binary 1 (if truth then literal 1 else literal 0) price))

/-- Compound a fixed signed fraction of current capital. The wealth bound holds
uniformly over every plausible world while the last position is open. -/
private theorem bounded_feedback_capital [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hr : Primrec₂ fun i t => decide (N i ≤ t)) (hcφ : Primrec φ)
    (hcD : Primrec D) {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hfb : ∀ i, decidedAt D (φ i) (N (i+1)) = true)
    {prog : ℕ → ℕ → PriceExpr Atom} (hc : Primrec₂ prog)
    (hp : ∀ i t, N i ≤ t → (prog i t).Produces t P (W i))
    (hb : ∀ i, |W i| ≤ 1) (stake : ℚ) (hstake : |stake| ≤ 1/2) :
    let e i := (((φ i).eval v).toNat : ℚ) - P (N i) (φ i)
    ∃ B : ℚ, ∀ k, (∏ i ∈ range k, (1 + stake * W i * e i)) ≤ B := by
  intro e
  let yes i t := (cumThms D t).contains (φ i)
  have hm : Primrec₂ fun (xs : List (Sent Atom)) a => xs.contains a :=
    (show PrimrecRel fun (xs : List (Sent Atom)) a => a ∈ xs from
      Primrec.eq.exists_mem_list.of_eq (by simp)).decide.of_eq fun _ _ => by simp
  have hcYes : Primrec₂ yes := by unfold yes; primrec_tac [primrec_cumThms hcD]
  have hyes i t (ht : N (i+1) ≤ t) : yes i t = (φ i).eval v := by
    have H := decidedAt_mono _ _ ht (hfb i)
    simp only [decidedAt,Bool.or_eq_true,List.contains_iff_mem] at H
    rcases H with h | h
    · simp [yes,h,hv _ _ h]
    · have hf : (φ i).eval v = false := by simpa [Sent.eval] using hv _ _ h
      have hn : φ i ∉ cumThms D t := fun hh => by simpa [hf] using hv _ _ hh
      simp [yes,hn,hf]
  let fac i t := feedbackFactor stake (prog i t) (sampledPrice N φ i t) (yes i t)
  have hfac : Primrec₂ fac := by
    unfold fac feedbackFactor binary
    clear_value yes
    primrec_tac [primrec_sampledPrice hr hcφ]
  let shares i t := binary 2 (binary 2 (literal stake) (prog i t))
    ((List.range i).foldr (fun j acc => binary 2 (fac j t) acc) (literal 1))
  have hs : Primrec₂ shares := by
    unfold shares binary
    clear_value fac
    primrec_tac
  let capital k := ∏ i ∈ range k, (1 + stake * W i * e i)
  have hfacval i t (ht : N (i+1) ≤ t) :
      (fac i t).Produces t P (1 + stake * W i * e i) := by
    have hi := (hN.monotone i.le_succ).trans ht
    unfold fac feedbackFactor
    rw [hyes i t ht]
    have hbit : (if (φ i).eval v then literal 1 else literal 0).Produces t P
        (((φ i).eval v).toNat : ℚ) := by cases (φ i).eval v <;> exact produces_literal _ _ _
    exact produces_binary (produces_literal 1 t P) (produces_binary
      (produces_binary (produces_literal stake t P) (hp i t hi) 2)
      (produces_binary hbit (sampledPrice_produces _ _ hi) 1) 2) 0
  have hshares i : (shares i (N i)).value (N i) P = stake * W i * capital i := by
    have aux (l : List ℕ) (hl : ∀ j ∈ l, j < i) :
        (l.foldr (fun j acc => binary 2 (fac j (N i)) acc) (literal 1)).Produces (N i) P
          ((l.map fun j => 1 + stake * W j * e j).prod) := by
      induction l with
      | nil => exact produces_literal 1 _ _
      | cons j l ih =>
        exact produces_binary (hfacval j _ (hN.monotone (hl j List.mem_cons_self)))
          (ih fun k hk => hl k (List.mem_cons_of_mem j hk)) 2
    have hprod := aux (List.range i) (fun _ => List.mem_range.mp)
    have heq (k) : ((List.range k).map fun j => 1 + stake*W j*e j).prod = capital k := by
      induction k with
      | zero => simp [capital]
      | succ k ih => simpa [List.range_succ,capital,prod_range_succ] using
                       congrArg (· * (1 + stake*W k*e k)) ih
    rw [heq] at hprod
    exact (produces_binary (produces_binary (produces_literal _ _ _) (hp i _ le_rfl) 2)
      hprod 2).value_eq
  let err (w : Atom → Bool) i := (((φ i).eval w).toNat : ℚ) - P (N i) (φ i)
  have habs w i : |err w i| ≤ 1 := by
    have h := hLI.1 (N i) (φ i)
    unfold err
    cases (φ i).eval w <;> rw [abs_le] <;> norm_num <;> constructor <;> linarith
  have hreturn w i : 0 ≤ 1 + stake * W i * err w i := by
    have H : |stake * W i * err w i| ≤ 1/2 := by
      rw [abs_mul,abs_mul]
      have H := mul_le_mul hstake (hb i) (abs_nonneg _) (by norm_num)
      simpa using mul_le_mul H (habs w i) (abs_nonneg _) (by norm_num)
    linarith [neg_le_abs (stake * W i * err w i)]
  have hcap k : 0 ≤ capital k := prod_nonneg fun i _ => hreturn v i
  let T := scheduled N φ fun i => shares i (N i)
  have hT : Primrec T := primrec_scheduled_on hr hcφ hs
  let gain (w : Atom → Bool) i := stake * W i * capital i * err w i
  have wealth_eq w n : wealth w P T n = ∑ i ∈ range (cutoff N hN n), gain w i := by
    dsimp only [T]
    rw [wealth_scheduled hN]
    exact sum_congr rfl fun i _ => by rw [hshares]
  have telescopes k : (∑ i ∈ range k, gain v i) = capital k - 1 := by
    induction k with
    | zero => simp [capital]
    | succ k ih =>
      rw [sum_range_succ,ih]
      change _ = (∏ j ∈ range (k+1), (1+stake*W j*e j))-1
      rw [prod_range_succ]
      change capital k - 1 + stake * W k * capital k * e k =
        capital k * (1 + stake * W k * e k) - 1
      ring
  obtain ⟨B,hB⟩ := hLI.2 T hT (show Plausible D P T by
    refine ⟨-1,fun n w hw => ?_⟩
    rw [wealth_eq]
    cases H : cutoff N hN n with
    | zero => simp
    | succ k =>
      have hprev : (∑ i ∈ range k, gain w i) = capital k - 1 := by
        rw [← telescopes]
        apply sum_congr rfl
        intro i hi
        have hi' : N (i+1) ≤ n := (before_cutoff hN n _).mp
          (by rw [H]; have := mem_range.mp hi; omega)
        have he := decidedAt_agree (hw.anti hi') (hv _) (hfb i)
        simp [gain,err,he]
      rw [sum_range_succ,hprev]
      dsimp only [gain]
      linarith [mul_nonneg (hcap k) (hreturn w k)])
  refine ⟨max 1 (B+1),fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k =>
    have hcut : cutoff N hN (N k) = k+1 := by
      have lo := (before_cutoff hN (N k) k).mpr le_rfl
      have hi : ¬ k+1 < cutoff N hN (N k) := fun h =>
        (hN k.lt_succ_self).not_ge ((before_cutoff hN _ _).mp h)
      omega
    have H := hB (N k) v (hv _)
    rw [wealth_eq,hcut,telescopes] at H
    exact (show capital (k+1) ≤ B+1 by linarith).trans (le_max_right ..)

/-- The logarithm of a compounded stake pays for its linear return up to a quadratic error. -/
private theorem log_return {x : ℝ} (hx : |x| ≤ 1/2) :
    x - 2*x^2 ≤ Real.log (1+x) := by
  have h := (abs_le.mp hx).1
  have hp : 0 < 1+x := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  rw [← one_div]
  have H : 1 / (1+x) ≤ 1-(x-2*x^2) := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  linarith

private theorem linear_return_bound {W e : ℕ → ℚ} {s B : ℚ}
    (hs : |s| ≤ 1/2) (hw : ∀ i, W i ∈ Set.Icc 0 1) (he : ∀ i, |e i| ≤ 1)
    (hB : ∀ k, (∏ i ∈ range k, (1+s*W i*e i)) ≤ B) :
    ∃ C : ℚ, ∀ k, s*(∑ i ∈ range k, W i*e i) - 2*s^2*(∑ i ∈ range k, W i) ≤ C := by
  let x i : ℝ := (s : ℝ)*(W i : ℝ)*(e i : ℝ)
  have hx i : |x i| ≤ 1/2 := by
    have hh : |s * W i * e i| ≤ 1/2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hw i).1]
      have H := mul_le_mul hs (hw i).2 (hw i).1 (by norm_num)
      simpa using mul_le_mul H (he i) (abs_nonneg _) (by norm_num)
    simpa [x] using (Rat.cast_le (K := ℝ)).mpr hh
  have hpos i : 0 < 1+x i := by linarith [(abs_le.mp (hx i)).1]
  obtain ⟨C,hC⟩ := exists_rat_gt (Real.log (B : ℝ))
  refine ⟨C,fun k => ?_⟩
  have hprod : (∏ i ∈ range k, (1+x i)) ≤ (B : ℝ) := by
    dsimp [x]
    exact_mod_cast hB k
  have hlog := Real.log_le_log (prod_pos (s := range k) fun i _ => hpos i) hprod
  rw [Real.log_prod (fun i _ => (hpos i).ne')] at hlog
  have each i : x i - 2*(s : ℝ)^2*(W i : ℝ) ≤ Real.log (1+x i) := by
    apply le_trans _ (log_return (hx i))
    have hw0 : (0:ℝ) ≤ W i := by exact_mod_cast (hw i).1
    have hw1 : (W i : ℝ) ≤ 1 := by exact_mod_cast (hw i).2
    have he' : |(e i : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast he i
    have he2 : (e i : ℝ)^2 ≤ 1 := by
      nlinarith [sq_abs (e i : ℝ), mul_nonneg (abs_nonneg (e i : ℝ)) (sub_nonneg.mpr he')]
    have hw2 : (W i : ℝ)^2 ≤ W i := by nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hw1)]
    have H := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (sq_nonneg (W i : ℝ)) he2).trans hw2) (sq_nonneg (s : ℝ))
    dsimp [x]
    nlinarith only [H]
  have H := (sum_le_sum (s := range k) fun i _ => each i).trans (hlog.trans hC.le)
  simp only [x,sum_sub_distrib,mul_assoc,← mul_sum] at H
  simp only [mul_assoc]
  exact_mod_cast H

/-- Feedback calibration for programs compiled from the sample index and today's date.
The same weight must be produced on every day from its observation onward. This allows
compilers to recover a past observation date by a search bounded by the current day. -/
theorem expressible_dynamic_weighted_calibration.onDay [DecidableEq Atom]
    (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hr : Primrec₂ fun i t => decide (N i ≤ t)) (hcφ : Primrec φ)
    (hcD : Primrec D) {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hfb : ∀ i, decidedAt D (φ i) (N (i+1)) = true)
    {prog : ℕ → ℕ → PriceExpr Atom} (hc : Primrec₂ prog)
    (hp : ∀ i t, N i ≤ t → (prog i t).Produces t P (W i))
    (hb : ∀ i, W i ∈ Set.Icc 0 1) (hdiv : Tendsto (fun k => ∑ i ∈ range k, W i) atTop atTop) :
    Tendsto (weightedMean W (fun i => (((φ i).eval v).toNat : ℚ) - P (N i) (φ i)))
      atTop (𝓝 0) := by
  let e i := (((φ i).eval v).toNat : ℚ) - P (N i) (φ i)
  have he i : |e i| ≤ 1 := by
    have H := hLI.1 (N i) (φ i)
    dsimp [e]
    cases (φ i).eval v <;> rw [abs_le] <;> norm_num <;> constructor <;> linarith [H.1,H.2]
  have bound (s : ℚ) (hs : |s| ≤ 1/2) : ∃ C : ℚ, ∀ k,
      s*(∑ i ∈ range k, W i*e i) - 2*s^2*(∑ i ∈ range k, W i) ≤ C := by
    obtain ⟨B,hB⟩ := bounded_feedback_capital hLI hN hr hcφ hcD hv hfb hc hp
      (fun i => by simpa [abs_of_nonneg (hb i).1] using (hb i).2) s hs
    exact linear_return_bound hs hb he hB
  have small (ε : ℚ) (hε : 0 < ε) : ∀ᶠ k in atTop, |weightedMean W e k| < ε := by
    let s := min (ε/4) (1/2)
    have hs : 0 < s := lt_min (by positivity) (by norm_num)
    have hs1 : s ≤ 1/2 := min_le_right ..
    have hs2 : s ≤ ε/4 := min_le_left ..
    obtain ⟨A,hA⟩ := bound s (by simpa [abs_of_pos hs] using hs1)
    obtain ⟨B,hB⟩ := bound (-s) (by simpa [abs_of_pos hs] using hs1)
    filter_upwards [hdiv.eventually_gt_atTop ((max A B)/(s*(ε/2))),
      hdiv.eventually_gt_atTop 0] with k hk hpos
    have H := (div_lt_iff₀ (mul_pos hs (half_pos hε))).mp hk
    have ha := hA k
    have hb' := hB k
    rw [weightedMean,abs_div,abs_of_pos hpos,div_lt_iff₀ hpos,abs_lt]
    have hquad : 2*s^2*(∑ i ∈ range k, W i) ≤ s*(ε/2)*(∑ i ∈ range k, W i) := by
      apply mul_le_mul_of_nonneg_right _ hpos.le
      nlinarith [mul_nonneg hs.le (show 0 ≤ ε/4-s by linarith)]
    constructor
    · apply (mul_lt_mul_iff_right₀ hs).mp
      nlinarith only [hb',hquad,(le_max_right A B).trans_lt H]
    · apply (mul_lt_mul_iff_right₀ hs).mp
      nlinarith only [ha,hquad,(le_max_left A B).trans_lt H]
  apply tendsto_order.mpr
  exact ⟨fun a ha => (small (-a) (neg_pos.mpr ha)).mono fun k hk => by
           simpa using (abs_lt.mp hk).1,
         fun b hb' => (small b hb').mono fun k hk => (abs_lt.mp hk).2⟩

/-- With feedback by the next recognizable date, every expressible sequence of weights
of divergent mass has limiting weighted bias zero (Garrabrant et al., Theorem 4.3.8). -/
theorem expressible_dynamic_weighted_calibration [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hr : Primrec₂ fun i t => decide (N i ≤ t)) (hcφ : Primrec φ)
    (hcD : Primrec D) {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hfb : ∀ i, decidedAt D (φ i) (N (i+1)) = true)
    (hc : Primrec weight) (hp : ∀ i t, N i ≤ t → (weight i).Produces t P (W i))
    (hb : ∀ i, W i ∈ Set.Icc 0 1) (hdiv : Tendsto (fun k => ∑ i ∈ range k, W i) atTop atTop) :
    Tendsto (weightedMean W (fun i => (((φ i).eval v).toNat : ℚ) - P (N i) (φ i)))
      atTop (𝓝 0) :=
  expressible_dynamic_weighted_calibration.onDay hLI hN hr hcφ hcD hv hfb
    (prog := fun i _ => weight i) (hc.comp Primrec.fst) hp hb hdiv

/-- Next-forecast feedback gives convergence for price-dependent continuous weights
(Garrabrant et al., Theorem 4.3.8). On day `t` only elapsed dates are reconstructed. -/
theorem dynamic_weighted_calibration [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hcN : Primrec₂ fun i t => decide (N i ≤ t))
    (hcφ : Primrec φ) (hcD : Primrec D)
    {v : Atom → Bool} (hv : ∀ n, IsWorld D n v)
    (hfb : ∀ i, decidedAt D (φ i) (N (i+1)) = true)
    {w : ℚ → ℚ} (hw : ExpressibleWeight Atom w)
    (hdiv : Tendsto (fun k => ∑ i ∈ range k, w (P (N i) (φ i))) atTop atTop) :
    Tendsto (weightedMean (fun i => w (P (N i) (φ i)))
      (fun i => (((φ i).eval v).toNat : ℚ) - P (N i) (φ i))) atTop (𝓝 0) := by
  exact expressible_dynamic_weighted_calibration.onDay hLI hN hcN hcφ hcD hv hfb
    (prog := fun i t => hw.compile (sampledPrice N φ i t))
    (hw.primrec.comp (primrec_sampledPrice hcN hcφ))
    (fun i t ht => hw.produces (sampledPrice_produces i t ht)) (fun i => hw.bounds (hLI.1 ..)) hdiv

/-- Trapezoidal price filter with plateau `[a,b]` and linear shoulders of width `δ`. -/
def trapezoidWeight (a b δ x : ℚ) : ℚ :=
  max 0 (min 1 (min ((x-(a-δ))*δ⁻¹) (((b+δ)-x)*δ⁻¹)))

theorem trapezoidWeight_mem_Icc (a b δ x : ℚ) : trapezoidWeight a b δ x ∈ Set.Icc 0 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem trapezoidWeight_one {a b δ x : ℚ} (hδ : 0 < δ) (hx : x ∈ Set.Icc a b) :
    trapezoidWeight a b δ x = 1 := by
  have hl : 1 ≤ (x-(a-δ))*δ⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hδ]; linarith [hx.1]
  have hr : 1 ≤ ((b+δ)-x)*δ⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ hδ]; linarith [hx.2]
  simp [trapezoidWeight, min_eq_left (le_min hl hr)]

theorem trapezoidWeight_pos_iff {a b δ x : ℚ} (hδ : 0 < δ) :
    0 < trapezoidWeight a b δ x ↔ x ∈ Set.Ioo (a-δ) (b+δ) := by
  simp [trapezoidWeight,lt_min_iff,mul_pos_iff_of_pos_right (inv_pos.mpr hδ),Set.mem_Ioo]

theorem trapezoidWeight_eq_zero_iff {a b δ x : ℚ} (hδ : 0 < δ) :
    trapezoidWeight a b δ x = 0 ↔ x ∉ Set.Ioo (a-δ) (b+δ) := by
  rw [← trapezoidWeight_pos_iff hδ,not_lt]
  exact ⟨fun h => h.le,fun h => h.antisymm (trapezoidWeight_mem_Icc ..).1⟩

/-- A postfix expression for the trapezoid, applicable to any current or historical quote. -/
def trapezoidWeightExpr (Atom : Type) [Primcodable Atom] (a b δ : ℚ) :
    ExpressibleWeight Atom (trapezoidWeight a b δ) where
  compile e := binary 3 (literal 0) (minimum (literal 1) (minimum
    (binary 2 (binary 1 e (literal (a-δ))) (literal δ⁻¹))
    (binary 2 (binary 1 (literal (b+δ)) e) (literal δ⁻¹))))
  primrec := by unfold minimum binary; primrec_tac
  produces he := produces_binary (produces_literal 0 _ _) (produces_minimum (produces_literal 1 _ _)
    (produces_minimum
      (produces_binary (produces_binary he (produces_literal _ _ _) 1) (produces_literal _ _ _) 2)
      (produces_binary (produces_binary (produces_literal _ _ _) he 1)
        (produces_literal _ _ _) 2))) 3
  bounds _ := trapezoidWeight_mem_Icc ..

private theorem frequency_in_buffer {a b δ ε : ℚ} (hδ : 0 < δ)
    (price truth : ℕ → ℚ) (k : ℕ) :
    let W i := trapezoidWeight a b δ (price i)
    0 < (∑ i ∈ range k, W i) →
    |weightedMean W (fun i => truth i - price i) k| < ε →
    weightedMean W truth k ∈ Set.Ioo (a-δ-ε) (b+δ+ε) := by
  intro W hpos hcal
  have hparts i :
      W i*(a-δ) ≤ W i*price i ∧ W i*price i ≤ W i*(b+δ) := by
    rcases (le_max_left 0 _ : 0 ≤ W i).eq_or_lt with h | h
    · change 0 = W i at h
      simp [← h]
    · have hp := (trapezoidWeight_pos_iff hδ).mp h
      exact ⟨mul_le_mul_of_nonneg_left hp.1.le h.le,mul_le_mul_of_nonneg_left hp.2.le h.le⟩
  have hl : a-δ ≤ weightedMean W price k := by
    apply (le_div_iff₀ hpos).mpr
    simpa only [sum_mul,mul_comm (a-δ)] using (sum_le_sum (s := range k) fun i _ => (hparts i).1)
  have hr : weightedMean W price k ≤ b+δ := by
    apply (div_le_iff₀ hpos).mpr
    simpa only [sum_mul,mul_comm (b+δ)] using (sum_le_sum (s := range k) fun i _ => (hparts i).2)
  rw [weightedMean_sub,abs_lt] at hcal
  exact ⟨by linarith [hcal.1],by linarith [hcal.2]⟩

/-- Under unrestricted decision delays (Garrabrant et al., Theorem 4.3.3), the truth frequency
returns arbitrarily close to the buffered interval. Prices beyond the shoulders have zero weight. -/
theorem frequently_dynamic_interval_calibration [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hcN : Primrec N) (hcφ : Primrec φ) (hcD : Primrec D)
    {v : Atom → Bool} (hv : ∀ n, IsWorld D n v) (hend : ∀ i, ∃ n, decidedAt D (φ i) n = true)
    (a b : ℚ) {δ : ℚ} (hδ : 0 < δ)
    (hdiv : Tendsto (fun k => ∑ i ∈ range k, trapezoidWeight a b δ (P (N i) (φ i))) atTop atTop)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, weightedMean (fun i => trapezoidWeight a b δ (P (N i) (φ i)))
      (fun i => (((φ i).eval v).toNat : ℚ)) k ∈ Set.Ioo (a-δ-ε) (b+δ+ε) := by
  have H := frequently_dynamic_weighted_calibration hLI hN hcN hcφ hcD hv hend
    (trapezoidWeightExpr Atom a b δ) hdiv hε
  exact (H.and_eventually (hdiv.eventually_gt_atTop 0)).mono fun k h =>
    frequency_in_buffer hδ _ _ k h.2 h.1

/-- With next-forecast feedback, the dynamically filtered frequency eventually belongs to
every open enlargement of the buffered interval, regardless of prices on the other dates. -/
theorem dynamic_interval_calibration [DecidableEq Atom] (hLI : IsLogicalInductor D P)
    (hN : StrictMono N) (hcN : Primrec₂ fun i t => decide (N i ≤ t))
    (hcφ : Primrec φ) (hcD : Primrec D)
    {v : Atom → Bool} (hv : ∀ n, IsWorld D n v) (hfb : ∀ i, decidedAt D (φ i) (N (i+1)) = true)
    (a b : ℚ) {δ : ℚ} (hδ : 0 < δ)
    (hdiv : Tendsto (fun k => ∑ i ∈ range k, trapezoidWeight a b δ (P (N i) (φ i))) atTop atTop)
    {ε : ℚ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, weightedMean (fun i => trapezoidWeight a b δ (P (N i) (φ i)))
      (fun i => (((φ i).eval v).toNat : ℚ)) k ∈ Set.Ioo (a-δ-ε) (b+δ+ε) := by
  have H := dynamic_weighted_calibration hLI hN hcN hcφ hcD hv hfb
    (trapezoidWeightExpr Atom a b δ) hdiv
  filter_upwards [H.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε),
    hdiv.eventually_gt_atTop 0] with k h hk
  exact frequency_in_buffer hδ _ _ k hk (abs_lt.mpr h)

/-- At each successor day, advance the forecast index if today's sentence has settled. -/
private def settledCount (c : Code) (t : ℕ) : ℕ :=
  Nat.rec 0 (fun day i => if decidedAt D_eval (.atom (c,i,1)) day then i+1 else i) t

private theorem primrec_settledCount : Primrec₂ settledCount := by
  apply Primrec.nat_rec (g := fun (c : Code) (p : ℕ × ℕ) =>
    if decidedAt D_eval (.atom (c,p.2,1)) p.1 then p.2+1 else p.2) (Primrec.const 0)
  primrec_tac [primrec_decidedAt primrec_D_eval,Sent.primrec_atom]

/-- A partial recursive program can wait for its own forecast index to be reached.
It returns one exactly when the price on the first such day is below one half. -/
private theorem diagonal_feedback_dates :
    ∃ (N : ℕ → ℕ) (φ : ℕ → Sent EvalAtom), StrictMono N ∧
      (Primrec₂ fun i t => decide (N i ≤ t)) ∧ Primrec φ ∧
      (∀ i, decidedAt D_eval (φ i) (N (i+1)) = true) ∧
      ∀ i, (φ i).eval trueVal = decide (logicalInductor D_eval (N i) (φ i) < 1/2) := by
  let bit (c : Code) (i t : ℕ) := decide (logicalInductor D_eval t (.atom (c,i,1)) < 1/2)
  let run (c : Code) (i : ℕ) := (Nat.rfind fun t =>
    Part.some (decide (i ≤ settledCount c t))).map fun t => (bit c i t).toNat
  have hcRun : Partrec₂ run := by
    apply Partrec.map (Partrec.rfind _)
    · unfold bit
      simp only [lt_iff_not_ge]
      have hle := Fraction.primrec_le.decide.to_comp
      computable_tac [computable_logicalInductor primrec_D_eval,Sent.primrec_atom.to_comp]
    · apply Computable₂.partrec₂
      computable_tac [primrec_settledCount.to_comp]
  obtain ⟨c,hc⟩ := Code.fixed_point₂ hcRun
  let count := settledCount c
  let φ (i : ℕ) : Sent EvalAtom := .atom (c,i,1)
  have step t : count (t+1) = if decidedAt D_eval (φ (count t)) t then count t+1 else count t :=
    rfl
  have mono : Monotone count := monotone_nat_of_le_succ fun t => by rw [step]; split <;> omega
  have output (i : ℕ) (h : ∃ t, i ≤ count t) :
      (bit c i (Nat.find h)).toNat ∈ c.eval i := by
    rw [congrFun hc i]
    apply Part.mem_map _
    apply Nat.mem_rfind.mpr
    constructor
    · simp [← show count = settledCount c from rfl,Nat.find_spec h]
    · intro m hm
      simp [← show count = settledCount c from rfl,Nat.find_min h hm]
  have reach (i : ℕ) : ∃ t, i ≤ count t := by
    induction i with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ i ih =>
      obtain ⟨u,hu⟩ : ∃ u, decidedAt D_eval (φ i) u = true := by
        have H := output i ih
        cases h : bit c i (Nat.find ih) with
        | true =>
          obtain ⟨n,hn⟩ := provable_eval_output (by simpa [h] using H : 1 ∈ c.eval i)
          exact ⟨n,by simp [φ,decidedAt,mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩]⟩
        | false =>
          obtain ⟨n,hn⟩ := disprovable_other_eval_output (by simpa [h] using H : 0 ∈ c.eval i)
            (show (0:ℕ) ≠ 1 by decide)
          exact ⟨n,by simp [φ,decidedAt,mem_cumThms_iff.mpr ⟨n,le_rfl,hn⟩]⟩
      let t := max u (Nat.find ih)
      have hi : i ≤ count t := (Nat.find_spec ih).trans (mono (le_max_right ..))
      refine ⟨t+1,?_⟩
      rcases hi.eq_or_lt with h | h
      · rw [step,← h,decidedAt_mono _ _ (le_max_left u (Nat.find ih)) hu]
        simp
      · exact h.trans_le (mono t.le_succ)
  let N i := Nat.find (reach i)
  have at_day i t : N i ≤ t ↔ i ≤ count t :=
    ⟨fun h => (Nat.find_spec (reach i)).trans (mono h), Nat.find_min' (reach i)⟩
  have feedback i : N i < N (i+1) ∧ decidedAt D_eval (φ i) (N (i+1)) = true := by
    have ha := Nat.find_spec (reach (i+1))
    change i+1 ≤ count (N (i+1)) at ha
    cases hh : N (i+1) with
    | zero => rw [hh] at ha; exact False.elim (by change i+1 ≤ 0 at ha; omega)
    | succ t =>
      have hl : ¬ i+1 ≤ count t := fun h => by have := (at_day _ _).mpr h; omega
      rw [hh,step] at ha
      split at ha <;> rename_i ht
      · have hi : count t = i := by omega
        rw [hi] at ht
        exact ⟨Nat.lt_succ_of_le ((at_day _ _).mpr hi.ge),decidedAt_mono _ _ t.le_succ ht⟩
      · omega
  refine ⟨N,φ,strictMono_nat_of_lt_succ (fun i => (feedback i).1),?_,
    by unfold φ; primrec_tac [Sent.primrec_atom],fun i => (feedback i).2,?_⟩
  · have hcount : Primrec count := primrec_settledCount.comp (Primrec.const c) Primrec.id
    have hr' : Primrec₂ fun i t => decide (i ≤ count t) :=
      Primrec.nat_le.decide.comp Primrec.fst (hcount.comp Primrec.snd)
    exact hr'.of_eq fun i t => by simp only [at_day]
  · intro i
    classical
    change decide (1 ∈ c.eval i) = bit c i (N i)
    rw [Part.eq_some_iff.mpr (output i (reach i))]
    cases bit c i (N i) <;> simp

/-- All the feedback and divergent-mass hypotheses hold simultaneously on the canonical
market for the interior plateau `[1/3, 2/3]`, with shoulders ending at `1/4` and `3/4`.
The program settles its atom against its own forecast. Betting towards one half then
bounds the total squared deviation of the sampled prices from one half. -/
theorem exists_nonvacuous_dynamic_interval_calibration :
    ∃ (N : ℕ → ℕ) (φ : ℕ → Sent EvalAtom),
      IsLogicalInductor D_eval (logicalInductor D_eval) ∧ Primrec D_eval ∧
      (∀ t, IsWorld D_eval t trueVal) ∧ StrictMono N ∧
      (Primrec₂ fun i t => decide (N i ≤ t)) ∧ Primrec φ ∧
      (∀ i, decidedAt D_eval (φ i) (N (i+1)) = true) ∧
      0 < (1/3 - 1/12 : ℚ) ∧ (2/3 + 1/12 : ℚ) < 1 ∧
      let W i := trapezoidWeight (1/3) (2/3) (1/12) (logicalInductor D_eval (N i) (φ i))
      Tendsto (fun k => ∑ i ∈ range k, W i) atTop atTop ∧
      ∀ ε : ℚ, 0 < ε → ∀ᶠ k in atTop,
        weightedMean W (fun i => (((φ i).eval trueVal).toNat : ℚ)) k ∈ Set.Ioo (1/4-ε) (3/4+ε) := by
  obtain ⟨N,φ,hN,hr,hφ,hfb,hbit⟩ := diagonal_feedback_dates
  let P := logicalInductor D_eval
  have hLI : IsLogicalInductor D_eval P := isLogicalInductor_logicalInductor _
  let p i := P (N i) (φ i)
  let w i := 1/2-p i
  let e i := (((φ i).eval trueVal).toNat : ℚ) - p i
  let g i := (1/2 : ℚ)*w i*e i
  let W i := trapezoidWeight (1/3) (2/3) (1/12) (p i)
  let prog i t := binary 1 (literal (1/2)) (sampledPrice N φ i t)
  have hc : Primrec₂ prog := (show Primrec (fun a : PriceExpr EvalAtom =>
    binary 1 (literal (1/2)) a) by unfold binary; primrec_tac).comp (primrec_sampledPrice hr hφ)
  have hp i t (h : N i ≤ t) : (prog i t).Produces t P (w i) :=
    produces_binary (produces_literal _ _ _) (sampledPrice_produces i t h) 1
  have hw i : |w i| ≤ 1 := by
    have h := hLI.1 (N i) (φ i)
    change |1/2-P (N i) (φ i)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  obtain ⟨B,hB⟩ := bounded_feedback_capital hLI hN hr hφ primrec_D_eval isWorld_D_eval hfb
    hc hp hw (1/2) (by norm_num)
  have hedge i : (w i)^2 ≤ 2*g i := by
    dsimp only [g,e]
    rw [hbit]
    change (1/2-p i)^2 ≤ 2*(1/2*(1/2-p i)*((decide (p i < 1/2)).toNat-p i))
    by_cases h : p i < 1/2
    · rw [decide_eq_true h]; norm_num; nlinarith
    · rw [decide_eq_false h]; norm_num; nlinarith
  have hg i : 0 ≤ g i := by linarith [sq_nonneg (w i),hedge i]
  have sum_le k : 1 + ∑ i ∈ range k, g i ≤ ∏ i ∈ range k, (1+g i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,prod_range_succ]
      have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+g k by linarith [hg k])
      nlinarith only [h,mul_nonneg (sum_nonneg (s := range k) fun i _ => hg i) (hg k)]
  have mass i : 1 ≤ W i + 72*g i := by
    by_cases hi : p i ∈ Set.Icc (1/3) (2/3)
    · rw [show W i = 1 from trapezoidWeight_one (by norm_num) hi]
      linarith [hg i]
    · have H := (trapezoidWeight_mem_Icc (1/3) (2/3) (1/12) (p i)).1
      change 0 ≤ W i at H
      have hh := hedge i
      dsimp only [w] at hh
      simp only [Set.mem_Icc,not_and_or,not_le] at hi
      rcases hi with hi | hi
      · nlinarith [mul_nonneg (show 0 ≤ 1/3-p i by linarith) (show 0 ≤ 2/3-p i by linarith)]
      · nlinarith [mul_nonneg (show 0 ≤ p i-1/3 by linarith) (show 0 ≤ p i-2/3 by linarith)]
  have hdiv : Tendsto (fun k => ∑ i ∈ range k, W i) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    obtain ⟨n,hn⟩ := exists_nat_gt (a+72*B)
    filter_upwards [eventually_ge_atTop n] with k hk
    have H := sum_le_sum (s := range k) fun i _ => mass i
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum] at H
    have hb := (sum_le k).trans (hB k)
    change a ≤ ∑ i ∈ range k, W i
    linarith [show (n:ℚ) ≤ k by exact_mod_cast hk]
  refine ⟨N,φ,hLI,primrec_D_eval,isWorld_D_eval,hN,hr,hφ,hfb,by norm_num,by norm_num,hdiv,?_⟩
  intro ε hε
  have H := dynamic_interval_calibration hLI hN hr hφ primrec_D_eval isWorld_D_eval hfb
    (1/3) (2/3) (δ := 1/12) (by norm_num) hdiv hε
  exact (show (1/3-1/12 : ℚ) = 1/4 by norm_num) ▸
    (show (2/3+1/12 : ℚ) = 3/4 by norm_num) ▸ H

/-- One fixed buffered interval fails eventual calibration for the geometric-block
sequence. Its accumulated filter weight diverges, yet the truth frequency leaves even
a strictly wider interval infinitely often. -/
theorem eventually_decided_interval_need_not_converge :
    ∃ (φ : ℕ → Sent EvalAtom) (a b : ℚ), Primrec φ ∧
      (∀ j, ∃ n, decidedAt D_eval (φ j) n = true) ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      let W i := trapezoidWeight a b (1/48) (logicalInductor D_eval i (φ i))
      Tendsto (fun k => ∑ i ∈ range k, W i) atTop atTop ∧
      ∃ᶠ k in atTop, weightedMean W (fun i => (((φ i).eval trueVal).toNat : ℚ)) k ∉
        Set.Icc (a-1/24) (b+1/24) := by
  obtain ⟨φ,bit,hφ,hd,hblocks⟩ := diagonal_blocks
  obtain ⟨side,hside⟩ : ∃ b, ∃ᶠ k in atTop, bit k = b := by
    by_cases h : ∃ᶠ k in atTop, bit k = true
    · exact ⟨true,h⟩
    · exact ⟨false,(not_frequently.mp h).frequently.mono fun k hk => Bool.eq_false_iff.mpr hk⟩
  let a : ℚ := if side then 0 else 1/4
  let b : ℚ := if side then 3/4 else 1
  let p i := logicalInductor D_eval i (φ i)
  let y i := (((φ i).eval trueVal).toNat : ℚ)
  let W i := trapezoidWeight a b (1/48) (p i)
  let mass n := ∑ i ∈ range n, W i
  let truth n := ∑ i ∈ range n, W i * y i
  have hp i : p i ∈ Set.Icc 0 1 := (isLogicalInductor_logicalInductor D_eval).1 i (φ i)
  have hw i : W i ∈ Set.Icc 0 1 := (trapezoidWeightExpr EvalAtom a b (1/48)).bounds (hp i)
  have bounds n : 0 ≤ truth n ∧ truth n ≤ mass n ∧ mass n ≤ n := by
    have hy i : y i ∈ Set.Icc 0 1 := by unfold y; cases (φ i).eval trueVal <;> norm_num
    exact ⟨sum_nonneg fun i _ => mul_nonneg (hw i).1 (hy i).1,
      sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).1 (hy i).2,
      by simpa using sum_le_sum (s := range n) (fun i _ => (hw i).2)⟩
  have endpoint (k : ℕ) (hk : bit k = side) :
      5*(16:ℚ)^k ≤ mass (16^(k+1)) ∧
      truth (16^(k+1)) / mass (16^(k+1)) ∉ Set.Icc (a-1/24) (b+1/24) := by
    let m : ℕ := 16^k
    let L := 15*m
    let M := ∑ i ∈ range L, W (m+i)
    let total := ∑ i ∈ range L, p (m+i)
    obtain ⟨hy,hbit⟩ := hblocks k
    change bit k = true ↔ total < (L:ℚ)/2 at hbit
    have hb i (hi : i < L) : y (m+i) = (side.toNat : ℚ) := by
      change (((φ (16^k+i)).eval trueVal).toNat : ℚ) = _
      rw [hy i hi,hk]
    have hend : 16^(k+1) = m+L := by rw [pow_succ]; change m*16 = m+15*m; omega
    have hmend : mass (16^(k+1)) = mass m + M := hend ▸ sum_range_add ..
    have hyend : truth (16^(k+1)) = truth m + M * side.toNat := by
      rw [hend]
      dsimp only [truth,M]
      rw [sum_range_add,sum_mul]
      congr 1
      exact sum_congr rfl fun i hi => by rw [hb i (mem_range.mp hi)]
    have hm0 : (0:ℚ) < m := by positivity
    have hL : (L:ℚ) = 15*(m:ℚ) := by simp [L]
    have hmass : 5*(m:ℚ) ≤ M := by
      cases hs : side with
      | false =>
        have price i : 4*p i ≤ 1 + 3*W i := by
          by_cases hi : 1/4 ≤ p i
          · have hw' : W i = 1 := trapezoidWeight_one (by norm_num : 0 < (1/48:ℚ))
              (by simpa [a,b,hs] using And.intro hi (hp i).2)
            linarith [hw',(hp i).2]
          · linarith [(hw i).1]
        have h := sum_le_sum (s := range L) fun i _ => price (m+i)
        simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h
        change 4*total ≤ (L:ℚ) + 3*M at h
        have hh : ¬bit k = true := by simp [hk,hs]
        linarith [le_of_not_gt (fun h => hh (hbit.mpr h))]
      | true =>
        have price i : 3 ≤ 3*W i + 4*p i := by
          by_cases hi : p i ≤ 3/4
          · have hw' : W i = 1 := trapezoidWeight_one (by norm_num : 0 < (1/48:ℚ))
              (by simpa [a,b,hs] using And.intro (hp i).1 hi)
            linarith [hw',(hp i).1]
          · linarith [(hw i).1]
        have h := sum_le_sum (s := range L) fun i _ => price (m+i)
        simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at h
        change (L:ℚ)*3 ≤ 3*M + 4*total at h
        linarith [hbit.mp (hk.trans hs)]
    have hprev := bounds m
    have hden : 0 < mass m + M := by linarith [hprev.1,hprev.2.1]
    rw [hmend,hyend]
    constructor
    · have hmcast : (m:ℚ) = 16^k := by simp [m]
      linarith [hprev.1,hprev.2.1]
    · intro hin
      cases hs : side with
      | false =>
        have hl := (le_div_iff₀ hden).mp hin.1
        norm_num [a,hs] at hl
        linarith [hprev.1,hprev.2.1,hprev.2.2]
      | true =>
        have hu := (div_le_iff₀ hden).mp hin.2
        norm_num [b,hs] at hu
        linarith [hprev.2.1,hprev.2.2,hprev.1]
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (16:ℕ))
  have hdiv : Tendsto mass atTop atTop := by
    apply Monotone.tendsto_atTop_atTop (fun i j hij => sum_le_sum_of_subset_of_nonneg
      (range_mono hij) (fun k _ _ => (hw k).1))
    intro r
    have hreal := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (16:ℚ))
    obtain ⟨k,hk,hr⟩ := (hside.and_eventually (hreal.eventually_ge_atTop r)).exists
    exact ⟨16^(k+1),hr.trans ((by linarith [pow_pos (by norm_num : (0:ℚ)<16) k] :
      (16:ℚ)^k ≤ 5*16^k).trans (endpoint k hk).1)⟩
  refine ⟨φ,a,b,hφ,hd,by cases h : side <;> norm_num [a,h],by cases h : side <;> norm_num [a,b,h],
    by cases h : side <;> norm_num [b,h],hdiv,?_⟩
  apply frequently_atTop.mpr
  intro n
  obtain ⟨k,hk,hn⟩ :=
    (hside.and_eventually ((hpow.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop n)).exists
  exact ⟨16^(k+1),hn,(endpoint k hk).2⟩

end Calibration

#print axioms CoherentProbability.le_of_provable_imp
#print axioms CoherentProbability.add_of_disjoint
#print axioms exists_price_clusterPt
#print axioms coherentProbability_of_clusterPt
#print axioms exists_coherent_price_clusterPt
#print axioms CoherentProbability.eq_of_equiv
#print axioms CoherentProbability.top
#print axioms CoherentProbability.eq_zero_of_disprovable
#print axioms tendsto_zero_of_disprovable
#print axioms halting_limit_coherence
#print axioms halting_limit_eq_reflective_query
#print axioms fixed_day_diagonal_limit
#print axioms reflective_liar_no_deterministic_limit
#print axioms Calibration.eventually_decided_bias_need_not_tendsto_zero
#print axioms Calibration.ExpressibleWeight.const
#print axioms Calibration.ExpressibleWeight.id
#print axioms Calibration.ExpressibleWeight.mul
#print axioms Calibration.ExpressibleWeight.one_sub
#print axioms Calibration.weightedMean
#print axioms Calibration.weightedMean_sub
#print axioms Calibration.weightedMean_const
#print axioms Calibration.frequently_expressible_weighted_calibration
#print axioms Calibration.frequently_dynamic_weighted_calibration
#print axioms Calibration.expressible_dynamic_weighted_calibration.onDay
#print axioms Calibration.expressible_dynamic_weighted_calibration
#print axioms Calibration.dynamic_weighted_calibration
#print axioms Calibration.trapezoidWeight
#print axioms Calibration.trapezoidWeight_mem_Icc
#print axioms Calibration.trapezoidWeight_one
#print axioms Calibration.trapezoidWeight_pos_iff
#print axioms Calibration.trapezoidWeight_eq_zero_iff
#print axioms Calibration.trapezoidWeightExpr
#print axioms Calibration.frequently_dynamic_interval_calibration
#print axioms Calibration.dynamic_interval_calibration
#print axioms Calibration.exists_nonvacuous_dynamic_interval_calibration
#print axioms Calibration.eventually_decided_interval_need_not_converge

end SOA.Agency.LogicalInduction
