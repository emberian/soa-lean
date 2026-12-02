import SOA.Agency.ReflectiveOracle.Completion

set_option autoImplicit false

/-!
# Sampling completed probabilities with a reflective oracle

A self-referential Bernoulli comparison realizes systems of probability equations.
Dyadic expansions, finite products, countable geometric mixtures and posterior odds
then give a single oracle machine generating the universal reflective mixture.
All programs work uniformly over reflective oracles.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

private theorem specTree_draw {cmd : List Bool → OracleCmd} {tr : List Bool} (O : Query → ℝ)
    (D : ℕ) (d : OracleDraw) (hd : cmd tr = .draw d) :
    (specTree cmd O (D + 1) tr).1 =
      d.prob O * (specTree cmd O D (tr ++ [true])).1 +
        (1 - d.prob O) * (specTree cmd O D (tr ++ [false])).1 := by
  rw [specTree_succ, hd]
  rfl

/-- The probability of accepting a Bernoulli draw, optionally reversing its two outcomes. -/
def signedBias (neg : Bool) (p : ℝ) : ℝ := if neg then 1 - p else p

/-- Realize a system of simultaneous Bernoulli equations by reflective queries. At state
`x` the right side first draws a selector, then a possibly complemented child. Each of the
three draws may query any state of the same system, including `x` itself. -/
theorem exists_reflective_mux {α : Type} [Primcodable α] [Inhabited α]
    (sel : Code × α → OracleDraw) (branch : Code × α × Bool → OracleDraw)
    (neg : α × Bool → Bool) (hs : Computable sel) (hb : Computable branch) (hn : Computable neg) :
    ∃ C : Code, ∀ {O : Query → ℝ}, IsReflectiveOracle O → ∀ x : α,
      O ⟨C, encode x, halfThresh⟩ =
        (sel (C, x)).prob O * signedBias (neg (x, true)) ((branch (C, x, true)).prob O) +
        (1 - (sel (C, x)).prob O) * signedBias (neg (x, false)) ((branch (C, x, false)).prob O) := by
  let cmd (c : Code) (x : α) (tr : List Bool) : OracleCmd :=
    if tr.isEmpty then .draw (.coin halfThresh)
    else if !tr.headD false then
      if tr.length = 1 then .draw (.query ⟨c, encode x, halfThresh⟩) else .halt (!tr.getLastD false)
    else if tr.length = 1 then .draw (sel (c, x))
    else if tr.length = 2 then .draw (branch (c, x, tr.getLastD false))
    else .halt (Bool.xor (neg (x, (tr[1]?).getD false)) (tr.getLastD false))
  let step (p : Code × ℕ × List Bool) := cmd p.1 ((decode p.2.1).getD default) p.2.2
  obtain ⟨C, hC⟩ := exists_selfStepCode (cmd := step) (by unfold step cmd; oracle_computable)
  refine ⟨C, fun {O} hO x => ?_⟩
  have he tr : Code.eval C (encode (encode x, tr)) = Part.some (encode (cmd C x tr)) := by
    simpa [step] using hC (encode x) tr
  have bound : IsBoundedCmd 4 (cmd C x) [] := by
    apply IsBoundedCmd.draw (.coin halfThresh) rfl
    · apply IsBoundedCmd.draw (sel (C, x)) rfl
      all_goals apply IsBoundedCmd.draw _ rfl <;> exact .halt _ rfl
    · exact .draw (.query _) rfl (.halt _ rfl) (.halt _ rfl)
  let p := O ⟨C, encode x, halfThresh⟩
  let f := (sel (C, x)).prob O * signedBias (neg (x, true)) ((branch (C, x, true)).prob O) +
        (1 - (sel (C, x)).prob O) * signedBias (neg (x, false)) ((branch (C, x, false)).prob O)
  have hchild (b : Bool) : (specTree (cmd C x) O 2 [true, b]).1 =
      signedBias (neg (x, b)) ((branch (C, x, b)).prob O) := by
    rw [specTree_draw O 1 (branch (C, x, b)) rfl]
    cases hv : neg (x, b) <;> simp [specTree, OracleDraw.prob, cmd, hv, signedBias]
  have hsel : (specTree (cmd C x) O 3 [true]).1 = f := by
    rw [specTree_draw O 2 (sel (C, x)) rfl]; exact congrArg₂ (· + ·)
      (congrArg (_ * ·) (hchild true)) (congrArg (_ * ·) (hchild false))
  have ha : acceptProb C (encode x) O = (f + (1 - p)) / 2 := by
    rw [acceptProb_of_bounded he bound O, specTree_draw O 3 (.coin halfThresh) rfl]
    change clamp01 (threshVal halfThresh) * (specTree _ O 3 [true]).1 + _ * _ = _
    rw [hsel]
    change _ * f + (1 - clamp01 (threshVal halfThresh)) *
      (clamp01 p * 0 + (1 - clamp01 p) * 1) = _
    rw [clamp01_of_mem_Icc (hO.mem_Icc _), threshVal_halfThresh, clamp01_of_mem_Icc (by norm_num)]
    ring
  have positive (d : OracleDraw) (n : Bool) : signedBias n (d.prob O) ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hl, hu⟩ := d.prob_mem_Icc O
    cases n <;> simp only [signedBias, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;> constructor <;> linarith
  obtain ⟨sl, su⟩ := (sel (C, x)).prob_mem_Icc O
  obtain ⟨tl, tu⟩ := positive (branch (C,x,true)) (neg (x,true))
  obtain ⟨fl, fu⟩ := positive (branch (C,x,false)) (neg (x,false))
  have hf0 : 0 ≤ f := add_nonneg (mul_nonneg sl tl) (mul_nonneg (sub_nonneg.mpr su) fl)
  have hf1 : f ≤ 1 := by
    dsimp only [f]
    nlinarith [mul_nonneg sl (sub_nonneg.mpr tu),
      mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr fu)]
  have hh := acceptProb_add_rejectProb_eq_one_of_bounded he bound O
  obtain ⟨hl, hu⟩ := hO.compare hh halfThresh
  rw [threshVal_halfThresh, ha] at hl hu
  change p = f
  rcases lt_trichotomy p f with h | h | h
  · have hp : p = 1 := hu (by linarith)
    linarith
  · exact h
  · have hp : p = 0 := hl (by linarith)
    linarith

/-- A query with the mean value of an infinite binary expansion. At a node, the oracle
chooses the next digit, and the remaining digits have half the place value. -/
private theorem exists_digit_query {α : Type} [Primcodable α] [Inhabited α]
    (digit : α → Query) (next : α × Bool → α) (hd : Computable digit) (hn : Computable next) :
    ∃ q : α → Query, Computable q ∧ ∀ {O : Query → ℝ}, IsReflectiveOracle O → ∀ x,
      O (q x) = O (digit x) * ((1 + O (q (next (x, true)))) / 2) +
        (1 - O (digit x)) * (O (q (next (x, false))) / 2) := by
  let sel (u : Code × α × Option Bool) : OracleDraw :=
    if u.2.2.isSome then .coin halfThresh else .query (digit u.2.1)
  let child (u : Code × (α × Option Bool) × Bool) : OracleDraw :=
    let x := u.2.1.1
    let bit := u.2.1.2
    if bit.isSome then
      if u.2.2 then .coin (if bit.getD false then ⟨1, 0⟩ else ⟨0, 0⟩)
      else .query ⟨u.1, encode (x, none (α := Bool)), halfThresh⟩
    else .query ⟨u.1, encode (next (x, u.2.2), some u.2.2), halfThresh⟩
  obtain ⟨C, hC⟩ := exists_reflective_mux sel child (fun _ => false)
    (by unfold sel; oracle_computable) (by unfold child; oracle_computable) (Computable.const _)
  let q (x : α) : Query := ⟨C, encode (x, none (α := Bool)), halfThresh⟩
  refine ⟨q, by unfold q; oracle_computable, fun {O} hO x => ?_⟩
  have aux (y : α) (b : Bool) : O ⟨C, encode (y, some b), halfThresh⟩ =
      ((if b then 1 else 0) + O (q y)) / 2 := by
    have H := hC hO (y, some b)
    cases b <;> simp only [sel, child, Option.isSome_some, ↓reduceIte,
      Option.getD_some, Bool.false_eq_true, signedBias, OracleDraw.prob, clamp01_of_mem_Icc (hO.mem_Icc _),
      threshVal_halfThresh, q] at H ⊢ <;> norm_num [clamp01, Set.coe_projIcc, threshVal] at H ⊢ <;> linarith
  have H := hC hO (x, none)
  simp only [sel, child, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    signedBias, OracleDraw.prob, clamp01_of_mem_Icc (hO.mem_Icc _)] at H
  simpa only [aux, Bool.false_eq_true, ↓reduceIte, zero_add] using H

/-- The completed acceptance probability is uniformly Bernoulli-samplable, including
machines whose raw execution diverges. -/
theorem exists_completedProb_query :
    ∃ q : Code × ℕ → Query, Computable q ∧ ∀ {O : Query → ℝ}, IsReflectiveOracle O →
      ∀ M x, O (q (M, x)) = completedProb M x O := by
  let digit (x : (Code × ℕ) × ℕ × ℕ) : Query :=
    ⟨x.1.1, x.1.2, ⟨2 * x.2.2 + 1, 2 ^ (x.2.1 + 1) - 1⟩⟩
  let next (u : ((Code × ℕ) × ℕ × ℕ) × Bool) :=
    (u.1.1, u.1.2.1 + 1, if u.2 then 2 * u.1.2.2 + 1 else 2 * u.1.2.2)
  obtain ⟨q, hq, h⟩ := exists_digit_query digit next (by unfold digit; oracle_computable)
    (by unfold next; oracle_computable)
  refine ⟨fun mx => q (mx, 0, 0), by oracle_computable, fun {O} hO M x => ?_⟩
  let y (s n : ℕ) := O (q ((M, x), s, n))
  let val (s n : ℕ) := ((n : ℝ) + y s n) / 2 ^ s
  have hrec (s n : ℕ) :
      let p := O (digit ((M,x),s,n))
      val s n = p * val (s+1) (2*n+1) + (1-p) * val (s+1) (2*n) := by
    intro p
    have H := h hO ((M,x),s,n)
    change y s n = p * ((1 + y (s+1) (2*n+1)) / 2) + (1-p) * (y (s+1) (2*n) / 2) at H
    simp only [val, H, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have err (k s n : ℕ) : |binSearchFrom M x O k s n - val s n| ≤ (1 / 2 : ℝ) ^ (s+k) := by
    induction k generalizing s n with
    | zero =>
      have hy : y s n ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc _
      simp only [binSearchFrom, val, Nat.add_zero, div_pow, one_pow, pow_succ]
      rw [show (2 * (n : ℝ) + 1) / (2^s * 2) - (n + y s n) / 2^s =
        (1/2 - y s n) / 2^s by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^s),
        div_le_div_iff_of_pos_right (by positivity), abs_le]
      constructor <;> linarith [hy.1, hy.2]
    | succ k ih =>
      let p := O (digit ((M,x),s,n))
      have hp : p ∈ Set.Icc (0 : ℝ) 1 := hO.mem_Icc _
      rw [binSearchFrom, clamp01_of_mem_Icc (hO.mem_Icc _), hrec]
      let a := binSearchFrom M x O k (s+1) (2*n+1) - val (s+1) (2*n+1)
      let b := binSearchFrom M x O k (s+1) (2*n) - val (s+1) (2*n)
      change |p * _ + (1-p) * _ - (p * _ + (1-p) * _)| ≤ _
      have submix (u v w z : ℝ) : p*u + (1-p)*v - (p*w + (1-p)*z) =
          p*(u-w) + (1-p)*(v-z) := by ring
      rw [submix]
      have ht := ih (s+1) (2*n+1)
      have hf := ih (s+1) (2*n)
      calc |p*a + (1-p)*b| ≤ |p*a| + |(1-p)*b| := abs_add_le _ _
        _ = p*|a| + (1-p)*|b| := by rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)]
        _ ≤ p * (1/2)^((s+1)+k) + (1-p) * (1/2)^((s+1)+k) :=
          add_le_add (mul_le_mul_of_nonneg_left ht hp.1) (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hp.2))
        _ = (1/2)^(s+(k+1)) := by rw [show s+1+k = s+(k+1) by omega]; ring
  have hlim : Tendsto (fun k => binSearchFrom M x O k 0 0) atTop (𝓝 (y 0 0)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
    intro k
    simpa only [Real.dist_eq, val, Nat.cast_zero, zero_add, pow_zero, div_one] using err k 0 0
  exact tendsto_nhds_unique hlim (tendsto_binSearchFrom M x O)

/-- Uniform Bernoulli sampling from a reflective oracle. A single computable family of
queries must work for all reflective oracles and every input. -/
def OracleSamplable {α : Type} [Primcodable α] (f : (Query → ℝ) → α → ℝ) : Prop :=
  ∃ q : α → Query, Computable q ∧ ∀ {O}, IsReflectiveOracle O → ∀ x, O (q x) = f O x

namespace OracleSamplable

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem comp {f : (Query → ℝ) → α → ℝ} (hf : OracleSamplable f) {g : β → α}
    (hg : Computable g) : OracleSamplable fun O x => f O (g x) := by
  obtain ⟨q, hq, h⟩ := hf
  exact ⟨q ∘ g, hq.comp hg, fun hO x => h hO (g x)⟩

theorem completed : OracleSamplable fun O (x : Code × ℕ) => completedProb x.1 x.2 O := by
  obtain ⟨q, hq, h⟩ := exists_completedProb_query
  exact ⟨q, hq, fun hO x => h hO x.1 x.2⟩

/-- Prefix products of oracle-samplable transition probabilities are samplable. A transition
may use the complement when the observed symbol encodes a negative outcome. -/
theorem prefixProduct [Inhabited α] [Inhabited β] (F : (Query → ℝ) → α × List β → ℝ)
    (step : (Query → ℝ) → α × List β × β → ℝ) (neg : α × List β × β → Bool)
    (hn : Computable neg) (hs : OracleSamplable step)
    (h0 : ∀ {O}, IsReflectiveOracle O → ∀ x, F O (x, []) = 1)
    (hstep : ∀ {O}, IsReflectiveOracle O → ∀ x h b, F O (x, h ++ [b]) =
      F O (x, h) * signedBias (neg (x, h, b)) (step O (x, h, b))) : OracleSamplable F := by
  obtain ⟨q, hq, H⟩ := hs
  let sel (u : Code × α × List β) : OracleDraw :=
    if u.2.2.isEmpty then .coin ⟨1, 0⟩ else .query ⟨u.1, encode (u.2.1, u.2.2.dropLast), halfThresh⟩
  let child (u : Code × (α × List β) × Bool) : OracleDraw :=
    if u.2.1.2.isEmpty then .coin ⟨1, 0⟩ else if u.2.2 then
      .query (q (u.2.1.1, u.2.1.2.dropLast, u.2.1.2.getLastD default)) else .coin ⟨0, 0⟩
  let flip (u : (α × List β) × Bool) :=
    !u.1.2.isEmpty && u.2 && neg (u.1.1, u.1.2.dropLast, u.1.2.getLastD default)
  obtain ⟨C, hC⟩ := exists_reflective_mux sel child flip
    (by unfold sel; oracle_computable)
    (by unfold child; oracle_computable)
    (by unfold flip; oracle_computable)
  refine ⟨fun x => ⟨C, encode x, halfThresh⟩, by oracle_computable, fun {O} hO ⟨x, h⟩ => ?_⟩
  induction h using List.reverseRecOn with
  | nil =>
    rw [h0 hO, hC hO]; norm_num [sel, child, flip, signedBias, OracleDraw.prob, threshVal, clamp01]
  | append_singleton h b ih =>
    rw [hC hO, hstep hO]
    have he : (h ++ [b]).isEmpty = false := by simp
    simp only [sel, child, flip, he, Bool.false_eq_true, ↓reduceIte, List.dropLast_concat,
      List.getLastD_concat, Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_and,
      OracleDraw.prob, clamp01_of_mem_Icc (hO.mem_Icc _)]
    rw [H hO, ih]
    simp [signedBias, threshVal, clamp01]

theorem cylinders : OracleSamplable fun O (x : Code × List Bool) => (completedMeasure x.1 O x.2).toReal := by
  apply prefixProduct _ (fun O (u : Code × List Bool × Bool) => completedProb u.1 (encode u.2.1) O)
    (fun u => !u.2.2) (by oracle_computable)
    (completed.comp (g := fun u : Code × List Bool × Bool => (u.1, encode u.2.1)) (by oracle_computable))
    (fun _ _ => by simp)
  intro O _ M h b
  obtain ⟨hl, hu⟩ := completedProb_mem_Icc M (encode h) O
  cases b <;> simp [completedMeasure, Kernel.pathProb_append_singleton, completedKernel,
    ENNReal.toReal_mul, signedBias, ENNReal.toReal_ofReal hl, ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]

/-- Sampling from the geometric prior on a countable family. The probability of deferring
past the first `n` components is exactly `2⁻ⁿ`. -/
theorem geometricMixture [Inhabited α] {f : (Query → ℝ) → ℕ × α → ℝ} (hf : OracleSamplable f) :
    OracleSamplable fun O x => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n+1) * f O (n,x) := by
  obtain ⟨q, hq, H⟩ := hf
  let child (u : Code × (ℕ × α) × Bool) : OracleDraw :=
    if u.2.2 then .query (q u.2.1) else .query ⟨u.1, encode (u.2.1.1+1, u.2.1.2), halfThresh⟩
  obtain ⟨C, hC⟩ := exists_reflective_mux (fun _ => .coin halfThresh) child (fun _ => false)
    (Computable.const _) (by unfold child; oracle_computable) (Computable.const _)
  refine ⟨fun x => ⟨C, encode ((0 : ℕ), x), halfThresh⟩, by oracle_computable, fun {O} hO x => ?_⟩
  let y (n : ℕ) := O ⟨C, encode (n,x), halfThresh⟩
  have hrec n : y n = (f O (n,x) + y (n+1)) / 2 := by
    have h := hC hO (n,x)
    simp only [child, ↓reduceIte, Bool.false_eq_true, signedBias, OracleDraw.prob,
      threshVal_halfThresh, clamp01_of_mem_Icc (hO.mem_Icc _),
      clamp01_of_mem_Icc (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)] at h
    rw [H hO] at h
    change y n = 1/2 * f O (n,x) + (1-1/2) * y (n+1) at h
    linarith
  have hpsum n : ∑ i ∈ range n, (1/2 : ℝ)^(i+1) * f O (i,x) = y 0 - (1/2)^n * y n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ, hrec n]; ring
  have hrem : Tendsto (fun n => (1/2 : ℝ)^n * y n) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (by positivity) (hO.mem_Icc _).1)
      (fun n => mul_le_of_le_one_right (by positivity) (hO.mem_Icc _).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hs := (hasSum_iff_tendsto_nat_of_nonneg
    (f := fun i => (1/2 : ℝ)^(i+1) * f O (i,x))
    (fun i => mul_nonneg (by positivity) ((H hO _).symm ▸ (hO.mem_Icc (q (i,x))).1)) (y 0)).2
    (by simpa only [hpsum, sub_zero] using
      (tendsto_const_nhds (x := y 0)).sub hrem)
  exact hs.tsum_eq.symm

/-- A Bernoulli race between two samplable masses. The fixed-point equation remains valid
even on histories at which both masses vanish. -/
theorem odds [Inhabited α] {a b : (Query → ℝ) → α → ℝ} (ha : OracleSamplable a)
    (hb : OracleSamplable b) :
    ∃ q : α → Query, Computable q ∧ ∀ {O}, IsReflectiveOracle O → ∀ x,
      O (q x) * (a O x + b O x) = a O x := by
  obtain ⟨qa, hqa, hA⟩ := ha
  obtain ⟨qb, hqb, hB⟩ := hb
  let child (u : Code × α × Bool) : OracleDraw := .query (if u.2.2 then qb u.2.1 else qa u.2.1)
  obtain ⟨C, hC⟩ := exists_reflective_mux (fun u => .query ⟨u.1, encode u.2, halfThresh⟩)
    child Prod.snd (by oracle_computable) (by unfold child; oracle_computable) Computable.snd
  refine ⟨fun x => ⟨C, encode x, halfThresh⟩, by oracle_computable, fun {O} hO x => ?_⟩
  have h := hC hO x
  simp only [child, signedBias, Bool.false_eq_true, ↓reduceIte, OracleDraw.prob,
    clamp01_of_mem_Icc (hO.mem_Icc _)] at h
  rw [hA hO, hB hO] at h
  linarith only [h]

/-- Multiply a samplable mass by a rational payoff in the unit interval. -/
theorem timesRational [Inhabited α] {f : (Query → ℝ) → α → ℝ} (hf : OracleSamplable f)
    (r : α → RatThresh) (hr : Computable r) (hunit : ∀ x, threshVal (r x) ∈ Set.Icc (0 : ℝ) 1) :
    OracleSamplable fun O x => f O x * threshVal (r x) := by
  obtain ⟨q, hq, H⟩ := hf
  let child (u : Code × α × Bool) : OracleDraw := .coin (if u.2.2 then r u.2.1 else ⟨0, 0⟩)
  obtain ⟨C, hC⟩ := exists_reflective_mux (fun u => .query (q u.2)) child (fun _ => false)
    (by oracle_computable) (by unfold child; oracle_computable) (Computable.const _)
  refine ⟨fun x => ⟨C, encode x, halfThresh⟩, by oracle_computable, fun {O} hO x => ?_⟩
  have h := hC hO x
  simp only [child, signedBias, Bool.false_eq_true, ↓reduceIte, OracleDraw.prob,
    clamp01_of_mem_Icc (hO.mem_Icc _), clamp01_of_mem_Icc (hunit _)] at h
  simpa [H hO, threshVal, clamp01] using h

/-- A fair mixture of two oracle experiments. -/
theorem average [Inhabited α] {f g : (Query → ℝ) → α → ℝ}
    (hf : OracleSamplable f) (hg : OracleSamplable g) :
    OracleSamplable fun O x => (f O x + g O x) / 2 := by
  obtain ⟨q, hq, H⟩ := hf
  obtain ⟨v, hv, V⟩ := hg
  let child (u : Code × α × Bool) : OracleDraw := .query (if u.2.2 then q u.2.1 else v u.2.1)
  obtain ⟨C, hC⟩ := exists_reflective_mux (fun _ => .coin halfThresh) child (fun _ => false)
    (Computable.const _) (by unfold child; oracle_computable) (Computable.const _)
  refine ⟨fun x => ⟨C, encode x, halfThresh⟩, by oracle_computable, fun {O} hO x => ?_⟩
  have h := hC hO x
  simp only [child, signedBias, Bool.false_eq_true, ↓reduceIte, OracleDraw.prob,
    threshVal_halfThresh, clamp01_of_mem_Icc (hO.mem_Icc _),
    clamp01_of_mem_Icc (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)] at h
  rw [H hO, V hO] at h
  linarith only [h]

/-- Compare two samplable scores. The resulting oracle query selects the strictly better
score with probability one and permits arbitrary randomisation at ties. -/
theorem compareScores [Inhabited α] {f g : (Query → ℝ) → α → ℝ} (hf : OracleSamplable f)
    (hg : OracleSamplable g) :
    ∃ q : α → Query, Computable q ∧ ∀ {O}, IsReflectiveOracle O → ∀ x,
      (f O x < g O x → O (q x) = 0) ∧ (g O x < f O x → O (q x) = 1) := by
  obtain ⟨qf, hfq, F⟩ := hf
  obtain ⟨qg, hgq, G⟩ := hg
  let child (u : Code × α × Bool) : OracleDraw := .query (if u.2.2 then qf u.2.1 else qg u.2.1)
  obtain ⟨C, hC⟩ := exists_reflective_mux (fun _ => .coin halfThresh) child (fun u => !u.2)
    (Computable.const _) (by unfold child; oracle_computable) (by oracle_computable)
  let query (n : ℕ) : Query := ⟨C, encode ((decode (α := α) n).getD default), halfThresh⟩
  obtain ⟨S, hS⟩ := exists_querySampler query (by unfold query; oracle_computable)
  refine ⟨fun x => ⟨S, encode x, halfThresh⟩, by oracle_computable, fun {O} hO x => ?_⟩
  obtain ⟨ha, hh⟩ := hS O (encode x)
  simp only [query, encodek, Option.getD_some, clamp01_of_mem_Icc (hO.mem_Icc _)] at ha
  have h := hC hO x
  simp only [child, signedBias, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    OracleDraw.prob, threshVal_halfThresh, clamp01_of_mem_Icc (hO.mem_Icc _),
    clamp01_of_mem_Icc (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)] at h
  rw [F hO, G hO] at h
  obtain ⟨lo, hi⟩ := hO.compare hh halfThresh
  rw [threshVal_halfThresh, ha, h] at lo hi
  exact ⟨fun hlt => lo (by linarith), fun hgt => hi (by linarith)⟩

end OracleSamplable

/-- Each cylinder mass of the universal reflective mixture is uniformly oracle-samplable. -/
theorem reflectiveM_cylinders_samplable : OracleSamplable fun O h => (reflectiveM O h).toReal := by
  obtain ⟨q, hq, H⟩ := (OracleSamplable.cylinders.comp
    (g := fun u : ℕ × List Bool => (ofNat Code u.1, u.2)) (by oracle_computable)).geometricMixture
  refine ⟨q, hq, fun {O} hO h => ?_⟩
  change O (q h) = (∑' i, reflectiveWeight i * completedMeasure (ofNat Code i) O h).toReal
  rw [H hO, ENNReal.tsum_toReal_eq]
  · simp only [reflectiveWeight, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  · intro n
    exact ENNReal.mul_ne_top (by simp [reflectiveWeight]) ((isSemimeasure_completedMeasure _ _).ne_top _)

/-- One oracle query samples the Bayesian next-bit forecast at every history. -/
theorem reflectiveM_forecasts_samplable : OracleSamplable fun O h =>
    (reflectiveM O (h ++ [true])).toReal / (reflectiveM O h).toReal := by
  obtain ⟨q, hq, H⟩ := OracleSamplable.odds
    (reflectiveM_cylinders_samplable.comp (g := fun h => h ++ [true]) (by oracle_computable))
    (reflectiveM_cylinders_samplable.comp (g := fun h => h ++ [false]) (by oracle_computable))
  refine ⟨q, hq, fun {O} hO h => (eq_div_iff (reflectiveM_pos hO h).ne').2 ?_⟩
  rw [← (isBitMeasure_reflectiveM O).additive h, add_comm]
  exact H hO h

/-- A computable family of Bernoulli queries produces a machine halting after one draw. -/
theorem OracleSamplable.machine {f : (Query → ℝ) → ℕ → ℝ} (hf : OracleSamplable f) :
    ∃ M : Code, ∀ {O}, IsReflectiveOracle O → ∀ x,
      completedProb M x O = f O x ∧ acceptProb M x O + rejectProb M x O = 1 := by
  obtain ⟨q, hq, H⟩ := hf
  obtain ⟨M, hM⟩ := exists_querySampler q hq
  refine ⟨M, fun {O} hO x => ?_⟩
  obtain ⟨ha, hh⟩ := hM O x
  exact ⟨(completedProb_eq_acceptProb_of_halts hO hh).trans
    (ha.trans ((clamp01_of_mem_Icc (hO.mem_Icc _)).trans (H hO _))), hh⟩

/-- An almost surely halting machine whose raw acceptance probability samples the
reflective completion of another machine, including its divergent computations. -/
structure RealizesCompletion (C M : Code) (O : Query → ℝ) : Prop where
  halts : ∀ x, acceptProb C x O + rejectProb C x O = 1
  accepts : ∀ x, acceptProb C x O = completedProb M x O

theorem RealizesCompletion.self_of_halts {M : Code} {O : Query → ℝ} (hO : IsReflectiveOracle O)
    (hh : ∀ x, acceptProb M x O + rejectProb M x O = 1) : RealizesCompletion M M O :=
  ⟨hh, fun x => (completedProb_eq_acceptProb_of_halts hO (hh x)).symm⟩

theorem exists_realizesCompletion (M : Code) :
    ∃ C : Code, ∀ {O}, IsReflectiveOracle O → RealizesCompletion C M O := by
  obtain ⟨C, H⟩ := (OracleSamplable.completed.comp (g := fun x : ℕ => (M,x))
    (by oracle_computable)).machine
  refine ⟨C, fun {O} hO => ⟨fun x => (H hO x).2, fun x => ?_⟩⟩
  exact (completedProb_eq_acceptProb_of_halts hO (H hO x).2).symm.trans (H hO x).1

theorem RealizesCompletion.completed {C M : Code} {O : Query → ℝ} (h : RealizesCompletion C M O)
    (hO : IsReflectiveOracle O) (x : ℕ) : completedProb C x O = completedProb M x O :=
  (completedProb_eq_acceptProb_of_halts hO (h.halts x)).trans (h.accepts x)

theorem RealizesCompletion.chronEnv_eq {A E : Type} [Fintype A] [Fintype E] [Nonempty E]
    {C M : Code} {O : Query → ℝ} (h : RealizesCompletion C M O) (hO : IsReflectiveOracle O) :
    completedChronEnv (A := A) (E := E) C O = completedChronEnv M O := by
  suffices ∀ (as : List A) (es : List E) pa pe, completedChronEnvFrom C O pa pe as es =
      completedChronEnvFrom M O pa pe as es from funext fun as => funext fun es => this as es [] []
  intro as
  induction as with
  | nil => intro es pa pe; cases es <;> rfl
  | cons a as ih =>
    intro es pa pe
    cases es with
    | nil => rfl
    | cons e es => simp only [completedChronEnvFrom, completedChronStep, h.completed hO, ih]

/-- A single machine generates the universal reflective mixture. Its conditional draw at a
history uses the two child cylinder masses of the mixture, including their posterior weights. -/
theorem exists_univReflectiveCode :
    ∃ M : Code, ∀ {O}, IsReflectiveOracle O →
      (∀ x, acceptProb M x O + rejectProb M x O = 1) ∧ completedMeasure M O = reflectiveM O := by
  obtain ⟨M, hM⟩ := (reflectiveM_forecasts_samplable.comp
    (g := fun n => (decode (α := List Bool) n).getD []) (by oracle_computable)).machine
  refine ⟨M, fun {O} hO => ⟨fun x => (hM hO x).2, ?_⟩⟩
  funext h
  apply (ENNReal.toReal_eq_toReal_iff' ((isSemimeasure_completedMeasure _ _).ne_top _)
    ((isSemimeasure_reflectiveM _).ne_top _)).mp
  induction h using List.reverseRecOn with
  | nil => simp [(isMeasure_reflectiveM O).nil]
  | append_singleton h b ih =>
    have hnext := (hM hO (encode h)).1
    simp only [encodek, Option.getD_some] at hnext
    have hh := (reflectiveM_pos hO h).ne'
    have ht : (reflectiveM O h).toReal * completedProb M (encode h) O =
        (reflectiveM O (h ++ [true])).toReal := by rw [hnext, mul_div_cancel₀ _ hh]
    have hadd := (isBitMeasure_reflectiveM O).additive h
    rw [completedMeasure, Kernel.pathProb_append_singleton, ENNReal.toReal_mul, ← completedMeasure, ih]
    obtain ⟨hl, hu⟩ := completedProb_mem_Icc M (encode h) O
    cases b
    · change _ * (ENNReal.ofReal (1 - completedProb M (encode h) O)).toReal = _
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hu), mul_sub, mul_one, ht]
      linarith
    · simpa only [completedKernel, Kernel.bernoulli_apply, ↓reduceIte, ENNReal.toReal_ofReal hl] using ht

/-- A universal one-step sampler for the completed reflective Solomonoff prior. -/
noncomputable def univReflectiveCode : Code := Classical.choose exists_univReflectiveCode

theorem completedMeasure_univReflectiveCode {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    completedMeasure univReflectiveCode O = reflectiveM O :=
  (Classical.choose_spec exists_univReflectiveCode hO).2

/-- Raw execution of the halting sampler generates the entire universal prior. -/
theorem oracleSemimeasure_univReflectiveCode {O : Query → ℝ} (hO : IsReflectiveOracle O) :
    oracleSemimeasure univReflectiveCode O = reflectiveM O :=
  (completedMeasure_eq_oracleSemimeasure_of_halts hO
    (fun h => (Classical.choose_spec exists_univReflectiveCode hO).1 (encode h))).symm.trans
    (completedMeasure_univReflectiveCode hO)

end SOA.Agency
