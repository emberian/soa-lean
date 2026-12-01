import SOA.Solomonoff.Convergence
import SOA.Solomonoff.Muller.Prior

/-!
# Persistence of regularities (Müller 2020, Definition 4.1 and Theorem 4.2)

Müller, *Law without law* (Quantum 4, 301 (2020)), §4.1: a *computable test* is a computable
`f : S → {0, 1}` on finite bit strings; it is *sustainable* if `f ε = 1` and every string that
passes has a one-bit extension that passes. His Theorem 4.2: under an algorithmic prior, the
probability that the test passes at time `n + 1`, given that it has passed at all times up to
`n`, tends to `1`, and the conditional probabilities of the first failure are summable.

Here the theorem is proved for every bit semimeasure `ν` that is bounded below by a positive
constant along the canonical passing path of `f` (`sum_one_sub_passCond_le`), with the explicit
bound `log (1/c)` that Müller states after the theorem. It applies to every semimeasure that
dominates `M U` for a universal `U` (`Universal.sum_one_sub_passCond_le`), in particular to
`M U` itself and to its Solomonoff normalisation `algPrior U`, which is Müller's `P`.

A semimeasure may lose mass, so "fails next" and "does not pass next" differ:
`failCond ν f n ≤ 1 - passCond ν f n` (`failCond_le`), with equality for measures. Both sums
are bounded.

## Main definitions

* `IsSustainableTest f`: Müller's Definition 4.1.
* `Passes f x`: `f` holds on every prefix of `x`.
* `passMass ν f n`: the `ν`-mass of the length-`n` strings on which `f` has always held.
  `passCond ν f n = passMass ν f (n + 1) / passMass ν f n` is Müller's `p(1 | 1ⁿ)`.
* `failMass ν f n`, `failCond ν f n`: the mass of first failures at time `n + 1`, and Müller's
  `p(0 | 1ⁿ)`.
* `testPath f n`, `testMachine f`: the canonical passing path `z` of the proof, and the machine
  that prints it.

## Main results

* `sum_one_sub_passCond_le`, `sum_failCond_le`: the summed bounds for a semimeasure.
* `Universal.sum_one_sub_passCond_le`, `Universal.tendsto_passCond`,
  `Universal.summable_failCond`: Theorem 4.2 for any semimeasure dominating `M U`.
* `Universal.tendsto_passCond_M`, `Universal.tendsto_passCond_algPrior`: the instances `M U`
  and `P`.
* `Universal.tendsto_cond_replicate_true`, `Universal.tsum_cond_replicate_false_ne_top`: the
  special case `1ⁿ`: `M(1 | 1ⁿ) → 1` and `∑ₙ M(0 | 1ⁿ) < ∞`.
-/

open Filter Real Topology
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Sustainable tests -/

/-- A **sustainable computable test** (Müller, Definition 4.1): a computable yes/no property of
finite bit strings that holds of the empty string and, whenever it holds, can still hold after
one more bit. -/
structure IsSustainableTest (f : List Bool → Bool) : Prop where
  /-- The test is computable. -/
  computable : Computable f
  /-- The empty observer state passes. -/
  nil : f [] = true
  /-- A state that passes has a one-bit continuation that passes. -/
  extend : ∀ x, f x = true → ∃ a, f (x ++ [a]) = true

/-- The test `f` has held at every moment of the history `x`: on every prefix of `x`. -/
def Passes (f : List Bool → Bool) (x : List Bool) : Prop := ∀ y ∈ x.inits, f y = true

instance (f : List Bool → Bool) : DecidablePred (Passes f) := fun x =>
  inferInstanceAs (Decidable (∀ y ∈ x.inits, f y = true))

variable {f : List Bool → Bool}

theorem passes_iff {x : List Bool} : Passes f x ↔ ∀ y, y <+: x → f y = true := by
  simp only [Passes, List.mem_inits]

theorem passes_nil : Passes f [] ↔ f [] = true := by
  simp only [passes_iff, List.prefix_nil, forall_eq]

theorem passes_append_singleton {x : List Bool} {a : Bool} :
    Passes f (x ++ [a]) ↔ Passes f x ∧ f (x ++ [a]) = true := by
  simp only [passes_iff, List.prefix_concat_iff]
  constructor
  · exact fun h => ⟨fun y hy => h y (Or.inr hy), h _ (Or.inl rfl)⟩
  · rintro ⟨h₁, h₂⟩ y (rfl | hy)
    · exact h₂
    · exact h₁ y hy

/-- The canonical passing path of a test: extend by `true` if that passes, else by `false`. -/
def testPath (f : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => testPath f n ++ [f (testPath f n ++ [true])]

@[simp] theorem length_testPath (f : List Bool → Bool) (n : ℕ) : (testPath f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [testPath, ih]

theorem testPath_prefix (f : List Bool → Bool) {m n : ℕ} (h : m ≤ n) :
    testPath f m <+: testPath f n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

theorem IsSustainableTest.passes_testPath (hf : IsSustainableTest f) (n : ℕ) :
    Passes f (testPath f n) := by
  induction n with
  | zero => exact passes_nil.2 hf.nil
  | succ n ih =>
    refine passes_append_singleton.2 ⟨ih, ?_⟩
    rcases hb : f (testPath f n ++ [true]) with _ | _
    · obtain ⟨a, ha⟩ := hf.extend _ (passes_iff.1 ih _ List.prefix_rfl)
      cases a
      · exact ha
      · rw [hb] at ha
        exact absurd ha (by decide)
    · exact hb

theorem computable_testPath (hf : Computable f) : Computable (testPath f) := by
  have hstep : Computable₂ fun (_ : ℕ) (s : ℕ × List Bool) => s.2 ++ [f (s.2 ++ [true])] :=
    Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp
        (hf.comp (Computable.list_append.comp (Computable.snd.comp Computable.snd)
          (Computable.const [true])))
        (Computable.const []))
  refine (Computable.nat_rec Computable.id (Computable.const []) hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id_eq, testPath] at ih ⊢; rw [ih]

/-- The machine that prints the canonical passing path of `f`, one bit per input bit read. -/
def testMachine (f : List Bool → Bool) (hf : Computable f) : MonoMachine Bool where
  run p := testPath f p.length
  mono _ _ h := testPath_prefix f h.length_le
  comp := (computable_testPath hf).comp Computable.list_length

theorem M_testMachine (hf : Computable f) (n : ℕ) : M (testMachine f hf) (testPath f n) = 1 := by
  have : Produces (testMachine f hf) (testPath f n) = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨n, by simp [testMachine]⟩
  rw [M, this, MeasureTheory.measure_univ]

/-! ### Pass and fail masses of a semimeasure -/

/-- The `ν`-mass of the histories of length `n` on which `f` has always held (Müller's
`p(1ⁿ)`). -/
noncomputable def passMass (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength n with Passes f x, ν x

/-- The `ν`-mass of the histories of length `n + 1` on which `f` held up to time `n` and fails
at time `n + 1` (Müller's `p(1ⁿ0)`). -/
noncomputable def failMass (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  ∑ x ∈ wordsOfLength (n + 1) with Passes f x.dropLast ∧ f x = false, ν x

/-- The probability that `f` holds at time `n + 1` given that it has held up to time `n`
(Müller's `p(1 | 1ⁿ)`). -/
noncomputable def passCond (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  passMass ν f (n + 1) / passMass ν f n

/-- The probability that `f` fails at time `n + 1` given that it has held up to time `n`
(Müller's `p(0 | 1ⁿ)`). -/
noncomputable def failCond (ν : List Bool → ℝ) (f : List Bool → Bool) (n : ℕ) : ℝ :=
  failMass ν f n / passMass ν f n

variable {ν : List Bool → ℝ}

theorem passMass_zero (hf : f [] = true) : passMass ν f 0 = ν [] := by
  have h : wordsOfLength 0 = {[]} := rfl
  rw [passMass, h, Finset.filter_singleton, ite_eq_left (passes_nil.2 hf), Finset.sum_singleton]

theorem failMass_nonneg (hν : IsBitSemimeasure ν) (n : ℕ) : 0 ≤ failMass ν f n :=
  Finset.sum_nonneg fun x _ => hν.nonneg x

/-- Passing and failing next are disjoint continuations of having passed so far. -/
theorem passMass_succ_add_failMass_le (hν : IsBitSemimeasure ν) (n : ℕ) :
    passMass ν f (n + 1) + failMass ν f n ≤ passMass ν f n := by
  rw [passMass, failMass, passMass, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    sum_wordsOfLength_succ, sum_wordsOfLength_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  simp only [passes_append_singleton, List.dropLast_concat]
  have h0 := hν.nonneg (w ++ [false])
  have h1 := hν.nonneg (w ++ [true])
  have hs := hν.superadditive w
  by_cases hw : Passes f w
  · rcases hf0 : f (w ++ [false]) with _ | _ <;> rcases hf1 : f (w ++ [true]) with _ | _ <;>
      simp only [hw, true_and, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
        and_self] <;>
      linarith
  · simp only [hw, false_and, ite_false, add_zero]
    exact le_rfl

theorem IsSustainableTest.le_passMass (hf : IsSustainableTest f) (hν : IsBitSemimeasure ν)
    (n : ℕ) : ν (testPath f n) ≤ passMass ν f n :=
  Finset.single_le_sum (f := ν) (fun x _ => hν.nonneg x)
    (Finset.mem_filter.2 ⟨mem_wordsOfLength.2 (length_testPath f n), hf.passes_testPath n⟩)

/-! ### The summed bounds -/

/-- If a positive sequence stays above `c > 0` and starts at most at `1`, its successive ratios
are close to `1` in total: `∑ (1 - q (n + 1) / q n) ≤ log (1 / c)`. -/
theorem sum_one_sub_div_le {q : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hq : ∀ n, c ≤ q n) (h0 : q 0 ≤ 1)
    (N : ℕ) : ∑ n ∈ Finset.range N, (1 - q (n + 1) / q n) ≤ log (1 / c) := by
  have hpos : ∀ n, 0 < q n := fun n => hc.trans_le (hq n)
  calc ∑ n ∈ Finset.range N, (1 - q (n + 1) / q n)
      ≤ ∑ n ∈ Finset.range N, (log (q n) - log (q (n + 1))) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have := log_le_sub_one_of_pos (div_pos (hpos (n + 1)) (hpos n))
        rw [log_div (hpos _).ne' (hpos _).ne'] at this
        linarith
    _ = log (q 0) - log (q N) := Finset.sum_range_sub' _ N
    _ ≤ log (1 / c) := by
        rw [one_div, log_inv]
        have h1 : log (q 0) ≤ 0 := log_nonpos (hpos 0).le h0
        have h2 : log c ≤ log (q N) := log_le_log hc (hq N)
        linarith

section Semimeasure

variable (hf : IsSustainableTest f) (hν : IsBitSemimeasure ν) {c : ℝ} (hc : 0 < c)
  (hdom : ∀ n, c ≤ ν (testPath f n))
include hf hν hc hdom

theorem passMass_pos (n : ℕ) : 0 < passMass ν f n :=
  hc.trans_le ((hdom n).trans (hf.le_passMass hν n))

/-- A semimeasure may lose mass, so failing next is at most not passing next. -/
theorem failCond_le (n : ℕ) : failCond ν f n ≤ 1 - passCond ν f n := by
  have hp := passMass_pos hf hν hc hdom n
  rw [failCond, passCond, div_le_iff₀ hp, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  linarith [passMass_succ_add_failMass_le (f := f) hν n]

theorem failCond_nonneg (n : ℕ) : 0 ≤ failCond ν f n :=
  div_nonneg (failMass_nonneg hν n) (passMass_pos hf hν hc hdom n).le

theorem passCond_le_one (n : ℕ) : passCond ν f n ≤ 1 := by
  linarith [failCond_le hf hν hc hdom n, failCond_nonneg hf hν hc hdom n]

/-- **Persistence of regularities** for a semimeasure `ν` with `ν ≥ c > 0` along the canonical
passing path of a sustainable test: the conditional probabilities of the test continuing to
pass are close to `1` in total, with budget `log (1 / c)`. -/
theorem sum_one_sub_passCond_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 - passCond ν f n) ≤ log (1 / c) :=
  sum_one_sub_div_le hc (fun n => (hdom n).trans (hf.le_passMass hν n))
    (by rw [passMass_zero hf.nil]; exact hν.nil_le) N

/-- The conditional probabilities of a first failure sum to at most `log (1 / c)`. -/
theorem sum_failCond_le (N : ℕ) : ∑ n ∈ Finset.range N, failCond ν f n ≤ log (1 / c) :=
  (Finset.sum_le_sum fun n _ => failCond_le hf hν hc hdom n).trans
    (sum_one_sub_passCond_le hf hν hc hdom N)

theorem summable_one_sub_passCond : Summable fun n => 1 - passCond ν f n :=
  summable_of_sum_range_le (fun n => sub_nonneg.2 (passCond_le_one hf hν hc hdom n))
    (sum_one_sub_passCond_le hf hν hc hdom)

theorem summable_failCond : Summable (failCond ν f) :=
  summable_of_sum_range_le (failCond_nonneg hf hν hc hdom) (sum_failCond_le hf hν hc hdom)

theorem tendsto_passCond : Tendsto (passCond ν f) atTop (𝓝 1) := by
  have h := (summable_one_sub_passCond hf hν hc hdom).tendsto_atTop_zero
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa only [sub_sub_cancel, sub_zero] using this

end Semimeasure

/-! ### Semimeasures dominating a universal `M` -/

theorem toReal_M_le_one (U : MonoMachine Bool) (x : List Bool) : (M U x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top (M_le_one U x)

/-- Simulating the test machine after `w` bounds `M U` below by `2^{-|w|}` on the passing
path. -/
theorem Simulates.le_toReal_M_testPath {U : MonoMachine Bool} {w : List Bool}
    (hf : Computable f) (hs : Simulates U (testMachine f hf) w) (n : ℕ) :
    (2⁻¹ : ℝ) ^ w.length ≤ (M U (testPath f n)).toReal := by
  have h := hs.dominates (testPath f n)
  rw [M_testMachine, mul_one] at h
  simpa using ENNReal.toReal_mono (M_ne_top U _) h

section Universal

variable {U : MonoMachine Bool} (hU : Universal U) (hf : IsSustainableTest f)
  (hν : IsBitSemimeasure ν) (hM : ∀ x, (M U x).toReal ≤ ν x)
include hU hf hν hM

/-- **Persistence of regularities** (Müller, Theorem 4.2, with the bound he states after it).
Let `ν` be a semimeasure dominating `M U` for a universal `U`: `M U` itself, or its Solomonoff
normalisation. For a sustainable computable test `f` there is a constant `K`, the length of a
program making `U` print a passing path, such that the conditional probabilities that `f`
keeps holding miss `1` by at most `K log 2` in total. -/
theorem Universal.sum_one_sub_passCond_le :
    ∃ K : ℕ, ∀ N, ∑ n ∈ Finset.range N, (1 - passCond ν f n) ≤ K * log 2 ∧
      ∑ n ∈ Finset.range N, failCond ν f n ≤ K * log 2 := by
  obtain ⟨w, hw⟩ := hU (testMachine f hf.computable)
  have hc : (0 : ℝ) < 2⁻¹ ^ w.length := by positivity
  have hdom : ∀ n, (2⁻¹ : ℝ) ^ w.length ≤ ν (testPath f n) := fun n =>
    (hw.le_toReal_M_testPath hf.computable n).trans (hM _)
  have e : log (1 / (2⁻¹ : ℝ) ^ w.length) = w.length * log 2 := by
    rw [one_div, inv_pow, inv_inv, log_pow]
  exact ⟨w.length, fun N => ⟨e ▸ SOA.Solomonoff.sum_one_sub_passCond_le hf hν hc hdom N,
    e ▸ sum_failCond_le hf hν hc hdom N⟩⟩

/-- **Persistence of regularities**: `p(1 | 1ⁿ) → 1`. -/
theorem Universal.tendsto_passCond : Tendsto (passCond ν f) atTop (𝓝 1) := by
  obtain ⟨w, hw⟩ := hU (testMachine f hf.computable)
  exact SOA.Solomonoff.tendsto_passCond hf hν (c := 2⁻¹ ^ w.length) (by positivity) fun n =>
    (hw.le_toReal_M_testPath hf.computable n).trans (hM _)

/-- **Persistence of regularities**: `∑ₙ p(0 | 1ⁿ) < ∞`. -/
theorem Universal.summable_failCond : Summable (failCond ν f) := by
  obtain ⟨w, hw⟩ := hU (testMachine f hf.computable)
  exact SOA.Solomonoff.summable_failCond hf hν (c := 2⁻¹ ^ w.length) (by positivity) fun n =>
    (hw.le_toReal_M_testPath hf.computable n).trans (hM _)

end Universal

/-- The Solomonoff normalisation of `M U` is a bit semimeasure. -/
theorem isBitSemimeasure_algPrior (U : MonoMachine Bool) :
    IsBitSemimeasure fun x => (algPrior U x).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  nil_le := by simp
  superadditive x := by
    have hf : ∀ y, algPrior U y ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (algPrior_le_one U y)
    have h := sum_algPrior_append_singleton_le U x
    rw [Fintype.sum_bool, add_comm] at h
    rw [← ENNReal.toReal_add (hf _) (hf _)]
    exact ENNReal.toReal_mono (hf _) h

theorem toReal_M_le_algPrior (U : MonoMachine Bool) (x : List Bool) :
    (M U x).toReal ≤ (algPrior U x).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (algPrior_le_one U x))
    (M_le_algPrior U x)

/-- Theorem 4.2 for `M U` itself. -/
theorem Universal.tendsto_passCond_M {U : MonoMachine Bool} (hU : Universal U)
    (hf : IsSustainableTest f) :
    Tendsto (passCond (fun x => (M U x).toReal) f) atTop (𝓝 1) :=
  hU.tendsto_passCond hf (isBitSemimeasure_M U) fun _ => le_rfl

/-- Theorem 4.2 for the algorithmic prior `P`, the Solomonoff normalisation of `M U`: this is
Müller's statement. -/
theorem Universal.tendsto_passCond_algPrior {U : MonoMachine Bool} (hU : Universal U)
    (hf : IsSustainableTest f) :
    Tendsto (passCond (fun x => (algPrior U x).toReal) f) atTop (𝓝 1) :=
  hU.tendsto_passCond hf (isBitSemimeasure_algPrior U) (toReal_M_le_algPrior U)

theorem Universal.summable_failCond_algPrior {U : MonoMachine Bool} (hU : Universal U)
    (hf : IsSustainableTest f) : Summable (failCond (fun x => (algPrior U x).toReal) f) :=
  hU.summable_failCond hf (isBitSemimeasure_algPrior U) (toReal_M_le_algPrior U)

/-! ### The instance `1ⁿ` -/

/-- The test "every bit so far is `1`". -/
def allTrue (x : List Bool) : Bool := x.all id

theorem allTrue_eq_true_iff {x : List Bool} :
    allTrue x = true ↔ x = List.replicate x.length true := by
  simp only [allTrue, List.all_eq_true, id_eq, List.eq_replicate_iff, true_and]

theorem isSustainableTest_allTrue : IsSustainableTest allTrue where
  computable := (Primrec.list_all Primrec.id Primrec.snd.to₂).to_comp
  nil := rfl
  extend x hx := ⟨true, by
    simp only [allTrue, List.all_eq_true, id_eq, List.mem_append, List.mem_singleton] at hx ⊢
    rintro b (hb | rfl)
    · exact hx b hb
    · rfl⟩

theorem passes_allTrue_iff {x : List Bool} :
    Passes allTrue x ↔ x = List.replicate x.length true := by
  rw [passes_iff, ← allTrue_eq_true_iff]
  refine ⟨fun h => h x List.prefix_rfl, fun h y hy => ?_⟩
  simp only [allTrue, List.all_eq_true, id_eq] at h ⊢
  exact fun b hb => h b (hy.subset hb)

theorem passMass_allTrue (ν : List Bool → ℝ) (n : ℕ) :
    passMass ν allTrue n = ν (List.replicate n true) := by
  have : (wordsOfLength n).filter (Passes allTrue) = {List.replicate n true} := by
    ext x
    simp only [Finset.mem_filter, mem_wordsOfLength, passes_allTrue_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, h⟩
      exact h
    · rintro rfl
      simp
  rw [passMass, this, Finset.sum_singleton]

theorem failMass_allTrue (ν : List Bool → ℝ) (n : ℕ) :
    failMass ν allTrue n = ν (List.replicate n true ++ [false]) := by
  have : (wordsOfLength (n + 1)).filter (fun x => Passes allTrue x.dropLast ∧ allTrue x = false) =
      {List.replicate n true ++ [false]} := by
    ext x
    simp only [Finset.mem_filter, mem_wordsOfLength, passes_allTrue_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, hd, hx⟩
      have hne : x ≠ [] := by
        rintro rfl
        simp at hl
      rw [← List.dropLast_append_getLast hne] at hx ⊢
      have hdl : x.dropLast.length = n := by simp [hl]
      rw [hdl] at hd
      rw [hd] at hx ⊢
      generalize x.getLast hne = b at hx ⊢
      cases b
      · rfl
      · simp [allTrue] at hx
    · rintro rfl
      refine ⟨by simp, by simp, ?_⟩
      simp [allTrue]
  rw [failMass, this, Finset.sum_singleton]

theorem cond_le_one {α : Type} [Primcodable α] (U : MonoMachine α) (h h' : List α) :
    cond U h h' ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact M_append_le U h h')

theorem passCond_M_allTrue (U : MonoMachine Bool) (n : ℕ) :
    passCond (fun x => (M U x).toReal) allTrue n =
      (cond U (List.replicate n true) [true]).toReal := by
  rw [passCond, passMass_allTrue, passMass_allTrue, cond, ENNReal.toReal_div,
    List.replicate_succ']

theorem failCond_M_allTrue (U : MonoMachine Bool) (n : ℕ) :
    failCond (fun x => (M U x).toReal) allTrue n =
      (cond U (List.replicate n true) [false]).toReal := by
  rw [failCond, passMass_allTrue, failMass_allTrue, cond, ENNReal.toReal_div]

/-- After the observations `1ⁿ`, a universal `M` predicts another `1` with probability tending
to `1`. -/
theorem Universal.tendsto_cond_replicate_true {U : MonoMachine Bool} (hU : Universal U) :
    Tendsto (fun n => cond U (List.replicate n true) [true]) atTop (𝓝 1) := by
  have h := hU.tendsto_passCond_M isSustainableTest_allTrue
  rw [funext (passCond_M_allTrue U)] at h
  exact (ENNReal.tendsto_toReal_iff
    (fun n => ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U _ _)) ENNReal.one_ne_top).1
    (by simpa using h)

/-- The `M`-probabilities of a `0` after `1ⁿ` are summable, with total at most `K log 2` for the
length `K` of a program making `U` print `1 1 1 …`. -/
theorem Universal.tsum_cond_replicate_false_le {U : MonoMachine Bool} (hU : Universal U) :
    ∃ K : ℕ, ∑' n, cond U (List.replicate n true) [false] ≤ ENNReal.ofReal (K * log 2) := by
  obtain ⟨K, hK⟩ := hU.sum_one_sub_passCond_le isSustainableTest_allTrue (isBitSemimeasure_M U)
    fun _ => le_rfl
  refine ⟨K, ENNReal.tsum_le_of_sum_range_le fun N => ?_⟩
  have h := (hK N).2
  simp only [failCond_M_allTrue] at h
  have hfin : ∀ n ∈ Finset.range N, cond U (List.replicate n true) [false] ≠ ⊤ := fun n _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (cond_le_one U _ _)
  rw [← ENNReal.toReal_sum hfin] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.2 hfin)
    (by positivity)).2 h

theorem Universal.tsum_cond_replicate_false_ne_top {U : MonoMachine Bool} (hU : Universal U) :
    ∑' n, cond U (List.replicate n true) [false] ≠ ⊤ := by
  obtain ⟨K, hK⟩ := hU.tsum_cond_replicate_false_le
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK

end SOA.Solomonoff
