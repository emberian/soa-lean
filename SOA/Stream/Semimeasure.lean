import SOA.Solomonoff.Measure

set_option autoImplicit false

/-!
# Semimeasures and kernels on finite streams

The objects of Armstrong's *Stream of Observations Assumption* (SOA) are probabilities of finite
observation histories. This file fixes the vocabulary for hypotheses about a stream, with no
observer type and no worlds: a hypothesis is a *semimeasure* on `List α`.

## Main definitions

* `IsSemimeasure ν`: `ν [] ≤ 1` and `∑ a, ν (h ++ [a]) ≤ ν h`. The missing mass is the
  probability that the stream ends.
* `IsMeasure μ`: equality in both places (finite alphabet).
* `cond ν h h' = ν (h ++ h') / ν h`: Armstrong's `P(h' | h)`.
* `Kernel α`: a sub-probability distribution on the next symbol at every node of the prefix tree,
  and `Kernel.pathProb`, the semimeasure it generates. `Kernel.ofSemimeasure` goes back.

## Main results

* `isSemimeasure_M`: Solomonoff's `M U` is a semimeasure, and `cond (M U)` is
  `SOA.Solomonoff.cond U`.
* `IsSemimeasure.cond`: conditioning on a history gives a semimeasure on continuations.
* `Kernel.isSemimeasure_pathProb`, `Kernel.isMeasure_pathProb`, `Kernel.pathProb_ofSemimeasure`:
  semimeasures with `ν [] = 1` and kernels are the same thing.
* `Kernel.exceptOn`, `Kernel.exceptAt`, `Kernel.pathProb_exceptOn`,
  `Kernel.pathProb_exceptAt_append_cons`: the rule "`κ`, except `κ'` at the nodes `S`"; before
  an exceptional node it gives every history the probability `κ` gives, and after the event at
  time `m` the two likelihoods differ by one factor `κ' x b / κ x b`.
-/

open scoped ENNReal

namespace SOA.Stream

variable {α : Type*}

/-! ### Semimeasures -/

/-- A semimeasure on finite streams over `α`: the empty history has probability at most `1`, and
the one-symbol continuations of `h` have total probability at most that of `h`. -/
structure IsSemimeasure (ν : List α → ℝ≥0∞) : Prop where
  /-- The empty history has probability at most `1`. -/
  nil_le : ν [] ≤ 1
  /-- The one-symbol continuations of a history have total probability at most its own. -/
  superadditive : ∀ (h : List α) (s : Finset α), ∑ a ∈ s, ν (h ++ [a]) ≤ ν h

/-- A probability measure on streams over a finite alphabet, given by its values on finite
histories. -/
structure IsMeasure [Fintype α] (μ : List α → ℝ≥0∞) : Prop where
  /-- The empty history has probability `1`. -/
  nil : μ [] = 1
  /-- The one-symbol continuations of a history have exactly its probability in total. -/
  additive : ∀ h : List α, ∑ a, μ (h ++ [a]) = μ h

/-- Armstrong's conditional probability `P(h' | h) = P(h ++ h') / P(h)` of the continuation `h'`
after the history `h`. -/
noncomputable def cond (ν : List α → ℝ≥0∞) (h h' : List α) : ℝ≥0∞ := ν (h ++ h') / ν h

namespace IsSemimeasure

variable {ν : List α → ℝ≥0∞}

theorem append_singleton_le (hν : IsSemimeasure ν) (h : List α) (a : α) : ν (h ++ [a]) ≤ ν h := by
  simpa using hν.superadditive h {a}

/-- Longer histories are less probable. -/
theorem append_le (hν : IsSemimeasure ν) (h h' : List α) : ν (h ++ h') ≤ ν h := by
  induction h' using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [← List.append_assoc]
    exact (hν.append_singleton_le _ a).trans ih

theorem le_one (hν : IsSemimeasure ν) (h : List α) : ν h ≤ 1 := by
  simpa using (hν.append_le [] h).trans hν.nil_le

theorem ne_top (hν : IsSemimeasure ν) (h : List α) : ν h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hν.le_one h)

theorem append_eq_zero (hν : IsSemimeasure ν) {h : List α} (h0 : ν h = 0) (h' : List α) :
    ν (h ++ h') = 0 :=
  le_antisymm ((hν.append_le h h').trans h0.le) zero_le

/-- Conditioning a semimeasure on a history gives a semimeasure on the continuations. -/
protected theorem cond (hν : IsSemimeasure ν) (h : List α) : IsSemimeasure (cond ν h) where
  nil_le := by
    rw [Stream.cond, List.append_nil]
    exact ENNReal.div_self_le_one
  superadditive h' s := by
    simp only [Stream.cond, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    simpa only [List.append_assoc] using hν.superadditive (h ++ h') s

/-- A scalar multiple `c * ν` with `c ≤ 1` is a semimeasure. -/
theorem const_mul (hν : IsSemimeasure ν) {c : ℝ≥0∞} (hc : c ≤ 1) :
    IsSemimeasure fun h => c * ν h where
  nil_le := (mul_le_mul' hc hν.nil_le).trans (by simp)
  superadditive h s := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (hν.superadditive h s) _

end IsSemimeasure

theorem IsMeasure.isSemimeasure [Fintype α] {μ : List α → ℝ≥0∞} (hμ : IsMeasure μ) :
    IsSemimeasure μ where
  nil_le := hμ.nil.le
  superadditive h s := (Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans (hμ.additive h).le

@[simp] theorem cond_nil (ν : List α → ℝ≥0∞) {h : List α} (h0 : ν h ≠ 0) (htop : ν h ≠ ⊤) :
    cond ν h [] = 1 := by
  rw [cond, List.append_nil, ENNReal.div_self h0 htop]

theorem cond_le_one {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (h h' : List α) :
    cond ν h h' ≤ 1 :=
  ((hν.cond h).le_one h')

/-- The chain rule `P(h' h'' | h) = P(h' | h) * P(h'' | h h')`. -/
theorem cond_append {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (h h' h'' : List α) :
    cond ν h (h' ++ h'') = cond ν h h' * cond ν (h ++ h') h'' := by
  simp only [cond, ← List.append_assoc]
  by_cases h0 : ν (h ++ h') = 0
  · rw [h0, hν.append_eq_zero h0]
    simp
  · rw [mul_comm, ENNReal.div_mul_div_cancel h0 (hν.ne_top _)]

/-- Reweighting by a conditional probability moves the weight to the longer history. -/
theorem mul_div_mul_cond {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (c m : ℝ≥0∞)
    (h h' : List α) : c * ν h / m * cond ν h h' = c * ν (h ++ h') / m := by
  by_cases h0 : ν h = 0
  · simp [cond, h0, hν.append_eq_zero h0]
  · have hv : ν h * (ν h)⁻¹ = 1 := ENNReal.mul_inv_cancel h0 (hν.ne_top h)
    simp only [cond, div_eq_mul_inv]
    calc c * ν h * m⁻¹ * (ν (h ++ h') * (ν h)⁻¹)
        = c * ν (h ++ h') * m⁻¹ * (ν h * (ν h)⁻¹) := by ring
      _ = c * ν (h ++ h') * m⁻¹ := by rw [hv, mul_one]

/-! ### Solomonoff's `M` -/

section Solomonoff

open SOA.Solomonoff

variable {β : Type} [Primcodable β]

/-- Solomonoff's `M U` is a semimeasure on streams. -/
theorem isSemimeasure_M (U : MonoMachine β) : IsSemimeasure (M U) where
  nil_le := (M_nil U).le
  superadditive := sum_M_append_singleton_le U

/-- `cond (M U)` is the predictive probability `SOA.Solomonoff.cond U`. -/
theorem cond_M (U : MonoMachine β) (h h' : List β) : cond (M U) h h' = Solomonoff.cond U h h' :=
  rfl

end Solomonoff

/-! ### Kernels on the prefix tree -/

/-- A sub-probability kernel on the prefix tree of streams: at every history `h`, a distribution
on the next symbol of total mass at most `1`. The missing mass is the probability that the
stream ends at `h`. -/
structure Kernel (α : Type*) [Fintype α] where
  /-- The probability that `a` follows the history `h`. -/
  toFun : List α → α → ℝ≥0∞
  /-- The next-symbol probabilities at every history have total mass at most `1`. -/
  sum_le_one : ∀ h, ∑ a, toFun h a ≤ 1

namespace Kernel

variable [Fintype α]

instance : CoeFun (Kernel α) fun _ => List α → α → ℝ≥0∞ := ⟨Kernel.toFun⟩

@[ext] theorem ext {κ κ' : Kernel α} (h : ∀ x a, κ x a = κ' x a) : κ = κ' := by
  cases κ; cases κ'
  congr
  funext x a
  exact h x a

theorem apply_le_one (κ : Kernel α) (h : List α) (a : α) : κ h a ≤ 1 :=
  (Finset.single_le_sum (f := fun a => κ h a) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
    (κ.sum_le_one h)

theorem apply_ne_top (κ : Kernel α) (h : List α) (a : α) : κ h a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (κ.apply_le_one h a)

/-- A kernel is *stochastic* when no mass is lost: the stream never ends. -/
def IsStochastic (κ : Kernel α) : Prop := ∀ h, ∑ a, κ h a = 1

/-- A stochastic kernel specified by its probabilities and the normalization equation. -/
def ofStochastic
    (p : List α → α → ℝ≥0∞) (hs : ∀ h, ∑ a, p h a = 1) : Kernel α :=
  ⟨p, fun h => (hs h).le⟩

theorem isStochastic_ofStochastic
    (p : List α → α → ℝ≥0∞) (hs : ∀ h, ∑ a, p h a = 1) : (Kernel.ofStochastic p hs).IsStochastic :=
  hs

/-- A stochastic Bernoulli kernel from its history-dependent probability of `true`. -/
noncomputable def bernoulli (p : List Bool → Set.Icc (0 : ℝ) 1) : Kernel Bool :=
  Kernel.ofStochastic (fun h b => ENNReal.ofReal (if b then (p h : ℝ) else 1 - p h)) fun h => by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ← ENNReal.ofReal_add (p h).property.1
      (sub_nonneg.mpr (p h).property.2), add_sub_cancel, ENNReal.ofReal_one]

@[simp] theorem bernoulli_apply (p : List Bool → Set.Icc (0 : ℝ) 1)
    (h : List Bool) (b : Bool) : Kernel.bernoulli p h b =
      (if b then ENNReal.ofReal (p h) else ENNReal.ofReal (1-p h)) := by cases b <;> rfl

theorem isStochastic_bernoulli (p : List Bool → Set.Icc (0 : ℝ) 1) :
    (Kernel.bernoulli p).IsStochastic :=
  Kernel.isStochastic_ofStochastic _ _

/-- The probability that the kernel, started after the history `pre`, next produces `t`. -/
noncomputable def pathProbFrom (κ : Kernel α) : List α → List α → ℝ≥0∞
  | _, [] => 1
  | pre, a :: t => κ pre a * pathProbFrom κ (pre ++ [a]) t

/-- The semimeasure generated by a kernel: `pathProb κ [a₁, …, aₙ] = ∏ κ [a₁, …, aᵢ₋₁] aᵢ`. -/
noncomputable def pathProb (κ : Kernel α) (h : List α) : ℝ≥0∞ := pathProbFrom κ [] h

@[simp] theorem pathProbFrom_nil (κ : Kernel α) (pre : List α) : pathProbFrom κ pre [] = 1 := rfl

@[simp] theorem pathProbFrom_cons (κ : Kernel α) (pre : List α) (a : α) (t : List α) :
    pathProbFrom κ pre (a :: t) = κ pre a * pathProbFrom κ (pre ++ [a]) t := rfl

theorem pathProbFrom_append (κ : Kernel α) (pre s t : List α) :
    pathProbFrom κ pre (s ++ t) = pathProbFrom κ pre s * pathProbFrom κ (pre ++ s) t := by
  induction s generalizing pre with
  | nil => simp
  | cons a s ih =>
    rw [List.cons_append, pathProbFrom_cons, pathProbFrom_cons, ih, mul_assoc,
      List.append_assoc, List.singleton_append]

@[simp] theorem pathProb_nil (κ : Kernel α) : pathProb κ [] = 1 := rfl

theorem pathProb_append (κ : Kernel α) (h h' : List α) :
    pathProb κ (h ++ h') = pathProb κ h * pathProbFrom κ h h' := by
  simpa [pathProb] using pathProbFrom_append κ [] h h'

theorem pathProb_append_singleton (κ : Kernel α) (h : List α) (a : α) :
    pathProb κ (h ++ [a]) = pathProb κ h * κ h a := by
  rw [pathProb_append, pathProbFrom_cons, pathProbFrom_nil, mul_one]

/-- The semimeasure of a kernel is a semimeasure. -/
theorem isSemimeasure_pathProb (κ : Kernel α) : IsSemimeasure κ.pathProb where
  nil_le := le_rfl
  superadditive h s := by
    simp only [pathProb_append_singleton]
    rw [← Finset.mul_sum]
    calc κ.pathProb h * ∑ a ∈ s, κ h a ≤ κ.pathProb h * 1 :=
          mul_le_mul_right
            ((Finset.sum_le_sum_of_subset (Finset.subset_univ s)).trans (κ.sum_le_one h)) _
      _ = κ.pathProb h := mul_one _

theorem pathProb_ne_top (κ : Kernel α) (h : List α) : κ.pathProb h ≠ ⊤ :=
  κ.isSemimeasure_pathProb.ne_top h

/-- The semimeasure of a stochastic kernel is a measure. -/
theorem isMeasure_pathProb {κ : Kernel α} (hκ : κ.IsStochastic) : IsMeasure κ.pathProb where
  nil := rfl
  additive h := by
    simp only [pathProb_append_singleton]
    rw [← Finset.mul_sum, hκ h, mul_one]

/-- Conditional probabilities of the generated semimeasure are the kernel's own path
probabilities. -/
theorem cond_pathProb (κ : Kernel α) {h : List α} (h0 : κ.pathProb h ≠ 0) (h' : List α) :
    cond κ.pathProb h h' = pathProbFrom κ h h' := by
  rw [cond, pathProb_append, mul_comm, ENNReal.mul_div_cancel_right h0 (κ.pathProb_ne_top h)]

/-- The next-symbol prediction of the generated semimeasure is the kernel. -/
theorem cond_pathProb_singleton (κ : Kernel α) {h : List α} (h0 : κ.pathProb h ≠ 0) (a : α) :
    cond κ.pathProb h [a] = κ h a := by
  rw [cond_pathProb κ h0, pathProbFrom_cons, pathProbFrom_nil, mul_one]

/-- Path probabilities depend only on the kernel at the nodes on the path. -/
theorem pathProbFrom_congr {κ κ' : Kernel α} {pre t : List α}
    (h : ∀ s a, s ++ [a] <+: t → κ (pre ++ s) a = κ' (pre ++ s) a) :
    pathProbFrom κ pre t = pathProbFrom κ' pre t := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    rw [pathProbFrom_cons, pathProbFrom_cons]
    congr 1
    · simpa using h [] b (by simp)
    · refine ih fun s a hs => ?_
      have := h (b :: s) a (by simpa using hs)
      simpa using this

theorem pathProb_congr {κ κ' : Kernel α} {h : List α}
    (hκ : ∀ s a, s ++ [a] <+: h → κ s a = κ' s a) : κ.pathProb h = κ'.pathProb h :=
  pathProbFrom_congr (pre := []) (by simpa using hκ)

/-- The kernel of one-step conditional probabilities of a semimeasure. -/
noncomputable def ofSemimeasure (ν : List α → ℝ≥0∞) (hν : IsSemimeasure ν) : Kernel α where
  toFun h a := cond ν h [a]
  sum_le_one h := by
    have := (hν.cond h).superadditive [] Finset.univ
    exact this.trans (hν.cond h).nil_le

/-- A semimeasure with `ν [] = 1` is generated by its own one-step conditional probabilities. -/
theorem pathProb_ofSemimeasure {ν : List α → ℝ≥0∞} (hν : IsSemimeasure ν) (hnil : ν [] = 1)
    (h : List α) : (ofSemimeasure ν hν).pathProb h = ν h := by
  induction h using List.reverseRecOn with
  | nil => rw [pathProb_nil, hnil]
  | append_singleton t a ih =>
    rw [pathProb_append_singleton, ih]
    change ν t * (ν (t ++ [a]) / ν t) = ν (t ++ [a])
    by_cases h0 : ν t = 0
    · rw [h0, hν.append_eq_zero h0, zero_mul]
    · rw [ENNReal.mul_div_cancel h0 (hν.ne_top t)]

/-! ### Exception rules

`κ.exceptOn κ' S` follows `κ` at every node of the prefix tree except the nodes in `S`, where it
follows `κ'`; `κ.exceptAt κ' m` is the exception at the single time `m`. These are the
hypotheses of Armstrong's reply to Kosoy ("everything functions according to these priors …
*except* for the odds of this one coin flip"). The mixture-level consequences are in
`SOA.Stream.HypothesisWeight`. -/

omit [Fintype α] in
/-- A history of length at most `m` has no proper prefix of length `m`. -/
theorem notMem_length_eq_of_prefix {m : ℕ} {h : List α} (hm : h.length ≤ m)
    (x : List α) (a : α) (hx : x ++ [a] <+: h) : x ∉ {y : List α | y.length = m} :=
  fun hxm : x.length = m => by
    have := hx.length_le
    rw [List.length_append, List.length_singleton] at this
    lia

open Classical in
/-- The rule that follows `κ` except at the nodes in `S`, where it follows `κ'`. -/
noncomputable def exceptOn (κ κ' : Kernel α) (S : Set (List α)) : Kernel α where
  toFun x := if x ∈ S then κ' x else κ x
  sum_le_one x := by
    split_ifs
    exacts [κ'.sum_le_one x, κ.sum_le_one x]

/-- The rule that follows `κ` except at time `m`, where it follows `κ'`. -/
noncomputable abbrev exceptAt (κ κ' : Kernel α) (m : ℕ) : Kernel α :=
  κ.exceptOn κ' {y | y.length = m}

section Exception

variable {κ κ' : Kernel α} {S : Set (List α)}

theorem exceptOn_apply_of_mem {x : List α} (hx : x ∈ S) (a : α) :
    κ.exceptOn κ' S x a = κ' x a :=
  congrFun (ite_eq_left hx) a

theorem exceptOn_apply_of_notMem {x : List α} (hx : x ∉ S) (a : α) :
    κ.exceptOn κ' S x a = κ x a :=
  congrFun (ite_eq_right hx) a

/-- **Before the exception, no difference.** If no proper prefix of `h` is an exceptional node,
the exception rule gives `h` the same probability as the global rule. -/
theorem pathProb_exceptOn {h : List α} (hS : ∀ x a, x ++ [a] <+: h → x ∉ S) :
    (κ.exceptOn κ' S).pathProb h = κ.pathProb h :=
  pathProb_congr fun s a hs => exceptOn_apply_of_notMem (hS s a hs) a

/-- An exception at time `m` is invisible in histories of length at most `m`. -/
theorem pathProb_exceptAt {m : ℕ} {h : List α} (hm : h.length ≤ m) :
    (κ.exceptAt κ' m).pathProb h = κ.pathProb h :=
  pathProb_exceptOn (notMem_length_eq_of_prefix hm)

/-- **After the exception, one bounded factor.** Once the outcome `b` of the event at time `m`
has been seen after the history `x`, the likelihoods of the exception rule and of the global rule
differ by the factor `κ' x b / κ x b`, whatever is observed later. -/
theorem pathProb_exceptAt_append_cons {m : ℕ} {x : List α} (hx : x.length = m) (b : α)
    (t : List α) :
    (κ.exceptAt κ' m).pathProb (x ++ b :: t) * κ x b = κ.pathProb (x ++ b :: t) * κ' x b := by
  have hfrom : pathProbFrom (κ.exceptAt κ' m) (x ++ [b]) t = pathProbFrom κ (x ++ [b]) t :=
    pathProbFrom_congr fun s a _ => exceptOn_apply_of_notMem (fun hmem : _ = m => by
      simp only [List.length_append, List.length_singleton] at hmem
      lia) a
  rw [pathProb_append, pathProb_append, pathProbFrom_cons, pathProbFrom_cons, hfrom,
    pathProb_exceptAt hx.le, exceptOn_apply_of_mem (show x ∈ {y : List α | y.length = m} from hx)]
  ring

/-- After the designated event, the exception rule and the global rule make the same
predictions. -/
theorem cond_pathProb_exceptAt {m : ℕ} {x : List α} (hx : m < x.length)
    (h0 : κ.pathProb x ≠ 0) (h0' : (κ.exceptAt κ' m).pathProb x ≠ 0) (h' : List α) :
    cond (κ.exceptAt κ' m).pathProb x h' = cond κ.pathProb x h' := by
  rw [cond_pathProb _ h0', cond_pathProb _ h0]
  exact pathProbFrom_congr fun s a _ => exceptOn_apply_of_notMem (fun hmem : _ = m => by
    simp only [List.length_append] at hmem
    lia) a

end Exception

end Kernel

end SOA.Stream
