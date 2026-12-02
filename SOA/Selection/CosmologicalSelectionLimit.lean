import SOA.Selection.CosmologicalSelection
import SOA.LinearAlgebra.PerronFrobenius

set_option autoImplicit false

/-!
# Cosmological natural selection: the long-run limits

`SOA.Selection.CosmologicalSelection` computes the type laws of the mean branching process of
universes exactly, generation by generation, and leaves the limits open ("not proved here").
With the Perron–Frobenius theorem (`SOA.LinearAlgebra.PerronFrobenius`) this file proves them.

The mean matrix of the process is `M s t = N s * Q s t` (`meanMatrix`): a type-`s` universe has
`N s` children on average, each of type `t` with probability `Q s t`; the expected numbers of
universes in generation `n` are the row vector `m₀ M ^ n` (`genR_eq_vecMul`). Let `(r, v, w)` be
the Perron triple of `M`.

## Main results

* `tendsto_law_genR`, `tendsto_law_gen`: **the type law converges to the left Perron vector.**
  If `M` is primitive (for instance: every type has `N s > 0` and the mutation kernel is
  primitive, `isPrimitive_meanMatrix`), the law of the type of a random universe of generation
  `n` converges to `w / ∑ w`, from every nonzero initial population. `tendsto_law_gen` states
  this for the `ℝ≥0∞`-valued `law (gen N Q m₀ n)` of the base file.
* `tendsto_ancestorLawR`: **the ancestral distribution.** The law of the type of the
  generation-`n` ancestor of a random generation-`(n + k)` universe converges, as `n` and `k`
  tend to infinity jointly, to `α s = w s * v s` (normalised by `wᵀ v = 1`): Georgii–Baake's
  ancestral distribution `α_i = π_i h_i`. Deep ancestors are size-biased by the long-run
  reproductive value `v`, not by the one-generation fitness `N`.
* `left_div_sum_le`, `left_div_sum_le_of_lt`: **mutation–selection balance, quantified.** If
  every universe keeps its parent's type with probability at least `1 - ε`
  (`1 - ε ≤ Q s s`), the stationary law `w / ∑ w` puts mass at most `ε r / (r - N t)` on every
  type `t` with `N t < r`, and at most `ε (1 - ε) N t' / ((1 - ε) N t' - N t)` if
  `N t < (1 - ε) N t'` for some type `t'`; and `(1 - ε) max N ≤ r ≤ max N`
  (`perronRoot_bounds`). This is the multi-type form of the classical mutation–selection
  balance (mutant frequency of order mutation rate over selective disadvantage).
* `tendsto_left_div_sum_zero`: **as mutation vanishes, the stationary law concentrates on the
  global maxima of fitness.** For a family of kernels `Q ε` with `1 - ε ≤ Q ε s s`, the
  stationary mass of every type that is not a global maximiser of `N` tends to `0` as
  `ε → 0⁺`.

## Fidelity

* **Source claims.** Smolin (2006, §2): "At each such creation event there is a small change in
  `x` … Small here means compared to the step size under which `f(p)` changes appreciably …
  after many steps the ensemble converges to one in which almost every member is near a local
  extrema of `f(p)`"; Smolin (1992, abstract): "the parameters of our present Universe are near
  a local maximum of the number of black holes produced per universe". Smolin (1992, §2) defines
  `A(p)` as the normalised `N → ∞` limit of the distribution of universes created in the `N`-th
  generation or earlier, and expects (i) that the limit exists and (ii) that `A` "is peaked
  around local maxima of `R(p)`"; whether (iii) `A` is independent of the initial point and
  (iv) "strongly peaked around one global extremum" he leaves open ("may or may not").
  Georgii–Baake (2003, §§2–3): Perron–Frobenius gives a principal
  eigenvalue with positive left and right eigenvectors `π`, `h`; "the left eigenvector `π` holds
  the asymptotic proportions of the types in the population"; the ancestral distribution is
  `α_i = π_i h_i` (for the continuous-time process, almost surely on survival).
* **Proved.** For the mean process (expected numbers of universes): convergence of the type law
  to the left Perron vector; convergence of the ancestral law to `w ∘ v`; the quantitative
  mutation–selection bound; concentration on the global maxima of `N` as `ε → 0`.
* **Smolin's expectations, settled for the mean process and delimited.** For finitely many
  types and a primitive mean matrix, (i) and (iii) hold: the generation-`n` law converges to
  `w / ∑ w` from every initial population (`tendsto_law_genR`; Smolin's cumulative
  normalisation has the same limit when `r > 1`, which is not formalised). As the probability
  of mutating vanishes, (iv) holds: every type that is not a global maximum of `N` has limit
  mass `O(ε)`, whatever the shape of the kernel (`left_div_sum_le_of_lt`,
  `tendsto_left_div_sum_zero`). A global maximum is a local maximum, so (ii) and the master
  prediction M are not contradicted; what fails is the reading on which a *non-global* local
  maximum can host the typical universe of the limit law. `Example.localMax_mass_tendsto_zero`
  is the negative test: three types on a line with nearest-neighbour mutation and fitness
  `2, 1, 3`; type `0` is a strict local maximum (its only mutational neighbour is less fit),
  and its limit mass tends to `0` with the mutation rate. Three things are outside these
  theorems, and Smolin's picture may rely on them: (a) *transients*: the limits take
  `n → ∞` at fixed `ε` before `ε → 0`, while a population started near a local maximum stays
  there until it crosses the fitness valley, which takes longer the smaller `ε` (Smolin's own
  narrative — a random walk that climbs, stages of evolution, structure "in some given finite
  time" — is of this kind); (b) *his mutation model*: in Smolin every child's parameters move
  by a small step, so the probability of leaving a fine-grained type is not small, whereas
  `tendsto_left_div_sum_zero` needs `1 - ε ≤ Q s s` with `ε → 0`; the small-step-size limit
  on a continuum is not treated here; (c) *finite, random populations* (extinction, drift),
  which the mean process does not see.
* **Assumed.** Finitely many types; deterministic expected counts (the mean process: these are
  statements about `E Z_n`, not about the random proportions; the almost-sure versions are the
  Kesten–Stigum theorem, not proved here); primitivity of `M` for the convergence statements.
  The mutation–selection bounds need only a Perron triple and `1 - ε ≤ Q s s`.
* **Negative tests.** `Example.localMax_mass_tendsto_zero` (above). In
  `SOA.LinearAlgebra.PerronFrobenius`, the swap matrix shows that primitivity cannot be
  weakened to irreducibility in the convergence theorem.
* **Non-vacuity.** `Example.isPrimitive_meanMatrix_line`: the line example satisfies the
  primitivity hypothesis for every `ε ∈ (0, 1)`, so Perron triples exist and all theorems
  apply.

## References

* L. Smolin, *Did the universe evolve?*, Classical and Quantum Gravity 9 (1992) 173–191,
  doi:10.1088/0264-9381/9/1/016. Read: abstract and §2 (the definition of `A(p)` and
  properties (i)–(iv), pp. 176–177).
* L. Smolin, *The status of cosmological natural selection*, arXiv:hep-th/0612185 (2006).
  Read: §2 (hypotheses O, I, II).
* H.-O. Georgii, E. Baake, *Supercritical multitype branching processes: the ancestral types of
  typical individuals*, Advances in Applied Probability 35 (2003) 1090–1110,
  arXiv:math/0302049. Read: §§1–3 (the ancestral distribution `α = π h`, Theorem 2.1).
* J. Hermisson, O. Redner, H. Wagner, E. Baake, *Mutation–selection balance: ancestry, load,
  and maximum principle*, Theoretical Population Biology 62 (2002) 9–46,
  arXiv:cond-mat/0202432. Read: the abstract (deterministic mutation–selection balance and the
  ancestral distribution).
-/

open Finset Filter Topology Matrix
open scoped ENNReal

namespace SOA.Selection

variable {T : Type*} [Fintype T] [DecidableEq T]

/-! ### The mean matrix -/

/-- The mean matrix of the branching process: `M s t = N s * Q s t` is the expected number of
type-`t` children of a type-`s` universe. -/
def meanMatrix (N : T → ℝ) (Q : T → T → ℝ) : Matrix T T ℝ := of fun s t => N s * Q s t

variable {N : T → ℝ} {Q : T → T → ℝ} {m₀ : T → ℝ} {r : ℝ} {v w : T → ℝ}

omit [Fintype T] [DecidableEq T] in
theorem meanMatrix_nonneg (hN : ∀ s, 0 ≤ N s) (hQ : ∀ s t, 0 ≤ Q s t) (s t : T) :
    0 ≤ meanMatrix N Q s t :=
  mul_nonneg (hN s) (hQ s t)

/-- Generation `n` of the mean process is the row vector `m₀ M ^ n`. -/
theorem genR_eq_vecMul (N : T → ℝ) (Q : T → T → ℝ) (m₀ : T → ℝ) (n : ℕ) :
    genR N Q m₀ n = m₀ ᵥ* meanMatrix N Q ^ n := by
  induction n with
  | zero => simp [genR]
  | succ n ih =>
    rw [pow_succ, ← vecMul_vecMul, ← ih]
    funext t
    simp [genR, vecMul, dotProduct, meanMatrix, mul_assoc]

/-- **Primitivity of the mean matrix**: if every type reproduces (`N > 0`) and the mutation
kernel is primitive, the mean matrix is primitive. -/
theorem isPrimitive_meanMatrix (hN : ∀ s, 0 < N s) (hQ : (of Q).IsPrimitive) :
    (meanMatrix N Q).IsPrimitive := by
  have hQ0 : ∀ s t, 0 ≤ Q s t := hQ.nonneg
  have hM0 := meanMatrix_nonneg (fun s => (hN s).le) hQ0
  have key : ∀ k (i j : T), 0 < ((of Q) ^ k) i j → 0 < (meanMatrix N Q ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j h; simpa using h
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h ⊢
      obtain ⟨l, -, hl⟩ := exists_lt_of_sum_lt (s := univ)
        (f := fun _ => (0 : ℝ)) (g := fun l => ((of Q) ^ k) i l * (of Q) l j) (by simpa using h)
      have h1 : 0 ≤ ((of Q) ^ k) i l := pow_apply_nonneg hQ0 k i l
      have h2 : 0 < ((of Q) ^ k) i l := lt_of_le_of_ne h1 fun h' => by simp [← h'] at hl
      have h3 : 0 < Q l j := by
        have := (pos_and_pos_or_neg_and_neg_of_mul_pos hl).resolve_right (fun h' => by linarith)
        simpa using this.2
      exact sum_pos' (fun l' _ => mul_nonneg (pow_apply_nonneg hM0 k i l') (hM0 l' j))
        ⟨l, mem_univ l, mul_pos (ih i l h2) (mul_pos (hN l) h3)⟩
  obtain ⟨k, hk, hpos⟩ := hQ.exists_pos_pow
  exact ⟨hM0, k, hk, fun i j => key k i j (hpos i j)⟩

/-! ### The type law -/

/-- **Growth of the mean process**: `genR n / r ^ n → (m₀ ⬝ v) w`. -/
theorem tendsto_smul_genR [Nonempty T] (hM : (meanMatrix N Q).IsPrimitive)
    (h : (meanMatrix N Q).IsPerronTriple r v w) (m₀ : T → ℝ) :
    Tendsto (fun n => (r ^ n)⁻¹ • genR N Q m₀ n) atTop (𝓝 ((m₀ ⬝ᵥ v) • w)) := by
  have hc := (((continuous_const : Continuous fun _ : Matrix T T ℝ => m₀).matrix_vecMul
    continuous_id).tendsto _).comp (hM.tendsto_pow h)
  simp only [Function.comp_def, id, vecMul_vecMulVec] at hc
  refine hc.congr fun n => ?_
  rw [genR_eq_vecMul, vecMul_smul]

/-- **The type law of the mean process converges to the left Perron vector.** -/
theorem tendsto_law_genR [Nonempty T] (hM : (meanMatrix N Q).IsPrimitive)
    (h : (meanMatrix N Q).IsPerronTriple r v w) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0) (t : T) :
    Tendsto (fun n => genR N Q m₀ n t / ∑ s, genR N Q m₀ n s) atTop
      (𝓝 (w t / ∑ s, w s)) := by
  have hlim := tendsto_smul_genR hM h m₀
  have hc : 0 < m₀ ⬝ᵥ v := by rw [dotProduct_comm]; exact dotProduct_pos_of_pos h.right_pos hm0 hm
  have hW : 0 < ∑ s, w s := sum_pos (fun s _ => h.left_pos s) univ_nonempty
  have h1 : Tendsto (fun n => ((r ^ n)⁻¹ • genR N Q m₀ n) t) atTop (𝓝 ((m₀ ⬝ᵥ v) * w t)) :=
    ((continuous_apply t).tendsto _).comp hlim
  have h2 : Tendsto (fun n => ∑ s, ((r ^ n)⁻¹ • genR N Q m₀ n) s) atTop
      (𝓝 (∑ s, (m₀ ⬝ᵥ v) * w s)) :=
    tendsto_finsetSum _ fun s _ => ((continuous_apply s).tendsto _).comp hlim
  have h3 := h1.div h2 (by rw [← mul_sum]; positivity)
  rw [← mul_sum, mul_div_mul_left _ _ hc.ne'] at h3
  refine h3.congr fun n => ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ h.pos.ne'))

/-! ### Bridge to the `ℝ≥0∞`-valued mean process -/

omit [DecidableEq T] in
theorem gen_toReal {N : T → ℝ≥0∞} {Q : T → T → ℝ≥0∞} {m₀ : T → ℝ≥0∞} (hN : ∀ s, N s ≠ ⊤)
    (hQ : ∀ s t, Q s t ≠ ⊤) (hm : ∀ s, m₀ s ≠ ⊤) (n : ℕ) :
    (∀ t, gen N Q m₀ n t ≠ ⊤) ∧
      ∀ t, (gen N Q m₀ n t).toReal =
        genR (fun s => (N s).toReal) (fun s t => (Q s t).toReal) (fun s => (m₀ s).toReal) n t := by
  induction n with
  | zero => exact ⟨hm, fun t => rfl⟩
  | succ n ih =>
    have hfin : ∀ t s, gen N Q m₀ n s * N s * Q s t ≠ ⊤ := fun t s =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ih.1 s) (hN s)) (hQ s t)
    refine ⟨fun t => ENNReal.sum_ne_top.2 fun s _ => hfin t s, fun t => ?_⟩
    simp only [gen, genR]
    rw [ENNReal.toReal_sum fun s _ => hfin t s]
    exact sum_congr rfl fun s _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ih.2]

/-- **The law of the type of a random universe of generation `n` converges to the left Perron
vector**, for the `ℝ≥0∞`-valued mean process `gen` of `SOA.Selection.CosmologicalSelection`
with finite data. -/
theorem tendsto_law_gen [Nonempty T] {N : T → ℝ≥0∞} {Q : T → T → ℝ≥0∞} {m₀ : T → ℝ≥0∞}
    (hN : ∀ s, N s ≠ ⊤) (hQ : ∀ s t, Q s t ≠ ⊤) (hm : ∀ s, m₀ s ≠ ⊤) (hm0 : m₀ ≠ 0)
    (hM : (meanMatrix (fun s => (N s).toReal) (fun s t => (Q s t).toReal)).IsPrimitive)
    (h : (meanMatrix (fun s => (N s).toReal) (fun s t => (Q s t).toReal)).IsPerronTriple r v w)
    (t : T) :
    Tendsto (fun n => law (gen N Q m₀ n) t) atTop (𝓝 (ENNReal.ofReal (w t / ∑ s, w s))) := by
  have hm0' : (fun s => (m₀ s).toReal) ≠ 0 := fun h0 => hm0 (funext fun s => by
    have := congrFun h0 s
    simpa [ENNReal.toReal_eq_zero_iff, hm s] using this)
  have hreal := tendsto_law_genR hM h (fun s => ENNReal.toReal_nonneg) hm0' t
  refine (ENNReal.tendsto_ofReal hreal).congr fun n => ?_
  obtain ⟨hfin, heq⟩ := gen_toReal hN hQ hm n
  rw [law_eq]
  have hS : ∑ s, gen N Q m₀ n s ≠ ⊤ := ENNReal.sum_ne_top.2 fun s _ => hfin s
  have hdiv : gen N Q m₀ n t / ∑ s, gen N Q m₀ n s ≠ ⊤ := by
    rw [Ne, ENNReal.div_eq_top]
    rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact h1 (le_antisymm ((single_le_sum (fun s _ => zero_le) (mem_univ t)).trans h2.le)
        zero_le)
    · exact hfin t h1
  rw [← ENNReal.ofReal_toReal hdiv, ENNReal.toReal_div, ENNReal.toReal_sum fun s _ => hfin s,
    heq]
  simp only [heq]

/-! ### The ancestral distribution -/

/-- Expected numbers of `k`-th generation descendants, `M ^ k 1` (the real analogue of
`desc`). -/
def descR (N : T → ℝ) (Q : T → T → ℝ) (k : ℕ) : T → ℝ := meanMatrix N Q ^ k *ᵥ 1

/-- `descR` satisfies the recursion of `desc`. -/
theorem descR_succ (k : ℕ) (s : T) : descR N Q (k + 1) s = N s * ∑ t, Q s t * descR N Q k t := by
  simp only [descR, pow_succ', ← mulVec_mulVec]
  simp [mulVec, dotProduct, meanMatrix, mul_sum, mul_assoc]

theorem sum_genR_add (n k : ℕ) :
    ∑ t, genR N Q m₀ (n + k) t = ∑ s, genR N Q m₀ n s * descR N Q k s := by
  have : ∑ t, genR N Q m₀ (n + k) t = genR N Q m₀ (n + k) ⬝ᵥ 1 := by simp [dotProduct]
  rw [this, genR_eq_vecMul, genR_eq_vecMul, pow_add, ← vecMul_vecMul, ← dotProduct_mulVec]
  rfl

/-- The law of the type of the generation-`n` ancestor of a random generation-`(n + k)`
universe (the real analogue of `ancestorLaw`). -/
noncomputable def ancestorLawR (N : T → ℝ) (Q : T → T → ℝ) (m₀ : T → ℝ) (n k : ℕ) (s : T) : ℝ :=
  genR N Q m₀ n s * descR N Q k s / ∑ t, genR N Q m₀ (n + k) t

/-- **The ancestral distribution** (Georgii–Baake's `α = π h`, for the mean process): the law
of the type of the generation-`n` ancestor of a random generation-`(n + k)` universe tends to
`w s * v s` as `n, k → ∞` jointly. -/
theorem tendsto_ancestorLawR [Nonempty T] (hM : (meanMatrix N Q).IsPrimitive)
    (h : (meanMatrix N Q).IsPerronTriple r v w) (hm0 : ∀ t, 0 ≤ m₀ t) (hm : m₀ ≠ 0) (s : T) :
    Tendsto (fun p : ℕ × ℕ => ancestorLawR N Q m₀ p.1 p.2 s) (atTop ×ˢ atTop)
      (𝓝 (w s * v s)) := by
  set a : ℕ → T → ℝ := fun n => (r ^ n)⁻¹ • genR N Q m₀ n
  set d : ℕ → T → ℝ := fun k => (r ^ k)⁻¹ • descR N Q k
  have ha : Tendsto a atTop (𝓝 ((m₀ ⬝ᵥ v) • w)) := tendsto_smul_genR hM h m₀
  have hd : Tendsto d atTop (𝓝 ((w ⬝ᵥ 1) • v)) := by
    have hc := ((continuous_id.matrix_mulVec
      (continuous_const : Continuous fun _ : Matrix T T ℝ => (1 : T → ℝ))).tendsto _).comp
      (hM.tendsto_pow h)
    have hv : vecMulVec v w *ᵥ 1 = (w ⬝ᵥ 1) • v := by
      funext i; simp [mulVec, dotProduct, vecMulVec_apply, mul_sum, mul_comm]
    rw [Function.comp_def, id, hv] at hc
    refine hc.congr fun k => ?_
    simp only [d, descR, smul_mulVec, id]
  have hc : 0 < m₀ ⬝ᵥ v := by rw [dotProduct_comm]; exact dotProduct_pos_of_pos h.right_pos hm0 hm
  have hc' : 0 < w ⬝ᵥ 1 := dotProduct_pos_of_pos h.left_pos (fun _ => zero_le_one)
    (fun h0 => by obtain ⟨i⟩ := ‹Nonempty T›; simpa using congrFun h0 i)
  have hcomp : ∀ t, Tendsto (fun p : ℕ × ℕ => a p.1 t * d p.2 t) (atTop ×ˢ atTop)
      (𝓝 ((m₀ ⬝ᵥ v) * w t * ((w ⬝ᵥ 1) * v t))) := fun t =>
    ((((continuous_apply t).tendsto _).comp ha).comp tendsto_fst).mul
      ((((continuous_apply t).tendsto _).comp hd).comp tendsto_snd)
  have hsum := tendsto_finsetSum univ fun t _ => hcomp t
  have hlimden : ∑ t, (m₀ ⬝ᵥ v) * w t * ((w ⬝ᵥ 1) * v t) = (m₀ ⬝ᵥ v) * (w ⬝ᵥ 1) := by
    have := h.dotProduct_eq
    simp only [dotProduct] at this
    rw [show ∑ t, (m₀ ⬝ᵥ v) * w t * ((w ⬝ᵥ 1) * v t) =
        (m₀ ⬝ᵥ v) * (w ⬝ᵥ 1) * ∑ t, w t * v t from by
      rw [mul_sum]; exact sum_congr rfl fun t _ => by ring, this, mul_one]
  rw [hlimden] at hsum
  have hdiv := (hcomp s).div hsum (by positivity)
  have hlim : (m₀ ⬝ᵥ v) * w s * ((w ⬝ᵥ 1) * v s) / ((m₀ ⬝ᵥ v) * (w ⬝ᵥ 1)) = w s * v s := by
    field_simp
  rw [hlim] at hdiv
  refine hdiv.congr fun p => ?_
  have hr : ∀ n, (r ^ n)⁻¹ ≠ 0 := fun n => inv_ne_zero (pow_ne_zero _ h.pos.ne')
  have e : ∀ x y : ℝ, (r ^ p.1)⁻¹ * x * ((r ^ p.2)⁻¹ * y) =
      ((r ^ p.1)⁻¹ * (r ^ p.2)⁻¹) * (x * y) := fun x y => by ring
  simp only [Pi.div_apply, ancestorLawR, sum_genR_add, a, d, Pi.smul_apply, smul_eq_mul, e,
    ← mul_sum]
  exact mul_div_mul_left _ _ (mul_ne_zero (hr _) (hr _))

/-! ### Mutation–selection balance -/

section Balance

/-- A stochastic mutation kernel `Q` with mutation rate at most `ε`: nonnegative entries, rows
summing to `1`, and diagonal retention at least `1 - ε`. -/
structure IsSmallMutation (ε : ℝ) (Q : T → T → ℝ) : Prop where
  nonneg : ∀ s t, 0 ≤ Q s t
  sum_eq_one : ∀ s, ∑ t, Q s t = 1
  diag_ge : ∀ s, 1 - ε ≤ Q s s

/-- A small-mutation step `(Q, r, v, w)` for fitness `N` at mutation scale `ε`: `Q` satisfies
`IsSmallMutation ε Q`, and `meanMatrix N Q` is primitive with Perron triple `(r, v, w)`. -/
structure IsMetastableStep (N : T → ℝ) (ε : ℝ) (Q : T → T → ℝ) (r : ℝ) (v w : T → ℝ) : Prop
    extends IsSmallMutation ε Q where
  primitive : (meanMatrix N Q).IsPrimitive
  perron : (meanMatrix N Q).IsPerronTriple r v w

variable {ε : ℝ}

/-- **Bounds on the Perron root**: with mutation rate at most `ε`, the growth rate lies between
`(1 - ε) N s` (for every type `s`) and `max N`. -/
theorem perronRoot_bounds [Nonempty T] (hN : ∀ s, 0 ≤ N s) (hQ0 : ∀ s t, 0 ≤ Q s t)
    (hQ1 : ∀ s, ∑ t, Q s t = 1) (hε : ∀ s, 1 - ε ≤ Q s s)
    (h : (meanMatrix N Q).IsPerronTriple r v w) :
    (∀ s, (1 - ε) * N s ≤ r) ∧ r ≤ univ.sup' univ_nonempty N := by
  have hM0 := meanMatrix_nonneg hN hQ0
  refine ⟨fun s => ?_, ?_⟩
  · calc (1 - ε) * N s ≤ N s * Q s s := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hε s) (hN s)
      _ = meanMatrix N Q s s := rfl
      _ ≤ r := h.diag_le hM0 s
  · have hrow : (fun s => ∑ t, meanMatrix N Q s t) = N := funext fun s => by
      simp [meanMatrix, ← mul_sum, hQ1]
    have := h.le_sum_row.2
    rwa [hrow] at this

/-- **Mutation–selection balance.** If every universe keeps its parent's type with probability
at least `1 - ε`, then the stationary law `w / ∑ w` puts mass at most `ε r / (r - N t)` on every
type `t` less fit than the growth rate `r`. -/
theorem left_div_sum_le (hN : ∀ s, 0 ≤ N s) (hQ0 : ∀ s t, 0 ≤ Q s t)
    (hQ1 : ∀ s, ∑ t, Q s t = 1) (hε : ∀ s, 1 - ε ≤ Q s s)
    (h : (meanMatrix N Q).IsPerronTriple r v w) {t : T} (ht : N t < r) :
    w t / ∑ s, w s ≤ ε * r / (r - N t) := by
  have hQle : ∀ s t, Q s t ≤ 1 := fun s t => by
    rw [← hQ1 s]; exact single_le_sum (fun t _ => hQ0 s t) (mem_univ t)
  have hε0 : 0 ≤ ε := by linarith [hε t, hQle t t]
  have hoff : ∀ s t, s ≠ t → Q s t ≤ ε := fun s t hst => by
    have : Q s s + Q s t ≤ ∑ t', Q s t' := by
      rw [← sum_pair (f := fun t' => Q s t') hst]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t' _ _ => hQ0 s t'
    linarith [hQ1 s, hε s]
  have hw0 : ∀ s, 0 ≤ w s := fun s => (h.left_pos s).le
  set W := ∑ s, w s
  have hW : 0 < W := sum_pos (fun s _ => h.left_pos s) ⟨t, mem_univ t⟩
  -- the total output of the stationary population: `∑ w N = r W`
  have htot : ∑ s, w s * N s = r * W := by
    have := congrArg (fun f : T → ℝ => ∑ t, f t) h.vecMul_eq
    simp only [vecMul, dotProduct, meanMatrix, of_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [sum_comm] at this
    simp only [← mul_assoc, ← mul_sum, hQ1, mul_one] at this
    rw [this, mul_sum]
  -- the balance inequality `r w t ≤ N t w t + ε r W`
  have hbal : r * w t ≤ N t * w t + ε * (r * W) := by
    have := congrFun h.vecMul_eq t
    simp only [vecMul, dotProduct, meanMatrix, of_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, ← htot, mul_sum]
    calc ∑ s, w s * (N s * Q s t)
        ≤ ∑ s, ((if s = t then N t * w t else 0) + ε * (w s * N s)) := sum_le_sum fun s _ => by
          by_cases hst : s = t
          · subst hst
            rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
            have h1 := mul_le_mul_of_nonneg_left (hQle s s) (mul_nonneg (hw0 s) (hN s))
            have h2 := mul_nonneg hε0 (mul_nonneg (hw0 s) (hN s))
            calc w s * (N s * Q s s) = w s * N s * Q s s := by ring
              _ ≤ w s * N s * 1 := h1
              _ ≤ N s * w s + ε * (w s * N s) := by linarith
          · simp only [hst, ite_false, zero_add]
            have := mul_le_mul_of_nonneg_left (hoff s t hst) (mul_nonneg (hw0 s) (hN s))
            nlinarith
      _ = N t * w t + ∑ s, ε * (w s * N s) := by rw [sum_add_distrib, sum_ite_eq']; simp
  rw [div_le_div_iff₀ hW (by linarith)]
  nlinarith

/-- **Mutation–selection balance, in terms of fitness only.** If `N t < (1 - ε) N t'` for some
type `t'`, the stationary mass of `t` is at most `ε (1 - ε) N t' / ((1 - ε) N t' - N t)`. -/
theorem left_div_sum_le_of_lt (hN : ∀ s, 0 ≤ N s) (hQ0 : ∀ s t, 0 ≤ Q s t)
    (hQ1 : ∀ s, ∑ t, Q s t = 1) (hε : ∀ s, 1 - ε ≤ Q s s)
    (h : (meanMatrix N Q).IsPerronTriple r v w) {t t' : T} (htt' : N t < (1 - ε) * N t') :
    w t / ∑ s, w s ≤ ε * ((1 - ε) * N t') / ((1 - ε) * N t' - N t) := by
  have : Nonempty T := ⟨t⟩
  have hr := (perronRoot_bounds hN hQ0 hQ1 hε h).1 t'
  have hQle : Q t t ≤ 1 := by
    rw [← hQ1 t]; exact single_le_sum (fun t'' _ => hQ0 t t'') (mem_univ t)
  have hε0 : 0 ≤ ε := by linarith [hε t]
  refine (left_div_sum_le hN hQ0 hQ1 hε h (htt'.trans_le hr)).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hN t, mul_nonneg hε0 (hN t)]

/-- **As mutation vanishes, the stationary law concentrates on the global maxima of fitness.**
Let `Q ε` be mutation kernels with `1 - ε ≤ Q ε s s`, with Perron triples `(r ε, v ε, w ε)` of
the mean matrices, for all small `ε > 0`. Every type `t` less fit than some other type `t'` has
stationary mass tending to `0` as `ε → 0⁺`. Nothing is assumed about the shape of the mutation
kernel beyond `1 - ε ≤ Q ε s s` (the probability of mutating at all vanishes): concentration is
on the global maxima of `N` even for nearest-neighbour mutation. -/
theorem tendsto_left_div_sum_zero (hN : ∀ s, 0 ≤ N s) {Q : ℝ → T → T → ℝ} {r : ℝ → ℝ}
    {v w : ℝ → T → ℝ}
    (hQ : ∀ᶠ ε in 𝓝[>] 0, IsSmallMutation ε (Q ε))
    (hP : ∀ᶠ ε in 𝓝[>] 0, (meanMatrix N (Q ε)).IsPerronTriple (r ε) (v ε) (w ε))
    {t t' : T} (htt' : N t < N t') :
    Tendsto (fun ε => w ε t / ∑ s, w ε s) (𝓝[>] 0) (𝓝 0) := by
  set b : ℝ → ℝ := fun ε => ε * ((1 - ε) * N t') / ((1 - ε) * N t' - N t)
  have hb : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have hnum : ContinuousAt (fun ε : ℝ => ε * ((1 - ε) * N t')) 0 := by fun_prop
    have hden : ContinuousAt (fun ε : ℝ => (1 - ε) * N t' - N t) 0 := by fun_prop
    have hcont : ContinuousAt b 0 := hnum.div hden (by simp only [sub_zero, one_mul]; linarith)
    have := hcont.tendsto
    simp only [b, zero_mul, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), N t < (1 - ε) * N t' := by
    have : Tendsto (fun ε : ℝ => (1 - ε) * N t') (𝓝 0) (𝓝 (N t')) := by
      have : Continuous fun ε : ℝ => (1 - ε) * N t' := by fun_prop
      simpa using this.tendsto 0
    exact (this.eventually (lt_mem_nhds htt')).filter_mono nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [hP] with ε hPε
    exact div_nonneg (hPε.left_pos t).le (sum_nonneg fun s _ => (hPε.left_pos s).le)
  · filter_upwards [hQ, hP, hlt] with ε hε hPε hεt
    exact left_div_sum_le_of_lt hN hε.nonneg hε.sum_eq_one hε.diag_ge hPε hεt

end Balance

/-! ### Examples -/

namespace Example

/-- Three universe types on a line, fitness `2, 1, 3`: type `0` is a strict local maximum,
type `2` the global maximum. -/
def Nline : Fin 3 → ℝ := ![2, 1, 3]

/-- Nearest-neighbour mutation at rate `ε` on the line `0 — 1 — 2`. -/
noncomputable def Qline (ε : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 - ε, ε, 0], ![ε / 2, 1 - ε, ε / 2], ![0, ε, 1 - ε]]

/-- Type `0` is a strict local maximum of fitness for the mutation graph: every type it mutates
into with positive probability is less fit. -/
theorem localMax (ε : ℝ) (s : Fin 3) (hs : s ≠ 0) (hQ : 0 < Qline ε 0 s) : Nline s < Nline 0 := by
  fin_cases s
  · exact absurd rfl hs
  · simp [Nline]
  · simp [Qline] at hQ

theorem Qline_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s t : Fin 3) : 0 ≤ Qline ε s t := by
  fin_cases s <;> fin_cases t <;> simp [Qline] <;> linarith

theorem Qline_sum (ε : ℝ) (s : Fin 3) : ∑ t, Qline ε s t = 1 := by
  fin_cases s <;> simp [Qline, Fin.sum_univ_three]; ring

theorem Qline_diag (ε : ℝ) (s : Fin 3) : 1 - ε ≤ Qline ε s s := by
  fin_cases s <;> simp [Qline]

theorem isSmallMutation_Qline {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsSmallMutation ε (Qline ε) :=
  ⟨Qline_nonneg h0 h1, Qline_sum ε, Qline_diag ε⟩

/-- **Non-vacuity**: the mean matrix of the line example is primitive for every `ε ∈ (0, 1)`,
so it has a Perron triple and the theorems above apply. -/
theorem isPrimitive_meanMatrix_line {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (meanMatrix Nline (Qline ε)).IsPrimitive := by
  refine isPrimitive_meanMatrix (fun s => by fin_cases s <;> simp [Nline]) ⟨fun s t =>
    Qline_nonneg h0.le h1.le s t, 2, two_pos, fun i j => ?_⟩
  have h1' : 0 < 1 - ε := by linarith
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_three, Qline] <;> positivity

theorem exists_isPerronTriple_line {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ r v w, (meanMatrix Nline (Qline ε)).IsPerronTriple r v w :=
  (isPrimitive_meanMatrix_line h0 h1).exists_isPerronTriple.imp fun _ h =>
    h.imp fun _ h => h.imp fun _ h => h.1

/-- **Negative test: a non-global local maximum carries no limit mass.** In the line example the
strict local maximum `0` loses all its stationary mass as the mutation rate vanishes, for any
choice of Perron triples. (The mass goes to the global maximum `2`, itself a local maximum.) -/
theorem localMax_mass_tendsto_zero {r : ℝ → ℝ} {v w : ℝ → Fin 3 → ℝ}
    (h : ∀ ε, 0 < ε → ε < 1 → (meanMatrix Nline (Qline ε)).IsPerronTriple (r ε) (v ε) (w ε)) :
    Tendsto (fun ε => w ε 0 / ∑ s, w ε s) (𝓝[>] 0) (𝓝 0) := by
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  refine tendsto_left_div_sum_zero (N := Nline) (Q := Qline) (r := r) (v := v) (t' := 2)
    (fun s => by fin_cases s <;> simp [Nline]) ?_ ?_ (by simp [Nline]; norm_num)
  · filter_upwards [self_mem_nhdsWithin, hlt] with ε (hε0 : 0 < ε) hε1
    exact isSmallMutation_Qline hε0.le hε1.le
  · filter_upwards [self_mem_nhdsWithin, hlt] with ε (hε0 : 0 < ε) hε1
    exact h ε hε0 hε1

end Example

end SOA.Selection
