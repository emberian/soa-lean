import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# The ergodic theorem for primitive stochastic matrices

For a row-stochastic matrix `P` (nonnegative entries, every row summing to `1`) some power of
which is entrywise positive (`Matrix.IsPrimitive`), the powers `P ^ m` converge, at a geometric
rate, to the matrix `1 πᵀ` all of whose rows equal one probability vector `π`; `π` is strictly
positive, it is the unique stationary probability vector (`π P = π`), and it is the limit law of
the Markov chain with transition matrix `P` from any initial law.

This is the finite-state Markov chain convergence theorem; the proof is Doeblin's / Dobrushin's
contraction argument (Seneta, *Non-negative Matrices and Markov Chains*): if
every entry of a stochastic matrix `Q` is at least `δ`, then `Q` contracts the oscillation
`max f - min f` of every vector `f` by the factor `1 - card n * δ`. It needs neither eigenvalues
nor compactness, and is the engine of the Perron–Frobenius convergence theorem in
`SOA.LinearAlgebra.PerronFrobenius`.

## Main results

* `Matrix.Dobrushin.osc_mulVec_le`: the contraction estimate.
* `Matrix.IsPrimitive.exists_stationary_of_mem_rowStochastic`: **the ergodic theorem.** A
  primitive stochastic `P` has a strictly positive stationary probability vector `π` with
  `|(P ^ m) i j - π j| ≤ C ρ ^ m` for some `C` and `ρ < 1`.
* `Matrix.IsPrimitive.tendsto_pow_of_mem_rowStochastic`: `P ^ m → vecMulVec 1 π`.
* `Matrix.IsPrimitive.stationary_unique_of_mem_rowStochastic`: `π` is the only stationary
  probability vector.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, revised printing of the 2nd edition,
  Springer Series in Statistics, Springer, New York, 2006, doi:10.1007/0-387-32792-4.
  The standard reference for the coefficient of ergodicity; the book was not available to this
  development, so no section numbers are given.
-/

open Finset Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Geometric decay along a subsequence of step `k` is geometric decay: `γ ^ (m / k) ≤ C ρ ^ m`
for some `C` and some `ρ < 1`. -/
theorem exists_pow_div_le_geometric {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk : 0 < k) :
    ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m : ℕ, γ ^ (m / k) ≤ C * ρ ^ m := by
  set γ' := max γ (1 / 2)
  have hγ'0 : 0 < γ' := lt_max_of_lt_right (by norm_num)
  have hγ'1 : γ' < 1 := max_lt hγ1 (by norm_num)
  set ρ := γ' ^ ((k : ℝ)⁻¹)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hγ'0.le _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hγ'0.le hγ'1 (by positivity)
  have hρk : ρ ^ k = γ' := Real.rpow_inv_natCast_pow hγ'0.le hk.ne'
  refine ⟨γ'⁻¹, ρ, hρ0, hρ1, fun m => ?_⟩
  have hm : m ≤ k * (m / k + 1) := by
    have := Nat.lt_mul_div_succ m hk
    omega
  calc γ ^ (m / k) ≤ γ' ^ (m / k) := pow_le_pow_left₀ hγ0 (le_max_left _ _) _
    _ = γ'⁻¹ * γ' ^ (m / k + 1) := by rw [pow_succ]; field_simp
    _ = γ'⁻¹ * ρ ^ (k * (m / k + 1)) := by rw [pow_mul, hρk]
    _ ≤ γ'⁻¹ * ρ ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le hm) (inv_nonneg.2 hγ'0.le)

namespace Dobrushin

variable [Nonempty n]

omit [DecidableEq n] in
/-- The oscillation `max f - min f` of a vector. -/
noncomputable def osc (f : n → ℝ) : ℝ := univ.sup' univ_nonempty f - univ.inf' univ_nonempty f

omit [DecidableEq n] in
theorem osc_nonneg (f : n → ℝ) : 0 ≤ osc f := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact sub_nonneg.2 ((inf'_le _ (mem_univ i)).trans (le_sup' _ (mem_univ i)))

variable {P : Matrix n n ℝ}

omit [DecidableEq n] [Nonempty n] in
theorem mulVec_apply_eq (f : n → ℝ) (i : n) : (P *ᵥ f) i = ∑ j, P i j * f j := rfl

/-- A stochastic matrix does not decrease the minimum. -/
theorem inf'_le_mulVec (hP : P ∈ rowStochastic ℝ n) (f : n → ℝ) (i : n) :
    univ.inf' univ_nonempty f ≤ (P *ᵥ f) i := by
  calc univ.inf' univ_nonempty f = ∑ j, P i j * univ.inf' univ_nonempty f := by
        rw [← sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]
    _ ≤ ∑ j, P i j * f j := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ j)) (nonneg_of_mem_rowStochastic hP)

/-- A stochastic matrix does not increase the maximum. -/
theorem mulVec_le_sup' (hP : P ∈ rowStochastic ℝ n) (f : n → ℝ) (i : n) :
    (P *ᵥ f) i ≤ univ.sup' univ_nonempty f := by
  calc (P *ᵥ f) i = ∑ j, P i j * f j := rfl
    _ ≤ ∑ j, P i j * univ.sup' univ_nonempty f := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ j)) (nonneg_of_mem_rowStochastic hP)
    _ = univ.sup' univ_nonempty f := by rw [← sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

theorem inf'_le_inf'_mulVec (hP : P ∈ rowStochastic ℝ n) (f : n → ℝ) :
    univ.inf' univ_nonempty f ≤ univ.inf' univ_nonempty (P *ᵥ f) :=
  le_inf' _ _ fun i _ => inf'_le_mulVec hP f i

theorem sup'_mulVec_le_sup' (hP : P ∈ rowStochastic ℝ n) (f : n → ℝ) :
    univ.sup' univ_nonempty (P *ᵥ f) ≤ univ.sup' univ_nonempty f :=
  sup'_le _ _ fun i _ => mulVec_le_sup' hP f i

theorem osc_mulVec_le_self (hP : P ∈ rowStochastic ℝ n) (f : n → ℝ) : osc (P *ᵥ f) ≤ osc f := by
  have := inf'_le_inf'_mulVec hP f
  have := sup'_mulVec_le_sup' hP f
  unfold osc
  linarith

theorem card_mul_le_one (hP : P ∈ rowStochastic ℝ n) {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j) :
    (Fintype.card n : ℝ) * δ ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  calc (Fintype.card n : ℝ) * δ = ∑ _j : n, δ := by simp
    _ ≤ ∑ j, P i j := sum_le_sum fun j _ => hδ i j
    _ = 1 := sum_row_of_mem_rowStochastic hP i

/-- **Doeblin's minorisation, upper half.** If every entry of the stochastic matrix `P` is at
least `δ`, then `(P f) i ≤ δ ∑ f + (1 - card n * δ) max f`. -/
theorem mulVec_le_of_le (hP : P ∈ rowStochastic ℝ n) {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j)
    (f : n → ℝ) (i : n) :
    (P *ᵥ f) i ≤ δ * ∑ j, f j + (1 - Fintype.card n * δ) * univ.sup' univ_nonempty f := by
  have hsum : ∑ j, (P i j - δ) = 1 - Fintype.card n * δ := by
    simp [sum_sub_distrib, sum_row_of_mem_rowStochastic hP]
  calc (P *ᵥ f) i = ∑ j, (δ * f j + (P i j - δ) * f j) := by
        rw [mulVec_apply_eq]; exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, (δ * f j + (P i j - δ) * univ.sup' univ_nonempty f) := sum_le_sum fun j _ => by
        gcongr
        · exact sub_nonneg.2 (hδ i j)
        · exact le_sup' _ (mem_univ j)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, hsum]

/-- **Doeblin's minorisation, lower half.** -/
theorem le_mulVec_of_le (hP : P ∈ rowStochastic ℝ n) {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j)
    (f : n → ℝ) (i : n) :
    δ * ∑ j, f j + (1 - Fintype.card n * δ) * univ.inf' univ_nonempty f ≤ (P *ᵥ f) i := by
  have hsum : ∑ j, (P i j - δ) = 1 - Fintype.card n * δ := by
    simp [sum_sub_distrib, sum_row_of_mem_rowStochastic hP]
  calc _ = ∑ j, (δ * f j + (P i j - δ) * univ.inf' univ_nonempty f) := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul, hsum]
    _ ≤ ∑ j, (δ * f j + (P i j - δ) * f j) := sum_le_sum fun j _ => by
        gcongr
        · exact sub_nonneg.2 (hδ i j)
        · exact inf'_le _ (mem_univ j)
    _ = (P *ᵥ f) i := by
        rw [mulVec_apply_eq]; exact sum_congr rfl fun j _ => by ring

/-- **Dobrushin's contraction.** If every entry of the stochastic matrix `P` is at least `δ`,
then `P` contracts oscillations by the factor `1 - card n * δ`. -/
theorem osc_mulVec_le (hP : P ∈ rowStochastic ℝ n) {δ : ℝ} (hδ : ∀ i j, δ ≤ P i j)
    (f : n → ℝ) : osc (P *ᵥ f) ≤ (1 - Fintype.card n * δ) * osc f := by
  have h1 := sup'_le univ_nonempty _ fun i _ => mulVec_le_of_le hP hδ f i
  have h2 := le_inf' univ_nonempty _ fun i _ => le_mulVec_of_le hP hδ f i
  unfold osc
  rw [mul_sub]
  linarith

section Powers

omit [Nonempty n] in
theorem pow_succ_mulVec (P : Matrix n n ℝ) (f : n → ℝ) (m : ℕ) :
    P ^ (m + 1) *ᵥ f = P *ᵥ (P ^ m *ᵥ f) := by
  rw [pow_succ', mulVec_mulVec]

omit [Nonempty n] in
theorem pow_add_mulVec (P : Matrix n n ℝ) (f : n → ℝ) (a b : ℕ) :
    P ^ (a + b) *ᵥ f = P ^ b *ᵥ (P ^ a *ᵥ f) := by
  rw [add_comm, pow_add, mulVec_mulVec]

/-- Oscillations along the orbit `P ^ m f` decay like `(1 - card n * δ) ^ (m / k)` when every
entry of `P ^ k` is at least `δ`. -/
theorem osc_pow_mulVec_le (hP : P ∈ rowStochastic ℝ n) {k : ℕ} {δ : ℝ}
    (hδ : ∀ i j, δ ≤ (P ^ k) i j) (f : n → ℝ) (m : ℕ) :
    osc (P ^ m *ᵥ f) ≤ (1 - Fintype.card n * δ) ^ (m / k) * osc f := by
  have hPk : P ^ k ∈ rowStochastic ℝ n := Submonoid.pow_mem _ hP k
  have hγ : 0 ≤ 1 - Fintype.card n * δ := sub_nonneg.2 (card_mul_le_one hPk hδ)
  have hq : ∀ q, osc (P ^ (k * q) *ᵥ f) ≤ (1 - Fintype.card n * δ) ^ q * osc f := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add_mulVec, pow_succ, mul_comm _ (1 - _), mul_assoc]
      exact (osc_mulVec_le hPk hδ _).trans (mul_le_mul_of_nonneg_left ih hγ)
  have hmono : ∀ a b, osc (P ^ (a + b) *ᵥ f) ≤ osc (P ^ a *ᵥ f) := fun a b => by
    rw [pow_add_mulVec]
    exact osc_mulVec_le_self (Submonoid.pow_mem _ hP b) _
  calc osc (P ^ m *ᵥ f) = osc (P ^ (k * (m / k) + m % k) *ᵥ f) := by rw [Nat.div_add_mod]
    _ ≤ osc (P ^ (k * (m / k)) *ᵥ f) := hmono _ _
    _ ≤ _ := hq _

/-- The limit of the orbit `P ^ m f` of a stochastic matrix: the supremum of the minima. -/
noncomputable def limit (P : Matrix n n ℝ) (f : n → ℝ) : ℝ :=
  ⨆ m : ℕ, univ.inf' univ_nonempty (P ^ m *ᵥ f)

/-- Every coordinate of `P ^ m f` lies within the current oscillation of the limit. -/
theorem abs_pow_mulVec_sub_limit_le (hP : P ∈ rowStochastic ℝ n) (f : n → ℝ) (m : ℕ) (i : n) :
    |(P ^ m *ᵥ f) i - limit P f| ≤ osc (P ^ m *ᵥ f) := by
  have hinf : Monotone fun m => univ.inf' univ_nonempty (P ^ m *ᵥ f) :=
    monotone_nat_of_le_succ fun m => by
      rw [pow_succ_mulVec]; exact inf'_le_inf'_mulVec hP _
  have hsup : Antitone fun m => univ.sup' univ_nonempty (P ^ m *ᵥ f) :=
    antitone_nat_of_succ_le fun m => by
      rw [pow_succ_mulVec]; exact sup'_mulVec_le_sup' hP _
  have hle : ∀ a b, univ.inf' univ_nonempty (P ^ a *ᵥ f) ≤ univ.sup' univ_nonempty (P ^ b *ᵥ f) :=
    fun a b => by
      obtain ⟨j⟩ := ‹Nonempty n›
      rcases le_total a b with hab | hab
      · exact (hinf hab).trans ((inf'_le _ (mem_univ j)).trans (le_sup' _ (mem_univ j)))
      · exact ((inf'_le _ (mem_univ j)).trans (le_sup' _ (mem_univ j))).trans (hsup hab)
  have hbdd : BddAbove (Set.range fun m => univ.inf' univ_nonempty (P ^ m *ᵥ f)) :=
    ⟨_, Set.forall_mem_range.2 fun a => hle a 0⟩
  have h1 : univ.inf' univ_nonempty (P ^ m *ᵥ f) ≤ limit P f := le_ciSup hbdd m
  have h2 : limit P f ≤ univ.sup' univ_nonempty (P ^ m *ᵥ f) := ciSup_le fun a => hle a m
  have h3 := inf'_le (P ^ m *ᵥ f) (mem_univ i)
  have h4 := le_sup' (P ^ m *ᵥ f) (mem_univ i)
  rw [abs_sub_le_iff]
  unfold osc
  constructor <;> linarith

end Powers

end Dobrushin

open Dobrushin

variable {P : Matrix n n ℝ}

theorem pow_mulVec_single_one_apply (P : Matrix n n ℝ) (m : ℕ) (i j : n) :
    (P ^ m *ᵥ Pi.single j 1) i = (P ^ m) i j := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **The ergodic theorem for primitive stochastic matrices.** If `P` is stochastic and some
power of `P` is entrywise positive, there is a strictly positive probability vector `π`,
stationary for `P`, such that `(P ^ m) i j → π j` geometrically fast, uniformly in `i, j`. -/
theorem IsPrimitive.exists_stationary_of_mem_rowStochastic [Nonempty n] (hprim : P.IsPrimitive)
    (hP : P ∈ rowStochastic ℝ n) :
    ∃ π : n → ℝ, (∀ j, 0 < π j) ∧ ∑ j, π j = 1 ∧ π ᵥ* P = π ∧
      ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ m i j, |(P ^ m) i j - π j| ≤ C * ρ ^ m := by
  obtain ⟨k, hk, hpos⟩ := hprim.exists_pos_pow
  -- the smallest entry of `P ^ k`
  set δ := univ.inf' univ_nonempty fun ij : n × n => (P ^ k) ij.1 ij.2 with hδdef
  have hδ : ∀ i j, δ ≤ (P ^ k) i j := fun i j => inf'_le (fun ij : n × n => (P ^ k) ij.1 ij.2)
    (mem_univ (i, j))
  have hδ0 : 0 < δ := (lt_inf'_iff _).2 fun ij _ => hpos ij.1 ij.2
  have hPk : P ^ k ∈ rowStochastic ℝ n := Submonoid.pow_mem _ hP k
  set γ := 1 - Fintype.card n * δ
  have hγ0 : 0 ≤ γ := sub_nonneg.2 (card_mul_le_one hPk hδ)
  have hγ1 : γ < 1 := by
    have : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    simp only [γ]; nlinarith
  obtain ⟨C, ρ, hρ0, hρ1, hCρ⟩ := exists_pow_div_le_geometric hγ0 hγ1 hk
  set π : n → ℝ := fun j => limit P (Pi.single j 1)
  -- the estimate
  have hest : ∀ m i j, |(P ^ m) i j - π j| ≤ γ ^ (m / k) * osc (Pi.single j (1 : ℝ) : n → ℝ) :=
    fun m i j => by
      rw [← pow_mulVec_single_one_apply]
      exact (abs_pow_mulVec_sub_limit_le hP _ m i).trans (osc_pow_mulVec_le hP hδ _ m)
  have hosc : ∀ j : n, osc (Pi.single j (1 : ℝ) : n → ℝ) ≤ 1 := fun j => by
    unfold osc
    have h1 : univ.sup' univ_nonempty (Pi.single j (1 : ℝ) : n → ℝ) ≤ 1 :=
      sup'_le _ _ fun i _ => by by_cases hij : i = j <;> simp [hij]
    have h2 : 0 ≤ univ.inf' univ_nonempty (Pi.single j (1 : ℝ) : n → ℝ) :=
      le_inf' _ _ fun i _ => by by_cases hij : i = j <;> simp [hij]
    linarith
  have hest' : ∀ m i j, |(P ^ m) i j - π j| ≤ C * ρ ^ m := fun m i j =>
    (hest m i j).trans ((mul_le_of_le_one_right (pow_nonneg hγ0 _) (hosc j)).trans (hCρ m))
  have htend : ∀ i j, Tendsto (fun m => (P ^ m) i j) atTop (𝓝 (π j)) := fun i j => by
    have hC : Tendsto (fun m => C * ρ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => hest' m i j) hC
  obtain ⟨i₀⟩ := ‹Nonempty n›
  -- the limit is a probability vector
  have hsum : ∑ j, π j = 1 := by
    have : Tendsto (fun m => ∑ j, (P ^ m) i₀ j) atTop (𝓝 (∑ j, π j)) :=
      tendsto_finsetSum _ fun j _ => htend i₀ j
    refine tendsto_nhds_unique this ?_
    have h1 : ∀ m, ∑ j, (P ^ m) i₀ j = 1 := fun m =>
      sum_row_of_mem_rowStochastic (Submonoid.pow_mem _ hP m) i₀
    simp only [h1]
    exact tendsto_const_nhds
  have hπ0 : ∀ j, 0 ≤ π j := fun j =>
    ge_of_tendsto' (htend i₀ j) fun m => nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hP m)
  -- stationarity: pass to the limit in `P ^ (m+1) = P ^ m * P`
  have hstat : π ᵥ* P = π := by
    funext j
    have h1 : Tendsto (fun m => (P ^ (m + 1)) i₀ j) atTop (𝓝 (π j)) :=
      (htend i₀ j).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m => (P ^ (m + 1)) i₀ j) atTop (𝓝 ((π ᵥ* P) j)) := by
      have : ∀ m, (P ^ (m + 1)) i₀ j = ∑ l, (P ^ m) i₀ l * P l j := fun m => by
        rw [pow_succ, Matrix.mul_apply]
      simp only [this]
      exact tendsto_finsetSum _ fun l _ => (htend i₀ l).mul_const _
    exact tendsto_nhds_unique h2 h1
  -- positivity: `π = π P ^ k ≥ δ ∑ π`
  have hstatk : ∀ m, π ᵥ* P ^ m = π := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, hstat]
  refine ⟨π, fun j => ?_, hsum, hstat, C, ρ, hρ0, hρ1, hest'⟩
  calc 0 < δ := hδ0
    _ = ∑ l, π l * δ := by rw [← sum_mul, hsum, one_mul]
    _ ≤ ∑ l, π l * (P ^ k) l j := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hδ l j) (hπ0 l)
    _ = π j := congrFun (hstatk k) j

omit [Fintype n] [DecidableEq n] in
/-- Uniform geometric bounds give entrywise convergence of matrix powers. -/
theorem tendsto_of_abs_sub_le_geometric {A : ℕ → Matrix n n ℝ} {L : Matrix n n ℝ} {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (h : ∀ m i j, |A m i j - L i j| ≤ C * ρ ^ m) :
    Tendsto A atTop (𝓝 L) := by
  have hC : Tendsto (fun m => C * ρ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => h m i j) hC

/-- **Convergence of the powers of a primitive stochastic matrix** to the rank-one matrix whose
rows all equal the stationary law. -/
theorem IsPrimitive.tendsto_pow_of_mem_rowStochastic [Nonempty n] (hprim : P.IsPrimitive)
    (hP : P ∈ rowStochastic ℝ n) :
    ∃ π : n → ℝ, (∀ j, 0 < π j) ∧ ∑ j, π j = 1 ∧ π ᵥ* P = π ∧
      Tendsto (fun m => P ^ m) atTop (𝓝 (vecMulVec 1 π)) := by
  obtain ⟨π, hπ, hsum, hstat, C, ρ, hρ0, hρ1, hest⟩ :=
    hprim.exists_stationary_of_mem_rowStochastic hP
  exact ⟨π, hπ, hsum, hstat, tendsto_of_abs_sub_le_geometric hρ0 hρ1 fun m i j => by
    simpa [vecMulVec_apply] using hest m i j⟩

/-- **Uniqueness of the stationary law.** For a primitive stochastic matrix, any (possibly
signed) vector of total mass `1` fixed by `P` is the stationary law. -/
theorem IsPrimitive.stationary_unique_of_mem_rowStochastic [Nonempty n] (hprim : P.IsPrimitive)
    (hP : P ∈ rowStochastic ℝ n) {μ ν : n → ℝ} (hμ : ∑ i, μ i = 1) (hμP : μ ᵥ* P = μ)
    (hν : ∑ i, ν i = 1) (hνP : ν ᵥ* P = ν) : μ = ν := by
  obtain ⟨π, -, -, -, hlim⟩ := hprim.tendsto_pow_of_mem_rowStochastic hP
  have key : ∀ μ : n → ℝ, ∑ i, μ i = 1 → μ ᵥ* P = μ → μ = π := fun μ hμ hμP => by
    have hfix : ∀ m, μ ᵥ* P ^ m = μ := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, hμP]
    have hc : Tendsto (fun m => μ ᵥ* P ^ m) atTop (𝓝 (μ ᵥ* vecMulVec 1 π)) :=
      ((continuous_const.matrix_vecMul continuous_id).tendsto _).comp hlim
    simp only [hfix] at hc
    rw [tendsto_const_nhds_iff] at hc
    rw [hc]
    funext j
    simp [vecMul, dotProduct, vecMulVec_apply, ← sum_mul, hμ]
  rw [key μ hμ hμP, key ν hν hνP]

end Matrix

#print axioms Matrix.Dobrushin.osc_mulVec_le
#print axioms Matrix.IsPrimitive.exists_stationary_of_mem_rowStochastic
#print axioms Matrix.IsPrimitive.tendsto_pow_of_mem_rowStochastic
#print axioms Matrix.IsPrimitive.stationary_unique_of_mem_rowStochastic
