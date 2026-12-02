import SOA.Quantum.StrassenSpectrum
import Mathlib.Analysis.Subadditive

set_option autoImplicit false

/-! # Asymptotic tensor rank

## Main definitions

* `tensorRank X` is the least dimension of a full-party diagonal restricting to `X`.
* `asympRank X` is the exponential growth rate of rank under tensor powers.

## Main results

* `tendsto_tensorRank_rpow_inv` gives the limit of the nth roots of the tensor-power ranks.
* `asympRank_eq_ciSup_spectralPoint` identifies this limit with the supremum of the spectral
  values. `exists_spectralPoint_eq_asympRank` shows that a spectral point attains it.
* Asymptotic rank preserves powers, is subadditive under direct sums, and is submultiplicative
  under tensor products.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384 (1988).
-/

open Finset Filter Topology
namespace SOA.Quantum.PartyTensor

variable {K J : Type*}

/-- The zeroth tensor power is the unit tensor. -/
def tensorPow [One K] [Mul K] (X : PartyTensor K J) : ℕ → PartyTensor K J
  | 0 => one
  | n + 1 => (tensorPow X n).tensorProd X

variable [Field K] [Fintype J] [DecidableEq J]

/-- The least dimension of a full-party diagonal from which `X` can be obtained. -/
noncomputable def tensorRank [Nontrivial J] (X : PartyTensor K J) : ℕ :=
  sInf {r : ℕ | X.Restricts (sharedRecord univ r)}

variable [Nontrivial J]

theorem restricts_of_tensorRank (X : PartyTensor K J) :
    X.Restricts (sharedRecord univ (tensorRank X)) :=
  Nat.sInf_mem (s := {r : ℕ | X.Restricts (sharedRecord univ r)}) ⟨_, X.restricts_diagonal_card⟩

theorem tensorRank_le_iff (X : PartyTensor K J) (r : ℕ) :
    tensorRank X ≤ r ↔ X.Restricts (sharedRecord univ r) :=
  ⟨fun h => X.restricts_of_tensorRank.trans (restricts_sharedRecord_mono_dim univ_nonempty h),
    fun h => Nat.sInf_le h⟩

private theorem rank_le_cast (X : PartyTensor K J) (r : ℕ) :
    tensorRank X ≤ r ↔ TensorSemiring.mk X ≤ (r : TensorSemiring K J) :=
  tensorRank_le_iff X r

/-- A diagonal restriction is exactly a sum of simple tensors, indexed by the
diagonal entries. Zero summands allow the decomposition to be padded. -/
theorem tensorRank_le_iff_sum_simple (X : PartyTensor K J) (r : ℕ) :
    tensorRank X ≤ r ↔ ∃ v : Fin r → ∀ j, Fin (X.dim j) → K,
      ∀ a, X.coeff a = ∑ i, ∏ j, v i j (a j) := by
  classical
  let d := recordDim (univ : Finset J) r
  let e (j : J) : Fin (d j) ≃ Fin r := finCongr (by simp [d])
  have contract (L : ∀ j, Matrix (Fin (X.dim j)) (Fin (d j)) K) (a : ∀ j, Fin (X.dim j)) :
      (∑ b, (∏ j, L j (a j) (b j)) * (sharedRecord univ r).coeff b) =
      ∑ i : Fin r, ∏ j, L j (a j) (recordBasisIdx univ i j) := by
    simp only [sharedRecord_coeff_eq_sum_recordBasisIdx, mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  rw [tensorRank_le_iff]
  constructor
  · rintro ⟨L,h⟩
    exact ⟨fun i j z => L j z (recordBasisIdx univ i j), fun a => (h a).trans (contract L a)⟩
  · rintro ⟨v,h⟩
    let L (j : J) : Matrix (Fin (X.dim j)) (Fin (d j)) K := fun z b => v (e j b) j z
    refine ⟨L,fun a => ?_⟩
    have he (i : Fin r) (j : J) : e j (recordBasisIdx univ i j) = i := Fin.ext (by simp [e])
    rw [contract L a]
    simpa only [L, he] using h a

theorem tensorRank_le_prod_dim (X : PartyTensor K J) : tensorRank X ≤ ∏ j, X.dim j := by
  simpa using (tensorRank_le_iff X _).2 X.restricts_diagonal_card

theorem tensorRank_mono_of_restricts {X Y : PartyTensor K J} (h : X.Restricts Y) :
    tensorRank X ≤ tensorRank Y := (tensorRank_le_iff _ _).2 (h.trans Y.restricts_of_tensorRank)

private theorem rank_congr {X Y : PartyTensor K J} (h : TensorSemiring.mk X = TensorSemiring.mk Y) :
    tensorRank X = tensorRank Y :=
  le_antisymm
    (tensorRank_mono_of_restricts (show TensorSemiring.mk X ≤ TensorSemiring.mk Y from h.le))
    (tensorRank_mono_of_restricts (show TensorSemiring.mk Y ≤ TensorSemiring.mk X from h.ge))

theorem tensorRank_eq_zero_iff (X : PartyTensor K J) :
    tensorRank X = 0 ↔ ∀ i, X.coeff i = 0 := by
  rw [← Nat.le_zero, rank_le_cast, Nat.cast_zero]
  change X.Restricts zero ↔ _
  constructor
  · rintro ⟨L,h⟩ i
    simpa [zero] using h i
  · intro h
    exact ⟨fun _ _ _ => 0, fun i => by simp [zero,h]⟩

@[simp] theorem tensorRank_zero : tensorRank (zero : PartyTensor K J) = 0 :=
  (tensorRank_eq_zero_iff _).2 fun _ => rfl

theorem spectralPoint_le_tensorRank (X : PartyTensor K J) (F : SpectralPoint K J) :
    F X ≤ tensorRank X := (F.mono X.restricts_of_tensorRank).trans_eq (F.map_univ_diag _)

@[simp] theorem tensorRank_sharedRecord (r : ℕ) :
    tensorRank (sharedRecord (K := K) (univ : Finset J) r) = r := by
  let φ : SemiringSpectrum (TensorSemiring K J) := Classical.choice inferInstance
  let F := TensorSemiring.spectrumEquiv φ
  refine le_antisymm ((tensorRank_le_iff _ _).2 (.refl _)) ?_
  exact_mod_cast (F.map_univ_diag r).symm.le.trans (spectralPoint_le_tensorRank _ F)

@[simp] theorem tensorRank_one : tensorRank (one : PartyTensor K J) = 1 := by
  rw [← tensorRank_sharedRecord (K := K) (J := J) 1]
  exact rank_congr (by simp only [TensorSemiring.mk_sharedRecord_univ, Nat.cast_one]; rfl)

theorem tensorRank_directSum_le (X Y : PartyTensor K J) :
    tensorRank (X.directSum Y) ≤ tensorRank X + tensorRank Y := by
  apply (rank_le_cast _ _).2
  rw [Nat.cast_add]
  exact add_le_add ((rank_le_cast X _).1 le_rfl) ((rank_le_cast Y _).1 le_rfl)

theorem tensorRank_tensorProd_le (X Y : PartyTensor K J) :
    tensorRank (X.tensorProd Y) ≤ tensorRank X * tensorRank Y := by
  apply (rank_le_cast _ _).2
  rw [Nat.cast_mul]
  exact mul_le_mul' ((rank_le_cast X _).1 le_rfl) ((rank_le_cast Y _).1 le_rfl)

omit [Nontrivial J] in
@[simp] theorem mk_tensorPow (X : PartyTensor K J) (n : ℕ) :
    TensorSemiring.mk (tensorPow X n) = TensorSemiring.mk X ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => exact (congrArg (· * TensorSemiring.mk X) ih).trans (pow_succ _ _).symm

private theorem mk_ne_zero_of_coeff (X : PartyTensor K J) (h : ∃ i, X.coeff i ≠ 0) :
    TensorSemiring.mk X ≠ 0 := by
  intro he
  have hz := rank_congr (Y := zero) he
  obtain ⟨i,hi⟩ := h
  exact hi ((tensorRank_eq_zero_iff X).1 (hz.trans tensorRank_zero) i)

private theorem powerRank_pos (X : PartyTensor K J) (h : ∃ i, X.coeff i ≠ 0) (n : ℕ) :
    0 < tensorRank (X.tensorPow n) := by
  have hu := (TensorSemiring.mk_eq_zero_or_one_le X).resolve_left (mk_ne_zero_of_coeff X h)
  have hp := pow_le_pow_left' hu n
  rw [one_pow, ← mk_tensorPow] at hp
  have := tensorRank_mono_of_restricts (X := one) hp
  rw [tensorRank_one] at this
  omega

private theorem logRank_subadditive (X : PartyTensor K J) (h : ∃ i, X.coeff i ≠ 0) :
    Subadditive (fun n => Real.log (tensorRank (X.tensorPow n))) := by
  intro m n
  have he : TensorSemiring.mk (X.tensorPow (m+n)) =
      TensorSemiring.mk ((X.tensorPow m).tensorProd (X.tensorPow n)) := by
    change _ = TensorSemiring.mk (X.tensorPow m) * TensorSemiring.mk (X.tensorPow n)
    simp [pow_add]
  dsimp only
  rw [rank_congr he, ← Real.log_mul (by exact_mod_cast (powerRank_pos X h m).ne')
    (by exact_mod_cast (powerRank_pos X h n).ne')]
  apply Real.log_le_log (by exact_mod_cast (rank_congr he ▸ powerRank_pos X h (m+n)))
  exact_mod_cast tensorRank_tensorProd_le _ _

/-- The exponential of the limiting logarithmic rank per copy, with value zero
when all coefficients vanish. -/
noncomputable def asympRank (X : PartyTensor K J) : ℝ := by
  classical
  exact if h : ∃ i, X.coeff i ≠ 0 then Real.exp (logRank_subadditive X h).lim else 0

theorem tendsto_tensorRank_rpow_inv (X : PartyTensor K J) :
    Tendsto (fun n : ℕ => (tensorRank (tensorPow X n) : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (asympRank X)) := by
  classical
  unfold asympRank
  split_ifs with h
  · have hb : BddBelow (Set.range fun n : ℕ => Real.log (tensorRank (X.tensorPow n)) / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast powerRank_pos X h n)) n.cast_nonneg
    have hlim := (logRank_subadditive X h).tendsto_lim hb
    refine ((Real.continuous_exp.tendsto _).comp hlim).congr fun n => ?_
    rw [Real.rpow_def_of_pos (by exact_mod_cast powerRank_pos X h n)]
    simp [div_eq_mul_inv]
  · push Not at h
    have hz : TensorSemiring.mk X = 0 := by
      have hh := (rank_le_cast X 0).1 ((tensorRank_eq_zero_iff X).2 h).le
      exact le_antisymm (by simpa using hh) (StrassenSemiring.zero_le _)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have he : TensorSemiring.mk (X.tensorPow n) = TensorSemiring.mk zero := by
      rw [mk_tensorPow, hz, zero_pow hn]; rfl
    simp [rank_congr he,hn]

theorem asympRank_mono_of_restricts {X Y : PartyTensor K J} (h : X.Restricts Y) :
    asympRank X ≤ asympRank Y := by
  apply le_of_tendsto_of_tendsto' X.tendsto_tensorRank_rpow_inv Y.tendsto_tensorRank_rpow_inv
  intro n
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Nat.cast_le.mpr
  apply tensorRank_mono_of_restricts
  change TensorSemiring.mk (X.tensorPow n) ≤ TensorSemiring.mk (Y.tensorPow n)
  simpa using pow_le_pow_left' (show TensorSemiring.mk X ≤ TensorSemiring.mk Y from h) n

theorem asympRank_tensorProd_le (X Y : PartyTensor K J) :
    asympRank (X.tensorProd Y) ≤ asympRank X * asympRank Y := by
  apply le_of_tendsto_of_tendsto' (tendsto_tensorRank_rpow_inv _)
    (X.tendsto_tensorRank_rpow_inv.mul Y.tendsto_tensorRank_rpow_inv)
  intro n
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Nat.cast_le.mpr
  have he : TensorSemiring.mk ((X.tensorProd Y).tensorPow n) =
      TensorSemiring.mk ((X.tensorPow n).tensorProd (Y.tensorPow n)) := by
    change TensorSemiring.mk ((X.tensorProd Y).tensorPow n) =
      TensorSemiring.mk (X.tensorPow n) * TensorSemiring.mk (Y.tensorPow n)
    simp only [mk_tensorPow, ← mul_pow]
    rfl
  exact (rank_congr he).le.trans (tensorRank_tensorProd_le _ _)

@[simp] theorem asympRank_sharedRecord (r : ℕ) :
    asympRank (sharedRecord (K := K) (univ : Finset J) r) = r := by
  apply tendsto_nhds_unique (tendsto_tensorRank_rpow_inv _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  have he : TensorSemiring.mk ((sharedRecord (K := K) (univ : Finset J) r).tensorPow n) =
      TensorSemiring.mk (sharedRecord univ (r^n)) := by simp
  simp [rank_congr he, Real.pow_rpow_inv_natCast (Nat.cast_nonneg r) hn]

@[simp] theorem asympRank_zero : asympRank (zero : PartyTensor K J) = 0 := by
  classical
  simp [asympRank, zero]

@[simp] theorem asympRank_one : asympRank (one : PartyTensor K J) = 1 := by
  have he : TensorSemiring.mk (one : PartyTensor K J) = TensorSemiring.mk (sharedRecord univ 1) :=
    Nat.cast_one.symm
  have h := le_antisymm (asympRank_mono_of_restricts (X := one) (Y := sharedRecord univ 1) he.le)
    (asympRank_mono_of_restricts (X := sharedRecord univ 1) (Y := one) he.ge)
  simpa using h

theorem asympRank_nonneg (X : PartyTensor K J) : 0 ≤ asympRank X := by
  unfold asympRank
  split <;> positivity

theorem spectralPoint_tensorPow (F : SpectralPoint K J) (X : PartyTensor K J) (n : ℕ) :
    F (X.tensorPow n) = F X ^ n := by
  let φ := (TensorSemiring.spectrumEquiv.symm F).toRingHom
  change φ (TensorSemiring.mk (X.tensorPow n)) = φ (TensorSemiring.mk X) ^ n
  rw [mk_tensorPow, map_pow]

theorem spectralPoint_le_asympRank (F : SpectralPoint K J) (X : PartyTensor K J) :
    F X ≤ asympRank X := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds X.tendsto_tensorRank_rpow_inv
  filter_upwards [eventually_ne_atTop 0] with n hn
  have h := spectralPoint_le_tensorRank (X.tensorPow n) F
  rw [spectralPoint_tensorPow] at h
  simpa [Real.pow_rpow_inv_natCast (F.nonneg X) hn] using
    Real.rpow_le_rpow (pow_nonneg (F.nonneg X) n) h
      (inv_nonneg.mpr (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))

@[simp] theorem asympRank_tensorPow (X : PartyTensor K J) (k : ℕ) :
    (X.tensorPow k).asympRank = X.asympRank ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [tensorPow]
  have ht : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  apply tendsto_nhds_unique (tendsto_tensorRank_rpow_inv _)
  refine ((X.tendsto_tensorRank_rpow_inv.comp ht).pow k).congr fun n => ?_
  have he : TensorSemiring.mk ((X.tensorPow k).tensorPow n) =
      TensorSemiring.mk (X.tensorPow (k * n)) := by
    simp [pow_mul]
  dsimp only [Function.comp_apply]
  rw [rank_congr he, ← Real.rpow_mul_natCast (by positivity), Nat.cast_mul]
  congr 1
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  by_cases hn : (n : ℝ) = 0 <;> simp [hn, hk', mul_inv_rev]

private theorem asympRank_le_of_multAsympLe (X : PartyTensor K J) (m : ℕ)
    (h : MultAsympLe (TensorSemiring.mk X) (m : TensorSemiring K J)) : X.asympRank ≤ m := by
  obtain ⟨r,hr,ht,hp⟩ := h
  have hov : Tendsto (fun n : ℕ => (r n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have ht' : Tendsto (fun n : ℕ => Real.log (r n) / n) atTop (𝓝 0) := by
      convert ht.mul_const (Real.log 2) using 1
      · ext n
        unfold Real.logb
        field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (2 : ℝ) ≠ 1)]
      · simp
    have he (n : ℕ) : (r n : ℝ) ^ (1 / (n : ℝ)) = Real.exp (Real.log (r n) / n) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast hr n)]
      simp [div_eq_mul_inv]
    simpa only [he, Real.exp_zero] using ht'.rexp
  suffices X.asympRank ≤ (m:ℝ) * 1 by simpa using this
  apply le_of_tendsto_of_tendsto X.tendsto_tensorRank_rpow_inv (hov.const_mul (m:ℝ))
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hb : tensorRank (X.tensorPow n) ≤ m^n * r n := (rank_le_cast _ _).2 (by simpa using hp n)
  have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hb : (_ : ℝ) ≤ _)
    (inv_nonneg.mpr (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))
  simpa [Nat.cast_mul, Nat.cast_pow,
    Real.mul_rpow (pow_nonneg (Nat.cast_nonneg m) n) (Nat.cast_nonneg _),
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) hn] using hh

/-- Evaluation at a tensor attains its maximum on the compact spectrum. -/
theorem exists_max_spectralPoint (X : PartyTensor K J) :
    ∃ F : SpectralPoint K J, ∀ G : SpectralPoint K J, G X ≤ F X := by
  let x := TensorSemiring.mk X
  have hc := SemiringSpectrum.isCompact_range (S := TensorSemiring K J)
  obtain ⟨_, ⟨φ, rfl⟩, hm⟩ := hc.exists_isMaxOn (Set.range_nonempty _)
    (continuous_apply x).continuousOn
  exact ⟨TensorSemiring.spectrumEquiv φ, fun G =>
    hm (Set.mem_range_self (TensorSemiring.spectrumEquiv.symm G))⟩

/-- A spectral point attaining the asymptotic rank. Compare the kth power to
the integer ceiling of the kth power of the largest spectral value. -/
theorem exists_spectralPoint_eq_asympRank (X : PartyTensor K J) :
    ∃ F : SpectralPoint K J, F X = X.asympRank := by
  obtain ⟨F,hF⟩ := exists_max_spectralPoint X
  refine ⟨F, le_antisymm (spectralPoint_le_asympRank F X) ?_⟩
  by_cases hX : ∃ i, X.coeff i ≠ 0
  case neg => simpa [asympRank, hX] using F.nonneg X
  have hu := (TensorSemiring.mk_eq_zero_or_one_le X).resolve_left (mk_ne_zero_of_coeff X hX)
  have h1 : 1 ≤ F X := F.map_one.symm.le.trans (F.mono (show one.Restricts X from hu))
  by_contra! hlt
  have hpos : 0 < F X := lt_of_lt_of_le zero_lt_one h1
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div hpos).2 hlt)
  let m := ⌈F X ^ k⌉₊
  have bound : ∀ G : SpectralPoint K J, G (X.tensorPow k) ≤ G (sharedRecord univ m) := by
    intro G
    rw [spectralPoint_tensorPow, G.map_univ_diag]
    exact (pow_le_pow_left₀ (G.nonneg X) (hF G) k).trans (Nat.le_ceil _)
  have h := asympRank_le_of_multAsympLe _ m
    ((multAsympRestricts_iff_forall_spectralPoint _ _).2 bound)
  rw [asympRank_tensorPow] at h
  have hc : (m : ℝ) < F X ^ k + 1 := Nat.ceil_lt_add_one (pow_nonneg hpos.le _)
  rw [div_pow, lt_div_iff₀ (pow_pos hpos k)] at hk
  linarith [one_le_pow₀ h1 (n := k)]

/-- Strassen's maximum formula for asymptotic tensor rank. -/
theorem asympRank_eq_ciSup_spectralPoint (X : PartyTensor K J) :
    asympRank X = ⨆ F : SpectralPoint K J, F X := by
  obtain ⟨F,hF⟩ := exists_spectralPoint_eq_asympRank X
  let : Nonempty (SpectralPoint K J) := ⟨F⟩
  have hb : BddAbove (Set.range fun G : SpectralPoint K J => G X) :=
    ⟨X.asympRank, Set.forall_mem_range.mpr (fun G => spectralPoint_le_asympRank G X)⟩
  exact le_antisymm (hF ▸ le_ciSup hb F)
    (ciSup_le fun G => spectralPoint_le_asympRank G X)

theorem asympRank_directSum_le (X Y : PartyTensor K J) :
    (X.directSum Y).asympRank ≤ X.asympRank + Y.asympRank := by
  obtain ⟨F, hF⟩ := exists_spectralPoint_eq_asympRank (X.directSum Y)
  rw [← hF, F.map_directSum]
  exact add_le_add (spectralPoint_le_asympRank F X) (spectralPoint_le_asympRank F Y)

end SOA.Quantum.PartyTensor

#print axioms SOA.Quantum.PartyTensor.tendsto_tensorRank_rpow_inv
#print axioms SOA.Quantum.PartyTensor.asympRank_tensorProd_le
#print axioms SOA.Quantum.PartyTensor.asympRank_sharedRecord
#print axioms SOA.Quantum.PartyTensor.asympRank_eq_ciSup_spectralPoint
#print axioms SOA.Quantum.PartyTensor.exists_spectralPoint_eq_asympRank
