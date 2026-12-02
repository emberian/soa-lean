import SOA.Quantum.SpectralGeometry
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman

set_option autoImplicit false

/-! # Strassen's asymptotic spectrum

## Main definitions

* `StrassenSemiring` is a preordered commutative semiring bounded above by natural numbers.
* `MultAsympLe` compares powers up to subexponential overhead. `AsympLe` allows dyadic slack.
* `SemiringSpectrum` consists of monotone real characters. `TensorSemiring` identifies
  multipartite tensors related by restriction in both directions.

## Main results

* `strassen_positivstellensatz` characterizes asymptotic comparison by all characters.
  Riesz extension and Krein–Milman separate the multiplicative cone in the real Grothendieck
  algebra. Descent to rational coefficients and catalytic cancellation return to the semiring.
* `SemiringSpectrum.exists_extension` extends a character monotone for the ambient asymptotic order.
* `PartyTensor.multAsympRestricts_iff_forall_spectralPoint` characterizes tensor-power
  restriction with subexponential overhead over any field.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, Journal für die reine und angewandte
  Mathematik 384 (1988).
* T. Fritz, *A generalization of Strassen’s Positivstellensatz*, Communications in Algebra (2021).
-/

open Filter Topology Set
open scoped NNReal

namespace SOA.Quantum

/-- A compatible semiring preorder with least element zero and cofinal natural numbers. -/
class StrassenSemiring (S : Type*) extends CommSemiring S, Preorder S, IsOrderedAddMonoid S,
    IsOrderedMonoid S where
  zero_le (x : S) : 0 ≤ x
  archimedean_nat (x : S) : ∃ N : ℕ, x ≤ (N : S)

variable {S : Type*} [StrassenSemiring S]

/-- Comparison of all powers up to a subexponential natural factor. -/
def MultAsympLe (a b : S) : Prop :=
  ∃ r : ℕ → ℕ, (∀ n, 1 ≤ r n) ∧
    Tendsto (fun n => Real.logb 2 (r n) / (n : ℝ)) atTop (𝓝 0) ∧
    ∀ n : ℕ, a ^ n ≤ b ^ n * (r n : S)

/-- Asymptotic comparison with an arbitrarily small dyadic additive tolerance. -/
def AsympLe (a b : S) : Prop :=
  ∀ k : ℕ, MultAsympLe (((2 ^ k : ℕ) : S) * a) (((2 ^ k : ℕ) : S) * b + 1)

/-- A normalized monotone character of the semiring. -/
@[ext] structure SemiringSpectrum (S : Type*) [StrassenSemiring S] extends S →+* ℝ where
  mono' : Monotone toRingHom

instance : CoeFun (SemiringSpectrum S) (fun _ => S → ℝ) := ⟨fun φ => φ.toRingHom⟩

theorem SemiringSpectrum.nonneg (φ : SemiringSpectrum S) (x : S) : 0 ≤ φ x := by
  simpa only [map_zero] using φ.mono' (StrassenSemiring.zero_le x)

theorem SemiringSpectrum.isClosed_range :
    IsClosed (range fun φ : SemiringSpectrum S => (φ : S → ℝ)) := by
  have h : range (fun φ : SemiringSpectrum S => (φ : S → ℝ)) =
      {f | Monotone f} ∩ ({f | f (0 : S) = 0} ∩ ({f | f 1 = 1} ∩
      ({f | ∀ x y, f (x + y) = f x + f y} ∩ {f | ∀ x y, f (x * y) = f x * f y}))) := by
    ext f
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ.mono', φ.map_zero, φ.map_one, φ.map_add, φ.map_mul⟩
    · rintro ⟨hm, h0, h1, ha, hp⟩
      exact ⟨⟨⟨⟨⟨f, h1⟩, hp⟩, h0, ha⟩, hm⟩, rfl⟩
  rw [h]
  refine isClosed_monotone.inter ((isClosed_eq (continuous_apply _) continuous_const).inter
    ((isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_ ?_)))
  all_goals
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (continuous_apply _) (by fun_prop)

/-- Tychonoff compactness in the topology of pointwise convergence. -/
theorem SemiringSpectrum.isCompact_range :
    IsCompact (range fun φ : SemiringSpectrum S => (φ : S → ℝ)) := by
  choose N hN using (StrassenSemiring.archimedean_nat : ∀ x : S, ∃ n : ℕ, x ≤ n)
  apply (isCompact_univ_pi fun x : S => isCompact_Icc (a := (0 : ℝ)) (b := (N x : ℝ))).of_isClosed_subset
    SemiringSpectrum.isClosed_range
  rintro _ ⟨φ, rfl⟩ x _
  exact ⟨φ.nonneg x, (φ.mono' (hN x)).trans_eq (map_natCast φ.toRingHom _)⟩

theorem multAsympLe_of_le {a b : S} (h : a ≤ b) : MultAsympLe a b := by
  refine ⟨fun _ => 1, fun _ => le_rfl, ?_, fun n => ?_⟩
  · simp
  · simpa using pow_le_pow_left' h n

theorem asympLe_of_le {a b : S} (h : a ≤ b) : AsympLe a b :=
  fun _ => multAsympLe_of_le ((mul_le_mul_right h _).trans (le_add_of_nonneg_right (StrassenSemiring.zero_le 1)))

theorem MultAsympLe.apply_le {a b : S} (h : MultAsympLe a b) (φ : SemiringSpectrum S) :
    φ a ≤ φ b := by
  obtain ⟨r, hr, ht, hp⟩ := h
  have hp' (n : ℕ) : φ a ^ n ≤ φ b ^ n * r n := by
    simpa only [map_pow, map_mul, map_natCast] using φ.mono' (hp n)
  by_contra! hba
  have ha := lt_of_le_of_lt (φ.nonneg b) hba
  have hb : 0 < φ b := by
    rcases (φ.nonneg b).lt_or_eq with h | h
    · exact h
    · simpa [← h, ha.not_ge] using hp' 1
  have hlog := (Real.strictMonoOn_logb (b := 2) (by norm_num)) (show φ b ∈ Ioi 0 from hb)
    (show φ a ∈ Ioi 0 from ha) hba
  have bound : ∀ᶠ n : ℕ in atTop, Real.logb 2 (φ a) - Real.logb 2 (φ b) ≤
      Real.logb 2 (r n) / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hrpos : 0 < (r n : ℝ) := by exact_mod_cast (hr n)
    have hh := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos ha n) (hp' n)
    rw [Real.logb_mul (pow_pos hb n).ne' hrpos.ne', Real.logb_pow, Real.logb_pow] at hh
    apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).2
    linarith
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds ht bound)) (sub_pos.mpr hlog)

theorem AsympLe.apply_le {a b : S} (h : AsympLe a b) (φ : SemiringSpectrum S) : φ a ≤ φ b := by
  by_contra! hba
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (φ a - φ b)) (one_lt_two : (1 : ℝ) < 2)
  have hh := (h k).apply_le φ
  change φ.toRingHom _ ≤ φ.toRingHom _ at hh
  simp only [map_add, map_one, map_mul, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat] at hh
  have := (div_lt_iff₀ (sub_pos.mpr hba)).mp hk
  change _ < _ * (φ.toRingHom a - φ.toRingHom b) at this
  linarith

private theorem rearrangement_bound {a b c d : S} {C D : ℕ}
    (h : ∀ n : ℕ, a^n ≤ (C:S)*b^n) (g : ∀ n : ℕ, c^n ≤ (D:S)*d^n) (n : ℕ) :
    (a*d+b*c)^n ≤ ((C+D:ℕ):S)*(b*d+a*c)^n := by
  let u := a*d
  let v := b*c
  let p := b*d
  let q := a*c
  have uv : u*v = p*q := by dsimp [u,v,p,q]; ring
  have term {u v : S} {M : ℕ} (hu : ∀ n : ℕ, u^n ≤ (M:S)*p^n) (he : u*v = p*q) (i j : ℕ) :
      u^(j+i)*v^j ≤ M*(p^(j+i)*q^j) := by
    calc u^(j+i)*v^j = (u*v)^j*u^i := by rw [pow_add,mul_pow]; ring
         _ ≤ (p*q)^j*((M:S)*p^i) := by rw [he]; exact mul_le_mul_right (hu i) _
         _ = _ := by rw [mul_pow,pow_add]; ring
  have hu (n : ℕ) : u^n ≤ (C:S)*p^n := by simpa only [u,p,mul_pow,mul_assoc] using mul_le_mul_left (h n) (d^n)
  have hv (n : ℕ) : v^n ≤ (D:S)*p^n := by simpa only [v,p,mul_pow,mul_left_comm] using mul_le_mul_right (g n) (b^n)
  have bound (i j : ℕ) : u^i*v^j ≤ C*(p^i*q^j)+D*(q^i*p^j) := by
    rcases le_total j i with hji | hij
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hji
      exact (term hu uv k j).trans (le_add_of_nonneg_right (StrassenSemiring.zero_le _))
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [mul_comm (u^i),mul_comm (q^i)]
      exact (term hv ((mul_comm ..).trans uv) k i).trans (le_add_of_nonneg_left (StrassenSemiring.zero_le _))
  change (u+v)^n ≤ ((C+D:ℕ):S)*(p+q)^n
  rw [Nat.cast_add,add_mul]
  conv_rhs => rhs; rw [add_comm p q]
  rw [add_pow,add_pow,add_pow,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_left (bound i (n-i)) _).trans_eq (by ring)

/-- Multiplying two order differences costs a constant factor two on every power. -/
theorem strassen_rearrangement {x₁ y₁ x₂ y₂ : S} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (n : ℕ) :
    (x₁ * y₂ + y₁ * x₂) ^ n ≤ 2 * (y₁ * y₂ + x₁ * x₂) ^ n :=
  rearrangement_bound (C := 1) (D := 1)
    (fun k => by simpa using pow_le_pow_left' h₁ k) (fun k => by simpa using pow_le_pow_left' h₂ k) n

/-- An additive catalyst can be passed from one summand to the next. -/
private theorem copies_with_catalyst (r : S → S → Prop) (refl : ∀ x, r x x)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (add : ∀ {x y}, r x y → ∀ z, r (z+x) (z+y))
    {a b z : S} (h : r (a+z) (b+z)) (n : ℕ) : r ((n:S)*a+z) ((n:S)*b+z) := by
  induction n with
  | zero => simpa using refl z
  | succ n ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    have h₁ := add ih a
    have h₂ := add h ((n:S)*b)
    simpa only [add_assoc,add_left_comm,add_comm] using trans h₁ (by
      simpa only [add_assoc,add_left_comm,add_comm] using h₂)

/-- A bounded additive catalyst can be paid for once when comparing any number of copies. -/
theorem strassen_catalytic_cancellation {a b z : S} {M : ℕ}
    (h : a + z ≤ b + z) (hz : z ≤ (M : S)) (hb : 1 ≤ b) (k : ℕ) :
    (k : S) * a ≤ ((k + M : ℕ) : S) * b := by
  have copies := copies_with_catalyst (· ≤ ·) le_refl le_trans (fun h _ => add_le_add_right h _) h k
  have hMb : (M : S) ≤ M * b := by simpa using mul_le_mul_right hb (M : S)
  rw [Nat.cast_add, add_mul]
  exact (le_add_of_nonneg_right (StrassenSemiring.zero_le z)).trans
    (copies.trans (add_le_add_right (hz.trans hMb) _))

/-- All tensor powers can be compared using the same number of extra copies. -/
def PowerBoundedLe (a b : S) : Prop := ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, a^n ≤ (C:S)*b^n

private theorem natCast_mono {m n : ℕ} (h : m ≤ n) : (m:S) ≤ n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (StrassenSemiring.zero_le _)

namespace PowerBoundedLe

theorem of_le {a b : S} (h : a ≤ b) : PowerBoundedLe a b :=
  ⟨1,Nat.one_pos,fun n => by simpa using pow_le_pow_left' h n⟩

theorem multAsympLe {a b : S} (h : PowerBoundedLe a b) : MultAsympLe a b := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨fun _ => C,fun _ => hC,?_,fun n => (h n).trans_eq (mul_comm ..)⟩
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem trans {a b c : S} (h : PowerBoundedLe a b) (g : PowerBoundedLe b c) : PowerBoundedLe a c := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  exact ⟨C*D,Nat.mul_pos hC hD,fun n => (h n).trans ((mul_le_mul_right (g n) _).trans_eq
    (by rw [Nat.cast_mul,mul_assoc]))⟩

theorem add {a b c d : S} (h : PowerBoundedLe a b) (g : PowerBoundedLe c d) : PowerBoundedLe (a+c) (b+d) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C*D,Nat.mul_pos hC hD,fun n => ?_⟩
  rw [add_pow,add_pow,Finset.mul_sum,Nat.cast_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_mul_left (mul_le_mul' (h i) (g (n-i))) _).trans_eq (by ring)

theorem mul {a b c d : S} (h : PowerBoundedLe a b) (g : PowerBoundedLe c d) : PowerBoundedLe (a*c) (b*d) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C*D,Nat.mul_pos hC hD,fun n => ?_⟩
  rw [mul_pow,mul_pow,Nat.cast_mul]
  exact (mul_le_mul' (h n) (g n)).trans_eq (by ring)

theorem rearrange {a b c d : S} (h : PowerBoundedLe a b) (g : PowerBoundedLe c d) :
    PowerBoundedLe (a*d+b*c) (b*d+a*c) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  exact ⟨C+D,by omega,rearrangement_bound h g⟩

private theorem block {a b : S} {c k : ℕ} (hc : 0 < c) (hk : 0 < k)
    (h : (c:S)*a^k ≤ c*b^k) (hb : 1 ≤ b) : PowerBoundedLe a b := by
  obtain ⟨M,hM⟩ := StrassenSemiring.archimedean_nat a
  let N := M+1
  have hN : 1 ≤ (N:S) := by simpa only [Nat.cast_one] using (natCast_mono (S := S) (show 1 ≤ N by dsimp [N]; omega))
  have hNa : a ≤ (N:S) := hM.trans (natCast_mono (Nat.le_succ M))
  have rep (q : ℕ) : (c:S)*(a^k)^q ≤ c*(b^k)^q := by
    induction q with
    | zero => simp
    | succ q ih =>
      calc (c:S)*(a^k)^(q+1) = a^k*(c*(a^k)^q) := by rw [pow_succ]; ring
           _ ≤ a^k*(c*(b^k)^q) := mul_le_mul_right ih _
           _ = ((c:S)*a^k)*(b^k)^q := by ring
           _ ≤ ((c:S)*b^k)*(b^k)^q := mul_le_mul_left h _
           _ = _ := by rw [pow_succ]; ring
  refine ⟨c*N^k,Nat.mul_pos hc (pow_pos (Nat.succ_pos M) _),fun n => ?_⟩
  let q := n/k
  let r := n%k
  have hn : k*q+r = n := Nat.div_add_mod n k
  have hd : a^r ≤ (N:S)^k*b^r := (pow_le_pow_left' hNa _).trans
    ((pow_le_pow_right' hN (Nat.mod_lt n hk).le).trans (by simpa using mul_le_mul_right (one_le_pow_of_one_le' hb r) ((N:S)^k)))
  rw [← hn,pow_add,pow_mul,pow_add,pow_mul,Nat.cast_mul,Nat.cast_pow]
  have hr := (show (a^k)^q ≤ c*(b^k)^q from (by
    have hc' : (1:S) ≤ c := by simpa only [Nat.cast_one] using natCast_mono (S := S) hc
    exact (by simpa using mul_le_mul_left hc' ((a^k)^q) : _ ≤ _).trans (rep q)))
  exact (mul_le_mul' hr hd).trans_eq (by ring)

/-- A single spare copy absorbs the uniform power overhead and clears a common
natural-number coefficient. -/
theorem cancel_nat_of_slack {a b w : S} {c : ℕ} (hc : 0 < c) (h : PowerBoundedLe ((c:S)*a) w)
    (hw : w+1 ≤ (c:S)*b) (hb : 1 ≤ b) : PowerBoundedLe a b := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨M,hM⟩ := StrassenSemiring.archimedean_nat w
  let m := M+1
  have expand (n : ℕ) : w^(n+1) + ((n+1:ℕ):S)*w^n ≤ (w+1)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ (w^(n+1)+((n+1:ℕ):S)*w^n)*(w+1) := by
             simp only [Nat.cast_succ,pow_succ]
             rw [← show (w^n*w*w + ((n:S)+1+1)*(w^n*w)) + ((n:S)+1)*w^n =
               (w^n*w+((n:S)+1)*w^n)*(w+1) by ring]
             exact le_add_of_nonneg_right (StrassenSemiring.zero_le _)
           _ ≤ (w+1)^(n+1)*(w+1) := mul_le_mul_left ih _
           _ = _ := (pow_succ ..).symm
  have step : (2:S)*w^m ≤ (w+1)^m := by
    have hw' : w ≤ (m:S) := hM.trans (natCast_mono (Nat.le_succ M))
    rw [two_mul]
    apply le_trans _ (expand M)
    apply add_le_add_right
    rw [pow_succ,mul_comm]
    exact mul_le_mul_left hw' _
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt C (by decide : 1 < (2:ℕ))
  have hpow := pow_le_pow_left' step p
  have bound : (C:S)*w^(m*p) ≤ (w+1)^(m*p) := by
    rw [pow_mul,pow_mul]
    rw [mul_pow] at hpow
    exact (mul_le_mul_left (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (natCast_mono (S:=S) hp.le)) _).trans hpow
  have kpos : 0 < m*p := Nat.mul_pos (Nat.succ_pos _) (by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hp; omega)
  apply block (c := c^(m*p)) (k := m*p) (pow_pos hc _) kpos _ hb
  simp only [Nat.cast_pow,← mul_pow]
  exact (h _).trans (bound.trans (pow_le_pow_left' hw _))

private theorem copies {a b z : S} (h : PowerBoundedLe (a+z) (b+z)) (n : ℕ) :
    PowerBoundedLe ((n:S)*a+z) ((n:S)*b+z) :=
  copies_with_catalyst PowerBoundedLe (fun x => of_le (le_refl x)) trans
    (fun h z => (of_le (le_refl z)).add h) h n

/-- A common coefficient and an additive catalyst can both be removed in the
presence of a strict natural-number margin. -/
theorem cancel_catalyst_of_slack {a b z : S} {d : ℕ} (hd : 0 < d)
    (h : PowerBoundedLe ((d:S)*(2*a)+z) ((d:S)*(2*b+1)+z)) :
    PowerBoundedLe a (b+1) := by
  obtain ⟨M,hM⟩ := StrassenSemiring.archimedean_nat z
  let n := M+2
  let c := n*d
  have hc : 0 < c := Nat.mul_pos (by dsimp [n]; omega) hd
  have hz : z+1 ≤ (c:S) := by
    apply (add_le_add_left hM 1).trans
    rw [← Nat.cast_succ]
    apply natCast_mono
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right n hd)
  have hh := copies h n
  have aux : PowerBoundedLe (((2*c:ℕ):S)*a) ((n:S)*((d:S)*(2*b+1))+z) := by
    apply (of_le (b := (n:S)*((d:S)*(2*a))+z) _).trans hh
    have eq : ((2*c:ℕ):S)*a = (n:S)*((d:S)*(2*a)) := by simp only [c,Nat.cast_mul,Nat.cast_ofNat]; ring
    rw [eq]
    exact le_add_of_nonneg_right (StrassenSemiring.zero_le _)
  apply cancel_nat_of_slack (Nat.mul_pos (by decide) hc) aux _ (le_add_of_nonneg_left (StrassenSemiring.zero_le b))
  calc (n:S)*((d:S)*(2*b+1))+z+1 = (c:S)*(2*b+1)+(z+1) := by simp only [c,Nat.cast_mul]; ring
       _ ≤ (c:S)*(2*b+1)+c := add_le_add_right hz _
       _ = ((2*c:ℕ):S)*(b+1) := by simp only [Nat.cast_mul,Nat.cast_ofNat]; ring

end PowerBoundedLe

namespace StrassenSemiring

variable (S)

/-- Additive relations in the real algebra of the multiplicative monoid of the semiring.
The basis element indexed by zero is also killed. -/
noncomputable def additiveRelations : Ideal (MonoidAlgebra ℝ S) :=
  let ι := MonoidAlgebra.of ℝ S
  Ideal.span (insert (ι 0) {r | ∃ a b : S, r = ι (a+b) - (ι a + ι b)})

/-- Real scalar extension of the additive Grothendieck ring. -/
abbrev GrothendieckAlgebra := MonoidAlgebra ℝ S ⧸ additiveRelations S

/-- The canonical semiring homomorphism into the real Grothendieck algebra. -/
noncomputable def grothendieckMap : S →+* GrothendieckAlgebra S where
  toFun x := Ideal.Quotient.mk _ (MonoidAlgebra.of ℝ S x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_zero' := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  map_add' a b := by
    rw [← map_add]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨a,b,rfl⟩))

/-- The multiplicative cone generated by asymptotic differences and nonnegative real scalars. -/
noncomputable def P_alg : Subsemiring (GrothendieckAlgebra S) :=
  Subsemiring.closure ((algebraMap ℝ (GrothendieckAlgebra S)) '' Set.Ici 0 ∪
    {z | ∃ a b : S, AsympLe a b ∧ z = grothendieckMap S b - grothendieckMap S a})

/-- The multiplicative cone generated by primitive order differences and nonnegative real scalars. -/
noncomputable def orderPreordering : Subsemiring (GrothendieckAlgebra S) :=
  Subsemiring.closure ((algebraMap ℝ (GrothendieckAlgebra S)) '' Set.Ici 0 ∪
    {z | ∃ a b : S, a ≤ b ∧ z = grothendieckMap S b - grothendieckMap S a})

variable {S}

theorem scalar_mem_orderPreordering {c : ℝ} (hc : 0 ≤ c) : algebraMap ℝ (GrothendieckAlgebra S) c ∈ orderPreordering S :=
  Subsemiring.subset_closure (Or.inl ⟨c,hc,rfl⟩)

theorem sub_mem_orderPreordering {a b : S} (h : a ≤ b) :
    grothendieckMap S b - grothendieckMap S a ∈ orderPreordering S :=
  Subsemiring.subset_closure (Or.inr ⟨a,b,h,rfl⟩)

theorem grothendieckMap_mem_orderPreordering (x : S) : grothendieckMap S x ∈ orderPreordering S := by
  simpa using sub_mem_orderPreordering (zero_le x)

/-- Positive scalar multiplication, as required by Riesz extension. -/
noncomputable def orderCone : PointedCone ℝ (GrothendieckAlgebra S) where
  carrier := orderPreordering S
  zero_mem' := (orderPreordering S).zero_mem
  add_mem' := (orderPreordering S).add_mem
  smul_mem' := fun c x hx => by
    change (c : ℝ) • x ∈ orderPreordering S
    rw [Algebra.smul_def (c : ℝ) x]
    exact (orderPreordering S).mul_mem (scalar_mem_orderPreordering c.2) hx

end StrassenSemiring

open StrassenSemiring

/-- Extension of a spectral point by real linearity. -/
noncomputable def SemiringSpectrum.toAlgHom (φ : SemiringSpectrum S) : GrothendieckAlgebra S →ₐ[ℝ] ℝ :=
  let L := MonoidAlgebra.lift ℝ ℝ S φ.toRingHom.toMonoidHom
  Ideal.Quotient.liftₐ _ L (by
    change additiveRelations S ≤ RingHom.ker L.toRingHom
    apply Ideal.span_le.mpr
    rintro r (rfl | ⟨a,b,rfl⟩)
    · simp [L, RingHom.mem_ker]
    · simp [L, RingHom.mem_ker])

@[simp] theorem SemiringSpectrum.toAlgHom_grothendieckMap (φ : SemiringSpectrum S) (x : S) :
    φ.toAlgHom (grothendieckMap S x) = φ x :=
  MonoidAlgebra.lift_of _ _

theorem SemiringSpectrum.nonneg_on_orderPreordering (φ : SemiringSpectrum S) {x : GrothendieckAlgebra S}
    (hx : x ∈ orderPreordering S) : 0 ≤ φ.toAlgHom x := by
  induction hx using Subsemiring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨c,hc,rfl⟩ | ⟨a,b,hab,rfl⟩
    · simpa using hc
    · simpa using φ.mono' hab
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => simpa using add_nonneg hx hy
  | mul x y _ _ hx hy => simpa using mul_nonneg hx hy

theorem StrassenSemiring.orderPreordering_le_P_alg : orderPreordering S ≤ P_alg S := by
  apply Subsemiring.closure_le.mpr
  rintro _ (h | ⟨a,b,hab,rfl⟩)
  · exact Subsemiring.subset_closure (Or.inl h)
  · exact Subsemiring.subset_closure (Or.inr ⟨a,b,asympLe_of_le hab,rfl⟩)

theorem SemiringSpectrum.nonneg_on_P_alg (φ : SemiringSpectrum S) {x : GrothendieckAlgebra S}
    (hx : x ∈ P_alg S) : 0 ≤ φ.toAlgHom x := by
  induction hx using Subsemiring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨c,hc,rfl⟩ | ⟨a,b,hab,rfl⟩
    · simpa using hc
    · simpa using hab.apply_le φ
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => simpa using add_nonneg hx hy
  | mul x y _ _ hx hy => simpa using mul_nonneg hx hy

namespace StrassenSemiring

/-- Normalized positive real linear functionals in the topology of pointwise convergence. -/
def states (S : Type*) [StrassenSemiring S] : Set (GrothendieckAlgebra S → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x+y) = f x + f y) ∧ (∀ c : ℝ, ∀ x, f (c • x) = c * f x) ∧
    ∀ x ∈ orderPreordering S, 0 ≤ f x}

private def stateLinear {f : GrothendieckAlgebra S → ℝ} (hf : f ∈ states S) :
    GrothendieckAlgebra S →ₗ[ℝ] ℝ where
  toFun := f
  map_add' := hf.2.1
  map_smul' := hf.2.2.1

private theorem mem_states_of_linear (L : GrothendieckAlgebra S →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hP : ∀ x ∈ orderPreordering S, 0 ≤ L x) : (⇑L) ∈ states S :=
  ⟨h1,L.map_add,L.map_smul,hP⟩

theorem isClosed_states : IsClosed (states S) := by
  change IsClosed ({f : GrothendieckAlgebra S → ℝ | f (1 : GrothendieckAlgebra S) = (1 : ℝ)} ∩
    ({f | ∀ x y, f (x+y) = f x + f y} ∩
    ({f | ∀ (c : ℝ) x, f (c • x) = c * f x} ∩ {f | ∀ x ∈ orderPreordering S, 0 ≤ f x})))
  refine (isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    first | exact isClosed_eq (continuous_apply _) (by fun_prop)
          | exact isClosed_le continuous_const (continuous_apply _)

private theorem state_nat (L : GrothendieckAlgebra S →ₗ[ℝ] ℝ) (h1 : L 1 = 1) (N : ℕ) :
    L (N : GrothendieckAlgebra S) = N := by
  induction N with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, map_add, ih, h1]

theorem isCompact_states : IsCompact (states S) := by
  let E := GrothendieckAlgebra S
  have bound (x : E) : ∃ M : ℝ, ∀ f ∈ states S, |f x| ≤ M := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (additiveRelations S) x
    induction x using MonoidAlgebra.induction_on with
    | of x =>
      obtain ⟨N,hN⟩ := archimedean_nat x
      refine ⟨N, fun f hf => ?_⟩
      let L := stateLinear hf
      have hp := hf.2.2.2 _ (grothendieckMap_mem_orderPreordering x)
      have h := hf.2.2.2 _ (sub_mem_orderPreordering hN)
      change 0 ≤ L _ at h
      rw [map_sub, map_natCast, state_nat L hf.1] at h
      change |L (grothendieckMap S x)| ≤ _
      change 0 ≤ L (grothendieckMap S x) at hp
      rw [abs_of_nonneg hp]
      linarith
    | add x y hx hy =>
      obtain ⟨M,hM⟩ := hx
      obtain ⟨N,hN⟩ := hy
      exact ⟨M+N,fun f hf => by rw [map_add, hf.2.1]; exact (abs_add_le ..).trans (add_le_add (hM f hf) (hN f hf))⟩
    | smul c x hx =>
      obtain ⟨M,hM⟩ := hx
      exact ⟨|c| * M,fun f hf => by rw [map_smul, hf.2.2.1, abs_mul]; exact mul_le_mul_of_nonneg_left (hM f hf) (abs_nonneg c)⟩
  choose M hM using bound
  apply (isCompact_univ_pi fun x : E => isCompact_Icc (a := -(M x)) (b := M x)).of_isClosed_subset isClosed_states
  exact fun f hf x _ => abs_le.mp (hM x f hf)

theorem convex_states : Convex ℝ (states S) := by
  intro f hf g hg c d hc hd hcd
  refine mem_states_of_linear (c • stateLinear hf + d • stateLinear hg) ?_ ?_
  · change c * f 1 + d * g 1 = 1
    simpa [hf.1,hg.1] using hcd
  · intro x hx
    exact add_nonneg (mul_nonneg hc (hf.2.2.2 x hx)) (mul_nonneg hd (hg.2.2.2 x hx))

/-- Extreme states are multiplicative on the semiring generators. The perturbation by the
centered multiplication operator stays positive in both directions because the cone is
closed under products. -/
theorem extreme_state_mul {f : GrothendieckAlgebra S → ℝ} (hf : f ∈ (states S).extremePoints ℝ)
    (a : S) (y : GrothendieckAlgebra S) : f (grothendieckMap S a * y) = f (grothendieckMap S a) * f y := by
  let L := stateLinear hf.1
  let z := grothendieckMap S a
  obtain ⟨n,hn⟩ := archimedean_nat a
  let N := (n : ℝ)
  have hN : 0 < N + 1 := by dsimp [N]; positivity
  have hz : z ∈ orderPreordering S := grothendieckMap_mem_orderPreordering a
  have hcomp : (n : GrothendieckAlgebra S) - z ∈ orderPreordering S := by
    simpa [z] using sub_mem_orderPreordering hn
  have positive (x) (hx : x ∈ orderPreordering S) : 0 ≤ L x := hf.1.2.2.2 x hx
  have bound (x) (hx : x ∈ orderPreordering S) : L (z * x) ≤ N * L x := by
    have hh := positive _ ((orderPreordering S).mul_mem hcomp hx)
    rw [sub_mul, map_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hh
    exact sub_nonneg.mp hh
  have hz' : L z ≤ N := by simpa [show L 1 = 1 from hf.1.1] using bound 1 (orderPreordering S).one_mem
  let D := (N+1)⁻¹ • (L.comp (LinearMap.mulLeft ℝ z) - L z • L)
  have evalD (x) : D x = (L (z*x) - L z * L x) / (N+1) := by simp [D, div_eq_inv_mul]
  have oneD : D 1 = 0 := by simp [evalD, show L 1 = 1 from hf.1.1]
  have small (x) (hx : x ∈ orderPreordering S) : |D x| ≤ L x := by
    rw [evalD, abs_le]
    constructor
    · apply (le_div_iff₀ hN).mpr
      nlinarith [mul_le_mul_of_nonneg_right hz' (positive x hx), positive _ ((orderPreordering S).mul_mem hz hx), positive x hx]
    · apply (div_le_iff₀ hN).mpr
      nlinarith [bound x hx, mul_nonneg (positive _ hz) (positive _ hx), positive x hx]
  have plus : (f + ⇑D) ∈ states S := by
    apply mem_states_of_linear (L + D)
    · simp [oneD, show L 1 = 1 from hf.1.1]
    · intro x hx
      change 0 ≤ L x + D x
      linarith [(abs_le.mp (small x hx)).1]
  have minus : (f - ⇑D) ∈ states S := by
    apply mem_states_of_linear (L - D)
    · simp [oneD, show L 1 = 1 from hf.1.1]
    · intro x hx
      exact sub_nonneg.mpr (abs_le.mp (small x hx)).2
  have eq := (mem_extremePoints_iff_left.mp hf).2 _ minus _ plus (mem_openSegment_sub_add f (⇑D))
  have e := congrFun eq y
  change f y - D y = f y at e
  have d0 : D y = 0 := by linarith
  rw [evalD, div_eq_zero_iff] at d0
  exact sub_eq_zero.mp (d0.resolve_right hN.ne')

/-- The character furnished by an extreme normalized state. -/
noncomputable def spectrumOfExtremeState {f : GrothendieckAlgebra S → ℝ}
    (hf : f ∈ (states S).extremePoints ℝ) : SemiringSpectrum S where
  toFun x := f (grothendieckMap S x)
  map_zero' := by rw [map_zero]; exact (stateLinear hf.1).map_zero
  map_one' := by rw [map_one]; exact hf.1.1
  map_add' x y := by rw [map_add, hf.1.2.1]
  map_mul' x y := by rw [map_mul, extreme_state_mul hf]
  mono' := by
    intro x y h
    have hh := hf.1.2.2.2 _ (sub_mem_orderPreordering h)
    change 0 ≤ (stateLinear hf.1) _ at hh
    exact sub_nonneg.mp ((stateLinear hf.1).map_sub _ _ ▸ hh)

/-- Krein–Milman promotes a strict inequality witnessed by a positive state to one
witnessed by a monotone semiring homomorphism. -/
theorem exists_spectrum_of_state_lt {a b : S} {f : GrothendieckAlgebra S → ℝ} (hf : f ∈ states S)
    (hlt : f (grothendieckMap S a) < f (grothendieckMap S b)) :
    ∃ φ : SemiringSpectrum S, φ a < φ b := by
  classical
  by_contra! h
  let C := {g : GrothendieckAlgebra S → ℝ | g (grothendieckMap S b) ≤ g (grothendieckMap S a)}
  have hc : IsClosed C := isClosed_le (continuous_apply _) (continuous_apply _)
  have hv : Convex ℝ C := by
    intro x hx y hy c d hc hd _
    exact add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
  have he : (states S).extremePoints ℝ ⊆ C := fun g hg => h (spectrumOfExtremeState hg)
  have full := closure_minimal (convexHull_min he hv) hc
  rw [closure_convexHull_extremePoints isCompact_states convex_states] at full
  exact hlt.not_ge (full hf)

/-- The unit bounds every element of the real algebra on both sides in the cone order. -/
theorem orderUnit_bounds (x : GrothendieckAlgebra S) :
    ∃ C : ℝ, C • (1 : GrothendieckAlgebra S) + x ∈ orderPreordering S ∧ C • (1 : GrothendieckAlgebra S) - x ∈ orderPreordering S := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (additiveRelations S) x
  induction y using MonoidAlgebra.induction_on with
  | of a =>
    obtain ⟨n,hn⟩ := archimedean_nat a
    have hc (k : ℕ) : (k : ℝ) • (1 : GrothendieckAlgebra S) = (k : GrothendieckAlgebra S) := by
      induction k with
      | zero => simp
      | succ k ih => simp only [Nat.cast_succ,add_smul,ih,one_smul]
    refine ⟨n,?_,?_⟩
    · rw [hc]
      exact (orderPreordering S).add_mem (natCast_mem (orderPreordering S) n) (grothendieckMap_mem_orderPreordering a)
    · rw [hc]
      change (n : GrothendieckAlgebra S) - grothendieckMap S a ∈ orderPreordering S
      simpa only [map_natCast] using sub_mem_orderPreordering hn
  | add x y hx hy =>
    obtain ⟨M,hp,hm⟩ := hx
    obtain ⟨N,kp,km⟩ := hy
    refine ⟨M+N,?_,?_⟩ <;> rw [add_smul, map_add]
    · convert (orderPreordering S).add_mem hp kp using 1; abel
    · convert (orderPreordering S).add_mem hm km using 1; abel
  | smul c y hy =>
    obtain ⟨M,hp,hm⟩ := hy
    rw [map_smul]
    by_cases hc : 0 ≤ c
    · refine ⟨c*M,?_,?_⟩
      · rw [mul_smul, ← smul_add]; exact (orderCone (S := S)).smul_mem hc hp
      · rw [mul_smul, ← smul_sub]; exact (orderCone (S := S)).smul_mem hc hm
    · have hn : 0 ≤ -c := by linarith
      refine ⟨(-c)*M,?_,?_⟩
      · have hh := (orderCone (S := S)).smul_mem hn hm
        change (-c) • (_ - _) ∈ orderPreordering S at hh
        simpa only [mul_smul,smul_sub,neg_smul,sub_neg_eq_add] using hh
      · have hh := (orderCone (S := S)).smul_mem hn hp
        change (-c) • (_ + _) ∈ orderPreordering S at hh
        simpa only [mul_smul,smul_add,neg_smul,sub_eq_add_neg] using hh

/-- Adjoin the direction `-w` to the cone before extending the functional on the unit line. -/
private noncomputable def coneWithNegative (w : GrothendieckAlgebra S) : PointedCone ℝ (GrothendieckAlgebra S) where
  carrier := {x | ∃ t : ℝ, 0 ≤ t ∧ x + t • w ∈ orderPreordering S}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro x y ⟨r,hr,hx⟩ ⟨s,hs,hy⟩
    exact ⟨r+s,add_nonneg hr hs,by rw [add_smul, add_add_add_comm]; exact (orderPreordering S).add_mem hx hy⟩
  smul_mem' := by
    rintro c x ⟨r,hr,hx⟩
    refine ⟨(c : ℝ)*r,mul_nonneg c.2 hr,?_⟩
    change (c : ℝ) • x + _ ∈ orderPreordering S
    rw [mul_smul, ← smul_add]
    exact (orderCone (S := S)).smul_mem c.2 hx

/-- Algebraic Riesz separation. On the boundary the separating state may vanish at `w`. -/
theorem exists_state_nonpos_of_notMem {w : GrothendieckAlgebra S}
    (hw : w ∉ orderPreordering S) : ∃ f ∈ states S, f w ≤ 0 := by
  classical
  let E := GrothendieckAlgebra S
  have minus : -(1:E) ∉ orderPreordering S := by
    intro hn
    obtain ⟨r,hr,_⟩ := orderUnit_bounds w
    have neg (s : ℝ) : -s • (1:E) ∈ orderPreordering S := by
      rcases le_total s 0 with hs | hs
      · exact (orderCone (S:=S)).smul_mem (neg_nonneg.mpr hs) (orderPreordering S).one_mem
      · change -s • (1:E) ∈ orderCone
        simpa only [smul_neg,neg_smul] using (orderCone (S:=S)).smul_mem hs hn
    exact hw (by simpa only [neg_smul,neg_add_cancel_left] using (orderPreordering S).add_mem (neg r) hr)
  have one_ne : (1:E) ≠ 0 := fun h => minus (by rw [h,neg_zero]; exact (orderPreordering S).zero_mem)
  let D := Submodule.span ℝ ({(1 : E)} : Set E)
  let p : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton 1 1 one_ne
  have p1 : p ⟨1,Submodule.mem_span_singleton_self _⟩ = 1 := LinearPMap.mkSpanSingleton_apply ℝ ℝ one_ne 1
  let C := coneWithNegative w
  have hpos (u : p.domain) (hu : (u : E) ∈ C) : 0 ≤ p u := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show u.1 ∈ D from u.2)
    have val : p u = c := by
      have eu : u = c • (⟨1,Submodule.mem_span_singleton_self _⟩ : p.domain) := Subtype.ext hc.symm
      rw [eu,p.map_smul,p1]; simp
    rw [val]
    by_contra! hneg
    obtain ⟨r,hr,hm⟩ := hu
    rw [← hc] at hm
    rcases hr.eq_or_lt with h | h
    · subst r
      have hmem : c • (1:E) ∈ orderPreordering S := by simpa using hm
      have hh := (orderCone (S:=S)).smul_mem (inv_nonneg.mpr (neg_pos.mpr hneg).le) hmem
      change (-c)⁻¹ • (c • (1:E)) ∈ orderPreordering S at hh
      exact minus (by simpa [smul_smul,hneg.ne] using hh)
    · have hp : (-c) • (1 : E) ∈ orderPreordering S := (orderCone (S := S)).smul_mem (by linarith : 0 ≤ -c) (orderPreordering S).one_mem
      have hs := (orderPreordering S).add_mem hm hp
      rw [neg_smul] at hs
      have hrw : r • w ∈ orderPreordering S := by convert hs using 1; abel
      have hh := (orderCone (S := S)).smul_mem (inv_nonneg.mpr hr) hrw
      change r⁻¹ • (r • w) ∈ orderPreordering S at hh
      exact hw (by simpa [smul_smul,h.ne'] using hh)
  have dense (y : E) : ∃ u : p.domain, (u : E) + y ∈ C := by
    obtain ⟨r,hr,_⟩ := orderUnit_bounds y
    exact ⟨⟨_, Submodule.mem_span_singleton.mpr ⟨r,rfl⟩⟩,0,le_rfl,by simpa using hr⟩
  obtain ⟨L,hL,hn⟩ := riesz_extension C p hpos dense
  have h1 := hL (⟨1,Submodule.mem_span_singleton_self _⟩ : p.domain)
  refine ⟨L,mem_states_of_linear L (h1.trans p1) (fun x hx => hn _ ⟨0,le_rfl,by simpa using hx⟩),?_⟩
  have hh := hn (-w) ⟨1,zero_le_one,by simp⟩
  simpa using hh

/-- Spectral inequalities detect the Archimedean closure of the multiplicative cone. -/
theorem spectral_le_iff_forall_pos_mem_orderPreordering (a b : S) :
    (∀ φ : SemiringSpectrum S, φ a ≤ φ b) ↔ ∀ ε : ℝ, 0 < ε →
      grothendieckMap S b - grothendieckMap S a + ε • (1 : GrothendieckAlgebra S) ∈ orderPreordering S := by
  constructor
  · intro h ε he
    by_contra hn
    obtain ⟨f,hf,hbad⟩ := exists_state_nonpos_of_notMem hn
    let L := stateLinear hf
    change L _ ≤ 0 at hbad
    rw [map_add, map_sub, map_smul, smul_eq_mul, show L 1 = 1 from hf.1, mul_one] at hbad
    obtain ⟨φ,hφ⟩ := exists_spectrum_of_state_lt hf (a := b) (b := a)
      (show L _ < L _ by linarith)
    exact hφ.not_ge (h φ)
  · intro h φ
    by_contra! hφ
    let ε := (φ a - φ b) / 2
    have he : 0 < ε := half_pos (sub_pos.mpr hφ)
    have hh := φ.nonneg_on_orderPreordering (h ε he)
    simp only [map_add, map_sub, map_smul, map_one, smul_eq_mul, mul_one, SemiringSpectrum.toAlgHom_grothendieckMap] at hh
    dsimp only [ε] at hh
    linarith

/-- The preordering using all asymptotic differences has the same Archimedean
closure on semiring differences as the one generated by primitive comparisons. -/
theorem spectral_le_iff_forall_pos_mem_P_alg (a b : S) :
    (∀ φ : SemiringSpectrum S, φ a ≤ φ b) ↔ ∀ ε : ℝ, 0 < ε →
      grothendieckMap S b - grothendieckMap S a + ε • (1 : GrothendieckAlgebra S) ∈ P_alg S := by
  constructor
  · exact fun h ε he => orderPreordering_le_P_alg ((spectral_le_iff_forall_pos_mem_orderPreordering a b).mp h ε he)
  · intro h φ
    by_contra! hn
    let d := (φ a - φ b)/2
    have hd : 0 < d := half_pos (sub_pos.mpr hn)
    have hh := φ.nonneg_on_P_alg (h d hd)
    simp only [map_add,map_sub,map_smul,map_one,smul_eq_mul,mul_one,SemiringSpectrum.toAlgHom_grothendieckMap] at hh
    dsimp only [d] at hh
    linarith

/-- Extreme states agree on the entire real algebra with the algebra homomorphism
induced by their restriction to the original semiring. -/
theorem extreme_state_eq_algHom {f : GrothendieckAlgebra S → ℝ} (hf : f ∈ (states S).extremePoints ℝ)
    (x : GrothendieckAlgebra S) : f x = (spectrumOfExtremeState hf).toAlgHom x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ (additiveRelations S) x
  induction y using MonoidAlgebra.induction_on with
  | of a => exact ((spectrumOfExtremeState hf).toAlgHom_grothendieckMap a).symm
  | add a b ha hb => simp only [map_add,hf.1.2.1,ha,hb]
  | smul c a ha => simp only [map_smul,hf.1.2.2.1,ha,smul_eq_mul]

/-- Squares have nonnegative expectation under every state by the Krein–Milman theorem. -/
theorem state_square_nonneg {f : GrothendieckAlgebra S → ℝ} (hf : f ∈ states S)
    (x : GrothendieckAlgebra S) : 0 ≤ f (x^2) := by
  let C := {g : GrothendieckAlgebra S → ℝ | 0 ≤ g (x^2)}
  have hc : IsClosed C := isClosed_le continuous_const (continuous_apply _)
  have hv : Convex ℝ C := fun _ hu _ hv c d hcp hdp _ => add_nonneg (mul_nonneg hcp hu) (mul_nonneg hdp hv)
  have he : (states S).extremePoints ℝ ⊆ C := fun g hg => by
    change 0 ≤ g (x^2)
    rw [extreme_state_eq_algHom hg,map_pow]
    exact sq_nonneg _
  have full := closure_minimal (convexHull_min he hv) hc
  rw [closure_convexHull_extremePoints isCompact_states convex_states] at full
  exact full hf

/-- The variance inequality for a normalized state, including states on the boundary. -/
theorem state_sq_le {f : GrothendieckAlgebra S → ℝ} (hf : f ∈ states S) (x : GrothendieckAlgebra S) :
    (f x)^2 ≤ f (x^2) := by
  let L := stateLinear hf
  let c := f x
  have heq : (x - c • 1)^2 = x^2 - (2*c) • x + (c*c) • 1 := by
    rw [Algebra.smul_def c (1 : GrothendieckAlgebra S),
      Algebra.smul_def (2*c) x, Algebra.smul_def (c*c) (1 : GrothendieckAlgebra S)]
    simp only [map_mul,map_ofNat,mul_one]
    ring
  have hh := state_square_nonneg hf (x - c • 1)
  rw [heq] at hh
  change 0 ≤ L _ at hh
  rw [map_add,map_sub,map_smul,map_smul,show L 1 = 1 from hf.1] at hh
  change 0 ≤ L (x^2) - (2 * L x) * L x + (L x * L x) * 1 at hh
  change (L x)^2 ≤ L (x^2)
  linarith

private noncomputable def evalNat : MonoidAlgebra ℕ S →+* S :=
  (MonoidAlgebra.lift ℕ S S (MonoidHom.id S)).toRingHom

private noncomputable def realCoeffs : MonoidAlgebra ℕ S →+* MonoidAlgebra ℝ S :=
  MonoidAlgebra.mapRingHom S (Nat.castRingHom ℝ)

private theorem evalNat_of (a : S) : evalNat (MonoidAlgebra.of ℕ S a) = a :=
  MonoidAlgebra.lift_of (MonoidHom.id S) a

private theorem realCoeffs_of (a : S) : realCoeffs (MonoidAlgebra.of ℕ S a) = MonoidAlgebra.of ℝ S a := by
  change MonoidAlgebra.map (Nat.castAddMonoidHom ℝ) (MonoidAlgebra.single a 1) = MonoidAlgebra.single a 1
  rw [MonoidAlgebra.map_single]
  rfl

private def integerDifferences (S : Type*) [StrassenSemiring S] : Set (MonoidAlgebra ℝ S) :=
  {z | ∃ p q : MonoidAlgebra ℕ S, PowerBoundedLe (evalNat p) (evalNat q) ∧ z = realCoeffs q - realCoeffs p}

/-- Nonnegative real linear combinations of integral comparisons, before imposing
the additive relations of the semiring. -/
private noncomputable def freeCone (S : Type*) [StrassenSemiring S] : Submodule ℝ≥0 (MonoidAlgebra ℝ S) :=
  Submodule.span ℝ≥0 (integerDifferences S)

private theorem diff_mem {p q : MonoidAlgebra ℕ S} (h : PowerBoundedLe (evalNat p) (evalNat q)) :
    realCoeffs q - realCoeffs p ∈ freeCone S := Submodule.subset_span ⟨p,q,h,rfl⟩

private theorem freeCone_smul (c : ℝ) (hc : 0 ≤ c) {v : MonoidAlgebra ℝ S} (hv : v ∈ freeCone S) :
    c • v ∈ freeCone S := (freeCone S).smul_mem (⟨c,hc⟩ : ℝ≥0) hv

private theorem of_mem_freeCone (a : S) : MonoidAlgebra.of ℝ S a ∈ freeCone S := by
  have h : evalNat (0 : MonoidAlgebra ℕ S) ≤ evalNat (MonoidAlgebra.of ℕ S a) := by
    rw [map_zero,evalNat_of]; exact zero_le _
  simpa only [realCoeffs_of,map_zero,sub_zero] using diff_mem (.of_le h)

private theorem freeCone_mul {x y : MonoidAlgebra ℝ S} (hx : x ∈ freeCone S) (hy : y ∈ freeCone S) :
    x*y ∈ freeCone S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,q,h,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,v,g,rfl⟩ := hy
      have hh : PowerBoundedLe (evalNat (p*v+q*u)) (evalNat (q*v+p*u)) := by
        simpa only [map_add,map_mul] using h.rearrange g
      convert diff_mem hh using 1
      simp only [map_add,map_mul]
      ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact (freeCone S).add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact (freeCone S).smul_mem c hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact (freeCone S).add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact (freeCone S).smul_mem c hx

private theorem ideal_mem_freeCone {z : MonoidAlgebra ℝ S} (hz : z ∈ additiveRelations S) : z ∈ freeCone S := by
  let I : Ideal (MonoidAlgebra ℝ S) :=
    { carrier := {z | z ∈ freeCone S ∧ -z ∈ freeCone S}
      zero_mem' := by simp
      add_mem' := fun hx hy => ⟨(freeCone S).add_mem hx.1 hy.1,by rw [neg_add]; exact (freeCone S).add_mem hx.2 hy.2⟩
      smul_mem' := by
        intro w z hz
        change w*z ∈ freeCone S ∧ -(w*z) ∈ freeCone S
        induction w using MonoidAlgebra.induction_on with
        | of a => exact ⟨freeCone_mul (of_mem_freeCone a) hz.1,by rw [← mul_neg]; exact freeCone_mul (of_mem_freeCone a) hz.2⟩
        | add a b ha hb => rw [add_mul,neg_add]; exact ⟨(freeCone S).add_mem ha.1 hb.1,(freeCone S).add_mem ha.2 hb.2⟩
        | smul c a ha =>
          rw [smul_mul_assoc]
          by_cases hc : 0 ≤ c
          · exact ⟨freeCone_smul c hc ha.1,by rw [← smul_neg]; exact freeCone_smul c hc ha.2⟩
          · have hn : 0 ≤ -c := by linarith
            exact ⟨by simpa only [smul_neg,neg_smul,neg_neg] using freeCone_smul (-c) hn ha.2,
              by simpa only [neg_smul] using freeCone_smul (-c) hn ha.1⟩ }
  suffices hh : additiveRelations S ≤ I from (hh hz).1
  apply Ideal.span_le.mpr
  rintro v (rfl | ⟨a,b,rfl⟩)
  · have eq : evalNat (MonoidAlgebra.of ℕ S (0:S)) = evalNat 0 := by rw [evalNat_of,map_zero]
    exact ⟨of_mem_freeCone (0:S),by simpa only [map_zero,realCoeffs_of,zero_sub] using diff_mem (.of_le eq.le)⟩
  · let u := MonoidAlgebra.of ℕ S
    have eq : evalNat (u (a+b)) = evalNat (u a+u b) := by simp only [u,evalNat_of,map_add]
    exact ⟨by simpa only [u,realCoeffs_of,map_add] using diff_mem (.of_le eq.ge),
      by simpa only [u,realCoeffs_of,map_add,neg_sub] using diff_mem (.of_le eq.le)⟩

private theorem lift_mem_freeCone {w : MonoidAlgebra ℝ S} (hw : Ideal.Quotient.mk (additiveRelations S) w ∈ orderPreordering S) :
    w ∈ freeCone S := by
  let Q := Ideal.Quotient.mk (additiveRelations S)
  have h : ∀ z ∈ orderPreordering S, ∃ v ∈ freeCone S, Q v = z := by
    intro z hz
    induction hz using Subsemiring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨c,hc,rfl⟩ | ⟨a,b,hab,rfl⟩
      · refine ⟨c • MonoidAlgebra.of ℝ S 1,freeCone_smul _ hc (of_mem_freeCone (1:S)),?_⟩
        change (Ideal.Quotient.mkₐ ℝ _) _ = _
        simp only [map_one,map_smul,Algebra.smul_def c (1 : GrothendieckAlgebra S),mul_one]
      · have hh : evalNat (MonoidAlgebra.of ℕ S a) ≤ evalNat (MonoidAlgebra.of ℕ S b) := by simpa only [evalNat_of] using hab
        exact ⟨_,by simpa only [realCoeffs_of] using diff_mem (.of_le hh),map_sub Q _ _⟩
    | zero => exact ⟨0,(freeCone S).zero_mem,map_zero Q⟩
    | one => exact ⟨1,of_mem_freeCone (1:S),map_one Q⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨_,(freeCone S).add_mem hu hv,map_add Q _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨_,freeCone_mul hu hv,map_mul Q _ _⟩
  obtain ⟨v,hv,he⟩ := h (Q w) hw
  have hdiff := ideal_mem_freeCone (Ideal.Quotient.eq.mp he.symm)
  simpa only [sub_add_cancel] using (freeCone S).add_mem hdiff hv

/-- Rational linear functionals can preserve all signs in any prescribed finite
collection of positive real coefficients. Rational basis coordinates are dense
in the product topology on the values of a Hamel basis. -/
private theorem exists_rat_linear_pos (C : Finset ℝ) (hC : ∀ x ∈ C, 0 < x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ C, 0 < f x := by
  classical
  let I := Module.Free.ChooseBasisIndex ℚ ℝ
  let e := Module.Free.chooseBasis ℚ ℝ
  let L (w : I → ℝ) (x : ℝ) := (e.repr x).sum fun i c => (c:ℝ)*w i
  have cont (x : ℝ) : Continuous (fun w => L w x) := by
    dsimp only [L,Finsupp.sum]
    fun_prop
  let U := ⋂ x ∈ C, {w : I → ℝ | 0 < L w x}
  have ho : IsOpen U := isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (cont x)
  have eL (x : ℝ) : L e x = x := by
    simpa only [L,Finsupp.linearCombination_apply,Rat.smul_def,smul_eq_mul] using e.linearCombination_repr x
  have hn : U.Nonempty := ⟨e,by simpa only [U,mem_iInter,mem_ofPred_eq,eL] using hC⟩
  have dense : DenseRange (Pi.map fun _ : I => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.isDenseEmbedding_coe_real.dense
  obtain ⟨w,hw⟩ := dense.exists_mem_open ho hn
  refine ⟨e.constr ℚ w,fun x hx => ?_⟩
  have hh := (mem_iInter₂.mp hw x hx)
  change 0 < (e.repr x).sum (fun i c => (c:ℝ)*(w i:ℝ)) at hh
  rw [Module.Basis.constr_apply]
  exact_mod_cast hh

private theorem clear_nonnegative_denominators (C : Finset ℚ) (hC : ∀ q ∈ C, 0 ≤ q) :
    ∃ d : ℕ, 0 < d ∧ ∀ q ∈ C, ∃ n : ℕ, (d:ℚ)*q = n := by
  classical
  let d := ∏ q ∈ C, q.den
  refine ⟨d,Finset.prod_pos (fun q _ => q.den_pos),fun q hq => ?_⟩
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun q : ℚ => q.den) hq
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (hC q hq)
  refine ⟨q.num.toNat*k,?_⟩
  change ((∏ q ∈ C, q.den : ℕ):ℚ)*q = _
  rw [hk,Nat.cast_mul,Nat.cast_mul,show (q.num.toNat:ℚ) = (q.num:ℚ) by exact_mod_cast Int.toNat_of_nonneg hn]
  calc (q.den:ℚ)*k*q = (q*q.den)*k := by ring
       _ = _ := by rw [Rat.mul_den_eq_num]

private theorem rational_weights {n : ℕ} (c : Fin n → ℝ≥0) :
    ∃ (L : ℝ →ₗ[ℚ] ℚ) (D : ℕ) (N : Fin n → ℕ), 0 < D ∧ L 1 = D ∧ ∀ i, L (c i) = N i := by
  classical
  let F := insert 1 ((Finset.univ.image (fun i => (c i:ℝ))).filter (fun x => 0 < x))
  obtain ⟨f,hf⟩ := exists_rat_linear_pos F (by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
    · exact zero_lt_one
    · exact (Finset.mem_filter.mp h).2)
  have h1 := hf 1 (Finset.mem_insert_self ..)
  have hc (i : Fin n) : 0 ≤ f (c i) := by
    rcases (c i).coe_nonneg.eq_or_lt with h | h
    · rw [← h,map_zero]
    · exact (hf _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),h⟩))).le
  let Q := insert (f 1) (Finset.univ.image fun i => f (c i))
  obtain ⟨d,hd,hn⟩ := clear_nonnegative_denominators Q (by
    intro q hq; rcases Finset.mem_insert.mp hq with rfl | h
    · exact h1.le
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact hc i)
  obtain ⟨D,hD⟩ := hn _ (Finset.mem_insert_self ..)
  choose N hN using fun i => hn _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hp : (0:ℚ) < D := hD ▸ mul_pos (by exact_mod_cast hd) h1
  exact ⟨(d:ℚ) • f,D,N,by exact_mod_cast hp,hD,hN⟩

private theorem freeCone_descent {a b : MonoidAlgebra ℕ S} (h : realCoeffs b-realCoeffs a ∈ freeCone S) :
    ∃ (D : ℕ) (z : S), 0 < D ∧ PowerBoundedLe ((D:S)*evalNat a+z) ((D:S)*evalNat b+z) := by
  classical
  obtain ⟨n,c,g,he⟩ := Submodule.mem_span_set'.mp h
  choose p q hcomp hgen using fun i => (g i).2
  obtain ⟨L,D,N,hD,hL,hN⟩ := rational_weights c
  have smulNat (z : ℝ) (m : ℕ) : L (z*(m:ℝ)) = (m:ℚ)*L z := by
    rw [mul_comm,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  have mapNat (m : ℕ) : L (m:ℝ) = m*(D:ℚ) := by simpa only [one_mul,hL] using smulNat 1 m
  let P := ∑ i, N i • p i
  let Q := ∑ i, N i • q i
  have eq : D • b + P = D • a + Q := by
    ext x
    have ev := congrArg (fun v : MonoidAlgebra ℝ S => v.coeff x) he
    simp only [hgen,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_sub,Finsupp.sub_apply,realCoeffs,MonoidAlgebra.coeff_mapRingHom] at ev
    change ∑ i, (c i:ℝ)*((q i).coeff x-(p i).coeff x) = (b.coeff x:ℝ) - a.coeff x at ev
    simp only [mul_sub, Finset.sum_sub_distrib] at ev
    have lr := congrArg L ev
    simp only [map_sub,map_sum,smulNat,mapNat,hN] at lr
    have eq' : (D:ℚ)*(b.coeff x) + ∑ i, (N i:ℚ)*(p i).coeff x =
        D*(a.coeff x:ℚ) + ∑ i, (N i:ℚ)*(q i).coeff x := by
      simpa only [mul_comm] using (show (b.coeff x:ℚ)*D + ∑ i, ((p i).coeff x:ℚ)*N i =
        (a.coeff x:ℚ)*D + ∑ i, ((q i).coeff x:ℚ)*N i by linarith)
    simp only [P,Q,MonoidAlgebra.coeff_add,Finsupp.add_apply,MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    simp only [nsmul_eq_mul,Nat.cast_id]
    exact_mod_cast eq'
  have sums (s : Finset (Fin n)) : PowerBoundedLe (∑ i ∈ s, (N i:S)*evalNat (p i))
      (∑ i ∈ s, (N i:S)*evalNat (q i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (PowerBoundedLe.of_le (le_refl (0:S)))
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact ((PowerBoundedLe.of_le (le_refl (N i:S))).mul (hcomp i)).add ih
  have hpq : PowerBoundedLe (evalNat P) (evalNat Q) := by
    simp only [P,Q,map_sum,map_nsmul]
    simpa only [nsmul_eq_mul] using sums Finset.univ
  have eqv := congrArg evalNat eq
  simp only [map_add,map_nsmul] at eqv
  simp only [nsmul_eq_mul] at eqv
  refine ⟨D,evalNat P,hD,?_⟩
  rw [eqv]
  exact (PowerBoundedLe.of_le (le_refl ((D:S)*evalNat a))).add hpq

end StrassenSemiring

/-- Uniform power bounds after adding one spare copy. -/
theorem powerBoundedLe_of_forall_spectral_le (a b : S) (h : ∀ φ : SemiringSpectrum S, φ a ≤ φ b) (n : ℕ) :
    PowerBoundedLe ((n:S)*a) ((n:S)*b+1) := by
  let A := (n:S)*a
  let B := (n:S)*b
  have hcmp (φ : SemiringSpectrum S) : φ (2*A) ≤ φ (2*B) := by
    simp only [A,B,map_mul,map_ofNat,map_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h φ) (Nat.cast_nonneg n)) (by norm_num)
  have hh := (spectral_le_iff_forall_pos_mem_orderPreordering (2*A) (2*B)).mp hcmp 1 zero_lt_one
  rw [one_smul,sub_add_eq_add_sub,← map_one (grothendieckMap S),← map_add] at hh
  let u := MonoidAlgebra.of ℕ S (2*A)
  let v := MonoidAlgebra.of ℕ S (2*B+1)
  have hw : Ideal.Quotient.mk (additiveRelations S) (realCoeffs v - realCoeffs u) ∈ orderPreordering S := by
    rw [map_sub]; simp only [u,v,realCoeffs_of]; exact hh
  obtain ⟨D,z,hD,hz⟩ := freeCone_descent (lift_mem_freeCone hw)
  simp only [u,v,evalNat_of] at hz
  exact PowerBoundedLe.cancel_catalyst_of_slack hD hz

/-- Strassen's Positivstellensatz for the unconditional dyadic comparison. -/
theorem strassen_positivstellensatz (a b : S) : AsympLe a b ↔ ∀ φ : SemiringSpectrum S, φ a ≤ φ b :=
  ⟨fun h φ => h.apply_le φ, fun h k => (powerBoundedLe_of_forall_spectral_le a b h (2^k)).multAsympLe⟩

/-- For a fixed block length, the spare unit costs at most a factor two per
block. The constant covers the initial comparison and the incomplete last block. -/
private theorem exists_power_overhead {a b : S} (hb : 1 ≤ b) (h : AsympLe a b) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, a^n ≤ ((C * 2^(n/k) : ℕ) : S) * b^n := by
  have hs (φ : SemiringSpectrum S) : φ (a^k) ≤ φ (b^k) := by
    simpa only [map_pow] using pow_le_pow_left₀ (φ.nonneg a) (h.apply_le φ) k
  obtain ⟨D,hD,hblock⟩ := powerBoundedLe_of_forall_spectral_le (a^k) (b^k) hs 1
  simp only [Nat.cast_one,one_mul] at hblock
  obtain ⟨M,hM⟩ := StrassenSemiring.archimedean_nat a
  let m := M+1
  have hm : 1 ≤ (m:S) := by
    simpa only [Nat.cast_one] using natCast_mono (S := S) (show 1 ≤ m by dsimp [m]; omega)
  have ha : a ≤ (m:S) := hM.trans (natCast_mono (Nat.le_succ _))
  refine ⟨D*m^k,Nat.mul_pos hD (pow_pos (Nat.succ_pos _) _),fun n => ?_⟩
  let q := n/k
  let r := n%k
  have hn : k*q+r = n := Nat.div_add_mod n k
  have full : (a^k)^q ≤ (D:S)*((2:S)*b^k)^q :=
    (hblock q).trans (mul_le_mul_right (pow_le_pow_left' (by
      rw [two_mul]; exact add_le_add_right (one_le_pow_of_one_le' hb k) _) q) _)
  have rem : a^r ≤ (m:S)^k * b^r := (pow_le_pow_left' ha r).trans
    ((pow_le_pow_right' hm (Nat.mod_lt n hk).le).trans (by simpa using mul_le_mul_right (one_le_pow_of_one_le' hb r) ((m:S)^k)))
  change a^n ≤ ((D*m^k*2^q : ℕ):S)*b^n
  rw [← hn,pow_add,pow_mul,pow_add,pow_mul]
  apply (mul_le_mul' full rem).trans_eq
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  ring

/-- Above the multiplicative unit, dyadic asymptotic comparison is equivalent to
pure multiplicative comparison. At power `n`, take the smallest of the first `n+1`
block bounds. Every fixed block length then bounds the limiting logarithmic rate. -/
theorem AsympLe.multAsympLe_of_one_le {a b : S} (hb : 1 ≤ b) (h : AsympLe a b) : MultAsympLe a b := by
  classical
  choose C hC bound using fun j : ℕ => exists_power_overhead hb h (j+1) (Nat.succ_pos j)
  let R (n j : ℕ) := C j * 2^(n/(j+1))
  let indices (n : ℕ) := Finset.range (n+1)
  have hn (n : ℕ) : (indices n).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let r (n : ℕ) := (indices n).inf' (hn n) (R n)
  have attained (n : ℕ) : ∃ j, r n = R n j := by
    obtain ⟨j,_,hj⟩ := (indices n).exists_mem_eq_inf' (hn n) (R n)
    exact ⟨j,hj⟩
  have hr (n : ℕ) : 0 < r n := by
    obtain ⟨j,eq⟩ := attained n
    rw [eq]
    exact Nat.mul_pos (hC j) (pow_pos (by decide) _)
  refine ⟨r,hr,?_,fun n => ?_⟩
  · apply tendsto_order.mpr
    constructor
    · intro z hz
      exact Eventually.of_forall fun n => hz.trans_le (div_nonneg
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hr n)) (Nat.cast_nonneg n))
    · intro ε hε
      obtain ⟨j,hj⟩ := exists_nat_gt (2/ε)
      have hj' : 2/ε < ((j+1:ℕ):ℝ) := hj.trans (by exact_mod_cast Nat.lt_succ_self j)
      have hk : 0 < ((j+1:ℕ):ℝ) := by positivity
      have rate : 1/((j+1:ℕ):ℝ) < ε/2 := by
        have := (div_lt_iff₀ hε).mp hj'
        apply (div_lt_iff₀ hk).mpr
        linarith
      have ht : Tendsto (fun n : ℕ => Real.logb 2 (C j) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop j,eventually_gt_atTop 0,ht.eventually_lt_const (half_pos hε)] with n hjn hp hc
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
      have le : r n ≤ R n j := (indices n).inf'_le _ (Finset.mem_range.mpr (by omega))
      have logle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hr n : 0 < (r n:ℝ))
        (by exact_mod_cast le : (r n:ℝ) ≤ R n j)
      simp only [R,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.logb_mul (by exact_mod_cast (hC j).ne' : (C j:ℝ) ≠ 0)
        (pow_ne_zero (n/(j+1)) (by norm_num : (2:ℝ) ≠ 0)),Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at logle
      have divle := Nat.cast_div_le (α := ℝ) (m := n) (n := j+1)
      have hrate : (n:ℝ) / ((j+1:ℕ):ℝ) < (n:ℝ)*(ε/2) := by
        simpa only [div_eq_mul_inv,one_mul] using mul_lt_mul_of_pos_left rate hn'
      exact (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hn').mp hc])
  · obtain ⟨j,hj⟩ := attained n
    rw [hj,mul_comm]
    exact bound j n

theorem StrassenSemiring.mem_P_alg_imp_asympLe {a b : S}
    (h : grothendieckMap S b - grothendieckMap S a ∈ P_alg S) : AsympLe a b :=
  (strassen_positivstellensatz a b).mpr fun φ => by
    have hh := φ.nonneg_on_P_alg h
    simpa only [map_sub,SemiringSpectrum.toAlgHom_grothendieckMap,sub_nonneg] using hh

instance Subsemiring.instStrassenSemiring (R : Subsemiring S) : StrassenSemiring R where
  zero_le x := StrassenSemiring.zero_le x.val
  add_le_add_left a b h c := add_le_add_left (show a.val ≤ b.val from h) c.val
  mul_le_mul_left a b h c := mul_le_mul_left (show a.val ≤ b.val from h) c.val
  archimedean_nat x := StrassenSemiring.archimedean_nat x.val

theorem Subsemiring.asympLe_coe_iff (R : Subsemiring S) (a b : R) : AsympLe (a:S) (b:S) ↔ AsympLe a b := Iff.rfl

section Extension

private def rationalFunctions (R : Type*) [CommSemiring R] : Subring ((R →+* ℝ) → ℝ) where
  carrier := {f | ∃ (d : ℕ) (a b : R), 0 < d ∧ ∀ ψ : R →+* ℝ, (d:ℝ)*f ψ = ψ b - ψ a}
  zero_mem' := ⟨1,0,0,Nat.one_pos,fun ψ => by simp⟩
  one_mem' := ⟨1,0,1,Nat.one_pos,fun ψ => by simp⟩
  neg_mem' := fun ⟨d,a,b,hd,h⟩ => ⟨d,b,a,hd,fun ψ => by simp only [Pi.neg_apply,mul_neg,h,neg_sub]⟩
  add_mem' := by
    rintro f g ⟨d,a,b,hd,hf⟩ ⟨e,c,k,he,hg⟩
    refine ⟨d*e,e*a+d*c,e*b+d*k,Nat.mul_pos hd he,fun ψ => ?_⟩
    simp only [Nat.cast_mul,Pi.add_apply,map_add,map_mul,map_natCast]
    linarith only [congrArg (fun x : ℝ => (e:ℝ)*x) (hf ψ),congrArg (fun x : ℝ => (d:ℝ)*x) (hg ψ)]
  mul_mem' := by
    rintro f g ⟨d,a,b,hd,hf⟩ ⟨e,c,k,he,hg⟩
    refine ⟨d*e,a*k+b*c,b*k+a*c,Nat.mul_pos hd he,fun ψ => ?_⟩
    simp only [Nat.cast_mul,Pi.mul_apply,map_add,map_mul]
    calc (d:ℝ)*e*(f ψ*g ψ) = ((d:ℝ)*f ψ)*((e:ℝ)*g ψ) := by ring
         _ = _ := by rw [hf,hg]; ring

private theorem rat_mem_rationalFunctions (R : Type*) [CommSemiring R] (q : ℚ) :
    (fun _ : R →+* ℝ => (q:ℝ)) ∈ rationalFunctions R := by
  refine ⟨q.den,(-q.num).toNat,q.num.toNat,q.den_pos,fun ψ => ?_⟩
  rw [map_natCast,map_natCast]
  have h : (q.den:ℝ)*(q:ℝ) = q.num := by exact_mod_cast ((mul_comm ..).trans q.mul_den_eq_num : (q.den:ℚ)*q = q.num)
  rw [h]
  exact_mod_cast (show q.num = (q.num.toNat:ℤ) - (-q.num).toNat by omega)

private theorem state_of_spectrum (φ : SemiringSpectrum S) : (⇑φ.toAlgHom) ∈ states S :=
  mem_states_of_linear φ.toAlgHom.toLinearMap (map_one φ.toAlgHom) (fun _ => φ.nonneg_on_orderPreordering)

private theorem exists_restricted_state (R : Subsemiring S) (φ₀ : R →+* ℝ)
    (hmono : ∀ a b : R, AsympLe (a:S) (b:S) → φ₀ a ≤ φ₀ b) :
    ∃ f ∈ states S, ∀ r : R, f (grothendieckMap S r.val) = φ₀ r := by
  classical
  by_contra! h
  let ρ : (GrothendieckAlgebra S → ℝ) → (R → ℝ) := fun f r => f (grothendieckMap S r.val)
  let C := ρ '' states S
  have comp : IsCompact C := isCompact_states.image (continuous_pi (fun _ => continuous_apply _))
  have miss : ∀ f ∈ C, ∃ r : R, f r ≠ φ₀ r := by rintro _ ⟨f,hf,rfl⟩; exact h f hf
  obtain ⟨F,hF⟩ := comp.elim_finite_subcover (fun r : R => {f | f r ≠ φ₀ r})
    (fun r => isOpen_ne_fun (continuous_apply r) continuous_const)
    (fun f hf => let ⟨r,hr⟩ := miss f hf; mem_iUnion.mpr ⟨r,hr⟩)
  let u : F → ℝ := fun i => φ₀ i.val
  let G (q : F → ℝ) (f : R → ℝ) := ∑ i : F, (f i.val-q i)^2
  have pos (f : C) : 0 < G u f.val := by
    obtain ⟨i,hi,hn⟩ := mem_iUnion₂.mp (hF f.2)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨i,hi⟩,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩
  let Bad := {p : (F → ℝ) × C | G p.1 p.2.val ≤ G p.1 φ₀}
  have cl : IsClosed Bad := by
    apply isClosed_le
    · exact continuous_finsetSum _ (fun i _ => (((continuous_apply i.val).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_apply i).comp continuous_fst)).pow 2)
    · exact continuous_finsetSum _ (fun i _ => (continuous_const.sub ((continuous_apply i).comp continuous_fst)).pow 2)
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp comp
  have hu : u ∈ (Prod.fst '' Bad)ᶜ := by
    rintro ⟨⟨q,f⟩,hf,rfl⟩
    change G u f.val ≤ G u φ₀ at hf
    exact (pos f).not_ge (hf.trans_eq (by simp [G,u]))
  obtain ⟨q,hq⟩ := (DenseRange.piMap (fun _ : F => Rat.isDenseEmbedding_coe_real.dense)).exists_mem_open
    (isClosedMap_fst_of_compactSpace Bad cl).isOpen_compl ⟨u,hu⟩
  let q' : F → ℝ := fun i => q i
  have gap (f : C) : G q' φ₀ < G q' f.val := lt_of_not_ge fun hh => hq ⟨(q',f),hh,rfl⟩
  have spec : Nonempty (SemiringSpectrum S) := by
    by_contra! empty
    have hh := hmono 1 0 ((strassen_positivstellensatz _ _).mpr (fun φ => isEmptyElim φ))
    norm_num at hh
  obtain ⟨φ⟩ := spec
  have ne : C.Nonempty := ⟨_,φ.toAlgHom,state_of_spectrum φ,rfl⟩
  obtain ⟨f,hf,hm⟩ := comp.exists_isMinOn ne (show Continuous (G q') by dsimp [G]; fun_prop).continuousOn
  obtain ⟨z,hlo,hhi⟩ := exists_rat_btwn (gap ⟨f,hf⟩)
  let H : (R →+* ℝ) → ℝ := fun ψ => G q' ψ - z
  have hrep : H ∈ rationalFunctions R := by
    apply (rationalFunctions R).sub_mem _ (rat_mem_rationalFunctions R z)
    rw [show (fun ψ : R →+* ℝ => G q' ψ) = ∑ i : F, (fun ψ : R →+* ℝ => (ψ i.val - (q i:ℝ))^2) by funext ψ; simp [G,q',Finset.sum_apply]]
    refine (rationalFunctions R).sum_mem (fun i _ => (rationalFunctions R).pow_mem ((rationalFunctions R).sub_mem ?_ (rat_mem_rationalFunctions R (q i))) 2)
    exact ⟨1,0,i.val,Nat.one_pos,fun ψ => by simp⟩
  obtain ⟨d,a,b,hd,rep⟩ := hrep
  have ambient (ψ : SemiringSpectrum S) : ψ a.val ≤ ψ b.val := by
    let p := ψ.toRingHom.comp R.subtype
    have hp : (⇑p) ∈ C := ⟨ψ.toAlgHom,state_of_spectrum ψ,funext (fun r => ψ.toAlgHom_grothendieckMap r.val)⟩
    have hpos : (0:ℝ) ≤ H p := sub_nonneg.mpr (hhi.le.trans (hm hp))
    exact sub_nonneg.mp ((rep p) ▸ mul_nonneg (Nat.cast_nonneg d) hpos)
  have hab := hmono a b ((strassen_positivstellensatz _ _).mpr ambient)
  have bad : H φ₀ < 0 := sub_neg.mpr hlo
  exact (sub_nonneg.mpr hab).not_gt ((rep φ₀) ▸ mul_neg_of_pos_of_neg (by exact_mod_cast hd) bad)

private theorem eq_of_zero_variance {c d u v x U V : ℝ} (hc : 0 < c) (hd : 0 < d) (hcd : c+d=1)
    (h₁ : c*u+d*v=x) (h₂ : c*U+d*V=x^2) (hu : u^2 ≤ U) (hv : v^2 ≤ V) : u=x := by
  have hpos := add_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hu)) (mul_nonneg hd.le (sub_nonneg.mpr hv))
  have hh : c*(u-x)^2 + d*(v-x)^2 ≤ 0 := by
    nlinarith only [hpos,h₂,congrArg (fun r : ℝ => 2*x*r) h₁,congrArg (fun r : ℝ => r*x^2) hcd]
  by_contra hn
  linarith [mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),mul_nonneg hd.le (sq_nonneg (v-x))]

/-- Every semiring character on a subsemiring that respects ambient asymptotic
comparisons extends to a monotone character of the entire semiring. -/
theorem SemiringSpectrum.exists_extension (R : Subsemiring S) (φ₀ : R →+* ℝ)
    (hmono : ∀ x y : R, AsympLe (x:S) (y:S) → φ₀ x ≤ φ₀ y) :
    ∃ φ : SemiringSpectrum S, ∀ x : R, φ x.val = φ₀ x := by
  let ρ := (Pi.compRightL ℝ (fun _ : GrothendieckAlgebra S => ℝ)
    (fun r : R => grothendieckMap S r.val)).toContinuousAffineMap
  obtain ⟨f,hf,hres⟩ := exists_restricted_state R φ₀ hmono
  have ext : (⇑φ₀) ∈ (ρ '' states S).extremePoints ℝ := by
    refine mem_extremePoints_iff_left.mpr ⟨⟨f,hf,funext hres⟩,?_⟩
    rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ ⟨c,d,hc,hd,hcd,he⟩
    funext x
    let w := grothendieckMap S x.val
    have h₁ := congrFun he x
    have h₂ := congrFun he (x^2)
    change c*g (grothendieckMap S (x.val^2)) + d*h (grothendieckMap S (x.val^2)) = φ₀ (x^2) at h₂
    rw [map_pow,map_pow] at h₂
    exact eq_of_zero_variance hc hd hcd h₁ h₂ (state_sq_le hg w) (state_sq_le hh w)
  obtain ⟨g,hg,he⟩ := surjOn_extremePoints_image ρ isCompact_states ext
  exact ⟨spectrumOfExtremeState hg,congrFun he⟩

end Extension

/-- A nonnegative monotone bound on a semiring, subadditive and submultiplicative. -/
structure SemiringUpperFunctional (S : Type*) [StrassenSemiring S] where
  val : S → ℝ
  nonneg : ∀ x, 0 ≤ val x
  mono : Monotone val
  val_zero_le : val 0 ≤ 0
  one_le : val 1 ≤ 1
  add_le : ∀ x y, val (x+y) ≤ val x + val y
  mul_le : ∀ x y, val (x*y) ≤ val x * val y

namespace SemiringUpperFunctional
variable (U : SemiringUpperFunctional S)

theorem nat_le (n : ℕ) : U.val (n:S) ≤ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using U.val_zero_le
  | succ n ih => rw [Nat.cast_succ,Nat.cast_succ]; exact (U.add_le _ _).trans (add_le_add ih U.one_le)

theorem pow_le (x : S) (n : ℕ) : U.val (x^n) ≤ U.val x^n := by
  induction n with
  | zero => simpa using U.one_le
  | succ n ih => rw [pow_succ,pow_succ]; exact (U.mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (U.nonneg x))

theorem sum_le {I : Type*} (s : Finset I) (f : I → S) : U.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, U.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using U.val_zero_le
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (U.add_le _ _).trans (add_le_add_right ih _)

private theorem le_of_powers {x y C : ℝ} (hy : 0 ≤ y) (hp : ∀ n : ℕ, x^n ≤ C*y^n) : x ≤ y := by
  by_contra! h
  rcases hy.eq_or_lt with rfl | hy
  · simpa [not_le.mpr h] using hp 1
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hy).mpr h)
  rw [div_pow,lt_div_iff₀ (pow_pos hy n)] at hn
  exact hn.not_ge (hp n)

private theorem compare {z : S} {r : ℝ}
    (hl : ∀ (m k : ℕ), (m:ℝ)*r^k ≤ U.val ((m:S)*z^k))
    (m k : ℕ) (b : S) (h : ∀ φ : SemiringSpectrum S, φ ((m:S)*z^k) ≤ φ b) :
    (m:ℝ)*r^k ≤ U.val b := by
  have hn (d : ℕ) : (d:ℝ)*((m:ℝ)*r^k) ≤ d*U.val b + 1 := by
    obtain ⟨C,_,hc⟩ := powerBoundedLe_of_forall_spectral_le _ _ h d
    apply le_of_powers (C := (C:ℝ)) (by positivity [U.nonneg b])
    intro n
    have hL := hl ((d*m)^n) (k*n)
    simp only [Nat.cast_pow,Nat.cast_mul,mul_pow,pow_mul] at hL ⊢
    have hM := U.mono (hc n)
    have upper : U.val ((d:S)*b+1) ≤ d*U.val b+1 :=
      (U.add_le _ _).trans (add_le_add ((U.mul_le _ _).trans (mul_le_mul_of_nonneg_right (U.nat_le d) (U.nonneg _))) U.one_le)
    have right := ((U.mul_le _ _).trans (mul_le_mul (U.nat_le C) (U.pow_le _ n) (U.nonneg _) (Nat.cast_nonneg C))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (U.nonneg _) upper n) (Nat.cast_nonneg C))
    apply le_trans _ (hM.trans right)
    simpa only [mul_pow,mul_assoc] using hL
  by_contra! bad
  obtain ⟨d,hd⟩ := exists_nat_gt (1 / ((m:ℝ)*r^k-U.val b))
  have := (div_lt_iff₀ (sub_pos.mpr bad)).mp hd
  linarith [hn d]

private theorem exists_ratio {x y X r : ℝ} (hy : 0 ≤ y) (hX : 0 ≤ X) (hr : 0 < r)
    (h : y*X < r*x) : ∃ n d : ℕ, 0 < d ∧ (n:ℝ)*X < d*r ∧ (d:ℝ)*y < n*x := by
  have hx : 0 < x := by nlinarith [mul_nonneg hy hX]
  obtain ⟨q,hlo,hhi⟩ : ∃ q : ℚ, y/x < (q:ℝ) ∧ (q:ℝ)*X < r := by
    rcases hX.eq_or_lt with rfl | hX
    · obtain ⟨q,hq⟩ := exists_rat_gt (y/x)
      exact ⟨q,hq,by simpa⟩
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show y/x < r/X from (div_lt_div_iff₀ hx hX).mpr h)
      exact ⟨q,hq,(lt_div_iff₀ hX).mp hq'⟩
  have hp : 0 < q := by exact_mod_cast (div_nonneg hy hx.le).trans_lt hlo
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have he : (q.num.toNat:ℝ) = (q.den:ℝ)*q := by
    rw [show (q.num.toNat:ℝ) = (q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp.le)]
    exact_mod_cast ((mul_comm ..).trans q.mul_den_eq_num).symm
  refine ⟨q.num.toNat,q.den,q.den_pos,?_,?_⟩ <;> rw [he,mul_assoc]
  · exact mul_lt_mul_of_pos_left hhi hd
  · exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hx).mp hlo) hd

/-- A power-sharp reference element selects a single spectral point dominated
by the upper functional everywhere, with equality at the reference element. -/
theorem exists_dominated_spectrum [Nonempty (SemiringSpectrum S)] (z : S) {r : ℝ} (hr : 0 < r)
    (hz : ∀ φ : SemiringSpectrum S, φ z ≤ r) (hl : ∀ m k : ℕ, (m:ℝ)*r^k ≤ U.val ((m:S)*z^k)) :
    ∃ φ : SemiringSpectrum S, φ z = r ∧ ∀ x, φ x ≤ U.val x := by
  classical
  suffices H : ∃ φ : SemiringSpectrum S, ∀ x, r*φ x ≤ φ z*U.val x by
    obtain ⟨φ,hφ⟩ := H
    have low := hφ 1
    rw [map_one,mul_one] at low
    have hlow : r ≤ φ z := low.trans (by simpa using mul_le_mul_of_nonneg_left U.one_le (φ.nonneg z))
    have ez : φ z = r := le_antisymm (hz φ) hlow
    exact ⟨φ,ez,fun x => (mul_le_mul_iff_right₀ hr).mp (by simpa only [ez] using hφ x)⟩
  by_contra! h
  let I := {i : S × ℕ × ℕ // 0 < i.2.2 ∧ (i.2.1:ℝ)*U.val i.1 < i.2.2*r}
  let O (i : I) := {f : S → ℝ | (i.val.2.2:ℝ)*f z < i.val.2.1*f i.val.1}
  have cover : range (fun φ : SemiringSpectrum S => (φ : S → ℝ)) ⊆ ⋃ i, O i := by
    rintro _ ⟨φ,rfl⟩
    obtain ⟨x,hx⟩ := h φ
    obtain ⟨n,d,hd,hU,hφ⟩ := exists_ratio (φ.nonneg z) (U.nonneg x) hr hx
    exact mem_iUnion.mpr ⟨⟨(x,n,d),hd,hU⟩,hφ⟩
  obtain ⟨F,hF⟩ := SemiringSpectrum.isCompact_range.elim_finite_subcover O
    (fun i => isOpen_lt (continuous_const.mul (continuous_apply _)) (continuous_const.mul (continuous_apply _))) cover
  have hits (φ : SemiringSpectrum S) : ∃ i : F, (i.val.val.2.2:ℝ)*φ z < i.val.val.2.1*φ i.val.val.1 := by
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hF ⟨φ,rfl⟩)
    exact ⟨⟨i,hi⟩,he⟩
  obtain ⟨i₀,_⟩ := hits (Classical.choice (inferInstance : Nonempty (SemiringSpectrum S)))
  let _ : Nonempty F := ⟨i₀⟩
  let D := ∏ i : F, i.val.val.2.2
  have Dpos : 0 < D := Finset.prod_pos fun i _ => i.val.2.1
  choose e he using (fun i : F => Finset.dvd_prod_of_mem (fun j : F => j.val.val.2.2) (Finset.mem_univ i))
  have eqD (i : F) : (D:ℝ) = e i * (i.val.val.2.2:ℝ) := by exact_mod_cast (he i).trans (Nat.mul_comm ..)
  have ep (i : F) : 0 < (e i:ℝ) := by
    have hh : D = i.val.val.2.2 * e i := he i
    have h : e i ≠ 0 := fun hz => Dpos.ne' (by simp [hh,hz])
    exact_mod_cast Nat.pos_of_ne_zero h
  let Y (i : F) := ((e i*i.val.val.2.1:ℕ):S)*i.val.val.1
  have Ylt (i : F) : U.val (Y i) < D*r := by
    refine ((U.mul_le _ _).trans (mul_le_mul_of_nonneg_right (U.nat_le _) (U.nonneg _))).trans_lt ?_
    rw [Nat.cast_mul,eqD i,mul_assoc,mul_assoc]
    exact mul_lt_mul_of_pos_left i.val.2.2 (ep i)
  let C := Finset.univ.sup' Finset.univ_nonempty (fun i => U.val (Y i))
  have yC (i : F) : U.val (Y i) ≤ C := Finset.le_sup' (fun j => U.val (Y j)) (Finset.mem_univ i)
  have ltC : C < D*r := by
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (fun i => U.val (Y i))
    exact hi.trans_lt (Ylt i)
  apply ltC.not_ge
  apply le_of_powers (C := (Fintype.card F:ℝ)) ((U.nonneg _).trans (yC i₀))
  intro n
  have dom (φ : SemiringSpectrum S) : φ (((D^n:ℕ):S)*z^n) ≤ φ (∑ i : F, (Y i)^n) := by
    obtain ⟨i,hi⟩ := hits φ
    have hh := mul_lt_mul_of_pos_left hi (ep i)
    have one : (D:ℝ)*φ z ≤ φ (Y i) := by simpa only [Y,map_mul,map_natCast,Nat.cast_mul,eqD i,mul_assoc] using hh.le
    simp only [map_sum,map_mul,map_natCast,Nat.cast_pow,map_pow,← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (φ.nonneg _)) one n).trans
      (Finset.single_le_sum (fun j _ => pow_nonneg (φ.nonneg _) n) (Finset.mem_univ i))
  have bound := (U.compare hl (D^n) n _ dom).trans (U.sum_le _ _)
  rw [Nat.cast_pow,← mul_pow] at bound
  refine bound.trans ((Finset.sum_le_sum (fun i _ => (U.pow_le _ n).trans (pow_le_pow_left₀ (U.nonneg _) (yC i) n))).trans_eq ?_)
  simp [nsmul_eq_mul]

/-- Restriction of an upper functional to a subsemiring with its inherited order. -/
def restrict (R : Subsemiring S) : SemiringUpperFunctional R where
  val x := U.val x.val
  nonneg x := U.nonneg x.val
  mono := fun {_ _} h => U.mono h
  val_zero_le := U.val_zero_le
  one_le := U.one_le
  add_le x y := U.add_le x.val y.val
  mul_le x y := U.mul_le x.val y.val

end SemiringUpperFunctional

section Tensors

open Finset

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

namespace PartyTensor

/-- Equivalence under local linear restriction in both directions. -/
def BiRestricts (X Y : PartyTensor K J) : Prop := X.Restricts Y ∧ Y.Restricts X

theorem biRestricts_of_equiv {X Y : PartyTensor K J}
    (e : ∀ j, Fin (X.dim j) ≃ Fin (Y.dim j))
    (h : ∀ i, X.coeff i = Y.coeff (fun j => e j (i j))) : X.BiRestricts Y :=
  ⟨restricts_of_equiv e h,restricts_of_equiv (fun j => (e j).symm) (fun i => by
    simpa using (h (fun j => (e j).symm (i j))).symm)⟩

private theorem directSum_dim (X Y : PartyTensor K J) (j : J) : (X.directSum Y).dim j = X.dim j + Y.dim j := rfl

private def test (X : PartyTensor K J) (f : (∀ j, Fin (X.dim j)) → K) : K := ∑ i, f i * X.coeff i

private theorem test_directSum (X Y : PartyTensor K J) (f : (∀ j, Fin ((X.directSum Y).dim j)) → K) :
    (X.directSum Y).test f = X.test (fun i => f (fun j => (i j).castAdd (Y.dim j))) +
      Y.test (fun i => f (fun j => Fin.natAdd (X.dim j) (i j))) := sum_mul_directSum X Y f

private theorem test_zero (f : (∀ j, Fin ((zero : PartyTensor K J).dim j)) → K) :
    (zero : PartyTensor K J).test f = 0 := by simp [test,zero]

private theorem test_add (X : PartyTensor K J) (f g : (∀ j, Fin (X.dim j)) → K) :
    X.test (fun i => f i + g i) = X.test f + X.test g := by simp [test,add_mul,sum_add_distrib]

/-- Testing against arbitrary coefficient arrays permits reindexing block sums without
splitting into homogeneous and mixed coordinates by hand. -/
private theorem biRestricts_of_sum {X Y : PartyTensor K J} (e : ∀ j, Fin (X.dim j) ≃ Fin (Y.dim j))
    (h : ∀ f : (∀ j, Fin (Y.dim j)) → K,
      X.test (fun i => f (fun j => e j (i j))) = Y.test f) : X.BiRestricts Y := by
  classical
  apply biRestricts_of_equiv e
  intro i
  let E := Equiv.piCongrRight e
  have eqv (u : ∀ j, Fin (X.dim j)) :
      (fun j => e j (u j)) = (fun j => e j (i j)) ↔ u = i := E.injective.eq_iff
  simpa only [test,eqv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    h (fun u => if u = (fun j => e j (i j)) then 1 else 0)

theorem biRestricts_directSum_comm (X Y : PartyTensor K J) : (X.directSum Y).BiRestricts (Y.directSum X) := by
  apply biRestricts_of_sum (fun j => finSumFinEquiv.symm |>.trans ((Equiv.sumComm
    (Fin (X.dim j)) (Fin (Y.dim j))).trans finSumFinEquiv))
  intro f
  simp only [test_directSum, directSum_dim, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  apply add_comm

theorem biRestricts_directSum_assoc (X Y Z : PartyTensor K J) :
    ((X.directSum Y).directSum Z).BiRestricts (X.directSum (Y.directSum Z)) := by
  let e (j : J) := finSumFinEquiv.symm |>.trans
    ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin (Z.dim j)))) |>.trans
    ((Equiv.sumAssoc (Fin (X.dim j)) (Fin (Y.dim j)) (Fin (Z.dim j))) |>.trans
    (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)))
  apply biRestricts_of_sum e
  intro f
  simp [test_directSum, directSum_dim,e,add_assoc]

theorem biRestricts_directSum_zero (X : PartyTensor K J) : (X.directSum zero).BiRestricts X := by
  apply biRestricts_of_sum (X := X.directSum zero) (Y := X) fun j => finCongr (Nat.add_zero (X.dim j))
  intro f
  rw [test_directSum,test_zero,add_zero]
  rfl

theorem biRestricts_tensorProd_comm (X Y : PartyTensor K J) : (X.tensorProd Y).BiRestricts (Y.tensorProd X) := by
  apply biRestricts_of_equiv (fun j => finProdFinEquiv.symm |>.trans
    ((Equiv.prodComm (Fin (X.dim j)) (Fin (Y.dim j))).trans finProdFinEquiv))
  intro i
  simp [tensorProd, mul_comm]

theorem biRestricts_tensorProd_assoc (X Y Z : PartyTensor K J) :
    ((X.tensorProd Y).tensorProd Z).BiRestricts (X.tensorProd (Y.tensorProd Z)) := by
  let e (j : J) := finProdFinEquiv.symm |>.trans
    ((finProdFinEquiv.symm.prodCongr (Equiv.refl (Fin (Z.dim j)))) |>.trans
    ((Equiv.prodAssoc (Fin (X.dim j)) (Fin (Y.dim j)) (Fin (Z.dim j))) |>.trans
    (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)))
  apply biRestricts_of_equiv e
  intro i
  simp [tensorProd,e,mul_assoc]

theorem biRestricts_tensorProd_one (X : PartyTensor K J) : (X.tensorProd one).BiRestricts X := by
  apply biRestricts_of_equiv (fun j => finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin (X.dim j)) (Fin 1)))
  intro i
  simp only [tensorProd,one, mul_one]
  rfl

theorem biRestricts_tensorProd_zero (X : PartyTensor K J) : (X.tensorProd zero).BiRestricts zero := by
  apply biRestricts_of_equiv (fun j => finCongr (Nat.mul_zero (X.dim j)))
  intro i
  simp [tensorProd,zero]

private theorem sum_mul_tensorProd (X Y : PartyTensor K J)
    (f : (∀ j, Fin (X.dim j * Y.dim j)) → K) :
    ∑ i, f i * (X.tensorProd Y).coeff i =
      ∑ u : ∀ j, Fin (X.dim j), ∑ v : ∀ j, Fin (Y.dim j),
        f (fun j => finProdFinEquiv (u j,v j)) * (X.coeff u * Y.coeff v) := by
  let e : ((∀ j, Fin (X.dim j)) × (∀ j, Fin (Y.dim j))) ≃ (∀ j, Fin (X.dim j * Y.dim j)) :=
    { toFun := fun p j => finProdFinEquiv (p.1 j,p.2 j)
      invFun := fun i => (fun j => (finProdFinEquiv.symm (i j)).1,fun j => (finProdFinEquiv.symm (i j)).2)
      left_inv := fun ⟨u,v⟩ => by simp
      right_inv := fun i => funext fun j => finProdFinEquiv.apply_symm_apply (i j) }
  rw [← e.sum_comp (fun i => f i * (X.tensorProd Y).coeff i), Fintype.sum_prod_type]
  simp [e,tensorProd]

private theorem test_tensorProd (X Y : PartyTensor K J) (f : (∀ j, Fin ((X.tensorProd Y).dim j)) → K) :
    (X.tensorProd Y).test f = X.test (fun i => Y.test (fun u => f fun j => finProdFinEquiv (i j,u j))) := by
  refine (sum_mul_tensorProd X Y f).trans ?_
  unfold test
  simp only [Finset.sum_mul]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem biRestricts_tensorProd_add (X Y Z : PartyTensor K J) :
    (X.tensorProd (Y.directSum Z)).BiRestricts ((X.tensorProd Y).directSum (X.tensorProd Z)) := by
  let e (j : J) := finProdFinEquiv.symm |>.trans
    (((Equiv.refl (Fin (X.dim j))).prodCongr finSumFinEquiv.symm) |>.trans
    ((Equiv.prodSumDistrib _ (Fin (Y.dim j)) (Fin (Z.dim j))) |>.trans
    ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)))
  apply biRestricts_of_sum e
  intro f
  simp only [test_tensorProd,test_directSum,test_add,directSum_dim,tensorProd_dim]
  simp [e]

/-- Every tensor is a restriction of the full-party diagonal indexed by its product basis. -/
theorem restricts_diagonal_card [Nonempty J] (X : PartyTensor K J) :
    X.Restricts (sharedRecord univ (Fintype.card (∀ j, Fin (X.dim j)))) := by
  classical
  let I := ∀ j, Fin (X.dim j)
  let n := Fintype.card I
  let e := Fintype.equivFin I
  let j₀ := Classical.choice (inferInstance : Nonempty J)
  let idx (j : J) : Fin (recordDim univ n j) ≃ Fin n := finCongr (by simp)
  let L (j : J) (u : Fin (X.dim j)) (v : Fin (recordDim univ n j)) : K :=
    if u = e.symm (idx j v) j then (if j = j₀ then X.coeff (e.symm (idx j v)) else 1) else 0
  refine ⟨L,fun i => ?_⟩
  simp only [sharedRecord_coeff_eq_sum_recordBasisIdx, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hidx (j) (k : Fin n) : idx j (recordBasisIdx univ k j) = k := Fin.ext (by simp [idx])
  simp only [L, hidx, Fintype.prod_ite_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hi (k : Fin n) : (∀ j, i j = e.symm k j) ↔ e i = k :=
    funext_iff.symm.trans e.eq_symm_apply
  simp only [hi]
  classical
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem test_diagonal (n : ℕ) (f : (∀ j : J, Fin (recordDim univ n j)) → K) :
    (sharedRecord univ n).test f = ∑ k : Fin n, f (recordBasisIdx univ k) := by
  classical
  unfold test
  simp only [sharedRecord_coeff_eq_sum_recordBasisIdx,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem biRestricts_diagonal_zero :
    (sharedRecord (K := K) (univ : Finset J) 0).BiRestricts zero := by
  apply biRestricts_of_equiv (fun j => finCongr (by simp [sharedRecord,zero]))
  intro i
  simp [sharedRecord,zero]

theorem biRestricts_diagonal_succ (n : ℕ) :
    (sharedRecord (K := K) (univ : Finset J) (n+1)).BiRestricts ((sharedRecord univ n).directSum one) := by
  let e (j : J) : Fin (recordDim univ (n+1) j) ≃ Fin (recordDim univ n j + 1) := finCongr (by simp)
  apply biRestricts_of_sum e
  intro f
  rw [test_directSum, test_diagonal, test_diagonal, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    funext j
    apply Fin.ext
    change (recordBasisIdx univ k.castSucc j).val = (recordBasisIdx univ k j).val
    simp
  · change _ = ∑ i : ∀ j : J, Fin 1, f (fun j => Fin.natAdd _ (i j)) * 1
    rw [Fintype.sum_unique, mul_one]
    congr 1
    funext j
    apply Fin.ext
    change (recordBasisIdx univ (Fin.last n) j).val = recordDim univ n j + _
    simp

end PartyTensor

private def tensorSetoid (K J : Type*) [Field K] [Fintype J] [DecidableEq J] : Setoid (PartyTensor K J) :=
  ⟨PartyTensor.BiRestricts,fun X => ⟨.refl X,.refl X⟩,fun h => ⟨h.2,h.1⟩,
    fun h g => ⟨h.1.trans g.1,g.2.trans h.2⟩⟩

/-- Multipartite tensors modulo mutual local restriction. -/
def TensorSemiring (K J : Type*) [Field K] [Fintype J] [DecidableEq J] := Quotient (tensorSetoid K J)

namespace TensorSemiring

def mk (X : PartyTensor K J) : TensorSemiring K J := Quotient.mk _ X

instance : Zero (TensorSemiring K J) := ⟨mk PartyTensor.zero⟩
instance : One (TensorSemiring K J) := ⟨mk PartyTensor.one⟩
instance : Add (TensorSemiring K J) := ⟨Quotient.map₂ PartyTensor.directSum
  (fun _ _ h _ _ g => ⟨h.1.directSum g.1,h.2.directSum g.2⟩)⟩
instance : Mul (TensorSemiring K J) := ⟨Quotient.map₂ PartyTensor.tensorProd
  (fun _ _ h _ _ g => ⟨h.1.tensorProd g.1,h.2.tensorProd g.2⟩)⟩

private theorem add_comm_q (a b : TensorSemiring K J) : a+b = b+a :=
  Quotient.inductionOn₂ a b fun X Y => Quotient.sound (X.biRestricts_directSum_comm Y)

private theorem mul_comm_q (a b : TensorSemiring K J) : a*b = b*a :=
  Quotient.inductionOn₂ a b fun X Y => Quotient.sound (X.biRestricts_tensorProd_comm Y)

private theorem add_zero_q (a : TensorSemiring K J) : a+0 = a :=
  Quotient.inductionOn a fun X => Quotient.sound X.biRestricts_directSum_zero

private theorem mul_zero_q (a : TensorSemiring K J) : a*0 = 0 :=
  Quotient.inductionOn a fun X => Quotient.sound X.biRestricts_tensorProd_zero

private theorem mul_one_q (a : TensorSemiring K J) : a*1 = a :=
  Quotient.inductionOn a fun X => Quotient.sound X.biRestricts_tensorProd_one

private theorem left_distrib_q (a b c : TensorSemiring K J) : a*(b+c) = a*b+a*c :=
  Quotient.inductionOn₃ a b c fun X Y Z => Quotient.sound (X.biRestricts_tensorProd_add Y Z)

noncomputable instance : CommSemiring (TensorSemiring K J) where
  add_comm := add_comm_q
  add_assoc a b c := Quotient.inductionOn₃ a b c fun X Y Z => Quotient.sound (X.biRestricts_directSum_assoc Y Z)
  add_zero := add_zero_q
  zero_add a := (add_comm_q _ _).trans (add_zero_q a)
  mul_comm := mul_comm_q
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun X Y Z => Quotient.sound (X.biRestricts_tensorProd_assoc Y Z)
  mul_one := mul_one_q
  one_mul a := (mul_comm_q _ _).trans (mul_one_q a)
  mul_zero := mul_zero_q
  zero_mul a := (mul_comm_q _ _).trans (mul_zero_q a)
  left_distrib := left_distrib_q
  right_distrib a b c := by rw [mul_comm_q, left_distrib_q, mul_comm_q c a, mul_comm_q c b]
  nsmul := nsmulRec
  natCast n := mk (PartyTensor.sharedRecord univ n)
  natCast_zero := Quotient.sound PartyTensor.biRestricts_diagonal_zero
  natCast_succ n := Quotient.sound (PartyTensor.biRestricts_diagonal_succ n)

@[simp] theorem mk_sharedRecord_univ (n : ℕ) :
    mk (PartyTensor.sharedRecord (K := K) (univ : Finset J) n) = n := rfl

instance : PartialOrder (TensorSemiring K J) where
  le := Quotient.lift₂ PartyTensor.Restricts (fun _ _ _ _ h g =>
    propext ⟨fun k => h.2.trans (k.trans g.1), fun k => h.1.trans (k.trans g.2)⟩)
  le_refl a := Quotient.inductionOn a PartyTensor.Restricts.refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => PartyTensor.Restricts.trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => Quotient.sound ⟨h,k⟩

noncomputable instance [Nonempty J] : StrassenSemiring (TensorSemiring K J) where
  zero_le a := Quotient.inductionOn a (fun _ => ⟨fun _ _ _ => 0,fun i => Fin.elim0 (i (Classical.choice inferInstance))⟩)
  add_le_add_left a b := Quotient.inductionOn₂ a b fun _ _ h c =>
    Quotient.inductionOn c fun X => PartyTensor.Restricts.directSum h (.refl X)
  mul_le_mul_left a b := Quotient.inductionOn₂ a b fun _ _ h c =>
    Quotient.inductionOn c fun X => PartyTensor.Restricts.tensorProd h (.refl X)
  archimedean_nat a := Quotient.inductionOn a fun X => ⟨_,X.restricts_diagonal_card⟩

/-- Monotone semiring characters on the quotient coincide with the tensor spectrum in
`SpectralGeometry`, including normalization on every full-party diagonal. -/
noncomputable def spectrumEquiv [Nonempty J] : SemiringSpectrum (TensorSemiring K J) ≃ SpectralPoint K J where
  toFun φ :=
    { toFun := fun X => φ (mk X)
      nonneg := fun X => φ.nonneg _
      map_zero := φ.map_zero
      map_one := φ.map_one
      mono := fun h => φ.mono' h
      map_tensorProd := fun X Y => φ.map_mul (mk X) (mk Y)
      map_directSum := fun X Y => φ.map_add (mk X) (mk Y)
      map_univ_diag := fun n => map_natCast φ.toRingHom n }
  invFun F :=
    { toFun := Quotient.lift F (fun _ _ h => le_antisymm (F.mono h.1) (F.mono h.2))
      map_zero' := F.map_zero
      map_one' := F.map_one
      map_mul' := fun a b => Quotient.inductionOn₂ a b F.map_tensorProd
      map_add' := fun a b => Quotient.inductionOn₂ a b F.map_directSum
      mono' := fun {a b} => Quotient.inductionOn₂ a b fun _ _ => F.mono }
  left_inv φ := by
    apply SemiringSpectrum.ext
    funext a
    exact Quotient.inductionOn a fun _ => rfl
  right_inv F := rfl

end TensorSemiring

/-- A nontrivial bipartition supplies a character of the tensor semiring. -/
instance TensorSemiring.nonempty_spectrum [Nontrivial J] :
    Nonempty (SemiringSpectrum (TensorSemiring K J)) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne J
  exact ⟨spectrumEquiv.symm (flatteningSpectralPoint {a} (singleton_nonempty a)
    ⟨b,by simpa using Ne.symm hab⟩)⟩

/-- The unconditional asymptotic restriction relation on multipartite tensors. -/
def PartyTensor.AsympRestricts [Nonempty J] (X Y : PartyTensor K J) :=
  AsympLe (TensorSemiring.mk X) (TensorSemiring.mk Y)

theorem PartyTensor.AsympRestricts.spectral_le [Nonempty J] {X Y : PartyTensor K J}
    (h : X.AsympRestricts Y) (F : SpectralPoint K J) : F X ≤ F Y :=
  h.apply_le (TensorSemiring.spectrumEquiv.symm F)

/-- Asymptotic tensor restriction is equivalent to comparison at all tensor spectral points. -/
theorem PartyTensor.asympRestricts_iff_forall_spectralPoint [Nontrivial J] (X Y : PartyTensor K J) :
    X.AsympRestricts Y ↔ ∀ F : SpectralPoint K J, F X ≤ F Y := by
  exact ⟨fun h F => h.spectral_le F,fun h => (strassen_positivstellensatz _ _).mpr
    (fun φ => h (TensorSemiring.spectrumEquiv φ))⟩

/-- A nonzero coefficient yields the scalar unit by coordinate projections and
rescaling at one site. If all coefficients vanish the tensor represents zero. -/
theorem TensorSemiring.mk_eq_zero_or_one_le [Nonempty J] (X : PartyTensor K J) :
    TensorSemiring.mk X = 0 ∨ 1 ≤ TensorSemiring.mk X := by
  classical
  by_cases h : ∃ i, X.coeff i ≠ 0
  · obtain ⟨i,hi⟩ := h
    let s : J := Classical.choice inferInstance
    right
    change PartyTensor.one.Restricts X
    refine ⟨fun j _ z => if z = i j then (if j = s then (X.coeff i)⁻¹ else 1) else 0,fun x => ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [PartyTensor.one,Finset.prod_ite_eq',hi]
    · intro y _ hy
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
      rw [Finset.prod_eq_zero (mem_univ j) (by simp [hj]),zero_mul]
    · simp
  · left
    push Not at h
    apply le_antisymm _ (StrassenSemiring.zero_le _)
    change X.Restricts PartyTensor.zero
    exact ⟨fun _ _ _ => 0, fun x => by simp [h,PartyTensor.zero]⟩

/-- Pure tensor-power restriction, with a subexponential diagonal overhead, is
characterized by all spectral points once there are at least two parties. -/
theorem PartyTensor.multAsympRestricts_iff_forall_spectralPoint [Nontrivial J] (X Y : PartyTensor K J) :
    MultAsympLe (TensorSemiring.mk X) (TensorSemiring.mk Y) ↔ ∀ F : SpectralPoint K J, F X ≤ F Y := by
  constructor
  · exact fun h F => h.apply_le (TensorSemiring.spectrumEquiv.symm F)
  intro h
  have ha := (PartyTensor.asympRestricts_iff_forall_spectralPoint X Y).mpr h
  rcases TensorSemiring.mk_eq_zero_or_one_le Y with hy | hy
  · rcases TensorSemiring.mk_eq_zero_or_one_le X with hx | hx
    · rw [hx,hy]; exact multAsympLe_of_le le_rfl
    · let φ : SemiringSpectrum (TensorSemiring K J) := Classical.choice inferInstance
      have hh := (φ.mono' hx).trans (ha.apply_le φ)
      rw [hy,map_one,map_zero] at hh
      norm_num at hh
  · exact ha.multAsympLe_of_one_le hy

end Tensors

end SOA.Quantum

#print axioms SOA.Quantum.SemiringSpectrum.isCompact_range
#print axioms SOA.Quantum.AsympLe.apply_le
#print axioms SOA.Quantum.strassen_rearrangement
#print axioms SOA.Quantum.strassen_catalytic_cancellation
#print axioms SOA.Quantum.SemiringSpectrum.nonneg_on_orderPreordering
#print axioms SOA.Quantum.StrassenSemiring.isCompact_states
#print axioms SOA.Quantum.StrassenSemiring.extreme_state_mul
#print axioms SOA.Quantum.StrassenSemiring.exists_spectrum_of_state_lt
#print axioms SOA.Quantum.StrassenSemiring.exists_state_nonpos_of_notMem
#print axioms SOA.Quantum.StrassenSemiring.spectral_le_iff_forall_pos_mem_orderPreordering
#print axioms SOA.Quantum.StrassenSemiring.spectral_le_iff_forall_pos_mem_P_alg
#print axioms SOA.Quantum.strassen_positivstellensatz
#print axioms SOA.Quantum.AsympLe.multAsympLe_of_one_le
#print axioms SOA.Quantum.StrassenSemiring.mem_P_alg_imp_asympLe
#print axioms SOA.Quantum.SemiringSpectrum.exists_extension
#print axioms SOA.Quantum.SemiringUpperFunctional.exists_dominated_spectrum
#print axioms SOA.Quantum.TensorSemiring.spectrumEquiv
#print axioms SOA.Quantum.TensorSemiring.nonempty_spectrum
#print axioms SOA.Quantum.PartyTensor.AsympRestricts.spectral_le
#print axioms SOA.Quantum.PartyTensor.asympRestricts_iff_forall_spectralPoint
#print axioms SOA.Quantum.TensorSemiring.mk_eq_zero_or_one_le
#print axioms SOA.Quantum.PartyTensor.multAsympRestricts_iff_forall_spectralPoint
