import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Computability of rational arithmetic

Unreduced signed fractions support primitive recursive comparisons and arithmetic.
Reduction by search gives computable arithmetic for Mathlib's canonical rational encoding.

## References

* Mathlib, `Rat.instEncodable` and the `Primcodable` encoding of finite products.
-/

namespace SOA.Solomonoff

open SOA.Solomonoff.Tactic

/-- An unreduced rational represented by a difference of natural numerators and a
positive denominator. All grid tests use natural arithmetic on this representation. -/
abbrev Fraction := ℕ × ℕ × ℕ

namespace Fraction

def den (q : Fraction) : ℕ := q.2.2 + 1
def val (q : Fraction) : ℚ := ((q.1 : ℚ) - q.2.1) / q.den

def plus (a b : Fraction) : Fraction :=
  (a.1*b.den + b.1*a.den, a.2.1*b.den + b.2.1*a.den, a.den*b.den - 1)
def neg (a : Fraction) : Fraction := (a.2.1, a.1, a.2.2)
def times (a b : Fraction) : Fraction :=
  (a.1*b.1 + a.2.1*b.2.1, a.1*b.2.1 + a.2.1*b.1, a.den*b.den - 1)
def leTest (a b : Fraction) : Bool :=
  decide (a.1*b.den + b.2.1*a.den ≤ b.1*a.den + a.2.1*b.den)

@[simp] theorem val_plus (a b : Fraction) : (plus a b).val = a.val + b.val := by
  have hp : 0 < a.den*b.den := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : (plus a b).den = a.den*b.den := Nat.sub_add_cancel hp
  simp only [val, hd]
  simp only [plus, Nat.cast_add, Nat.cast_mul]
  have ha : (a.den : ℚ) ≠ 0 := by unfold den; positivity
  have hb : (b.den : ℚ) ≠ 0 := by unfold den; positivity
  field_simp
  ring

@[simp] theorem val_neg (a : Fraction) : (neg a).val = -a.val := by simp [neg, val, den]; ring

@[simp] theorem val_times (a b : Fraction) : (times a b).val = a.val * b.val := by
  have hp : 0 < a.den*b.den := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : (times a b).den = a.den*b.den := Nat.sub_add_cancel hp
  simp only [val, hd]
  simp only [times, Nat.cast_add, Nat.cast_mul]
  have ha : (a.den : ℚ) ≠ 0 := by unfold den; positivity
  have hb : (b.den : ℚ) ≠ 0 := by unfold den; positivity
  field_simp
  ring

@[simp] theorem leTest_eq_true (a b : Fraction) : leTest a b = true ↔ a.val ≤ b.val := by
  have hpa : (0:ℚ) < a.den := by unfold den; positivity
  have hpb : (0:ℚ) < b.den := by unfold den; positivity
  rw [leTest, decide_eq_true_eq, val, val, div_le_div_iff₀ hpa hpb]
  constructor
  · intro h
    have hh : (a.1:ℚ)*b.den + b.2.1*a.den ≤ b.1*a.den + a.2.1*b.den := by exact_mod_cast h
    linarith
  · intro h
    have hh : (a.1:ℚ)*b.den + b.2.1*a.den ≤ b.1*a.den + a.2.1*b.den := by linarith
    exact_mod_cast hh

/-- Canonical signed numerator and denominator-minus-one of a rational. -/
def ofRat (q : ℚ) : Fraction := (q.num.toNat, (-q.num).toNat, q.den-1)

@[simp] theorem val_ofRat (q : ℚ) : (ofRat q).val = q := by
  simp only [ofRat, val, den, Nat.sub_add_cancel q.den_pos]
  rw [← Int.cast_natCast (R := ℚ), ← Int.cast_natCast (R := ℚ) ((-q.num).toNat),
    ← Int.cast_sub, Int.toNat_sub_toNat_neg, q.num_div_den]

private theorem primrec_gcd_succ : Primrec₂ fun a b : ℕ => a.gcd (b+1) := by
  let f (p : ℕ × ℕ) := Nat.findGreatest (fun k => p.1 % k = 0 ∧ (p.2+1) % k = 0) (p.2+1)
  have hf : Primrec f := by unfold f; primrec_tac
  apply hf.to₂.of_eq
  intro a b
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.gcd_le_right _ (Nat.succ_pos _),
    fun _ => ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)⟩, ?_⟩
  intro j hj _ hjd
  exact hj.not_ge (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _))
    (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hjd.1) (Nat.dvd_of_mod_eq_zero hjd.2)))

private def numParts (k : ℕ) : ℕ × ℕ :=
  if k % 2 = 0 then (k / 2, 0) else (0, k / 2 + 1)

private theorem primrec_numParts : Primrec numParts := by unfold numParts; primrec_tac

private theorem numParts_encode (z : ℤ) :
    numParts (Encodable.encode z) = (z.toNat, (-z).toNat) := by
  cases z with
  | ofNat n =>
    change numParts (2*n) = (_, _)
    simp [numParts]
  | negSucc n =>
    change numParts (2*n+1) = (0,n+1)
    simp [numParts, Nat.mul_add_div]

private theorem rat_decode_code (z : ℤ) (d : ℕ) :
    Encodable.encode (Encodable.decode (α := ℚ) (Nat.pair (Encodable.encode z) d)) =
      if 0 < d ∧ z.natAbs.Coprime d then Nat.pair (Encodable.encode z) d + 1 else 0 := by
  rw [Rat.instEncodable, Encodable.decode_ofEquiv, Encodable.decode_sigma_val]
  simp only [Nat.unpair_pair, Encodable.encodek, Option.bind_some]
  have hd : Encodable.decode (α := {j : ℕ // 0 < j ∧ z.natAbs.Coprime j}) d =
      if h : 0 < d ∧ z.natAbs.Coprime d then some ⟨d,h⟩ else none := rfl
  rw [hd]
  split <;> rfl

/-- Primitive recursiveness of Mathlib's numerator-and-denominator coding of rationals. -/
instance : Primcodable ℚ where
  toEncodable := Rat.instEncodable
  prim := by
    let valid (n : ℕ) := 0 < n.unpair.2 ∧
      ((numParts n.unpair.1).1 + (numParts n.unpair.1).2).gcd (n.unpair.2-1+1) = 1
    have h : Primrec fun n => if valid n then n+1 else 0 := by
      unfold valid
      primrec_tac [primrec_gcd_succ, primrec_numParts]
    apply Primrec.nat_iff.mp (h.of_eq ?_)
    intro n
    obtain ⟨⟨k,d⟩,rfl⟩ := Nat.pairEquiv.surjective n
    obtain ⟨z,hz⟩ := Equiv.intEquivNat.surjective k
    change Encodable.encode z = k at hz
    subst k
    change _ = Encodable.encode (Encodable.decode (α := ℚ) (Nat.pair (Encodable.encode z) d))
    rw [rat_decode_code]
    simp only [valid, Nat.pairEquiv_apply]
    cases d <;> simp [Nat.Coprime, numParts_encode, Int.toNat_add_toNat_neg_eq_natAbs]

theorem primrec_ofRat : Primrec ofRat := by
  let f (n : ℕ) : Fraction := ((numParts n.unpair.1).1, (numParts n.unpair.1).2, n.unpair.2-1)
  have hf : Primrec f := by unfold f; primrec_tac [primrec_numParts]
  apply (hf.comp Primrec.encode).of_eq
  intro q
  change f (Nat.pair (Encodable.encode q.num) q.den) = ofRat q
  simp [f, ofRat, numParts_encode]

/-- Conversion of an unreduced fraction to its rational value is computable, including
for redundant signed numerators. Search recognizes the unique reduced value by cross-products. -/
theorem computable_val : Computable val := by
  let candidate (n : ℕ) := (Encodable.decode (α := ℚ) n).getD 0
  have hc : Computable candidate := by unfold candidate; computable_tac
  let ok (f : Fraction) (n : ℕ) := f.leTest (ofRat (candidate n)) && (ofRat (candidate n)).leTest f
  have ht : Computable₂ ok := by
    have hle : Primrec₂ leTest := by unfold leTest den; primrec_tac
    unfold ok
    computable_tac [hle.to_comp, primrec_ofRat.to_comp]
  have iff_ok (f n) : ok f n = true ↔ candidate n = f.val := by
    simp only [ok, Bool.and_eq_true, leTest_eq_true, val_ofRat]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩
  have ex (f : Fraction) : ∃ n, ok f n = true :=
    ⟨Encodable.encode f.val, (iff_ok ..).mpr (by simp [candidate])⟩
  have hs := Computable.find (P := fun f n => ok f n = true)
    (Computable.computablePred (by
      simpa only [Bool.decide_eq_true] using
        (show Computable (fun a : Fraction × ℕ => ok a.1 a.2) from ht))) ex
  exact (hc.comp hs).of_eq fun f => (iff_ok ..).mp (Nat.find_spec (ex f))

theorem computable_add : Computable₂ ((·+·) : ℚ → ℚ → ℚ) := by
  have h : Primrec₂ plus := by unfold plus den; primrec_tac
  exact (computable_val.comp (h.comp (primrec_ofRat.comp Primrec.fst)
    (primrec_ofRat.comp Primrec.snd)).to_comp).of_eq fun _ => by simp

theorem computable_neg : Computable (fun a : ℚ => -a) := by
  have h : Primrec neg := by unfold neg; primrec_tac
  exact (computable_val.comp (h.comp primrec_ofRat).to_comp).of_eq fun a => by simp

theorem computable_mul : Computable₂ ((·*·) : ℚ → ℚ → ℚ) := by
  have h : Primrec₂ times := by unfold times den; primrec_tac
  exact (computable_val.comp (h.comp (primrec_ofRat.comp Primrec.fst)
    (primrec_ofRat.comp Primrec.snd)).to_comp).of_eq fun _ => by simp

theorem primrec_le : PrimrecRel ((·≤·) : ℚ → ℚ → Prop) := by
  have h : Primrec₂ leTest := by unfold leTest den; primrec_tac
  exact ((Primrec.eq.comp (h.comp (primrec_ofRat.comp Primrec.fst)
    (primrec_ofRat.comp Primrec.snd)) (Primrec.const true))).of_eq fun _ => by simp
theorem computable_natCast : Computable (fun n : ℕ => (n:ℚ)) := by
  have h : Primrec (fun n : ℕ => (n,0,0) : ℕ → Fraction) := by primrec_tac
  exact (computable_val.comp h.to_comp).of_eq fun n => by simp [val, den]

theorem computable_inv : Computable (fun a : ℚ => a⁻¹) := by
  let candidate (n : ℕ) := (Encodable.decode (α := ℚ) n).getD 0
  have hc : Computable candidate := by unfold candidate; computable_tac
  let ok (a : ℚ) (n : ℕ) := if a=0 then candidate n=0 else a*candidate n=1
  let : DecidableRel ok := fun _ _ => by unfold ok; split <;> infer_instance
  have hiff (a n) : ok a n ↔ candidate n = a⁻¹ := by
    by_cases ha : a=0
    · simp [ok,ha]
    · simp only [ok, ha, ↓reduceIte]
      constructor
      · intro h
        field_simp
        linarith [h]
      · intro h
        rw [h, mul_inv_cancel₀ ha]
  have ex (a : ℚ) : ∃ n, ok a n := ⟨Encodable.encode a⁻¹, (hiff ..).mpr (by simp [candidate])⟩
  have htest : ComputablePred (fun x : ℚ × ℕ => ok x.1 x.2) := by
    apply Computable.computablePred
    have h : Computable fun x : ℚ × ℕ =>
        if x.1=0 then decide (candidate x.2=0) else decide (x.1*candidate x.2=1) := by
      computable_tac [computable_mul]
    apply h.of_eq
    intro x
    by_cases ha : x.1=0 <;> simp [ha, ok]
  exact (hc.comp (Computable.find htest ex)).of_eq fun a => (hiff ..).mp (Nat.find_spec (ex a))

end Fraction

end SOA.Solomonoff

#print axioms SOA.Solomonoff.Fraction.primrec_ofRat
#print axioms SOA.Solomonoff.Fraction.computable_val
#print axioms SOA.Solomonoff.Fraction.computable_add
#print axioms SOA.Solomonoff.Fraction.computable_neg
#print axioms SOA.Solomonoff.Fraction.computable_mul
#print axioms SOA.Solomonoff.Fraction.primrec_le
#print axioms SOA.Solomonoff.Fraction.computable_natCast
#print axioms SOA.Solomonoff.Fraction.computable_inv
