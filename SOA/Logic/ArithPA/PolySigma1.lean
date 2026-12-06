import SOA.Logic.ArithPA.PolySigma1.BnumCode
import SOA.Logic.ArithPA.DAGComplete

set_option autoImplicit false

/-!
# Polynomial Bounded Inner Necessitation for First-Order `𝗣𝗔` and `𝗜𝚺₁`

Every `𝗜𝚺₁`-provable sentence of `bpRank ≤ 8` has a standard DAG proof (`isigma1_complete_dag`),
which lifts into every model of `𝗜𝚺₁` (`boxCoreV_of_provable`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- An `𝗜𝚺₁`-provable sentence of rank at most `8` is boxed, at a standard length, in every model
of `𝗜𝚺₁`. -/
theorem boxCoreV_of_provable {σ : ArithmeticSentence} (hr : bpRank σ ≤ 8) (h : 𝗜𝚺₁ ⊢ σ) :
    ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      BoxCoreV true (k : V) (sentCode σ : V) := by
  obtain ⟨k, hk⟩ := isigma1_complete_dag hr h
  obtain ⟨P, _, hchk⟩ := (proofSearchISigma1_iff_exists k σ).mp hk
  exact ⟨dagProofLen P, fun {V} _ _ => lift_std_proof P σ hchk⟩


/-! ### Fixed `𝗣𝗔⁻`-provable universal arithmetic schemas -/

section StdSchemas

def schEqRefl : ArithmeticSentence := “∀ x, x = x”
def schEqSymm : ArithmeticSentence := “∀ x y, x = y → y = x”
def schEqTrans : ArithmeticSentence := “∀ x y z, x = y → y = z → x = z”
def schAddCong : ArithmeticSentence := “∀ a b c d, a = b → c = d → a + c = b + d”
def schMulCong : ArithmeticSentence := “∀ a b c d, a = b → c = d → a * c = b * d”
def schEqCong : ArithmeticSentence := “∀ a b c d, a = b → c = d → b = d → a = c”
def schNeqCong : ArithmeticSentence := “∀ a b c d, a = b → c = d → b ≠ d → a ≠ c”
def schLtCongRev : ArithmeticSentence := “∀ a b c d, a = b → c = d → b < d → a < c”
def schNltCong : ArithmeticSentence := “∀ a b c d, a = b → c = d → b ≮ d → a ≮ c”
def schNltCongR : ArithmeticSentence := “∀ a b c, b = c → a ≮ c → a ≮ b”
def schAddZeroL : ArithmeticSentence := “∀ x, 0 + x = x”
def schAddZeroR : ArithmeticSentence := “∀ x, x + 0 = x”
def schAddComm : ArithmeticSentence := “∀ x y, x + y = y + x”
def schOnePlusOne : ArithmeticSentence := “1 + 1 = (1 + 1) * 1”
def schSuccOdd : ArithmeticSentence :=
  “∀ m s, m + 1 = s → ((1 + 1) * m + 1) + 1 = (1 + 1) * s”
def schAddEE : ArithmeticSentence :=
  “∀ a b s, a + b = s → (1 + 1) * a + (1 + 1) * b = (1 + 1) * s”
def schAddEO : ArithmeticSentence :=
  “∀ a b s, a + b = s → (1 + 1) * a + ((1 + 1) * b + 1) = (1 + 1) * s + 1”
def schAddOE : ArithmeticSentence :=
  “∀ a b s, a + b = s → ((1 + 1) * a + 1) + (1 + 1) * b = (1 + 1) * s + 1”
def schAddOO : ArithmeticSentence :=
  “∀ a b s t, a + b = s → s + 1 = t → ((1 + 1) * a + 1) + ((1 + 1) * b + 1) = (1 + 1) * t”
def schMulZeroL : ArithmeticSentence := “∀ y, 0 * y = 0”
def schMulZeroR : ArithmeticSentence := “∀ x, x * 0 = 0”
def schMulOneR : ArithmeticSentence := “∀ x, x * 1 = x”
def schMulEven : ArithmeticSentence :=
  “∀ x q p, x * q = p → x * ((1 + 1) * q) = (1 + 1) * p”
def schMulOdd : ArithmeticSentence :=
  “∀ x q p r, x * q = p → (1 + 1) * p + x = r → x * ((1 + 1) * q + 1) = r”
def schLtOfAddSucc : ArithmeticSentence :=
  “∀ x y d s, d + 1 = s → x + s = y → x < y”
def schNeqOfLt : ArithmeticSentence := “∀ x y, x < y → x ≠ y”
def schNeqOfGt : ArithmeticSentence := “∀ x y, y < x → x ≠ y”
def schNltOfAdd : ArithmeticSentence := “∀ x y d, y + d = x → x ≮ y”
def schNltZero : ArithmeticSentence := “∀ x, x ≮ 0”
def schLtSuccSplit : ArithmeticSentence :=
  “∀ x y z, y + 1 = z → x ≮ z ∨ (x < y ∨ x = y)”

/-- Finite list of all constant `𝗣𝗔⁻`-provable universal schemas required for polynomial
binary-numeral arithmetic and bounded `SmallD0` compilation. -/
def stdSchemas : List ArithmeticSentence :=
  [ schEqRefl, schEqSymm, schEqTrans, schAddCong, schMulCong,
    schEqCong, schNeqCong, schLtCongRev, schNltCong, schNltCongR,
    schAddZeroL, schAddZeroR, schAddComm, schOnePlusOne, schSuccOdd,
    schAddEE, schAddEO, schAddOE, schAddOO,
    schMulZeroL, schMulZeroR, schMulOneR, schMulEven, schMulOdd,
    schLtOfAddSucc, schNeqOfLt, schNeqOfGt, schNltOfAdd, schNltZero, schLtSuccSplit ]

/-- Every schema `Θ ∈ stdSchemas` is provable in `𝗜𝚺₁` (in fact `𝗣𝗔⁻`) and has `bpRank Θ ≤ 4`. -/
theorem stdSchema_provable_isigma1 :
    ∀ Θ ∈ stdSchemas, 𝗜𝚺₁ ⊢ Θ ∧ bpRank Θ ≤ 4 := by
  intro Θ hΘ
  simp only [stdSchemas, List.mem_cons, List.not_mem_nil, or_false] at hΘ
  rcases hΘ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨Arithmetic.complete.{0} 𝗜𝚺₁ _ fun M _ _ => ?_, by decide⟩
  · simp [schEqRefl, models_iff]
  · simp [schEqSymm, models_iff]
  · simp [schEqTrans, models_iff]
  · simp [schAddCong, models_iff]
  · simp [schMulCong, models_iff]; intro _ _ _ h; left; exact h
  · simp [schEqCong, models_iff]
  · simp [schNeqCong, models_iff]; rintro _ _ _ rfl h; exact h
  · simp [schLtCongRev, models_iff]; rintro _ _ _ rfl h; exact h
  · simp [schNltCong, models_iff]; rintro _ _ _ rfl h; exact h
  · simp [schNltCongR, models_iff]
  · simp [schAddZeroL, models_iff]
  · simp [schAddZeroR, models_iff]
  · simp [schAddComm, models_iff]; intro x y; exact add_comm x y
  · simp [schOnePlusOne, models_iff]
  · simp [schSuccOdd, models_iff]; intro m; ring
  · simp [schAddEE, models_iff]; intro a b; ring
  · simp [schAddEO, models_iff]; intro a b; ring
  · simp [schAddOE, models_iff]; intro a b; ring
  · simp [schAddOO, models_iff]; intro a b; ring
  · simp [schMulZeroL, models_iff]
  · simp [schMulZeroR, models_iff]
  · simp [schMulOneR, models_iff]
  · simp [schMulEven, models_iff]; intro x q; ring
  · simp [schMulOdd, models_iff]; intro x q; ring
  · simp [schLtOfAddSucc, models_iff]
  · simp [schNeqOfLt, models_iff]; intro _ _ h; exact ne_of_lt h
  · simp [schNeqOfGt, models_iff]; intro _ _ h; exact ne_of_gt h
  · simp [schNltOfAdd, models_iff]; rintro _ _ _ rfl; exact le_self_add
  · simp [schNltZero, models_iff]
  · simp [schLtSuccSplit, models_iff]
    intro x y
    by_cases hlt : x < y + 1
    · right; exact lt_or_eq_of_le (le_iff_lt_succ.mpr hlt)
    · left; exact not_lt.mp hlt


/-- Every schema in `stdSchemas` is boxed, at a standard length, in every model of `𝗜𝚺₁`. -/
theorem stdSchema_box {Θ : ArithmeticSentence} (hΘ : Θ ∈ stdSchemas) :
    ∃ k : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      BoxCoreV true (k : V) (sentCode Θ : V) :=
  have h := stdSchema_provable_isigma1 Θ hΘ
  boxCoreV_of_provable (h.2.trans (by decide)) h.1

end StdSchemas

end SOA.Logic.ArithPA
