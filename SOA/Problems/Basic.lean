import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

/-!
# Basic types of the problem models

The finite types shared by the problem models under `SOA/Problems`: the fair coin, the two
places, and the four worlds of the Sailor's Child.

## Main definitions

* `Coin`: the fair coin of an experiment (`H`, `T`).
* `Side`: the two places (rooms `A`/`B`; Amsterdam/Boston).
* `World`: a coin together with an independent auxiliary `Side`.

## Main results

* `Coin.sum_eq`, `Side.sum_eq`, `World.sum_eq`: sums over these types written out.
-/

namespace SOA.Problems

/-- The fair coin of the experiment. -/
inductive Coin
  /-- Heads: one experimental observer. -/
  | H
  /-- Tails: two experimental observers. -/
  | T
  deriving DecidableEq, Repr

/-- Room `A`/`B` in Sleeping Beauty; Amsterdam/Boston in the Sailor's Child. -/
inductive Side
  /-- Room `A` / Amsterdam. -/
  | A
  /-- Room `B` / Boston. -/
  | B
  deriving DecidableEq, Repr

/-- Equivalence `Side ≃ Bool` (`A ↦ true`, `B ↦ false`). -/
def Side.equivBool : Side ≃ Bool where
  toFun | .A => true | .B => false
  invFun | true => .A | false => .B
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

instance : Primcodable Side :=
  Primcodable.ofEquiv Bool Side.equivBool

/-- A world: the coin, and Stuart's independent fair auxiliary variable
(where heads-Beauty is created / which port comes first in the guide). -/
structure World where
  /-- The coin. -/
  coin : Coin
  /-- The auxiliary fair variable: where heads-Beauty is (which port comes first). -/
  aux : Side
  deriving DecidableEq, Repr

instance instFintypeCoin : Fintype Coin := ⟨{.H, .T}, fun c => by cases c <;> simp⟩
instance instFintypeSide : Fintype Side := ⟨{.A, .B}, fun c => by cases c <;> simp⟩

instance instFintypeWorld : Fintype World :=
  ⟨{⟨.H, .A⟩, ⟨.H, .B⟩, ⟨.T, .A⟩, ⟨.T, .B⟩}, by rintro ⟨c, s⟩; cases c <;> cases s <;> simp⟩

theorem Coin.sum_eq {M : Type*} [AddCommMonoid M] (f : Coin → M) : ∑ c, f c = f .H + f .T :=
  Finset.sum_pair (by decide)

theorem Side.sum_eq {M : Type*} [AddCommMonoid M] (f : Side → M) : ∑ x, f x = f .A + f .B :=
  Finset.sum_pair (by decide)

theorem World.sum_eq {M : Type*} [AddCommMonoid M] (f : World → M) :
    ∑ w, f w = f ⟨.H, .A⟩ + f ⟨.H, .B⟩ + f ⟨.T, .A⟩ + f ⟨.T, .B⟩ := by
  rw [show (Finset.univ : Finset World) = {⟨.H, .A⟩, ⟨.H, .B⟩, ⟨.T, .A⟩, ⟨.T, .B⟩} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [add_assoc]

end SOA.Problems
