import SOA.Problems.Basic
import SOA.Solomonoff.Coding
import SOA.Stream.Semimeasure

/-!
# Mixtures of content-test bridges under a universal prior over tests

Armstrong (`source/post.md` §1.6–1.9) says an SOA agent is a halfer as incubator Sleeping Beauty
and a thirder as the Sailor's Child, because the children have "very distinct experiences"
before either validates the setup, while the two Beauties are related by a map of low Kolmogorov
complexity (§1.8, condition 4). This file studies one family of bridges, uniform selection
among the observers whose life passes a content test, with tests priced by their description
cost, and proves what that family does. It does not settle whether the two problems come apart
(see *What this does and does not show*).

## The model

* **Lives are stochastic streams** (`Scenario`). A finite probability space `Ω` (law `μ`) draws
  the complete lives `subject ω A`, `subject ω B` of the two experimental subjects and
  `other ω i` of the bystanders. Nothing relates the lives of `A`, `B` and the bystanders: they
  may branch, share prefixes or be independent. The coin (`SOA.Problems.World`) decides only
  which subjects exist; bystanders always exist.
* **Bridges are content tests.** A test is a program `e : Code`; it accepts a life when it
  halts on it with output `0` (`Accepts`), so the tests are all recursively enumerable classes
  of lives. The bridge of `e` selects uniformly among the observers of the world whose life `e`
  accepts and outputs the selected stream; it outputs nothing if nobody is accepted
  (`selMass`). A test accepting only `A` acts as the address bridge (SIA), a test accepting both
  subjects and nobody else as the census bridge (SSA over the subjects).
* **Weights are description costs**: `testWeight U e = 2^{-KU U e}` for a universal monotone
  machine `U` on programs. The mass-level results hold for every `Invariant` weighting, which
  includes `2^{-KP}` for an optimal prefix machine (`invariant_twoPowNeg_KP`).
* The mixture of all bridges is a semimeasure on streams (`isSemimeasure_streamWeight`), and
  `cred` is the posterior of heads given a history (`cred_eq`).

The credence results are for evidence `h` that only subject `A` can have (`Exclusive`), except
`lateBeauty_cred_before_eq_third`.

## Results

* `third_le_cred_and_cred_le_half`: the credence is in `[1/3, 1/2]`.
* `tailsMass_add_pairMass`, `cred_le_iff_pairMass_le`: the tails mass is twice the heads mass
  minus the *pair mass*, the mass of the tests that accept both subjects, discounted by the
  bystanders they also accept. So `cred = 1/(3 - s)` with `s = pairMass / headsMass`.
  `cred_le_iff_pairMass_le` is this identity rearranged: it restates a bound on the credence, it
  is not an independent hypothesis, and nothing here bounds `pairMass` above by a complexity.
* **Upper bounds on description cost are theorems.**
  `exists_inv_le_cred_of_subjectClass`: a computable class that contains the lives of both
  subjects and of no bystander has a test of some complexity `c`, and then
  `cred ≥ 1/(3 - 2^{-c})` in every such scenario, whatever the history, the law of the lives and
  the number of bystanders. `exists_inv_le_cred_of_class`: a computable class containing `B`'s
  lives gives `cred ≥ 1/(3 - 2·2^{-c}/((m+1)(m+2)))` with `m` bystanders, by transforming every
  test (`gate`, `Universal.KU_map_le`). In particular nobody is exactly a thirder
  (`third_lt_cred`; the margin is `2·2^{-c}/((m+1)(m+2))` from the accept-everything test, which
  with no bystanders is the census over the subjects). `exists_cred_le_of_label`: a computable
  class containing `A`'s lives and none of `B`'s gives `cred ≤ 1/(2 + 2^{-c})`.
* **Early-label Beauty** (`earlyBeauty_cred`): the room label gives both classes at constant
  cost, so her credence is strictly between `1/3` and `1/2` for every universal machine on
  tests. The margins `2^{-c₁}`, `2^{-c₂}` are machine constants with no bound proved, so this
  refutes "exactly `1/2`", not "`1/2` up to a small error".
* **Late-label Beauty** (`lateBeauty_cred_after`, `lateBeauty_cred_before_eq_third`): after the
  label the same interval holds. Before the label, with evidence both copies share, the mixture
  still contains thirder bridges, because tests read complete lives: the test "my label will be
  `0`" is silent in the heads world where only `B` exists, and alone gives `1/3`.
* **Counting in a crowd** (`sum_pairMass_crowd_le`, `exists_crowd_cred_le`): if subject `B` is
  one of a pool of `m + 1` observers, the pair masses of the `m + 1` candidates add up to at most
  one tails mass, so some candidate has `cred ≤ 1/(3 - 2/(m+1))` (no content for `m ≤ 1`). The
  candidate is the one of least pair mass, chosen after the fact and depending on the weights;
  nothing is proved for a named candidate.
* **Marked pair against unmarked crowd member** (`exists_crowd_cred_lt_cred`,
  `unmarkedCrowd_cred_lt_earlyBeauty_cred`): a scenario with a cheap class for the pair has
  strictly larger credence in heads than some candidate of any large enough crowd.

## What this does and does not show

In content-test mixtures the credence is `1/(3 - s)`; a cheap decidable class containing exactly
the pair of subjects bounds `s` below, at any history length; in a crowd some member has small
`s`. The comparison is between a *marked pair* and an *unmarked crowd member*. It is not a
comparison between Sleeping Beauty and the Sailor's Child:

* `markedSailor_same_interval`: two children with unrelated experiences whose lives share a
  cheap mark get the same interval, with the same constants, as early-label Beauty.
* `beautyCrowd_cred`: the crowd bound holds verbatim for early-label Beauty whose possible copy
  is one of `m + 1` labelled rooms.
* `beautyCrowd_cred_lt_markedSailor_cred`: with the roles exchanged, some crowd Beauty has
  strictly less credence in heads than the marked Sailor's child.
* `unmarkedCrowd_sCred_eq_earlyBeauty`, `unmarkedCrowd_sCred_census`: with the stream-blind
  address bridge and the stream-blind census over the two subjects in the mixture, at any
  weights, every member of every crowd has exactly early-label Beauty's credence, and the census
  alone gives `1/2`. The counting theorem is a fact about content tests, not about bridges.

No map between the subjects' histories is in the model, so Armstrong's condition 4 of §1.8 is
not represented; the criterion here is a shared decidable mark.

## Scope

The bridges are the uniform-selection bridges of content tests; bridges that address an
observer by something other than the content of the life, or select non-uniformly, are not in
the mixture. **The crowd results depend on world-independent pricing**: a test is priced by
`KU` of its code alone, so the pair of subjects must be recognised by content at a price that
does not see the world, although a `Scenario` itself designates the two subjects and the census
over them is a constant-size program given the world (`sSel`). `U` is a machine on tests,
unrelated to the machine of the observation stream. The mixture is a stream semimeasure but is
not derived here as a part of `M U` for a stream machine `U`. Tests read complete lives. The
world prior is fixed; nothing about validating a world model is modelled, and the constants do
not depend on the history. Apart from `lateBeauty_cred_before_eq_third`, nothing is proved for
evidence that another observer could share.

References: S. Armstrong, *The Stream of Observations Assumption* (`source/post.md`), §1.4–1.9,
and his replies to V. Kosoy in `source/comments.md`; R. Neal (2006) for the Sailor's Child.
-/

open scoped ENNReal
open Nat.Partrec (Code)
open Encodable Finset

namespace SOA.Problems.ContentTestMixture

open SOA.Solomonoff

variable {α : Type} [Primcodable α]

/-! ### Content tests -/

/-- A content test is a program `e`; it *accepts* the life `x` when it halts on `x` with output
`0`. Rejection and divergence are not distinguished, so the tests are exactly the recursively
enumerable sets of lives. -/
def Accepts (e : Code) (x : List α) : Prop := e.eval (encode x) = Part.some 0

/-- `gate c₀ cf e` runs the flag program `cf`; on flag `0` it answers as `c₀`, on flag `1` it
answers as `e` (provided `c₀` halts). -/
def gate (c₀ cf e : Code) : Code :=
  Code.comp (Code.prec c₀ (Code.comp e Code.left)) (Code.pair Code.id cf)

/-- Different tests give different gated tests. -/
theorem gate_injective (c₀ cf : Code) : Function.Injective (gate c₀ cf) := by
  intro e e' h
  simpa [gate] using h

/-- Gating is a computable transformation of programs. -/
theorem computable_gate (c₀ cf : Code) : Computable (gate c₀ cf) :=
  (Code.primrec₂_comp.comp
    (Code.primrec₂_prec.comp (Primrec.const c₀)
      (Code.primrec₂_comp.comp Primrec.id (Primrec.const Code.left)))
    (Primrec.const (Code.pair Code.id cf))).to_comp

theorem eval_pair_id {cf : Code} {n v : ℕ} (h : cf.eval n = Part.some v) :
    (Code.pair Code.id cf).eval n = Part.some (Nat.pair n v) := by
  simp [Code.eval, Code.eval_id, h, Seq.seq]

theorem eval_gate_zero {c₀ cf e : Code} {n : ℕ} (h : cf.eval n = Part.some 0) :
    (gate c₀ cf e).eval n = c₀.eval n := by
  have hg : (gate c₀ cf e).eval n = (Code.pair Code.id cf).eval n >>=
      (Code.prec c₀ (Code.comp e Code.left)).eval := rfl
  rw [hg, eval_pair_id h]
  simp [Code.eval]

theorem eval_gate_one {c₀ cf e : Code} {n v : ℕ} (h : cf.eval n = Part.some 1)
    (h0 : c₀.eval n = Part.some v) : (gate c₀ cf e).eval n = e.eval n := by
  have hg : (gate c₀ cf e).eval n = (Code.pair Code.id cf).eval n >>=
      (Code.prec c₀ (Code.comp e Code.left)).eval := rfl
  rw [hg, eval_pair_id h]
  simp only [Code.eval, PFun.coe_val, Nat.unpair_pair, Part.bind_eq_bind, Part.bind_some,
    Nat.unpaired, h0, Nat.rec_one]
  exact Part.bind_some _ _

theorem eval_zero (n : ℕ) : Code.zero.eval n = Part.some 0 := rfl

/-- A computable Boolean function on lives, followed by any `v : Bool → ℕ`, has a code. -/
theorem exists_flagCode {b : List α → Bool} (hb : Computable b) (v : Bool → ℕ) :
    ∃ cf : Code, ∀ x, cf.eval (encode x) = Part.some (v (b x)) := by
  have hf : Computable fun x => v (b x) := (Primrec.dom_finite v).to_comp.comp hb
  obtain ⟨c, hc⟩ := Code.exists_code.1 hf
  exact ⟨c, fun x => by simp [hc]⟩

/-- **Disjunction with a decidable class costs a transformation of codes.** -/
theorem exists_orCode {b : List α → Bool} (hb : Computable b) :
    ∃ cf : Code, ∀ (e : Code) (x : List α),
      Accepts (gate Code.zero cf e) x ↔ (b x = true ∨ Accepts e x) := by
  obtain ⟨cf, hcf⟩ := exists_flagCode hb fun t => bif t then 0 else 1
  refine ⟨cf, fun e x => ?_⟩
  cases hbx : b x
  · have h1 : cf.eval (encode x) = Part.some 1 := by simpa [hbx] using hcf x
    simp [Accepts, eval_gate_one h1 (eval_zero _)]
  · have h0 : cf.eval (encode x) = Part.some 0 := by simpa [hbx] using hcf x
    simp [Accepts, eval_gate_zero h0, eval_zero]

/-- **Conjunction with a decidable class costs a transformation of codes.** -/
theorem exists_andCode {b : List α → Bool} (hb : Computable b) :
    ∃ cf : Code, ∀ (e : Code) (x : List α),
      Accepts (gate (Code.const 1) cf e) x ↔ (b x = true ∧ Accepts e x) := by
  obtain ⟨cf, hcf⟩ := exists_flagCode hb fun t => bif t then 1 else 0
  refine ⟨cf, fun e x => ?_⟩
  cases hbx : b x
  · have h0 : cf.eval (encode x) = Part.some 0 := by simpa [hbx] using hcf x
    simp [Accepts, eval_gate_zero h0, Code.eval_const]
  · have h1 : cf.eval (encode x) = Part.some 1 := by simpa [hbx] using hcf x
    simp [Accepts, eval_gate_one h1 (Code.eval_const 1 _)]

/-! ### Weights -/

/-- A weighting of tests is *invariant* when a computable transformation of tests loses at most
a constant factor. -/
def Invariant (wt : Code → ℝ≥0∞) : Prop :=
  ∀ g : Code → Code, Computable g → ∃ c : ℕ, ∀ e, 2⁻¹ ^ c * wt e ≤ wt (g e)

/-- The universal prior on tests: `2^{-K(e)}`. -/
noncomputable def testWeight (U : MonoMachine Code) (e : Code) : ℝ≥0∞ := twoPowNeg (KU U e)

theorem invariant_testWeight {U : MonoMachine Code} (hU : Universal U) :
    Invariant (testWeight U) := by
  intro g hg
  obtain ⟨c, hc⟩ := hU.KU_map_le (U := U) g hg
  refine ⟨c, fun e => ?_⟩
  calc 2⁻¹ ^ c * testWeight U e = twoPowNeg (KU U e + c) := by
        rw [twoPowNeg_add, twoPowNeg_coe, mul_comm, testWeight]
    _ ≤ testWeight U (g e) := twoPowNeg_antitone (hc e)

theorem invariant_twoPowNeg_KP {V : PrefixMachine Code} (hV : V.Optimal) :
    Invariant fun e => twoPowNeg (V.KP e) := by
  obtain ⟨U, hU⟩ := exists_universal (α := Code)
  obtain ⟨c₁, h₁⟩ := hU.KP_le_KU_and_KU_le_KP hV
  intro g hg
  obtain ⟨c, hc⟩ := hU.KU_map_le (U := U) g hg
  refine ⟨c₁ + c + c₁, fun e => ?_⟩
  have hle : V.KP (g e) ≤ V.KP e + ((c₁ + c + c₁ : ℕ) : ℕ∞) :=
    calc V.KP (g e) ≤ KU U (g e) + c₁ := (h₁ _).1
      _ ≤ KU U e + c + c₁ := by gcongr; exact hc e
      _ ≤ V.KP e + c₁ + c + c₁ := by gcongr; exact (h₁ _).2
      _ = _ := by push_cast; ring
  calc 2⁻¹ ^ (c₁ + c + c₁) * twoPowNeg (V.KP e)
      = twoPowNeg (V.KP e + ((c₁ + c + c₁ : ℕ) : ℕ∞)) := by rw [twoPowNeg_add, twoPowNeg_coe, mul_comm]
    _ ≤ _ := twoPowNeg_antitone hle

/-! ### Arithmetic in `ℝ≥0∞` -/

theorem two_mul_four_inv : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem four_inv_add_four_inv : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, two_mul_four_inv]

theorem four_inv_mul_two : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
  rw [mul_comm, two_mul_four_inv]

/-- `1/(n+2) + 1/((n+1)(n+2)) = 1/(n+1)`. -/
theorem inv_add_inv_mul (n : ℕ) :
    (((n + 2 : ℕ) : ℝ≥0∞))⁻¹ + ((((n + 1) * (n + 2) : ℕ) : ℝ≥0∞))⁻¹ = (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  have h1 : (((n + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (((n + 2 : ℕ) : ℝ≥0∞)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have h1' : (((n + 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h2' : (((n + 2 : ℕ) : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : ((n + 2 : ℕ) : ℝ≥0∞) = ((n + 1 : ℕ) : ℝ≥0∞) + 1 := by push_cast; ring
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl h1) (Or.inl h1')]
  calc (((n + 2 : ℕ) : ℝ≥0∞))⁻¹ + (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * (((n + 2 : ℕ) : ℝ≥0∞))⁻¹
      = (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * ((((n + 1 : ℕ) : ℝ≥0∞) + 1) * (((n + 2 : ℕ) : ℝ≥0∞))⁻¹) := by
        rw [add_mul, one_mul, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel h1 h1', one_mul]
    _ = (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
        rw [← hsum, ENNReal.mul_inv_cancel h2 h2', mul_one]

theorem inv_succ_le_two_mul (n : ℕ) :
    (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ 2 * (((n + 2 : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [← inv_add_inv_mul, two_mul]
  gcongr
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)

/-- Credence bounds from mass bounds: lower. -/
theorem inv_sub_le_div {H T k : ℝ≥0∞} (hH0 : H ≠ 0) (hH : H ≠ ⊤) (hk : k ≤ 2)
    (h : T + k * H ≤ 2 * H) : (3 - k)⁻¹ ≤ H / (H + T) := by
  have hkT : k ≠ ⊤ := ne_top_of_le_ne_top (by simp) hk
  have h3 : (3 : ℝ≥0∞) - k ≠ 0 := by
    rw [Ne, tsub_eq_zero_iff_le, not_le]
    exact lt_of_le_of_lt hk (by norm_num)
  have h3' : (3 : ℝ≥0∞) - k ≠ ⊤ := ne_top_of_le_ne_top (by simp) tsub_le_self
  have hle : H + T ≤ (3 - k) * H := by
    rw [ENNReal.sub_mul fun _ _ => hH]
    refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top hkT hH) ?_
    calc H + T + k * H = H + (T + k * H) := add_assoc _ _ _
      _ ≤ H + 2 * H := by gcongr
      _ = 3 * H := by ring
  rw [ENNReal.le_div_iff_mul_le (Or.inr hH0) (Or.inr hH)]
  calc (3 - k)⁻¹ * (H + T) ≤ (3 - k)⁻¹ * ((3 - k) * H) := by gcongr
    _ = H := by rw [← mul_assoc, ENNReal.inv_mul_cancel h3 h3', one_mul]

/-- Credence bounds from mass bounds: upper. -/
theorem div_le_inv_add {H T k : ℝ≥0∞} (hk : k ≠ ⊤) (h : (1 + k) * H ≤ T) :
    H / (H + T) ≤ (2 + k)⁻¹ := by
  have h2 : (2 : ℝ≥0∞) + k ≠ 0 := by simp
  have h2' : (2 : ℝ≥0∞) + k ≠ ⊤ := by simp [hk]
  rw [ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.inv_ne_top.2 h2))
    (Or.inr (ENNReal.inv_ne_zero.2 h2'))]
  calc H = (2 + k)⁻¹ * ((2 + k) * H) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2 h2', one_mul]
    _ ≤ (2 + k)⁻¹ * (H + T) := by
        gcongr
        calc (2 + k) * H = H + (1 + k) * H := by ring
          _ ≤ H + T := by gcongr

/-- The credence is at most `1/(3 - ε)` exactly when the tails mass is at least `(2 - ε)` times
the heads mass. -/
theorem div_le_inv_sub_iff {H T ε : ℝ≥0∞} (hH : H ≠ ⊤) (hε : ε ≤ 2) :
    H / (H + T) ≤ (3 - ε)⁻¹ ↔ (2 - ε) * H ≤ T := by
  have h3 : (3 : ℝ≥0∞) - ε ≠ 0 := by
    rw [Ne, tsub_eq_zero_iff_le, not_le]
    exact lt_of_le_of_lt hε (by norm_num)
  have h3' : (3 : ℝ≥0∞) - ε ≠ ⊤ := ne_top_of_le_ne_top (by simp) tsub_le_self
  have h32 : (3 : ℝ≥0∞) - ε = 1 + (2 - ε) := by
    rw [← (ENNReal.cancel_of_ne (ne_top_of_le_ne_top (by simp) hε)).add_tsub_assoc_of_le hε]
    norm_num
  rw [ENNReal.div_le_iff_le_mul (Or.inr (ENNReal.inv_ne_top.2 h3))
      (Or.inr (ENNReal.inv_ne_zero.2 h3')),
    ← ENNReal.mul_le_iff_le_inv h3 h3', h32, add_mul, one_mul]
  exact ENNReal.add_le_add_iff_left hH

/-! ### Scenarios -/

/-- An incubator-type scenario with stochastic lives. `Ω` is the randomness of the lives, with
law `μ`; the two experimental subjects (`Side.A`, `Side.B`) live `subject ω s`; the bystanders,
indexed by `ι`, live `other ω i` and exist in every world. The coin and the auxiliary variable
(`SOA.Problems.World`) decide only which subjects exist. -/
structure Scenario (α : Type) where
  /-- The randomness of the lives. -/
  Ω : Type
  /-- There are finitely many outcomes. -/
  [fintypeΩ : Fintype Ω]
  /-- The law of the lives. -/
  μ : Ω → ℝ≥0∞
  /-- The law is a probability distribution. -/
  sum_μ : ∑ ω, μ ω = 1
  /-- The bystanders. -/
  ι : Type
  /-- There are finitely many bystanders. -/
  [fintypeι : Fintype ι]
  /-- The life of the experimental subject at each place. -/
  subject : Ω → Side → List α
  /-- The lives of the bystanders. -/
  other : Ω → ι → List α

attribute [instance] Scenario.fintypeΩ Scenario.fintypeι

namespace Scenario

variable (S : Scenario α)

/-- The observers of a scenario: the two subjects and the bystanders. -/
abbrev Person : Type := Side ⊕ S.ι

/-- Who exists: on heads only the subject at the place `w.aux`, on tails both; bystanders
always. -/
def Present (w : World) : S.Person → Prop
  | .inl s => w.coin = .T ∨ w.aux = s
  | .inr _ => True

/-- The life of an observer. -/
def life (ω : S.Ω) : S.Person → List α := Sum.elim (S.subject ω) (S.other ω)

section Defs

open Classical

/-- The observers of the world `w` whose life the test `e` accepts. -/
noncomputable def passers (e : Code) (w : World) (ω : S.Ω) : Finset S.Person :=
  univ.filter fun p => S.Present w p ∧ Accepts e (S.life ω p)

/-- The bridge of the test `e` simulates the world, selects uniformly among the observers whose
life `e` accepts, and outputs the selected observer's stream (it outputs nothing when nobody is
accepted). `selMass e w ω h` is the probability that the output begins with `h`. -/
noncomputable def selMass (e : Code) (w : World) (ω : S.Ω) (h : List α) : ℝ≥0∞ :=
  (#((S.passers e w ω).filter fun p => h <+: S.life ω p) : ℝ≥0∞) / #(S.passers e w ω)

/-- The number of bystanders accepted by `e`. -/
noncomputable def crowd (e : Code) (ω : S.Ω) : ℕ := #(univ.filter fun i => Accepts e (S.other ω i))

/-- Subject `A`'s life begins with `h` and is accepted by `e`. -/
def Own (e : Code) (h : List α) (ω : S.Ω) : Prop :=
  h <+: S.subject ω .A ∧ Accepts e (S.subject ω .A)

/-- Selection mass in the heads world where `A` exists, for evidence exclusive to `A`. -/
noncomputable def selHeads (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω then (((S.crowd e ω + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0

/-- Selection mass in a tails world, for evidence exclusive to `A`. -/
noncomputable def selTails (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω then
    if Accepts e (S.subject ω .B) then (((S.crowd e ω + 2 : ℕ) : ℝ≥0∞))⁻¹
    else (((S.crowd e ω + 1 : ℕ) : ℝ≥0∞))⁻¹
  else 0

/-- What a test that accepts both subjects loses on tails. -/
noncomputable def pairPart (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω ∧ Accepts e (S.subject ω .B) then
    ((((S.crowd e ω + 1) * (S.crowd e ω + 2) : ℕ) : ℝ≥0∞))⁻¹
  else 0

/-- The selection mass of a test that rejects subject `B`. -/
noncomputable def soloPart (e : Code) (h : List α) (ω : S.Ω) : ℝ≥0∞ :=
  if S.Own e h ω ∧ ¬Accepts e (S.subject ω .B) then (((S.crowd e ω + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0

end Defs

/-- The stream weight of the history `h` in the world `w` under the bridge of the test `e`. -/
noncomputable def rho (e : Code) (w : World) (h : List α) : ℝ≥0∞ :=
  4⁻¹ * ∑ ω, S.μ ω * S.selMass e w ω h

/-- The mixture of all test bridges, with weights `wt`. -/
noncomputable def mass (wt : Code → ℝ≥0∞) (w : World) (h : List α) : ℝ≥0∞ :=
  ∑' e, wt e * S.rho e w h

/-- The mixture weight of `h` on heads. -/
noncomputable def headsMass (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  S.mass wt ⟨.H, .A⟩ h + S.mass wt ⟨.H, .B⟩ h

/-- The mixture weight of `h` on tails. -/
noncomputable def tailsMass (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  S.mass wt ⟨.T, .A⟩ h + S.mass wt ⟨.T, .B⟩ h

/-- The mixture's credence in heads after the history `h`. -/
noncomputable def cred (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  S.headsMass wt h / (S.headsMass wt h + S.tailsMass wt h)

/-- The evidence `h` is exclusive to subject `A`: no life of subject `B` or of a bystander
begins with it. -/
def Exclusive (h : List α) : Prop :=
  ∀ ω, ¬h <+: S.subject ω .B ∧ ∀ i, ¬h <+: S.other ω i

/-- `agg wt F = Σ_e wt(e) Σ_ω μ(ω) F(e, ω)`. -/
noncomputable def agg (wt : Code → ℝ≥0∞) (F : Code → S.Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' e, wt e * ∑ ω, S.μ ω * F e ω

/-- The mixture weight lost on tails by the tests that accept both subjects. -/
noncomputable def pairMass (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  2⁻¹ * S.agg wt fun e ω => S.pairPart e h ω

variable {S} {wt : Code → ℝ≥0∞} {h : List α} {e : Code} {ω : S.Ω}

/-! ### Counting -/

omit [Primcodable α] in
theorem card_filter_person (P : S.Person → Prop) [DecidablePred P] :
    #(univ.filter P) = (if P (.inl .A) then 1 else 0) + (if P (.inl .B) then 1 else 0) +
      #(univ.filter fun i : S.ι => P (.inr i)) := by
  simp only [card_filter, Fintype.sum_sum_type, Side.sum_eq]

section Counting

open Classical

theorem card_passers (e : Code) (w : World) (ω : S.Ω) : #(S.passers e w ω) =
    (if (w.coin = .T ∨ w.aux = .A) ∧ Accepts e (S.subject ω .A) then 1 else 0) +
      (if (w.coin = .T ∨ w.aux = .B) ∧ Accepts e (S.subject ω .B) then 1 else 0) +
        S.crowd e ω := by
  rw [passers, card_filter_person, crowd]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)) ?_
  · simp [Present, life]
  · simp [Present, life]
  · congr 1
    ext i
    simp [Present, life]

theorem card_hits (hex : S.Exclusive h) (e : Code) (w : World) (ω : S.Ω) :
    #((S.passers e w ω).filter fun p => h <+: S.life ω p) =
      if (w.coin = .T ∨ w.aux = .A) ∧ S.Own e h ω then 1 else 0 := by
  have hB := (hex ω).1
  have hO := (hex ω).2
  rw [passers, filter_filter, card_filter_person]
  have h0 : #(univ.filter fun i : S.ι => (S.Present w (.inr i) ∧ Accepts e (S.life ω (.inr i))) ∧
      h <+: S.life ω (.inr i)) = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun i _ hi => hO i hi.2
  have hB' : ¬((S.Present w (.inl .B) ∧ Accepts e (S.life ω (.inl .B))) ∧
      h <+: S.life ω (.inl .B)) := fun hi => hB hi.2
  simp only [h0, hB', ↓reduceIte, add_zero]
  refine if_congr ?_ rfl rfl
  simp only [Present, life, Own, Sum.elim_inl]
  tauto

theorem selMass_headsA (hex : S.Exclusive h) :
    S.selMass e ⟨.H, .A⟩ ω h = S.selHeads e h ω := by
  rw [selMass, card_hits hex, card_passers, selHeads]
  by_cases ho : S.Own e h ω
  · simp [ho, ho.2, add_comm]
  · simp [ho]

theorem selMass_headsB (hex : S.Exclusive h) : S.selMass e ⟨.H, .B⟩ ω h = 0 := by
  rw [selMass, card_hits hex]
  simp

theorem selMass_tails (hex : S.Exclusive h) (s : Side) :
    S.selMass e ⟨.T, s⟩ ω h = S.selTails e h ω := by
  rw [selMass, card_hits hex, card_passers, selTails]
  by_cases ho : S.Own e h ω
  · by_cases hb : Accepts e (S.subject ω .B)
    · simp [ho, ho.2, hb, add_comm]
    · simp [ho, ho.2, hb, add_comm]
  · simp [ho]

end Counting

/-! ### Pointwise comparisons -/

section Pointwise

open Classical

theorem selTails_add_pairPart (e : Code) (h : List α) (ω : S.Ω) :
    S.selTails e h ω + S.pairPart e h ω = S.selHeads e h ω := by
  unfold selTails pairPart selHeads
  by_cases ho : S.Own e h ω
  · by_cases hb : Accepts e (S.subject ω .B)
    · simp only [ho, hb, and_self, ↓reduceIte]
      exact inv_add_inv_mul _
    · simp [ho, hb]
  · simp [ho]

theorem selHeads_add_soloPart_le (e : Code) (h : List α) (ω : S.Ω) :
    S.selHeads e h ω + S.soloPart e h ω ≤ 2 * S.selTails e h ω := by
  unfold selTails soloPart selHeads
  by_cases ho : S.Own e h ω
  · by_cases hb : Accepts e (S.subject ω .B)
    · simp only [ho, hb, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      exact inv_succ_le_two_mul _
    · simp only [ho, hb, not_false_eq_true, and_self, ↓reduceIte]
      exact (two_mul _).symm.le
  · simp [ho]

theorem selHeads_le_one (e : Code) (h : List α) (ω : S.Ω) : S.selHeads e h ω ≤ 1 := by
  unfold selHeads
  split_ifs
  · exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_pos _)
  · exact zero_le

theorem crowd_le (e : Code) (ω : S.Ω) : S.crowd e ω ≤ Fintype.card S.ι := card_le_univ _

end Pointwise

/-! ### Aggregation over tests -/

omit [Primcodable α] in
theorem agg_mono {F G : Code → S.Ω → ℝ≥0∞} (hFG : ∀ e ω, F e ω ≤ G e ω) :
    S.agg wt F ≤ S.agg wt G :=
  tsum_le_tsum fun e =>
    mul_le_mul' le_rfl (Finset.sum_le_sum fun ω _ => mul_le_mul' le_rfl (hFG e ω))

omit [Primcodable α] in
theorem agg_add (F G : Code → S.Ω → ℝ≥0∞) :
    S.agg wt (fun e ω => F e ω + G e ω) = S.agg wt F + S.agg wt G := by
  unfold agg
  rw [← tsum_add]
  refine tsum_congr fun e => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [mul_add]

omit [Primcodable α] in
theorem agg_const_mul (c : ℝ≥0∞) (F : Code → S.Ω → ℝ≥0∞) :
    S.agg wt (fun e ω => c * F e ω) = c * S.agg wt F := by
  unfold agg
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun e => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

omit [Primcodable α] in
/-- **Transporting mass along an injective computable transformation of tests.** -/
theorem agg_map_le {g : Code → Code} (hg : Function.Injective g) {c : ℕ}
    (hc : ∀ e, 2⁻¹ ^ c * wt e ≤ wt (g e)) {k : ℝ≥0∞} {F G : Code → S.Ω → ℝ≥0∞}
    (hFG : ∀ e ω, k * F e ω ≤ G (g e) ω) : 2⁻¹ ^ c * (k * S.agg wt F) ≤ S.agg wt G := by
  calc 2⁻¹ ^ c * (k * S.agg wt F)
      = ∑' e, (2⁻¹ ^ c * wt e) * ∑ ω, S.μ ω * (k * F e ω) := by
        rw [← agg_const_mul, agg, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun e => (mul_assoc _ _ _).symm
    _ ≤ ∑' e, wt (g e) * ∑ ω, S.μ ω * G (g e) ω :=
        tsum_le_tsum fun e => mul_le_mul' (hc e)
          (Finset.sum_le_sum fun ω _ => mul_le_mul' le_rfl (hFG e ω))
    _ ≤ S.agg wt G :=
        tsum_comp_le_tsum_of_injective hg fun e => wt e * ∑ ω, S.μ ω * G e ω

/-! ### The mixture for evidence exclusive to `A` -/

theorem mass_headsA (hex : S.Exclusive h) :
    S.mass wt ⟨.H, .A⟩ h = 4⁻¹ * S.agg wt fun e ω => S.selHeads e h ω := by
  simp only [mass, rho, selMass_headsA hex, agg]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => mul_left_comm _ _ _

theorem mass_headsB (hex : S.Exclusive h) : S.mass wt ⟨.H, .B⟩ h = 0 := by
  simp [mass, rho, selMass_headsB hex]

theorem mass_tails (hex : S.Exclusive h) (s : Side) :
    S.mass wt ⟨.T, s⟩ h = 4⁻¹ * S.agg wt fun e ω => S.selTails e h ω := by
  simp only [mass, rho, selMass_tails hex, agg]
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun e => mul_left_comm _ _ _

theorem headsMass_eq (hex : S.Exclusive h) :
    S.headsMass wt h = 4⁻¹ * S.agg wt fun e ω => S.selHeads e h ω := by
  rw [headsMass, mass_headsA hex, mass_headsB hex, add_zero]

theorem tailsMass_eq (hex : S.Exclusive h) :
    S.tailsMass wt h = 2⁻¹ * S.agg wt fun e ω => S.selTails e h ω := by
  rw [tailsMass, mass_tails hex, mass_tails hex, ← add_mul, four_inv_add_four_inv]

/-- **The tails mass falls short of twice the heads mass by exactly the pair mass.** -/
theorem tailsMass_add_pairMass (hex : S.Exclusive h) :
    S.tailsMass wt h + S.pairMass wt h = 2 * S.headsMass wt h := by
  rw [tailsMass_eq hex, headsMass_eq hex, pairMass, ← mul_add, ← agg_add, ← mul_assoc,
    two_mul_four_inv]
  simp only [selTails_add_pairPart]

theorem tailsMass_le_two_mul_headsMass (hex : S.Exclusive h) :
    S.tailsMass wt h ≤ 2 * S.headsMass wt h :=
  le_of_le_of_eq le_self_add (tailsMass_add_pairMass hex)

theorem headsMass_le_tailsMass (hex : S.Exclusive h) : S.headsMass wt h ≤ S.tailsMass wt h := by
  rw [headsMass_eq hex, tailsMass_eq hex, ← four_inv_mul_two, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← agg_const_mul]
  exact agg_mono fun e ω => le_self_add.trans (selHeads_add_soloPart_le e h ω)

theorem agg_selHeads_le : (S.agg wt fun e ω => S.selHeads e h ω) ≤ ∑' e, wt e := by
  refine tsum_le_tsum fun e => ?_
  calc wt e * ∑ ω, S.μ ω * S.selHeads e h ω ≤ wt e * ∑ ω, S.μ ω * 1 := by
        gcongr; exact selHeads_le_one _ _ _
    _ = wt e := by simp [S.sum_μ]

theorem headsMass_ne_top (hex : S.Exclusive h) (hwt : ∑' e, wt e ≠ ⊤) :
    S.headsMass wt h ≠ ⊤ := by
  rw [headsMass_eq hex]
  exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top hwt agg_selHeads_le)

theorem headsMass_ne_zero (hex : S.Exclusive h) (hw : wt e ≠ 0) (hμ : S.μ ω ≠ 0)
    (ho : S.Own e h ω) : S.headsMass wt h ≠ 0 := by
  rw [headsMass_eq hex]
  refine mul_ne_zero (by simp) fun h0 => ?_
  have h1 : wt e * (S.μ ω * S.selHeads e h ω) ≤ S.agg wt fun e ω => S.selHeads e h ω :=
    (mul_le_mul' le_rfl (Finset.single_le_sum (f := fun ω => S.μ ω * S.selHeads e h ω)
      (fun _ _ => zero_le) (mem_univ ω))).trans
      (le_tsum (fun e => wt e * ∑ ω, S.μ ω * S.selHeads e h ω) e)
  rw [h0, nonpos_iff_eq_zero] at h1
  have h2 : S.selHeads e h ω ≠ 0 := by
    simp only [selHeads, ho, ↓reduceIte]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  exact mul_ne_zero hw (mul_ne_zero hμ h2) h1

/-! ### Credence -/

/-- Every mixture of content-test bridges is at least a thirder. -/
theorem third_le_cred (hex : S.Exclusive h) (h0 : S.headsMass wt h ≠ 0)
    (hT : S.headsMass wt h ≠ ⊤) : 3⁻¹ ≤ S.cred wt h := by
  have := inv_sub_le_div (k := 0) h0 hT (by simp)
    (by simpa using tailsMass_le_two_mul_headsMass hex)
  simpa [cred] using this

/-- Every mixture of content-test bridges is at most a halfer. -/
theorem cred_le_half (hex : S.Exclusive h) : S.cred wt h ≤ 2⁻¹ := by
  simpa [cred] using div_le_inv_add (k := 0) (by simp)
    (by simpa using headsMass_le_tailsMass hex)

/-- **The credence is `1/(3 - s)`, where `s` is the share of the pair mass in the heads mass**:
it is at most `1/(3 - ε)` exactly when the pair mass is at most `ε` times the heads mass. -/
theorem cred_le_iff_pairMass_le (hex : S.Exclusive h) (hT : S.headsMass wt h ≠ ⊤) {ε : ℝ≥0∞}
    (hε : ε ≤ 2) : S.cred wt h ≤ (3 - ε)⁻¹ ↔ S.pairMass wt h ≤ ε * S.headsMass wt h := by
  have hεT : ε ≠ ⊤ := ne_top_of_le_ne_top (by simp) hε
  have hεH : ε * S.headsMass wt h ≠ ⊤ := ENNReal.mul_ne_top hεT hT
  have hTT : S.tailsMass wt h ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hT) (tailsMass_le_two_mul_headsMass hex)
  rw [cred, div_le_inv_sub_iff hT hε, ENNReal.sub_mul fun _ _ => hT, tsub_le_iff_right,
    ← tailsMass_add_pairMass hex]
  exact ENNReal.add_le_add_iff_left hTT

end Scenario

/-! ### What a universal prior over tests forces -/

/-- **A decidable class containing the other subject's lives keeps the pair mass up.** For
invariant weights and a computable class `b`, there is a constant `c`, depending only on the
weights and on `b`, such that in every scenario in which all of `B`'s lives are in the class,
the pair mass is at least `2^{-c} / ((m+1)(m+2))` times twice the heads mass, `m` being the number
of bystanders. -/
theorem exists_le_pairMass {wt : Code → ℝ≥0∞} (hwt : Invariant wt) {b : List α → Bool}
    (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h →
      (∀ ω, b (S.subject ω .B) = true) →
      2⁻¹ ^ c * ((((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹ *
        (2 * S.headsMass wt h)) ≤ S.pairMass wt h := by
  classical
  obtain ⟨cf, hcf⟩ := exists_orCode hb
  obtain ⟨c, hc⟩ := hwt _ (computable_gate Code.zero cf)
  refine ⟨c, fun S h hex hB => ?_⟩
  have key := S.agg_map_le (wt := wt) (gate_injective Code.zero cf) hc
    (k := (((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹)
    (F := fun e ω => S.selHeads e h ω) (G := fun e ω => S.pairPart e h ω) fun e ω => by
      by_cases ho : S.Own e h ω
      · have ho' : S.Own (gate Code.zero cf e) h ω := ⟨ho.1, (hcf e _).2 (Or.inr ho.2)⟩
        have hb' : Accepts (gate Code.zero cf e) (S.subject ω .B) := (hcf e _).2 (Or.inl (hB ω))
        simp only [Scenario.pairPart, ho', hb', and_self, ↓reduceIte]
        calc _ ≤ (((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹ * 1 := by
              gcongr; exact S.selHeads_le_one _ _ _
          _ = _ := mul_one _
          _ ≤ _ := by
              have hcr := S.crowd_le (gate Code.zero cf e) ω
              exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega)))
      · simp [Scenario.selHeads, ho]
  rw [Scenario.headsMass_eq hex, Scenario.pairMass, ← mul_assoc 2, two_mul_four_inv]
  calc _ = 2⁻¹ * (2⁻¹ ^ c * ((((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹ *
        S.agg wt fun e ω => S.selHeads e h ω)) := by ring
    _ ≤ _ := by gcongr

/-- **A decidable label separating the subjects keeps the solo mass up.** For invariant weights
and a computable class `b`, there is a constant `c`, depending only on the weights and on `b`,
such that in every scenario in which the class contains all of `A`'s lives and none of `B`'s,
the tails mass is at least `1 + 2^{-c}` times the heads mass. -/
theorem exists_mul_headsMass_le_tailsMass {wt : Code → ℝ≥0∞} (hwt : Invariant wt)
    {b : List α → Bool} (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h →
      (∀ ω, b (S.subject ω .A) = true) → (∀ ω, b (S.subject ω .B) = false) →
      (1 + 2⁻¹ ^ c) * S.headsMass wt h ≤ S.tailsMass wt h := by
  classical
  obtain ⟨cf, hcf⟩ := exists_andCode hb
  obtain ⟨c, hc⟩ := hwt _ (computable_gate (Code.const 1) cf)
  refine ⟨c, fun S h hex hA hB => ?_⟩
  have key := S.agg_map_le (wt := wt) (gate_injective (Code.const 1) cf) hc (k := 1)
    (F := fun e ω => S.selHeads e h ω) (G := fun e ω => S.soloPart e h ω) fun e ω => by
      by_cases ho : S.Own e h ω
      · have ho' : S.Own (gate (Code.const 1) cf e) h ω :=
          ⟨ho.1, (hcf e _).2 ⟨hA ω, ho.2⟩⟩
        have hb' : ¬Accepts (gate (Code.const 1) cf e) (S.subject ω .B) := fun hacc => by
          have := ((hcf e _).1 hacc).1
          rw [hB ω] at this
          exact Bool.false_ne_true this
        have hcr : S.crowd (gate (Code.const 1) cf e) ω ≤ S.crowd e ω :=
          card_le_card fun i hi => by
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            exact ((hcf e _).1 hi).2
        simp only [one_mul, Scenario.soloPart, Scenario.selHeads, ho, ho', hb', not_false_eq_true,
          and_self, ↓reduceIte]
        exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.succ_le_succ hcr))
      · simp [Scenario.selHeads, ho]
  rw [Scenario.headsMass_eq hex, Scenario.tailsMass_eq hex]
  calc (1 + 2⁻¹ ^ c) * (4⁻¹ * S.agg wt fun e ω => S.selHeads e h ω)
      = 4⁻¹ * ((S.agg wt fun e ω => S.selHeads e h ω) +
          2⁻¹ ^ c * (1 * S.agg wt fun e ω => S.selHeads e h ω)) := by ring
    _ ≤ 4⁻¹ * ((S.agg wt fun e ω => S.selHeads e h ω) + S.agg wt fun e ω => S.soloPart e h ω) := by
        gcongr
    _ = 4⁻¹ * S.agg wt fun e ω => S.selHeads e h ω + S.soloPart e h ω := by rw [Scenario.agg_add]
    _ ≤ 4⁻¹ * S.agg wt fun e ω => 2 * S.selTails e h ω := by
        gcongr
        exact Scenario.agg_mono fun e ω => S.selHeads_add_soloPart_le e h ω
    _ = 2⁻¹ * S.agg wt fun e ω => S.selTails e h ω := by
        rw [Scenario.agg_const_mul, ← mul_assoc, four_inv_mul_two]

/-! ### The universal prior over tests -/

theorem accepts_zero (x : List α) : Accepts Code.zero x := eval_zero _

/-- Every computable class of lives is the acceptance set of a test. -/
theorem exists_code_accepts {b : List α → Bool} (hb : Computable b) :
    ∃ e : Code, ∀ x, Accepts e x ↔ b x = true := by
  obtain ⟨e, he⟩ := exists_flagCode hb fun t => bif t then 0 else 1
  refine ⟨e, fun x => ?_⟩
  rw [Accepts, he]
  cases b x <;> simp

theorem tsum_testWeight_le_one (U : MonoMachine Code) : ∑' e, testWeight U e ≤ 1 :=
  tsum_twoPowNeg_KU_le_one U

theorem tsum_testWeight_ne_top (U : MonoMachine Code) : ∑' e, testWeight U e ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_testWeight_le_one U)

/-- Under a universal machine every test has weight `2^{-c}` for some finite `c`. -/
theorem exists_testWeight_eq {U : MonoMachine Code} (hU : Universal U) (e : Code) :
    ∃ c : ℕ, testWeight U e = 2⁻¹ ^ c := by
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (hU.KU_lt_top e).ne
  exact ⟨c, by rw [testWeight, ← hc, twoPowNeg_coe]⟩

theorem testWeight_ne_zero {U : MonoMachine Code} (hU : Universal U) (e : Code) :
    testWeight U e ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_testWeight_eq hU e
  rw [hc]
  exact pow_ne_zero _ (by simp)

namespace Scenario

variable (S : Scenario α)

/-- Subject `A` sees the history `h` with positive probability. -/
def Possible (h : List α) : Prop := ∃ ω, S.μ ω ≠ 0 ∧ h <+: S.subject ω .A

variable {S} {wt : Code → ℝ≥0∞} {h : List α}

theorem headsMass_testWeight_ne_zero {U : MonoMachine Code} (hU : Universal U)
    (hex : S.Exclusive h) (hp : S.Possible h) : S.headsMass (testWeight U) h ≠ 0 :=
  let ⟨_, hμ, hω⟩ := hp
  headsMass_ne_zero hex (testWeight_ne_zero hU Code.zero) hμ ⟨hω, accepts_zero _⟩

/-- **A test that accepts exactly the two subjects carries its whole weight into the pair
mass.** If `eS` accepts every life of `B`, every life of `A` that begins with `h`, and no
bystander, then the pair mass is at least `wt eS` times the heads mass, for any weights of total
at most `1`. -/
theorem mul_headsMass_le_pairMass (hex : S.Exclusive h) (hwt : ∑' e, wt e ≤ 1) {eS : Code}
    (hA : ∀ ω, h <+: S.subject ω .A → Accepts eS (S.subject ω .A))
    (hB : ∀ ω, Accepts eS (S.subject ω .B)) (hO : ∀ ω i, ¬Accepts eS (S.other ω i)) :
    wt eS * S.headsMass wt h ≤ S.pairMass wt h := by
  classical
  set ℓ : ℝ≥0∞ := ∑ ω, S.μ ω * (if h <+: S.subject ω .A then 1 else 0) with hℓ
  have hH : (S.agg wt fun e ω => S.selHeads e h ω) ≤ ℓ := by
    calc (S.agg wt fun e ω => S.selHeads e h ω) ≤ ∑' e, wt e * ℓ := by
          refine tsum_le_tsum fun e => mul_le_mul' le_rfl (Finset.sum_le_sum fun ω _ =>
            mul_le_mul' le_rfl ?_)
          unfold selHeads Own
          by_cases hh : h <+: S.subject ω .A
          · simp only [hh, true_and, ↓reduceIte]
            split_ifs
            · exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_pos _)
            · exact zero_le
          · simp [hh]
      _ = (∑' e, wt e) * ℓ := ENNReal.tsum_mul_right
      _ ≤ 1 * ℓ := by gcongr
      _ = ℓ := one_mul _
  have hP : wt eS * (2⁻¹ * ℓ) ≤ S.agg wt fun e ω => S.pairPart e h ω := by
    refine le_trans ?_ (le_tsum (fun e => wt e * ∑ ω, S.μ ω * S.pairPart e h ω) eS)
    rw [hℓ, Finset.mul_sum]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun ω _ => ?_)
    by_cases hh : h <+: S.subject ω .A
    · have hc : S.crowd eS ω = 0 := by
        unfold crowd
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun i _ => hO ω i
      have ho : S.Own eS h ω := ⟨hh, hA ω hh⟩
      simp only [hh, ↓reduceIte, mul_one, pairPart, ho, hB ω, and_self, hc, zero_add, one_mul,
        Nat.cast_ofNat]
      rw [mul_comm]
    · simp [hh]
  rw [headsMass_eq hex, pairMass]
  calc wt eS * (4⁻¹ * S.agg wt fun e ω => S.selHeads e h ω)
      ≤ wt eS * (4⁻¹ * ℓ) := by gcongr
    _ = 2⁻¹ * (wt eS * (2⁻¹ * ℓ)) := by
        rw [show (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ by
          rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num]
        ring
    _ ≤ _ := by gcongr

end Scenario

/-! ### Headline bounds for a universal prior -/

section Universal

variable {U : MonoMachine Code}

/-- **Between a third and a half.** For evidence exclusive to subject `A`, the universal mixture
of content-test bridges gives heads a credence in `[1/3, 1/2]`. -/
theorem third_le_cred_and_cred_le_half (hU : Universal U) (S : Scenario α) {h : List α}
    (hex : S.Exclusive h) (hp : S.Possible h) :
    3⁻¹ ≤ S.cred (testWeight U) h ∧ S.cred (testWeight U) h ≤ 2⁻¹ :=
  ⟨Scenario.third_le_cred hex (Scenario.headsMass_testWeight_ne_zero hU hex hp)
    (Scenario.headsMass_ne_top hex (tsum_testWeight_ne_top U)), Scenario.cred_le_half hex⟩

/-- **A cheap description of the pair keeps the credence above a third, in any crowd.** For a
computable class `b` of lives there is a constant `c` (the complexity of a test for `b`) such
that in every scenario in which `b` contains all lives of both subjects and no life of a
bystander, the credence is at least `1/(3 - 2^{-c})`. -/
theorem exists_inv_le_cred_of_subjectClass (hU : Universal U) {b : List α → Bool}
    (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h → S.Possible h →
      (∀ ω s, b (S.subject ω s) = true) → (∀ ω i, b (S.other ω i) = false) →
      (3 - 2⁻¹ ^ c)⁻¹ ≤ S.cred (testWeight U) h := by
  obtain ⟨eS, heS⟩ := exists_code_accepts hb
  obtain ⟨c, hc⟩ := exists_testWeight_eq hU eS
  refine ⟨c, fun S h hex hp hS hO => ?_⟩
  have hpair := Scenario.mul_headsMass_le_pairMass (wt := testWeight U) hex
    (tsum_testWeight_le_one U) (eS := eS) (fun ω _ => (heS _).2 (hS ω .A))
    (fun ω => (heS _).2 (hS ω .B)) (fun ω i hacc => by
      have := (heS _).1 hacc
      rw [hO ω i] at this
      exact Bool.false_ne_true this)
  rw [hc] at hpair
  refine inv_sub_le_div (Scenario.headsMass_testWeight_ne_zero hU hex hp)
    (Scenario.headsMass_ne_top hex (tsum_testWeight_ne_top U))
    ((pow_le_one₀ (by simp) (by simp)).trans one_le_two) ?_
  calc S.tailsMass (testWeight U) h + 2⁻¹ ^ c * S.headsMass (testWeight U) h
      ≤ S.tailsMass (testWeight U) h + S.pairMass (testWeight U) h := by gcongr
    _ = _ := Scenario.tailsMass_add_pairMass hex

/-- **A cheap description of the other subject keeps the credence above a third.** For a
computable class `b` of lives there is a constant `c`, depending only on `U` and `b`, such that
in every scenario in which `b` contains all of `B`'s lives, the credence is at least
`1/(3 - 2 · 2^{-c}/((m+1)(m+2)))`, `m` being the number of bystanders. -/
theorem exists_inv_le_cred_of_class (hU : Universal U) {b : List α → Bool} (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h → S.Possible h →
      (∀ ω, b (S.subject ω .B) = true) →
      (3 - 2 * (2⁻¹ ^ c *
        (((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹))⁻¹ ≤
        S.cred (testWeight U) h := by
  obtain ⟨c, hc⟩ := exists_le_pairMass (invariant_testWeight hU) hb
  refine ⟨c, fun S h hex hp hB => ?_⟩
  have hκ : (((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.2 (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  refine inv_sub_le_div (Scenario.headsMass_testWeight_ne_zero hU hex hp)
    (Scenario.headsMass_ne_top hex (tsum_testWeight_ne_top U)) ?_ ?_
  · calc 2 * (2⁻¹ ^ c * (((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹)
        ≤ 2 * (1 * 1) := by
          gcongr
          exact pow_le_one₀ (by simp) (by simp)
      _ = 2 := by simp
  · calc S.tailsMass (testWeight U) h + 2 * (2⁻¹ ^ c *
          (((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹) *
            S.headsMass (testWeight U) h
        = S.tailsMass (testWeight U) h + 2⁻¹ ^ c *
          ((((Fintype.card S.ι + 1) * (Fintype.card S.ι + 2) : ℕ) : ℝ≥0∞)⁻¹ *
            (2 * S.headsMass (testWeight U) h)) := by ring
      _ ≤ S.tailsMass (testWeight U) h + S.pairMass (testWeight U) h := by
          gcongr; exact hc S h hex hB
      _ = _ := Scenario.tailsMass_add_pairMass hex

/-- **A cheap label keeps the credence below a half.** For a computable class `b` of lives there
is a constant `c`, depending only on `U` and `b`, such that in every scenario in which `b`
contains all of `A`'s lives and none of `B`'s, the credence is at most `1/(2 + 2^{-c})`. -/
theorem exists_cred_le_of_label (hU : Universal U) {b : List α → Bool} (hb : Computable b) :
    ∃ c : ℕ, ∀ (S : Scenario α) (h : List α), S.Exclusive h →
      (∀ ω, b (S.subject ω .A) = true) → (∀ ω, b (S.subject ω .B) = false) →
      S.cred (testWeight U) h ≤ (2 + 2⁻¹ ^ c)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_mul_headsMass_le_tailsMass (invariant_testWeight hU) hb
  exact ⟨c, fun S h hex hA hB => div_le_inv_add (by simp) (hc S h hex hA hB)⟩

/-- **Never exactly a thirder.** -/
theorem third_lt_cred (hU : Universal U) (S : Scenario α) {h : List α} (hex : S.Exclusive h)
    (hp : S.Possible h) : 3⁻¹ < S.cred (testWeight U) h := by
  obtain ⟨c, hc⟩ := exists_inv_le_cred_of_class hU (b := fun _ : List α => true)
    (Computable.const true)
  refine lt_of_lt_of_le (ENNReal.inv_lt_inv.2 (ENNReal.sub_lt_self (by simp) (by simp) ?_))
    (hc S h hex hp fun _ => rfl)
  refine mul_ne_zero (by simp) (mul_ne_zero (pow_ne_zero _ (by simp)) ?_)
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

/-- **The thirder limit is exactly the vanishing of the pair mass.** -/
theorem cred_le_iff_pairMass_le (S : Scenario α) {h : List α} (hex : S.Exclusive h)
    {ε : ℝ≥0∞} (hε : ε ≤ 2) :
    S.cred (testWeight U) h ≤ (3 - ε)⁻¹ ↔
      S.pairMass (testWeight U) h ≤ ε * S.headsMass (testWeight U) h :=
  Scenario.cred_le_iff_pairMass_le hex
    (Scenario.headsMass_ne_top hex (tsum_testWeight_ne_top U)) hε

end Universal

/-! ### A subject who is one of a crowd -/

theorem inv_sub_lt_inv_sub {x y : ℝ≥0∞} (hxy : x < y) (hy : y ≤ 2) :
    (3 - x)⁻¹ < (3 - y)⁻¹ := by
  have hy3 : y ≤ 3 := hy.trans (by norm_num)
  refine ENNReal.inv_lt_inv.2 (ENNReal.sub_lt_of_lt_add hy3 ?_)
  calc (3 : ℝ≥0∞) = 3 - x + x := (tsub_add_cancel_of_le (hxy.le.trans hy3)).symm
    _ < 3 - x + y := ENNReal.add_lt_add_left (ne_top_of_le_ne_top (by simp) tsub_le_self) hxy

section Crowd

variable {Ω : Type} [Fintype Ω] (μ : Ω → ℝ≥0∞) (hμ : ∑ ω, μ ω = 1) {m : ℕ}
  (a : Ω → List α) (pool : Ω → Fin (m + 1) → List α)

/-- The scenario in which subject `A` lives `a`, subject `B` is the `j`-th member of a pool of
`m + 1` observers, and the other `m` members of the pool are bystanders. -/
abbrev crowdScenario (j : Fin (m + 1)) : Scenario α where
  Ω := Ω
  μ := μ
  sum_μ := hμ
  ι := Fin m
  subject ω s := match s with
    | .A => a ω
    | .B => pool ω j
  other ω i := pool ω (j.succAbove i)

variable {μ hμ a pool} {wt : Code → ℝ≥0∞} {h : List α}

omit [Primcodable α] in
theorem crowdScenario_exclusive (hex : ∀ ω i, ¬h <+: pool ω i) (j : Fin (m + 1)) :
    (crowdScenario μ hμ a pool j).Exclusive h := fun ω => ⟨hex ω j, fun _ => hex ω _⟩

theorem card_filter_succAbove (P : Fin (m + 1) → Prop) [DecidablePred P] (j : Fin (m + 1)) :
    #(univ.filter P) =
      (if P j then 1 else 0) + #(univ.filter fun i : Fin m => P (j.succAbove i)) := by
  simp only [card_filter, Fin.sum_univ_succAbove _ j]

open Classical in
/-- For one test and one outcome, the pair parts of the `m + 1` candidates for `B` add up to at
most the tails selection mass (which does not depend on the candidate). -/
theorem sum_pairPart_crowd_le (e : Code) (h : List α) (ω : Ω) (j₀ : Fin (m + 1)) :
    ∑ j, (crowdScenario μ hμ a pool j).pairPart e h ω ≤
      (crowdScenario μ hμ a pool j₀).selTails e h ω := by
  set k := #(univ.filter fun i : Fin (m + 1) => Accepts e (pool ω i)) with hk
  have hcr : ∀ j, (if Accepts e (pool ω j) then 1 else 0) +
      (crowdScenario μ hμ a pool j).crowd e ω = k := fun j => by
    rw [hk, card_filter_succAbove _ j]; rfl
  by_cases ho : h <+: a ω ∧ Accepts e (a ω)
  · have hT : (crowdScenario μ hμ a pool j₀).selTails e h ω = (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
      have hc := hcr j₀
      have hOwn : (crowdScenario μ hμ a pool j₀).Own e h ω := ho
      rw [Scenario.selTails]
      by_cases hb : Accepts e ((crowdScenario μ hμ a pool j₀).subject ω .B)
      · have hb' : Accepts e (pool ω j₀) := hb
        simp only [hb', ↓reduceIte] at hc
        simp only [hOwn, hb, ↓reduceIte]
        rw [← hc]; congr 2; omega
      · have hb' : ¬Accepts e (pool ω j₀) := hb
        simp only [hb', ↓reduceIte, zero_add] at hc
        simp only [hOwn, hb, ↓reduceIte]
        rw [← hc]
    have hPj : ∀ j, (crowdScenario μ hμ a pool j).pairPart e h ω =
        if Accepts e (pool ω j) then (((k * (k + 1) : ℕ) : ℝ≥0∞))⁻¹ else 0 := fun j => by
      have hc := hcr j
      have hOwn : (crowdScenario μ hμ a pool j).Own e h ω := ho
      rw [Scenario.pairPart]
      by_cases hb : Accepts e ((crowdScenario μ hμ a pool j).subject ω .B)
      · have hb' : Accepts e (pool ω j) := hb
        simp only [hb', ↓reduceIte] at hc
        simp only [hOwn, hb, and_self, ↓reduceIte]
        rw [← hc]; congr 3 <;> omega
      · simp only [hOwn, hb, and_false, ↓reduceIte]
    rw [hT]
    simp only [hPj]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ← hk]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · simp [h0]
    · have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc, ENNReal.mul_inv_cancel hk0 (ENNReal.natCast_ne_top _), one_mul]
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun j _ => ?_) zero_le
    have hOwn : ¬(crowdScenario μ hμ a pool j).Own e h ω := ho
    simp only [Scenario.pairPart, hOwn, false_and, ↓reduceIte]

/-- **The pair masses of all candidates add up to at most one tails mass.** -/
theorem sum_pairMass_crowd_le (hex : ∀ ω i, ¬h <+: pool ω i) (j₀ : Fin (m + 1)) :
    ∑ j, (crowdScenario μ hμ a pool j).pairMass wt h ≤
      (crowdScenario μ hμ a pool j₀).tailsMass wt h := by
  rw [Scenario.tailsMass_eq (crowdScenario_exclusive hex j₀)]
  have hP : ∀ j, (crowdScenario μ hμ a pool j).pairMass wt h =
      2⁻¹ * ∑' e, wt e * ∑ ω : Ω, μ ω * (crowdScenario μ hμ a pool j).pairPart e h ω :=
    fun _ => rfl
  simp only [hP]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine mul_le_mul' le_rfl (tsum_le_tsum fun e => ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun ω _ => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (sum_pairPart_crowd_le e h ω j₀)

/-- **Some member of the crowd is at most a `2/(m+1)` sibling**, for any weights. -/
theorem exists_crowd_pairMass_le (hex : ∀ ω i, ¬h <+: pool ω i) :
    ∃ j, ((m + 1 : ℕ) : ℝ≥0∞) * (crowdScenario μ hμ a pool j).pairMass wt h ≤
      2 * (crowdScenario μ hμ a pool j).headsMass wt h := by
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image univ
    (fun j => (crowdScenario μ hμ a pool j).pairMass wt h) univ_nonempty
  refine ⟨j, ?_⟩
  calc ((m + 1 : ℕ) : ℝ≥0∞) * (crowdScenario μ hμ a pool j).pairMass wt h
      = ∑ _j' : Fin (m + 1), (crowdScenario μ hμ a pool j).pairMass wt h := by
        simp [Finset.sum_const, card_univ]
    _ ≤ ∑ j', (crowdScenario μ hμ a pool j').pairMass wt h :=
        Finset.sum_le_sum fun j' _ => hj j' (mem_univ _)
    _ ≤ (crowdScenario μ hμ a pool j).tailsMass wt h := sum_pairMass_crowd_le hex j
    _ ≤ _ := Scenario.tailsMass_le_two_mul_headsMass (crowdScenario_exclusive hex j)

/-- **In a crowd, somebody's sibling is nearly a thirder.** Whatever the lives are, for at
least one member `j` of the pool, the universal mixture gives the `A`-subject whose possible
sibling is `j` a credence of at most `1/(3 - 2/(m+1))` in heads. -/
theorem exists_crowd_cred_le (U : MonoMachine Code) (hex : ∀ ω i, ¬h <+: pool ω i) :
    ∃ j, (crowdScenario μ hμ a pool j).cred (testWeight U) h ≤
      (3 - 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹ := by
  obtain ⟨j, hj⟩ := exists_crowd_pairMass_le (μ := μ) (hμ := hμ) (a := a)
    (wt := testWeight U) hex
  have hm0 : (((m + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hmT : (((m + 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ⟨j, (cred_le_iff_pairMass_le _ (crowdScenario_exclusive hex j) ?_).2 ?_⟩
  · calc 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ 2 * 1 := by
          gcongr
          exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_pos m)
      _ = 2 := mul_one _
  · calc (crowdScenario μ hμ a pool j).pairMass (testWeight U) h
        = (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ * (((m + 1 : ℕ) : ℝ≥0∞) *
            (crowdScenario μ hμ a pool j).pairMass (testWeight U) h) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hmT, one_mul]
      _ ≤ (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ *
            (2 * (crowdScenario μ hμ a pool j).headsMass (testWeight U) h) := by gcongr
      _ = _ := by ring

end Crowd

/-- **A marked pair against an unmarked crowd member.** Fix a computable class `b` of lives, of test complexity
`c`. Let `B` be any scenario in which `b` contains the lives of both subjects and of no
bystander (for instance "the stream starts with a room label"). In any crowd scenario whose pool has
more than `2 · 2^c` members, some member `j` is such that the subject whose possible sibling is
`j` gives heads strictly less credence than `B`'s subject does. -/
theorem exists_crowd_cred_lt_cred {U : MonoMachine Code} (hU : Universal U) {b : List α → Bool}
    (hb : Computable b) :
    ∃ c : ℕ, ∀ (B : Scenario α) (hB : List α), B.Exclusive hB → B.Possible hB →
      (∀ ω s, b (B.subject ω s) = true) → (∀ ω i, b (B.other ω i) = false) →
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ≥0∞) (hμ : ∑ ω, μ ω = 1) (m : ℕ) (a : Ω → List α)
        (pool : Ω → Fin (m + 1) → List α) (h : List α), (∀ ω i, ¬h <+: pool ω i) →
        2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c →
        ∃ j, (crowdScenario μ hμ a pool j).cred (testWeight U) h < B.cred (testWeight U) hB := by
  obtain ⟨c, hc⟩ := exists_inv_le_cred_of_subjectClass hU hb
  refine ⟨c, fun B hB hex hp hS hO Ω _ μ hμ m a pool h hexc hm => ?_⟩
  obtain ⟨j, hj⟩ := exists_crowd_cred_le (μ := μ) (hμ := hμ) (a := a) U hexc
  exact ⟨j, hj.trans_lt ((inv_sub_lt_inv_sub hm
    ((pow_le_one₀ (by simp) (by simp)).trans one_le_two)).trans_le (hc B hB hex hp hS hO))⟩

/-! ### The mixture is a stream semimeasure -/

namespace Scenario

variable (S : Scenario α) {wt : Code → ℝ≥0∞}

/-- The total stream weight of a history under the mixture of all test bridges. -/
noncomputable def streamWeight (wt : Code → ℝ≥0∞) (h : List α) : ℝ≥0∞ := ∑ w, S.mass wt w h

theorem selMass_le_one (e : Code) (w : World) (ω : S.Ω) (h : List α) :
    S.selMass e w ω h ≤ 1 := by
  classical
  unfold selMass
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast card_le_card (filter_subset _ _))

theorem sum_selMass_append_le (e : Code) (w : World) (ω : S.Ω) (h : List α) (s : Finset α) :
    ∑ x ∈ s, S.selMass e w ω (h ++ [x]) ≤ S.selMass e w ω h := by
  classical
  unfold selMass
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  gcongr
  rw [← Nat.cast_sum, Nat.cast_le, ← card_biUnion]
  · refine card_le_card fun p hp => ?_
    obtain ⟨x, -, hx⟩ := mem_biUnion.1 hp
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, (List.prefix_append h [x]).trans hx.2⟩
  · intro x _ y _ hxy
    refine disjoint_filter.2 fun p _ hx hy => hxy ?_
    have := List.prefix_of_prefix_length_le hx hy (by simp)
    have h2 := this.eq_of_length (by simp)
    simpa using h2

theorem streamWeight_nil_le (hwt : ∑' e, wt e ≤ 1) : S.streamWeight wt [] ≤ 1 := by
  have hm : ∀ w, S.mass wt w [] ≤ 4⁻¹ := fun w => by
    calc S.mass wt w [] ≤ ∑' e, wt e * 4⁻¹ := by
          refine tsum_le_tsum fun e => mul_le_mul' le_rfl ?_
          calc S.rho e w [] ≤ 4⁻¹ * ∑ ω, S.μ ω * 1 := by
                unfold rho
                gcongr
                exact S.selMass_le_one _ _ _ _
            _ = 4⁻¹ := by simp [S.sum_μ]
      _ = (∑' e, wt e) * 4⁻¹ := ENNReal.tsum_mul_right
      _ ≤ 1 * 4⁻¹ := by gcongr
      _ = 4⁻¹ := one_mul _
  calc S.streamWeight wt [] ≤ ∑ _w : World, (4 : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun w _ => hm w
    _ = 1 := by
        rw [World.sum_eq, four_inv_add_four_inv, add_assoc, four_inv_add_four_inv,
          ENNReal.inv_two_add_inv_two]

theorem sum_streamWeight_append_le (h : List α) (s : Finset α) :
    ∑ x ∈ s, S.streamWeight wt (h ++ [x]) ≤ S.streamWeight wt h := by
  unfold streamWeight
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  unfold mass
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun e => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul' le_rfl ?_
  unfold rho
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun ω _ => ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (S.sum_selMass_append_le e w ω h s)

/-- **The mixture of all test bridges is a semimeasure on streams**, for any weights of total at
most `1`. -/
theorem isSemimeasure_streamWeight (hwt : ∑' e, wt e ≤ 1) :
    SOA.Stream.IsSemimeasure (S.streamWeight wt) :=
  ⟨S.streamWeight_nil_le hwt, S.sum_streamWeight_append_le⟩

/-- The credence in heads is the share of the heads worlds in the stream weight. -/
theorem cred_eq (wt : Code → ℝ≥0∞) (h : List α) :
    S.cred wt h = S.headsMass wt h / S.streamWeight wt h := by
  rw [cred, streamWeight, World.sum_eq, headsMass, tailsMass, add_assoc, add_assoc, add_assoc]

/-- A mixture supported on tests that reject every life of `B` is at most a thirder: the strict
inequality of `third_lt_cred` needs the universal prior. -/
theorem cred_le_third_of_forall_not_accepts {S : Scenario α} {h : List α}
    (hex : S.Exclusive h) (hT : S.headsMass wt h ≠ ⊤)
    (hsupp : ∀ e, wt e ≠ 0 → ∀ ω, ¬Accepts e (S.subject ω .B)) : S.cred wt h ≤ 3⁻¹ := by
  classical
  have h0 : S.pairMass wt h = 0 := by
    unfold pairMass agg
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun e => ?_)
    by_cases hw : wt e = 0
    · rw [hw, zero_mul]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ω _ => ?_)
      simp [pairPart, hsupp e hw ω]
  simpa [h0] using (cred_le_iff_pairMass_le (ε := 0) hex hT (by simp)).2 (by simp [h0])

end Scenario

/-! ### Instances -/

section Instances

/-- The class "the stream starts with a letter below `n`" is computable. -/
theorem computable_headI_lt (n : ℕ) : Computable fun x : List ℕ => decide (x.headI < n) :=
  (Primrec.nat_lt.comp Primrec.list_headI (Primrec.const n)).decide.to_comp

theorem sum_bool_inv_two : ∑ _ω : Bool, (2 : ℝ≥0∞)⁻¹ = 1 := by
  rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]

/-- **Early-label Beauty** (§1.8) with stochastic, branching shared experiences. The copy in
room `r` sees its label (`0` for `A`, `1` for `B`) and then the validating experiences
`[2, 3]` or `[2, 4]`, a fair branching common to both copies. One bystander (label `9`) has the
same experiences. -/
noncomputable def earlyBeauty : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Unit
  subject ω s := (match s with | .A => 0 | .B => 1) :: [2, if ω then 3 else 4]
  other ω _ := 9 :: [2, if ω then 3 else 4]

theorem earlyBeauty_exclusive : earlyBeauty.Exclusive [0, 2] := by
  intro ω
  simp [earlyBeauty]

theorem earlyBeauty_possible : earlyBeauty.Possible [0, 2] :=
  ⟨true, by simp [earlyBeauty], by simp [earlyBeauty]⟩

/-- **Early-label Beauty is strictly between the thirder and the halfer**, for every universal
machine: the cheap pair test ("starts with a room label") and the cheap solo test ("starts with
label `A`") both carry weight. The constants are machine constants; no bound on them is
proved. -/
theorem earlyBeauty_cred {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ, (3 - 2⁻¹ ^ c₁)⁻¹ ≤ earlyBeauty.cred (testWeight U) [0, 2] ∧
      earlyBeauty.cred (testWeight U) [0, 2] ≤ (2 + 2⁻¹ ^ c₂)⁻¹ := by
  obtain ⟨c₁, h₁⟩ := exists_inv_le_cred_of_subjectClass hU (computable_headI_lt 2)
  obtain ⟨c₂, h₂⟩ := exists_cred_le_of_label hU (computable_headI_lt 1)
  refine ⟨c₁, c₂, h₁ _ _ earlyBeauty_exclusive earlyBeauty_possible ?_ ?_,
    h₂ _ _ earlyBeauty_exclusive ?_ ?_⟩
  · intro ω s; cases s <;> simp [earlyBeauty]
  · intro ω i; simp [earlyBeauty]
  · intro ω; simp [earlyBeauty]
  · intro ω; simp [earlyBeauty]

/-- Early-label Beauty is neither a thirder nor a halfer under any universal machine. -/
theorem earlyBeauty_third_lt_cred_and_cred_lt_half {U : MonoMachine Code} (hU : Universal U) :
    3⁻¹ < earlyBeauty.cred (testWeight U) [0, 2] ∧
      earlyBeauty.cred (testWeight U) [0, 2] < 2⁻¹ := by
  obtain ⟨-, c₂, -, h₂⟩ := earlyBeauty_cred hU
  refine ⟨third_lt_cred hU _ earlyBeauty_exclusive earlyBeauty_possible, h₂.trans_lt ?_⟩
  exact ENNReal.inv_lt_inv.2 (ENNReal.lt_add_right (by simp) (pow_ne_zero _ (by simp)))

/-- **Negative test: universality is needed for the strict thirder bound.** A weighting
concentrated on one address test ("starts with label `A`") makes early-label Beauty exactly a
thirder, against `third_lt_cred`. -/
theorem exists_earlyBeauty_cred_eq_third :
    ∃ wt : Code → ℝ≥0∞, ∑' e, wt e ≤ 1 ∧ earlyBeauty.cred wt [0, 2] = 3⁻¹ := by
  classical
  obtain ⟨eA, hA⟩ := exists_code_accepts (computable_headI_lt 1)
  have hsum : ∑' e, (if e = eA then (1 : ℝ≥0∞) else 0) = 1 := tsum_ite_eq eA 1
  have hT : earlyBeauty.headsMass (fun e => if e = eA then (1 : ℝ≥0∞) else 0) [0, 2] ≠ ⊤ :=
    Scenario.headsMass_ne_top earlyBeauty_exclusive (by rw [hsum]; simp)
  have h0 : earlyBeauty.headsMass (fun e => if e = eA then (1 : ℝ≥0∞) else 0) [0, 2] ≠ 0 :=
    Scenario.headsMass_ne_zero (e := eA) (ω := true) earlyBeauty_exclusive (by simp)
      (by simp [earlyBeauty]) ⟨by simp [earlyBeauty], (hA _).2 (by simp [earlyBeauty])⟩
  refine ⟨_, hsum.le, le_antisymm ?_ (Scenario.third_le_cred earlyBeauty_exclusive h0 hT)⟩
  refine Scenario.cred_le_third_of_forall_not_accepts earlyBeauty_exclusive hT
    fun e he ω hacc => ?_
  have hee : e = eA := by
    by_contra hne
    exact he (by simp [hne])
  subst hee
  have := (hA _).1 hacc
  simp [earlyBeauty] at this

/-- **An unmarked crowd.** Subject `A`'s life is `[0, 5, 7]` or `[0, 5, 8]` (a fair
branching); subject `B` is one of a pool of `m + 1` observers with lives `[i % 2, 6 + i]`: the
even ones share the prefix `[0]` with `A`, the odd ones do not. Nothing marks the pair `{A, j}`
among the pool. This is not a model of the Sailor's children, who share a father and a story
(compare `markedSailor`). -/
noncomputable abbrev unmarkedCrowd (m : ℕ) (j : Fin (m + 1)) : Scenario ℕ :=
  crowdScenario (Ω := Bool) (fun _ => 2⁻¹) sum_bool_inv_two
    (fun ω => [0, 5, if ω then 7 else 8]) (fun _ i => [(i : ℕ) % 2, 6 + i]) j

theorem unmarkedCrowd_exclusive (m : ℕ) (i : Fin (m + 1)) :
    ¬[0, 5] <+: [(i : ℕ) % 2, 6 + i] := by
  simp only [List.cons_prefix_cons, not_and]
  intro _ h5
  omega

theorem unmarkedCrowd_possible (m : ℕ) (j : Fin (m + 1)) : (unmarkedCrowd m j).Possible [0, 5] :=
  ⟨true, by simp, by simp⟩

/-- In the unmarked crowd, for some candidate `j` (the one of least pair mass) the credence is
at most `1/(3 - 2/(m+1))`, and nobody is a thirder exactly. -/
theorem unmarkedCrowd_cred {U : MonoMachine Code} (hU : Universal U) (m : ℕ) :
    ∃ j, 3⁻¹ < (unmarkedCrowd m j).cred (testWeight U) [0, 5] ∧
      (unmarkedCrowd m j).cred (testWeight U) [0, 5] ≤ (3 - 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹ := by
  obtain ⟨j, hj⟩ := exists_crowd_cred_le (μ := fun _ : Bool => 2⁻¹)
    (hμ := sum_bool_inv_two) (a := fun ω => [0, 5, if ω then 7 else 8])
    U (h := [0, 5]) (pool := fun _ (i : Fin (m + 1)) => [(i : ℕ) % 2, 6 + i])
    (fun _ i => unmarkedCrowd_exclusive m i)
  exact ⟨j, third_lt_cred hU _ (crowdScenario_exclusive
    (fun _ i => unmarkedCrowd_exclusive m i) j) (unmarkedCrowd_possible m j), hj⟩

/-- For every universal machine there is a crowd size beyond which some candidate `j` of the
unmarked crowd has strictly less credence in heads than early-label Beauty has. The roles can be
exchanged (`beautyCrowd_cred_lt_markedSailor_cred`). -/
theorem unmarkedCrowd_cred_lt_earlyBeauty_cred {U : MonoMachine Code} (hU : Universal U) :
    ∃ c : ℕ, ∀ m : ℕ, 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c →
      ∃ j, (unmarkedCrowd m j).cred (testWeight U) [0, 5] <
        earlyBeauty.cred (testWeight U) [0, 2] := by
  obtain ⟨c, hc⟩ := exists_crowd_cred_lt_cred hU (computable_headI_lt 2)
  refine ⟨c, fun m hm => hc earlyBeauty [0, 2] earlyBeauty_exclusive earlyBeauty_possible ?_ ?_
    _ _ m _ _ [0, 5] (fun _ i => unmarkedCrowd_exclusive m i) hm⟩
  · intro ω s; cases s <;> simp [earlyBeauty]
  · intro ω i; simp [earlyBeauty]

/-- The crowd-size hypothesis of `unmarkedCrowd_cred_lt_earlyBeauty_cred` is met by
`m + 1 = 2 ^ (c + 2)`. -/
theorem two_mul_inv_lt (c : ℕ) :
    2 * (((2 ^ (c + 2) - 1 + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c := by
  have h1 : 2 ^ (c + 2) - 1 + 1 = 2 ^ (c + 2) := Nat.sub_add_cancel Nat.one_le_two_pow
  have h2 : (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (c + 2))⁻¹ = 2⁻¹ ^ c * 2⁻¹ := by
    rw [ENNReal.inv_pow, pow_add, pow_two]
    calc (2 : ℝ≥0∞) * (2⁻¹ ^ c * (2⁻¹ * 2⁻¹)) = 2⁻¹ ^ c * (2 * 2⁻¹ * 2⁻¹) := by ring
      _ = 2⁻¹ ^ c * 2⁻¹ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [h1, Nat.cast_pow, Nat.cast_ofNat, h2]
  calc (2⁻¹ : ℝ≥0∞) ^ c * 2⁻¹ < 2⁻¹ ^ c * 1 :=
        (ENNReal.mul_lt_mul_iff_right (pow_ne_zero _ (by simp))
          (ENNReal.pow_ne_top (by simp))).2 (by simp)
    _ = _ := mul_one _

/-! ### A marked pair is not Beauty, an unmarked crowd member is not the Sailor's child -/

/-- **A marked Sailor's child.** The Amsterdam child lives `[0, 5, 7]` or `[0, 5, 8]`, the
Boston child `[1, 60, 61, 62]` (other symbols, another length, independent of `ω`); both lives
start with a symbol below `2` ("child of this sailor"). The bystander `[9, 5, 7|8]` shares the
Amsterdam child's experiences and not the mark. -/
noncomputable def markedSailor : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Unit
  subject ω s := match s with
    | .A => [0, 5, if ω then 7 else 8]
    | .B => [1, 60, 61, 62]
  other ω _ := [9, 5, if ω then 7 else 8]

theorem markedSailor_exclusive : markedSailor.Exclusive [0, 5] := by
  intro ω
  simp [markedSailor]

theorem markedSailor_possible : markedSailor.Possible [0, 5] :=
  ⟨true, by simp [markedSailor], by simp [markedSailor]⟩

/-- **The marked Sailor's child has early-label Beauty's interval, with the same constants.** -/
theorem markedSailor_same_interval {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ,
      ((3 - 2⁻¹ ^ c₁)⁻¹ ≤ earlyBeauty.cred (testWeight U) [0, 2] ∧
        earlyBeauty.cred (testWeight U) [0, 2] ≤ (2 + 2⁻¹ ^ c₂)⁻¹) ∧
      ((3 - 2⁻¹ ^ c₁)⁻¹ ≤ markedSailor.cred (testWeight U) [0, 5] ∧
        markedSailor.cred (testWeight U) [0, 5] ≤ (2 + 2⁻¹ ^ c₂)⁻¹) := by
  obtain ⟨c₁, h₁⟩ := exists_inv_le_cred_of_subjectClass hU (computable_headI_lt 2)
  obtain ⟨c₂, h₂⟩ := exists_cred_le_of_label hU (computable_headI_lt 1)
  refine ⟨c₁, c₂, ⟨h₁ _ _ earlyBeauty_exclusive earlyBeauty_possible ?_ ?_,
    h₂ _ _ earlyBeauty_exclusive ?_ ?_⟩,
    ⟨h₁ _ _ markedSailor_exclusive markedSailor_possible ?_ ?_,
    h₂ _ _ markedSailor_exclusive ?_ ?_⟩⟩
  · intro ω s; cases s <;> simp [earlyBeauty]
  · intro ω i; simp [earlyBeauty]
  · intro ω; simp [earlyBeauty]
  · intro ω; simp [earlyBeauty]
  · intro ω s; cases s <;> simp [markedSailor]
  · intro ω i; simp [markedSailor]
  · intro ω; simp [markedSailor]
  · intro ω; simp [markedSailor]

/-- **Early-label Beauty in a crowd.** Copy `A` lives `[0, 2, 3|4]`; the possible copy is one of
the `m + 1` occupants of rooms `1, …, m + 1`, all with the same experiences. Every candidate's
life is `A`'s with the first symbol replaced. -/
noncomputable abbrev beautyCrowd (m : ℕ) (j : Fin (m + 1)) : Scenario ℕ :=
  crowdScenario (Ω := Bool) (fun _ => 2⁻¹) sum_bool_inv_two
    (fun ω => [0, 2, if ω then 3 else 4]) (fun ω i => [(i : ℕ) + 1, 2, if ω then 3 else 4]) j

theorem beautyCrowd_exclusive (m : ℕ) (ω : Bool) (i : Fin (m + 1)) :
    ¬[0, 2] <+: [(i : ℕ) + 1, 2, if ω then 3 else 4] := by
  simp

/-- The crowd bound holds verbatim for Beauty in a crowd. -/
theorem beautyCrowd_cred (U : MonoMachine Code) (m : ℕ) :
    ∃ j, (beautyCrowd m j).cred (testWeight U) [0, 2] ≤ (3 - 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹)⁻¹ :=
  exists_crowd_cred_le (μ := fun _ : Bool => 2⁻¹) (hμ := sum_bool_inv_two)
    (a := fun ω => [0, 2, if ω then 3 else 4]) U (h := [0, 2])
    (pool := fun ω (i : Fin (m + 1)) => [(i : ℕ) + 1, 2, if ω then 3 else 4])
    (fun ω i => beautyCrowd_exclusive m ω i)

/-- **Negative test: the comparison reverses.** With the roles exchanged in
`exists_crowd_cred_lt_cred`, some crowd Beauty has strictly less credence in heads than the
marked Sailor's child. -/
theorem beautyCrowd_cred_lt_markedSailor_cred {U : MonoMachine Code} (hU : Universal U) :
    ∃ c : ℕ, ∀ m : ℕ, 2 * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ < 2⁻¹ ^ c →
      ∃ j, (beautyCrowd m j).cred (testWeight U) [0, 2] <
        markedSailor.cred (testWeight U) [0, 5] := by
  obtain ⟨c, hc⟩ := exists_crowd_cred_lt_cred hU (computable_headI_lt 2)
  refine ⟨c, fun m hm => hc markedSailor [0, 5] markedSailor_exclusive markedSailor_possible ?_ ?_
    _ _ m _ _ [0, 2] (fun ω i => beautyCrowd_exclusive m ω i) hm⟩
  · intro ω s; cases s <;> simp [markedSailor]
  · intro ω i; simp [markedSailor]

/-! ### Late-label Beauty -/

/-- **Late-label Beauty** (§1.6): both copies see `2`, then `3` or `4`, then their label. No
bystander. -/
noncomputable def lateBeauty : Scenario ℕ where
  Ω := Bool
  μ _ := 2⁻¹
  sum_μ := sum_bool_inv_two
  ι := Empty
  subject ω s := [2, if ω then 3 else 4, match s with | .A => 0 | .B => 1]
  other _ i := i.elim

/-- The class "the third letter is below `n`" is computable. -/
theorem computable_getD_two_lt (n : ℕ) : Computable fun x : List ℕ => decide (x.getD 2 7 < n) :=
  (Primrec.nat_lt.comp ((Primrec.list_getD 7).comp Primrec.id (Primrec.const 2))
    (Primrec.const n)).decide.to_comp

theorem lateBeauty_exclusive : lateBeauty.Exclusive [2, 3, 0] := by
  intro ω
  refine ⟨?_, fun i => i.elim⟩
  cases ω <;> simp [lateBeauty]

/-- After the label, late-label Beauty has the two-sided bound of `earlyBeauty_cred`. -/
theorem lateBeauty_cred_after {U : MonoMachine Code} (hU : Universal U) :
    ∃ c₁ c₂ : ℕ, (3 - 2⁻¹ ^ c₁)⁻¹ ≤ lateBeauty.cred (testWeight U) [2, 3, 0] ∧
      lateBeauty.cred (testWeight U) [2, 3, 0] ≤ (2 + 2⁻¹ ^ c₂)⁻¹ := by
  obtain ⟨c₁, h₁⟩ := exists_inv_le_cred_of_subjectClass hU (computable_getD_two_lt 2)
  obtain ⟨c₂, h₂⟩ := exists_cred_le_of_label hU (computable_getD_two_lt 1)
  refine ⟨c₁, c₂, h₁ _ _ lateBeauty_exclusive ⟨true, by simp [lateBeauty], by simp [lateBeauty]⟩
    ?_ ?_, h₂ _ _ lateBeauty_exclusive ?_ ?_⟩
  · intro ω s; cases s <;> simp [lateBeauty]
  · intro ω i; exact i.elim
  · intro ω; simp [lateBeauty]
  · intro ω; simp [lateBeauty]

open Classical in
/-- **Negative test: before the label, a content test can still be a thirder.** The evidence
`[2]` is shared by both copies. The test "my label will be `0`" reads the complete life, so its
bridge is silent in the heads world where only `B` exists; a weighting concentrated on it gives
heads the credence `1/3`. -/
theorem lateBeauty_cred_before_eq_third :
    ∃ wt : Code → ℝ≥0∞, ∑' e, wt e ≤ 1 ∧ lateBeauty.cred wt [2] = 3⁻¹ := by
  obtain ⟨eA, hA⟩ := exists_code_accepts (computable_getD_two_lt 1)
  have accA : ∀ ω, Accepts eA (lateBeauty.subject ω .A) := fun ω =>
    (hA _).2 (by simp [lateBeauty])
  have accB : ∀ ω, ¬Accepts eA (lateBeauty.subject ω .B) := fun ω hacc => by
    have := (hA _).1 hacc
    simp [lateBeauty] at this
  have hsum : ∑' e, (if e = eA then (1 : ℝ≥0∞) else 0) = 1 := tsum_ite_eq eA 1
  have hmass : ∀ w, lateBeauty.mass (fun e => if e = eA then (1 : ℝ≥0∞) else 0) w [2] =
      lateBeauty.rho eA w [2] := fun w => by
    unfold Scenario.mass
    rw [tsum_eq_single eA (fun e he => by simp [he])]
    simp
  have hsel : ∀ (w : World) (ω : lateBeauty.Ω), lateBeauty.selMass eA w ω [2] =
      if w.coin = .T ∨ w.aux = .A then 1 else 0 := fun w ω => by
    have hall : ∀ inst : DecidablePred fun p : lateBeauty.Person => [2] <+: lateBeauty.life ω p,
        @Finset.filter _ (fun p => [2] <+: lateBeauty.life ω p) inst (lateBeauty.passers eA w ω) =
        lateBeauty.passers eA w ω := by
      intro inst
      refine filter_true_of_mem fun p _ => ?_
      rcases p with s | i
      · cases s <;> simp [Scenario.life, lateBeauty]
      · exact i.elim
    have hcrowd : lateBeauty.crowd eA ω = 0 := by
      unfold Scenario.crowd
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun i => i.elim
    rw [Scenario.selMass, hall, Scenario.card_passers, hcrowd]
    by_cases hw : w.coin = .T ∨ w.aux = .A <;> simp [hw, accA ω, accB ω]
  have hrho : ∀ w : World, lateBeauty.rho eA w [2] =
      4⁻¹ * (if w.coin = .T ∨ w.aux = .A then 1 else 0) := fun w => by
    unfold Scenario.rho
    simp only [hsel]
    rw [← Finset.sum_mul, lateBeauty.sum_μ, one_mul]
  refine ⟨_, hsum.le, ?_⟩
  simp only [Scenario.cred, Scenario.headsMass, Scenario.tailsMass, hmass, hrho]
  simp only [reduceCtorEq, false_or, ↓reduceIte, mul_one, mul_zero, add_zero, true_or]
  rw [four_inv_add_four_inv, ENNReal.div_eq_inv_mul]
  have e4 : (4 : ℝ≥0∞)⁻¹ + 2⁻¹ = 3 * 4⁻¹ := by
    rw [← four_inv_add_four_inv]; ring
  rw [e4, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

end Instances

/-! ### Stream-blind bridges: the collapse persists

A *stream-blind* bridge selects among the experimental subjects by their place in the world, not
by the content of their lives. These bridges are not in the mixture above. This section shows
what they would do: for evidence exclusive to `A` their stream weights depend on the scenario
only through the probability that `A`'s life begins with the evidence, so they give the same
credence in every scenario. -/

section StreamBlind

open Classical in
/-- Uniform selection among the present subjects whose place is in `t`, outputting the selected
stream; silent if there is none. `sSel S t w ω h` is the probability that the output begins
with `h`. -/
noncomputable def sSel (S : Scenario α) (t : Side → Bool) (w : World) (ω : S.Ω) (h : List α) :
    ℝ≥0∞ :=
  (#(univ.filter fun s : Side => ((w.coin = .T ∨ w.aux = s) ∧ t s = true) ∧ h <+: S.subject ω s) :
    ℝ≥0∞) / #(univ.filter fun s : Side => (w.coin = .T ∨ w.aux = s) ∧ t s = true)

/-- The stream weight of `h` in the world `w` under the stream-blind bridge `t`. -/
noncomputable def sRho (S : Scenario α) (t : Side → Bool) (w : World) (h : List α) : ℝ≥0∞ :=
  4⁻¹ * ∑ ω, S.μ ω * sSel S t w ω h

open Classical in
/-- The probability that subject `A`'s life begins with `h`. -/
noncomputable def ell (S : Scenario α) (h : List α) : ℝ≥0∞ :=
  ∑ ω, S.μ ω * (if h <+: S.subject ω .A then 1 else 0)

/-- The stream-blind census over the two subjects (SSA with the minimal reference class). -/
def pairT : Side → Bool := fun _ => true

/-- The stream-blind address of subject `A`, silent if `A` does not exist (SIA). -/
def addrT : Side → Bool := fun s => decide (s = .A)

/-- Heads mass of the mixture `W · address + W' · subject census`. -/
noncomputable def sHeads (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  W * (sRho S addrT ⟨.H, .A⟩ h + sRho S addrT ⟨.H, .B⟩ h) +
    W' * (sRho S pairT ⟨.H, .A⟩ h + sRho S pairT ⟨.H, .B⟩ h)

/-- Tails mass of the mixture `W · address + W' · subject census`. -/
noncomputable def sTails (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  W * (sRho S addrT ⟨.T, .A⟩ h + sRho S addrT ⟨.T, .B⟩ h) +
    W' * (sRho S pairT ⟨.T, .A⟩ h + sRho S pairT ⟨.T, .B⟩ h)

/-- Credence in heads of the mixture `W · address + W' · subject census`. -/
noncomputable def sCred (S : Scenario α) (W W' : ℝ≥0∞) (h : List α) : ℝ≥0∞ :=
  sHeads S W W' h / (sHeads S W W' h + sTails S W W' h)

variable {S : Scenario α} {h : List α}

theorem card_filter_side (P : Side → Prop) [DecidablePred P] :
    #(univ.filter P) = (if P .A then 1 else 0) + (if P .B then 1 else 0) := by
  simp only [card_filter, Side.sum_eq]

section
open Classical

omit [Primcodable α] in
theorem sSel_pairT (hex : S.Exclusive h) (ω : S.Ω) :
    sSel S pairT ⟨.H, .A⟩ ω h = (if h <+: S.subject ω .A then 1 else 0) ∧
    sSel S pairT ⟨.H, .B⟩ ω h = 0 ∧
    (∀ s, sSel S pairT ⟨.T, s⟩ ω h = 2⁻¹ * (if h <+: S.subject ω .A then 1 else 0)) := by
  have hB := (hex ω).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · simp only [sSel, card_filter, Side.sum_eq, pairT]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA]
  · simp only [sSel, card_filter, Side.sum_eq, pairT]
    simp [hB]
  · simp only [sSel, card_filter, Side.sum_eq, pairT]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA, hB, one_add_one_eq_two]

omit [Primcodable α] in
theorem sSel_addrT (ω : S.Ω) :
    sSel S addrT ⟨.H, .A⟩ ω h = (if h <+: S.subject ω .A then 1 else 0) ∧
    sSel S addrT ⟨.H, .B⟩ ω h = 0 ∧
    (∀ s, sSel S addrT ⟨.T, s⟩ ω h = (if h <+: S.subject ω .A then 1 else 0)) := by
  refine ⟨?_, ?_, fun s => ?_⟩
  · unfold sSel; rw [card_filter_side, card_filter_side]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA, addrT]
  · unfold sSel; rw [card_filter_side, card_filter_side]
    simp [addrT]
  · unfold sSel; rw [card_filter_side, card_filter_side]
    by_cases hA : h <+: S.subject ω .A <;> simp [hA, addrT]

omit [Primcodable α] in
/-- The heads mass depends on the scenario only through `ell`. -/
theorem sHeads_eq (hex : S.Exclusive h) (W W' : ℝ≥0∞) :
    sHeads S W W' h = (W + W') * (4⁻¹ * ell S h) := by
  simp only [sHeads, sRho, (sSel_pairT hex _).1, (sSel_pairT hex _).2.1, (sSel_addrT _).1,
    (sSel_addrT _).2.1, mul_zero, sum_const_zero, add_zero, ell]
  ring

omit [Primcodable α] in
/-- The tails mass depends on the scenario only through `ell`. -/
theorem sTails_eq (hex : S.Exclusive h) (W W' : ℝ≥0∞) :
    sTails S W W' h = (2 * W + W') * (4⁻¹ * ell S h) := by
  have e : ∀ x : ℝ≥0∞, x = 2 * (2⁻¹ * x) := fun x => by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simp only [sTails, sRho, (sSel_pairT hex _).2.2, (sSel_addrT _).2.2, ell]
  have : ∑ ω, S.μ ω * (2⁻¹ * (if h <+: S.subject ω .A then (1 : ℝ≥0∞) else 0)) =
      2⁻¹ * ∑ ω, S.μ ω * (if h <+: S.subject ω .A then (1 : ℝ≥0∞) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
  rw [this]
  generalize (∑ ω, S.μ ω * (if h <+: S.subject ω .A then (1 : ℝ≥0∞) else 0)) = L
  calc W * (4⁻¹ * L + 4⁻¹ * L) + W' * (4⁻¹ * (2⁻¹ * L) + 4⁻¹ * (2⁻¹ * L))
      = 2 * W * (4⁻¹ * L) + W' * (4⁻¹ * (2 * (2⁻¹ * L))) := by ring
    _ = (2 * W + W') * (4⁻¹ * L) := by rw [← e]; ring

end

omit [Primcodable α] in
/-- **Stream-blind bridges give the same credence in any two scenarios with the same `ell`**,
whatever the lives, the bystanders and the weights. -/
theorem sCred_eq_of_ell_eq {S' : Scenario α} {h' : List α} (hex : S.Exclusive h)
    (hex' : S'.Exclusive h') (hl : ell S h = ell S' h') (W W' : ℝ≥0∞) :
    sCred S W W' h = sCred S' W W' h' := by
  simp only [sCred, sHeads_eq hex, sTails_eq hex, sHeads_eq hex', sTails_eq hex', hl]

theorem ell_earlyBeauty : ell earlyBeauty [0, 2] = 1 := by
  unfold ell
  refine (Fintype.sum_bool (α := ℝ≥0∞) _).trans ?_
  simp [earlyBeauty, ENNReal.inv_two_add_inv_two]

theorem ell_unmarkedCrowd (m : ℕ) (j : Fin (m + 1)) : ell (unmarkedCrowd m j) [0, 5] = 1 := by
  simp [ell]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- **Negative test: with stream-blind bridges the collapse persists.** Under the stream-blind
address and subject-census bridges, at any weights, every member of every unmarked crowd has
exactly early-label Beauty's credence. -/
theorem unmarkedCrowd_sCred_eq_earlyBeauty (W W' : ℝ≥0∞) (m : ℕ) (j : Fin (m + 1)) :
    sCred (unmarkedCrowd m j) W W' [0, 5] = sCred earlyBeauty W W' [0, 2] :=
  sCred_eq_of_ell_eq
    (crowdScenario_exclusive (fun _ i => unmarkedCrowd_exclusive m i) j) earlyBeauty_exclusive
    ((ell_unmarkedCrowd m j).trans ell_earlyBeauty.symm) W W'

/-- The stream-blind subject census alone makes every crowd member exactly a halfer: the bound
of `exists_crowd_cred_le` is a property of content tests. -/
theorem unmarkedCrowd_sCred_census (m : ℕ) (j : Fin (m + 1)) :
    sCred (unmarkedCrowd m j) 0 1 [0, 5] = 2⁻¹ := by
  have hex := crowdScenario_exclusive (μ := fun _ : Bool => (2 : ℝ≥0∞)⁻¹) (hμ := sum_bool_inv_two)
    (a := fun ω => [0, 5, if ω then 7 else 8]) (fun _ i => unmarkedCrowd_exclusive m i) j
  rw [sCred, sHeads_eq hex, sTails_eq hex, ell_unmarkedCrowd]
  simp only [zero_add, mul_zero, one_mul, mul_one]
  rw [← two_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

end StreamBlind

end SOA.Problems.ContentTestMixture
