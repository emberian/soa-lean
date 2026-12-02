import Mathlib.Computability.RE
import SOA.Problems.BeautySailor
import SOA.Solomonoff.Decomposition
import SOA.Solomonoff.Randomness.LevinSchnorr
import SOA.Solomonoff.Prefix.Bounds
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Coordinate-free causal self-location: Sleeping Beauty vs. the Sailor's Child inside `M`

`SOA.Problems.WorldReadingBridge` modeled a world as an ordered, role-tagged list
`List (ℕ × List α)` in which subject `A` always sat at list position `0` with tag `0`, priced
selectors on a free auxiliary world-reading tape by shortest-program weight `2^{-K}` (`max` rather
than sum over programs), and omitted the description cost of generating the world itself. Under
those three assumptions, position `0` cost `O(1)` in every world, collapsing Incubator Sleeping
Beauty and the Untold Sailor's Child to the same machine-dependent interval.

This module replaces all three assumptions with a coordinate-free, generative sum-over-programs
model inside `SOA.Solomonoff`:

## Main definitions

* `SiteWorld N α`, `realizedCones`, `permuteSites`: an unlabeled configuration of `N` candidate
  sites `Fin N → Option (List α)` with **zero role tags**, its underlying unlabeled
  `Multiset (List α)` of realized observer streams, and permutation of sites by `Equiv.Perm (Fin N)`.
* `siteSlotEmit`, `siteCensusEmit`, `multisetSlotEmit`, `multisetCensusEmit`: uniform site
  sampling (halting on empty sites) and uniform realized-observer census, proved to factor
  exclusively through the unlabeled `Multiset (List α)` of realized causal cones.
* `SymmetricConeModel α`: generative causal-cone models (`.single cone` generating one local
  causal cone on `(Heads, arrive)` and `Tails`, or `.pair cone0 cone1 mode` generating two causal
  cones and selecting via `mode : SelMode`).
* `coneMachine V`: a genuine `MonoMachine (ConeObs α)` driven by fair-coin tape randomness that
  decodes a prefix-free program from `V : PrefixMachine (SymmetricConeModel α)` without halting-time
  bit overhead, draws fair world/selector bits `(coin, aux, selBit)`, and emits the chosen
  observer's complete pre-reveal cone `[Sum.inl c]` followed by the coin reveal `Sum.inr coin`.
* `progWeight V m`: the exact sum-over-programs weight `∑' q, if m ∈ V.run q then 2⁻¹ ^ |q| else 0`
  of all `V`-programs generating `m`.
* `OptimalOn V S` expresses additive optimality for descriptions of models in the class `S`.
  `clonedModelMachine` generates a local cone or a pair with a shared computable origin.
  `globalPairMachine` describes both target cones, and `sailorPairMachine` also allows local descriptions.
* `headsMass V y`, `tailsMass V y`, `credHeads V h`: the exact fair-coin tape probabilities of
  producing `y` on Heads/Tails and the resulting posterior credence in Heads.

## Main results

1. **Strict Permutation Invariance & Negative Test**:
   * `realizedCones_permuteSites`, `siteSlotEmit_permuteSites`, `siteCensusEmit_permuteSites`:
     relabeling internal slots by any `σ : Equiv.Perm (Fin N)` leaves both the realized `Multiset`
     and the induced stream probabilities strictly invariant.
   * `M_coneMachine_swap`, `headsMass_coneMachine_swap`, `credHeads_coneMachine_swap`: swapping
     the two cone slots in every `.pair` program leaves `M (coneMachine V)`, `headsMass`, and
     `credHeads` strictly unchanged on every history (treating subjects `A` and `B` symmetrically).
   * `indexZeroEmit_not_perm_invariant` (*negative test*): privileging slot `0` (as in
     `WorldReadingBridge`) breaks permutation invariance under `Equiv.swap 0 1`.

2. **Exact Generative Sum-Over-Programs Master Formula**:
   * `headsMass_coneMachine_obsPre`, `tailsMass_coneMachine_obsPre`, `credHeads_coneMachine_eq`,
     `cond_coneMachine_reveal_eq_credHeads`: for any completed pre-reveal cone `h`,
     `credHeads V h = (a + 2 * c) / (3 * a + 4 * c)` where
     `a = 2 * singleWeight V h + pairSlotWeight V h` and `c = pairCensusWeight V h` are the exact
     sum-over-programs weights on `V`; at the coin-reveal boundary `h = coneA`, `credHeads V coneA`
     equals the literal Solomonoff predictive probability
     `SOA.Solomonoff.cond (coneMachine V) (obsPre coneA) [Sum.inr true]`.

3. **Local Causal-Cone Separation Theorem**:
   * **Cloned / Shared-Origin Regime (`cloned_regime_cred_bounds`,
     `clonedModelMachine_strictly_between`)**: when `coneB = f coneA` for a computable map `f`
     (Incubator Sleeping Beauty), the class-optimal shared-origin machine assigns slot and census weights
     in a bounded ratio, placing `credHeads V coneA` strictly inside
     `(1/3, 1/2)` (`1/3 + δ₁ ≤ (credHeads V coneA).toReal ≤ 1/2 - δ₂`) uniformly in `KP(coneA)`.
   * **Causally Independent High-Complexity Cones Regime
     (`credHeads_sailorPairMachine_sub_third_le`, `sailor_cred_sub_third_le`,
     `exists_high_complexity_sibling_cone`, `sailor_strictly_lt_cloned_beauty`)**: proved directly
     from the **Coding Theorem in sum form** (`PrefixMachine.Optimal.tsum_programs_le`) and the
     **hard direction of Symmetry of Information** (`PrefixMachine.Optimal.add_K_le_KP`): when
     generating the sibling cone `coneB` requires conditional prefix complexity
     `W.K (coneA, (V₀.KP coneA).toNat) coneB ≥ Δ` while `V` includes optimal local single-cone
     programs for `coneA`, the `2^{-KP(coneA)}` factor cancels and the total sum-over-programs
     weight of all pair-census programs outputting `hA` is suppressed by `O(2^{-Δ})`, giving
     `0 ≤ (credHeads V hA).toReal - 1 / 3 ≤ C * (2⁻¹ : ℝ) ^ Δ` — exponential convergence to
     **`1/3` (thirder)** as `Δ → ∞`, strictly below the Incubator Sleeping Beauty bound!
   * **Global Planet Re-Mixing (`global_planet_remixing`)**: if single-cone local programs are
     omitted so every simulation must generate the global pair `(coneA, coneB)` on both Heads and
     Tails, the `2^{-KP(coneA, coneB)}` factor cancels between slot and census selectors and
     gives credence `3/7` independently of the sibling cone.

## References

* S. Armstrong, *The Stream of Observations Assumption* (`source/post.md` §1.6–1.9) and
  discussion with V. Kosoy (`source/comments.md`).
* R. M. Neal, *Puzzles of anthropic reasoning resolved using full non-indexical conditioning*,
  arXiv:math/0608592 (2006).
* L. A. Levin (1974), P. Gács, Chaitin (1975): coding theorem and symmetry of information
  (`SOA.Solomonoff.DiscreteSemimeasure`, `SOA.Solomonoff.SymmetryOfInformation`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open Nat.Partrec (Code)
open Encodable InformationTheory

namespace SOA.Embedded

open SOA.Solomonoff
open PrefixMachine (progWeight twoPowNeg_KP_le_progWeight)

/-! ### 1. Coordinate-free site worlds, multisets of causal cones, and permutation invariance -/

section CoordinateFree

variable {α : Type*}

/-- An unlabeled physical configuration of `N` candidate sites: each site either holds a realized
observer stream `some c` or is unoccupied (`none`), with **no role tags**. -/
abbrev SiteWorld (N : ℕ) (α : Type*) := Fin N → Option (List α)

/-- Permute the internal site labels of a `SiteWorld` by `σ : Equiv.Perm (Fin N)`. -/
def permuteSites {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : SiteWorld N α) : SiteWorld N α :=
  w ∘ σ

/-- The coordinate-free `Multiset` of realized observer causal cones in `w`. -/
def realizedCones {N : ℕ} (w : SiteWorld N α) : Multiset (List α) :=
  ((Finset.univ : Finset (Fin N)).val.map w).filterMap id

/-- **Coordinate-free invariance**: permuting internal site indices leaves the `Multiset` of
realized causal cones strictly unchanged. -/
theorem realizedCones_permuteSites {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : SiteWorld N α) :
    realizedCones (permuteSites σ w) = realizedCones w := by
  unfold realizedCones permuteSites
  have huniv : (Finset.univ : Finset (Fin N)).val.map σ = (Finset.univ : Finset (Fin N)).val := by
    change Multiset.map σ.toEmbedding (Finset.univ : Finset (Fin N)).val = _
    rw [← Finset.map_val]
    exact congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [← Multiset.map_map, huniv]

section PrefixDecidable

variable [DecidableEq α]

/-- Coordinate-free uniform site-sampling emission probability on an unlabeled `Multiset`:
with `N` total physical sites, each realized cone matching `h` is hit with probability `1 / N`. -/
noncomputable def multisetSlotEmit (N : ℕ) (cones : Multiset (List α)) (h : List α) : ℝ≥0∞ :=
  ((cones.countP fun c => h <+: c) : ℝ≥0∞) / N

/-- Coordinate-free uniform census emission probability on an unlabeled `Multiset`:
pick uniformly among all realized cones in `cones` (`0` if `cones` is empty). -/
noncomputable def multisetCensusEmit (cones : Multiset (List α)) (h : List α) : ℝ≥0∞ :=
  ((cones.countP fun c => h <+: c) : ℝ≥0∞) / cones.card

/-- Direct site-indexed slot emission: pick `i : Fin N` uniformly; output `c` if `w i = some c`,
else halt (`0`). -/
noncomputable def siteSlotEmit {N : ℕ} (w : SiteWorld N α) (h : List α) : ℝ≥0∞ :=
  (∑ i : Fin N, match w i with
    | some c => if h <+: c then (1 : ℝ≥0∞) else 0
    | none => 0) / N

/-- Direct site-indexed census emission: pick uniformly among occupied sites `{i | (w i).isSome}`. -/
noncomputable def siteCensusEmit {N : ℕ} (w : SiteWorld N α) (h : List α) : ℝ≥0∞ :=
  (∑ i : Fin N, match w i with
    | some c => if h <+: c then (1 : ℝ≥0∞) else 0
    | none => 0) / ((Finset.univ.filter fun i : Fin N => (w i).isSome).card : ℝ≥0∞)

/-- Index-`0` privileged emission (the coordinate-dependent selector of `WorldReadingBridge`):
always read site `0` without randomizing over sites. -/
noncomputable def indexZeroEmit {N : ℕ} [NeZero N] (w : SiteWorld N α) (h : List α) : ℝ≥0∞ :=
  match w 0 with
  | some c => if h <+: c then 1 else 0
  | none => 0

private theorem countP_realizedCones {N : ℕ} (w : SiteWorld N α) (h : List α) :
    ((realizedCones w).countP (fun c => h <+: c) : ℝ≥0∞) =
      ∑ i : Fin N, match w i with
        | some c => if h <+: c then (1 : ℝ≥0∞) else 0
        | none => 0 := by
  unfold realizedCones
  have h1 : ∀ m : Multiset (Fin N),
      (((m.map w).filterMap id).countP (fun c => h <+: c) : ℝ≥0∞) =
        (m.map fun i => match w i with
          | some c => if h <+: c then (1 : ℝ≥0∞) else 0
          | none => 0).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons i m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rcases hw : w i with _ | c
      · simp [ih]
      · by_cases hc : h <+: c <;> simp [hc, ih, add_comm]
  exact h1 Finset.univ.val

omit [DecidableEq α] in
private theorem card_realizedCones {N : ℕ} (w : SiteWorld N α) :
    (realizedCones w).card = (Finset.univ.filter fun i : Fin N => (w i).isSome).card := by
  unfold realizedCones Finset.card
  rw [Finset.filter_val]
  generalize (Finset.univ : Finset (Fin N)).val = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i m ih =>
    rcases hw : w i with _ | c <;> simp [hw, ih]

/-- `siteSlotEmit` depends only on `N` and the unlabeled `Multiset` `realizedCones w`. -/
theorem siteSlotEmit_eq_multiset {N : ℕ} (w : SiteWorld N α) (h : List α) :
    siteSlotEmit w h = multisetSlotEmit N (realizedCones w) h := by
  rw [siteSlotEmit, multisetSlotEmit, countP_realizedCones]

/-- `siteCensusEmit` depends only on the unlabeled `Multiset` `realizedCones w`. -/
theorem siteCensusEmit_eq_multiset {N : ℕ} (w : SiteWorld N α) (h : List α) :
    siteCensusEmit w h = multisetCensusEmit (realizedCones w) h := by
  rw [siteCensusEmit, multisetCensusEmit, countP_realizedCones, card_realizedCones]

/-- **Strict Permutation Invariance (Slot)**: relabeling sites by any `σ : Equiv.Perm (Fin N)`
leaves `siteSlotEmit` strictly unchanged. -/
theorem siteSlotEmit_permuteSites {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : SiteWorld N α)
    (h : List α) : siteSlotEmit (permuteSites σ w) h = siteSlotEmit w h := by
  rw [siteSlotEmit_eq_multiset, realizedCones_permuteSites, ← siteSlotEmit_eq_multiset]

/-- **Strict Permutation Invariance (Census)**: relabeling sites by any `σ : Equiv.Perm (Fin N)`
leaves `siteCensusEmit` strictly unchanged. -/
theorem siteCensusEmit_permuteSites {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : SiteWorld N α)
    (h : List α) : siteCensusEmit (permuteSites σ w) h = siteCensusEmit w h := by
  rw [siteCensusEmit_eq_multiset, realizedCones_permuteSites, ← siteCensusEmit_eq_multiset]

/-- **Negative Test (`indexZeroEmit_not_perm_invariant`)**: privileging list/site index `0` (as in
`WorldReadingBridge`) violates coordinate-free permutation invariance under `Equiv.swap 0 1`. -/
theorem indexZeroEmit_not_perm_invariant :
    ∃ (w : SiteWorld 2 Bool) (σ : Equiv.Perm (Fin 2)) (h : List Bool),
      indexZeroEmit (permuteSites σ w) h ≠ indexZeroEmit w h := by
  let w : SiteWorld 2 Bool := fun i => if i = 0 then some [true] else some [false]
  refine ⟨w, Equiv.swap 0 1, [true], ?_⟩
  have h1 : indexZeroEmit w [true] = 1 := by simp [indexZeroEmit, w]
  have h2 : indexZeroEmit (permuteSites (Equiv.swap 0 1) w) [true] = 0 := by
    simp [indexZeroEmit, permuteSites, w]
  rw [h2, h1]
  exact zero_ne_one

end PrefixDecidable

end CoordinateFree

/-! ### 2. Generative causal-cone machines inside `SOA.Solomonoff` with sum-over-programs pricing -/

/-- Selection mode for a multi-cone physical simulation: uniform site sampling (`slot`) or
uniform census over realized observers (`census`). -/
inductive SelMode : Type
  | slot
  | census
  deriving DecidableEq, Repr

/-- `SelMode` is computably equivalent to `Bool`. -/
def SelMode.equivBool : SelMode ≃ Bool where
  toFun
    | .slot => false
    | .census => true
  invFun b := bif b then .census else .slot
  left_inv m := by cases m <;> rfl
  right_inv b := by cases b <;> rfl

instance : Finite SelMode := Finite.of_equiv Bool SelMode.equivBool.symm

instance : Primcodable SelMode := Primcodable.ofEquiv Bool SelMode.equivBool

/-- A **generative causal-cone model** over pre-reveal observation alphabet `α`:
* `single cone`: generates a single local causal cone `cone` when the local arrival boundary holds
  (`coin = true ∧ aux = true` on Heads, or `coin = false` on Tails), and no observer (`[]`) on
  `(coin = true ∧ aux = false)`.
* `pair cone0 cone1 mode`: generates two causal cones (`cone0` at site 0 on `(Heads, true)`,
  `cone1` at site 1 on `(Heads, false)`, and both `(cone0, cone1)` on `Tails`), then selects an
  output stream via `mode` (`slot` or `census`). -/
inductive SymmetricConeModel (α : Type) : Type
  | single (cone : List α)
  | pair (cone0 cone1 : List α) (mode : SelMode)
  deriving DecidableEq

/-- Encoding equivalence of `SymmetricConeModel α` for `Primcodable`. -/
def SymmetricConeModel.equivSum (α : Type) :
    SymmetricConeModel α ≃ List α ⊕ (List α × List α × SelMode) where
  toFun
    | .single c => .inl c
    | .pair c0 c1 m => .inr (c0, c1, m)
  invFun
    | .inl c => .single c
    | .inr (c0, c1, m) => .pair c0 c1 m
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with c | ⟨c0, c1, m⟩ <;> rfl

instance {α : Type} [Primcodable α] : Primcodable (SymmetricConeModel α) :=
  Primcodable.ofEquiv _ (SymmetricConeModel.equivSum α)

/-- Swap the two internal site slots of any `.pair` model. -/
def SymmetricConeModel.swap {α : Type} : SymmetricConeModel α → SymmetricConeModel α
  | .single c => .single c
  | .pair c0 c1 m => .pair c1 c0 m

@[simp]
theorem SymmetricConeModel.swap_swap {α : Type} (m : SymmetricConeModel α) :
    m.swap.swap = m := by
  cases m <;> rfl

/-- Self-equivalence induced by `SymmetricConeModel.swap`. -/
def SymmetricConeModel.swapEquiv (α : Type) : SymmetricConeModel α ≃ SymmetricConeModel α where
  toFun := SymmetricConeModel.swap
  invFun := SymmetricConeModel.swap
  left_inv := SymmetricConeModel.swap_swap
  right_inv := SymmetricConeModel.swap_swap

private theorem primrec_equivSum_toFun {α : Type} [Primcodable α] :
    Primrec (SymmetricConeModel.equivSum α) :=
  Primrec.of_equiv

private theorem primrec_equivSum_invFun {α : Type} [Primcodable α] :
    Primrec (SymmetricConeModel.equivSum α).symm :=
  Primrec.of_equiv_symm

theorem computable_symmetricConeModel_swap {α : Type} [Primcodable α] :
    Computable (SymmetricConeModel.swap (α := α)) := by
  have hsumSwap : Primrec fun s : List α ⊕ (List α × List α × SelMode) =>
      (Sum.casesOn s (fun c => Sum.inl c) (fun p => Sum.inr (p.2.1, p.1, p.2.2)) :
        List α ⊕ (List α × List α × SelMode)) := by
    primrec_tac
  refine ((primrec_equivSum_invFun.comp
    (hsumSwap.comp primrec_equivSum_toFun)).to_comp).of_eq fun m => ?_
  cases m <;> rfl

/-- A completed pre-reveal cone is one observation, followed by the coin reveal. -/
abbrev ConeObs (α : Type) := List α ⊕ Bool

def obsPre {α : Type} (h : List α) : List (ConeObs α) := [.inl h]

def obsFull {α : Type} (c : List α) (coin : Bool) : List (ConeObs α) := [.inl c, .inr coin]

@[simp] theorem obsPre_ne_nil {α : Type} (h : List α) : obsPre h ≠ [] := List.cons_ne_nil _ _

@[simp] theorem obsPre_prefix_obsFull_iff {α : Type} {h c : List α} {coin : Bool} :
    obsPre h <+: obsFull c coin ↔ h = c := by simp [obsPre, obsFull]

@[simp] theorem obsFull_prefix_obsFull_iff {α : Type} {h c : List α} {b coin : Bool} :
    obsFull h b <+: obsFull c coin ↔ h = c ∧ b = coin := by simp [obsFull]

/-- Evaluate a `SymmetricConeModel α` on fair world bits `(coin, aux, selBit)`. -/
def evalConeModel {α : Type} (m : SymmetricConeModel α) (coin aux selBit : Bool) :
    List (ConeObs α) :=
  match m with
  | .single c =>
      bif (coin && !aux) then [] else obsFull c coin
  | .pair c0 c1 .slot =>
      bif coin then
        (bif selBit then (bif aux then obsFull c0 true else [])
         else (bif aux then [] else obsFull c1 true))
      else
        (bif selBit then obsFull c0 false else obsFull c1 false)
  | .pair c0 c1 .census =>
      bif coin then
        (bif aux then obsFull c0 true else obsFull c1 true)
      else
        (bif selBit then obsFull c0 false else obsFull c1 false)

section MachineConstruction

variable {α : Type} [Primcodable α]

/-- Run function of `coneMachine V`: decode `m : SymmetricConeModel α` at prefix length `j = V.idx p`,
and once `j + 3 ≤ p.length`, evaluate `m` on the next three tape bits `(p[j], p[j+1], p[j+2])`. -/
noncomputable def coneMachineRun (V : PrefixMachine (SymmetricConeModel α)) (p : List Bool) :
    List (ConeObs α) :=
  match V.cand p (V.idx p) with
  | none => []
  | some m =>
      bif decide (V.idx p + 3 ≤ p.length) then
        evalConeModel m (p.getD (V.idx p) false) (p.getD (V.idx p + 1) false)
          (p.getD (V.idx p + 2) false)
      else []

theorem coneMachineRun_mono (V : PrefixMachine (SymmetricConeModel α)) (p p' : List Bool)
    (hpp : p <+: p') : coneMachineRun V p <+: coneMachineRun V p' := by
  unfold coneMachineRun
  rcases hc : V.cand p (V.idx p) with - | m
  · exact List.nil_prefix
  · dsimp only
    rcases hlen : decide (V.idx p + 3 ≤ p.length) with _ | _
    · exact List.nil_prefix
    · simp only [decide_eq_true_eq] at hlen
      have hj : V.idx p ≤ p.length := Nat.findGreatest_le _
      have hcand' : V.cand p' (V.idx p) = some m := V.cand_mono hj hpp hc
      have hidx := V.idx_eq_of_cand (hj.trans hpp.length_le) hcand'
      have hcand'' : V.cand p' (V.idx p') = some m := hidx ▸ hcand'
      have hlen' : decide (V.idx p + 3 ≤ p'.length) = true :=
        decide_eq_true (hlen.trans hpp.length_le)
      obtain ⟨t, rfl⟩ := hpp
      have hg : ∀ k, k < p.length → (p ++ t).getD k false = p.getD k false := fun k hk => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
      rw [hcand'', hidx]
      dsimp only
      rw [hlen', Bool.cond_true, Bool.cond_true,
        hg (V.idx p) (by omega), hg (V.idx p + 1) (by omega), hg (V.idx p + 2) (by omega)]

private def whichCone (flags : Bool × Bool × Bool × Bool × Bool) : Option (Bool × Bool) :=
  let (isPair, isCensus, coin, aux, selBit) := flags
  bif isPair then
    bif isCensus then
      bif coin then (bif aux then some (false, true) else some (true, true))
      else (bif selBit then some (false, false) else some (true, false))
    else
      bif coin then
        (bif selBit then (bif aux then some (false, true) else none)
         else (bif aux then none else some (true, true)))
      else
        (bif selBit then some (false, false) else some (true, false))
  else
    bif (coin && !aux) then none else some (false, coin)

private def unpackModel {α : Type} : SymmetricConeModel α → (Bool × Bool) × (List α × List α)
  | .single c => ((false, false), (c, c))
  | .pair c0 c1 m => ((true, SelMode.equivBool m), (c0, c1))

private theorem primrec_unpackModel : Primrec (unpackModel (α := α)) := by
  have hmode : Primrec SelMode.equivBool := Primrec.dom_finite SelMode.equivBool
  have hsum : Primrec fun s : List α ⊕ (List α × List α × SelMode) =>
      (Sum.casesOn s (fun c => ((false, false), (c, c)))
        (fun p => ((true, SelMode.equivBool p.2.2), (p.1, p.2.1))) :
        (Bool × Bool) × (List α × List α)) := by
    primrec_tac [hmode]
  exact (hsum.comp primrec_equivSum_toFun).of_eq fun m => by cases m <;> rfl

private theorem evalConeModel_computable :
    Computable fun x : SymmetricConeModel α × Bool × Bool × Bool =>
      evalConeModel x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hwhich : Primrec whichCone := Primrec.dom_finite whichCone
  have hall : Primrec fun x : SymmetricConeModel α × Bool × Bool × Bool =>
      (Option.casesOn
        (whichCone ((unpackModel x.1).1.1, (unpackModel x.1).1.2, x.2.1, x.2.2.1, x.2.2.2))
        ([] : List (ConeObs α))
        (fun sel => obsFull (bif sel.1 then (unpackModel x.1).2.2 else (unpackModel x.1).2.1)
          sel.2) : List (ConeObs α)) := by
    primrec_tac [hwhich, primrec_unpackModel]
  refine hall.to_comp.of_eq fun ⟨m, c, a, s⟩ => ?_
  cases m with
  | single cone =>
    cases c <;> cases a <;> rfl
  | pair c0 c1 mode =>
    cases mode <;> cases c <;> cases a <;> cases s <;> rfl

theorem coneMachineRun_computable (V : PrefixMachine (SymmetricConeModel α)) :
    Computable (coneMachineRun V) := by
  computable_tac [V.cand_primrec, evalConeModel_computable]

/-- **The generative causal-cone monotone machine** of a prefix machine `V`. -/
noncomputable def coneMachine (V : PrefixMachine (SymmetricConeModel α)) :
    MonoMachine (ConeObs α) where
  run := coneMachineRun V
  mono := coneMachineRun_mono V
  comp := coneMachineRun_computable V

/-! ### Exact tape decomposition and sum-over-programs pricing -/

/-- Tapes on which `V` decodes a model at some prefix `q` and the coin bit `ω |q|` is `true`
(Heads). -/
def headsEvent (V : PrefixMachine (SymmetricConeModel α)) : Set Tape :=
  {ω | ∃ q m, m ∈ V.run q ∧ ω.take q.length = q ∧ ω q.length = true}

theorem measurableSet_headsEvent (V : PrefixMachine (SymmetricConeModel α)) :
    MeasurableSet (headsEvent V) := by
  classical
  have heq : headsEvent V = ⋃ q : List Bool,
      if (V.run q).Dom then
        {ω : Tape | ω.take q.length = q} ∩ (fun ω : Tape => ω q.length) ⁻¹' {true}
      else ∅ := by
    ext ω
    simp only [headsEvent, mem_iUnion, Part.dom_iff_mem]
    constructor
    · rintro ⟨q, m, hm, htake, hc⟩
      refine ⟨q, ?_⟩
      rw [ite_eq_left ⟨m, hm⟩]
      exact ⟨htake, hc⟩
    · rintro ⟨q, hq⟩
      by_cases hd : ∃ m, m ∈ V.run q
      · rw [ite_eq_left hd] at hq
        obtain ⟨m, hm⟩ := hd
        exact ⟨q, m, hm, hq.1, hq.2⟩
      · rw [ite_eq_right hd] at hq
        exact hq.elim
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases hd : (V.run q).Dom
  · rw [ite_eq_left hd]
    exact (measurableSet_take_eq _ _).inter (measurable_pi_apply _ (measurableSet_singleton _))
  · rw [ite_eq_right hd]
    exact MeasurableSet.empty

/-- Characterization of nonempty outputs on `coneMachine V`: `ω ∈ Produces (coneMachine V) y`
iff `ω` begins with a `V`-codeword `q` for `m` and `evalConeModel m` on the next 3 bits begins
with `y`. -/
theorem mem_produces_coneMachine_iff (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) (ω : Tape) :
    ω ∈ Produces (coneMachine V) y ↔
      ∃ q m, m ∈ V.run q ∧ ω.take q.length = q ∧
        y <+: evalConeModel m (ω q.length) (ω (q.length + 1)) (ω (q.length + 2)) := by
  constructor
  · rintro ⟨n, hn⟩
    change y <+: coneMachineRun V (ω.take n) at hn
    unfold coneMachineRun at hn
    rcases hc : V.cand (ω.take n) (V.idx (ω.take n)) with - | m
    · rw [hc] at hn
      exact absurd (List.prefix_nil.1 hn) hy
    · rw [hc] at hn
      dsimp only at hn
      set j := V.idx (ω.take n)
      rcases hlen : decide (j + 3 ≤ (ω.take n).length) with _ | _
      · rw [hlen] at hn
        exact absurd (List.prefix_nil.1 hn) hy
      · rw [hlen, Bool.cond_true] at hn
        simp only [decide_eq_true_eq, Tape.length_take] at hlen
        have hj : j ≤ (ω.take n).length := by rw [Tape.length_take]; omega
        have hm : m ∈ V.run ((ω.take n).take j) := V.mem_of_cand hc
        rw [Tape.take_take ω (by omega)] at hm
        have hget : ∀ d, j + d < n → (ω.take n).getD (j + d) false = ω (j + d) := fun d hd => by
          simp [Tape.take, List.getD_eq_getElem?_getD, hd]
        rw [show (ω.take n).getD j false = ω j by simpa using hget 0 (by omega),
          hget 1 (by omega), hget 2 (by omega)] at hn
        exact ⟨ω.take j, m, hm, by rw [Tape.length_take], by simpa [Tape.length_take] using hn⟩
  · rintro ⟨q, m, hm, htake, heval⟩
    have hcode : encode m ∈ Code.eval V.code (encode q) := by
      rw [V.eval_code]
      exact Part.mem_map _ hm
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hcode
    set n := max s (q.length + 3)
    refine ⟨n, ?_⟩
    change y <+: coneMachineRun V (ω.take n)
    have hcand : V.cand (ω.take n) q.length = some m := by
      have hlen : (ω.take n).length = n := Tape.length_take _ _
      have ht : (ω.take n).take q.length = q := by
        rw [Tape.take_take _ (by omega), htake]
      rw [PrefixMachine.cand, hlen, ht, Option.bind_eq_some_iff]
      exact ⟨_, Code.evaln_mono (le_max_left _ _) hs, encodek _⟩
    have hj : q.length ≤ (ω.take n).length := by rw [Tape.length_take]; omega
    have hidx := V.idx_eq_of_cand hj hcand
    unfold coneMachineRun
    rw [hidx, hcand]
    dsimp only
    have hlen' : decide (q.length + 3 ≤ (ω.take n).length) = true := by
      rw [Tape.length_take]
      exact decide_eq_true (le_max_right _ _)
    have hget : ∀ d, q.length + d < n → (ω.take n).getD (q.length + d) false = ω (q.length + d) :=
      fun d hd => by simp [Tape.take, List.getD_eq_getElem?_getD, hd]
    rw [hlen', Bool.cond_true,
      show (ω.take n).getD q.length false = ω q.length by simpa using hget 0 (by omega),
      hget 1 (by omega), hget 2 (by omega)]
    exact heval

/-- **Heads mass** (joint tape probability of Heads and output beginning with `y`), **Tails mass**,
and **credence in Heads** on `coneMachine V`. -/
noncomputable def headsMass (V : PrefixMachine (SymmetricConeModel α)) (y : List (ConeObs α)) :
    ℝ≥0∞ :=
  tapeMeasure (Produces (coneMachine V) y ∩ headsEvent V)

noncomputable def tailsMass (V : PrefixMachine (SymmetricConeModel α)) (y : List (ConeObs α)) :
    ℝ≥0∞ :=
  tapeMeasure (Produces (coneMachine V) y ∩ (headsEvent V)ᶜ)

noncomputable def credHeads (V : PrefixMachine (SymmetricConeModel α)) (h : List α) : ℝ≥0∞ :=
  headsMass V (obsPre h) / M (coneMachine V) (obsPre h)

theorem headsMass_add_tailsMass (V : PrefixMachine (SymmetricConeModel α))
    (y : List (ConeObs α)) :
    headsMass V y + tailsMass V y = M (coneMachine V) y := by
  unfold headsMass tailsMass M
  have := measure_inter_add_sdiff (Produces (coneMachine V) y) (measurableSet_headsEvent V)
    (μ := tapeMeasure)
  rwa [sdiff_eq] at this

/-- The two realized streams, in coordinates used only to implement the uniform selector. -/
private def twoSites {β : Type*} (a b : Option (List β)) : SiteWorld 2 β := ![a, b]

private noncomputable def SelMode.emit {β : Type*} [DecidableEq β] (mode : SelMode)
    (w : SiteWorld 2 β) (y : List β) : ℝ≥0∞ :=
  match mode with
  | .slot => siteSlotEmit w y
  | .census => siteCensusEmit w y

private theorem two_mul_emit {β : Type*} [DecidableEq β] (mode : SelMode) (a b y : List β) :
    2 * mode.emit (twoSites (some a) (some b)) y =
      (if y <+: a then 1 else 0) + (if y <+: b then 1 else 0) := by
  have hall : (Finset.univ.filter fun i : Fin 2 => ((twoSites (some a) (some b)) i).isSome) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases i <;> rfl
  cases mode <;> simp only [SelMode.emit, siteSlotEmit, siteCensusEmit, hall] <;> simp [Fin.sum_univ_two,
    twoSites, div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem emit_twoSites_swap {β : Type*} [DecidableEq β] (mode : SelMode) (a b : Option (List β)) (y : List β) :
    mode.emit (twoSites b a) y = mode.emit (twoSites a b) y := by
  have h : twoSites b a = permuteSites (Equiv.swap 0 1) (twoSites a b) := by
    funext i
    fin_cases i <;> simp [twoSites, permuteSites]
  rw [h]
  cases mode
  · apply siteSlotEmit_permuteSites
  · apply siteCensusEmit_permuteSites

/-- On heads exactly one site is occupied, in either orientation. On tails both are occupied.
The result counts the four equally probable orientation and selector outcomes. -/
private noncomputable def sitePairCount {β : Type*} [DecidableEq β] (mode : SelMode)
    (coin : Bool) (a b y : List β) : ℝ≥0∞ :=
  if coin then 2 * mode.emit (twoSites (some a) none) y + 2 * mode.emit (twoSites none (some b)) y
  else 2 * (2 * mode.emit (twoSites (some a) (some b)) y)

private theorem two_mul_single_site {β : Type*} [DecidableEq β] (mode : SelMode) (a y : List β) :
    2 * mode.emit (twoSites (some a) none) y =
      (if mode = .slot then 1 else 2) * (if y <+: a then 1 else 0) := by
  have hocc : (Finset.univ.filter fun i : Fin 2 => ((twoSites (some a) none) i).isSome) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i
    · exact iff_of_true rfl rfl
    · change false = true ↔ (1 : Fin 2) = 0
      decide
  cases mode <;> simp only [SelMode.emit, siteSlotEmit, siteCensusEmit, hocc] <;>
    simp [twoSites, Fin.sum_univ_two, div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem sitePairCount_eq {β : Type*} [DecidableEq β] (mode : SelMode) (coin : Bool)
    (a b y : List β) : sitePairCount mode coin a b y =
      (if coin && SelMode.equivBool mode == false then 1 else 2) *
        ((if y <+: a then 1 else 0) + (if y <+: b then 1 else 0)) := by
  cases coin
  · simp [sitePairCount, two_mul_emit]
  · simp only [sitePairCount, ite_true, emit_twoSites_swap mode (some b) none, two_mul_single_site]
    cases mode <;> simp [SelMode.equivBool, mul_add]

/-- Joint coin and observation mass. A single-cone model assigns the same stream to
both possible orientations and uses the uniform slot selector. -/
noncomputable def emitModel [DecidableEq α] (m : SymmetricConeModel α) (coin : Bool)
    (y : List (ConeObs α)) : ℝ≥0∞ :=
  if y = [] then 8⁻¹ * 4 else 8⁻¹ * match m with
    | .single c => sitePairCount .slot coin (obsFull c coin) (obsFull c coin) y
    | .pair a b mode => sitePairCount mode coin (obsFull a coin) (obsFull b coin) y

omit [Primcodable α] in
private theorem emitModel_eq_sum [DecidableEq α] (m : SymmetricConeModel α) (coin : Bool)
    (y : List (ConeObs α)) :
    emitModel m coin y = 8⁻¹ * ∑ a : Bool, ∑ b : Bool,
      if y <+: evalConeModel m coin a b then (1 : ℝ≥0∞) else 0 := by
  by_cases hy : y = []
  · subst y
    simp [emitModel]
    norm_num
  have hem : ¬ y <+: [] := mt List.prefix_nil.1 hy
  cases m with
  | single c =>
    cases coin <;> simp only [emitModel, ite_eq_right hy, sitePairCount_eq, Fintype.sum_bool, evalConeModel]
      <;> simp [hem, SelMode.equivBool, mul_add]
    split_ifs <;> norm_num
    ring
  | pair a b mode =>
    cases mode <;> cases coin <;>
      simp only [emitModel, ite_eq_right hy, sitePairCount_eq, Fintype.sum_bool, evalConeModel]
      <;> simp [hem, SelMode.equivBool, mul_add] <;> split_ifs <;> norm_num <;> ring

private theorem tapeMeasure_three_bits (P : Bool → Bool → Bool → Prop) [∀ c a s, Decidable (P c a s)] :
    tapeMeasure {θ : Tape | P (θ 0) (θ 1) (θ 2)} =
      8⁻¹ * ∑ c : Bool, ∑ a : Bool, ∑ s : Bool, if P c a s then (1 : ℝ≥0∞) else 0 := by
  classical
  let F : Set (List Bool) := {p | P (p.getD 0 false) (p.getD 1 false) (p.getD 2 false)}
  have h : {θ : Tape | P (θ 0) (θ 1) (θ 2)} = {θ : Tape | θ.take 3 ∈ F} := by
    ext θ
    simp [F, Tape.take]
  rw [h, tapeMeasure_take_mem, mul_comm, ← ENNReal.inv_pow]
  rw [show (2 : ℝ≥0∞)^3 = 8 by norm_num]
  congr 1
  have hind (c a s : Bool) : (if P c a s then (1 : ℝ≥0∞) else 0) =
      ((if P c a s then 1 else 0 : ℕ) : ℝ≥0∞) := by split_ifs <;> rfl
  simp only [hind, ← Nat.cast_sum, Nat.cast_inj]
  simp only [bitWords, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.countP_cons, List.countP_nil, F, Set.mem_ofPred_eq, List.getD_cons_zero,
    List.getD_cons_succ, Fintype.sum_bool, decide_eq_true_eq]
  omega

/-- **Exact sum-over-programs decomposition of `headsMass` and `tailsMass`**. -/
theorem mass_coneMachine_coin [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) (coin : Bool) :
    (if coin then headsMass V y else tailsMass V y) =
      ∑' m : SymmetricConeModel α, progWeight V m * emitModel m coin y := by
  classical
  let S (m : SymmetricConeModel α) := {θ : Tape | θ 0 = coin ∧ y <+: evalConeModel m coin (θ 1) (θ 2)}
  have hS_meas : ∀ m : SymmetricConeModel α,
      MeasurableSet {θ : Tape | θ 0 = coin ∧ y <+: evalConeModel m coin (θ 1) (θ 2)} := by
    intro m
    have heqS : {θ : Tape | θ 0 = coin ∧ y <+: evalConeModel m coin (θ 1) (θ 2)} =
        (fun θ : Tape => θ 0) ⁻¹' {coin} ∩
          (fun θ : Tape => (θ 1, θ 2)) ⁻¹'
            {p : Bool × Bool | y <+: evalConeModel m coin p.1 p.2} := by
      ext θ; rfl
    rw [heqS]
    exact (measurable_pi_apply 0 (measurableSet_singleton coin)).inter
      ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
        (Set.to_countable _).measurableSet)
  have hpart : (if coin then headsMass V y else tailsMass V y) =
      tapeMeasure {ω | ∃ q m, m ∈ V.run q ∧ ω.take q.length = q ∧ Tape.shift q.length ω ∈ S m} := by
    have he : (if coin then headsMass V y else tailsMass V y) =
        tapeMeasure (if coin then Produces (coneMachine V) y ∩ headsEvent V
          else Produces (coneMachine V) y ∩ (headsEvent V)ᶜ) := by cases coin <;> rfl
    rw [he]
    congr 1
    ext ω
    simp only [S, Set.mem_ofPred_eq, Tape.shift_apply, zero_add, Nat.add_comm 1, Nat.add_comm 2]
    cases coin
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_inter_iff, mem_compl_iff,
        mem_produces_coneMachine_iff V hy, headsEvent]
      constructor
      · rintro ⟨⟨q, m, hm, ht, hev⟩, hnotH⟩
        have hfalse : ω q.length = false := by
          cases hbit : ω q.length
          · rfl
          · exact absurd ⟨q, m, hm, ht, hbit⟩ hnotH
        exact ⟨q, m, hm, ht, hfalse, hfalse ▸ hev⟩
      · rintro ⟨q, m, hm, ht, hfalse, hev⟩
        refine ⟨⟨q, m, hm, ht, hfalse.symm ▸ hev⟩, ?_⟩
        rintro ⟨q', m', hm', ht', htrue⟩
        obtain ⟨rfl, -⟩ := V.eq_of_take hm hm' ht ht'
        rw [hfalse] at htrue
        exact Bool.noConfusion htrue
    · simp only [↓reduceIte, mem_inter_iff, mem_produces_coneMachine_iff V hy, headsEvent]
      constructor
      · rintro ⟨⟨q, m, hm, ht, hev⟩, ⟨q', m', hm', ht', htrue⟩⟩
        obtain ⟨rfl, -⟩ := V.eq_of_take hm hm' ht ht'
        exact ⟨q, m, hm, ht, htrue, htrue ▸ hev⟩
      · rintro ⟨q, m, hm, ht, htrue, hev⟩
        exact ⟨⟨q, m, hm, ht, htrue.symm ▸ hev⟩, ⟨q, m, hm, ht, htrue⟩⟩
  rw [hpart, V.tapeMeasure_decode_then S hS_meas]
  refine tsum_congr fun m => congrArg (V.progWeight m * ·) ?_
  rw [show tapeMeasure (S m) = _ from tapeMeasure_three_bits
    (fun c a b => c = coin ∧ y <+: evalConeModel m coin a b), emitModel_eq_sum, Fintype.sum_bool]
  cases coin <;> simp

/-! ### Permutation invariance of `coneMachine` under slot swap -/

omit [Primcodable α] in
theorem emitModel_swap [DecidableEq α] (m : SymmetricConeModel α) (coin : Bool)
    (y : List (ConeObs α)) : emitModel m.swap coin y = emitModel m coin y := by
  cases m with
  | single c => rfl
  | pair a b mode =>
    simp only [SymmetricConeModel.swap, emitModel, sitePairCount]
    rw [emit_twoSites_swap mode (some (obsFull a coin)) (some (obsFull b coin)),
      emit_twoSites_swap mode none (some (obsFull b coin)),
      emit_twoSites_swap mode (some (obsFull a coin)) none, add_comm]

theorem progWeight_map_swap (V : PrefixMachine (SymmetricConeModel α)) (m : SymmetricConeModel α) :
    progWeight (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) m =
      progWeight V m.swap := by
  classical
  unfold progWeight PrefixMachine.map
  refine tsum_congr fun q => ?_
  have hiff : m ∈ (V.run q).map SymmetricConeModel.swap ↔ m.swap ∈ V.run q := by
    rw [Part.mem_map_iff]
    exact ⟨fun ⟨m', hm', heq⟩ => heq ▸ m'.swap_swap.symm ▸ hm',
      fun hm => ⟨m.swap, hm, m.swap_swap⟩⟩
  by_cases h : m.swap ∈ V.run q
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]

/-- **Generative Machine Permutation Invariance (`headsMass_coneMachine_swap`, `M_coneMachine_swap`)**:
swapping internal site slots in every simulation leaves `headsMass`, `tailsMass`, `M`, and
`credHeads` strictly invariant on every history. -/
private theorem mass_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) (b : Bool) :
    (if b then headsMass (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) y else
      tailsMass (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) y) =
      (if b then headsMass V y else tailsMass V y) := by
  rw [mass_coneMachine_coin _ hy, mass_coneMachine_coin _ hy, ← (SymmetricConeModel.swapEquiv α).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [SymmetricConeModel.swapEquiv, Equiv.coe_fn_mk]
  rw [progWeight_map_swap, m.swap_swap, emitModel_swap]

theorem headsMass_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) :
    headsMass (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) y =
      headsMass V y := mass_coneMachine_swap V hy true

theorem tailsMass_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) :
    tailsMass (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) y =
      tailsMass V y := mass_coneMachine_swap V hy false

theorem M_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) :
    M (coneMachine (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap)) y =
      M (coneMachine V) y := by
  rw [← headsMass_add_tailsMass, ← headsMass_add_tailsMass,
    headsMass_coneMachine_swap V hy, tailsMass_coneMachine_swap V hy]

theorem credHeads_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    (h : List α) :
    credHeads (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) h =
      credHeads V h := by
  have hy : obsPre h ≠ [] := obsPre_ne_nil h
  rw [credHeads, credHeads, headsMass_coneMachine_swap V hy, M_coneMachine_swap V hy]

end MachineConstruction

/-! ### 3. Master Credence Formula & the Three Causal-Cone Regimes -/

section Regimes

variable {α : Type} [Primcodable α] [DecidableEq α]

/-- Total sum-over-programs weight of single-cone local models matching pre-reveal history `h`. -/
noncomputable def singleWeight (V : PrefixMachine (SymmetricConeModel α)) (h : List α) : ℝ≥0∞ :=
  ∑' m : SymmetricConeModel α, match m with
    | .single c => if h = c then progWeight V m else 0
    | .pair _ _ _ => 0

/-- Multiplicity-weighted sum-over-programs weight of two-cone `slot` models matching `h`. -/
noncomputable def pairSlotWeight (V : PrefixMachine (SymmetricConeModel α)) (h : List α) : ℝ≥0∞ :=
  ∑' m : SymmetricConeModel α, match m with
    | .single _ => 0
    | .pair c0 c1 .slot =>
        progWeight V m * ((if h = c0 then 1 else 0) + (if h = c1 then 1 else 0))
    | .pair _ _ .census => 0

/-- Multiplicity-weighted sum-over-programs weight of two-cone `census` models matching `h`. -/
noncomputable def pairCensusWeight (V : PrefixMachine (SymmetricConeModel α)) (h : List α) : ℝ≥0∞ :=
  ∑' m : SymmetricConeModel α, match m with
    | .single _ => 0
    | .pair _ _ .slot => 0
    | .pair c0 c1 .census =>
        progWeight V m * ((if h = c0 then 1 else 0) + (if h = c1 then 1 else 0))

/-- With a complete cone token there is exactly one matching local model. -/
theorem singleWeight_eq (V : PrefixMachine (SymmetricConeModel α)) (a : List α) :
    singleWeight V a = V.progWeight (.single a) := by
  unfold singleWeight
  rw [tsum_eq_single (.single a)]
  · simp
  · rintro (c | ⟨c,d,v⟩) h
    · simp [show a ≠ c from fun e => h (congrArg SymmetricConeModel.single e.symm)]
    · rfl

private theorem pairWeight_eq_tsum (V : PrefixMachine (SymmetricConeModel α)) (a : List α) (v : SelMode) :
    (match v with | .slot => pairSlotWeight V a | .census => pairCensusWeight V a) =
      ∑' p : List α × List α, V.progWeight (.pair p.1 p.2 v) *
        ((if a = p.1 then 1 else 0) + (if a = p.2 then 1 else 0)) := by
  let g := fun p : List α × List α => SymmetricConeModel.pair p.1 p.2 v
  have hg : Function.Injective g := by rintro ⟨l,r⟩ ⟨c,d⟩ h; simpa [g] using h
  cases v <;> dsimp only [pairSlotWeight, pairCensusWeight] <;> rw [← hg.tsum_eq]
  all_goals
    rintro (c | ⟨l,r,mode⟩) hm
    · exact (hm rfl).elim
    · cases mode <;> first | exact ⟨(l,r),rfl⟩ | exact (hm rfl).elim

private theorem eighth_mul_two : (8⁻¹ : ℝ≥0∞) * 2 = 4⁻¹ := by
  rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private theorem eighth_mul_four : (8⁻¹ : ℝ≥0∞) * 4 = 2⁻¹ := by
  rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

omit [Primcodable α] in
private theorem emitModel_obsPre_heads (m : SymmetricConeModel α) (h : List α) :
    emitModel m true (obsPre h) = match m with
      | .single c => if h = c then 4⁻¹ else 0
      | .pair c0 c1 .slot => 8⁻¹ * ((if h = c0 then 1 else 0) + (if h = c1 then 1 else 0))
      | .pair c0 c1 .census => 4⁻¹ * ((if h = c0 then 1 else 0) + (if h = c1 then 1 else 0)) := by
  cases m with
  | single c =>
    by_cases hc : h = c <;> simp [emitModel, sitePairCount_eq, SelMode.equivBool, hc]
    norm_num [eighth_mul_two]
  | pair a b m => cases m <;> simp [emitModel, sitePairCount_eq, SelMode.equivBool, ← mul_assoc, eighth_mul_two]

omit [Primcodable α] in
private theorem emitModel_obsPre_tails (m : SymmetricConeModel α) (h : List α) :
    emitModel m false (obsPre h) = match m with
      | .single c => if h = c then 2⁻¹ else 0
      | .pair c0 c1 .slot => 4⁻¹ * ((if h = c0 then 1 else 0) + (if h = c1 then 1 else 0))
      | .pair c0 c1 .census => 4⁻¹ * ((if h = c0 then 1 else 0) + (if h = c1 then 1 else 0)) := by
  cases m with
  | single c =>
    by_cases hc : h = c <;> simp [emitModel, sitePairCount_eq, SelMode.equivBool, hc]
    norm_num [eighth_mul_four]
  | pair a b m => cases m <;> simp [emitModel, sitePairCount_eq, ← mul_assoc, eighth_mul_two]

/-- Exact formula for `headsMass V (obsPre h)` in terms of `singleWeight`, `pairSlotWeight`, and
`pairCensusWeight`. -/
theorem headsMass_coneMachine_obsPre (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    headsMass V (obsPre h) =
      8⁻¹ * ((2 * singleWeight V h + pairSlotWeight V h) + 2 * pairCensusWeight V h) := by
  have hy : obsPre h ≠ [] := obsPre_ne_nil h
  have hm := mass_coneMachine_coin V hy true
  simp only [↓reduceIte] at hm
  rw [hm]
  symm
  rw [singleWeight, pairSlotWeight, pairCensusWeight,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← tsum_add, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [emitModel_obsPre_heads m h]
  cases m with
  | single c =>
    by_cases hc : h = c <;> simp only [hc, ↓reduceIte, mul_zero, add_zero]
    rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, eighth_mul_two, mul_comm]
  | pair c0 c1 mode =>
    cases mode
    · simp only [mul_zero, zero_add, add_zero]
      ac_rfl
    · simp only [mul_zero, zero_add]
      rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, eighth_mul_two]
      ac_rfl

/-- Exact formula for `tailsMass V (obsPre h)` in terms of `singleWeight`, `pairSlotWeight`, and
`pairCensusWeight`. -/
theorem tailsMass_coneMachine_obsPre (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    tailsMass V (obsPre h) =
      8⁻¹ * (2 * (2 * singleWeight V h + pairSlotWeight V h) + 2 * pairCensusWeight V h) := by
  have hy : obsPre h ≠ [] := obsPre_ne_nil h
  have hm := mass_coneMachine_coin V hy false
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  rw [hm]
  symm
  rw [mul_add (2 : ℝ≥0∞), singleWeight, pairSlotWeight, pairCensusWeight,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [emitModel_obsPre_tails m h]
  cases m with
  | single c =>
    by_cases hc : h = c <;> simp only [hc, ↓reduceIte, mul_zero, add_zero]
    rw [← mul_assoc (2 : ℝ≥0∞) 2, show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
      ← mul_assoc (8⁻¹ : ℝ≥0∞) 4, eighth_mul_four, mul_comm]
  | pair c0 c1 mode =>
    cases mode
    · simp only [mul_zero, zero_add, add_zero]
      rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, eighth_mul_two]
      ac_rfl
    · simp only [mul_zero, zero_add]
      rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, eighth_mul_two]
      ac_rfl

/-- **Master Generative Sum-Over-Programs Credence Formula (`credHeads_coneMachine_eq`)**:
for any completed cone `h`, with effective local/slot weight
`a = 2 * singleWeight V h + pairSlotWeight V h` and pair-census weight `c = pairCensusWeight V h`:
`credHeads V h = (a + 2 * c) / (3 * a + 4 * c)`. -/
theorem credHeads_coneMachine_eq (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    let a := 2 * singleWeight V h + pairSlotWeight V h
    let c := pairCensusWeight V h
    credHeads V h = (a + 2 * c) / (3 * a + 4 * c) := by
  dsimp only
  set a := 2 * singleWeight V h + pairSlotWeight V h
  set c := pairCensusWeight V h
  rw [credHeads, ← headsMass_add_tailsMass, headsMass_coneMachine_obsPre V h,
    tailsMass_coneMachine_obsPre V h, ← mul_add,
    show (a + 2 * c) + (2 * a + 2 * c) = 3 * a + 4 * c by ring,
    ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

/-- The next observation after a completed cone reveals its coin, on every prefix machine. -/
theorem cond_coneMachine_reveal_eq_credHeads (V : PrefixMachine (SymmetricConeModel α))
    (h : List α) :
    SOA.Solomonoff.cond (coneMachine V) (obsPre h) [Sum.inr true] = credHeads V h := by
  rw [SOA.Solomonoff.cond, credHeads]
  congr 1
  change M (coneMachine V) (obsFull h true) = _
  rw [← headsMass_add_tailsMass]
  have hy : obsFull h true ≠ [] := List.cons_ne_nil _ _
  have hH := mass_coneMachine_coin V hy true
  have hT := mass_coneMachine_coin V hy false
  have hP := mass_coneMachine_coin V (obsPre_ne_nil h) true
  simp only [Bool.false_eq_true, ↓reduceIte] at hH hT hP
  rw [hH, hT, hP, ← tsum_add]
  refine tsum_congr fun m => ?_
  cases m with
  | single c => simp [emitModel, sitePairCount_eq, obsFull, obsPre]
  | pair a b mode => cases mode <;> simp [emitModel, sitePairCount_eq, SelMode.equivBool, obsFull, obsPre]

/-! ### Quantitative Bounds on `singleWeight`, `pairSlotWeight`, `pairCensusWeight` -/

theorem singleWeight_le_one (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    singleWeight V h ≤ 1 := by
  refine (tsum_le_tsum fun m => ?_).trans V.tsum_progWeight_le_one
  cases m with
  | single c => by_cases hc : h = c <;> simp [hc]
  | pair _ _ _ => exact zero_le

private theorem pairWeight_le_two (V : PrefixMachine (SymmetricConeModel α)) (h : List α) (mode : SelMode) :
    (match mode with | .slot => pairSlotWeight V h | .census => pairCensusWeight V h) ≤ 2 := by
  have hcount (a b : List α) : (if h = a then 1 else 0 : ℝ≥0∞) + (if h = b then 1 else 0) ≤ 2 := by
    split_ifs <;> norm_num
  refine le_trans (b := ∑' m, progWeight V m * 2) ?_ ?_
  · cases mode <;> apply tsum_le_tsum <;> intro m <;> cases m with
    | single c => exact zero_le
    | pair c d v => cases v <;> first | exact zero_le | exact mul_le_mul_right (hcount _ _) _
  · rw [ENNReal.tsum_mul_right]
    simpa using mul_le_mul_left V.tsum_progWeight_le_one 2

theorem pairSlotWeight_le_two (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    pairSlotWeight V h ≤ 2 := pairWeight_le_two V h .slot

theorem pairCensusWeight_le_two (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    pairCensusWeight V h ≤ 2 := pairWeight_le_two V h .census

private theorem localSlotWeight_ne_top (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    2 * singleWeight V h + pairSlotWeight V h ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (singleWeight_le_one V h)),
      ne_top_of_le_ne_top (by simp) (pairSlotWeight_le_two V h)⟩

private theorem censusWeight_ne_top (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    pairCensusWeight V h ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (pairCensusWeight_le_two V h)

/-- Real-valued formula `(credHeads V h).toReal = (a + 2c) / (3a + 4c)`. -/
theorem toReal_credHeads_eq (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    let a := (2 * singleWeight V h + pairSlotWeight V h).toReal
    let c := (pairCensusWeight V h).toReal
    (credHeads V h).toReal = (a + 2 * c) / (3 * a + 4 * c) := by
  dsimp only
  rw [credHeads_coneMachine_eq V h]
  set A := 2 * singleWeight V h + pairSlotWeight V h
  set C := pairCensusWeight V h
  have hAtop : A ≠ ⊤ :=
    localSlotWeight_ne_top V h
  have hCtop : C ≠ ⊤ := censusWeight_ne_top V h
  rw [ENNReal.toReal_div, ENNReal.toReal_add hAtop (ENNReal.mul_ne_top (by simp) hCtop),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hAtop) (ENNReal.mul_ne_top (by simp) hCtop),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num

/-! ### Regime 1: Cloned / Shared-Origin Cones (Incubator Sleeping Beauty) -/

/-- **Regime 1: Cloned / Shared-Origin Cones (`cloned_regime_cred_bounds`)** (Incubator Sleeping
Beauty). Whenever `2⁻¹ ^ κ₁ * a ≤ c` and `2⁻¹ ^ κ₂ * c ≤ a` with `a ≠ 0`, `(credHeads V hA).toReal`
lies strictly inside `(1/3, 1/2)` with explicit complexity-independent margins:
`1 / 3 + 2 / (9 * 2 ^ κ₁ + 12) ≤ (credHeads V hA).toReal` and
`(credHeads V hA).toReal ≤ 1 / 2 - 1 / (6 + 8 * 2 ^ κ₂)`. -/
theorem cloned_regime_cred_bounds (V : PrefixMachine (SymmetricConeModel α)) {hA : List α}
    {κ₁ κ₂ : ℕ}
    (ha0 : 2 * singleWeight V hA + pairSlotWeight V hA ≠ 0)
    (hc_lo : 2⁻¹ ^ κ₁ * (2 * singleWeight V hA + pairSlotWeight V hA) ≤ pairCensusWeight V hA)
    (ha_lo : 2⁻¹ ^ κ₂ * pairCensusWeight V hA ≤ 2 * singleWeight V hA + pairSlotWeight V hA) :
    1 / 3 + 2 / (9 * (2 : ℝ) ^ κ₁ + 12) ≤ (credHeads V hA).toReal ∧
      (credHeads V hA).toReal ≤ 1 / 2 - 1 / (6 + 8 * (2 : ℝ) ^ κ₂) := by
  rw [toReal_credHeads_eq V hA]
  set A := 2 * singleWeight V hA + pairSlotWeight V hA
  set C := pairCensusWeight V hA
  have hAtop : A ≠ ⊤ :=
    localSlotWeight_ne_top V hA
  have hCtop : C ≠ ⊤ := censusWeight_ne_top V hA
  set a := A.toReal
  set c := C.toReal
  have hapos : 0 < a := ENNReal.toReal_pos ha0 hAtop
  have hc_ge : (2⁻¹ : ℝ) ^ κ₁ * a ≤ c := by
    have := ENNReal.toReal_mono hCtop hc_lo
    simpa [a, c, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  have ha_ge : (2⁻¹ : ℝ) ^ κ₂ * c ≤ a := by
    have := ENNReal.toReal_mono hAtop ha_lo
    simpa [a, c, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  have hcpos : 0 < c := lt_of_lt_of_le (mul_pos (by positivity) hapos) hc_ge
  have ha_le : a ≤ (2 : ℝ) ^ κ₁ * c := by
    have hmul := mul_le_mul_of_nonneg_left hc_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ κ₁)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul] at hmul
  have hc_le : c ≤ (2 : ℝ) ^ κ₂ * a := by
    have hmul := mul_le_mul_of_nonneg_left ha_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ κ₂)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul] at hmul
  constructor
  · have hd1 : 0 < 9 * (2 : ℝ) ^ κ₁ + 12 := by positivity
    have hd2 : 0 < 3 * a + 4 * c := by positivity
    rw [div_add_div _ _ (by norm_num) hd1.ne', div_le_div_iff₀ (mul_pos (by norm_num) hd1) hd2]
    nlinarith
  · have hd1 : 0 < 6 + 8 * (2 : ℝ) ^ κ₂ := by positivity
    have hd2 : 0 < 3 * a + 4 * c := by positivity
    rw [div_sub_div _ _ (by norm_num) hd1.ne', div_le_div_iff₀ hd2 (mul_pos (by norm_num) hd1)]
    nlinarith

private def singleMachine (V₀ : PrefixMachine (List α)) : PrefixMachine (SymmetricConeModel α) :=
  V₀.map .single (primrec_equivSum_invFun.comp Primrec.sumInl).to_comp

omit [DecidableEq α] in
private theorem computable_pair (mode : SelMode) :
    Computable fun p : List α × List α => SymmetricConeModel.pair p.1 p.2 mode := by
  change Computable fun p : List α × List α =>
    (SymmetricConeModel.equivSum α).symm (.inr (p.1, p.2, mode))
  computable_tac [primrec_equivSum_invFun]

/-- A tag selects a local generator or one of two selection modes for a shared-origin pair. -/
def clonedModelMachine (V₀ : PrefixMachine (List α)) (f : List α → List α) (hf : Computable f) :
    PrefixMachine (SymmetricConeModel α) :=
  let pair := fun mode => V₀.map (fun c => .pair c (f c) mode)
    ((computable_pair mode).comp (Computable.id.pair hf))
  (singleMachine V₀).tagged ((pair .slot).tagged (pair .census))

omit [DecidableEq α] in
private theorem clonedModelMachine_mem (V₀ : PrefixMachine (List α))
    (f : List α → List α) (hf : Computable f) (m : SymmetricConeModel α) (q : List Bool) :
    m ∈ (clonedModelMachine V₀ f hf).run q ↔ match m with
    | .single c => ∃ r, q = false :: r ∧ c ∈ V₀.run r
    | .pair a b mode => b = f a ∧ ∃ r, q = true :: SelMode.equivBool mode :: r ∧ a ∈ V₀.run r := by
  rcases q with _ | ⟨b, _ | ⟨d, q⟩⟩ <;> try (cases b)
  all_goals try (cases d)
  all_goals cases m with
    | single _ => simp [clonedModelMachine, singleMachine, PrefixMachine.tagged, PrefixMachine.map]
    | pair _ _ mode => cases mode <;>
        simp [clonedModelMachine, singleMachine, PrefixMachine.tagged, PrefixMachine.map, SelMode.equivBool,
          eq_comm, and_comm]

omit [DecidableEq α] in
private theorem progWeight_clonedModelMachine_single (V₀ : PrefixMachine (List α))
    (f : List α → List α) (hf : Computable f) (c : List α) :
    progWeight (clonedModelMachine V₀ f hf) (.single c) = 2⁻¹ * progWeight V₀ c := by
  simpa using (clonedModelMachine V₀ f hf).progWeight_eq_of_prefix V₀ [false] (.single c) c
    (clonedModelMachine_mem V₀ f hf (.single c))

private theorem progWeight_clonedModelMachine_pair (V₀ : PrefixMachine (List α))
    (f : List α → List α) (hf : Computable f) (mode : SelMode) (a b : List α) :
    progWeight (clonedModelMachine V₀ f hf) (.pair a b mode) =
      if b = f a then 4⁻¹ * progWeight V₀ a else 0 := by
  split_ifs with h
  · rw [← show (2⁻¹ : ℝ≥0∞) ^ 2 = 4⁻¹ by rw [← ENNReal.inv_pow]; norm_num]
    exact (clonedModelMachine V₀ f hf).progWeight_eq_of_prefix V₀ [true, SelMode.equivBool mode]
      (.pair a b mode) a (by simp [clonedModelMachine_mem, h])
  · exact PrefixMachine.progWeight_eq_zero_of_forall _ fun q => by simp [clonedModelMachine_mem, h]

private theorem clonedModelMachine_weights (V₀ : PrefixMachine (List α))
    (f : List α → List α) (hf : Computable f) (coneA : List α) :
    pairSlotWeight (clonedModelMachine V₀ f hf) coneA =
      pairCensusWeight (clonedModelMachine V₀ f hf) coneA ∧
    singleWeight (clonedModelMachine V₀ f hf) coneA ≤
      2 * pairCensusWeight (clonedModelMachine V₀ f hf) coneA := by
  let V := clonedModelMachine V₀ f hf
  constructor
  · exact (pairWeight_eq_tsum V coneA .slot).trans ((by
      simp only [V, progWeight_clonedModelMachine_pair] : _ = _).trans (pairWeight_eq_tsum V coneA .census).symm)
  · have h := pairWeight_eq_tsum V coneA .census
    change pairCensusWeight V coneA = _ at h
    rw [singleWeight_eq, progWeight_clonedModelMachine_single, h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_tsum _ (coneA, f coneA)) (by positivity))
    simp only [V, progWeight_clonedModelMachine_pair, ite_true, mul_add, mul_one]
    rw [← mul_assoc, show (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
        ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]]
    exact le_self_add

/-- Uniform interior credence bounds for the canonical shared-origin machine on an optimal base. -/
theorem clonedModelMachine_strictly_between {V₀ : PrefixMachine (List α)} (hV₀ : V₀.Optimal)
    (f : List α → List α) (hf : Computable f) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ 0 < δ₂ ∧ ∀ coneA : List α,
      1 / 3 + δ₁ ≤ (credHeads (clonedModelMachine V₀ f hf) coneA).toReal ∧
      (credHeads (clonedModelMachine V₀ f hf) coneA).toReal ≤ 1 / 2 - δ₂ := by
  let V := clonedModelMachine V₀ f hf
  refine ⟨2 / (9 * (2 : ℝ) ^ 3 + 12), 1 / (6 + 8 * (2 : ℝ) ^ 0), by positivity, by positivity,
    fun coneA => ?_⟩
  obtain ⟨hslot_eq_cens, hsing_le⟩ := clonedModelMachine_weights V₀ f hf coneA
  have ha0 : 2 * singleWeight V coneA + pairSlotWeight V coneA ≠ 0 := by
    intro h0
    have hs0 : singleWeight V coneA = 0 :=
      (mul_eq_zero.1 (add_eq_zero.1 h0).1).resolve_left two_ne_zero
    rw [singleWeight_eq, progWeight_clonedModelMachine_single, mul_eq_zero] at hs0
    have hpw0 := hs0.resolve_left (by simp)
    have hkp := (twoPowNeg_KP_le_progWeight V₀ coneA).trans_eq hpw0
    exact (hV₀.KP_lt_top coneA).ne (twoPowNeg_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hkp))
  refine cloned_regime_cred_bounds V (κ₁ := 3) (κ₂ := 0) ha0 ?_ ?_
  · calc (2⁻¹ : ℝ≥0∞) ^ 3 * (2 * singleWeight V coneA + pairSlotWeight V coneA)
        ≤ 2⁻¹ ^ 3 * (2 * (2 * pairCensusWeight V coneA) + pairCensusWeight V coneA) := by
          gcongr
          rw [hslot_eq_cens]
      _ = (5 * 2⁻¹ ^ 3) * pairCensusWeight V coneA := by ring
      _ ≤ 1 * pairCensusWeight V coneA := by
          gcongr
          rw [← ENNReal.inv_pow]
          norm_num
          exact ENNReal.div_le_of_le_mul (by norm_num)
      _ = pairCensusWeight V coneA := one_mul _
  · rw [pow_zero, one_mul, hslot_eq_cens]
    exact le_add_self

/-! ### Regime 2: Causally Independent High-Complexity Cones (Untold Sailor's Child) -/

/-- Project a `SymmetricConeModel α` to its ordered pair of cones. -/
def modelToPair {α : Type} : SymmetricConeModel α → List α × List α
  | .single c => (c, c)
  | .pair c0 c1 _ => (c0, c1)

theorem computable_modelToPair {α : Type} [Primcodable α] :
    Computable (modelToPair (α := α)) := by
  have hsum : Primrec fun s : List α ⊕ (List α × List α × SelMode) =>
      (Sum.casesOn s (fun c => (c, c)) (fun p => (p.1, p.2.1)) : List α × List α) := by
    primrec_tac
  exact (hsum.comp primrec_equivSum_toFun).to_comp.of_eq fun m => by cases m <;> rfl

private theorem KP_pair_le_swap_add {β : Type} [Primcodable β]
    {P : PrefixMachine (β × β)} {c_sw : ℕ}
    (hc_sw : ∀ x, P.KP x ≤ (P.map Prod.swap (Computable.snd.pair Computable.fst)).KP x + c_sw)
    (a b : β) :
    P.KP (a, b) ≤ P.KP (b, a) + c_sw := by
  refine (hc_sw (a, b)).trans (add_le_add_left ?_ _)
  by_cases hK : P.KP (b, a) = ⊤
  · rw [hK]; exact le_top
  · obtain ⟨q, hq, hql⟩ := P.exists_eq_KP hK
    rw [← hql]
    exact PrefixMachine.KP_le _ ((Part.mem_map_iff _).2 ⟨(b, a), hq, rfl⟩)

omit [DecidableEq α] in
private theorem twoPowNeg_KP_pair_le_of_cond_complexity
    {V₀ : PrefixMachine (List α)} (hV₀ : V₀.Optimal)
    {P : PrefixMachine (List α × List α)}
    {W : CondPrefixMachine (List α × ℕ) (List α)} {c₂ : ℕ}
    (hc₂ : ∀ (x y : List α) (k : ℕ), V₀.KP x = k → (k : ℕ∞) + W.K (x, k) y ≤ P.KP (x, y) + c₂)
    {coneA coneB : List α} {Δ : ℕ}
    (hΔ : (Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB) :
    twoPowNeg (P.KP (coneA, coneB)) ≤
      2 ^ c₂ * (twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ) := by
  have hk : V₀.KP coneA = ((V₀.KP coneA).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hV₀.KP_lt_top coneA).ne).symm
  have hsoi := hc₂ coneA coneB (V₀.KP coneA).toNat hk
  have hchain : V₀.KP coneA + (Δ : ℕ∞) ≤ P.KP (coneA, coneB) + c₂ := by
    calc V₀.KP coneA + (Δ : ℕ∞)
        ≤ ((V₀.KP coneA).toNat : ℕ∞) + W.K (coneA, (V₀.KP coneA).toNat) coneB := by
          rw [← hk]; exact add_le_add_right hΔ _
      _ ≤ P.KP (coneA, coneB) + c₂ := hsoi
  have hw := twoPowNeg_le_of_le_add hchain
  rwa [twoPowNeg_add, twoPowNeg_coe] at hw

omit [DecidableEq α] in
private theorem unordered_pair_weight_le_of_cond_complexity
    {V₀ : PrefixMachine (List α)} (hV₀ : V₀.Optimal)
    {P : PrefixMachine (List α × List α)}
    {W : CondPrefixMachine (List α × ℕ) (List α)}
    {c₁ c_sw c₂ : ℕ}
    (hc_sw : ∀ x, P.KP x ≤ (P.map Prod.swap (Computable.snd.pair Computable.fst)).KP x + c_sw)
    (hc₂ : ∀ (x y : List α) (k : ℕ), V₀.KP x = k → (k : ℕ∞) + W.K (x, k) y ≤ P.KP (x, y) + c₂)
    {coneA coneB : List α} {Δ : ℕ} {wAB wBA : ℝ≥0∞}
    (hAB : wAB ≤ 2 ^ c₁ * twoPowNeg (P.KP (coneA, coneB)))
    (hBA : wBA ≤ 2 ^ c₁ * twoPowNeg (P.KP (coneB, coneA)))
    (hΔ : (Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB) :
    wAB + wBA ≤ 2 ^ (c₁ + c_sw + c₂ + 1) * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ := by
  have hswap_w : twoPowNeg (P.KP (coneB, coneA)) ≤
      2 ^ c_sw * twoPowNeg (P.KP (coneA, coneB)) :=
    twoPowNeg_le_of_le_add (KP_pair_le_swap_add hc_sw coneA coneB)
  have hP_le : twoPowNeg (P.KP (coneA, coneB)) ≤
      2 ^ c₂ * (twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ) :=
    twoPowNeg_KP_pair_le_of_cond_complexity hV₀ hc₂ hΔ
  calc wAB + wBA
      ≤ 2 ^ c₁ * twoPowNeg (P.KP (coneA, coneB)) +
          2 ^ c₁ * twoPowNeg (P.KP (coneB, coneA)) := add_le_add hAB hBA
    _ ≤ 2 ^ c₁ * (2 ^ c_sw * twoPowNeg (P.KP (coneA, coneB))) +
          2 ^ c₁ * (2 ^ c_sw * twoPowNeg (P.KP (coneA, coneB))) := by
        gcongr
        calc twoPowNeg (P.KP (coneA, coneB)) = 1 * twoPowNeg (P.KP (coneA, coneB)) := (one_mul _).symm
          _ ≤ 2 ^ c_sw * twoPowNeg (P.KP (coneA, coneB)) := by
              gcongr; exact one_le_pow₀ one_le_two
    _ = 2 ^ (c₁ + c_sw + 1) * twoPowNeg (P.KP (coneA, coneB)) := by
        rw [pow_add, pow_add, pow_one]; ring
    _ ≤ 2 ^ (c₁ + c_sw + 1) * (2 ^ c₂ * (twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ)) :=
        mul_le_mul_right hP_le _
    _ = 2 ^ (c₁ + c_sw + c₂ + 1) * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ := by
        rw [pow_add, pow_add, pow_add, pow_one]; ring

private theorem pairCensusWeight_le_unordered_pair
    (V : PrefixMachine (SymmetricConeModel α)) {coneA coneB : List α}
    (hneAB : coneA ≠ coneB)
    (hsupp : ∀ c0 c1, progWeight V (.pair c0 c1 .census) ≠ 0 →
      (coneA = c0 ∨ coneA = c1) → (c0 = coneA ∧ c1 = coneB) ∨ (c0 = coneB ∧ c1 = coneA)) :
    pairCensusWeight V coneA ≤
      progWeight V (.pair coneA coneB .census) + progWeight V (.pair coneB coneA .census) := by
  let S : Finset (SymmetricConeModel α) :=
    {.pair coneA coneB .census, .pair coneB coneA .census}
  have htsum_eq : pairCensusWeight V coneA = ∑ m ∈ S, match m with
      | .single _ => 0
      | .pair _ _ .slot => 0
      | .pair c0 c1 .census =>
          progWeight V m * ((if coneA = c0 then 1 else 0) + (if coneA = c1 then 1 else 0)) := by
    unfold pairCensusWeight
    refine tsum_eq_sum fun m hm => ?_
    cases m with
    | single _ => rfl
    | pair c0 c1 mode =>
      cases mode
      · rfl
      · by_cases hw : progWeight V (.pair c0 c1 .census) = 0
        · simp [hw]
        · by_cases hor : coneA = c0 ∨ coneA = c1
          · rcases hsupp c0 c1 hw hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (Finset.mem_insert_self _ _) hm
            · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hm
          · push Not at hor
            simp [hor.1, hor.2]
  have hdisjS : SymmetricConeModel.pair coneA coneB .census ≠ .pair coneB coneA .census :=
    fun h => hneAB (SymmetricConeModel.pair.inj h).1
  rw [htsum_eq, Finset.sum_pair hdisjS]
  simp [hneAB]

/-- **Regime 2: Untold Sailor's Child Exponential Convergence to `1/3` (`sailor_cred_sub_third_le`)**.
If `V` also contains optimal local
single-cone descriptions for `coneA` (`2⁻¹ ^ c₀ * twoPowNeg (V₀.KP coneA) ≤ singleWeight V coneA`),
then `2^{-KP(coneA)}` cancels and `(credHeads V coneA).toReal` converges exponentially to `1/3`
as `Δ → ∞`:
`0 ≤ (credHeads V coneA).toReal - 1 / 3 ≤ ((2 : ℝ) ^ (C_code + c₀) / 9) * (2⁻¹ : ℝ) ^ Δ`. -/
theorem sailor_cred_sub_third_le {V₀ : PrefixMachine (List α)} (hV₀ : V₀.Optimal)
    (V : PrefixMachine (SymmetricConeModel α)) {coneA : List α}
    {c₀ C_code Δ : ℕ}
    (hloc : 2⁻¹ ^ c₀ * twoPowNeg (V₀.KP coneA) ≤ singleWeight V coneA)
    (hcens : pairCensusWeight V coneA ≤ 2 ^ C_code * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ) :
    0 ≤ (credHeads V coneA).toReal - 1 / 3 ∧
      (credHeads V coneA).toReal - 1 / 3 ≤
        ((2 : ℝ) ^ (C_code + c₀) / 9) * (2⁻¹ : ℝ) ^ Δ := by
  rw [toReal_credHeads_eq V coneA]
  set A := 2 * singleWeight V coneA + pairSlotWeight V coneA
  set C := pairCensusWeight V coneA
  have hAtop : A ≠ ⊤ :=
    localSlotWeight_ne_top V coneA
  have hCtop : C ≠ ⊤ := censusWeight_ne_top V coneA
  have hKP0 : twoPowNeg (V₀.KP coneA) ≠ 0 :=
    mt twoPowNeg_eq_zero_iff.1 (hV₀.KP_lt_top coneA).ne
  have hKPr : 0 < (twoPowNeg (V₀.KP coneA)).toReal :=
    ENNReal.toReal_pos hKP0 (twoPowNeg_ne_top _)
  have ha_ge : 2 * ((2⁻¹ : ℝ) ^ c₀ * (twoPowNeg (V₀.KP coneA)).toReal) ≤ A.toReal := by
    have hA_lo : 2 * (2⁻¹ ^ c₀ * twoPowNeg (V₀.KP coneA)) ≤ A :=
      (mul_le_mul_right hloc 2).trans le_self_add
    have := ENNReal.toReal_mono hAtop hA_lo
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  have hc_le : C.toReal ≤ (2 : ℝ) ^ C_code * (twoPowNeg (V₀.KP coneA)).toReal * (2⁻¹ : ℝ) ^ Δ := by
    have htopR : (2 : ℝ≥0∞) ^ C_code * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (twoPowNeg_ne_top _)) (by finiteness)
    have := ENNReal.toReal_mono htopR hcens
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] using this
  set a := A.toReal
  set c := C.toReal
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hden : 0 < 3 * a + 4 * c := by positivity
  have hid : (a + 2 * c) / (3 * a + 4 * c) - 1 / 3 = (2 * c) / (3 * (3 * a + 4 * c)) := by
    field_simp
    ring
  rw [hid]
  refine ⟨by positivity, ?_⟩
  calc (2 * c) / (3 * (3 * a + 4 * c))
      ≤ (2 * c) / (9 * a) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        linarith
    _ = (2 / 9) * (c / a) := by ring
    _ ≤ (2 / 9) * (((2 : ℝ) ^ C_code * (twoPowNeg (V₀.KP coneA)).toReal * (2⁻¹ : ℝ) ^ Δ) /
          (2 * ((2⁻¹ : ℝ) ^ c₀ * (twoPowNeg (V₀.KP coneA)).toReal))) := by
        gcongr
    _ = ((2 : ℝ) ^ (C_code + c₀) / 9) * (2⁻¹ : ℝ) ^ Δ := by
        rw [pow_add, inv_pow (2 : ℝ) c₀]
        have hk_ne : (twoPowNeg (V₀.KP coneA)).toReal ≠ 0 := hKPr.ne'
        have hp_ne : (2 : ℝ) ^ c₀ ≠ 0 := by positivity
        field_simp [hk_ne, hp_ne]

/-- Even at a fixed conditional input, distinct longer cones have unbounded description length. -/
theorem exists_high_complexity_sibling_cone
    (W : CondPrefixMachine (List Bool × ℕ) (List Bool)) (coneA : List Bool) (k Δ : ℕ) :
    ∃ coneB, coneA ≠ coneB ∧ (Δ : ℕ∞) ≤ W.K (coneA, k) coneB := by
  let sibling (n : ℕ) := List.replicate (coneA.length + n + 1) true
  have hinj : Function.Injective sibling := by
    intro m n h
    simpa [sibling] using congrArg List.length h
  obtain ⟨n, hn⟩ := (W.fix (coneA, k)).exists_KP_ge_of_injective hinj Δ
  refine ⟨sibling n, ?_, hn⟩
  intro he
  have hlen := congrArg List.length he
  simp [sibling] at hlen
  omega

/-- Symmetric target-pair predicate testing whether `(p.1, p.2)` is an unordered orientation of
`{coneA, coneB}`. -/
def isSymmetricTargetPair (coneA coneB : List α) (p : List α × List α) : Bool :=
  decide ((p.1 = coneA ∧ p.2 = coneB) ∨ (p.1 = coneB ∧ p.2 = coneA))

/-- A global generator prices both cones before accepting an orientation of the specified pair. -/
def globalPairMachine (P : PrefixMachine (List α × List α)) (a b : List α) :
    PrefixMachine (SymmetricConeModel α) :=
  let branch := fun mode => P.bind (fun p => bif isSymmetricTargetPair a b p then
    Part.some (SymmetricConeModel.pair p.1 p.2 mode) else Part.none)
    (Partrec.cond (by computable_tac : Computable (isSymmetricTargetPair a b))
      (computable_pair mode).partrec Partrec.none)
  (branch .slot).tagged (branch .census)

/-- A local description competes with a description of both cones under either selection mode. -/
def sailorPairMachine (V₀ : PrefixMachine (List α)) (P : PrefixMachine (List α × List α))
    (a b : List α) : PrefixMachine (SymmetricConeModel α) :=
  (singleMachine V₀).tagged (globalPairMachine P a b)

private theorem globalPairMachine_mem (P : PrefixMachine (List α × List α)) (a b c d : List α)
    (mode : SelMode) (q : List Bool) :
    .pair c d mode ∈ (globalPairMachine P a b).run q ↔
      isSymmetricTargetPair a b (c,d) ∧ ∃ r, q = SelMode.equivBool mode :: r ∧ (c,d) ∈ P.run r := by
  have hmem (v : SelMode) (p : List α × List α) :
      SymmetricConeModel.pair c d mode ∈ (bif isSymmetricTargetPair a b p then
        Part.some (.pair p.1 p.2 v) else Part.none) ↔
        p = (c,d) ∧ v = mode ∧ isSymmetricTargetPair a b (c,d) := by
    rcases p with ⟨l,r⟩
    cases ht : isSymmetricTargetPair a b (l,r) <;> simp <;> aesop
  rcases q with _ | ⟨bit, r⟩
  · simp [globalPairMachine, PrefixMachine.tagged]
  · cases bit <;> cases mode <;>
      simp only [globalPairMachine, PrefixMachine.tagged, PrefixMachine.bind, Part.mem_bind_iff, hmem]
      <;> simp [SelMode.equivBool, and_comm]

/-- Additive optimality on a physical hypothesis class. Competing descriptions may use
arbitrary prefix machines, even ones that output models outside the class. -/
def OptimalOn {β : Type} [Primcodable β] (V : PrefixMachine β) (S : Set β) : Prop :=
  ∀ Q : PrefixMachine β, ∃ k : ℕ, ∀ m ∈ S, V.KP m ≤ Q.KP m + k

omit [DecidableEq α] in
/-- The local branch costs one tag bit. -/
private theorem KP_tagged_single_le (V₀ : PrefixMachine (List α))
    (R : PrefixMachine (SymmetricConeModel α)) (c : List α) :
    ((singleMachine V₀).tagged R).KP (.single c) ≤ V₀.KP c + 1 :=
  ((singleMachine V₀).tagged R).KP_le_of_prefix V₀ [false] fun _ h => Part.mem_map _ h

omit [DecidableEq α] in
/-- With a shared computable origin, every admissible model is within a fixed overhead
of its complexity on any other machine. -/
theorem clonedModelMachine_optimalOn {V₀ : PrefixMachine (List α)} (hV₀ : V₀.Optimal)
    (f : List α → List α) (hf : Computable f) :
    OptimalOn (clonedModelMachine V₀ f hf) {m | match m with
      | .single _ => True | .pair a b _ => b = f a} := by
  intro Q
  obtain ⟨k, hk⟩ := hV₀.KP_map_le Q (Computable.fst.comp computable_modelToPair)
  refine ⟨k + 2, ?_⟩
  have h (m : SymmetricConeModel α) : V₀.KP (modelToPair m).1 ≤ Q.KP m + k := hk m
  rintro (c | ⟨a,b,mode⟩) hm
  · refine (KP_tagged_single_le V₀ _ c).trans ?_
    simpa [modelToPair, add_assoc] using
      add_le_add (h (.single c)) (by norm_num : (1 : ℕ∞) ≤ 2)
  · change b = f a at hm
    subst b
    let V := clonedModelMachine V₀ f hf
    have hb : V.KP (.pair a (f a) mode) ≤ V₀.KP a + 2 := by
      apply V.KP_le_of_prefix V₀ [true, SelMode.equivBool mode]
      intro q hq
      cases mode <;> exact Part.mem_map _ hq
    exact hb.trans (by simpa [modelToPair, add_assoc] using add_le_add_left (h (.pair a (f a) mode)) (2 : ℕ∞))

/-- The same optimality holds on the class of all local cones and the two target
orientations. The comparison constant can be chosen uniformly in both target cones. -/
theorem sailorPairMachine_class_optimal {V₀ : PrefixMachine (List α)}
    {P : PrefixMachine (List α × List α)} (hV : V₀.Optimal) (hP : P.Optimal)
    (Q : PrefixMachine (SymmetricConeModel α)) :
    ∃ k : ℕ, ∀ (a b : List α) (m : SymmetricConeModel α), (match m with
      | .single _ => True
      | .pair c d _ => isSymmetricTargetPair a b (c,d) = true) →
      (sailorPairMachine V₀ P a b).KP m ≤ Q.KP m + k := by
  obtain ⟨i, hi⟩ := hV.KP_map_le Q (Computable.fst.comp computable_modelToPair)
  obtain ⟨j, hj⟩ := hP.KP_map_le Q computable_modelToPair
  refine ⟨max i j + 2, ?_⟩
  rintro a b (c | ⟨c,d,mode⟩) hm
  · refine (KP_tagged_single_le V₀ _ c).trans ((add_le_add_left (hi (.single c)) _).trans ?_)
    simp only [Nat.cast_add, Nat.cast_ofNat, add_assoc]
    gcongr
    · exact_mod_cast le_max_left i j
    · decide
  · have hp : (sailorPairMachine V₀ P a b).KP (.pair c d mode) ≤ P.KP (c,d) + 2 := by
      apply PrefixMachine.KP_le_of_prefix _ P [true, SelMode.equivBool mode]
      intro q hq
      exact (globalPairMachine_mem P a b c d mode _).2 ⟨hm, q, rfl, hq⟩
    refine hp.trans ((add_le_add_left (hj (.pair c d mode)) _).trans ?_)
    simp only [Nat.cast_add, Nat.cast_ofNat, add_assoc]
    gcongr
    exact_mod_cast le_max_right i j

/-- Additive optimality for the local cones and either orientation of this pair. -/
theorem sailorPairMachine_optimalOn {V₀ : PrefixMachine (List α)} {P : PrefixMachine (List α × List α)}
    (hV : V₀.Optimal) (hP : P.Optimal) (a b : List α) :
    OptimalOn (sailorPairMachine V₀ P a b) {m | match m with
      | .single _ => True | .pair c d _ => isSymmetricTargetPair a b (c,d) = true} := by
  intro Q
  exact (sailorPairMachine_class_optimal hV hP Q).imp fun _ hk => hk a b

private theorem singleWeight_sailorPairMachine_ge (V₀ : PrefixMachine (List α))
    (P : PrefixMachine (List α × List α)) (a b : List α) :
    2⁻¹ ^ 1 * twoPowNeg (V₀.KP a) ≤ singleWeight (sailorPairMachine V₀ P a b) a := by
  classical
  let V := sailorPairMachine V₀ P a b
  refine le_trans ?_ (le_tsum (f := fun m : SymmetricConeModel α => match m with
    | .single c => if a = c then progWeight V m else 0 | .pair .. => 0) (.single a))
  simp only [ite_true]
  by_cases h : V₀.KP a = ⊤
  · simp [h]
  obtain ⟨q, hq, hlen⟩ := V₀.exists_eq_KP h
  have hm : SymmetricConeModel.single a ∈ V.run (false :: q) := Part.mem_map _ hq
  calc (2⁻¹ : ℝ≥0∞) ^ 1 * twoPowNeg (V₀.KP a) = twoPowNeg ((false :: q).length : ℕ∞) := by
          simp only [← hlen, twoPowNeg_coe, List.length_cons, pow_succ']
          simp
    _ ≤ twoPowNeg (V.KP (.single a)) := twoPowNeg_antitone (V.KP_le hm)
    _ ≤ _ := V.twoPowNeg_KP_le_progWeight _

private theorem progWeight_sailorPairMachine_pair_census_le (V₀ : PrefixMachine (List α))
    (P : PrefixMachine (List α × List α)) (a b c d : List α) :
    progWeight (sailorPairMachine V₀ P a b) (.pair c d .census) ≤
      if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then 4⁻¹ * progWeight P (c,d) else 0 := by
  let V := sailorPairMachine V₀ P a b
  have hq : ∀ q, .pair c d .census ∈ V.run q ↔ isSymmetricTargetPair a b (c,d) ∧
      ∃ r, q = [true,true] ++ r ∧ (c,d) ∈ P.run r := by
    rintro (_ | ⟨bit, r⟩) <;> try (cases bit)
    all_goals
      simp [V, sailorPairMachine, singleMachine, PrefixMachine.tagged, PrefixMachine.map,
        globalPairMachine_mem, SelMode.equivBool]
  split_ifs with h
  · have ht : isSymmetricTargetPair a b (c,d) = true := decide_eq_true h
    have he := V.progWeight_eq_of_prefix P [true,true] (.pair c d .census) (c,d) (by simpa [ht] using hq)
    convert he.le using 1
    norm_num [← ENNReal.inv_pow]
  · have ht : isSymmetricTargetPair a b (c,d) = false := decide_eq_false h
    exact (V.progWeight_eq_zero_of_forall (fun q => by simp [hq, ht])).le

/-- **Quantitative Thirder Bound for `sailorPairMachine` (`credHeads_sailorPairMachine_sub_third_le`)**:
for any optimal machines `V₀ : PrefixMachine (List α)`, `P : PrefixMachine (List α × List α)`, and
`W : CondPrefixMachine (List α × ℕ) (List α)`, there exists a machine constant `C : ℕ` such that for
all `coneA` and `coneB` with `coneA ≠ coneB` and
`(Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB`:
`0 ≤ (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ≤ (2 ^ C / 9) * 2⁻¹ ^ Δ`. -/
theorem credHeads_sailorPairMachine_sub_third_le
    {V₀ : PrefixMachine (List α)} {P : PrefixMachine (List α × List α)}
    {W : CondPrefixMachine (List α × ℕ) (List α)}
    (hV₀ : V₀.Optimal) (hP : P.Optimal) (hW : W.Optimal) :
    ∃ C : ℕ, ∀ (coneA coneB : List α) (Δ : ℕ),
      coneA ≠ coneB →
      (Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB →
      0 ≤ (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ∧
      (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ≤
        ((2 : ℝ) ^ C / 9) * (2⁻¹ : ℝ) ^ Δ := by
  obtain ⟨c_tsum, hc_tsum⟩ := hP.tsum_programs_le P
  obtain ⟨c_sw, hc_sw⟩ := hP (P.map Prod.swap (Computable.snd.pair Computable.fst))
  obtain ⟨c_soi, hc_soi⟩ := hV₀.add_K_le_KP hW P
  refine ⟨c_tsum + c_sw + c_soi + 2, fun coneA coneB Δ hnotB hΔK => ?_⟩
  set V_sailor := sailorPairMachine V₀ P coneA coneB
  have hsing_ge := singleWeight_sailorPairMachine_ge V₀ P coneA coneB
  have hsupp : ∀ c0 c1, progWeight V_sailor (.pair c0 c1 .census) ≠ 0 →
      (coneA = c0 ∨ coneA = c1) →
      (c0 = coneA ∧ c1 = coneB) ∨ (c0 = coneB ∧ c1 = coneA) := by
    intro c0 c1 hw _
    by_contra ht
    exact hw (nonpos_iff_eq_zero.1
      ((progWeight_sailorPairMachine_pair_census_le V₀ P coneA coneB c0 c1).trans_eq
        (ite_eq_right ht)))
  have hpw_le : ∀ {c0 c1}, (c0 = coneA ∧ c1 = coneB) ∨ (c0 = coneB ∧ c1 = coneA) →
      progWeight V_sailor (.pair c0 c1 .census) ≤ 2 ^ c_tsum * twoPowNeg (P.KP (c0, c1)) := by
    intro c0 c1 ht
    calc progWeight V_sailor (.pair c0 c1 .census)
        ≤ 4⁻¹ * progWeight P (c0, c1) := by
          simpa [ht] using progWeight_sailorPairMachine_pair_census_le V₀ P coneA coneB c0 c1
      _ ≤ 1 * progWeight P (c0, c1) := by gcongr; norm_num
      _ ≤ 2 ^ c_tsum * twoPowNeg (P.KP (c0, c1)) := by
          rw [one_mul]; exact hc_tsum (c0, c1)
  have hcens_le : pairCensusWeight V_sailor coneA ≤
      2 ^ (c_tsum + c_sw + c_soi + 1) * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ :=
    (pairCensusWeight_le_unordered_pair V_sailor (coneA := coneA) (coneB := coneB) hnotB hsupp).trans
      (unordered_pair_weight_le_of_cond_complexity hV₀ hc_sw hc_soi
        (hpw_le (Or.inl ⟨rfl, rfl⟩)) (hpw_le (Or.inr ⟨rfl, rfl⟩)) hΔK)
  exact sailor_cred_sub_third_le hV₀ V_sailor (c₀ := 1)
    (C_code := c_tsum + c_sw + c_soi + 1) (Δ := Δ) hsing_ge hcens_le

/-- Flip the first bit of a binary observation cone (modeling incubator room plaque relabeling). -/
def flipFirstBit (c : List Bool) : List Bool :=
  (!c.headD false) :: c.tail

theorem computable_flipFirstBit : Computable flipFirstBit := by computable_tac

/-- For fixed optimal base machines and any requested conditional complexity, a sibling exists
whose canonical Sailor credence lies strictly below the canonical Beauty credence. -/
theorem sailor_strictly_lt_cloned_beauty {V₀ : PrefixMachine (List Bool)}
    {P : PrefixMachine (List Bool × List Bool)} {W : CondPrefixMachine (List Bool × ℕ) (List Bool)}
    (hV₀ : V₀.Optimal) (hP : P.Optimal) (hW : W.Optimal) (coneA : List Bool)
    (K : ℕ) :
    ∃ coneB, coneA ≠ coneB ∧ (K : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB ∧
      (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal <
        (credHeads (clonedModelMachine V₀ flipFirstBit computable_flipFirstBit) coneA).toReal := by
  obtain ⟨δ₁, _, hδ₁, -, hB_bounds⟩ :=
    clonedModelMachine_strictly_between hV₀ flipFirstBit computable_flipFirstBit
  obtain ⟨C, hC⟩ := credHeads_sailorPairMachine_sub_third_le hV₀ hP hW
  have hlim0 : Tendsto (fun Δ : ℕ => ((2 : ℝ) ^ C / 9) * (2⁻¹ : ℝ) ^ Δ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul
        ((2 : ℝ) ^ C / 9)
  obtain ⟨Δ, hΔlt, hK⟩ := ((hlim0.eventually (gt_mem_nhds hδ₁)).and (eventually_ge_atTop K)).exists
  obtain ⟨coneB, hnotB, hΔK⟩ :=
    exists_high_complexity_sibling_cone W coneA (V₀.KP coneA).toNat Δ
  have hsailor := (hC coneA coneB Δ hnotB hΔK).2
  exact ⟨coneB, hnotB, (Nat.cast_le.mpr hK).trans hΔK, by linarith [(hB_bounds coneA).1]⟩

/-! ### Regime 3: Global Planet Re-Mixing Theorem -/

private theorem globalPairMachine_no_single (P : PrefixMachine (List α × List α)) (a b c : List α)
    (q : List Bool) : .single c ∉ (globalPairMachine P a b).run q := by
  rcases q with _ | ⟨bit, r⟩
  · simp [globalPairMachine, PrefixMachine.tagged]
  · cases bit <;> change ¬ _ ∈ (P.run r).bind _ <;> rw [Part.mem_bind_iff] <;>
      rintro ⟨p, _, hm⟩ <;> cases h : isSymmetricTargetPair a b p <;> simp [h] at hm

private theorem globalPairMachine_pair_weight (P : PrefixMachine (List α × List α))
    (a b c d : List α) (mode : SelMode) :
    (globalPairMachine P a b).progWeight (.pair c d mode) =
      if isSymmetricTargetPair a b (c,d) then 2⁻¹ * P.progWeight (c,d) else 0 := by
  split_ifs with h
  · simpa using (globalPairMachine P a b).progWeight_eq_of_prefix P [SelMode.equivBool mode]
      (.pair c d mode) (c,d) (by simp [globalPairMachine_mem, h])
  · exact PrefixMachine.progWeight_eq_zero_of_forall _ fun q => by simp [globalPairMachine_mem, h]

/-- Changing the sibling cone, including its conditional complexity, leaves the credence of the
global-only generator exactly `3/7`. Both one-bit selection modes pay for the same pair programs. -/
theorem global_planet_remixing {P : PrefixMachine (List α × List α)} (hP : P.Optimal)
    (a b : List α) : credHeads (globalPairMachine P a b) a = 3 / 7 := by
  let V := globalPairMachine P a b
  have hsingle : singleWeight V a = 0 := by
    unfold singleWeight
    apply tsum_eq_zero_iff.2
    rintro (c | ⟨l,r,mode⟩)
    · simp [V, PrefixMachine.progWeight_eq_zero_of_forall _ (globalPairMachine_no_single P a b c)]
    · rfl
  have hsame : pairSlotWeight V a = pairCensusWeight V a := by
    exact (pairWeight_eq_tsum V a .slot).trans ((by simp only [V, globalPairMachine_pair_weight] : _ = _).trans (pairWeight_eq_tsum V a .census).symm)
  let w := pairCensusWeight V a
  have hpos : w ≠ 0 := by
    intro hw
    have hterm := (tsum_eq_zero_iff.1 ((pairWeight_eq_tsum V a .census).symm.trans hw)) (a,b)
    have hnonzero : P.progWeight (a,b) ≠ 0 :=
      ne_bot_of_le_ne_bot (twoPowNeg_eq_zero_iff.not.2 (hP.KP_lt_top _).ne) (P.twoPowNeg_KP_le_progWeight _)
    simp [V, globalPairMachine_pair_weight, isSymmetricTargetPair, hnonzero] at hterm
  have hfin : w ≠ ⊤ := censusWeight_ne_top V a
  rw [credHeads_coneMachine_eq V a, hsingle, mul_zero, zero_add, hsame]
  change (w + 2*w) / (3*w + 4*w) = _
  rw [show w + 2*w = 3*w by ring, show 3*w + 4*w = 7*w by ring,
    ENNReal.mul_div_mul_right _ _ hpos hfin]

end Regimes

/-! ### 4. Cross-Pillar Unification with `SOA.Problems.BeautySailor` (`Δ = 0` Boundary vs. `Δ → ∞`) -/

section BeautySailorUnification

/-- Map two-site indices `Fin 2` to `SOA.Problems.Side` (`0 ↦ .A`, `1 ↦ .B`). -/
def fin2ToSide : Fin 2 → SOA.Problems.Side
  | ⟨0, _⟩ => .A
  | ⟨1, _⟩ => .B

/-- `SiteWorld 2` instantiation of `SOA.Problems.BeautySailor.beauty o` on `BWorld`. -/
def beautySiteWorld (o : SOA.Problems.BeautySailor.Stage → SOA.Problems.BeautySailor.Obs)
    (w : SOA.Problems.BeautySailor.BWorld) : SiteWorld 2 SOA.Problems.BeautySailor.Obs :=
  fun i =>
    let r := fin2ToSide i
    if .late r ∈ SOA.Problems.threads (SOA.Problems.BeautySailor.beauty o)
        (SOA.Problems.BeautySailor.beauty o).memory w then
      some (SOA.Problems.stream (SOA.Problems.BeautySailor.beauty o)
        (SOA.Problems.BeautySailor.beauty o).memory w (.late r))
    else none

/-- `SiteWorld 2` instantiation of `SOA.Problems.BeautySailor.sailor` on `SOA.Problems.World`. -/
def sailorSiteWorld (w : SOA.Problems.World) : SiteWorld 2 SOA.Problems.BeautySailor.Obs :=
  fun i =>
    let r := fin2ToSide i
    if .late r ∈ SOA.Problems.threads SOA.Problems.BeautySailor.sailor
        SOA.Problems.BeautySailor.sailor.memory w then
      some (SOA.Problems.stream SOA.Problems.BeautySailor.sailor
        SOA.Problems.BeautySailor.sailor.memory w (.late r))
    else none

/-- **Exact `SiteWorld 2` Collapse (`sailorSiteWorld_eq_beautySiteWorld_collapse`)**:
When both children emit bare 2-token histories `[.place r, .setup]`, `sailorSiteWorld w` coincides
pointwise with `beautySiteWorld obsEarly (collapseWorld w)`, lifting
`BeautySailor.rho_sailor_eq_rho_collapse` directly to `SiteWorld 2`. -/
theorem sailorSiteWorld_eq_beautySiteWorld_collapse (w : SOA.Problems.World) :
    sailorSiteWorld w =
      beautySiteWorld SOA.Problems.BeautySailor.obsEarly
        (SOA.Problems.BeautySailor.collapseWorld w) := by
  funext i
  simp only [sailorSiteWorld, beautySiteWorld,
    SOA.Problems.BeautySailor.threads_sailor, SOA.Problems.BeautySailor.stream_sailor]

/-- On Tails, both port orders `⟨.T, .A⟩` and `⟨.T, .B⟩` induce the **exact same** unlabeled
`Multiset` of realized 2-token cones `{[.place .A, .setup], [.place .B, .setup]}`, and all
coordinate-free site selectors (`siteSlotEmit`, `siteCensusEmit`) factor through `collapseWorld`. -/
theorem siteEmit_sailor_eq_beautyEarly (w : SOA.Problems.World)
    (h : List SOA.Problems.BeautySailor.Obs) :
    realizedCones (sailorSiteWorld ⟨.T, .A⟩) = realizedCones (sailorSiteWorld ⟨.T, .B⟩) ∧
    siteSlotEmit (sailorSiteWorld w) h =
      siteSlotEmit
        (beautySiteWorld SOA.Problems.BeautySailor.obsEarly
          (SOA.Problems.BeautySailor.collapseWorld w)) h ∧
    siteCensusEmit (sailorSiteWorld w) h =
      siteCensusEmit
        (beautySiteWorld SOA.Problems.BeautySailor.obsEarly
          (SOA.Problems.BeautySailor.collapseWorld w)) h := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sailorSiteWorld_eq_beautySiteWorld_collapse ⟨.T, .A⟩,
      sailorSiteWorld_eq_beautySiteWorld_collapse ⟨.T, .B⟩]
    rfl
  · rw [sailorSiteWorld_eq_beautySiteWorld_collapse]
  · rw [sailorSiteWorld_eq_beautySiteWorld_collapse]

/-- Swap `.place .A ↔ .place .B` in a `BeautySailor.Obs` token. -/
def swapBeautyObs : SOA.Problems.BeautySailor.Obs → SOA.Problems.BeautySailor.Obs
  | .place .A => .place .B
  | .place .B => .place .A
  | .setup => .setup

theorem computable_swapBeautyObs : Computable (List.map swapBeautyObs) :=
  computable_list_map (Primrec.dom_finite swapBeautyObs).to_comp

/-- The bare Boston cone is a fixed computable relabeling of Amsterdam's. For every optimal
base machine, the resulting shared-origin generator gives an interior posterior. -/
theorem beautySailor_bare_tokens_cloned_regime
    {V₀ : PrefixMachine (List SOA.Problems.BeautySailor.Obs)} (hV₀ : V₀.Optimal) :
    let h := SOA.Problems.BeautySailor.hEarly
    let V := clonedModelMachine V₀ (List.map swapBeautyObs) computable_swapBeautyObs
    h.map swapBeautyObs = [.place .B, .setup] ∧
      1 / 3 < (credHeads V h).toReal ∧ (credHeads V h).toReal < 1 / 2 := by
  obtain ⟨_, _, h₁, h₂, bounds⟩ :=
    clonedModelMachine_strictly_between hV₀ (List.map swapBeautyObs) computable_swapBeautyObs
  obtain ⟨hlo, hhi⟩ := bounds SOA.Problems.BeautySailor.hEarly
  exact ⟨rfl, by linarith, by linarith⟩

/-- Enrich a `BeautySailor` observer's stream in `Obs ⊕ Bool` by inserting pre-validation local
life-history bits `life : List Bool` between `.place r` and `.setup`. -/
def enrichBeautyObsCone (r : SOA.Problems.Side) (life : List Bool) :
    List (SOA.Problems.BeautySailor.Obs ⊕ Bool) :=
  [.inl (.place r)] ++ life.map .inr ++ [.inl .setup]

/-- **Enriched Pre-Validation Causal Cones Break the `BeautySailor` Collapse
(`beautySailor_enriched_cones_thirder_limit`)**:
Replacing bare 2-token `[.place r, .setup]` streams with enriched pre-validation causal cones
`coneA = enrichBeautyObsCone .A lifeA` and `coneB = enrichBeautyObsCone .B lifeB` resolves the
open problem noted in `SOA.Problems.BeautySailor`: for any optimal `V₀, P, W` on `Obs ⊕ Bool`,
there exists `C : ℕ` such that:
1. whenever `(Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB`,
   `0 ≤ (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ≤ (2 ^ C / 9) * 2⁻¹ ^ Δ`;
2. for **every** Amsterdam life history `lifeA` and **every** `Δ : ℕ`, there exists a concrete
   Boston life history `lifeB` achieving `(Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB`! -/
theorem beautySailor_enriched_cones_thirder_limit
    {V₀ : PrefixMachine (List (SOA.Problems.BeautySailor.Obs ⊕ Bool))}
    {P : PrefixMachine (List (SOA.Problems.BeautySailor.Obs ⊕ Bool) ×
      List (SOA.Problems.BeautySailor.Obs ⊕ Bool))}
    {W : CondPrefixMachine (List (SOA.Problems.BeautySailor.Obs ⊕ Bool) × ℕ)
      (List (SOA.Problems.BeautySailor.Obs ⊕ Bool))}
    (hV₀ : V₀.Optimal) (hP : P.Optimal) (hW : W.Optimal) :
    ∃ C : ℕ,
      (∀ (lifeA lifeB : List Bool) (Δ : ℕ),
        let coneA := enrichBeautyObsCone .A lifeA
        let coneB := enrichBeautyObsCone .B lifeB
        (Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB →
        0 ≤ (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ∧
        (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ≤
          ((2 : ℝ) ^ C / 9) * (2⁻¹ : ℝ) ^ Δ) ∧
      (∀ (lifeA : List Bool) (Δ : ℕ),
        ∃ lifeB : List Bool,
          let coneA := enrichBeautyObsCone .A lifeA
          let coneB := enrichBeautyObsCone .B lifeB
          (Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB) := by
  obtain ⟨C, hC⟩ := credHeads_sailorPairMachine_sub_third_le hV₀ hP hW
  refine ⟨C, fun lifeA lifeB Δ hΔ => ?_, fun lifeA Δ => ?_⟩
  · exact hC _ _ Δ (by simp [enrichBeautyObsCone]) hΔ
  · set coneA := enrichBeautyObsCone .A lifeA
    set k := (V₀.KP coneA).toNat
    let fam : ℕ → List (SOA.Problems.BeautySailor.Obs ⊕ Bool) :=
      fun n => enrichBeautyObsCone .B (List.replicate n true)
    have hinj : Function.Injective fam := by
      intro m n h
      have hlen := congrArg List.length h
      simp only [fam, enrichBeautyObsCone, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_replicate] at hlen
      omega
    obtain ⟨n, hn⟩ := (W.fix (coneA, k)).exists_KP_ge_of_injective hinj Δ
    exact ⟨List.replicate n true, hn⟩

end BeautySailorUnification

end SOA.Embedded

#print axioms SOA.Embedded.realizedCones_permuteSites
#print axioms SOA.Embedded.siteSlotEmit_permuteSites
#print axioms SOA.Embedded.siteCensusEmit_permuteSites
#print axioms SOA.Embedded.indexZeroEmit_not_perm_invariant
#print axioms SOA.Embedded.M_coneMachine_swap
#print axioms SOA.Embedded.credHeads_coneMachine_swap
#print axioms SOA.Embedded.credHeads_coneMachine_eq
#print axioms SOA.Embedded.cond_coneMachine_reveal_eq_credHeads
#print axioms SOA.Embedded.cloned_regime_cred_bounds
#print axioms SOA.Embedded.clonedModelMachine_strictly_between
#print axioms SOA.Embedded.sailor_cred_sub_third_le
#print axioms SOA.Embedded.exists_high_complexity_sibling_cone
#print axioms SOA.Embedded.credHeads_sailorPairMachine_sub_third_le
#print axioms SOA.Embedded.sailor_strictly_lt_cloned_beauty
#print axioms SOA.Embedded.global_planet_remixing
#print axioms SOA.Embedded.sailorSiteWorld_eq_beautySiteWorld_collapse
#print axioms SOA.Embedded.siteEmit_sailor_eq_beautyEarly
#print axioms SOA.Embedded.beautySailor_bare_tokens_cloned_regime
#print axioms SOA.Embedded.beautySailor_enriched_cones_thirder_limit
#print axioms SOA.Embedded.clonedModelMachine_optimalOn
#print axioms SOA.Embedded.sailorPairMachine_class_optimal
#print axioms SOA.Embedded.sailorPairMachine_optimalOn
