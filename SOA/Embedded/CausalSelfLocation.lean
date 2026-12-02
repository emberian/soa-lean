import SOA.Problems.BeautySailor
import SOA.Solomonoff.Decomposition
import SOA.Solomonoff.SymmetryOfInformation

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
  observer's pre-reveal stream `c.map Sum.inl` followed by the coin reveal `Sum.inr coin`.
* `progWeight V m`: the exact sum-over-programs weight `∑' q, if m ∈ V.run q then 2⁻¹ ^ |q| else 0`
  of all `V`-programs generating `m`.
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
     `cond_coneMachine_reveal_eq_credHeads`: for any nonempty pre-reveal history `h`,
     `credHeads V h = (a + 2 * c) / (3 * a + 4 * c)` where
     `a = 2 * singleWeight V h + pairSlotWeight V h` and `c = pairCensusWeight V h` are the exact
     sum-over-programs weights on `V`; at the coin-reveal boundary `h = coneA`, `credHeads V coneA`
     equals the literal Solomonoff predictive probability
     `SOA.Solomonoff.cond (coneMachine V) (obsPre coneA) [Sum.inr true]`.

3. **Local Causal-Cone Separation Theorem**:
   * **Cloned / Shared-Origin Regime (`cloned_regime_cred_bounds`,
     `exists_cloned_machine_strictly_between`)**: when `coneB = f coneA` for a computable map `f`
     (Incubator Sleeping Beauty), an optimal generative prefix machine `V` gives both `a` and `c`
     weight commensurate with `2^{-KP(coneA)}`, bounding `credHeads V coneA` strictly inside
     `(1/3, 1/2)` (`1/3 + δ₁ ≤ (credHeads V coneA).toReal ≤ 1/2 - δ₂`) uniformly in `KP(coneA)`.
   * **Causally Independent High-Complexity Cones Regime
     (`pairCensusWeight_le_of_cond_complexity`, `sailor_cred_sub_third_le`,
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
     recovers `(w_slot + 2 * w_census) / (3 * w_slot + 4 * w_census)` strictly independent of `Δ`.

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
      match s with
      | .inl c => Sum.inl c
      | .inr p => Sum.inr (p.2.1, p.1, p.2.2) :=
    (Primrec.sumCasesOn Primrec.id
      (Primrec.sumInl.comp Primrec.snd).to₂
      (Primrec.sumInr.comp
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).to₂).of_eq fun s => by
      rcases s with _ | _ <;> rfl
  refine ((primrec_equivSum_invFun.comp
    (hsumSwap.comp primrec_equivSum_toFun)).to_comp).of_eq fun m => ?_
  cases m <;> rfl

/-- Observation alphabet with coin reveal: `Sum.inl a` is a pre-reveal observation `a : α`, and
`Sum.inr b` is the coin reveal (`true` = Heads, `false` = Tails). -/
abbrev ConeObs (α : Type) := α ⊕ Bool

/-- Embed a pre-reveal history `h : List α` into `List (ConeObs α)`. -/
def obsPre {α : Type} (h : List α) : List (ConeObs α) := h.map Sum.inl

/-- Full emitted stream of a realized cone `c` when the coin is `coin`: pre-reveal history
followed by the coin reveal. -/
def obsFull {α : Type} (c : List α) (coin : Bool) : List (ConeObs α) :=
  obsPre c ++ [Sum.inr coin]

@[simp]
theorem obsPre_eq_nil_iff {α : Type} {h : List α} : obsPre h = [] ↔ h = [] :=
  List.map_eq_nil_iff

theorem obsPre_prefix_obsFull_iff {α : Type} {h c : List α} {coin : Bool} :
    obsPre h <+: obsFull c coin ↔ h <+: c := by
  unfold obsFull obsPre
  constructor
  · rintro ⟨t, ht⟩
    have hlen : h.length ≤ c.length := by
      by_contra hgt
      push Not at hgt
      have hidx : c.length < (h.map (Sum.inl : α → ConeObs α)).length := by simpa using hgt
      have hget := congrArg (fun l : List (ConeObs α) => l[c.length]?) ht
      rw [List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx, List.getElem_map,
        List.getElem?_append_right (by simp)] at hget
      simp at hget
    have htake := congrArg (List.take h.length) ht
    rw [List.take_append_of_le_length (by simp),
      List.take_append_of_le_length (by simpa using hlen),
      ← List.map_take, ← List.map_take, List.take_length] at htake
    exact List.prefix_iff_eq_take.2 (List.map_injective_iff.2 Sum.inl_injective htake)
  · rintro ⟨t, rfl⟩
    rw [List.map_append, List.append_assoc]
    exact List.prefix_append _ _

theorem obsFull_prefix_obsFull_iff {α : Type} {h c : List α} {b coin : Bool} :
    obsFull h b <+: obsFull c coin ↔ h = c ∧ b = coin := by
  constructor
  · intro hp
    have hhc : h <+: c := obsPre_prefix_obsFull_iff.1 ((List.prefix_append _ _).trans hp)
    obtain ⟨t, rfl⟩ := hhc
    unfold obsFull obsPre at hp
    rw [List.map_append, List.append_assoc] at hp
    have hp' := (List.prefix_append_right_inj _).1 hp
    cases t with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons_prefix_cons, List.prefix_nil,
        and_true, Sum.inr.injEq] at hp'
      exact ⟨by simp, hp'⟩
    | cons a rest =>
      simp at hp'
  · rintro ⟨rfl, rfl⟩
    exact List.prefix_rfl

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
      have hs' : (V.cand p' (V.idx p')).isSome :=
        Nat.findGreatest_spec (P := fun j => (V.cand p' j).isSome) (hj.trans hpp.length_le)
          (by simp [hcand'])
      obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hs'
      have hidx : V.idx p' = V.idx p :=
        V.cand_unique (Nat.findGreatest_le _) (hj.trans hpp.length_le) hm' hcand'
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
      match s with
      | .inl c => ((false, false), (c, c))
      | .inr p => ((true, SelMode.equivBool p.2.2), (p.1, p.2.1)) :=
    (Primrec.sumCasesOn Primrec.id
      (Primrec.pair (Primrec.const (false, false)) (Primrec.pair Primrec.snd Primrec.snd)).to₂
      (Primrec.pair
        (Primrec.pair (Primrec.const true)
          (hmode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂).of_eq fun s => by
      rcases s with _ | _ <;> rfl
  exact (hsum.comp primrec_equivSum_toFun).of_eq fun m => by cases m <;> rfl

private theorem evalConeModel_computable :
    Computable fun x : SymmetricConeModel α × Bool × Bool × Bool =>
      evalConeModel x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hwhich : Primrec whichCone := Primrec.dom_finite whichCone
  have hobsFull : Primrec fun cb : List α × Bool => obsFull cb.1 cb.2 :=
    Primrec.list_concat.comp
      ((Primrec.list_map Primrec.id (Primrec.sumInl.comp Primrec.snd).to₂).comp Primrec.fst)
      (Primrec.sumInr.comp Primrec.snd)
  have hcones : Primrec fun x : SymmetricConeModel α × Bool × Bool × Bool =>
      (unpackModel x.1).2 := Primrec.snd.comp (primrec_unpackModel.comp Primrec.fst)
  have hflags : Primrec fun x : SymmetricConeModel α × Bool × Bool × Bool =>
      ((unpackModel x.1).1.1, (unpackModel x.1).1.2, x.2.1, x.2.2.1, x.2.2.2) :=
    Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (primrec_unpackModel.comp Primrec.fst)))
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (primrec_unpackModel.comp Primrec.fst)))
        Primrec.snd)
  have hstep : Primrec fun p : (List α × List α) × (Bool × Bool) =>
      obsFull (bif p.2.1 then p.1.2 else p.1.1) p.2.2 :=
    hobsFull.comp (Primrec.pair
      (Primrec.cond (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))
  have hall : Primrec fun x : SymmetricConeModel α × Bool × Bool × Bool =>
      match whichCone ((unpackModel x.1).1.1, (unpackModel x.1).1.2, x.2.1, x.2.2.1, x.2.2.2) with
      | none => ([] : List (ConeObs α))
      | some sel => obsFull (bif sel.1 then (unpackModel x.1).2.2 else (unpackModel x.1).2.1) sel.2 :=
    (Primrec.option_casesOn (hwhich.comp hflags) (Primrec.const [])
      (hstep.comp (Primrec.pair (hcones.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun x => by
      cases whichCone ((unpackModel x.1).1.1, (unpackModel x.1).1.2, x.2.1, x.2.2.1, x.2.2.2) <;>
        rfl
  refine hall.to_comp.of_eq fun ⟨m, c, a, s⟩ => ?_
  cases m with
  | single cone =>
    cases c <;> cases a <;> rfl
  | pair c0 c1 mode =>
    cases mode <;> cases c <;> cases a <;> cases s <;> rfl

theorem coneMachineRun_computable (V : PrefixMachine (SymmetricConeModel α)) :
    Computable (coneMachineRun V) := by
  have hidx : Computable V.idx :=
    (Primrec.nat_findGreatest Primrec.list_length
      (Primrec.primrecPred ((Primrec.option_isSome.comp V.cand_primrec).of_eq fun _ => by simp))).to_comp
  have hvcand : Computable fun p : List Bool => V.cand p (V.idx p) :=
    V.cand_primrec.to_comp.comp (Computable.id.pair hidx)
  have hbody : Computable fun pm : List Bool × SymmetricConeModel α =>
      bif decide (V.idx pm.1 + 3 ≤ pm.1.length) then
        evalConeModel pm.2 (pm.1.getD (V.idx pm.1) false) (pm.1.getD (V.idx pm.1 + 1) false)
          (pm.1.getD (V.idx pm.1 + 2) false)
      else [] := by
    have hj : Computable fun pm : List Bool × SymmetricConeModel α => V.idx pm.1 :=
      hidx.comp Computable.fst
    have hp : Computable fun pm : List Bool × SymmetricConeModel α => pm.1 := Computable.fst
    have hcond : Computable fun pm : List Bool × SymmetricConeModel α =>
        decide (V.idx pm.1 + 3 ≤ pm.1.length) :=
      Primrec.nat_le.decide.to_comp.comp
        (Primrec.nat_add.to_comp.comp hj (Computable.const 3))
        (Computable.list_length.comp hp)
    have hget : ∀ d : ℕ, Computable fun pm : List Bool × SymmetricConeModel α =>
        pm.1.getD (V.idx pm.1 + d) false := fun d =>
      (Primrec.list_getD false).to_comp.comp hp
        (Primrec.nat_add.to_comp.comp hj (Computable.const d))
    have hb0 : Computable fun pm : List Bool × SymmetricConeModel α =>
        pm.1.getD (V.idx pm.1) false := by
      simpa using hget 0
    exact Computable.cond hcond
      (evalConeModel_computable.comp
        (Computable.snd.pair (hb0.pair ((hget 1).pair (hget 2)))))
      (Computable.const [])
  refine (Computable.option_casesOn hvcand (Computable.const []) hbody.to₂).of_eq fun p => ?_
  unfold coneMachineRun
  rcases V.cand p (V.idx p) <;> rfl

/-- **The generative causal-cone monotone machine** of a prefix machine `V`. -/
noncomputable def coneMachine (V : PrefixMachine (SymmetricConeModel α)) :
    MonoMachine (ConeObs α) where
  run := coneMachineRun V
  mono := coneMachineRun_mono V
  comp := coneMachineRun_computable V

/-! ### Exact tape decomposition and sum-over-programs pricing -/

open Classical in
/-- **Sum-over-programs weight** of a generative causal-cone model `m` on `V`:
`∑_{q : m ∈ V.run q} 2^{-|q|}`. -/
noncomputable def progWeight {β : Type} [Primcodable β] (V : PrefixMachine β) (x : β) : ℝ≥0∞ :=
  ∑' q : List Bool, if x ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0

theorem twoPowNeg_KP_le_progWeight {β : Type} [Primcodable β] (V : PrefixMachine β) (x : β) :
    twoPowNeg (V.KP x) ≤ progWeight V x := by
  classical
  by_cases hK : V.KP x = ⊤
  · rw [hK, twoPowNeg_top]
    exact zero_le
  · obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hK
    rw [← hql, twoPowNeg_coe, progWeight]
    refine le_trans (le_of_eq ?_) (le_tsum (fun q' : List Bool =>
      if x ∈ V.run q' then (2⁻¹ : ℝ≥0∞) ^ q'.length else 0) q)
    rw [ite_eq_left hq]

/-- Coding theorem upper bound on `progWeight`: for an optimal `V₀`, the sum over *all* programs
for `x` on any `V` is bounded by `2 ^ c * 2^{-V₀.KP x}`. -/
theorem progWeight_le_twoPowNeg_KP {β : Type} [Primcodable β] {V₀ : PrefixMachine β}
    (hV₀ : V₀.Optimal) (V : PrefixMachine β) :
    ∃ c : ℕ, ∀ x, progWeight V x ≤ 2 ^ c * twoPowNeg (V₀.KP x) :=
  hV₀.tsum_programs_le V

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
    have hsome : (V.cand (ω.take n) (V.idx (ω.take n))).isSome :=
      Nat.findGreatest_spec (P := fun j => (V.cand (ω.take n) j).isSome) hj (by simp [hcand])
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hsome
    have hidx : V.idx (ω.take n) = q.length :=
      V.cand_unique (Nat.findGreatest_le _) hj hm' hcand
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

/-- Emission probability of a single model `m` on Heads (`coin = true`) and on Tails (`coin = false`). -/
noncomputable def emitModel [DecidableEq α] (m : SymmetricConeModel α) (coin : Bool)
    (y : List (ConeObs α)) : ℝ≥0∞ :=
  8⁻¹ * ∑ aux : Bool, ∑ selBit : Bool,
    if y <+: evalConeModel m coin aux selBit then (1 : ℝ≥0∞) else 0

private theorem tapeMeasure_three_bits (P : Bool → Bool → Bool → Prop) [∀ c a s, Decidable (P c a s)] :
    tapeMeasure {θ : Tape | P (θ 0) (θ 1) (θ 2)} =
      8⁻¹ * ∑ c : Bool, ∑ a : Bool, ∑ s : Bool, if P c a s then (1 : ℝ≥0∞) else 0 := by
  classical
  let f : Bool → Bool → Bool → Bool := fun c a s => decide (P c a s)
  let F : Finset (List Bool) :=
    ((bitWords 3).filter fun w => f (w.getD 0 false) (w.getD 1 false) (w.getD 2 false)).toFinset
  have hFlen : ∀ w ∈ F, w.length = 3 := fun w hw => by
    simp only [F, List.mem_toFinset, List.mem_filter, mem_bitWords] at hw
    exact hw.1
  have hset : {θ : Tape | P (θ 0) (θ 1) (θ 2)} =
      {θ : Tape | θ.take 3 ∈ F ∧ Tape.shift 3 θ ∈ Set.univ} := by
    ext θ
    simp only [F, f, mem_ofPred_eq, List.mem_toFinset, List.mem_filter, mem_bitWords,
      Tape.length_take, true_and, mem_univ, and_true, decide_eq_true_eq]
    have hg0 : (θ.take 3).getD 0 false = θ 0 := by simp [Tape.take]
    have hg1 : (θ.take 3).getD 1 false = θ 1 := by simp [Tape.take]
    have hg2 : (θ.take 3).getD 2 false = θ 2 := by simp [Tape.take]
    rw [hg0, hg1, hg2]
  rw [hset, tapeMeasure_take_mem_shift_mem F hFlen MeasurableSet.univ, measure_univ, mul_one]
  have h8 : (2⁻¹ : ℝ≥0∞) ^ 3 = 8⁻¹ := by
    rw [← ENNReal.inv_pow]
    norm_num
  rw [h8, mul_comm]
  congr 1
  have hiff : ∀ c a s, (if P c a s then (1 : ℝ≥0∞) else 0) =
      ((if f c a s = true then 1 else 0 : ℕ) : ℝ≥0∞) :=
    fun c a s => by by_cases h : P c a s <;> simp [f, h]
  simp_rw [hiff, ← Nat.cast_sum]
  rw [List.toFinset_card_of_nodup ((nodup_bitWords 3).filter _), ← List.countP_eq_length_filter]
  congr 1
  generalize f = g
  have hbw : bitWords 3 =
      [[false, false, false], [true, false, false], [false, true, false], [true, true, false],
       [false, false, true], [true, false, true], [false, true, true], [true, true, true]] := rfl
  rw [hbw]
  simp only [List.countP_cons, List.countP_nil, List.getD_cons_zero, List.getD_cons_succ,
    Fintype.sum_bool]
  omega

/-- **Exact sum-over-programs decomposition of `headsMass` and `tailsMass`**. -/
theorem mass_coneMachine_coin [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) (coin : Bool) :
    (if coin then headsMass V y else tailsMass V y) =
      ∑' m : SymmetricConeModel α, progWeight V m * emitModel m coin y := by
  classical
  set E : Set Tape := if coin then Produces (coneMachine V) y ∩ headsEvent V
    else Produces (coneMachine V) y ∩ (headsEvent V)ᶜ
  have hE : (if coin then headsMass V y else tailsMass V y) = tapeMeasure E := by
    cases coin <;> rfl
  rw [hE]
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
  have hpart : E = ⋃ q : List Bool,
      {ω : Tape | ∃ m ∈ V.run q, ω.take q.length = q ∧ ω q.length = coin ∧
        y <+: evalConeModel m coin (ω (q.length + 1)) (ω (q.length + 2))} := by
    ext ω
    simp only [E, mem_iUnion, mem_ofPred_eq]
    have huniq : ∀ {q₁ q₂ m₁ m₂}, m₁ ∈ V.run q₁ → m₂ ∈ V.run q₂ →
        ω.take q₁.length = q₁ → ω.take q₂.length = q₂ → q₁ = q₂ ∧ m₁ = m₂ := by
      intro q₁ q₂ m₁ m₂ hm₁ hm₂ ht₁ ht₂
      have hd₁ : q₁ ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨m₁, hm₁⟩
      have hd₂ : q₂ ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨m₂, hm₂⟩
      have hqeq : q₁ = q₂ := by
        rcases Tape.take_eq_take_prefix ht₁ ht₂ with hp | hp
        · exact V.prefixFree _ hd₁ _ hd₂ hp
        · exact (V.prefixFree _ hd₂ _ hd₁ hp).symm
      subst hqeq
      exact ⟨rfl, Part.mem_unique hm₁ hm₂⟩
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
        obtain ⟨rfl, -⟩ := huniq hm hm' ht ht'
        rw [hfalse] at htrue
        exact Bool.noConfusion htrue
    · simp only [↓reduceIte, mem_inter_iff, mem_produces_coneMachine_iff V hy, headsEvent]
      constructor
      · rintro ⟨⟨q, m, hm, ht, hev⟩, ⟨q', m', hm', ht', htrue⟩⟩
        obtain ⟨rfl, -⟩ := huniq hm hm' ht ht'
        exact ⟨q, m, hm, ht, htrue, htrue ▸ hev⟩
      · rintro ⟨q, m, hm, ht, htrue, hev⟩
        exact ⟨⟨q, m, hm, ht, htrue.symm ▸ hev⟩, ⟨q, m, hm, ht, htrue⟩⟩
  have hpiece_meas : ∀ q : List Bool, MeasurableSet
      {ω : Tape | ∃ m ∈ V.run q, ω.take q.length = q ∧ ω q.length = coin ∧
        y <+: evalConeModel m coin (ω (q.length + 1)) (ω (q.length + 2))} := by
    intro q
    by_cases hd : ∃ m, m ∈ V.run q
    · obtain ⟨m, hm⟩ := hd
      have heq : {ω : Tape | ∃ m' ∈ V.run q, ω.take q.length = q ∧ ω q.length = coin ∧
          y <+: evalConeModel m' coin (ω (q.length + 1)) (ω (q.length + 2))} =
          {ω : Tape | ω.take q.length = q ∧
            Tape.shift q.length ω ∈ {θ : Tape | θ 0 = coin ∧
              y <+: evalConeModel m coin (θ 1) (θ 2)}} := by
        ext ω
        simp only [mem_ofPred_eq, Tape.shift_apply, zero_add, Nat.add_comm 1, Nat.add_comm 2]
        exact ⟨fun ⟨m', hm', hrest⟩ => Part.mem_unique hm' hm ▸ hrest,
          fun hrest => ⟨m, hm, hrest⟩⟩
      rw [heq]
      exact (measurableSet_take_eq _ _).inter (measurable_shift _ (hS_meas m))
    · have hempty : {ω : Tape | ∃ m ∈ V.run q, ω.take q.length = q ∧ ω q.length = coin ∧
          y <+: evalConeModel m coin (ω (q.length + 1)) (ω (q.length + 2))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨m, hm, _⟩ => hd ⟨m, hm⟩
      rw [hempty]
      exact MeasurableSet.empty
  have hdisj : Pairwise fun q₁ q₂ : List Bool => Disjoint
      {ω : Tape | ∃ m ∈ V.run q₁, ω.take q₁.length = q₁ ∧ ω q₁.length = coin ∧
        y <+: evalConeModel m coin (ω (q₁.length + 1)) (ω (q₁.length + 2))}
      {ω : Tape | ∃ m ∈ V.run q₂, ω.take q₂.length = q₂ ∧ ω q₂.length = coin ∧
        y <+: evalConeModel m coin (ω (q₂.length + 1)) (ω (q₂.length + 2))} := by
    intro q₁ q₂ hne
    refine Set.disjoint_left.2 fun ω ⟨m₁, hm₁, ht₁, _⟩ ⟨m₂, hm₂, ht₂, _⟩ => hne ?_
    have hd₁ : q₁ ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨m₁, hm₁⟩
    have hd₂ : q₂ ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨m₂, hm₂⟩
    rcases Tape.take_eq_take_prefix ht₁ ht₂ with hp | hp
    · exact V.prefixFree _ hd₁ _ hd₂ hp
    · exact (V.prefixFree _ hd₂ _ hd₁ hp).symm
  rw [hpart, measure_iUnion hdisj hpiece_meas]
  have hterm : ∀ q : List Bool,
      tapeMeasure {ω : Tape | ∃ m ∈ V.run q, ω.take q.length = q ∧ ω q.length = coin ∧
        y <+: evalConeModel m coin (ω (q.length + 1)) (ω (q.length + 2))} =
      ∑' m : SymmetricConeModel α,
        (if m ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) * emitModel m coin y := by
    intro q
    by_cases hd : ∃ m, m ∈ V.run q
    · obtain ⟨m, hm⟩ := hd
      rw [tsum_eq_single m fun m' hm' => by
        rw [ite_eq_right fun h => hm' (Part.mem_unique h hm), zero_mul],
        ite_eq_left hm]
      have heq : {ω : Tape | ∃ m' ∈ V.run q, ω.take q.length = q ∧ ω q.length = coin ∧
          y <+: evalConeModel m' coin (ω (q.length + 1)) (ω (q.length + 2))} =
          {ω : Tape | ω.take q.length = q ∧
            Tape.shift q.length ω ∈ {θ : Tape | θ 0 = coin ∧
              y <+: evalConeModel m coin (θ 1) (θ 2)}} := by
        ext ω
        simp only [mem_ofPred_eq, Tape.shift_apply, zero_add, Nat.add_comm 1, Nat.add_comm 2]
        exact ⟨fun ⟨m', hm', hrest⟩ => Part.mem_unique hm' hm ▸ hrest,
          fun hrest => ⟨m, hm, hrest⟩⟩
      rw [heq, tapeMeasure_take_eq_shift_mem rfl (hS_meas m),
        tapeMeasure_three_bits (fun c a s => c = coin ∧ y <+: evalConeModel m coin a s)]
      congr 1
      rw [Fintype.sum_bool]
      cases coin <;> simp [emitModel]
    · have hempty : {ω : Tape | ∃ m ∈ V.run q, ω.take q.length = q ∧ ω q.length = coin ∧
          y <+: evalConeModel m coin (ω (q.length + 1)) (ω (q.length + 2))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨m, hm, _⟩ => hd ⟨m, hm⟩
      have hzero : ∀ m, (if m ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) *
          emitModel m coin y = 0 := fun m => by
        rw [ite_eq_right fun hm => hd ⟨m, hm⟩, zero_mul]
      simp [hempty, hzero]
  simp_rw [hterm]
  rw [tsum_comm]
  exact tsum_congr fun m => by rw [progWeight, ENNReal.tsum_mul_right]

/-! ### Permutation invariance of `coneMachine` under slot swap -/

omit [Primcodable α] in
theorem emitModel_swap [DecidableEq α] (m : SymmetricConeModel α) (coin : Bool)
    (y : List (ConeObs α)) : emitModel m.swap coin y = emitModel m coin y := by
  cases m with
  | single c => rfl
  | pair c0 c1 mode =>
    cases mode <;> cases coin <;>
      simp only [SymmetricConeModel.swap, emitModel, evalConeModel, Fintype.sum_bool,
        Bool.cond_true, Bool.cond_false] <;>
      ac_rfl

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
theorem headsMass_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) :
    headsMass (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) y =
      headsMass V y := by
  have h1 := mass_coneMachine_coin
    (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) hy true
  have h2 := mass_coneMachine_coin V hy true
  simp only [↓reduceIte] at h1 h2
  rw [h1, h2, ← (SymmetricConeModel.swapEquiv α).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [SymmetricConeModel.swapEquiv, Equiv.coe_fn_mk]
  rw [progWeight_map_swap, m.swap_swap, emitModel_swap]

theorem tailsMass_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) :
    tailsMass (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) y =
      tailsMass V y := by
  have h1 := mass_coneMachine_coin
    (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) hy false
  have h2 := mass_coneMachine_coin V hy false
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [h1, h2, ← (SymmetricConeModel.swapEquiv α).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [SymmetricConeModel.swapEquiv, Equiv.coe_fn_mk]
  rw [progWeight_map_swap, m.swap_swap, emitModel_swap]

theorem M_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {y : List (ConeObs α)} (hy : y ≠ []) :
    M (coneMachine (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap)) y =
      M (coneMachine V) y := by
  rw [← headsMass_add_tailsMass, ← headsMass_add_tailsMass,
    headsMass_coneMachine_swap V hy, tailsMass_coneMachine_swap V hy]

theorem credHeads_coneMachine_swap [DecidableEq α] (V : PrefixMachine (SymmetricConeModel α))
    {h : List α} (hh : h ≠ []) :
    credHeads (V.map SymmetricConeModel.swap computable_symmetricConeModel_swap) h =
      credHeads V h := by
  have hy : obsPre h ≠ [] := mt obsPre_eq_nil_iff.1 hh
  rw [credHeads, credHeads, headsMass_coneMachine_swap V hy, M_coneMachine_swap V hy]

end MachineConstruction

/-! ### 3. Master Credence Formula & the Three Causal-Cone Regimes -/

section Regimes

variable {α : Type} [Primcodable α] [DecidableEq α]

/-- Total sum-over-programs weight of single-cone local models matching pre-reveal history `h`. -/
noncomputable def singleWeight (V : PrefixMachine (SymmetricConeModel α)) (h : List α) : ℝ≥0∞ :=
  ∑' m : SymmetricConeModel α, match m with
    | .single c => if h <+: c then progWeight V m else 0
    | .pair _ _ _ => 0

/-- Multiplicity-weighted sum-over-programs weight of two-cone `slot` models matching `h`. -/
noncomputable def pairSlotWeight (V : PrefixMachine (SymmetricConeModel α)) (h : List α) : ℝ≥0∞ :=
  ∑' m : SymmetricConeModel α, match m with
    | .single _ => 0
    | .pair c0 c1 .slot =>
        progWeight V m * ((if h <+: c0 then 1 else 0) + (if h <+: c1 then 1 else 0))
    | .pair _ _ .census => 0

/-- Multiplicity-weighted sum-over-programs weight of two-cone `census` models matching `h`. -/
noncomputable def pairCensusWeight (V : PrefixMachine (SymmetricConeModel α)) (h : List α) : ℝ≥0∞ :=
  ∑' m : SymmetricConeModel α, match m with
    | .single _ => 0
    | .pair _ _ .slot => 0
    | .pair c0 c1 .census =>
        progWeight V m * ((if h <+: c0 then 1 else 0) + (if h <+: c1 then 1 else 0))

omit [Primcodable α] in
private theorem emitModel_obsPre_heads (m : SymmetricConeModel α) (h : List α) (hh : h ≠ []) :
    emitModel m true (obsPre h) = match m with
      | .single c => if h <+: c then 4⁻¹ else 0
      | .pair c0 c1 .slot => 8⁻¹ * ((if h <+: c0 then 1 else 0) + (if h <+: c1 then 1 else 0))
      | .pair c0 c1 .census => 4⁻¹ * ((if h <+: c0 then 1 else 0) + (if h <+: c1 then 1 else 0)) := by
  have hy : ¬ obsPre h <+: ([] : List (ConeObs α)) := by
    rw [List.prefix_nil, obsPre_eq_nil_iff]
    exact hh
  have h82 : (8⁻¹ : ℝ≥0∞) * 2 = 4⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have h84 : (8⁻¹ : ℝ≥0∞) * 4 = 4⁻¹ * 2 := by
    rw [← h82, mul_assoc]
    norm_num
  cases m with
  | single c =>
    by_cases hc : h <+: c
    · simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.true_and, Bool.not_false,
        Bool.not_true, Bool.cond_true, Bool.cond_false, obsPre_prefix_obsFull_iff,
        hy, hc, ↓reduceIte, zero_add]
      rw [add_zero, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h82]
    · simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.true_and, Bool.not_false,
        Bool.not_true, Bool.cond_true, Bool.cond_false, obsPre_prefix_obsFull_iff,
        hy, hc, ↓reduceIte, add_zero, mul_zero]
  | pair c0 c1 mode =>
    cases mode
    · by_cases hc0 : h <+: c0 <;> by_cases hc1 : h <+: c1 <;>
        simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
          obsPre_prefix_obsFull_iff, hy, hc0, hc1, ↓reduceIte, add_zero, zero_add, mul_zero, mul_one]
    · by_cases hc0 : h <+: c0 <;> by_cases hc1 : h <+: c1 <;>
        simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
          obsPre_prefix_obsFull_iff, hc0, hc1, ↓reduceIte, add_zero, zero_add, mul_zero, mul_one]
      · rw [show ((1 : ℝ≥0∞) + 1) + (1 + 1) = 4 by norm_num, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h84]
      · rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h82]
      · rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h82]

omit [Primcodable α] in
private theorem emitModel_obsPre_tails (m : SymmetricConeModel α) (h : List α) :
    emitModel m false (obsPre h) = match m with
      | .single c => if h <+: c then 2⁻¹ else 0
      | .pair c0 c1 .slot => 4⁻¹ * ((if h <+: c0 then 1 else 0) + (if h <+: c1 then 1 else 0))
      | .pair c0 c1 .census => 4⁻¹ * ((if h <+: c0 then 1 else 0) + (if h <+: c1 then 1 else 0)) := by
  have h84 : (8⁻¹ : ℝ≥0∞) * 4 = 2⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have h82 : (8⁻¹ : ℝ≥0∞) * 2 = 4⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have h84' : (8⁻¹ : ℝ≥0∞) * 4 = 4⁻¹ * 2 := by
    rw [← h82, mul_assoc]
    norm_num
  cases m with
  | single c =>
    by_cases hc : h <+: c
    · simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.false_and, Bool.cond_false,
        obsPre_prefix_obsFull_iff, hc, ↓reduceIte]
      rw [show ((1 : ℝ≥0∞) + 1) + (1 + 1) = 4 by norm_num, h84]
    · simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.false_and, Bool.cond_false,
        obsPre_prefix_obsFull_iff, hc, ↓reduceIte, add_zero, mul_zero]
  | pair c0 c1 mode =>
    cases mode <;> by_cases hc0 : h <+: c0 <;> by_cases hc1 : h <+: c1 <;>
      simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.cond_false, Bool.cond_true,
        obsPre_prefix_obsFull_iff, hc0, hc1, ↓reduceIte, add_zero, zero_add, mul_zero, mul_one]
    · rw [show ((1 : ℝ≥0∞) + 1) + (1 + 1) = 4 by norm_num, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h84']
    · rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h82]
    · rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h82]
    · rw [show ((1 : ℝ≥0∞) + 1) + (1 + 1) = 4 by norm_num, show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h84']
    · rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h82]
    · rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h82]

/-- Exact formula for `headsMass V (obsPre h)` in terms of `singleWeight`, `pairSlotWeight`, and
`pairCensusWeight`. -/
theorem headsMass_coneMachine_obsPre (V : PrefixMachine (SymmetricConeModel α)) {h : List α}
    (hh : h ≠ []) :
    headsMass V (obsPre h) =
      8⁻¹ * ((2 * singleWeight V h + pairSlotWeight V h) + 2 * pairCensusWeight V h) := by
  have hy : obsPre h ≠ [] := mt obsPre_eq_nil_iff.1 hh
  have hm := mass_coneMachine_coin V hy true
  simp only [↓reduceIte] at hm
  rw [hm]
  symm
  rw [singleWeight, pairSlotWeight, pairCensusWeight,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← tsum_add, ← tsum_add, ← ENNReal.tsum_mul_left]
  have h82 : (8⁻¹ : ℝ≥0∞) * 2 = 4⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  refine tsum_congr fun m => ?_
  rw [emitModel_obsPre_heads m h hh]
  cases m with
  | single c =>
    by_cases hc : h <+: c <;> simp only [hc, ↓reduceIte, mul_zero, add_zero]
    rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, h82, mul_comm]
  | pair c0 c1 mode =>
    cases mode
    · simp only [mul_zero, zero_add, add_zero]
      ac_rfl
    · simp only [mul_zero, zero_add]
      rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, h82]
      ac_rfl

/-- Exact formula for `tailsMass V (obsPre h)` in terms of `singleWeight`, `pairSlotWeight`, and
`pairCensusWeight`. -/
theorem tailsMass_coneMachine_obsPre (V : PrefixMachine (SymmetricConeModel α)) {h : List α}
    (hh : h ≠ []) :
    tailsMass V (obsPre h) =
      8⁻¹ * (2 * (2 * singleWeight V h + pairSlotWeight V h) + 2 * pairCensusWeight V h) := by
  have hy : obsPre h ≠ [] := mt obsPre_eq_nil_iff.1 hh
  have hm := mass_coneMachine_coin V hy false
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  rw [hm]
  symm
  rw [mul_add (2 : ℝ≥0∞), singleWeight, pairSlotWeight, pairCensusWeight,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add, ← ENNReal.tsum_mul_left]
  have h84 : (8⁻¹ : ℝ≥0∞) * 4 = 2⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have h82 : (8⁻¹ : ℝ≥0∞) * 2 = 4⁻¹ := by
    rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  refine tsum_congr fun m => ?_
  rw [emitModel_obsPre_tails m h]
  cases m with
  | single c =>
    by_cases hc : h <+: c <;> simp only [hc, ↓reduceIte, mul_zero, add_zero]
    rw [← mul_assoc (2 : ℝ≥0∞) 2, show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
      ← mul_assoc (8⁻¹ : ℝ≥0∞) 4, h84, mul_comm]
  | pair c0 c1 mode =>
    cases mode
    · simp only [mul_zero, zero_add, add_zero]
      rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, h82]
      ac_rfl
    · simp only [mul_zero, zero_add]
      rw [← mul_assoc (8⁻¹ : ℝ≥0∞) 2, h82]
      ac_rfl

/-- **Master Generative Sum-Over-Programs Credence Formula (`credHeads_coneMachine_eq`)**:
for any nonempty history `h`, with effective local/slot weight
`a = 2 * singleWeight V h + pairSlotWeight V h` and pair-census weight `c = pairCensusWeight V h`:
`credHeads V h = (a + 2 * c) / (3 * a + 4 * c)`. -/
theorem credHeads_coneMachine_eq (V : PrefixMachine (SymmetricConeModel α)) {h : List α}
    (hh : h ≠ []) :
    let a := 2 * singleWeight V h + pairSlotWeight V h
    let c := pairCensusWeight V h
    credHeads V h = (a + 2 * c) / (3 * a + 4 * c) := by
  dsimp only
  set a := 2 * singleWeight V h + pairSlotWeight V h
  set c := pairCensusWeight V h
  rw [credHeads, ← headsMass_add_tailsMass, headsMass_coneMachine_obsPre V hh,
    tailsMass_coneMachine_obsPre V hh, ← mul_add,
    show (a + 2 * c) + (2 * a + 2 * c) = 3 * a + 4 * c by ring,
    ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]

/-- When every supported model has exact cone length `|h|` (`m` reveals the coin right after `h`),
`credHeads V h` coincides with the literal Solomonoff predictive probability
`SOA.Solomonoff.cond (coneMachine V) (obsPre h) [Sum.inr true]`. -/
theorem cond_coneMachine_reveal_eq_credHeads (V : PrefixMachine (SymmetricConeModel α))
    {h : List α} (hh : h ≠ [])
    (hexact : ∀ m, progWeight V m ≠ 0 → match m with
      | .single c => h <+: c → h = c
      | .pair c0 c1 _ => (h <+: c0 → h = c0) ∧ (h <+: c1 → h = c1)) :
    SOA.Solomonoff.cond (coneMachine V) (obsPre h) [Sum.inr true] = credHeads V h := by
  rw [SOA.Solomonoff.cond, credHeads, ← obsFull]
  congr 1
  have hyFull : obsFull h true ≠ [] := by simp [obsFull]
  have hyPre : obsPre h ≠ [] := mt obsPre_eq_nil_iff.1 hh
  rw [← headsMass_add_tailsMass V (obsFull h true)]
  have hT0 : tailsMass V (obsFull h true) = 0 := by
    have hm := mass_coneMachine_coin V hyFull false
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    rw [hm]
    have h0 : ∀ m : SymmetricConeModel α, progWeight V m * emitModel m false (obsFull h true) = 0 := by
      intro m
      have he0 : emitModel m false (obsFull h true) = 0 := by
        cases m with
        | single c =>
          simp [emitModel, evalConeModel, obsFull_prefix_obsFull_iff]
        | pair c0 c1 mode =>
          cases mode <;> simp [emitModel, evalConeModel, obsFull_prefix_obsFull_iff]
      rw [he0, mul_zero]
    simp_rw [h0]
    exact tsum_zero
  rw [hT0, add_zero]
  have h1 := mass_coneMachine_coin V hyFull true
  have h2 := mass_coneMachine_coin V hyPre true
  simp only [↓reduceIte] at h1 h2
  rw [h1, h2]
  refine tsum_congr fun m => ?_
  by_cases hw : progWeight V m = 0
  · simp [hw]
  · congr 1
    have hex := hexact m hw
    have hnotnil1 : ¬ obsFull h true <+: ([] : List (ConeObs α)) := by simp [obsFull]
    have hnotnil2 : ¬ obsPre h <+: ([] : List (ConeObs α)) := by
      rw [List.prefix_nil, obsPre_eq_nil_iff]; exact hh
    cases m with
    | single c =>
      have hiff : (h = c) ↔ (h <+: c) := ⟨fun e => e ▸ List.prefix_rfl, hex⟩
      simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.true_and, Bool.not_false,
        Bool.not_true, Bool.cond_true, Bool.cond_false, obsFull_prefix_obsFull_iff, and_true,
        obsPre_prefix_obsFull_iff, hnotnil1, hnotnil2, ↓reduceIte, hiff]
    | pair c0 c1 mode =>
      have hiff0 : (h = c0) ↔ (h <+: c0) := ⟨fun e => e ▸ List.prefix_rfl, hex.1⟩
      have hiff1 : (h = c1) ↔ (h <+: c1) := ⟨fun e => e ▸ List.prefix_rfl, hex.2⟩
      cases mode <;>
        simp only [emitModel, evalConeModel, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
          obsFull_prefix_obsFull_iff, and_true, obsPre_prefix_obsFull_iff,
          hnotnil1, hnotnil2, ↓reduceIte, hiff0, hiff1]

/-! ### Quantitative Bounds on `singleWeight`, `pairSlotWeight`, `pairCensusWeight` -/

theorem sum_progWeight_le_one {β : Type} [Primcodable β] (V : PrefixMachine β) :
    ∑' x : β, progWeight V x ≤ 1 := by
  classical
  unfold progWeight
  rw [tsum_comm]
  have hle : ∀ q : List Bool,
      (∑' x : β, if x ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) ≤
        if (V.run q).Dom then (2⁻¹ : ℝ≥0∞) ^ q.length else 0 := by
    intro q
    by_cases hd : ∃ x, x ∈ V.run q
    · obtain ⟨x, hx⟩ := hd
      rw [tsum_eq_single x fun x' hx' => ite_eq_right fun h => hx' (Part.mem_unique h hx),
        ite_eq_left hx, ite_eq_left (Part.dom_iff_mem.2 ⟨x, hx⟩)]
    · have h0 : ∀ x, (if x ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) = 0 :=
        fun x => ite_eq_right fun hx => hd ⟨x, hx⟩
      simp [h0]
  refine (tsum_le_tsum hle).trans ?_
  let D : Set (List Bool) := {q : List Bool | (V.run q).Dom}
  have hdisj : Pairwise fun q₁ q₂ : D =>
      Disjoint {ω : Tape | ω.take q₁.1.length = q₁.1}
        {ω : Tape | ω.take q₂.1.length = q₂.1} := by
    intro q₁ q₂ hne
    refine Set.disjoint_left.2 fun ω ht₁ ht₂ => hne (Subtype.ext ?_)
    rcases Tape.take_eq_take_prefix ht₁ ht₂ with hp | hp
    · exact V.prefixFree _ q₁.2 _ q₂.2 hp
    · exact (V.prefixFree _ q₂.2 _ q₁.2 hp).symm
  have hmeas := measure_iUnion (μ := tapeMeasure) hdisj fun q : D =>
    measurableSet_take_eq q.1.length q.1
  have hle1 : ∑' q : D, (2⁻¹ : ℝ≥0∞) ^ q.1.length ≤ 1 := by
    have hcyl : ∀ q : D,
        (2⁻¹ : ℝ≥0∞) ^ q.1.length = tapeMeasure {ω : Tape | ω.take q.1.length = q.1} :=
      fun q => (tapeMeasure_take_eq rfl).symm
    simp_rw [hcyl]
    rw [← hmeas]
    exact prob_le_one
  rw [tsum_subtype D fun q => (2⁻¹ : ℝ≥0∞) ^ q.length] at hle1
  exact hle1

theorem singleWeight_le_one (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    singleWeight V h ≤ 1 := by
  refine (tsum_le_tsum fun m => ?_).trans (sum_progWeight_le_one V)
  cases m with
  | single c => by_cases hc : h <+: c <;> simp [hc]
  | pair _ _ _ => exact zero_le

theorem pairSlotWeight_le_two (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    pairSlotWeight V h ≤ 2 := by
  calc pairSlotWeight V h
      ≤ ∑' m : SymmetricConeModel α, progWeight V m * 2 := by
        refine tsum_le_tsum fun m => ?_
        cases m with
        | single _ => exact zero_le
        | pair c0 c1 mode =>
          cases mode
          · refine mul_le_mul_right ?_ _
            by_cases h0 : h <+: c0 <;> by_cases h1 : h <+: c1 <;> norm_num [h0, h1]
          · exact zero_le
    _ = (∑' m, progWeight V m) * 2 := ENNReal.tsum_mul_right
    _ ≤ 1 * 2 := mul_le_mul_left (sum_progWeight_le_one V) 2
    _ = 2 := one_mul 2

theorem pairCensusWeight_le_two (V : PrefixMachine (SymmetricConeModel α)) (h : List α) :
    pairCensusWeight V h ≤ 2 := by
  calc pairCensusWeight V h
      ≤ ∑' m : SymmetricConeModel α, progWeight V m * 2 := by
        refine tsum_le_tsum fun m => ?_
        cases m with
        | single _ => exact zero_le
        | pair c0 c1 mode =>
          cases mode
          · exact zero_le
          · refine mul_le_mul_right ?_ _
            by_cases h0 : h <+: c0 <;> by_cases h1 : h <+: c1 <;> norm_num [h0, h1]
    _ = (∑' m, progWeight V m) * 2 := ENNReal.tsum_mul_right
    _ ≤ 1 * 2 := mul_le_mul_left (sum_progWeight_le_one V) 2
    _ = 2 := one_mul 2

/-- Real-valued formula `(credHeads V h).toReal = (a + 2c) / (3a + 4c)`. -/
theorem toReal_credHeads_eq (V : PrefixMachine (SymmetricConeModel α)) {h : List α} (hh : h ≠ []) :
    let a := (2 * singleWeight V h + pairSlotWeight V h).toReal
    let c := (pairCensusWeight V h).toReal
    (credHeads V h).toReal = (a + 2 * c) / (3 * a + 4 * c) := by
  dsimp only
  rw [credHeads_coneMachine_eq V hh]
  set A := 2 * singleWeight V h + pairSlotWeight V h
  set C := pairCensusWeight V h
  have hAtop : A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (singleWeight_le_one V h)),
      ne_top_of_le_ne_top (by simp) (pairSlotWeight_le_two V h)⟩
  have hCtop : C ≠ ⊤ := ne_top_of_le_ne_top (by simp) (pairCensusWeight_le_two V h)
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
    (hhA : hA ≠ []) {κ₁ κ₂ : ℕ}
    (ha0 : 2 * singleWeight V hA + pairSlotWeight V hA ≠ 0)
    (hc_lo : 2⁻¹ ^ κ₁ * (2 * singleWeight V hA + pairSlotWeight V hA) ≤ pairCensusWeight V hA)
    (ha_lo : 2⁻¹ ^ κ₂ * pairCensusWeight V hA ≤ 2 * singleWeight V hA + pairSlotWeight V hA) :
    1 / 3 + 2 / (9 * (2 : ℝ) ^ κ₁ + 12) ≤ (credHeads V hA).toReal ∧
      (credHeads V hA).toReal ≤ 1 / 2 - 1 / (6 + 8 * (2 : ℝ) ^ κ₂) := by
  rw [toReal_credHeads_eq V hhA]
  set A := 2 * singleWeight V hA + pairSlotWeight V hA
  set C := pairCensusWeight V hA
  have hAtop : A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (singleWeight_le_one V hA)),
      ne_top_of_le_ne_top (by simp) (pairSlotWeight_le_two V hA)⟩
  have hCtop : C ≠ ⊤ := ne_top_of_le_ne_top (by simp) (pairCensusWeight_le_two V hA)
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

private theorem partrec_cond {γ σ : Type} [Primcodable γ] [Primcodable σ]
    {c : γ → Bool} {f g : γ →. σ} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec fun a => bif c a then f a else g a := by
  let st : γ → ℕ → Option σ := fun a s =>
    bif c a then stageEval hf s a else stageEval hg s a
  have hst : Computable₂ st :=
    Computable.cond (hc.comp Computable.fst)
      ((primrec_stageEval hf).to_comp.comp Computable.snd Computable.fst)
      ((primrec_stageEval hg).to_comp.comp Computable.snd Computable.fst)
  refine (Partrec.rfindOpt hst).of_eq fun a => Part.ext fun y => ?_
  rw [mem_rfindOpt_of_unique fun {m n y₁ y₂} h₁ h₂ => by
    cases hca : c a <;> simp only [st, hca, Bool.cond_true, Bool.cond_false] at h₁ h₂ <;>
      exact Part.mem_unique (stageEval_sound h₁) (stageEval_sound h₂)]
  cases hca : c a <;> simp only [st, hca, Bool.cond_true, Bool.cond_false]
  · exact ⟨fun ⟨_, hs⟩ => stageEval_sound hs, stageEval_complete⟩
  · exact ⟨fun ⟨_, hs⟩ => stageEval_sound hs, stageEval_complete⟩

/-- **Existence of an optimal shared-origin model machine (`exists_cloned_machine_strictly_between`)**:
for any computable map `f : List α → List α` (modeling the incubator room relabeling `A ↦ B`),
there exist a generative prefix machine `V : PrefixMachine (SymmetricConeModel α)` (built on an
optimal prefix machine `V₀`) and constants `δ₁, δ₂ > 0` such that for *every* nonempty pre-reveal
cone `coneA : List α` (of arbitrarily large complexity!), `credHeads V coneA` lies strictly inside
`[1/3 + δ₁, 1/2 - δ₂]`. -/
theorem exists_cloned_machine_strictly_between (f : List α → List α) (hf : Computable f) :
    ∃ (V : PrefixMachine (SymmetricConeModel α)) (δ₁ δ₂ : ℝ),
      0 < δ₁ ∧ 0 < δ₂ ∧
      ∀ coneA : List α, coneA ≠ [] →
        1 / 3 + δ₁ ≤ (credHeads V coneA).toReal ∧
          (credHeads V coneA).toReal ≤ 1 / 2 - δ₂ := by
  obtain ⟨V₀, hV₀⟩ := PrefixMachine.exists_optimal (List α)
  let V : PrefixMachine (SymmetricConeModel α) :=
    { run := fun q => match q with
        | false :: r => (V₀.run r).map SymmetricConeModel.single
        | true :: false :: r => (V₀.run r).map fun c => SymmetricConeModel.pair c (f c) .slot
        | true :: true :: r => (V₀.run r).map fun c => SymmetricConeModel.pair c (f c) .census
        | _ => Part.none
      prefixFree := by
        intro q₁ h₁ q₂ h₂ hpre
        rcases q₁ with _ | ⟨b₁, r₁⟩
        · simp at h₁
        · rcases q₂ with _ | ⟨b₂, r₂⟩
          · simp at h₂
          · obtain ⟨rfl, hpre₁⟩ := List.cons_prefix_cons.1 hpre
            cases b₁
            · simp only [mem_ofPred_eq, Part.dom_iff_mem, Part.mem_map_iff] at h₁ h₂
              obtain ⟨_, c₁, hc₁, _⟩ := h₁
              obtain ⟨_, c₂, hc₂, _⟩ := h₂
              rw [V₀.prefixFree _ (Part.dom_iff_mem.2 ⟨c₁, hc₁⟩) _
                (Part.dom_iff_mem.2 ⟨c₂, hc₂⟩) hpre₁]
            · rcases r₁ with _ | ⟨m₁, s₁⟩
              · simp at h₁
              · rcases r₂ with _ | ⟨m₂, s₂⟩
                · simp at h₂
                · obtain ⟨rfl, hpre₂⟩ := List.cons_prefix_cons.1 hpre₁
                  cases m₁ <;>
                  · simp only [mem_ofPred_eq, Part.dom_iff_mem, Part.mem_map_iff] at h₁ h₂
                    obtain ⟨_, c₁, hc₁, _⟩ := h₁
                    obtain ⟨_, c₂, hc₂, _⟩ := h₂
                    rw [V₀.prefixFree _ (Part.dom_iff_mem.2 ⟨c₁, hc₁⟩) _
                      (Part.dom_iff_mem.2 ⟨c₂, hc₂⟩) hpre₂]
      comp := by
        have hb0 : Computable fun q : List Bool => q.getD 0 false :=
          (Primrec.list_getD false).to_comp.comp Computable.id (Computable.const 0)
        have hb1 : Computable fun q : List Bool => q.getD 1 false :=
          (Primrec.list_getD false).to_comp.comp Computable.id (Computable.const 1)
        have hlen1 : Computable fun q : List Bool => decide (1 ≤ q.length) :=
          Primrec.nat_le.decide.to_comp.comp (Computable.const 1) Computable.list_length
        have hlen2 : Computable fun q : List Bool => decide (2 ≤ q.length) :=
          Primrec.nat_le.decide.to_comp.comp (Computable.const 2) Computable.list_length
        have hmkSingle : Computable (SymmetricConeModel.single (α := α)) :=
          (primrec_equivSum_invFun.comp Primrec.sumInl).to_comp
        have hmkSlot : Computable fun c : List α => SymmetricConeModel.pair c (f c) .slot :=
          primrec_equivSum_invFun.to_comp.comp
            (Computable.sumInr.comp (Computable.id.pair (hf.pair (Computable.const SelMode.slot))))
        have hmkCens : Computable fun c : List α => SymmetricConeModel.pair c (f c) .census :=
          primrec_equivSum_invFun.to_comp.comp
            (Computable.sumInr.comp (Computable.id.pair (hf.pair (Computable.const SelMode.census))))
        have hsing : Partrec fun q : List Bool =>
            (V₀.run (q.drop 1)).map SymmetricConeModel.single :=
          (V₀.comp.comp (Primrec.list_drop.to_comp.comp (Computable.const 1) Computable.id)).map
            (hmkSingle.comp Computable.snd).to₂
        have hpslot : Partrec fun q : List Bool =>
            (V₀.run (q.drop 2)).map fun c => SymmetricConeModel.pair c (f c) .slot :=
          (V₀.comp.comp (Primrec.list_drop.to_comp.comp (Computable.const 2) Computable.id)).map
            (hmkSlot.comp Computable.snd).to₂
        have hpcens : Partrec fun q : List Bool =>
            (V₀.run (q.drop 2)).map fun c => SymmetricConeModel.pair c (f c) .census :=
          (V₀.comp.comp (Primrec.list_drop.to_comp.comp (Computable.const 2) Computable.id)).map
            (hmkCens.comp Computable.snd).to₂
        refine (partrec_cond hlen1
          (partrec_cond hb0
            (partrec_cond hlen2 (partrec_cond hb1 hpcens hpslot) Partrec.none)
            hsing)
          Partrec.none).of_eq fun q => ?_
        rcases q with _ | ⟨b₁, _ | ⟨b₂, r⟩⟩
        · rfl
        · cases b₁ <;> rfl
        · cases b₁ <;> cases b₂ <;> rfl }
  have hpw_single : ∀ c, progWeight V (.single c) = 2⁻¹ * progWeight V₀ c := by
    classical
    intro c
    unfold progWeight
    have hsplit : (∑' q : List Bool, if SymmetricConeModel.single c ∈ V.run q then
        (2⁻¹ : ℝ≥0∞) ^ q.length else 0) =
      ∑' r : List Bool, if SymmetricConeModel.single c ∈ V.run (false :: r) then
        (2⁻¹ : ℝ≥0∞) ^ (false :: r).length else 0 := by
      refine (Function.Injective.tsum_eq (List.cons_injective (a := false)) ?_).symm
      intro q hq
      rcases q with _ | ⟨b, _ | ⟨b', r⟩⟩
      · simp [V] at hq
      · cases b
        · exact ⟨[], rfl⟩
        · simp [V] at hq
      · cases b
        · exact ⟨b' :: r, rfl⟩
        · cases b' <;> simp [V] at hq
    rw [hsplit, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    have hiff : SymmetricConeModel.single c ∈ V.run (false :: r) ↔ c ∈ V₀.run r := by simp [V]
    by_cases hr : c ∈ V₀.run r
    · rw [ite_eq_left (hiff.2 hr), ite_eq_left hr, List.length_cons, pow_succ']
    · rw [ite_eq_right (mt hiff.1 hr), ite_eq_right hr, mul_zero]
  have hpw_pair : ∀ (mode : SelMode) (c0 c1 : List α),
      progWeight V (.pair c0 c1 mode) =
        if c1 = f c0 then 4⁻¹ * progWeight V₀ c0 else 0 := by
    classical
    intro mode c0 c1
    unfold progWeight
    set b2 : Bool := match mode with | .slot => false | .census => true
    have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 = 4⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
    by_cases heq : c1 = f c0
    · subst heq
      rw [ite_eq_left rfl]
      have hsplit : (∑' q : List Bool, if SymmetricConeModel.pair c0 (f c0) mode ∈ V.run q then
          (2⁻¹ : ℝ≥0∞) ^ q.length else 0) =
        ∑' r : List Bool, if SymmetricConeModel.pair c0 (f c0) mode ∈ V.run (true :: b2 :: r) then
          (2⁻¹ : ℝ≥0∞) ^ (true :: b2 :: r).length else 0 := by
        refine (Function.Injective.tsum_eq
          ((List.cons_injective (a := true)).comp (List.cons_injective (a := b2))) ?_).symm
        intro q hq
        rcases q with _ | ⟨b, _ | ⟨b', r⟩⟩
        · simp [V] at hq
        · cases b <;> simp [V] at hq
        · cases b
          · simp [V] at hq
          · cases mode <;> cases b' <;>
              first | exact ⟨r, rfl⟩ | (simp [V] at hq)
      rw [hsplit, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun r => ?_
      have hiff : SymmetricConeModel.pair c0 (f c0) mode ∈ V.run (true :: b2 :: r) ↔
          c0 ∈ V₀.run r := by
        cases mode <;> simp [V, b2]
      by_cases hr : c0 ∈ V₀.run r
      · rw [ite_eq_left (hiff.2 hr), ite_eq_left hr, List.length_cons, List.length_cons,
          show r.length + 1 + 1 = 2 + r.length by omega, pow_add, h4]
      · rw [ite_eq_right (mt hiff.1 hr), ite_eq_right hr, mul_zero]
    · rw [ite_eq_right heq]
      have h0 : ∀ q : List Bool, (if SymmetricConeModel.pair c0 c1 mode ∈ V.run q then
          (2⁻¹ : ℝ≥0∞) ^ q.length else 0) = 0 := by
        intro q
        refine ite_eq_right ?_
        rcases q with _ | ⟨b, _ | ⟨b', r⟩⟩
        · simp [V]
        · cases b <;> simp [V]
        · cases b
          · simp [V]
          · cases b' <;> simp [V, Ne.symm heq]
      simp_rw [h0]
      exact tsum_zero
  refine ⟨V, 2 / (9 * (2 : ℝ) ^ 3 + 12), 1 / (6 + 8 * (2 : ℝ) ^ 0), by positivity, by positivity,
    fun coneA hne => ?_⟩
  have hslot_eq_cens : pairSlotWeight V coneA = pairCensusWeight V coneA := by
    unfold pairSlotWeight pairCensusWeight
    let flipMode : SymmetricConeModel α ≃ SymmetricConeModel α :=
      { toFun := fun m => match m with
          | .single c => .single c
          | .pair c0 c1 .slot => .pair c0 c1 .census
          | .pair c0 c1 .census => .pair c0 c1 .slot
        invFun := fun m => match m with
          | .single c => .single c
          | .pair c0 c1 .slot => .pair c0 c1 .census
          | .pair c0 c1 .census => .pair c0 c1 .slot
        left_inv := fun m => by cases m with | single _ => rfl | pair _ _ mode => cases mode <;> rfl
        right_inv := fun m => by cases m with | single _ => rfl | pair _ _ mode => cases mode <;> rfl }
    rw [← flipMode.tsum_eq]
    refine tsum_congr fun m => ?_
    cases m with
    | single _ => rfl
    | pair c0 c1 mode =>
      cases mode <;>
      · dsimp only [flipMode]
        simp [hpw_pair]
  have hsing_le : singleWeight V coneA ≤ 2 * pairCensusWeight V coneA := by
    have hinj1 : Function.Injective (SymmetricConeModel.single (α := α)) :=
      fun _ _ h => SymmetricConeModel.single.inj h
    have hinj2 : Function.Injective fun c : List α =>
        SymmetricConeModel.pair c (f c) .census :=
      fun _ _ h => (SymmetricConeModel.pair.inj h).1
    have h1 : singleWeight V coneA =
        ∑' c : List α, if coneA <+: c then 2⁻¹ * progWeight V₀ c else 0 := by
      unfold singleWeight
      rw [← hinj1.tsum_eq]
      · exact tsum_congr fun c => by dsimp only; rw [hpw_single]
      · intro m hm
        cases m with
        | single c => exact ⟨c, rfl⟩
        | pair _ _ _ => simp at hm
    have h2 : 2 * pairCensusWeight V coneA =
        ∑' c : List α, (2 : ℝ≥0∞) * (4⁻¹ * progWeight V₀ c *
          ((if coneA <+: c then 1 else 0) + (if coneA <+: f c then 1 else 0))) := by
      unfold pairCensusWeight
      rw [← ENNReal.tsum_mul_left, ← hinj2.tsum_eq]
      · refine tsum_congr fun c => ?_
        dsimp only
        rw [hpw_pair, ite_eq_left rfl]
      · intro m hm
        cases m with
        | single _ => simp at hm
        | pair c0 c1 mode =>
          cases mode
          · simp at hm
          · by_cases heq : c1 = f c0
            · exact ⟨c0, heq ▸ rfl⟩
            · simp [hpw_pair, heq] at hm
    rw [h1, h2]
    have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    refine tsum_le_tsum fun c => ?_
    by_cases hc : coneA <+: c
    · have hle_one : (1 : ℝ≥0∞) ≤
          (if coneA <+: c then 1 else 0) + (if coneA <+: f c then 1 else 0) := by
        rw [ite_eq_left hc]
        exact le_self_add
      calc (if coneA <+: c then 2⁻¹ * progWeight V₀ c else 0)
          = (2 * 4⁻¹) * progWeight V₀ c * 1 := by rw [ite_eq_left hc, h24, mul_one]
        _ ≤ (2 * 4⁻¹) * progWeight V₀ c *
              ((if coneA <+: c then 1 else 0) + (if coneA <+: f c then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hle_one zero_le
        _ = 2 * (4⁻¹ * progWeight V₀ c *
              ((if coneA <+: c then 1 else 0) + (if coneA <+: f c then 1 else 0))) := by ring
    · simp [hc]
  have ha0 : 2 * singleWeight V coneA + pairSlotWeight V coneA ≠ 0 := by
    intro h0
    have hs0 : singleWeight V coneA = 0 :=
      (mul_eq_zero.1 (add_eq_zero.1 h0).1).resolve_left two_ne_zero
    have hle : progWeight V (.single coneA) ≤ singleWeight V coneA := by
      unfold singleWeight
      refine le_trans (le_of_eq ?_)
        (CompleteLattice.summable.le_tsum (.single coneA) fun _ _ => zero_le)
      simp
    rw [hs0, nonpos_iff_eq_zero, hpw_single, mul_eq_zero] at hle
    have hpw0 := hle.resolve_left (by simp)
    have hkp := (twoPowNeg_KP_le_progWeight V₀ coneA).trans_eq hpw0
    exact (hV₀.KP_lt_top coneA).ne (twoPowNeg_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hkp))
  refine cloned_regime_cred_bounds V hne (κ₁ := 3) (κ₂ := 0) ha0 ?_ ?_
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
      match s with
      | .inl c => (c, c)
      | .inr p => (p.1, p.2.1) :=
    (Primrec.sumCasesOn Primrec.id
      (Primrec.pair Primrec.snd Primrec.snd).to₂
      (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun s => by
      rcases s with _ | _ <;> rfl
  exact (hsum.comp primrec_equivSum_toFun).to_comp.of_eq fun m => by cases m <;> rfl

/-- **Coding + Symmetry of Information Bound on Pair-Census Sum-Weight
(`pairCensusWeight_le_of_cond_complexity`)**.
Let `V₀` be an optimal prefix machine on `List α` and `W` an optimal conditional prefix machine.
There is a universal constant `C_code : ℕ` (depending ONLY on `V₀`, `W`, and `V`, independent of
`coneA`, `coneB`, and `Δ`) such that whenever `V`'s pair-census models matching `hA` generate the
unordered causal-cone pair `{coneA, coneB}` (`hA <+: coneA`, `¬ hA <+: coneB`) and `coneB` has
conditional prefix complexity `Δ ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB`, the **total sum over
all programs** in `pairCensusWeight V hA` satisfies:
`pairCensusWeight V hA ≤ 2 ^ C_code * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ`. -/
theorem pairCensusWeight_le_of_cond_complexity {V₀ : PrefixMachine (List α)} (hV₀ : V₀.Optimal)
    {W : CondPrefixMachine (List α × ℕ) (List α)} (hW : W.Optimal)
    (V : PrefixMachine (SymmetricConeModel α)) :
    ∃ C_code : ℕ, ∀ (hA coneA coneB : List α) (Δ : ℕ),
      hA <+: coneA → ¬ hA <+: coneB →
      (∀ c0 c1, progWeight V (.pair c0 c1 .census) ≠ 0 →
        (hA <+: c0 ∨ hA <+: c1) → (c0 = coneA ∧ c1 = coneB) ∨ (c0 = coneB ∧ c1 = coneA)) →
      (Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB →
      pairCensusWeight V hA ≤ 2 ^ C_code * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ := by
  obtain ⟨P, hP⟩ := PrefixMachine.exists_optimal (List α × List α)
  let Vpair : PrefixMachine (List α × List α) := V.map modelToPair computable_modelToPair
  obtain ⟨c₁, hc₁⟩ := hP.tsum_programs_le Vpair
  have hswap_comp : Computable (Prod.swap : List α × List α → List α × List α) :=
    Computable.snd.pair Computable.fst
  obtain ⟨c_sw, hc_sw⟩ := hP (P.map Prod.swap hswap_comp)
  obtain ⟨c₂, hc₂⟩ := hV₀.add_K_le_KP hW P
  refine ⟨c₁ + c_sw + c₂ + 1, fun hA coneA coneB Δ hhA hnotB hsupp hΔ => ?_⟩
  have hpw_le_P : ∀ c0 c1, progWeight V (.pair c0 c1 .census) ≤
      2 ^ c₁ * twoPowNeg (P.KP (c0, c1)) := by
    classical
    intro c0 c1
    refine (tsum_le_tsum fun q => ?_).trans (hc₁ (c0, c1))
    by_cases hq : SymmetricConeModel.pair c0 c1 .census ∈ V.run q
    · have hm : (c0, c1) ∈ Vpair.run q :=
        (Part.mem_map_iff _).2 ⟨.pair c0 c1 .census, hq, rfl⟩
      rw [ite_eq_left hq, ite_eq_left hm]
    · rw [ite_eq_right hq]
      exact zero_le
  have hKP_swap : P.KP (coneA, coneB) ≤ P.KP (coneB, coneA) + c_sw := by
    refine (hc_sw (coneA, coneB)).trans (add_le_add_left ?_ _)
    by_cases hK : P.KP (coneB, coneA) = ⊤
    · rw [hK]; exact le_top
    · obtain ⟨q, hq, hql⟩ := P.exists_eq_KP hK
      rw [← hql]
      exact PrefixMachine.KP_le _ ((Part.mem_map_iff _).2 ⟨(coneB, coneA), hq, rfl⟩)
  -- Bound `pairCensusWeight V hA` by the sum of the two unordered orientations `(coneA, coneB)` and `(coneB, coneA)`.
  have hneAB : coneA ≠ coneB := fun heq => hnotB (heq ▸ hhA)
  let S : Finset (SymmetricConeModel α) :=
    {.pair coneA coneB .census, .pair coneB coneA .census}
  have htsum_eq : pairCensusWeight V hA = ∑ m ∈ S, match m with
      | .single _ => 0
      | .pair _ _ .slot => 0
      | .pair c0 c1 .census =>
          progWeight V m * ((if hA <+: c0 then 1 else 0) + (if hA <+: c1 then 1 else 0)) := by
    unfold pairCensusWeight
    refine tsum_eq_sum fun m hm => ?_
    cases m with
    | single _ => rfl
    | pair c0 c1 mode =>
      cases mode
      · rfl
      · by_cases hw : progWeight V (.pair c0 c1 .census) = 0
        · simp [hw]
        · by_cases hor : hA <+: c0 ∨ hA <+: c1
          · rcases hsupp c0 c1 hw hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (Finset.mem_insert_self _ _) hm
            · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hm
          · push Not at hor
            simp [hor.1, hor.2]
  have hdisjS : SymmetricConeModel.pair coneA coneB .census ≠ .pair coneB coneA .census :=
    fun h => hneAB (SymmetricConeModel.pair.inj h).1
  have hfin_bound : pairCensusWeight V hA ≤
      progWeight V (.pair coneA coneB .census) + progWeight V (.pair coneB coneA .census) := by
    rw [htsum_eq, Finset.sum_pair hdisjS]
    simp [hhA, hnotB]
  have hP_le : twoPowNeg (P.KP (coneA, coneB)) ≤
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
  have hswap_w : twoPowNeg (P.KP (coneB, coneA)) ≤
      2 ^ c_sw * twoPowNeg (P.KP (coneA, coneB)) :=
    twoPowNeg_le_of_le_add hKP_swap
  calc pairCensusWeight V hA
      ≤ progWeight V (.pair coneA coneB .census) + progWeight V (.pair coneB coneA .census) :=
        hfin_bound
    _ ≤ 2 ^ c₁ * twoPowNeg (P.KP (coneA, coneB)) +
          2 ^ c₁ * twoPowNeg (P.KP (coneB, coneA)) :=
        add_le_add (hpw_le_P coneA coneB) (hpw_le_P coneB coneA)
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

/-- **Regime 2: Untold Sailor's Child Exponential Convergence to `1/3` (`sailor_cred_sub_third_le`)**.
Under the hypotheses of `pairCensusWeight_le_of_cond_complexity`, if `V` also contains optimal local
single-cone descriptions for `coneA` (`2⁻¹ ^ c₀ * twoPowNeg (V₀.KP coneA) ≤ singleWeight V hA`),
then `2^{-KP(coneA)}` cancels and `(credHeads V hA).toReal` converges exponentially to `1/3`
as `Δ → ∞`:
`0 ≤ (credHeads V hA).toReal - 1 / 3 ≤ ((2 : ℝ) ^ (C_code + c₀) / 9) * (2⁻¹ : ℝ) ^ Δ`. -/
theorem sailor_cred_sub_third_le {V₀ : PrefixMachine (List α)} (hV₀ : V₀.Optimal)
    (V : PrefixMachine (SymmetricConeModel α)) {hA coneA : List α} (hhA : hA ≠ [])
    {c₀ C_code Δ : ℕ}
    (hloc : 2⁻¹ ^ c₀ * twoPowNeg (V₀.KP coneA) ≤ singleWeight V hA)
    (hcens : pairCensusWeight V hA ≤ 2 ^ C_code * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ) :
    0 ≤ (credHeads V hA).toReal - 1 / 3 ∧
      (credHeads V hA).toReal - 1 / 3 ≤
        ((2 : ℝ) ^ (C_code + c₀) / 9) * (2⁻¹ : ℝ) ^ Δ := by
  rw [toReal_credHeads_eq V hhA]
  set A := 2 * singleWeight V hA + pairSlotWeight V hA
  set C := pairCensusWeight V hA
  have hAtop : A ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (singleWeight_le_one V hA)),
      ne_top_of_le_ne_top (by simp) (pairSlotWeight_le_two V hA)⟩
  have hCtop : C ≠ ⊤ := ne_top_of_le_ne_top (by simp) (pairCensusWeight_le_two V hA)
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

/-- **Existence of High-Complexity Sibling Cones (`exists_high_complexity_sibling_cone`)**:
for any optimal conditional prefix machine `W`, any `coneA : List Bool`, any nonempty prefix
`hA <+: coneA`, and any complexity threshold `Δ : ℕ`, there exists a concrete sibling cone
`coneB : List Bool` with `¬ hA <+: coneB` and `(Δ : ℕ∞) ≤ W.K (coneA, k) coneB`. -/
theorem exists_high_complexity_sibling_cone
    (W : CondPrefixMachine (List Bool × ℕ) (List Bool)) (hA coneA : List Bool) (hhA : hA ≠ [])
    (k Δ : ℕ) :
    ∃ coneB : List Bool, ¬ hA <+: coneB ∧ (Δ : ℕ∞) ≤ W.K (coneA, k) coneB := by
  cases hA with
  | nil => exact absurd rfl hhA
  | cons b₀ rest =>
    let fam : ℕ → List Bool := fun n => (!b₀) :: List.replicate n true
    have hinj : Function.Injective fam := by
      intro m n h
      have h' := congrArg List.length (List.cons.inj h).2
      simpa using h'
    have hdisj : ∀ n, ¬ (b₀ :: rest) <+: fam n := by
      intro n hp
      have := (List.cons_prefix_cons.1 hp).1
      cases b₀ <;> simp at this
    by_contra hall
    push Not at hall
    have hge : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ ≤ twoPowNeg ((W.fix (coneA, k)).KP (fam n)) := by
      intro n
      have hlt : (W.fix (coneA, k)).KP (fam n) < (Δ : ℕ∞) := hall (fam n) (hdisj n)
      have hle : (W.fix (coneA, k)).KP (fam n) ≤ (Δ : ℕ∞) := hlt.le
      simpa using twoPowNeg_antitone hle
    have htop : (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    have hsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ ≤ 1 := by
      calc ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ
          ≤ ∑' n : ℕ, twoPowNeg ((W.fix (coneA, k)).KP (fam n)) := tsum_le_tsum hge
        _ ≤ ∑' y : List Bool, twoPowNeg ((W.fix (coneA, k)).KP y) :=
            tsum_comp_le_tsum_of_injective hinj (fun y => twoPowNeg ((W.fix (coneA, k)).KP y))
        _ ≤ 1 := (W.fix (coneA, k)).tsum_twoPowNeg_KP_le_one
    rw [← htop] at hsum
    exact ENNReal.one_ne_top (top_le_iff.1 hsum)

/-- Symmetric target-pair predicate testing whether `(p.1, p.2)` is an unordered orientation of
`{coneA, coneB}`. -/
def isSymmetricTargetPair (coneA coneB : List α) (p : List α × List α) : Bool :=
  decide ((p.1 = coneA ∧ p.2 = coneB) ∨ (p.1 = coneB ∧ p.2 = coneA))

/-- **Symmetric Sailor Pair Machine (`sailorPairMachine`)**:
combines a single-cone prefix machine `V₀ : PrefixMachine (List α)` (`false :: r ↦ .single c`) with
a pair prefix machine `P : PrefixMachine (List α × List α)` (`true :: mbit :: r ↦ .pair c0 c1 mode`
restricted symmetrically to `{ (coneA, coneB), (coneB, coneA) }`). -/
def sailorPairMachine (V₀ : PrefixMachine (List α)) (P : PrefixMachine (List α × List α))
    (coneA coneB : List α) : PrefixMachine (SymmetricConeModel α) where
  run q := match q with
    | false :: r => (V₀.run r).map SymmetricConeModel.single
    | true :: mbit :: r =>
        (P.run r).bind fun p =>
          bif isSymmetricTargetPair coneA coneB p then
            Part.some (.pair p.1 p.2 (SelMode.equivBool.symm mbit))
          else Part.none
    | _ => Part.none
  prefixFree := by
    intro q₁ h₁ q₂ h₂ hpre
    rcases q₁ with _ | ⟨b₁, r₁⟩
    · simp at h₁
    · rcases q₂ with _ | ⟨b₂, r₂⟩
      · simp at h₂
      · obtain ⟨rfl, hpre₁⟩ := List.cons_prefix_cons.1 hpre
        cases b₁
        · simp only [mem_ofPred_eq, Part.dom_iff_mem, Part.mem_map_iff] at h₁ h₂
          obtain ⟨_, c₁, hc₁, _⟩ := h₁
          obtain ⟨_, c₂, hc₂, _⟩ := h₂
          rw [V₀.prefixFree _ (Part.dom_iff_mem.2 ⟨c₁, hc₁⟩) _
            (Part.dom_iff_mem.2 ⟨c₂, hc₂⟩) hpre₁]
        · rcases r₁ with _ | ⟨m₁, s₁⟩
          · simp at h₁
          · rcases r₂ with _ | ⟨m₂, s₂⟩
            · simp at h₂
            · obtain ⟨rfl, hpre₂⟩ := List.cons_prefix_cons.1 hpre₁
              simp only [mem_ofPred_eq, Part.bind_dom] at h₁ h₂
              rw [P.prefixFree _ h₁.1 _ h₂.1 hpre₂]
  comp := by
    have hb0 : Computable fun q : List Bool => q.getD 0 false :=
      (Primrec.list_getD false).to_comp.comp Computable.id (Computable.const 0)
    have hb1 : Computable fun q : List Bool => q.getD 1 false :=
      (Primrec.list_getD false).to_comp.comp Computable.id (Computable.const 1)
    have hlen1 : Computable fun q : List Bool => decide (1 ≤ q.length) :=
      Primrec.nat_le.decide.to_comp.comp (Computable.const 1) Computable.list_length
    have hlen2 : Computable fun q : List Bool => decide (2 ≤ q.length) :=
      Primrec.nat_le.decide.to_comp.comp (Computable.const 2) Computable.list_length
    have hmkSingle : Computable (SymmetricConeModel.single (α := α)) :=
      (primrec_equivSum_invFun.comp Primrec.sumInl).to_comp
    have hsing : Partrec fun q : List Bool =>
        (V₀.run (q.drop 1)).map SymmetricConeModel.single :=
      (V₀.comp.comp (Primrec.list_drop.to_comp.comp (Computable.const 1) Computable.id)).map
        (hmkSingle.comp Computable.snd).to₂
    have htarg : Computable (isSymmetricTargetPair coneA coneB) := by
      have heqAB : Computable fun p : List α × List α =>
          decide (p.1 = coneA ∧ p.2 = coneB) :=
        Primrec.and.to_comp.comp
          (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const coneA))
          (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const coneB))
      have heqBA : Computable fun p : List α × List α =>
          decide (p.1 = coneB ∧ p.2 = coneA) :=
        Primrec.and.to_comp.comp
          (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const coneB))
          (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const coneA))
      exact (Primrec.or.to_comp.comp heqAB heqBA).of_eq fun ⟨x, y⟩ => by
        by_cases hxA : x = coneA <;> by_cases hyB : y = coneB <;>
          by_cases hxB : x = coneB <;> by_cases hyA : y = coneA <;>
          simp [isSymmetricTargetPair, hxA, hyB, hxB, hyA]
    have hmodeSymm : Computable SelMode.equivBool.symm :=
      (Primrec.dom_finite SelMode.equivBool.symm).to_comp
    have hmkPair : Computable fun qp : List Bool × (List α × List α) =>
        SymmetricConeModel.pair qp.2.1 qp.2.2 (SelMode.equivBool.symm (qp.1.getD 1 false)) :=
      primrec_equivSum_invFun.to_comp.comp
        (Computable.sumInr.comp
          (Computable.pair (Computable.fst.comp Computable.snd)
            (Computable.pair (Computable.snd.comp Computable.snd)
              (hmodeSymm.comp (hb1.comp Computable.fst)))))
    have hpairBranch : Partrec fun q : List Bool =>
        (P.run (q.drop 2)).bind fun p =>
          bif isSymmetricTargetPair coneA coneB p then
            Part.some (SymmetricConeModel.pair p.1 p.2 (SelMode.equivBool.symm (q.getD 1 false)))
          else Part.none :=
      (P.comp.comp (Primrec.list_drop.to_comp.comp (Computable.const 2) Computable.id)).bind
        (partrec_cond (htarg.comp Computable.snd)
          hmkPair.partrec Partrec.none).to₂
    refine (partrec_cond hlen1
      (partrec_cond hb0 (partrec_cond hlen2 hpairBranch Partrec.none) hsing)
      Partrec.none).of_eq fun q => ?_
    rcases q with _ | ⟨b₁, _ | ⟨m₁, r⟩⟩
    · rfl
    · cases b₁ <;> rfl
    · cases b₁ <;> rfl

theorem singleWeight_sailorPairMachine_ge
    (V₀ : PrefixMachine (List α)) (P : PrefixMachine (List α × List α))
    (coneA coneB : List α) :
    2⁻¹ ^ 1 * twoPowNeg (V₀.KP coneA) ≤
      singleWeight (sailorPairMachine V₀ P coneA coneB) coneA := by
  classical
  set V_sailor := sailorPairMachine V₀ P coneA coneB
  have hle1 : progWeight V_sailor (.single coneA) ≤ singleWeight V_sailor coneA := by
    unfold singleWeight
    refine le_trans (le_of_eq ?_)
      (CompleteLattice.summable.le_tsum (.single coneA) fun _ _ => zero_le)
    simp
  refine le_trans ?_ hle1
  by_cases hK : V₀.KP coneA = ⊤
  · simp [hK]
  · obtain ⟨r, hr, hrl⟩ := V₀.exists_eq_KP hK
    have hmem : SymmetricConeModel.single coneA ∈ V_sailor.run (false :: r) := by
      change SymmetricConeModel.single coneA ∈ (V₀.run r).map SymmetricConeModel.single
      exact Part.mem_map _ hr
    have hle2 := CompleteLattice.summable.le_tsum (f := fun q : List Bool =>
      if SymmetricConeModel.single coneA ∈ V_sailor.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0)
      (false :: r) (fun _ _ => zero_le)
    rw [ite_eq_left hmem, List.length_cons, pow_succ'] at hle2
    rw [pow_one, ← hrl, twoPowNeg_coe]
    exact hle2

private theorem progWeight_sailorPairMachine_pair_census_le
    (V₀ : PrefixMachine (List α)) (P : PrefixMachine (List α × List α))
    (coneA coneB c0 c1 : List α) :
    progWeight (sailorPairMachine V₀ P coneA coneB) (.pair c0 c1 .census) ≤
      if (c0 = coneA ∧ c1 = coneB) ∨ (c0 = coneB ∧ c1 = coneA) then
        4⁻¹ * progWeight P (c0, c1)
      else 0 := by
  classical
  set V_sailor := sailorPairMachine V₀ P coneA coneB
  unfold progWeight
  by_cases ht : (c0 = coneA ∧ c1 = coneB) ∨ (c0 = coneB ∧ c1 = coneA)
  · rw [ite_eq_left ht]
    have h4 : (2⁻¹ : ℝ≥0∞) ^ 2 = 4⁻¹ := by rw [← ENNReal.inv_pow]; norm_num
    have hsplit : (∑' q : List Bool,
        if SymmetricConeModel.pair c0 c1 .census ∈ V_sailor.run q then
          (2⁻¹ : ℝ≥0∞) ^ q.length else 0) =
      ∑' r : List Bool,
        if SymmetricConeModel.pair c0 c1 .census ∈ V_sailor.run (true :: true :: r) then
          (2⁻¹ : ℝ≥0∞) ^ (true :: true :: r).length else 0 := by
      refine (Function.Injective.tsum_eq
        ((List.cons_injective (a := true)).comp (List.cons_injective (a := true))) ?_).symm
      intro q hq
      have hmemq : SymmetricConeModel.pair c0 c1 .census ∈ V_sailor.run q := by
        by_contra hnm
        exact hq (ite_eq_right hnm)
      rcases q with _ | ⟨b, _ | ⟨mbit, r⟩⟩
      · change _ ∈ (Part.none : Part _) at hmemq; simp at hmemq
      · cases b
        · change _ ∈ (V₀.run []).map SymmetricConeModel.single at hmemq
          simp at hmemq
        · change _ ∈ (Part.none : Part _) at hmemq; simp at hmemq
      · cases b
        · change _ ∈ (V₀.run (mbit :: r)).map SymmetricConeModel.single at hmemq
          simp at hmemq
        · cases mbit
          · change _ ∈ (P.run r).bind _ at hmemq
            rw [Part.mem_bind_iff] at hmemq
            obtain ⟨p, -, hp⟩ := hmemq
            cases htp : isSymmetricTargetPair coneA coneB p <;> simp [htp, SelMode.equivBool] at hp
          · exact ⟨r, rfl⟩
    rw [hsplit, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    by_cases hr : (c0, c1) ∈ P.run r
    · have htp : isSymmetricTargetPair coneA coneB (c0, c1) = true := decide_eq_true ht
      have hm : SymmetricConeModel.pair c0 c1 .census ∈ V_sailor.run (true :: true :: r) := by
        change _ ∈ (P.run r).bind _
        rw [Part.mem_bind_iff]
        exact ⟨(c0, c1), hr, by simp [htp, SelMode.equivBool]⟩
      rw [ite_eq_left hm, ite_eq_left hr, List.length_cons, List.length_cons,
        show r.length + 1 + 1 = 2 + r.length by omega, pow_add, h4]
    · have hnm : SymmetricConeModel.pair c0 c1 .census ∉ V_sailor.run (true :: true :: r) := by
        change ¬ (_ ∈ (P.run r).bind _)
        rw [Part.mem_bind_iff]
        rintro ⟨p, hp, hcase⟩
        cases htp : isSymmetricTargetPair coneA coneB p
        · simp [htp] at hcase
        · simp only [htp, Bool.cond_true, Part.mem_some_iff, SelMode.equivBool,
            Equiv.coe_fn_symm_mk, SymmetricConeModel.pair.injEq] at hcase
          exact hr (by rwa [hcase.1, hcase.2.1])
      rw [ite_eq_right hnm, ite_eq_right hr, mul_zero]
  · rw [ite_eq_right ht]
    have h0 : ∀ q : List Bool,
        (if SymmetricConeModel.pair c0 c1 .census ∈ V_sailor.run q then
          (2⁻¹ : ℝ≥0∞) ^ q.length else 0) = 0 := by
      intro q
      refine ite_eq_right ?_
      rcases q with _ | ⟨b, _ | ⟨mbit, r⟩⟩
      · change ¬ (_ ∈ (Part.none : Part _)); simp
      · cases b
        · change ¬ (_ ∈ (V₀.run []).map SymmetricConeModel.single); simp
        · change ¬ (_ ∈ (Part.none : Part _)); simp
      · cases b
        · change ¬ (_ ∈ (V₀.run (mbit :: r)).map SymmetricConeModel.single); simp
        · change ¬ (_ ∈ (P.run r).bind _)
          rw [Part.mem_bind_iff]
          rintro ⟨p, -, hcase⟩
          cases htp : isSymmetricTargetPair coneA coneB p
          · simp [htp] at hcase
          · simp only [htp, Bool.cond_true, Part.mem_some_iff,
              SymmetricConeModel.pair.injEq] at hcase
            simp only [isSymmetricTargetPair, decide_eq_true_eq] at htp
            exact ht (by rwa [hcase.1, hcase.2.1])
    simp_rw [h0]
    exact le_of_eq tsum_zero

/-- **Quantitative Thirder Bound for `sailorPairMachine` (`credHeads_sailorPairMachine_sub_third_le`)**:
for any optimal machines `V₀ : PrefixMachine (List α)`, `P : PrefixMachine (List α × List α)`, and
`W : CondPrefixMachine (List α × ℕ) (List α)`, there exists a machine constant `C : ℕ` such that for
all nonempty `coneA` and `coneB` with `¬ coneA <+: coneB` and
`(Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB`:
`0 ≤ (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ≤ (2 ^ C / 9) * 2⁻¹ ^ Δ`. -/
theorem credHeads_sailorPairMachine_sub_third_le
    {V₀ : PrefixMachine (List α)} {P : PrefixMachine (List α × List α)}
    {W : CondPrefixMachine (List α × ℕ) (List α)}
    (hV₀ : V₀.Optimal) (hP : P.Optimal) (hW : W.Optimal) :
    ∃ C : ℕ, ∀ (coneA coneB : List α) (Δ : ℕ),
      coneA ≠ [] → ¬ coneA <+: coneB →
      (Δ : ℕ∞) ≤ W.K (coneA, (V₀.KP coneA).toNat) coneB →
      0 ≤ (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ∧
      (credHeads (sailorPairMachine V₀ P coneA coneB) coneA).toReal - 1 / 3 ≤
        ((2 : ℝ) ^ C / 9) * (2⁻¹ : ℝ) ^ Δ := by
  obtain ⟨c_tsum, hc_tsum⟩ := hP.tsum_programs_le P
  have hswap_comp : Computable (Prod.swap : List α × List α → List α × List α) :=
    Computable.snd.pair Computable.fst
  obtain ⟨c_sw, hc_sw⟩ := hP (P.map Prod.swap hswap_comp)
  obtain ⟨c_soi, hc_soi⟩ := hV₀.add_K_le_KP hW P
  refine ⟨c_tsum + c_sw + c_soi + 2, fun coneA coneB Δ hne hnotB hΔK => ?_⟩
  set V_sailor := sailorPairMachine V₀ P coneA coneB
  have hsing_ge := singleWeight_sailorPairMachine_ge V₀ P coneA coneB
  have hcens_le : pairCensusWeight V_sailor coneA ≤
      2 ^ (c_tsum + c_sw + c_soi + 1) * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ := by
    have hneAB : coneA ≠ coneB := fun heq => hnotB (heq ▸ List.prefix_rfl)
    let S : Finset (SymmetricConeModel α) :=
      {.pair coneA coneB .census, .pair coneB coneA .census}
    let g : SymmetricConeModel α → ℝ≥0∞ := fun m => match m with
      | .single _ => 0
      | .pair _ _ .slot => 0
      | .pair c0 c1 .census =>
          progWeight V_sailor m * ((if coneA <+: c0 then 1 else 0) +
            (if coneA <+: c1 then 1 else 0))
    have htsum_eq : pairCensusWeight V_sailor coneA = ∑ m ∈ S, g m := by
      have hg_eq : pairCensusWeight V_sailor coneA = ∑' m, g m := by
        unfold pairCensusWeight
        refine tsum_congr fun m => ?_
        cases m with
        | single _ => rfl
        | pair c0 c1 mode => cases mode <;> simp [g]
      rw [hg_eq]
      refine tsum_eq_sum fun m hm => ?_
      dsimp only [g]
      cases m with
      | single _ => rfl
      | pair c0 c1 mode =>
        cases mode
        · rfl
        · by_cases ht : (c0 = coneA ∧ c1 = coneB) ∨ (c0 = coneB ∧ c1 = coneA)
          · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (Finset.mem_insert_self _ _) hm
            · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hm
          · have h0 : progWeight V_sailor (.pair c0 c1 .census) = 0 :=
              nonpos_iff_eq_zero.1
                ((progWeight_sailorPairMachine_pair_census_le V₀ P coneA coneB c0 c1).trans_eq
                  (ite_eq_right ht))
            simp [h0]
    have hdisjS : SymmetricConeModel.pair coneA coneB .census ≠ .pair coneB coneA .census :=
      fun h => hneAB (SymmetricConeModel.pair.inj h).1
    rw [htsum_eq, Finset.sum_pair hdisjS]
    simp only [g, List.prefix_rfl, ↓reduceIte, hnotB, add_zero, zero_add, mul_one]
    have hAB : progWeight V_sailor (.pair coneA coneB .census) ≤
        2 ^ c_tsum * twoPowNeg (P.KP (coneA, coneB)) := by
      calc progWeight V_sailor (.pair coneA coneB .census)
          ≤ 4⁻¹ * progWeight P (coneA, coneB) := by
            simpa using progWeight_sailorPairMachine_pair_census_le V₀ P coneA coneB coneA coneB
        _ ≤ 1 * progWeight P (coneA, coneB) := by gcongr; norm_num
        _ ≤ 2 ^ c_tsum * twoPowNeg (P.KP (coneA, coneB)) := by
            rw [one_mul]; exact hc_tsum (coneA, coneB)
    have hKP_swap : P.KP (coneA, coneB) ≤ P.KP (coneB, coneA) + c_sw := by
      refine (hc_sw (coneA, coneB)).trans (add_le_add_left ?_ _)
      by_cases hK : P.KP (coneB, coneA) = ⊤
      · rw [hK]; exact le_top
      · obtain ⟨q, hq, hql⟩ := P.exists_eq_KP hK
        rw [← hql]
        exact PrefixMachine.KP_le _ ((Part.mem_map_iff _).2 ⟨(coneB, coneA), hq, rfl⟩)
    have hBA : progWeight V_sailor (.pair coneB coneA .census) ≤
        2 ^ (c_tsum + c_sw) * twoPowNeg (P.KP (coneA, coneB)) := by
      calc progWeight V_sailor (.pair coneB coneA .census)
          ≤ 4⁻¹ * progWeight P (coneB, coneA) := by
            simpa using progWeight_sailorPairMachine_pair_census_le V₀ P coneA coneB coneB coneA
        _ ≤ 1 * progWeight P (coneB, coneA) := by gcongr; norm_num
        _ ≤ 2 ^ c_tsum * twoPowNeg (P.KP (coneB, coneA)) := by
            rw [one_mul]; exact hc_tsum (coneB, coneA)
        _ ≤ 2 ^ c_tsum * (2 ^ c_sw * twoPowNeg (P.KP (coneA, coneB))) :=
            mul_le_mul_right (twoPowNeg_le_of_le_add hKP_swap) _
        _ = 2 ^ (c_tsum + c_sw) * twoPowNeg (P.KP (coneA, coneB)) := by rw [pow_add]; ring
    have hP_le : twoPowNeg (P.KP (coneA, coneB)) ≤
        2 ^ c_soi * (twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ) := by
      have hk : V₀.KP coneA = ((V₀.KP coneA).toNat : ℕ∞) :=
        (ENat.natCast_toNat (hV₀.KP_lt_top coneA).ne).symm
      have hsoi := hc_soi coneA coneB (V₀.KP coneA).toNat hk
      have hchain : V₀.KP coneA + (Δ : ℕ∞) ≤ P.KP (coneA, coneB) + c_soi := by
        calc V₀.KP coneA + (Δ : ℕ∞)
            ≤ ((V₀.KP coneA).toNat : ℕ∞) + W.K (coneA, (V₀.KP coneA).toNat) coneB := by
              rw [← hk]; exact add_le_add_right hΔK _
          _ ≤ P.KP (coneA, coneB) + c_soi := hsoi
      have hw := twoPowNeg_le_of_le_add hchain
      rwa [twoPowNeg_add, twoPowNeg_coe] at hw
    calc progWeight V_sailor (.pair coneA coneB .census) +
          progWeight V_sailor (.pair coneB coneA .census)
        ≤ 2 ^ (c_tsum + c_sw) * twoPowNeg (P.KP (coneA, coneB)) +
            2 ^ (c_tsum + c_sw) * twoPowNeg (P.KP (coneA, coneB)) := by
          refine add_le_add ?_ hBA
          refine hAB.trans (mul_le_mul_left ?_ _)
          exact pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
      _ = 2 ^ (c_tsum + c_sw + 1) * twoPowNeg (P.KP (coneA, coneB)) := by
          rw [pow_add, pow_add, pow_one]; ring
      _ ≤ 2 ^ (c_tsum + c_sw + 1) * (2 ^ c_soi * (twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ)) :=
          mul_le_mul_right hP_le _
      _ = 2 ^ (c_tsum + c_sw + c_soi + 1) * twoPowNeg (V₀.KP coneA) * 2⁻¹ ^ Δ := by
          rw [pow_add, pow_add, pow_add, pow_one]; ring
  exact sailor_cred_sub_third_le hV₀ V_sailor hne (c₀ := 1)
    (C_code := c_tsum + c_sw + c_soi + 1) (Δ := Δ) hsing_ge hcens_le

/-- Flip the first bit of a binary observation cone (modeling incubator room plaque relabeling). -/
def flipFirstBit (c : List Bool) : List Bool :=
  (!c.headD false) :: c.tail

/-- **Strict Generative Separation: Untold Sailor's Child vs. Incubator Sleeping Beauty
(`sailor_strictly_lt_cloned_beauty`)**.
On the binary alphabet, for any nonempty `coneA : List Bool`, let `V_beauty` be the Incubator
Sleeping Beauty generative machine (using `flipFirstBit`, flipping the initial room plaque) with
lower margin `1/3 + δ₁ ≤ (credHeads V_beauty coneA).toReal` (`δ₁ > 0`). Then there exist a sibling
Boston cone `coneB` (`¬ coneA <+: coneB`) and a symmetric Sailor's Child generative machine
`V_sailor = sailorPairMachine V₀ P coneA coneB` such that:
`(credHeads V_sailor coneA).toReal < 1 / 3 + δ₁ ≤ (credHeads V_beauty coneA).toReal`. -/
theorem sailor_strictly_lt_cloned_beauty (coneA : List Bool) (hne : coneA ≠ []) :
    ∃ (V_beauty V_sailor : PrefixMachine (SymmetricConeModel Bool)) (δ₁ : ℝ),
      0 < δ₁ ∧
      (credHeads V_sailor coneA).toReal < 1 / 3 + δ₁ ∧
      1 / 3 + δ₁ ≤ (credHeads V_beauty coneA).toReal := by
  have hf : Computable flipFirstBit :=
    Computable.list_cons.comp
      (Primrec.not.to_comp.comp ((Primrec.list_getD false).to_comp.comp Computable.id
        (Computable.const 0) |>.of_eq fun c => by cases c <;> rfl))
      Primrec.list_tail.to_comp
  obtain ⟨V_beauty, δ₁, _, hδ₁, -, hB_bounds⟩ :=
    exists_cloned_machine_strictly_between flipFirstBit hf
  obtain ⟨V₀, hV₀⟩ := PrefixMachine.exists_optimal (List Bool)
  obtain ⟨P, hP⟩ := PrefixMachine.exists_optimal (List Bool × List Bool)
  obtain ⟨W, hW⟩ := CondPrefixMachine.exists_optimal (List Bool × ℕ) (List Bool)
  obtain ⟨C, hC⟩ := credHeads_sailorPairMachine_sub_third_le hV₀ hP hW
  have hlim0 : Tendsto (fun Δ : ℕ => ((2 : ℝ) ^ C / 9) * (2⁻¹ : ℝ) ^ Δ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul
        ((2 : ℝ) ^ C / 9)
  obtain ⟨Δ, hΔlt⟩ := (hlim0.eventually (gt_mem_nhds hδ₁)).exists
  obtain ⟨coneB, hnotB, hΔK⟩ :=
    exists_high_complexity_sibling_cone W coneA coneA hne (V₀.KP coneA).toNat Δ
  have hsailor := (hC coneA coneB Δ hne hnotB hΔK).2
  exact ⟨V_beauty, sailorPairMachine V₀ P coneA coneB, δ₁, hδ₁,
    by linarith, (hB_bounds coneA hne).1⟩

/-! ### Regime 3: Global Planet Re-Mixing Theorem -/

/-- **Regime 3: Global Planet Re-Mixing Theorem (`global_planet_remixing`)**.
Contrast with global planetary simulations: if localized `.single` causal-cone generators are
excluded (`singleWeight V hA = 0`) so *every* simulation must generate the global planetary pair
`(coneA, coneB)` at joint weight `w_earth` (`0 < w_earth < ⊤`, e.g. `2^{-KP(coneA, coneB)}`) on
both Heads and Tails (`pairSlotWeight V hA = w_slot * w_earth`,
`pairCensusWeight V hA = w_census * w_earth`), then `w_earth` **cancels identically**, recovering
the bridge mixture `(w_slot + 2 * w_census) / (3 * w_slot + 4 * w_census)` strictly independent of
the sibling environment's complexity `Δ`! -/
theorem global_planet_remixing (V : PrefixMachine (SymmetricConeModel α)) {hA : List α}
    (hhA : hA ≠ []) {w_slot w_census w_earth : ℝ≥0∞}
    (hw0 : w_earth ≠ 0) (hwtop : w_earth ≠ ⊤)
    (hno_local : singleWeight V hA = 0)
    (hslot : pairSlotWeight V hA = w_slot * w_earth)
    (hcens : pairCensusWeight V hA = w_census * w_earth) :
    credHeads V hA = (w_slot + 2 * w_census) / (3 * w_slot + 4 * w_census) := by
  rw [credHeads_coneMachine_eq V hhA]
  rw [hno_local, mul_zero, zero_add, hslot, hcens,
    show w_slot * w_earth + 2 * (w_census * w_earth) = (w_slot + 2 * w_census) * w_earth by ring,
    show 3 * (w_slot * w_earth) + 4 * (w_census * w_earth) =
      (3 * w_slot + 4 * w_census) * w_earth by ring,
    ENNReal.mul_div_mul_right _ _ hw0 hwtop]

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

/-- Equivalence `SOA.Problems.Side ≃ Bool` (`A ↦ true`, `B ↦ false`). -/
def sideEquivBool : SOA.Problems.Side ≃ Bool where
  toFun | .A => true | .B => false
  invFun | true => .A | false => .B
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

instance : Primcodable SOA.Problems.Side :=
  Primcodable.ofEquiv Bool sideEquivBool

/-- Equivalence `SOA.Problems.BeautySailor.Obs ≃ Option SOA.Problems.Side`. -/
def beautyObsEquivOptionSide : SOA.Problems.BeautySailor.Obs ≃ Option SOA.Problems.Side where
  toFun
    | .setup => none
    | .place r => some r
  invFun
    | none => .setup
    | some r => .place r
  left_inv o := by cases o <;> rfl
  right_inv x := by cases x <;> rfl

instance : Primcodable SOA.Problems.BeautySailor.Obs :=
  Primcodable.ofEquiv (Option SOA.Problems.Side) beautyObsEquivOptionSide

/-- Swap `.place .A ↔ .place .B` in a `BeautySailor.Obs` token. -/
def swapBeautyObs : SOA.Problems.BeautySailor.Obs → SOA.Problems.BeautySailor.Obs
  | .place .A => .place .B
  | .place .B => .place .A
  | .setup => .setup

/-- **`BeautySailor` Collapse as the `Δ = 0` Boundary Case (`beautySailor_bare_tokens_cloned_regime`)**:
in `SOA.Problems.BeautySailor`, the Boston stream `[.place .B, .setup]` is a fixed `O(1)` computable
relabeling `(hEarly).map swapBeautyObs` of Amsterdam's `hEarly = [.place .A, .setup]` (`Δ = 0`),
placing the bare 2-token `Obs` model inside the cloned `(1/3, 1/2)` regime alongside Incubator
Sleeping Beauty. -/
theorem beautySailor_bare_tokens_cloned_regime :
    SOA.Problems.BeautySailor.hEarly.map swapBeautyObs =
      [.place .B, .setup] ∧
    ∃ (V_bare : PrefixMachine (SymmetricConeModel SOA.Problems.BeautySailor.Obs)) (δ₁ δ₂ : ℝ),
      0 < δ₁ ∧ 0 < δ₂ ∧
      1 / 3 + δ₁ ≤ (credHeads V_bare SOA.Problems.BeautySailor.hEarly).toReal ∧
      (credHeads V_bare SOA.Problems.BeautySailor.hEarly).toReal ≤ 1 / 2 - δ₂ := by
  have hswap_comp : Computable (List.map swapBeautyObs) :=
    computable_list_map (Primrec.dom_finite swapBeautyObs).to_comp
  obtain ⟨V_bare, δ₁, δ₂, hδ₁, hδ₂, hbounds⟩ :=
    exists_cloned_machine_strictly_between (List.map swapBeautyObs) hswap_comp
  exact ⟨rfl, V_bare, δ₁, δ₂, hδ₁, hδ₂,
    hbounds SOA.Problems.BeautySailor.hEarly (by simp [SOA.Problems.BeautySailor.hEarly])⟩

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
  · have hne : enrichBeautyObsCone .A lifeA ≠ [] := by simp [enrichBeautyObsCone]
    have hnot : ¬ enrichBeautyObsCone .A lifeA <+: enrichBeautyObsCone .B lifeB := by
      intro hpre
      have hhead := (List.cons_prefix_cons.1 hpre).1
      simp at hhead
    exact hC _ _ Δ hne hnot hΔ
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
    by_contra hall
    have hge : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ ≤ twoPowNeg ((W.fix (coneA, k)).KP (fam n)) := by
      intro n
      have hnot_le : ¬ (Δ : ℕ∞) ≤ (W.fix (coneA, k)).KP (fam n) :=
        fun hle => hall ⟨List.replicate n true, hle⟩
      simpa using twoPowNeg_antitone (not_le.1 hnot_le).le
    have htop : (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    have hsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ ≤ 1 := by
      calc ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ Δ
          ≤ ∑' n : ℕ, twoPowNeg ((W.fix (coneA, k)).KP (fam n)) := tsum_le_tsum hge
        _ ≤ ∑' y, twoPowNeg ((W.fix (coneA, k)).KP y) :=
            tsum_comp_le_tsum_of_injective hinj (fun y => twoPowNeg ((W.fix (coneA, k)).KP y))
        _ ≤ 1 := (W.fix (coneA, k)).tsum_twoPowNeg_KP_le_one
    rw [← htop] at hsum
    exact ENNReal.one_ne_top (top_le_iff.1 hsum)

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
#print axioms SOA.Embedded.exists_cloned_machine_strictly_between
#print axioms SOA.Embedded.pairCensusWeight_le_of_cond_complexity
#print axioms SOA.Embedded.sailor_cred_sub_third_le
#print axioms SOA.Embedded.exists_high_complexity_sibling_cone
#print axioms SOA.Embedded.credHeads_sailorPairMachine_sub_third_le
#print axioms SOA.Embedded.sailor_strictly_lt_cloned_beauty
#print axioms SOA.Embedded.global_planet_remixing
#print axioms SOA.Embedded.sailorSiteWorld_eq_beautySiteWorld_collapse
#print axioms SOA.Embedded.siteEmit_sailor_eq_beautyEarly
#print axioms SOA.Embedded.beautySailor_bare_tokens_cloned_regime
#print axioms SOA.Embedded.beautySailor_enriched_cones_thirder_limit
