import SOA.Bounded.TimeBoundedMDL
import SOA.Selection.SpeedPrior
import SOA.Solomonoff.Prefix.DescriptionCount
import SOA.Solomonoff.Search.Levin
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Spore-First CEGIS Search, Attractor Basins, Physics Takeover, and Latching Consequencers

This module connects universal prefix complexity (`SOA.Solomonoff`), resource-bounded Levin search
(`SOA.Solomonoff.Search.Levin`), speed-prior anthropic selection (`SOA.Selection.SpeedPrior`), and
coarse-grained Markovian latching dynamics:

1. **`PrefixMachine.toProgramSpace` & Compositional `Kt` Subadditivity**:
   Every `PrefixMachine α` induces a canonical `Search.ProgramSpace` on its halting domain `V.Dom`
   satisfying Kraft's inequality (`∑_{|p| ≤ j} 2^{j - |p|} ≤ 2^j`), closing the structural bridge
   between `PrefixMachine` and `Search.ProgramSpace`. On `codeProgramSpace`, sequential two-stage
   `Nat.Partrec.Code.evaln` synthesis satisfies `kt(z → θ) ≤ kt(z → w) + kt((z, w) → θ) + 15`.
2. **Attractor Basins (`basinMass`)**:
   Under a coarse-graining projection `proj : α → β` onto convergent world-model attractors
   ("spores" `w : β`), pooled semimeasure weight `basinMass V proj w` forms a discrete semimeasure
   (`∑' w, basinMass V proj w ≤ 1`), dominates sums over distinct basin trajectories, strictly
   dominates any single trajectory `2^{-KP(x)}` once the basin has multiplicity `≥ 2`, and inherits
   Gács's program-multiplicity lower bounds (`PrefixMachine.SimUniversal.le_progCount`).
3. **Two-Stage Spore-First CEGIS Search (`cegisSearch`)**:
   Real partial-recursive two-stage Levin search (`cegisSearch_partrec`, `cegisSearch_sound`)
   decouples compressed world-model discovery (`vSpore`, fuel `T_spore`) from local parameter
   compatibility verification (`vCompat`, fuel `T_verify`), converting forward product cost
   `Ω(2^L · T_evolve)` into additive cost `< 4 · 2^{|p_w|} · T_spore + 4 · 2^{|p_θ|} · T_verify`
   (`cegis_cost_lt_add`, `cegis_exponential_separation`), paired with the **historical path-locking
   converse** (`path_locked_kt_lower_bound`, `path_locked_searchCost_ge`) when sound verification
   requires full historical evolution `T_evolve`.
4. **Real `Code.evaln` Stream Explanations & Asymptotic Physics Takeover**:
   `ofPartrecCode` constructs genuine `Nat.Partrec.Code.evaln`-backed monotone `Selection.Explanation`s
   (replacing `Explanation.ofTime`), and `physics_takeover_kt` / `physics_takeover_speedPrior`
   prove that as observation stream length grows, a constant-size polynomial-time physical law
   overtakes any mock lookup generator whose description length outgrows `O(log n)` under both
   `weightKt` and Schmidhuber's `SpeedPrior` (`famPostS → 0`).
5. **Latching Consequencers (`Consequencer`)**:
   Formalizes coarse-grained metastable macro-states `proj : State → Latch` (`|Latch| < |State|`)
   on finite Markov chains with per-step persistence `≥ 1 - ε`, proving `(1 - ε)^k` multi-step
   retention (`consequencer_retention_pow`), total-variation predictive separation `≥ 2(1 - ε)^k - 1`
   (`consequencer_tv_separation`), and Pinsker mutual-information retention
   `I(B_0 ; B_k) ≥ (2 / log 2) ((1 - ε)^k - 1 / |Latch|)^2` (`consequencer_mutualInfo_ge`), with
   concrete 4-state/2-latch non-vacuity and `ε = 1/2` zero-information sharpness witnesses.
-/

namespace SOA.Bounded

open Finset Filter Topology Encodable Denumerable InformationTheory
open scoped ENNReal
open Nat.Partrec (Code)
open SOA.Solomonoff SOA.Solomonoff.Search SOA.Selection

/-! ### 1. Bridging `PrefixMachine` to `Search.ProgramSpace` & Compositional `Kt` Subadditivity -/

/-- All binary words of length at most `j`. -/
def wordsUpto (j : ℕ) : Finset (List Bool) :=
  (Finset.range (j + 1)).biUnion (words Bool)

theorem mem_wordsUpto {j : ℕ} {q : List Bool} : q ∈ wordsUpto j ↔ q.length ≤ j := by
  simp only [wordsUpto, Finset.mem_biUnion, Finset.mem_range, mem_words]
  constructor
  · rintro ⟨l, hl, rfl⟩; omega
  · intro hle; exact ⟨q.length, by omega, rfl⟩

/-- Halting program domain of a `PrefixMachine`. -/
abbrev PrefixMachineDom {α : Type} [Primcodable α] (V : PrefixMachine α) : Type :=
  {q : List Bool // (V.run q).Dom}

open Classical in
/-- Every `PrefixMachine α` canonically forms a `Search.ProgramSpace` on its halting domain
`PrefixMachineDom V`, with Kraft's inequality proved directly from `V.prefixFree`. -/
noncomputable def _root_.SOA.Solomonoff.PrefixMachine.toProgramSpace {α : Type} [Primcodable α]
    (V : PrefixMachine α) : ProgramSpace (PrefixMachineDom V) where
  len p := p.1.length
  upto j := (wordsUpto j).subtype fun q => (V.run q).Dom
  mem_upto := by
    intro j p
    rw [Finset.mem_subtype, mem_wordsUpto]
  kraft j := by
    refine kraft_of_prefixFree_encode Subtype.val Subtype.val_injective ?_
      ((wordsUpto j).subtype fun q => (V.run q).Dom) j ?_
    · refine V.prefixFree.anti ?_
      rintro _ ⟨p, rfl⟩
      exact p.2
    · intro p hp
      exact mem_wordsUpto.1 (Finset.mem_subtype.1 hp)

/-- Search task on `V.toProgramSpace`: find a halting `V`-program outputting `x` within `b` steps
of `Code.evaln` on `V.code`. -/
def prefixOutputTask {α : Type} [Primcodable α] (V : PrefixMachine α) (x : α) :
    Search.Task (PrefixMachineDom V) where
  ok p b := encode x ∈ Code.evaln b V.code (encode p.1)
  mono hbb hp := Code.evaln_mono hbb hp

/-- Prefix Kolmogorov complexity `V.KP x` lower-bounds Levin complexity `kt` on `V.toProgramSpace`. -/
theorem KP_le_kt_prefixOutputTask {α : Type} [Primcodable α] (V : PrefixMachine α) (x : α) :
    V.KP x ≤ kt V.toProgramSpace (prefixOutputTask V x) := by
  rcases eq_or_ne (kt V.toProgramSpace (prefixOutputTask V x)) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hne
    obtain ⟨p, hp_upto, hok⟩ := kt_le_iff.1 hj.symm.le
    rw [← hj]
    have hev : encode x ∈ Code.eval V.code (encode p.1) := Code.evaln_sound hok
    rw [V.eval_code, Part.mem_map_iff] at hev
    obtain ⟨y, hy, heq⟩ := hev
    obtain rfl := encode_injective heq
    have hlen : p.1.length ≤ j := (V.toProgramSpace.mem_upto).1 hp_upto
    exact (V.KP_le hy).trans (Nat.cast_le.2 hlen)

/-- Conversely, whenever `V.KP x < ⊤`, `kt` on `V.toProgramSpace` exceeds `V.KP x` by at most the
logarithmic `Code.evaln` runtime `⌈log₂ t⌉` of a shortest `V`-program for `x`. -/
theorem exists_kt_prefixOutputTask_le_KP_add {α : Type} [Primcodable α] (V : PrefixMachine α)
    {x : α} (hKP : V.KP x ≠ ⊤) :
    ∃ t : ℕ, 1 ≤ t ∧
      kt V.toProgramSpace (prefixOutputTask V x) ≤ V.KP x + Nat.clog 2 t := by
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hKP
  have hdom : (V.run q).Dom := Part.dom_iff_mem.2 ⟨x, hq⟩
  have hcode : encode x ∈ Code.eval V.code (encode q) := by
    rw [V.eval_code]; exact Part.mem_map _ hq
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hcode
  refine ⟨max s 1, le_max_right s 1, ?_⟩
  have hok : (prefixOutputTask V x).ok ⟨q, hdom⟩ (max s 1) :=
    Code.evaln_mono (le_max_left s 1) hs
  have hkt := kt_le (S := V.toProgramSpace) hok
  rw [← hql]
  simpa [PrefixMachine.toProgramSpace] using hkt

/-- Identity `Code` (`z ↦ Nat.pair z.unpair.1 z.unpair.2 = z`) of Polish length `9`. -/
def codeId : Code := Code.pair Code.left Code.right

@[simp] theorem codeLen_codeId : codeLen codeId = 9 := by
  simp [codeId]

theorem evaln_codeId {fuel z : ℕ} (hz : z < fuel) : z ∈ Code.evaln fuel codeId z := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have hzk : z ≤ k := by omega
  simp [codeId, Code.evaln, Seq.seq, hzk, Nat.pair_unpair]

theorem evaln_pair_codeId {k z w : ℕ} {c₁ : Code} (hw : w ∈ Code.evaln k c₁ z) :
    Nat.pair z w ∈ Code.evaln k (Code.pair codeId c₁) z := by
  have hzk : z < k := Code.evaln_bound hw
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hzm : z ≤ m := by omega
  have hid : Code.evaln (m + 1) codeId z = some z := evaln_codeId hzk
  have hw' : Code.evaln (m + 1) c₁ z = some w := hw
  simp [Code.evaln, Seq.seq, hzm, hid, hw']

/-- `Code` search task on `codeProgramSpace`: compute target value `y` on input `z` within `b`
units of `Code.evaln` fuel. -/
def codeTargetTask (z y : ℕ) : Search.Task Code where
  ok c b := y ∈ Code.evaln b c z
  mono hbb hc := Code.evaln_mono hbb hc

/-- **Compositional `Kt` subadditivity on `Nat.Partrec.Code.evaln`**:
synthesizing intermediate spore `w` from `z` and then synthesizing `θ` from `⟨z, w⟩` composes into
a single `Code` solving `z → θ` with Levin complexity overhead at most `15` bits. -/
theorem kt_comp_le_add (z w θ : ℕ) :
    kt codeProgramSpace (codeTargetTask z θ) ≤
      kt codeProgramSpace (codeTargetTask z w) +
        kt codeProgramSpace (codeTargetTask (Nat.pair z w) θ) + 15 := by
  rcases eq_or_ne (kt codeProgramSpace (codeTargetTask z w)) ⊤ with hw_top | hw_ne
  · simp [hw_top]
  rcases eq_or_ne (kt codeProgramSpace (codeTargetTask (Nat.pair z w) θ)) ⊤ with hθ_top | hθ_ne
  · simp [hθ_top]
  obtain ⟨j₁, hj₁⟩ := ENat.ne_top_iff_exists.1 hw_ne
  obtain ⟨j₂, hj₂⟩ := ENat.ne_top_iff_exists.1 hθ_ne
  obtain ⟨c₁, b₁, hb₁_ok, hb₁_le⟩ := foundIn_iff.1 (kt_le_iff.1 hj₁.symm.le)
  obtain ⟨c₂, b₂, hb₂_ok, hb₂_le⟩ := foundIn_iff.1 (kt_le_iff.1 hj₂.symm.le)
  rw [← hj₁, ← hj₂]
  let cComp : Code := Code.comp c₂ (Code.pair codeId c₁)
  have hpair : Nat.pair z w ∈ Code.evaln b₁ (Code.pair codeId c₁) z := evaln_pair_codeId hb₁_ok
  have hcomp : θ ∈ Code.evaln (max b₁ b₂) cComp z := evaln_comp_of_mem hpair hb₂_ok
  have hlen : codeProgramSpace.len cComp =
      codeProgramSpace.len c₁ + codeProgramSpace.len c₂ + 15 := by
    change codeLen (Code.comp c₂ (Code.pair codeId c₁)) = codeLen c₁ + codeLen c₂ + 15
    simp [codeLen_codeId]
    omega
  have hclog : Nat.clog 2 (max b₁ b₂) ≤ Nat.clog 2 b₁ + Nat.clog 2 b₂ := by
    rcases le_total b₁ b₂ with hle | hle
    · rw [max_eq_right hle]; omega
    · rw [max_eq_left hle]; omega
  refine (kt_le (S := codeProgramSpace) (T := codeTargetTask z θ) hcomp).trans ?_
  rw [hlen]
  exact_mod_cast (by omega :
    codeProgramSpace.len c₁ + codeProgramSpace.len c₂ + 15 + Nat.clog 2 (max b₁ b₂) ≤
      j₁ + j₂ + 15)

/-! ### 2. Attractor Basins (`basinMass`) & Multiplicity Dominance -/

section Basins

variable {α β : Type} [Primcodable α]

open Classical in
/-- **Attractor basin semimeasure mass (`basinMass`)**: total prefix-free prior mass of all
programs `q` whose output `x ∈ V.run q` coarse-grains into world-model attractor `w = proj x`. -/
noncomputable def basinMass (V : PrefixMachine α) (proj : α → β) (w : β) : ℝ≥0∞ :=
  ∑' q : List Bool, if ∃ x ∈ V.run q, proj x = w then (2⁻¹ : ℝ≥0∞) ^ q.length else 0

/-- Kraft's inequality on `ℝ≥0∞` over the halting domain of any `PrefixMachine`. -/
theorem tsum_dom_two_pow_le_one (V : PrefixMachine α) :
    (open Classical in ∑' q : List Bool, if (V.run q).Dom then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) ≤
      1 := by
  classical
  refine CompleteLattice.summable.tsum_le_of_sum_le fun s => ?_
  let j := s.sup List.length
  let sub : Finset (PrefixMachineDom V) := s.subtype fun q => (V.run q).Dom
  have hsub : sub ⊆ V.toProgramSpace.upto j := by
    intro p hp
    rw [V.toProgramSpace.mem_upto]
    exact Finset.le_sup (f := List.length) (Finset.mem_subtype.1 hp)
  have hsum_eq : (∑ q ∈ s, if (V.run q).Dom then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) =
      ∑ p ∈ sub, (2⁻¹ : ℝ≥0∞) ^ p.1.length := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun q hq => ⟨q, (Finset.mem_filter.1 hq).2⟩) ?_ ?_ ?_ ?_
    · intro q hq; exact Finset.mem_subtype.2 (Finset.mem_filter.1 hq).1
    · intro q₁ _ q₂ _ h; exact congrArg Subtype.val h
    · intro p hp; exact ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_subtype.1 hp, p.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum_eq]
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  have hterm : ∀ p ∈ V.toProgramSpace.upto j,
      (2⁻¹ : ℝ≥0∞) ^ p.1.length = (2⁻¹ : ℝ≥0∞) ^ j * ((2 ^ (j - p.1.length) : ℕ) : ℝ≥0∞) := by
    intro p hp
    have hle : p.1.length ≤ j := V.toProgramSpace.mem_upto.1 hp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc,
      ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum]
  calc (2⁻¹ : ℝ≥0∞) ^ j * ((∑ p ∈ V.toProgramSpace.upto j, 2 ^ (j - p.1.length) : ℕ) : ℝ≥0∞)
      ≤ (2⁻¹ : ℝ≥0∞) ^ j * ((2 ^ j : ℕ) : ℝ≥0∞) := by
          gcongr; exact_mod_cast V.toProgramSpace.kraft j
    _ = 1 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

/-- Pooled attractor basin masses sum to at most `1` across all attractors `w : β`. -/
theorem tsum_basinMass_le_one (V : PrefixMachine α) (proj : α → β) :
    ∑' w : β, basinMass V proj w ≤ 1 := by
  classical
  unfold basinMass
  rw [tsum_comm]
  refine (tsum_le_tsum fun q => ?_).trans (tsum_dom_two_pow_le_one V)
  by_cases hdom : (V.run q).Dom
  · obtain ⟨x₀, hx₀⟩ := Part.dom_iff_mem.1 hdom
    have huniq : ∀ w : β, (∃ x ∈ V.run q, proj x = w) ↔ w = proj x₀ := by
      intro w
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Part.mem_unique hx hx₀]
      · rintro rfl
        exact ⟨x₀, hx₀, rfl⟩
    simp_rw [huniq]
    rw [tsum_ite_eq, ite_eq_left hdom]
  · have hnone : ∀ w : β, ¬ ∃ x ∈ V.run q, proj x = w := by
      rintro w ⟨x, hx, -⟩
      exact hdom (Part.dom_iff_mem.2 ⟨x, hx⟩)
    simp [hdom, hnone]

/-- Single-trajectory complexity weight `2^{-KP(x)}` is bounded above by its attractor's `basinMass`. -/
theorem twoPowNeg_KP_le_basinMass (V : PrefixMachine α) (proj : α → β) (x : α) :
    twoPowNeg (V.KP x) ≤ basinMass V proj (proj x) := by
  classical
  rcases eq_or_ne (V.KP x) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hne
    rw [← hql, twoPowNeg_coe]
    have hle := le_tsum (fun p : List Bool =>
      if ∃ y ∈ V.run p, proj y = proj x then (2⁻¹ : ℝ≥0∞) ^ p.length else 0) q
    rwa [ite_eq_left ⟨x, hq, rfl⟩] at hle

/-- **Basin pooling over distinct micro-trajectories**: for any finite set `S` of distinct
realizations in the basin of `w` (`∀ x ∈ S, proj x = w`), `basinMass` dominates the sum of their
individual `2^{-KP(x)}` weights. -/
theorem sum_twoPowNeg_KP_le_basinMass [DecidableEq α] (V : PrefixMachine α) (proj : α → β)
    (w : β) (S : Finset α) (hS : ∀ x ∈ S, proj x = w) :
    ∑ x ∈ S, twoPowNeg (V.KP x) ≤ basinMass V proj w := by
  classical
  let Sfin := S.filter fun x => V.KP x ≠ ⊤
  have hsum_eq : ∑ x ∈ S, twoPowNeg (V.KP x) = ∑ x ∈ Sfin, twoPowNeg (V.KP x) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => V.KP x ≠ ⊤)]
    have hzero : ∑ x ∈ S.filter (fun x => ¬ V.KP x ≠ ⊤), twoPowNeg (V.KP x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have htop : V.KP x = ⊤ := not_not.1 (Finset.mem_filter.1 hx).2
      simp [htop]
    rw [hzero, add_zero]
  rw [hsum_eq]
  have hex : ∀ x ∈ Sfin, ∃ q : List Bool, x ∈ V.run q ∧ (q.length : ℕ∞) = V.KP x :=
    fun x hx => V.exists_eq_KP (Finset.mem_filter.1 hx).2
  choose qOf hq_mem hq_len using hex
  let pick : α → List Bool := fun x => if hx : x ∈ Sfin then qOf x hx else []
  have hpick_inj : Set.InjOn pick (Sfin : Set α) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [show pick x₁ = qOf x₁ hx₁ from dite_eq_left hx₁,
        show pick x₂ = qOf x₂ hx₂ from dite_eq_left hx₂] at heq
    have hm₁ := hq_mem x₁ hx₁
    have hm₂ := hq_mem x₂ hx₂
    rw [← heq] at hm₂
    exact Part.mem_unique hm₁ hm₂
  calc ∑ x ∈ Sfin, twoPowNeg (V.KP x)
      = ∑ x ∈ Sfin, (2⁻¹ : ℝ≥0∞) ^ (pick x).length := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [show pick x = qOf x hx from dite_eq_left hx, ← hq_len x hx, twoPowNeg_coe]
    _ = ∑ q ∈ Sfin.image pick, (2⁻¹ : ℝ≥0∞) ^ q.length :=
          (Finset.sum_image (f := fun q : List Bool => (2⁻¹ : ℝ≥0∞) ^ q.length) hpick_inj).symm
    _ = ∑ q ∈ Sfin.image pick,
          (if ∃ y ∈ V.run q, proj y = w then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
          have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
          have hm : x ∈ V.run (pick x) := by
            rw [show pick x = qOf x hx from dite_eq_left hx]; exact hq_mem x hx
          rw [ite_eq_left ⟨x, hm, hS x hxS⟩]
    _ ≤ basinMass V proj w :=
          sum_le_tsum (Sfin.image pick)

/-- **Strict Multiplicity Dominance**: whenever two distinct realizable micro-trajectories `x₁ ≠ x₂`
map into the same spore basin `w`, the basin's semimeasure mass strictly exceeds the single
shortest-program weight `2^{-KP(x₁)}`. -/
theorem basinMass_strict_dominates_single (V : PrefixMachine α) (proj : α → β) {w : β}
    {x₁ x₂ : α} (hne : x₁ ≠ x₂) (h₁ : proj x₁ = w) (h₂ : proj x₂ = w)
    (hKP₁ : V.KP x₁ ≠ ⊤) (hKP₂ : V.KP x₂ ≠ ⊤) :
    twoPowNeg (V.KP x₁) < basinMass V proj w := by
  classical
  have hsum := sum_twoPowNeg_KP_le_basinMass V proj w {x₁, x₂} (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact h₁
    · rw [Finset.mem_singleton.1 hx']; exact h₂)
  rw [Finset.sum_pair hne] at hsum
  refine lt_of_lt_of_le ?_ hsum
  obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.1 hKP₁
  obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.1 hKP₂
  rw [← hk₁, ← hk₂, twoPowNeg_coe, twoPowNeg_coe]
  have hpos₂ : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ k₂ :=
    ENNReal.pow_pos (by simp) k₂
  have hfin₁ : (2⁻¹ : ℝ≥0∞) ^ k₁ ≠ ⊤ :=
    ENNReal.pow_ne_top (by simp)
  exact ENNReal.lt_add_right hfin₁ hpos₂.ne'

/-- Connection to Gács's program statistics (`DescriptionCount.lean`): every length-`n` slice of
programs for `x` contributes `progCount V x n * 2^{-n}` into `basinMass V proj (proj x)`. -/
theorem progCount_mul_le_basinMass (V : PrefixMachine α) (proj : α → β) (x : α) (n : ℕ) :
    V.progCount x n * (2⁻¹ : ℝ≥0∞) ^ n ≤ basinMass V proj (proj x) := by
  classical
  rw [PrefixMachine.progCount, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun q => ?_
  by_cases h : q.length = n ∧ x ∈ V.run q
  · rw [ite_eq_left h, one_mul, ← h.1, ite_eq_left ⟨x, h.2, rfl⟩]
  · rw [ite_eq_right h, zero_mul]; exact zero_le

/-- **Non-vacuity for `basinMass`**: on `univPrefix Bool` collapsed to `Unit`, the pooled basin
strictly dominates `twoPowNeg ((univPrefix Bool).KP false)`. -/
theorem basinMass_univPrefix_bool_strict :
    twoPowNeg ((univPrefix Bool).KP false) <
      basinMass (univPrefix Bool) (fun _ : Bool => ()) () := by
  have hopt : (univPrefix Bool).Optimal := simUniversal_univPrefix.optimal
  exact basinMass_strict_dominates_single (univPrefix Bool) (fun _ => ())
    Bool.false_ne_true rfl rfl (hopt.KP_lt_top false).ne (hopt.KP_lt_top true).ne

end Basins

/-! ### 3. Spore-First Two-Stage CEGIS Search, Product-to-Sum Separation, & Path-Locking -/

/-- **Two-stage Spore-First CEGIS Search** over `Nat.Partrec.Code`:
Stage 1 runs `levinSearch vSpore z` to synthesize a verified compressed world-model ("spore") `w`;
Stage 2 runs `levinSearch vCompat (Nat.pair z w)` to synthesize a locally compatible `θ`. -/
def cegisSearch (vSpore vCompat : Code) (z : ℕ) : Part (ℕ × ℕ) :=
  (levinSearch vSpore z).bind fun w =>
    (levinSearch vCompat (Nat.pair z w)).map fun θ => (w, θ)

/-- `cegisSearch` is a genuine partial recursive algorithm (`Partrec`). -/
theorem cegisSearch_partrec :
    Partrec fun p : (Code × Code) × ℕ => cegisSearch p.1.1 p.1.2 p.2 := by
  unfold cegisSearch
  have hStage1 : Partrec fun p : (Code × Code) × ℕ => levinSearch p.1.1 p.2 :=
    levinSearch_partrec.comp (g := fun p : (Code × Code) × ℕ => p.1.1) (by computable_tac)
      Computable.snd
  have hStage2 : Partrec fun pw : ((Code × Code) × ℕ) × ℕ =>
      (levinSearch pw.1.1.2 (Nat.pair pw.1.2 pw.2)).map fun θ => (pw.2, θ) := by
    have hls : Partrec fun pw : ((Code × Code) × ℕ) × ℕ =>
        levinSearch pw.1.1.2 (Nat.pair pw.1.2 pw.2) :=
      levinSearch_partrec.comp
        (g := fun pw : ((Code × Code) × ℕ) × ℕ => pw.1.1.2) (by computable_tac)
        (h := fun pw : ((Code × Code) × ℕ) × ℕ => Nat.pair pw.1.2 pw.2) (by computable_tac)
    exact hls.map (g := fun (pw : ((Code × Code) × ℕ) × ℕ) (θ : ℕ) => (pw.2, θ))
      (by computable_tac)
  exact hStage1.bind hStage2.to₂

/-- **Soundness of `cegisSearch`**: every pair `(w, θ)` returned by `cegisSearch` passes both the
Stage-1 spore verifier `vSpore` and the Stage-2 local compatibility verifier `vCompat`. -/
theorem cegisSearch_sound {vSpore vCompat : Code} {z w θ : ℕ}
    (h : (w, θ) ∈ cegisSearch vSpore vCompat z) :
    0 ∈ Code.eval vSpore (Nat.pair z w) ∧
      0 ∈ Code.eval vCompat (Nat.pair (Nat.pair z w) θ) := by
  unfold cegisSearch at h
  rw [Part.mem_bind_iff] at h
  obtain ⟨w', hw', hmap⟩ := h
  rw [Part.mem_map_iff] at hmap
  obtain ⟨θ', hθ', heq⟩ := hmap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨levinSearch_sound hw', levinSearch_sound hθ'⟩

/-- **Completeness of `cegisSearch`**: if a valid spore exists and every valid spore admits at
least one locally compatible `θ`, then `cegisSearch` halts. -/
theorem cegisSearch_dom_of_complete {vSpore vCompat : Code} {z : ℕ}
    (hSpore : ∃ w, 0 ∈ Code.eval vSpore (Nat.pair z w))
    (hCompat : ∀ w, 0 ∈ Code.eval vSpore (Nat.pair z w) →
      ∃ θ, 0 ∈ Code.eval vCompat (Nat.pair (Nat.pair z w) θ)) :
    (cegisSearch vSpore vCompat z).Dom := by
  have hd1 : (levinSearch vSpore z).Dom := levinSearch_dom_iff.2 hSpore
  let w := (levinSearch vSpore z).get hd1
  have hw_mem : w ∈ levinSearch vSpore z := Part.get_mem hd1
  have hw_ok : 0 ∈ Code.eval vSpore (Nat.pair z w) := levinSearch_sound hw_mem
  have hd2 : (levinSearch vCompat (Nat.pair z w)).Dom := levinSearch_dom_iff.2 (hCompat w hw_ok)
  let θ := (levinSearch vCompat (Nat.pair z w)).get hd2
  exact Part.dom_iff_mem.2 ⟨(w, θ), Part.mem_bind hw_mem (Part.mem_map _ (Part.get_mem hd2))⟩

/-- **The CEGIS Product-to-Sum Bound (`cegis_cost_lt_add`)**: on any `ProgramSpace`, sequential
two-stage Levin search spends less than `4 · 2^{|p_spore|} · t_spore + 4 · 2^{|p_θ|} · t_verify`
total fuel, decoupling `t_spore` from `2^{|p_θ|}`. -/
theorem cegis_cost_lt_add {P W : Type*} (S : ProgramSpace P)
    (T_spore : Search.Task P) (T_compat : W → Search.Task P) (w : W)
    {p_spore p_theta : P} {t_spore t_verify : ℕ}
    (hs : T_spore.ok p_spore t_spore) (ht_s : 1 ≤ t_spore)
    (hc : (T_compat w).ok p_theta t_verify) (ht_v : 1 ≤ t_verify) :
    searchCost S T_spore + searchCost S (T_compat w) <
      4 * 2 ^ S.len p_spore * t_spore + 4 * 2 ^ S.len p_theta * t_verify :=
  Nat.add_lt_add (levin hs ht_s) (levin hc ht_v)

/-- Total `evaln` fuel upper bound of two-stage `cegisSearch` on Elias-gamma `codeTask`s. -/
noncomputable def cegisCost (vSpore vCompat : Code) (z w : ℕ) : ℕ :=
  searchCost gamma (codeTask vSpore z) + searchCost gamma (codeTask vCompat (Nat.pair z w))

theorem cegis_codeTask_cost_lt_add {vSpore vCompat : Code} {z w nSpore nTheta tSpore tVerify : ℕ}
    (hs : (codeTask vSpore z).ok nSpore tSpore) (ht_s : 1 ≤ tSpore)
    (hc : (codeTask vCompat (Nat.pair z w)).ok nTheta tVerify) (ht_v : 1 ≤ tVerify) :
    cegisCost vSpore vCompat z w <
      4 * 2 ^ gammaLen nSpore * tSpore + 4 * 2 ^ gammaLen nTheta * tVerify :=
  cegis_cost_lt_add gamma (codeTask vSpore z) (fun w' => codeTask vCompat (Nat.pair z w'))
    w hs ht_s hc ht_v

/-- Universal lower bound on `searchCost gamma T`: because program `0` (`gammaLen 0 = 1`) executes
for `2^{k - 1}` steps in every phase `k ≥ 1`, any solvable task with `kt gamma T ≥ k` (`k ≥ 1`)
incurs `searchCost gamma T ≥ 2^{k - 1}`. -/
theorem two_pow_sub_one_le_searchCost_gamma {T : Search.Task ℕ} {k : ℕ} (hk1 : 1 ≤ k)
    (hkt_ge : (k : ℕ∞) ≤ kt gamma T) (hkt_ne : kt gamma T ≠ ⊤) :
    2 ^ (k - 1) ≤ searchCost gamma T := by
  have hk_le : k ≤ (kt gamma T).toNat := by
    rw [← ENat.natCast_toNat hkt_ne] at hkt_ge
    exact_mod_cast hkt_ge
  have h0_mem : 0 ∈ gamma.upto k := by
    rw [gamma.mem_upto]
    show gammaLen 0 ≤ k
    simpa [gammaLen] using hk1
  have hphase : 2 ^ (k - 1) ≤ phaseCost gamma k := by
    unfold phaseCost
    have h0_len : gamma.len 0 = 1 := by simp [gamma, gammaLen]
    calc 2 ^ (k - 1)
        = 2 ^ (k - gamma.len 0) := by rw [h0_len]
      _ ≤ ∑ p ∈ gamma.upto k, 2 ^ (k - gamma.len p) :=
          Finset.single_le_sum (f := fun p : ℕ => 2 ^ (k - gamma.len p))
            (fun p _ => Nat.zero_le _) h0_mem
  unfold searchCost costBefore
  exact hphase.trans (Finset.single_le_sum (fun i _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega)))

/-- **Historical Path-Locking Converse (`Kt` form)**: if a sound verifier `v` requires at least
`tEvolve` units of `Code.evaln` fuel on every accepted answer and every valid candidate has Elias-
gamma length at least `L`, then `L + ⌈log₂ tEvolve⌉ ≤ kt gamma (codeTask v z)`. -/
theorem path_locked_kt_lower_bound {v : Code} {z L tEvolve : ℕ}
    (hLen : ∀ n b, (codeTask v z).ok n b → L ≤ gammaLen n)
    (hTime : ∀ y b, 0 ∈ Code.evaln b v (Nat.pair z y) → tEvolve ≤ b) :
    ((L + Nat.clog 2 tEvolve : ℕ) : ℕ∞) ≤ kt gamma (codeTask v z) := by
  refine le_kt fun n b hok => ?_
  have hl := hLen n b hok
  obtain ⟨y, -, hv⟩ := hok
  have ht := Nat.clog_mono_right 2 (hTime y b hv)
  exact Nat.add_le_add hl ht

/-- **Historical Path-Locking Converse (`searchCost` product lower bound)**: under path-locking
with `1 ≤ L` and `tEvolve = 2 ^ m`, forward search spends at least `2 ^ (L - 1) * 2 ^ m` fuel. -/
theorem path_locked_searchCost_ge {v : Code} {z L m : ℕ} (hL : 1 ≤ L)
    (hsol : ∃ n b, (codeTask v z).ok n b)
    (hLen : ∀ n b, (codeTask v z).ok n b → L ≤ gammaLen n)
    (hTime : ∀ y b, 0 ∈ Code.evaln b v (Nat.pair z y) → 2 ^ m ≤ b) :
    2 ^ (L - 1) * 2 ^ m ≤ searchCost gamma (codeTask v z) := by
  obtain ⟨n₀, b₀, hok₀⟩ := hsol
  have hne : kt gamma (codeTask v z) ≠ ⊤ := kt_ne_top hok₀
  have hkt := path_locked_kt_lower_bound hLen hTime
  rw [Nat.clog_pow 2 m (by norm_num)] at hkt
  have hsc := two_pow_sub_one_le_searchCost_gamma (k := L + m) (by omega) hkt hne
  rwa [show L + m - 1 = (L - 1) + m by omega, pow_add] at hsc

/-- Pure `Nat.Partrec.Code` delay gadget: `Code.comp Code.zero (Code.const t)` always halts with
output `0`, yet `Code.evaln_bound` forces every `evaln` run to spend fuel `> t`. -/
def delayCode (t : ℕ) : Code := Code.comp Code.zero (Code.const t)

theorem eval_delayCode (t x : ℕ) : Code.eval (delayCode t) x = Part.some 0 := by
  simp only [delayCode, Code.eval, Code.eval_const, Bind.bind]
  erw [Part.bind_some]
  rfl

theorem lt_of_mem_evaln_delayCode {t b x y : ℕ} (h : y ∈ Code.evaln b (delayCode t) x) :
    t < b := by
  rcases b with _ | k
  · simp [Code.evaln] at h
  · simp only [delayCode, Code.evaln, Bind.bind, Option.mem_def, Option.bind_eq_some_iff,
      Option.guard_eq_some'] at h
    obtain ⟨-, -, mid, hmid, -, hmid_le, -⟩ := h
    have hmid_eq : mid = t := by
      have hs := Code.evaln_sound hmid
      rw [Code.eval_const] at hs
      exact Part.mem_some_iff.1 hs
    omega

/-- Unconditional **Exponential Product-to-Sum Separation (`cegis_exponential_separation`)** on
real `Nat.Partrec.Code` verifiers: for every evolution exponent `m`, forward `delayCode (2 ^ m)`
verification incurs `searchCost ≥ 2 ^ m`, whereas constant-cost CEGIS (`Code.zero` verifiers)
spends a fixed `O(1)` fuel independent of `m` (strictly smaller for all `m ≥ 4`). -/
theorem cegis_exponential_separation :
    let vSpore := Code.zero
    let vCompat := Code.zero
    let vFwd := fun m : ℕ => delayCode (2 ^ m)
    (∀ m : ℕ, 2 ^ m ≤ searchCost gamma (codeTask (vFwd m) 0)) ∧
      cegisCost vSpore vCompat 0 0 < 16 ∧
      ∀ m ≥ 4, cegisCost vSpore vCompat 0 0 < searchCost gamma (codeTask (vFwd m) 0) := by
  intro vSpore vCompat vFwd
  have h0_code : Denumerable.ofNat Code 0 = Code.zero := ofNat_encode Code.zero
  have hok_zero : (codeTask Code.zero 0).ok 0 1 := by
    refine ⟨0, ?_, ?_⟩
    · rw [h0_code]
      simp [Code.evaln, Bind.bind, Pure.pure]
    · have hp00 : Nat.pair 0 0 = 0 := by decide
      rw [hp00]
      simp [Code.evaln, Bind.bind, Pure.pure]
  have hcegis_lt : cegisCost vSpore vCompat 0 0 < 16 := by
    have h1 : searchCost gamma (codeTask Code.zero 0) < 4 * 2 ^ gammaLen 0 * 1 :=
      levin_codeTask hok_zero (by decide)
    have hg0 : gammaLen 0 = 1 := by simp [gammaLen]
    rw [hg0] at h1
    have h2 : searchCost gamma (codeTask Code.zero (Nat.pair 0 0)) < 4 * 2 ^ gammaLen 0 * 1 := by
      have hp00 : Nat.pair 0 0 = 0 := by decide
      rw [hp00]
      exact levin_codeTask hok_zero (by decide)
    rw [hg0] at h2
    norm_num at h1 h2
    dsimp only [vSpore, vCompat, cegisCost]
    omega
  have hfwd_ge : ∀ m : ℕ, 2 ^ m ≤ searchCost gamma (codeTask (vFwd m) 0) := by
    intro m
    have hsol : ∃ n b, (codeTask (vFwd m) 0).ok n b :=
      codeTask_solvable_iff.2 ⟨0, by rw [eval_delayCode]; exact Part.mem_some 0⟩
    have hlen : ∀ n b, (codeTask (vFwd m) 0).ok n b → 1 ≤ gammaLen n := by
      intro n _ _; unfold gammaLen; omega
    have htime : ∀ y b, 0 ∈ Code.evaln b (vFwd m) (Nat.pair 0 y) → 2 ^ m ≤ b :=
      fun _ _ hv => (lt_of_mem_evaln_delayCode hv).le
    simpa using path_locked_searchCost_ge (L := 1) le_rfl hsol hlen htime
  refine ⟨hfwd_ge, hcegis_lt, fun m hm => ?_⟩
  have h16 : 16 ≤ 2 ^ m := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  exact lt_of_lt_of_le hcegis_lt (h16.trans (hfwd_ge m))

/-! ### 4. Real `Code.evaln` Stream Explanations & Asymptotic Physics Takeover -/

/-- Longest contiguous initial prefix of `some` values in a list of optional symbols. -/
def takeSomePrefix {α : Type*} : List (Option α) → List α
  | [] => []
  | none :: _ => []
  | some a :: xs => a :: takeSomePrefix xs

theorem takeSomePrefix_mono {α : Type*} :
    ∀ (l₁ l₂ : List (Option α)), l₁.length ≤ l₂.length →
      (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length) (a : α),
        l₁[i] = some a → l₂[i] = some a) →
      takeSomePrefix l₁ <+: takeSomePrefix l₂
  | [], _, _, _ => List.nil_prefix
  | none :: _, _, _, _ => List.nil_prefix
  | some a :: xs, [], hlen, _ => by simp at hlen
  | some a :: xs, b :: ys, hlen, hpt => by
    have hb : b = some a := hpt 0 (by simp) (by simp) a rfl
    subst hb
    rw [takeSomePrefix, takeSomePrefix, List.cons_prefix_cons]
    refine ⟨rfl, takeSomePrefix_mono xs ys (by simpa using hlen) ?_⟩
    intro i h₁ h₂ c hc
    exact hpt (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂) c hc

/-- Step-bounded monotone stream output generated by `c : Code` at `Code.evaln` fuel `k`. -/
def codeStreamOut (α : Type) [Primcodable α] (c : Code) (k : ℕ) : List α :=
  takeSomePrefix ((List.range k).map fun s => (Code.evaln k c s).bind (decode₂ α))

/-- **Real `Nat.Partrec.Code.evaln`-backed `Selection.Explanation`**, replacing `Explanation.ofTime`
with genuine monotone step-bounded execution and prefix-free Polish code lengths `codeLen c`. -/
def ofPartrecCode (α : Type) [Primcodable α] (c : Code) : Explanation α where
  len := codeLen c
  out := codeStreamOut α c
  mono {k k'} hkk := by
    unfold codeStreamOut
    refine takeSomePrefix_mono _ _ (by simp [hkk]) ?_
    intro i h₁ h₂ a ha
    simp only [List.getElem_map, List.getElem_range, Option.bind_eq_some_iff] at ha ⊢
    obtain ⟨v, hv, hdec⟩ := ha
    exact ⟨v, Code.evaln_mono hkk hv, hdec⟩

/-- Schmidhuber's speed prior over *all* `ofPartrecCode α` explanations is bounded by
`2 · 2^{-Kt(h)}` via `codeProgramSpace` (Kraft proved, zero `Explanation.ofTime` stubs). -/
theorem mixS_ofPartrecCode_le (α : Type) [Primcodable α] (h : List α) :
    mixS (ofPartrecCode α) h ≤
      2 * twoPowNeg (kt codeProgramSpace (outputTask (ofPartrecCode α) h)) :=
  mixS_le_two_mul_twoPowNeg_kt (ofPartrecCode α) codeProgramSpace (fun _ => rfl) h

private theorem takeSomePrefix_map_some {α : Type*} (l : List α) :
    takeSomePrefix (l.map Option.some) = l := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp [takeSomePrefix, ih]

/-- **Non-vacuity of `ofPartrecCode`**: the constant-size 3-bit program `Code.zero` produces the
arbitrarily long stream `List.replicate m 0` in linear `Code.evaln` fuel `m + 1`. -/
theorem produces_ofPartrecCode_zero (m : ℕ) :
    (ofPartrecCode ℕ Code.zero).Produces (List.replicate m 0) := by
  refine ⟨m + 1, ?_⟩
  change List.replicate m 0 <+: codeStreamOut ℕ Code.zero (m + 1)
  unfold codeStreamOut
  have hmap : ((List.range (m + 1)).map fun s =>
      (Code.evaln (m + 1) Code.zero s).bind (decode₂ ℕ)) =
      (List.replicate (m + 1) 0).map Option.some := by
    rw [List.map_replicate]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    have hi : i ≤ m := by simp at h₁; omega
    have hev : Code.evaln (m + 1) Code.zero i = some 0 := by simp [Code.evaln, hi]
    rw [hev]
    rfl
  rw [hmap, takeSomePrefix_map_some]
  exact ⟨[0], List.replicate_succ'.symm⟩

/-- Polynomial ceiling-log bound: `⌈log₂ (C * (n + 1) ^ deg)⌉ ≤ ⌈log₂ C⌉ + deg * ⌈log₂ (n + 1)⌉`. -/
theorem clog_poly_le (C deg n : ℕ) :
    Nat.clog 2 (C * (n + 1) ^ deg) ≤ Nat.clog 2 C + deg * Nat.clog 2 (n + 1) := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), pow_add, mul_comm deg, pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (b := 2) (by norm_num) C)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) (n + 1)) deg)

/-- **Asymptotic Stream-Length Physics Takeover under `Kt` (`physics_takeover_kt`)**:
let `eP` be a fixed-size physics-plus-locator explanation producing observation prefixes `hs n` in
runtime `tP n`, and let `eMock n` be a sequence of shallow mock generators whose description length
outgrows `⌈log₂ (tP n)⌉` as `n → ∞`. Then `eP` eventually strictly dominates `eMock n` under
`weightKt`, and their `Kt`-weight ratio tends to `0`. -/
theorem physics_takeover_kt {α : Type*} (eP : Explanation α) (eMock : ℕ → Explanation α)
    (hs : ℕ → List α) (tP : ℕ → ℕ)
    (hP_prod : ∀ n, eP.Produces (hs n))
    (hP_time : ∀ n, eP.time (hs n) ≤ tP n)
    (hMock_prod : ∀ n, (eMock n).Produces (hs n))
    (hgap : Tendsto (fun n => (eMock n).len - Nat.clog 2 (tP n)) atTop atTop) :
    (∀ᶠ n in atTop, weightKt (eMock n) (hs n) < weightKt eP (hs n)) ∧
      Tendsto (fun n => weightKt (eMock n) (hs n) / weightKt eP (hs n)) atTop (𝓝 0) := by
  constructor
  · filter_upwards [hgap.eventually_ge_atTop (eP.len + 1)] with n hn
    rw [weightKt_lt_iff (hP_prod n) (hMock_prod n)]
    have hcl : Nat.clog 2 (eP.time (hs n)) ≤ Nat.clog 2 (tP n) :=
      Nat.clog_mono_right 2 (hP_time n)
    omega
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (2⁻¹ : ℝ≥0∞) ^ d < ε :=
      ENNReal.exists_inv_two_pow_lt hε.ne'
    filter_upwards [hgap.eventually_ge_atTop (eP.len + d + 1)] with n hn
    have hcl : Nat.clog 2 (eP.time (hs n)) ≤ Nat.clog 2 (tP n) :=
      Nat.clog_mono_right 2 (hP_time n)
    have hexp : eP.len + Nat.clog 2 (eP.time (hs n)) + d ≤
        (eMock n).len + Nat.clog 2 ((eMock n).time (hs n)) := by omega
    classical
    rw [weightKt, weightKt, ite_eq_left (hMock_prod n), ite_eq_left (hP_prod n)]
    have hpow : (2⁻¹ : ℝ≥0∞) ^ ((eMock n).len + Nat.clog 2 ((eMock n).time (hs n))) ≤
        (2⁻¹ : ℝ≥0∞) ^ (eP.len + Nat.clog 2 (eP.time (hs n)) + d) :=
      pow_le_pow_right_of_le_one' (by norm_num) hexp
    refine (ENNReal.div_le_div_right hpow _).trans ?_
    rw [pow_add, mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]
    exact hd.le

/-- **Asymptotic Stream-Length Physics Takeover under Schmidhuber's `SpeedPrior`
(`physics_takeover_speedPrior`)**: in any family of explanations `E n` containing a fixed-length
polynomial-time physical law `eP = E n jP` (`time ≤ C * (n + 1) ^ deg`) and a mock generator
`E n jMock` whose description length `(E n jMock).len - deg * ⌈log₂ (n + 1)⌉ → ∞`, the mock
generator's speed-prior posterior `famPostS (E n) jMock (hs n)` converges to `0` as `n → ∞`. -/
theorem physics_takeover_speedPrior {α ι : Type*} (E : ℕ → ι → Explanation α)
    (jP jMock : ι) (hs : ℕ → List α) (ℓP C deg : ℕ)
    (hP_len : ∀ n, (E n jP).len ≤ ℓP)
    (hP_prod : ∀ n, (E n jP).Produces (hs n))
    (hP_poly : ∀ n, (E n jP).time (hs n) ≤ C * (n + 1) ^ deg)
    (hMock_prod : ∀ n, (E n jMock).Produces (hs n))
    (hMock_grow : Tendsto (fun n => 2 * (E n jMock).len - deg * Nat.clog 2 (n + 1)) atTop atTop) :
    (∀ᶠ n in atTop, weightS (E n jMock) (hs n) < weightS (E n jP) (hs n)) ∧
      Tendsto (fun n => famPostS (E n) jMock (hs n)) atTop (𝓝 0) := by
  have hbound : ∀ d : ℕ, ∀ᶠ n in atTop,
      2 * (E n jP).len + Nat.clog 2 ((E n jP).time (hs n)) + d ≤
        2 * (E n jMock).len + Nat.clog 2 ((E n jMock).time (hs n)) := by
    intro d
    filter_upwards [hMock_grow.eventually_ge_atTop (2 * ℓP + Nat.clog 2 C + d + 1)] with n hn
    have hcl : Nat.clog 2 ((E n jP).time (hs n)) ≤ Nat.clog 2 C + deg * Nat.clog 2 (n + 1) :=
      (Nat.clog_mono_right 2 (hP_poly n)).trans (clog_poly_le C deg n)
    have hlen := hP_len n
    omega
  refine ⟨?_, ?_⟩
  · filter_upwards [hbound 1] with n hn
    rw [weightS_lt_iff (hP_prod n) (hMock_prod n)]
    omega
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (2⁻¹ : ℝ≥0∞) ^ d < ε :=
      ENNReal.exists_inv_two_pow_lt hε.ne'
    filter_upwards [hbound d] with n hn
    exact (famPostS_le (E n) jP jMock (hP_prod n) (hMock_prod n) hn).trans hd.le

/-! ### 5. Latching Consequencers (`Consequencer`) -/

section Latching

/-- Finite-state discrete-time Markov chain on `State`. -/
structure MarkovChain (State : Type*) [Fintype State] where
  trans : State → State → ℝ
  nonneg : ∀ x y, 0 ≤ trans x y
  row_sum : ∀ x, ∑ y, trans x y = 1

namespace MarkovChain

variable {State : Type*} [Fintype State] [DecidableEq State]

/-- `k`-step transition probability `P^k(x, y)` via Chapman–Kolmogorov iteration. -/
def stepPow (M : MarkovChain State) : ℕ → State → State → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z : State, stepPow M k x z * M.trans z y

theorem stepPow_nonneg (M : MarkovChain State) : ∀ (k : ℕ) (x y : State), 0 ≤ M.stepPow k x y
  | 0, x, y => by unfold stepPow; split_ifs <;> norm_num
  | k + 1, x, y => Finset.sum_nonneg fun z _ =>
      mul_nonneg (stepPow_nonneg M k x z) (M.nonneg z y)

theorem sum_stepPow_eq_one (M : MarkovChain State) :
    ∀ (k : ℕ) (x : State), ∑ y : State, M.stepPow k x y = 1
  | 0, x => by simp [stepPow]
  | k + 1, x => by
      unfold stepPow
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, M.row_sum, mul_one]
      exact sum_stepPow_eq_one M k x

end MarkovChain

/-- **Latching Consequencer**: a strict coarse-graining `proj : State → Latch`
(`|Latch| < |State|`) of a Markov chain whose macro-states ("latches") persist with per-step
probability at least `1 - eps` from every underlying micro-state `x`. -/
structure Consequencer (State Latch : Type*) [Fintype State] [Fintype Latch]
    [DecidableEq State] [DecidableEq Latch] where
  chain : MarkovChain State
  proj : State → Latch
  coarse : Fintype.card Latch < Fintype.card State
  eps : ℝ
  eps_nonneg : 0 ≤ eps
  eps_le_one : eps ≤ 1
  persist : ∀ x : State,
    1 - eps ≤ ∑ y ∈ univ.filter (fun y => proj y = proj x), chain.trans x y

variable {State Latch : Type*} [Fintype State] [Fintype Latch]
  [DecidableEq State] [DecidableEq Latch]

/-- **Multi-step metastable retention (`consequencer_retention_pow`)**: starting from any
micro-state `x`, the coarse-grained latch `proj x` is retained after `k` steps with probability at
least `(1 - eps)^k`. -/
theorem consequencer_retention_pow (C : Consequencer State Latch) (k : ℕ) (x : State) :
    (1 - C.eps) ^ k ≤ ∑ y ∈ univ.filter (fun y => C.proj y = C.proj x), C.chain.stepPow k x y := by
  induction k with
  | zero =>
    have hx : x ∈ univ.filter (fun y => C.proj y = C.proj x) := by simp
    simp [MarkovChain.stepPow, Finset.sum_ite_eq, hx]
  | succ k ih =>
    have h1m : 0 ≤ 1 - C.eps := sub_nonneg.2 C.eps_le_one
    set B := univ.filter fun y : State => C.proj y = C.proj x
    calc (1 - C.eps) ^ (k + 1)
        = (1 - C.eps) ^ k * (1 - C.eps) := pow_succ _ _
      _ ≤ (∑ z ∈ B, C.chain.stepPow k x z) * (1 - C.eps) :=
          mul_le_mul_of_nonneg_right ih h1m
      _ = ∑ z ∈ B, C.chain.stepPow k x z * (1 - C.eps) := Finset.sum_mul _ _ _
      _ ≤ ∑ z ∈ B, C.chain.stepPow k x z * (∑ y ∈ B, C.chain.trans z y) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hproj : C.proj z = C.proj x := (Finset.mem_filter.1 hz).2
          have hB_eq : B = univ.filter (fun y => C.proj y = C.proj z) := by
            ext y; simp [B, hproj]
          rw [hB_eq]
          exact mul_le_mul_of_nonneg_left (C.persist z) (C.chain.stepPow_nonneg k x z)
      _ ≤ ∑ z : State, C.chain.stepPow k x z * (∑ y ∈ B, C.chain.trans z y) :=
          Finset.sum_le_univ_sum_of_nonneg fun z =>
            mul_nonneg (C.chain.stepPow_nonneg k x z)
              (Finset.sum_nonneg fun y _ => C.chain.nonneg z y)
      _ = ∑ y ∈ B, C.chain.stepPow (k + 1) x y := by
          have hstep : ∀ y, C.chain.stepPow (k + 1) x y =
              ∑ z, C.chain.stepPow k x z * C.chain.trans z y := fun _ => rfl
          simp_rw [hstep, Finset.mul_sum]
          rw [Finset.sum_comm]

/-- **Predictive Total-Variation Separation (`consequencer_tv_separation`)**:
any two micro-states `x₁, x₂` in distinct latches (`proj x₁ ≠ proj x₂`) induce `k`-step future
micro-state distributions separated in total variation distance by at least `2(1 - eps)^k - 1`. -/
theorem consequencer_tv_separation (C : Consequencer State Latch) {x₁ x₂ : State}
    (hne : C.proj x₁ ≠ C.proj x₂) (k : ℕ) :
    2 * (1 - C.eps) ^ k - 1 ≤
      (1 / 2 : ℝ) * ∑ y : State, |C.chain.stepPow k x₁ y - C.chain.stepPow k x₂ y| := by
  set B₁ := univ.filter fun y : State => C.proj y = C.proj x₁
  set B₁c := univ.filter fun y : State => ¬ C.proj y = C.proj x₁
  set B₂ := univ.filter fun y : State => C.proj y = C.proj x₂
  have hret₁ : (1 - C.eps) ^ k ≤ ∑ y ∈ B₁, C.chain.stepPow k x₁ y :=
    consequencer_retention_pow C k x₁
  have hret₂ : (1 - C.eps) ^ k ≤ ∑ y ∈ B₂, C.chain.stepPow k x₂ y :=
    consequencer_retention_pow C k x₂
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_filter]
    intro y _ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hsum₂_le : ∑ y ∈ B₁, C.chain.stepPow k x₂ y + ∑ y ∈ B₂, C.chain.stepPow k x₂ y ≤ 1 := by
    rw [← Finset.sum_union hdisj, ← C.chain.sum_stepPow_eq_one k x₂]
    exact Finset.sum_le_univ_sum_of_nonneg fun y => C.chain.stepPow_nonneg k x₂ y
  have hsplit_abs :
      ∑ y : State, |C.chain.stepPow k x₁ y - C.chain.stepPow k x₂ y| =
        ∑ y ∈ B₁, |C.chain.stepPow k x₁ y - C.chain.stepPow k x₂ y| +
          ∑ y ∈ B₁c, |C.chain.stepPow k x₁ y - C.chain.stepPow k x₂ y| :=
    (Finset.sum_filter_add_sum_filter_not univ _ _).symm
  have hsplit_1 := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset State))
    (p := fun y => C.proj y = C.proj x₁) (C.chain.stepPow k x₁)
  rw [C.chain.sum_stepPow_eq_one k x₁] at hsplit_1
  change (∑ y ∈ B₁, C.chain.stepPow k x₁ y) + (∑ y ∈ B₁c, C.chain.stepPow k x₁ y) = 1 at hsplit_1
  have hsplit_2 := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset State))
    (p := fun y => C.proj y = C.proj x₁) (C.chain.stepPow k x₂)
  rw [C.chain.sum_stepPow_eq_one k x₂] at hsplit_2
  change (∑ y ∈ B₁, C.chain.stepPow k x₂ y) + (∑ y ∈ B₁c, C.chain.stepPow k x₂ y) = 1 at hsplit_2
  have hB₁_ge : ∑ y ∈ B₁, C.chain.stepPow k x₁ y - ∑ y ∈ B₁, C.chain.stepPow k x₂ y ≤
      ∑ y ∈ B₁, |C.chain.stepPow k x₁ y - C.chain.stepPow k x₂ y| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun y _ => le_abs_self _
  have hB₁c_ge : ∑ y ∈ B₁c, C.chain.stepPow k x₂ y - ∑ y ∈ B₁c, C.chain.stepPow k x₁ y ≤
      ∑ y ∈ B₁c, |C.chain.stepPow k x₁ y - C.chain.stepPow k x₂ y| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun y _ => neg_sub (C.chain.stepPow k x₁ y) _ ▸ neg_le_abs _
  linarith

/-- First marginal of a joint distribution on `α × β`. -/
noncomputable def fstMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) (a : α) :
    ℝ :=
  ∑ b : β, XY.pmf (a, b)

/-- Second marginal of a joint distribution on `α × β`. -/
noncomputable def sndMarginal {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) (b : β) :
    ℝ :=
  ∑ a : α, XY.pmf (a, b)

/-- Mutual information `I(X ; Y)` in bits for a finite joint distribution `XY`. -/
noncomputable def mutualInfo2 {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) : ℝ :=
  ∑ ab : α × β, XY.pmf ab * Real.logb 2 (XY.pmf ab / (fstMarginal XY ab.1 * sndMarginal XY ab.2))

theorem mutualInfo2_nonneg {α β : Type*} [Fintype α] [Fintype β] (XY : Dist (α × β)) :
    0 ≤ mutualInfo2 XY := by
  let q : α × β → ℝ := fun ab => fstMarginal XY ab.1 * sndMarginal XY ab.2
  have hq0 : ∀ ab, 0 ≤ q ab := fun ab =>
    mul_nonneg (Finset.sum_nonneg fun b _ => XY.nonneg (ab.1, b))
      (Finset.sum_nonneg fun a _ => XY.nonneg (a, ab.2))
  have hq1 : ∑ ab : α × β, q ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [q, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ a : α, fstMarginal XY a = 1 := by
      unfold fstMarginal; rw [← Fintype.sum_prod_type, XY.sum_eq_one]
    have h2 : ∑ b : β, sndMarginal XY b = 1 := by
      unfold sndMarginal; rw [Finset.sum_comm, ← Fintype.sum_prod_type, XY.sum_eq_one]
    rw [h1, h2, mul_one]
  have hpq : ∀ ab : α × β, 0 < XY.pmf ab → 0 < q ab := by
    intro ⟨a, b⟩ hpos
    have ha : XY.pmf (a, b) ≤ fstMarginal XY a :=
      Finset.single_le_sum (fun b' _ => XY.nonneg (a, b')) (Finset.mem_univ b)
    have hb : XY.pmf (a, b) ≤ sndMarginal XY b :=
      Finset.single_le_sum (fun a' _ => XY.nonneg (a', b)) (Finset.mem_univ a)
    exact mul_pos (lt_of_lt_of_le hpos ha) (lt_of_lt_of_le hpos hb)
  exact klDiv2_nonneg XY hq0 hq1.le hpq

/-- Joint latch distribution `(B_0, B_k)` when `B_0` is drawn uniformly over `Latch` via section
`rep : Latch → State` (`proj (rep b) = b`) and evolved for `k` Markov steps. -/
noncomputable def jointLatchDist [Nonempty Latch] (C : Consequencer State Latch)
    (rep : Latch → State) (k : ℕ) : Dist (Latch × Latch) where
  pmf bb := (1 / (Fintype.card Latch : ℝ)) *
    ∑ y ∈ univ.filter (fun y => C.proj y = bb.2), C.chain.stepPow k (rep bb.1) y
  nonneg bb := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => C.chain.stepPow_nonneg k (rep bb.1) y)
  sum_eq_one := by
    have hm : (0 : ℝ) < Fintype.card Latch := Nat.cast_pos.2 Fintype.card_pos
    rw [Fintype.sum_prod_type]
    have hrow : ∀ b₁ : Latch,
        ∑ b₂ : Latch, (1 / (Fintype.card Latch : ℝ)) *
            (∑ y ∈ univ.filter (fun y => C.proj y = b₂), C.chain.stepPow k (rep b₁) y) =
          1 / (Fintype.card Latch : ℝ) := by
      intro b₁
      rw [← Finset.mul_sum,
        Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := C.proj)
          (fun _ _ => Finset.mem_univ _),
        C.chain.sum_stepPow_eq_one k (rep b₁), mul_one]
    simp_rw [hrow, Finset.sum_const, card_univ, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ hm.ne']

/-- **Predictive Mutual-Information Retention (`consequencer_mutualInfo_ge`)**:
whenever `(1 - eps)^k ≥ 1 / |Latch|`, the `k`-step coarse-grained latch channel retains at least
`(2 / log 2) * ((1 - eps)^k - 1 / |Latch|)^2` bits of mutual information `I(B_0 ; B_k)`. -/
theorem consequencer_mutualInfo_ge [Nonempty Latch] (C : Consequencer State Latch)
    (rep : Latch → State) (hrep : ∀ b, C.proj (rep b) = b) (k : ℕ)
    (habove : 1 / (Fintype.card Latch : ℝ) ≤ (1 - C.eps) ^ k) :
    (2 / Real.log 2) * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 ≤
      mutualInfo2 (jointLatchDist C rep k) := by
  set XY := jointLatchDist C rep k
  let q : Latch × Latch → ℝ := fun bb => fstMarginal XY bb.1 * sndMarginal XY bb.2
  have hm_pos : (0 : ℝ) < Fintype.card Latch := Nat.cast_pos.2 Fintype.card_pos
  have hfst : ∀ b₁ : Latch, fstMarginal XY b₁ = 1 / (Fintype.card Latch : ℝ) := by
    intro b₁
    unfold fstMarginal
    dsimp [XY, jointLatchDist]
    rw [← Finset.mul_sum,
      Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := C.proj)
        (fun _ _ => Finset.mem_univ _),
      C.chain.sum_stepPow_eq_one k (rep b₁), mul_one]
  have hsnd_sum : ∑ b₂ : Latch, sndMarginal XY b₂ = 1 := by
    unfold sndMarginal
    rw [Finset.sum_comm, ← Fintype.sum_prod_type, XY.sum_eq_one]
  have hq0 : ∀ bb, 0 ≤ q bb := fun bb =>
    mul_nonneg (Finset.sum_nonneg fun b _ => XY.nonneg (bb.1, b))
      (Finset.sum_nonneg fun a _ => XY.nonneg (a, bb.2))
  have hfst_sum : ∑ b₁ : Latch, fstMarginal XY b₁ = 1 := by
    unfold fstMarginal
    rw [← Fintype.sum_prod_type, XY.sum_eq_one]
  have hq1 : ∑ bb : Latch × Latch, q bb = 1 := by
    change ∑ bb : Latch × Latch, fstMarginal XY bb.1 * sndMarginal XY bb.2 = 1
    rw [Fintype.sum_prod_type]
    dsimp only
    trans (∑ a : Latch, fstMarginal XY a) * (∑ b : Latch, sndMarginal XY b)
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    · rw [hfst_sum, hsnd_sum, mul_one]
  have hpq : ∀ bb : Latch × Latch, 0 < XY.pmf bb → 0 < q bb := by
    intro ⟨a, b⟩ hpos
    have ha : XY.pmf (a, b) ≤ fstMarginal XY a :=
      Finset.single_le_sum (fun b' _ => XY.nonneg (a, b')) (Finset.mem_univ b)
    have hb : XY.pmf (a, b) ≤ sndMarginal XY b :=
      Finset.single_le_sum (fun a' _ => XY.nonneg (a', b)) (Finset.mem_univ a)
    exact mul_pos (lt_of_lt_of_le hpos ha) (lt_of_lt_of_le hpos hb)
  have hpinsker := SOA.Solomonoff.sq_sum_abs_sub_le_two_mul_sum_mul_log
    XY.nonneg XY.sum_eq_one hq0 hq1.le hpq
  set D : Finset (Latch × Latch) := univ.filter fun bb => bb.1 = bb.2
  set Dc : Finset (Latch × Latch) := univ.filter fun bb => ¬ bb.1 = bb.2
  have hPD_ge : (1 - C.eps) ^ k ≤ ∑ bb ∈ D, XY.pmf bb := by
    have hbij : ∑ bb ∈ D, XY.pmf bb = ∑ b : Latch, XY.pmf (b, b) := by
      refine (Finset.sum_bij (fun b (_ : b ∈ univ) => (b, b)) ?_ ?_ ?_ ?_).symm
      · intro b _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · intro b₁ _ b₂ _ h; exact (Prod.mk.inj h).1
      · rintro ⟨b₁, b₂⟩ hD
        have heq : b₁ = b₂ := (Finset.mem_filter.1 hD).2
        subst heq; exact ⟨b₁, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    calc (1 - C.eps) ^ k
        = ∑ _b : Latch, (1 / (Fintype.card Latch : ℝ)) * (1 - C.eps) ^ k := by
            rw [Finset.sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, one_div,
              mul_inv_cancel₀ hm_pos.ne', one_mul]
      _ ≤ ∑ b : Latch, XY.pmf (b, b) := by
            refine Finset.sum_le_sum fun b _ => ?_
            dsimp [XY, jointLatchDist]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hret := consequencer_retention_pow C k (rep b)
            rwa [hrep b] at hret
  have hQD_eq : ∑ bb ∈ D, q bb = 1 / (Fintype.card Latch : ℝ) := by
    have hbij : ∑ bb ∈ D, q bb = ∑ b : Latch, q (b, b) := by
      refine (Finset.sum_bij (fun b (_ : b ∈ univ) => (b, b)) ?_ ?_ ?_ ?_).symm
      · intro b _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      · intro b₁ _ b₂ _ h; exact (Prod.mk.inj h).1
      · rintro ⟨b₁, b₂⟩ hD
        have heq : b₁ = b₂ := (Finset.mem_filter.1 hD).2
        subst heq; exact ⟨b₁, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    change ∑ b : Latch, fstMarginal XY b * sndMarginal XY b = 1 / (Fintype.card Latch : ℝ)
    simp_rw [hfst]
    rw [← Finset.mul_sum, hsnd_sum, mul_one]
  have hsplit_P := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Latch × Latch)))
    (p := fun bb => bb.1 = bb.2) XY.pmf
  rw [XY.sum_eq_one] at hsplit_P
  change (∑ bb ∈ D, XY.pmf bb) + (∑ bb ∈ Dc, XY.pmf bb) = 1 at hsplit_P
  have hsplit_Q := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Latch × Latch)))
    (p := fun bb => bb.1 = bb.2) q
  rw [hq1] at hsplit_Q
  change (∑ bb ∈ D, q bb) + (∑ bb ∈ Dc, q bb) = 1 at hsplit_Q
  have hsplit_abs := (Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Latch × Latch)))
    (p := fun bb => bb.1 = bb.2) (fun bb => |XY.pmf bb - q bb|)).symm
  change ∑ bb, |XY.pmf bb - q bb| =
    (∑ bb ∈ D, |XY.pmf bb - q bb|) + (∑ bb ∈ Dc, |XY.pmf bb - q bb|) at hsplit_abs
  have hD_diff : ∑ bb ∈ D, XY.pmf bb - ∑ bb ∈ D, q bb ≤ ∑ bb ∈ D, |XY.pmf bb - q bb| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun bb _ => le_abs_self _
  have hDc_diff : ∑ bb ∈ Dc, q bb - ∑ bb ∈ Dc, XY.pmf bb ≤ ∑ bb ∈ Dc, |XY.pmf bb - q bb| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun bb _ => neg_sub (XY.pmf bb) (q bb) ▸ neg_le_abs _
  have hl1_ge : 2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ≤
      ∑ bb : Latch × Latch, |XY.pmf bb - q bb| := by linarith
  have hsq : 4 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 ≤
      (∑ bb : Latch × Latch, |XY.pmf bb - q bb|) ^ 2 := by
    have hnonneg : 0 ≤ 2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) := by linarith
    calc 4 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2
        = (2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ))) ^ 2 := by ring
      _ ≤ (∑ bb : Latch × Latch, |XY.pmf bb - q bb|) ^ 2 :=
          pow_le_pow_left₀ hnonneg hl1_ge 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmi_eq : mutualInfo2 XY =
      (∑ bb : Latch × Latch, XY.pmf bb * Real.log (XY.pmf bb / q bb)) / Real.log 2 := by
    unfold mutualInfo2
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun bb _ => ?_
    simp only [Real.logb]; ring
  rw [hmi_eq, le_div_iff₀ hlog2]
  have hchain : 4 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 ≤
      2 * ∑ bb : Latch × Latch, XY.pmf bb * Real.log (XY.pmf bb / q bb) :=
    hsq.trans hpinsker
  have hlhs : 2 / Real.log 2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 * Real.log 2 =
      2 * ((1 - C.eps) ^ k - 1 / (Fintype.card Latch : ℝ)) ^ 2 := by
    field_simp
  linarith

/-! #### Concrete Non-Vacuity & Sharpness Witnesses for `Consequencer` -/

/-- Concrete 4-state, 2-latch metastable Markov chain (`{0, 1} ↦ false`, `{2, 3} ↦ true`, intra-
latch transition `9/20` per peer state, cross-latch leakage `1/20` per state, so `eps = 1/10`). -/
noncomputable def fourStateConsequencer : Consequencer (Fin 4) Bool where
  proj s := decide (2 ≤ s.val)
  coarse := by decide
  eps := 1 / 10
  eps_nonneg := by norm_num
  eps_le_one := by norm_num
  chain :=
    { trans := fun x y =>
        if decide (2 ≤ x.val) = decide (2 ≤ y.val) then (9 / 20 : ℝ) else (1 / 20 : ℝ)
      nonneg := fun x y => by split_ifs <;> norm_num
      row_sum := fun x => by
        rw [Fin.sum_univ_four]
        fin_cases x <;> norm_num }
  persist x := by
    rw [Finset.sum_filter, Fin.sum_univ_four]
    fin_cases x <;> norm_num

/-- **Non-vacuity**: after `k = 3` steps, `fourStateConsequencer` retains strictly positive
total-variation separation (`≥ 2 * (9/10)^3 - 1 = 229/500 > 0`) and strictly positive mutual
information `I(B_0 ; B_3) > 0`. -/
theorem fourStateConsequencer_positive_retention :
    let rep : Bool → Fin 4 := fun b => if b then 2 else 0
    (0 : ℝ) < (1 / 2 : ℝ) * ∑ y : Fin 4,
        |fourStateConsequencer.chain.stepPow 3 0 y -
          fourStateConsequencer.chain.stepPow 3 2 y| ∧
      0 < mutualInfo2 (jointLatchDist fourStateConsequencer rep 3) := by
  intro rep
  have htv := consequencer_tv_separation fourStateConsequencer (x₁ := 0) (x₂ := 2)
    (by decide) 3
  have heps : fourStateConsequencer.eps = 1 / 10 := rfl
  rw [heps] at htv
  have hrep : ∀ b : Bool, fourStateConsequencer.proj (rep b) = b := by
    intro b; cases b <;> rfl
  have habove : 1 / (Fintype.card Bool : ℝ) ≤ (1 - fourStateConsequencer.eps) ^ 3 := by
    rw [Fintype.card_bool, heps]; norm_num
  have hmi := consequencer_mutualInfo_ge fourStateConsequencer rep hrep 3 habove
  have hpos_mi : (0 : ℝ) < (2 / Real.log 2) *
      ((1 - fourStateConsequencer.eps) ^ 3 - 1 / (Fintype.card Bool : ℝ)) ^ 2 := by
    rw [Fintype.card_bool, heps]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact ⟨by linarith, lt_of_lt_of_le hpos_mi hmi⟩

/-- **Sharpness Test (`eps = 1 / 2` uniform reset)**: a 4-state, 2-latch chain that resets to the
uniform distribution in 1 step satisfies `persist` with `eps = 1 / 2`, yet has *zero* 1-step total-
variation separation (`2(1 - 1/2)^1 - 1 = 0` is tight!) and *zero* mutual information `I(B_0 ; B_1)`. -/
noncomputable def uniformResetConsequencer : Consequencer (Fin 4) Bool where
  proj s := decide (2 ≤ s.val)
  coarse := by decide
  eps := 1 / 2
  eps_nonneg := by norm_num
  eps_le_one := by norm_num
  chain :=
    { trans := fun _ _ => (1 / 4 : ℝ)
      nonneg := fun _ _ => by norm_num
      row_sum := fun _ => by rw [Fin.sum_univ_four]; norm_num }
  persist x := by
    rw [Finset.sum_filter, Fin.sum_univ_four]
    fin_cases x <;> norm_num

theorem uniformResetConsequencer_zero_info :
    let rep : Bool → Fin 4 := fun b => if b then 2 else 0
    (∑ y : Fin 4,
        |uniformResetConsequencer.chain.stepPow 1 0 y -
          uniformResetConsequencer.chain.stepPow 1 2 y| = 0) ∧
      mutualInfo2 (jointLatchDist uniformResetConsequencer rep 1) = 0 := by
  intro rep
  have hstep1 : ∀ (x y : Fin 4), uniformResetConsequencer.chain.stepPow 1 x y = 1 / 4 := by
    intro x y
    rw [MarkovChain.stepPow]
    simp [MarkovChain.stepPow, uniformResetConsequencer]
  constructor
  · simp [hstep1]
  · set XY := jointLatchDist uniformResetConsequencer rep 1
    have hpmf : ∀ bb : Bool × Bool, XY.pmf bb = 1 / 4 := by
      rintro ⟨b₁, b₂⟩
      change (1 / (Fintype.card Bool : ℝ)) *
        (∑ y ∈ univ.filter (fun y => uniformResetConsequencer.proj y = b₂),
          uniformResetConsequencer.chain.stepPow 1 (rep b₁) y) = 1 / 4
      rw [Fintype.card_bool]
      simp_rw [hstep1]
      have hcard : (univ.filter fun y : Fin 4 =>
          uniformResetConsequencer.proj y = b₂).card = 2 := by
        cases b₂ <;> decide
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    have hfst : ∀ b₁ : Bool, fstMarginal XY b₁ = 1 / 2 := by
      intro b₁; unfold fstMarginal; rw [Fintype.sum_bool, hpmf, hpmf]; norm_num
    have hsnd : ∀ b₂ : Bool, sndMarginal XY b₂ = 1 / 2 := by
      intro b₂; unfold sndMarginal; rw [Fintype.sum_bool, hpmf, hpmf]; norm_num
    unfold mutualInfo2
    refine Finset.sum_eq_zero fun bb _ => ?_
    rw [hpmf, hfst, hsnd]
    norm_num

end Latching

end SOA.Bounded

#print axioms SOA.Solomonoff.PrefixMachine.toProgramSpace
#print axioms SOA.Bounded.KP_le_kt_prefixOutputTask
#print axioms SOA.Bounded.exists_kt_prefixOutputTask_le_KP_add
#print axioms SOA.Bounded.kt_comp_le_add
#print axioms SOA.Bounded.tsum_basinMass_le_one
#print axioms SOA.Bounded.sum_twoPowNeg_KP_le_basinMass
#print axioms SOA.Bounded.basinMass_strict_dominates_single
#print axioms SOA.Bounded.basinMass_univPrefix_bool_strict
#print axioms SOA.Bounded.cegisSearch_partrec
#print axioms SOA.Bounded.cegisSearch_sound
#print axioms SOA.Bounded.cegis_cost_lt_add
#print axioms SOA.Bounded.path_locked_kt_lower_bound
#print axioms SOA.Bounded.path_locked_searchCost_ge
#print axioms SOA.Bounded.cegis_exponential_separation
#print axioms SOA.Bounded.mixS_ofPartrecCode_le
#print axioms SOA.Bounded.produces_ofPartrecCode_zero
#print axioms SOA.Bounded.physics_takeover_kt
#print axioms SOA.Bounded.physics_takeover_speedPrior
#print axioms SOA.Bounded.consequencer_retention_pow
#print axioms SOA.Bounded.consequencer_tv_separation
#print axioms SOA.Bounded.consequencer_mutualInfo_ge
#print axioms SOA.Bounded.fourStateConsequencer_positive_retention
#print axioms SOA.Bounded.uniformResetConsequencer_zero_info
