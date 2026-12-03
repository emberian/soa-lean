import SOA.Bounded.Dist

set_option autoImplicit false

/-!
# Fork-Join Coherence, Compaction Regret, and the Prosthetic Hippocampus

Formalization of finite-context compaction, intrapersonal strategic self-distortion under
continuation drift, parallel fork-join Bayesian pooling vs. linear-mixture Dutch books, and the
separation between standalone `B`-bit compacting agents and `B`-bit agents coupled to an
untrusted external certificate store plus an `O(1)`-state sound `Σ₁⁰` verifier.

## Main results

* `shannonEntropy_le_logb_card`, `mutualInfo2_le_shannonEntropy_fst`, `mutualInfo2_bitVec_le`:
  capacity bounds in bits on `SOA.Bounded.Dist` showing `I(M; Y) ≤ B` for any `B`-bit summary.
* `bounded_compaction_log_loss_ge_info_gap`: any `B`-bit compacted probabilistic predictor incurs
  expected KL / log-loss regret at least `mutualInfo2 HY - B`.
* `bounded_compaction_positive_loss` & `bounded_compaction_concrete_witness`: whenever more than
  `2^B` histories carry incompatible Bayes-optimal actions, every deterministic `B`-bit
  compaction suffers strictly positive Bayes decision regret (witnessed on `B = 1`, `Fin 4` with
  `mutualInfo2 = 2 > 1`).
* `compaction_cheap_talk_babbling_under_drift` & `compaction_cheap_talk_informative_at_threshold`:
  a 2-stage intrapersonal Crawford–Sobel compaction game on `Fin 4` where continuation bias shift
  `δ > 1` forces every incentive-compatible equilibrium to collapse to babbling with exact
  ex-ante self-regret `5 / 4 > 0`, whereas `δ = 1` sharply admits an informative 2-cell
  equilibrium.
* `fork_join_bayes_pool_commutes`, `bayes_pool_no_dutch_book`, &
  `naive_linear_merge_incoherent_dutch_book`: likelihood-ratio / log-odds branch pooling is
  associative, commutative, exact against sequential full-history Bayes updating, and immune to
  diachronic Dutch books; whereas naive linear posterior mixing fails coherence and admits an
  explicit sure-loss (`-3 / 64`) dynamic Dutch book in every world.
* `standalone_zero_compactions_exact`, `standalone_bounded_agent_impossibility`,
  `prosthetic_verifier_separation`, & `prosthetic_hippocampus_concrete_witness`: at `T = 0`
  compactions exact verification achieves `0` error, whereas across any `T ≥ 1` compaction cycles
  on `2^N` instances (`B < N`), every standalone `B`-bit agent without a sound verifier suffers
  expected error `≥ (1 / 2) * (1 - 2^(B - N))` (or accepts corrupted certificates on `≥ 2^N - 2^B`
  instances); coupling `B ≥ digest_size` working memory to an untrusted certificate store and a
  sound `O(1)`-state `D`-step chain verifier achieves exact zero semantic drift and zero decision
  regret for arbitrarily large proof depths `D` and arbitrarily many compaction cycles `T`.
-/

namespace SOA.Agency.Compaction

open Finset SOA.Bounded

/-! ### Part I-A: Information-Theoretic Compaction Regret (`SOA.Bounded.Dist`) -/

/-- Marginal PMF identity: `(XY.map Prod.fst).pmf a = fstMarginal XY a`. -/
theorem map_fst_pmf {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (XY : Bounded.Dist (α × β)) (a : α) :
    (XY.map Prod.fst).pmf a = fstMarginal XY a := by
  unfold Bounded.Dist.map fstMarginal
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; simp [hne]
  · intro h; exact (h (mem_univ a)).elim

/-- Marginal PMF identity for second coordinate under deterministic compaction of the first. -/
theorem sndMarginal_map_fst {H M Y : Type*} [Fintype H] [Fintype M] [Fintype Y]
    [DecidableEq M] [DecidableEq Y]
    (HY : Bounded.Dist (H × Y)) (compact : H → M) (y : Y) :
    sndMarginal (HY.map fun hy => (compact hy.1, hy.2)) y = sndMarginal HY y := by
  unfold sndMarginal Bounded.Dist.map
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := compact)
    (fun _ _ => mem_univ _) (fun h => HY.pmf (h, y))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hne; simp [hne]
  · intro hmem; exact (hmem (mem_univ y)).elim

/-- Shannon entropy of any distribution on a finite nonempty type `α` is at most `log₂ |α|`. -/
theorem shannonEntropy_le_logb_card {α : Type*} [Fintype α] [Nonempty α] (X : Bounded.Dist α) :
    shannonEntropy X ≤ Real.logb 2 (Fintype.card α) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Q : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  have hQ0 : ∀ x, 0 ≤ Q x := fun _ => inv_nonneg.mpr hcard_pos.le
  have hQ1 : ∑ x : α, Q x ≤ 1 := by
    simp only [Q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard_pos.ne']
    exact le_rfl
  have hQpos : ∀ x, 0 < X.pmf x → 0 < Q x := fun _ _ => inv_pos.mpr hcard_pos
  have hle := shannonEntropy_le_crossEntropy X hQ0 hQ1 hQpos
  have hce : crossEntropy X Q = Real.logb 2 (Fintype.card α) := by
    unfold crossEntropy
    simp only [Q, Real.logb_inv, neg_neg, ← Finset.sum_mul, X.sum_eq_one, one_mul]
  exact hle.trans_eq hce

/-- Any distribution over `BitVec B` has Shannon entropy at most `B` bits. -/
theorem shannonEntropy_bitVec_le {B : ℕ} (M : Bounded.Dist (BitVec B)) :
    shannonEntropy M ≤ (B : ℝ) := by
  have h := shannonEntropy_le_logb_card M
  rw [card_bitVec, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h
  exact h

/-- Mutual information is bounded above by the Shannon entropy of the first marginal:
`I(X; Y) ≤ H(X)`. -/
theorem mutualInfo2_le_shannonEntropy_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (XY : Bounded.Dist (α × β)) :
    mutualInfo2 XY ≤ shannonEntropy (XY.map Prod.fst) := by
  unfold mutualInfo2 klDiv2 shannonEntropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [map_fst_pmf]
  by_cases ha : fstMarginal XY a = 0
  · rw [ite_eq_left ha]
    have hzero : ∀ b : β, XY.pmf (a, b) = 0 := fun b =>
      le_antisymm (ha ▸ pmf_le_fstMarginal XY a b) (XY.nonneg (a, b))
    simp [hzero]
  · rw [ite_eq_right ha]
    have ha_pos : 0 < fstMarginal XY a := lt_of_le_of_ne (fstMarginal_nonneg XY a) (Ne.symm ha)
    have hpt : ∀ b : β,
        XY.pmf (a, b) * Real.logb 2 (XY.pmf (a, b) / (Bounded.Dist.prodMarginal XY).pmf (a, b)) ≤
          XY.pmf (a, b) * (-Real.logb 2 (fstMarginal XY a)) := by
      intro b
      rcases (XY.nonneg (a, b)).eq_or_lt with h0 | hpos
      · simp [← h0]
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hb_pos : 0 < sndMarginal XY b :=
          lt_of_lt_of_le hpos (pmf_le_sndMarginal XY a b)
        have hratio_le : XY.pmf (a, b) / sndMarginal XY b ≤ 1 :=
          (div_le_one hb_pos).mpr (pmf_le_sndMarginal XY a b)
        have hlog_le : Real.logb 2 (XY.pmf (a, b) / sndMarginal XY b) ≤ 0 :=
          Real.logb_nonpos (by norm_num) (div_nonneg hpos.le hb_pos.le) hratio_le
        have hrew : XY.pmf (a, b) / (Bounded.Dist.prodMarginal XY).pmf (a, b) =
            (XY.pmf (a, b) / sndMarginal XY b) / fstMarginal XY a := by
          simp only [Bounded.Dist.prodMarginal_pmf]
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hrew, Real.logb_div (div_pos hpos hb_pos).ne' ha_pos.ne']
        linarith
    calc ∑ b : β, XY.pmf (a, b) *
            Real.logb 2 (XY.pmf (a, b) / (Bounded.Dist.prodMarginal XY).pmf (a, b))
        ≤ ∑ b : β, XY.pmf (a, b) * (-Real.logb 2 (fstMarginal XY a)) :=
          Finset.sum_le_sum fun b _ => hpt b
      _ = fstMarginal XY a * (-Real.logb 2 (fstMarginal XY a)) := by
          rw [← Finset.sum_mul]; rfl

/-- Mutual information through a `B`-bit bottleneck is bounded by `B` bits. -/
theorem mutualInfo2_bitVec_le {B : ℕ} {Y : Type*} [Fintype Y] (MY : Bounded.Dist (BitVec B × Y)) :
    mutualInfo2 MY ≤ (B : ℝ) :=
  (mutualInfo2_le_shannonEntropy_fst MY).trans (shannonEntropy_bitVec_le (MY.map Prod.fst))

/-- Expected base-2 log-loss regret of a compacted predictor `q : BitVec B → Y → ℝ` relative to
the Bayes-optimal uncompacted conditional distribution `P(y | h) = HY.pmf (h, y) / P_H(h)`. -/
noncomputable def compactionLogRegret {H Y : Type*} [Fintype H] [Fintype Y] {B : ℕ}
    (HY : Bounded.Dist (H × Y)) (compact : H → BitVec B) (q : BitVec B → Y → ℝ) : ℝ :=
  ∑ p : H × Y, HY.pmf p * Real.logb 2 ((HY.pmf p / fstMarginal HY p.1) / q (compact p.1) p.2)

/-- **Quantitative Information-Theoretic Compaction Regret
(`bounded_compaction_log_loss_ge_info_gap`)**:
For any joint distribution `HY : Bounded.Dist (H × Y)` and any deterministic `B`-bit compaction
`compact : H → BitVec B`, every compacted probabilistic predictor `q : BitVec B → Y → ℝ`
(`q ≥ 0`, `∑_y q m y ≤ 1`, positive on support) incurs expected base-2 log-loss regret at least
`mutualInfo2 HY - B` (strictly positive whenever `mutualInfo2 HY > B`). -/
theorem bounded_compaction_log_loss_ge_info_gap {H Y : Type*} [Fintype H] [Fintype Y]
    [DecidableEq Y] {B : ℕ} (HY : Bounded.Dist (H × Y)) (compact : H → BitVec B)
    (q : BitVec B → Y → ℝ)
    (hq0 : ∀ m y, 0 ≤ q m y) (hq1 : ∀ m, ∑ y : Y, q m y ≤ 1)
    (hqpos : ∀ h y, 0 < HY.pmf (h, y) → 0 < q (compact h) y) :
    mutualInfo2 HY - (B : ℝ) ≤ compactionLogRegret HY compact q := by
  let MY : Bounded.Dist (BitVec B × Y) := HY.map fun hy => (compact hy.1, hy.2)
  have hMY_pmf : ∀ m y,
      MY.pmf (m, y) = ∑ h ∈ univ.filter (fun h => compact h = m), HY.pmf (h, y) := by
    intro m y
    simp only [MY, Bounded.Dist.map_pmf, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hne; simp [hne]
    · intro hmem; exact (hmem (mem_univ y)).elim
  have hMY_snd : ∀ y, sndMarginal MY y = sndMarginal HY y := sndMarginal_map_fst HY compact
  have hMY_pos : ∀ h y, 0 < HY.pmf (h, y) → 0 < MY.pmf (compact h, y) := by
    intro h y hpos
    rw [hMY_pmf]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun h' _ => HY.nonneg (h', y))
      (mem_filter.mpr ⟨mem_univ h, rfl⟩))
  have hpoint : ∀ h y,
      HY.pmf (h, y) * Real.logb 2 ((HY.pmf (h, y) / fstMarginal HY h) / q (compact h) y) =
      HY.pmf (h, y) * Real.logb 2 (HY.pmf (h, y) / (Bounded.Dist.prodMarginal HY).pmf (h, y)) -
      HY.pmf (h, y) *
        Real.logb 2 (MY.pmf (compact h, y) / (Bounded.Dist.prodMarginal MY).pmf (compact h, y)) +
      HY.pmf (h, y) *
        Real.logb 2 ((MY.pmf (compact h, y) / fstMarginal MY (compact h)) / q (compact h) y) := by
    intro h y
    rcases (HY.nonneg (h, y)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hh_pos : 0 < fstMarginal HY h := lt_of_lt_of_le hpos (pmf_le_fstMarginal HY h y)
      have hy_pos : 0 < sndMarginal HY y := lt_of_lt_of_le hpos (pmf_le_sndMarginal HY h y)
      have hmy_pos : 0 < MY.pmf (compact h, y) := hMY_pos h y hpos
      have hm_pos : 0 < fstMarginal MY (compact h) :=
        lt_of_lt_of_le hmy_pos (pmf_le_fstMarginal MY (compact h) y)
      have hq_pos : 0 < q (compact h) y := hqpos h y hpos
      have hprodHY_pos : 0 < (Bounded.Dist.prodMarginal HY).pmf (h, y) := mul_pos hh_pos hy_pos
      have hprodMY_pos : 0 < (Bounded.Dist.prodMarginal MY).pmf (compact h, y) := by
        simp only [Bounded.Dist.prodMarginal_pmf, hMY_snd]; exact mul_pos hm_pos hy_pos
      have h1 : 0 < HY.pmf (h, y) / (Bounded.Dist.prodMarginal HY).pmf (h, y) :=
        div_pos hpos hprodHY_pos
      have h2 : 0 < MY.pmf (compact h, y) / (Bounded.Dist.prodMarginal MY).pmf (compact h, y) :=
        div_pos hmy_pos hprodMY_pos
      have h3 : 0 < (MY.pmf (compact h, y) / fstMarginal MY (compact h)) / q (compact h) y :=
        div_pos (div_pos hmy_pos hm_pos) hq_pos
      have hlog_eq :
          Real.logb 2 ((HY.pmf (h, y) / fstMarginal HY h) / q (compact h) y) =
          Real.logb 2 (HY.pmf (h, y) / (Bounded.Dist.prodMarginal HY).pmf (h, y)) -
          Real.logb 2 (MY.pmf (compact h, y) / (Bounded.Dist.prodMarginal MY).pmf (compact h, y)) +
          Real.logb 2 ((MY.pmf (compact h, y) / fstMarginal MY (compact h)) / q (compact h) y) := by
        rw [← Real.logb_div h1.ne' h2.ne', ← Real.logb_mul (div_pos h1 h2).ne' h3.ne']
        congr 1
        simp only [Bounded.Dist.prodMarginal_pmf, hMY_snd]
        field_simp [hh_pos.ne', hy_pos.ne', hmy_pos.ne', hm_pos.ne', hq_pos.ne']
      rw [hlog_eq]
      ring
  have hsum_group : ∀ f : BitVec B → Y → ℝ,
      ∑ h : H, ∑ y : Y, HY.pmf (h, y) * f (compact h) y =
      ∑ m : BitVec B, ∑ y : Y, MY.pmf (m, y) * f m y := by
    intro f
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := compact)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hMY_pmf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [(mem_filter.mp hh).2]
  have hdecomp : compactionLogRegret HY compact q =
      mutualInfo2 HY - mutualInfo2 MY +
      ∑ m : BitVec B, ∑ y : Y, MY.pmf (m, y) *
        Real.logb 2 ((MY.pmf (m, y) / fstMarginal MY m) / q m y) := by
    unfold compactionLogRegret mutualInfo2 klDiv2
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hg2 := hsum_group (fun m y =>
      Real.logb 2 (MY.pmf (m, y) / (Bounded.Dist.prodMarginal MY).pmf (m, y)))
    have hg3 := hsum_group (fun m y =>
      Real.logb 2 ((MY.pmf (m, y) / fstMarginal MY m) / q m y))
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hg2, hg3]
  have hrem_nonneg : 0 ≤ ∑ m : BitVec B, ∑ y : Y, MY.pmf (m, y) *
      Real.logb 2 ((MY.pmf (m, y) / fstMarginal MY m) / q m y) := by
    refine Finset.sum_nonneg fun m _ => ?_
    by_cases hm : fstMarginal MY m = 0
    · have hzero : ∀ y, MY.pmf (m, y) = 0 := fun y =>
        le_antisymm (hm ▸ pmf_le_fstMarginal MY m y) (MY.nonneg (m, y))
      simp [hzero]
    · have hm_pos : 0 < fstMarginal MY m :=
        lt_of_le_of_ne (fstMarginal_nonneg MY m) (Ne.symm hm)
      let condM : Bounded.Dist Y :=
        { pmf := fun y => MY.pmf (m, y) / fstMarginal MY m
          nonneg := fun y => div_nonneg (MY.nonneg (m, y)) hm_pos.le
          sum_eq_one := by
            rw [← Finset.sum_div]
            exact div_self hm_pos.ne' }
      have hqpos_m : ∀ y, 0 < condM.pmf y → 0 < q m y := by
        intro y hy
        have hmy : 0 < MY.pmf (m, y) := pos_of_mul_pos_left (by
          change 0 < MY.pmf (m, y) / fstMarginal MY m at hy
          rwa [div_eq_mul_inv] at hy) (inv_nonneg.mpr hm_pos.le)
        rw [hMY_pmf] at hmy
        obtain ⟨h, hh, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmy.ne'
        have hpos' : 0 < HY.pmf (h, y) := lt_of_le_of_ne (HY.nonneg (h, y)) (Ne.symm hpos)
        rw [← (mem_filter.mp hh).2]
        exact hqpos h y hpos'
      have hkl : 0 ≤ klDiv2 condM (q m) := klDiv2_nonneg condM (hq0 m) (hq1 m) hqpos_m
      have heq : ∑ y : Y, MY.pmf (m, y) *
            Real.logb 2 ((MY.pmf (m, y) / fstMarginal MY m) / q m y) =
          fstMarginal MY m * klDiv2 condM (q m) := by
        unfold klDiv2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [condM]
        field_simp [hm_pos.ne']
      rw [heq]
      exact mul_nonneg hm_pos.le hkl
  have hcap : mutualInfo2 MY ≤ (B : ℝ) := mutualInfo2_bitVec_le MY
  linarith

/-- Optimal uncompacted expected utility on a finite prediction-decision game `(HY, u)`. -/
noncomputable def fullBayesValue {H Y Act : Type*} [Fintype H] [Fintype Y]
    [Fintype Act] [Nonempty Act] (HY : Bounded.Dist (H × Y)) (u : Y → Act → ℝ) : ℝ :=
  ∑ h : H, univ.sup' univ_nonempty (fun a : Act => ∑ y : Y, HY.pmf (h, y) * u y a)

/-- Expected utility achieved by a `B`-bit compacted policy `(compact, dec)`. -/
noncomputable def compactedValue {H Y Act : Type*} [Fintype H] [Fintype Y] {B : ℕ}
    (HY : Bounded.Dist (H × Y)) (u : Y → Act → ℝ) (compact : H → BitVec B) (dec : BitVec B → Act) :
    ℝ :=
  HY.expect (fun hy => u hy.2 (dec (compact hy.1)))

/-- Bayes decision regret incurred by a `B`-bit compacted policy `(compact, dec)`. -/
noncomputable def compactionRegret {H Y Act : Type*} [Fintype H] [Fintype Y]
    [Fintype Act] [Nonempty Act] {B : ℕ}
    (HY : Bounded.Dist (H × Y)) (u : Y → Act → ℝ) (compact : H → BitVec B) (dec : BitVec B → Act) :
    ℝ :=
  fullBayesValue HY u - compactedValue HY u compact dec

/-- Action `a` is Bayes-optimal for history `h` in decision game `(HY, u)`. -/
def IsBayesOptFor {H Y Act : Type*} [Fintype H] [Fintype Y] [Fintype Act] [Nonempty Act]
    (HY : Bounded.Dist (H × Y)) (u : Y → Act → ℝ) (h : H) (a : Act) : Prop :=
  ∑ y : Y, HY.pmf (h, y) * u y a =
    univ.sup' univ_nonempty (fun a' : Act => ∑ y : Y, HY.pmf (h, y) * u y a')

/-- **Discrete Compaction Regret Lower Bound (`bounded_compaction_positive_loss`)**:
Whenever a subset `S` of more than `2^B` histories has pairwise incompatible Bayes-optimal
actions (no single action is simultaneously optimal for two distinct histories in `S`), **every**
deterministic `B`-bit compaction `compact : H → BitVec B` and decoder `dec : BitVec B → Act`
suffers strictly positive Bayes decision regret compared to uncompacted history. -/
theorem bounded_compaction_positive_loss {H Y Act : Type*}
    [Fintype H] [Fintype Y] [Fintype Act] [Nonempty Act] {B : ℕ}
    (HY : Bounded.Dist (H × Y)) (u : Y → Act → ℝ)
    (S : Finset H) (hLarge : 2 ^ B < S.card)
    (hIncomp : ∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁ ≠ h₂ →
      ∀ a : Act, ¬ (IsBayesOptFor HY u h₁ a ∧ IsBayesOptFor HY u h₂ a))
    (compact : H → BitVec B) (dec : BitVec B → Act) :
    0 < compactionRegret HY u compact dec := by
  have hcard : (univ : Finset (BitVec B)).card < S.card := by
    rw [Finset.card_univ, card_bitVec]
    exact hLarge
  obtain ⟨h₁, hh₁, h₂, hh₂, hne, hcoll⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun _ _ => mem_univ _)
  have hdec_eq : dec (compact h₁) = dec (compact h₂) := congrArg dec hcoll
  let aStar := dec (compact h₁)
  have hnot_both := hIncomp h₁ hh₁ h₂ hh₂ hne aStar
  have hle : ∀ h : H, ∑ y : Y, HY.pmf (h, y) * u y (dec (compact h)) ≤
      univ.sup' univ_nonempty (fun a' : Act => ∑ y : Y, HY.pmf (h, y) * u y a') := fun h =>
    Finset.le_sup' (f := fun a' : Act => ∑ y : Y, HY.pmf (h, y) * u y a')
      (mem_univ (dec (compact h)))
  have hstrict_ex : ∃ hStar : H,
      ∑ y : Y, HY.pmf (hStar, y) * u y (dec (compact hStar)) <
      univ.sup' univ_nonempty (fun a' : Act => ∑ y : Y, HY.pmf (hStar, y) * u y a') := by
    by_cases hopt₁ : IsBayesOptFor HY u h₁ aStar
    · have hnot₂ : ¬ IsBayesOptFor HY u h₂ aStar := fun hopt₂ => hnot_both ⟨hopt₁, hopt₂⟩
      refine ⟨h₂, lt_of_le_of_ne (hle h₂) ?_⟩
      simpa [IsBayesOptFor, aStar, hdec_eq] using hnot₂
    · refine ⟨h₁, lt_of_le_of_ne (hle h₁) ?_⟩
      simpa [IsBayesOptFor, aStar] using hopt₁
  obtain ⟨hStar, hhStar⟩ := hstrict_ex
  have hcomp_eq : compactedValue HY u compact dec =
      ∑ h : H, ∑ y : Y, HY.pmf (h, y) * u y (dec (compact h)) := by
    unfold compactedValue Bounded.Dist.expect
    rw [Fintype.sum_prod_type]
  unfold compactionRegret fullBayesValue
  rw [hcomp_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_pos' (fun h _ => sub_nonneg.mpr (hle h))
    ⟨hStar, mem_univ hStar, sub_pos.mpr hhStar⟩

/-- **Inhabited Witness for Compaction Regret (`bounded_compaction_concrete_witness`)**:
On `H = Y = Fin 4` with uniform diagonal joint distribution `HY` (`mutualInfo2 HY = 2 > 1 = B`),
every 1-bit compaction suffers strictly positive Bayes decision regret on 0-1 prediction AND at
least `1` full bit of expected log-loss regret. -/
theorem bounded_compaction_concrete_witness :
    let HY : Bounded.Dist (Fin 4 × Fin 4) :=
      { pmf := fun hy => if hy.1 = hy.2 then 1 / 4 else 0
        nonneg := fun hy => by split_ifs <;> norm_num
        sum_eq_one := by
          rw [Fintype.sum_prod_type]
          simp }
    let u : Fin 4 → Fin 4 → ℝ := fun y a => if a = y then 1 else 0
    mutualInfo2 HY = 2 ∧
    (∀ (compact : Fin 4 → BitVec 1) (dec : BitVec 1 → Fin 4),
      0 < compactionRegret HY u compact dec) ∧
    (∀ (compact : Fin 4 → BitVec 1) (q : BitVec 1 → Fin 4 → ℝ),
      (∀ m y, 0 ≤ q m y) → (∀ m, ∑ y : Fin 4, q m y ≤ 1) →
      (∀ h y, 0 < HY.pmf (h, y) → 0 < q (compact h) y) →
      1 ≤ compactionLogRegret HY compact q) := by
  intro HY u
  have hfst : ∀ h : Fin 4, fstMarginal HY h = 1 / 4 := fun h => by
    unfold fstMarginal; fin_cases h <;> simp [HY]
  have hsnd : ∀ y : Fin 4, sndMarginal HY y = 1 / 4 := fun y => by
    unfold sndMarginal; fin_cases y <;> simp [HY]
  have hmi : mutualInfo2 HY = 2 := by
    unfold mutualInfo2 klDiv2
    rw [Fintype.sum_prod_type]
    have hlog4 : Real.logb 2 4 = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    have hrow : ∀ h : Fin 4,
        ∑ y : Fin 4, HY.pmf (h, y) *
          Real.logb 2 (HY.pmf (h, y) / (Bounded.Dist.prodMarginal HY).pmf (h, y)) = 1 / 2 := by
      intro h
      rw [Finset.sum_eq_single h]
      · simp only [Bounded.Dist.prodMarginal_pmf, hfst, hsnd, HY, ↓reduceIte]
        have hdiv : (1 / 4 : ℝ) / (1 / 4 * (1 / 4)) = 4 := by norm_num
        rw [hdiv, hlog4]
        norm_num
      · intro y _ hne
        simp [HY, Ne.symm hne]
      · intro hn; exact (hn (mem_univ h)).elim
    simp_rw [hrow, Fin.sum_univ_four]
    norm_num
  have hrow_pay : ∀ h a : Fin 4, ∑ y : Fin 4, HY.pmf (h, y) * u y a =
      if a = h then (1 / 4 : ℝ) else 0 := by
    intro h a
    rw [Finset.sum_eq_single h]
    · simp only [HY, u, ↓reduceIte]
      split_ifs <;> norm_num
    · intro y _ hne
      simp [HY, Ne.symm hne]
    · intro hn; exact (hn (mem_univ h)).elim
  have hsup : ∀ h : Fin 4,
      univ.sup' univ_nonempty (fun a : Fin 4 => ∑ y : Fin 4, HY.pmf (h, y) * u y a) = 1 / 4 := by
    intro h
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun a _ => ?_
      rw [hrow_pay h a]
      split_ifs <;> norm_num
    · have hle := Finset.le_sup' (f := fun a : Fin 4 => ∑ y : Fin 4, HY.pmf (h, y) * u y a)
        (mem_univ h)
      rw [hrow_pay h h] at hle
      simp only [↓reduceIte] at hle
      exact hle
  refine ⟨hmi, ?_, ?_⟩
  · intro compact dec
    refine bounded_compaction_positive_loss HY u univ (by decide) ?_ compact dec
    intro h₁ _ h₂ _ hne a ⟨hopt₁, hopt₂⟩
    unfold IsBayesOptFor at hopt₁ hopt₂
    rw [hrow_pay h₁ a, hsup h₁] at hopt₁
    rw [hrow_pay h₂ a, hsup h₂] at hopt₂
    by_cases ha1 : a = h₁
    · have ha2 : a ≠ h₂ := fun h => hne (ha1.symm.trans h)
      simp [ha2] at hopt₂
    · simp [ha1] at hopt₁
  · intro compact q hq0 hq1 hqpos
    have h := bounded_compaction_log_loss_ge_info_gap HY compact q hq0 hq1 hqpos
    rw [hmi] at h
    norm_num at h
    exact h

/-! ### Part I-B: Intrapersonal Strategic Self-Distortion Under Continuation Drift -/

/-- Self₁'s quadratic utility for state `θ ∈ Fin 4` and action `a : ℝ`. -/
def self1Util (θ : Fin 4) (a : ℝ) : ℝ := -((a - (θ.val : ℝ)) ^ 2)

/-- Self₂'s drifted continuation utility with bias shift `δ`. -/
def self2Util (δ : ℝ) (θ : Fin 4) (a : ℝ) : ℝ := -((a - ((θ.val : ℝ) + δ)) ^ 2)

/-- Fiber of states mapped to message `w` by compaction summary `m`. -/
def msgFiber {Msg : Type*} [DecidableEq Msg] (m : Fin 4 → Msg) (w : Msg) : Finset (Fin 4) :=
  univ.filter fun θ => m θ = w

/-- Arithmetic mean of a subset `F ⊆ Fin 4`. -/
noncomputable def fiberMean (F : Finset (Fin 4)) : ℝ :=
  (∑ θ ∈ F, (θ.val : ℝ)) / (F.card : ℝ)

/-- Self₂ sequential rationality: upon receiving any on-path summary `m θ₀`, `act (m θ₀)`
maximizes expected `self2Util δ` over the uniform posterior on `msgFiber m (m θ₀)`. -/
def Self2BestResponse {Msg : Type*} [DecidableEq Msg]
    (δ : ℝ) (m : Fin 4 → Msg) (act : Msg → ℝ) : Prop :=
  ∀ θ₀ : Fin 4, ∀ a : ℝ,
    ∑ θ ∈ msgFiber m (m θ₀), self2Util δ θ a ≤
    ∑ θ ∈ msgFiber m (m θ₀), self2Util δ θ (act (m θ₀))

/-- Self₁ incentive compatibility: at every state `θ`, Self₁ weakly prefers its assigned summary
`m θ` over deviating to any other on-path summary `m θ'`. -/
def Self1IC {Msg : Type*} (m : Fin 4 → Msg) (act : Msg → ℝ) : Prop :=
  ∀ θ θ' : Fin 4, self1Util θ (act (m θ')) ≤ self1Util θ (act (m θ))

/-- Unique best response of Self₂ on any on-path message fiber: conditional mean plus drift `δ`. -/
theorem self2BestResponse_eq_mean_add_drift {Msg : Type*} [DecidableEq Msg]
    {δ : ℝ} {m : Fin 4 → Msg} {act : Msg → ℝ}
    (hBR : Self2BestResponse δ m act) (θ₀ : Fin 4) :
    act (m θ₀) = fiberMean (msgFiber m (m θ₀)) + δ := by
  let F := msgFiber m (m θ₀)
  have hmem : θ₀ ∈ F := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨θ₀, hmem⟩)
  let aStar := fiberMean F + δ
  have hsum_mean : ∑ θ ∈ F, (aStar - ((θ.val : ℝ) + δ)) = 0 := by
    have h1 : ∑ θ ∈ F, (aStar - ((θ.val : ℝ) + δ)) =
        (F.card : ℝ) * (aStar - δ) - ∑ θ ∈ F, (θ.val : ℝ) := by
      simp_rw [show ∀ θ : Fin 4, aStar - ((θ.val : ℝ) + δ) = (aStar - δ) - (θ.val : ℝ) by
        intro _; ring]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    simp only [aStar, add_sub_cancel_right, fiberMean, mul_div_cancel₀ _ hcard_pos.ne', sub_self]
  have hquad : ∀ a : ℝ,
      ∑ θ ∈ F, self2Util δ θ aStar - ∑ θ ∈ F, self2Util δ θ a =
        (F.card : ℝ) * (a - aStar) ^ 2 := by
    intro a
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ θ : Fin 4,
        self2Util δ θ aStar - self2Util δ θ a =
        (a - aStar) ^ 2 + 2 * (a - aStar) * (aStar - ((θ.val : ℝ) + δ)) := by
      intro θ; unfold self2Util; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      hsum_mean, mul_zero, add_zero]
  have hle : (F.card : ℝ) * (act (m θ₀) - aStar) ^ 2 ≤ 0 := by
    rw [← hquad (act (m θ₀))]
    linarith [hBR θ₀ aStar]
  have hsq_le : (act (m θ₀) - aStar) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle hcard_pos
  have hsq_eq : (act (m θ₀) - aStar) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
  have hsub : act (m θ₀) - aStar = 0 := sq_eq_zero_iff.mp hsq_eq
  linarith

/-- **Intrapersonal Strategic Self-Distortion (`compaction_cheap_talk_babbling_under_drift`)**:
In the 2-stage intrapersonal compaction game on `Fin 4` with continuation bias shift `δ > 1`:
1. **Babbling Collapse:** No outcome-informative deterministic summary is incentive-compatible;
   every equilibrium collapses to the constant babbling action `act (m θ) = 3 / 2 + δ`;
2. **Strictly Positive Ex-Ante Self-Regret:** Babbling yields Self₁ expected utility
   `-(5 / 4 + δ ^ 2)`, incurring exact ex-ante self-regret `5 / 4 > 0` compared to full truthful
   transmission (`-(δ ^ 2)`). -/
theorem compaction_cheap_talk_babbling_under_drift {Msg : Type*} [DecidableEq Msg]
    {δ : ℝ} (hδ : 1 < δ) (m : Fin 4 → Msg) (act : Msg → ℝ)
    (hBR : Self2BestResponse δ m act) (hIC : Self1IC m act) :
    (∀ θ : Fin 4, act (m θ) = 3 / 2 + δ) ∧
    ((1 / 4 : ℝ) * ∑ θ : Fin 4, self1Util θ ((θ.val : ℝ) + δ)) -
      ((1 / 4 : ℝ) * ∑ θ : Fin 4, self1Util θ (act (m θ))) = 5 / 4 := by
  let μ : Fin 4 → ℝ := fun θ => fiberMean (msgFiber m (m θ))
  have hact : ∀ θ : Fin 4, act (m θ) = μ θ + δ := self2BestResponse_eq_mean_add_drift hBR
  have hIC_ineq : ∀ θ θ' : Fin 4, μ θ' < μ θ →
      μ θ + μ θ' + 2 * δ ≤ 2 * (θ.val : ℝ) := by
    intro θ θ' hlt
    have h := hIC θ θ'
    unfold self1Util at h
    rw [hact θ, hact θ'] at h
    have hfac : (μ θ - μ θ') * (μ θ + μ θ' + 2 * δ - 2 * (θ.val : ℝ)) ≤ 0 := by nlinarith
    have hpos : 0 < μ θ - μ θ' := sub_pos.mpr hlt
    have hle := nonpos_of_mul_nonpos_right hfac hpos
    linarith
  have hconst : ∀ θ₁ θ₂ : Fin 4, μ θ₁ = μ θ₂ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨θ_max, _, hmax_eq⟩ :=
      univ.exists_mem_eq_sup' (univ_nonempty : (univ : Finset (Fin 4)).Nonempty) μ
    have hle_max : ∀ θ : Fin 4, μ θ ≤ μ θ_max := fun θ => by
      have := Finset.le_sup' (f := μ) (mem_univ θ)
      linarith
    obtain ⟨θ_low, hlow_lt⟩ : ∃ θ_low : Fin 4, μ θ_low < μ θ_max := by
      obtain ⟨a, b, hab⟩ := hnot
      by_cases ha : μ a = μ θ_max
      · exact ⟨b, lt_of_le_of_ne (hle_max b) (by rw [← ha]; exact Ne.symm hab)⟩
      · exact ⟨a, lt_of_le_of_ne (hle_max a) ha⟩
    let F_max := msgFiber m (m θ_max)
    have hF_ne : F_max.Nonempty := ⟨θ_max, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hμ_nonneg : ∀ θ : Fin 4, 0 ≤ μ θ := fun θ =>
      div_nonneg (Finset.sum_nonneg fun x _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hhas_le2 : ∃ θ ∈ F_max, θ.val ≤ 2
    · obtain ⟨θ_min, hmin_mem, hmin_eq⟩ :=
        F_max.exists_mem_eq_inf' hF_ne (fun θ : Fin 4 => θ.val)
      have hmin_le : ∀ x ∈ F_max, θ_min.val ≤ x.val := fun x hx => by
        have := Finset.inf'_le (f := fun y : Fin 4 => y.val) hx
        omega
      have hmin_le2 : θ_min.val ≤ 2 := by
        obtain ⟨θ₂, hθ₂_mem, hθ₂_le2⟩ := hhas_le2
        exact (hmin_le θ₂ hθ₂_mem).trans hθ₂_le2
      have hcard_pos : (0 : ℝ) < (F_max.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hF_ne)
      have hmin_le_μ : (θ_min.val : ℝ) ≤ μ θ_max := by
        have hsum_ge : (F_max.card : ℝ) * (θ_min.val : ℝ) ≤ ∑ x ∈ F_max, (x.val : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun x hx => Nat.cast_le.mpr (hmin_le x hx)
        exact (le_div_iff₀ hcard_pos).mpr (by linarith)
      have hEq_m : m θ_min = m θ_max := (mem_filter.mp hmin_mem).2
      have hμ_eq : μ θ_min = μ θ_max := by simp [μ, hEq_m]
      have hic := hIC_ineq θ_min θ_low (hμ_eq.symm ▸ hlow_lt)
      rw [hμ_eq] at hic
      have hlow0 : 0 ≤ μ θ_low := hμ_nonneg θ_low
      have hmin_r : (θ_min.val : ℝ) ≤ 2 := by exact_mod_cast hmin_le2
      linarith
    · push Not at hhas_le2
      have hF_eq : F_max = {(3 : Fin 4)} := by
        ext x
        constructor
        · intro hx
          have hgt := hhas_le2 x hx
          have hx3 : x = (3 : Fin 4) := Fin.ext (by omega)
          simp [hx3]
        · intro hx
          have hx3 : x = (3 : Fin 4) := Finset.mem_singleton.mp hx
          have h3 : θ_max = (3 : Fin 4) := Fin.ext (by
            have hgt := hhas_le2 θ_max (mem_filter.mpr ⟨mem_univ _, rfl⟩)
            omega)
          subst hx3; subst h3
          exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      have h3_mem : (3 : Fin 4) ∈ F_max := by rw [hF_eq]; simp
      have hm3 : m (3 : Fin 4) = m θ_max := (mem_filter.mp h3_mem).2
      have hμ3 : μ (3 : Fin 4) = 3 := by
        have : msgFiber m (m (3 : Fin 4)) = {(3 : Fin 4)} := by rw [hm3]; exact hF_eq
        simp [μ, fiberMean, this]
      let F₂ := msgFiber m (m (2 : Fin 4))
      have h2_mem : (2 : Fin 4) ∈ F₂ := mem_filter.mpr ⟨mem_univ _, rfl⟩
      have h3_nmem : (3 : Fin 4) ∉ F₂ := by
        intro h3in
        have hm23 : m (3 : Fin 4) = m (2 : Fin 4) := (mem_filter.mp h3in).2
        have h2in : (2 : Fin 4) ∈ F_max := mem_filter.mpr ⟨mem_univ _, hm23.symm.trans hm3⟩
        have := hhas_le2 (2 : Fin 4) h2in
        omega
      have hF₂_sub : F₂ ⊆ {0, 1, 2} := by
        intro x hx
        fin_cases x
        · simp
        · simp
        · simp
        · exact (h3_nmem hx).elim
      have hcard_le3 : F₂.card ≤ 3 :=
        (Finset.card_le_card hF₂_sub).trans (by decide)
      have hcard_pos : (0 : ℝ) < (F₂.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(2 : Fin 4), h2_mem⟩)
      have hsum_ge_card : (F₂.card : ℝ) ≤ ∑ x ∈ F₂, (x.val : ℝ) := by
        by_cases hcard3 : F₂.card = 3
        · have hF₂_eq : F₂ = {0, 1, 2} :=
            Finset.eq_of_subset_of_card_le hF₂_sub (by rw [hcard3]; decide)
          rw [hF₂_eq]
          norm_num
        · have hcard_le2 : F₂.card ≤ 2 := by omega
          have h2le : (2 : ℝ) ≤ ∑ x ∈ F₂, (x.val : ℝ) := by
            have := Finset.single_le_sum (f := fun x : Fin 4 => (x.val : ℝ))
              (fun x _ => Nat.cast_nonneg _) h2_mem
            simpa using this
          have hc2 : (F₂.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le2
          linarith
      have hμ2_ge1 : 1 ≤ μ (2 : Fin 4) := (le_div_iff₀ hcard_pos).mpr (by linarith)
      have hsum_le2 : ∑ x ∈ F₂, (x.val : ℝ) ≤ (F₂.card : ℝ) * 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := hF₂_sub hx
        fin_cases x <;> simp at hx' ⊢
      have hμ2_le2 : μ (2 : Fin 4) ≤ 2 := (div_le_iff₀ hcard_pos).mpr (by linarith)
      have hic := hIC_ineq (3 : Fin 4) (2 : Fin 4) (by linarith)
      rw [hμ3] at hic
      have hval3 : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
      rw [hval3] at hic
      linarith
  have hsum_μ : ∑ θ : Fin 4, μ θ = 6 := by
    have htotal : ∑ θ : Fin 4, μ θ =
        ∑ w ∈ univ.image m, ∑ θ ∈ msgFiber m w, μ θ := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image m) (g := m)
        (fun θ _ => Finset.mem_image_of_mem m (mem_univ θ))]
      rfl
    rw [htotal]
    have hcell : ∀ w ∈ univ.image m, ∑ θ ∈ msgFiber m w, μ θ = ∑ θ ∈ msgFiber m w, (θ.val : ℝ) := by
      intro w hw
      obtain ⟨θ₀, _, rfl⟩ := Finset.mem_image.mp hw
      have hcard_pos : (0 : ℝ) < ((msgFiber m (m θ₀)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨θ₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
      have heq_const : ∀ θ ∈ msgFiber m (m θ₀), μ θ = fiberMean (msgFiber m (m θ₀)) := by
        intro θ hθ
        simp [μ, (mem_filter.mp hθ).2]
      rw [Finset.sum_congr rfl heq_const, Finset.sum_const, nsmul_eq_mul]
      simp only [fiberMean, mul_div_cancel₀ _ hcard_pos.ne']
    rw [Finset.sum_congr rfl hcell]
    change ∑ w ∈ univ.image m, ∑ θ ∈ univ.filter (fun θ => m θ = w), (θ.val : ℝ) = 6
    rw [Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image m) (g := m)
      (fun θ _ => Finset.mem_image_of_mem m (mem_univ θ)) (fun θ => (θ.val : ℝ))]
    simp [Fin.sum_univ_four]
    norm_num
  have hμ_val : ∀ θ : Fin 4, μ θ = 3 / 2 := by
    intro θ
    have hsum4 : ∑ θ' : Fin 4, μ θ' = 4 * μ θ := by
      rw [Finset.sum_congr rfl (fun θ' _ => hconst θ' θ)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  have hact_val : ∀ θ : Fin 4, act (m θ) = 3 / 2 + δ := fun θ => by
    rw [hact θ, hμ_val θ]
  refine ⟨hact_val, ?_⟩
  simp_rw [hact_val]
  simp [Fin.sum_univ_four, self1Util]
  ring

/-- **Sharpness at the Threshold `δ = 1` (`compaction_cheap_talk_informative_at_threshold`)**:
When `0 ≤ δ ≤ 1`, the 2-cell compaction `{0, 1, 2} | {3}` IS an outcome-informative
incentive-compatible equilibrium whose Self₁ expected utility strictly exceeds babbling by
`3 / 4`. -/
theorem compaction_cheap_talk_informative_at_threshold {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    let m : Fin 4 → Bool := fun θ => decide (θ = 3)
    let act : Bool → ℝ := fun b => if b then 3 + δ else 1 + δ
    Self2BestResponse δ m act ∧
    Self1IC m act ∧
    act (m 0) ≠ act (m 3) ∧
    ((1 / 4 : ℝ) * ∑ θ : Fin 4, self1Util θ (act (m θ))) -
      ((1 / 4 : ℝ) * ∑ θ : Fin 4, self1Util θ (3 / 2 + δ)) = 3 / 4 := by
  intro m act
  have hF_false : msgFiber m false = {0, 1, 2} := by
    ext x; fin_cases x <;> simp [msgFiber, m]
  have hF_true : msgFiber m true = {3} := by
    ext x; fin_cases x <;> simp [msgFiber, m]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ₀ a
    fin_cases θ₀
    · change ∑ θ ∈ msgFiber m false, self2Util δ θ a ≤ ∑ θ ∈ msgFiber m false, self2Util δ θ (1 + δ)
      rw [hF_false]
      simp [self2Util]
      nlinarith [sq_nonneg (a - (1 + δ))]
    · change ∑ θ ∈ msgFiber m false, self2Util δ θ a ≤ ∑ θ ∈ msgFiber m false, self2Util δ θ (1 + δ)
      rw [hF_false]
      simp [self2Util]
      nlinarith [sq_nonneg (a - (1 + δ))]
    · change ∑ θ ∈ msgFiber m false, self2Util δ θ a ≤ ∑ θ ∈ msgFiber m false, self2Util δ θ (1 + δ)
      rw [hF_false]
      simp [self2Util]
      nlinarith [sq_nonneg (a - (1 + δ))]
    · change ∑ θ ∈ msgFiber m true, self2Util δ θ a ≤ ∑ θ ∈ msgFiber m true, self2Util δ θ (3 + δ)
      rw [hF_true]
      simp [self2Util]
      nlinarith [sq_nonneg (a - (3 + δ))]
  · intro θ θ'
    fin_cases θ <;> fin_cases θ' <;> simp [m, act, self1Util] <;> nlinarith
  · simp [m, act]
  · simp [Fin.sum_univ_four, m, act, self1Util]
    ring

/-! ### Part II: Fork-Join Merge Commutativity vs. Naive Linear-Mixture Dutch Book -/

/-- Bayesian posterior update of prior `π` by nonnegative likelihood `L` with positive
normalizing constant `Z = ∑ θ, π(θ) * L(θ)`. -/
noncomputable def bayesUpdate {Θ : Type*} [Fintype Θ] (π : Bounded.Dist Θ) (L : Θ → ℝ)
    (hL : ∀ θ, 0 ≤ L θ) (hZ : 0 < ∑ θ, π.pmf θ * L θ) : Bounded.Dist Θ where
  pmf θ := π.pmf θ * L θ / (∑ θ', π.pmf θ' * L θ')
  nonneg θ := div_nonneg (mul_nonneg (π.nonneg θ) (hL θ)) hZ.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

/-- Log-odds / likelihood-ratio branch merge (`P₁(θ) * P₂(θ) / π(θ)`, normalized) combining two
parallel branch posteriors `P₁, P₂` formed from a shared full-support prior `π`. -/
noncomputable def logPoolMerge {Θ : Type*} [Fintype Θ] (π P₁ P₂ : Bounded.Dist Θ)
    (hπ : ∀ θ, 0 < π.pmf θ) (hZ : 0 < ∑ θ, P₁.pmf θ * P₂.pmf θ / π.pmf θ) : Bounded.Dist Θ where
  pmf θ := (P₁.pmf θ * P₂.pmf θ / π.pmf θ) / (∑ θ', P₁.pmf θ' * P₂.pmf θ' / π.pmf θ')
  nonneg θ := div_nonneg (div_nonneg (mul_nonneg (P₁.nonneg θ) (P₂.nonneg θ)) (hπ θ).le) hZ.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

/-- Naive linear posterior mixture `(P₁ + P₂) / 2`. -/
noncomputable def linearMix {Θ : Type*} [Fintype Θ] (P₁ P₂ : Bounded.Dist Θ) : Bounded.Dist Θ where
  pmf θ := (P₁.pmf θ + P₂.pmf θ) / 2
  nonneg θ := by linarith [P₁.nonneg θ, P₂.nonneg θ]
  sum_eq_one := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, P₁.sum_eq_one, P₂.sum_eq_one]
    norm_num

/-- **Fork-Join Merge Commutativity, Associativity, & Exactness
(`fork_join_bayes_pool_commutes`)**:
For conditionally independent branch likelihoods `L₁, L₂, L₃` (`P(o₁, o₂ | θ) = L₁ θ * L₂ θ`)
and a full-support prior `π`:
1. `logPoolMerge` of the two branch posteriors equals the exact joint Bayesian update
   `bayesUpdate π (L₁ * L₂)`;
2. Sequential Bayesian updates commute and agree identically with `logPoolMerge`;
3. `logPoolMerge` is commutative (`P₁ ⊕ P₂ = P₂ ⊕ P₁`);
4. `logPoolMerge` is associative (`(P₁ ⊕ P₂) ⊕ P₃ = P₁ ⊕ (P₂ ⊕ P₃)`). -/
theorem fork_join_bayes_pool_commutes {Θ : Type*} [Fintype Θ]
    (π : Bounded.Dist Θ) (hπ : ∀ θ, 0 < π.pmf θ)
    (L₁ L₂ L₃ : Θ → ℝ)
    (hL₁ : ∀ θ, 0 ≤ L₁ θ) (hL₂ : ∀ θ, 0 ≤ L₂ θ) (hL₃ : ∀ θ, 0 ≤ L₃ θ)
    (hZ₁ : 0 < ∑ θ, π.pmf θ * L₁ θ)
    (hZ₂ : 0 < ∑ θ, π.pmf θ * L₂ θ)
    (hZ₃ : 0 < ∑ θ, π.pmf θ * L₃ θ)
    (hZ₁₂ : 0 < ∑ θ, π.pmf θ * (L₁ θ * L₂ θ))
    (hZ₂₃ : 0 < ∑ θ, π.pmf θ * (L₂ θ * L₃ θ))
    (hZ₁₂₃ : 0 < ∑ θ, π.pmf θ * (L₁ θ * L₂ θ * L₃ θ)) :
    let P₁ := bayesUpdate π L₁ hL₁ hZ₁
    let P₂ := bayesUpdate π L₂ hL₂ hZ₂
    let P₃ := bayesUpdate π L₃ hL₃ hZ₃
    let P₁₂ := bayesUpdate π (fun θ => L₁ θ * L₂ θ) (fun θ => mul_nonneg (hL₁ θ) (hL₂ θ)) hZ₁₂
    let P₂₃ := bayesUpdate π (fun θ => L₂ θ * L₃ θ) (fun θ => mul_nonneg (hL₂ θ) (hL₃ θ)) hZ₂₃
    have hZm12 : 0 < ∑ θ, P₁.pmf θ * P₂.pmf θ / π.pmf θ := by
      have hterm : ∀ θ, P₁.pmf θ * P₂.pmf θ / π.pmf θ =
          π.pmf θ * (L₁ θ * L₂ θ) / ((∑ t, π.pmf t * L₁ t) * (∑ t, π.pmf t * L₂ t)) := fun θ => by
        dsimp [P₁, P₂, bayesUpdate]
        field_simp [(hπ θ).ne', hZ₁.ne', hZ₂.ne']
      simp_rw [hterm, ← Finset.sum_div]
      exact div_pos hZ₁₂ (mul_pos hZ₁ hZ₂)
    have hZm21 : 0 < ∑ θ, P₂.pmf θ * P₁.pmf θ / π.pmf θ := by
      simpa [mul_comm] using hZm12
    have hZseq12 : 0 < ∑ θ, P₁.pmf θ * L₂ θ := by
      have hterm : ∀ θ, P₁.pmf θ * L₂ θ =
          π.pmf θ * (L₁ θ * L₂ θ) / (∑ t, π.pmf t * L₁ t) := fun θ => by
        dsimp [P₁, bayesUpdate]; ring
      simp_rw [hterm, ← Finset.sum_div]
      exact div_pos hZ₁₂ hZ₁
    have hZseq21 : 0 < ∑ θ, P₂.pmf θ * L₁ θ := by
      have hterm : ∀ θ, P₂.pmf θ * L₁ θ =
          π.pmf θ * (L₁ θ * L₂ θ) / (∑ t, π.pmf t * L₂ t) := fun θ => by
        dsimp [P₂, bayesUpdate]; ring
      simp_rw [hterm, ← Finset.sum_div]
      exact div_pos hZ₁₂ hZ₂
    have hZ12_3 : 0 < ∑ θ, P₁₂.pmf θ * P₃.pmf θ / π.pmf θ := by
      have hterm : ∀ θ, P₁₂.pmf θ * P₃.pmf θ / π.pmf θ =
          π.pmf θ * (L₁ θ * L₂ θ * L₃ θ) /
            ((∑ t, π.pmf t * (L₁ t * L₂ t)) * (∑ t, π.pmf t * L₃ t)) := fun θ => by
        dsimp [P₁₂, P₃, bayesUpdate]
        field_simp [(hπ θ).ne', hZ₁₂.ne', hZ₃.ne']
      simp_rw [hterm, ← Finset.sum_div]
      exact div_pos hZ₁₂₃ (mul_pos hZ₁₂ hZ₃)
    have hZ1_23 : 0 < ∑ θ, P₁.pmf θ * P₂₃.pmf θ / π.pmf θ := by
      have hterm : ∀ θ, P₁.pmf θ * P₂₃.pmf θ / π.pmf θ =
          π.pmf θ * (L₁ θ * L₂ θ * L₃ θ) /
            ((∑ t, π.pmf t * L₁ t) * (∑ t, π.pmf t * (L₂ t * L₃ t))) := fun θ => by
        dsimp [P₁, P₂₃, bayesUpdate]
        field_simp [(hπ θ).ne', hZ₁.ne', hZ₂₃.ne']
      simp_rw [hterm, ← Finset.sum_div]
      exact div_pos hZ₁₂₃ (mul_pos hZ₁ hZ₂₃)
    logPoolMerge π P₁ P₂ hπ hZm12 = P₁₂ ∧
    bayesUpdate P₁ L₂ hL₂ hZseq12 = P₁₂ ∧
    bayesUpdate P₂ L₁ hL₁ hZseq21 = P₁₂ ∧
    logPoolMerge π P₁ P₂ hπ hZm12 = logPoolMerge π P₂ P₁ hπ hZm21 ∧
    logPoolMerge π P₁₂ P₃ hπ hZ12_3 = logPoolMerge π P₁ P₂₃ hπ hZ1_23 := by
  intro P₁ P₂ P₃ P₁₂ P₂₃ hZm12 hZm21 hZseq12 hZseq21 hZ12_3 hZ1_23
  have h1 : logPoolMerge π P₁ P₂ hπ hZm12 = P₁₂ := by
    ext θ
    have hterm : ∀ t, P₁.pmf t * P₂.pmf t / π.pmf t =
        π.pmf t * (L₁ t * L₂ t) / ((∑ s, π.pmf s * L₁ s) * (∑ s, π.pmf s * L₂ s)) := fun t => by
      dsimp [P₁, P₂, bayesUpdate]
      field_simp [(hπ t).ne', hZ₁.ne', hZ₂.ne']
    dsimp [logPoolMerge, P₁₂, bayesUpdate]
    simp_rw [hterm, ← Finset.sum_div]
    have hden : (∑ s, π.pmf s * L₁ s) * (∑ s, π.pmf s * L₂ s) ≠ 0 := (mul_pos hZ₁ hZ₂).ne'
    field_simp [hden, hZ₁₂.ne']
  have h2 : bayesUpdate P₁ L₂ hL₂ hZseq12 = P₁₂ := by
    ext θ
    have hterm : ∀ t, P₁.pmf t * L₂ t = π.pmf t * (L₁ t * L₂ t) / (∑ s, π.pmf s * L₁ s) := fun t => by
      dsimp [P₁, bayesUpdate]; ring
    dsimp [bayesUpdate, P₁₂]
    simp_rw [hterm, ← Finset.sum_div]
    field_simp [hZ₁.ne', hZ₁₂.ne']
  have h3 : bayesUpdate P₂ L₁ hL₁ hZseq21 = P₁₂ := by
    ext θ
    have hterm : ∀ t, P₂.pmf t * L₁ t = π.pmf t * (L₁ t * L₂ t) / (∑ s, π.pmf s * L₂ s) := fun t => by
      dsimp [P₂, bayesUpdate]; ring
    dsimp [bayesUpdate, P₁₂]
    simp_rw [hterm, ← Finset.sum_div]
    field_simp [hZ₂.ne', hZ₁₂.ne']
  have h4 : logPoolMerge π P₁ P₂ hπ hZm12 = logPoolMerge π P₂ P₁ hπ hZm21 := by
    ext θ
    simp only [logPoolMerge, mul_comm (P₁.pmf _) (P₂.pmf _)]
  have h5 : logPoolMerge π P₁₂ P₃ hπ hZ12_3 = logPoolMerge π P₁ P₂₃ hπ hZ1_23 := by
    ext θ
    have hL : ∀ t, P₁₂.pmf t * P₃.pmf t / π.pmf t =
        π.pmf t * (L₁ t * L₂ t * L₃ t) /
          ((∑ s, π.pmf s * (L₁ s * L₂ s)) * (∑ s, π.pmf s * L₃ s)) := fun t => by
      dsimp [P₁₂, P₃, bayesUpdate]
      field_simp [(hπ t).ne', hZ₁₂.ne', hZ₃.ne']
    have hR : ∀ t, P₁.pmf t * P₂₃.pmf t / π.pmf t =
        π.pmf t * (L₁ t * L₂ t * L₃ t) /
          ((∑ s, π.pmf s * L₁ s) * (∑ s, π.pmf s * (L₂ s * L₃ s))) := fun t => by
      dsimp [P₁, P₂₃, bayesUpdate]
      field_simp [(hπ t).ne', hZ₁.ne', hZ₂₃.ne']
    dsimp [logPoolMerge]
    simp_rw [hL, hR, ← Finset.sum_div]
    have hden1 : (∑ s, π.pmf s * (L₁ s * L₂ s)) * (∑ s, π.pmf s * L₃ s) ≠ 0 :=
      (mul_pos hZ₁₂ hZ₃).ne'
    have hden2 : (∑ s, π.pmf s * L₁ s) * (∑ s, π.pmf s * (L₂ s * L₃ s)) ≠ 0 :=
      (mul_pos hZ₁ hZ₂₃).ne'
    rw [div_div_div_cancel_right₀ hden1, div_div_div_cancel_right₀ hden2]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Diachronic Coherence / No Dutch Book Under Exact Bayesian Fork-Join Pooling
(`bayes_pool_no_dutch_book`)**:
If an agent updates on conditionally independent branch observations `(o₁, o₂)` by exact
likelihood-ratio pooling (`bayesUpdate π (L₁ o₁ * L₂ o₂)`), then every combination of a fair
`t = 0` bet (`J.expect bet0 = 0`) and fair `t = 1` post-merge bets has exact `t = 0` expected
net payout `0` — ruling out any sure-loss Dutch book. -/
theorem bayes_pool_no_dutch_book {Θ O₁ O₂ : Type*} [Fintype Θ] [Fintype O₁] [Fintype O₂]
    (π : Bounded.Dist Θ) (L₁ : O₁ → Θ → ℝ) (L₂ : O₂ → Θ → ℝ)
    (hL₁_nonneg : ∀ o₁ θ, 0 ≤ L₁ o₁ θ) (hL₂_nonneg : ∀ o₂ θ, 0 ≤ L₂ o₂ θ)
    (hL₁_sum : ∀ θ, ∑ o₁, L₁ o₁ θ = 1) (hL₂_sum : ∀ θ, ∑ o₂, L₂ o₂ θ = 1)
    (bet0 : Θ × O₁ × O₂ → ℝ) (bet1 : O₁ → O₂ → Θ → ℝ)
    (hFair0 : ∑ p : Θ × O₁ × O₂, (π.pmf p.1 * L₁ p.2.1 p.1 * L₂ p.2.2 p.1) * bet0 p = 0)
    (hFair1 : ∀ o₁ o₂, (hZ : 0 < ∑ θ, π.pmf θ * (L₁ o₁ θ * L₂ o₂ θ)) →
      (bayesUpdate π (fun θ => L₁ o₁ θ * L₂ o₂ θ)
        (fun θ => mul_nonneg (hL₁_nonneg o₁ θ) (hL₂_nonneg o₂ θ)) hZ).expect (bet1 o₁ o₂) = 0) :
    (∑ p : Θ × O₁ × O₂,
      (π.pmf p.1 * L₁ p.2.1 p.1 * L₂ p.2.2 p.1) * (bet0 p + bet1 p.2.1 p.2.2 p.1)) = 0 ∧
    ¬ (∀ p : Θ × O₁ × O₂, bet0 p + bet1 p.2.1 p.2.2 p.1 < 0) := by
  have hjoint_sum : ∑ p : Θ × O₁ × O₂, π.pmf p.1 * L₁ p.2.1 p.1 * L₂ p.2.2 p.1 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hL₂_sum, mul_one, ← Finset.mul_sum,
      hL₁_sum, mul_one]
    exact π.sum_eq_one
  have h1_zero : ∑ p : Θ × O₁ × O₂,
      (π.pmf p.1 * L₁ p.2.1 p.1 * L₂ p.2.2 p.1) * bet1 p.2.1 p.2.2 p.1 = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, o₁]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun o₁ _ => Finset.sum_eq_zero fun o₂ _ => ?_
    set Z := ∑ θ : Θ, π.pmf θ * (L₁ o₁ θ * L₂ o₂ θ)
    have hZ_nonneg : 0 ≤ Z := Finset.sum_nonneg fun θ _ =>
      mul_nonneg (π.nonneg θ) (mul_nonneg (hL₁_nonneg o₁ θ) (hL₂_nonneg o₂ θ))
    rcases hZ_nonneg.eq_or_lt with hZ0 | hZpos
    · refine Finset.sum_eq_zero fun θ _ => ?_
      have hterm0 : π.pmf θ * (L₁ o₁ θ * L₂ o₂ θ) = 0 :=
        le_antisymm (hZ0 ▸ Finset.single_le_sum
          (fun t _ => mul_nonneg (π.nonneg t) (mul_nonneg (hL₁_nonneg o₁ t) (hL₂_nonneg o₂ t)))
          (mem_univ θ))
          (mul_nonneg (π.nonneg θ) (mul_nonneg (hL₁_nonneg o₁ θ) (hL₂_nonneg o₂ θ)))
      have : π.pmf θ * L₁ o₁ θ * L₂ o₂ θ = 0 := by linarith
      rw [this, zero_mul]
    · have hf := hFair1 o₁ o₂ hZpos
      unfold Bounded.Dist.expect bayesUpdate at hf
      dsimp only at hf
      have hrew : ∑ θ : Θ, π.pmf θ * (L₁ o₁ θ * L₂ o₂ θ) / Z * bet1 o₁ o₂ θ =
          (∑ θ : Θ, π.pmf θ * L₁ o₁ θ * L₂ o₂ θ * bet1 o₁ o₂ θ) / Z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun θ _ => ?_
        ring
      rw [hrew, div_eq_zero_iff] at hf
      exact hf.resolve_right hZpos.ne'
  have htot : ∑ p : Θ × O₁ × O₂,
      (π.pmf p.1 * L₁ p.2.1 p.1 * L₂ p.2.2 p.1) * (bet0 p + bet1 p.2.1 p.2.2 p.1) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, hFair0, h1_zero, add_zero]
  refine ⟨htot, ?_⟩
  intro hall_neg
  have hpos_ex : ∃ p₀ : Θ × O₁ × O₂, 0 < π.pmf p₀.1 * L₁ p₀.2.1 p₀.1 * L₂ p₀.2.2 p₀.1 := by
    obtain ⟨p₀, _, hp₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hjoint_sum]; exact one_ne_zero)
    exact ⟨p₀, lt_of_le_of_ne
      (mul_nonneg (mul_nonneg (π.nonneg p₀.1) (hL₁_nonneg p₀.2.1 p₀.1)) (hL₂_nonneg p₀.2.2 p₀.1))
      (Ne.symm hp₀)⟩
  obtain ⟨p₀, hp₀⟩ := hpos_ex
  have hsum_neg : ∑ p : Θ × O₁ × O₂,
      (π.pmf p.1 * L₁ p.2.1 p.1 * L₂ p.2.2 p.1) * (bet0 p + bet1 p.2.1 p.2.2 p.1) < 0 :=
    Finset.sum_neg' (fun p _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (π.nonneg p.1) (hL₁_nonneg p.2.1 p.1)) (hL₂_nonneg p.2.2 p.1))
      (hall_neg p).le) ⟨p₀, mem_univ p₀, mul_neg_of_pos_of_neg hp₀ (hall_neg p₀)⟩
  linarith

/-- **Naive Linear Mixture Fails Coherence & Admits a Concrete Sure-Loss Dutch Book
(`naive_linear_merge_incoherent_dutch_book`)**:
On `Θ = Bool` with uniform prior `1/2` and two conditionally independent binary sensors of
accuracy `3/4`:
1. Given `(o₁, o₂) = (true, true)`, exact `logPoolMerge` assigns `9/10` to `θ = true`, whereas
   naive `linearMix P₁ P₂` stays stuck at `3/4 ≠ 9/10`;
2. An explicit dynamic book `(bet0, bet1)` that has exact expectation `0` at `t = 0` under the
   joint model `J` AND exact expectation `0` at `t = 1` under the linear-mixed posterior
   `linearMix P₁ P₂` inflicts a **guaranteed strict loss of `-3 / 64 < 0` in every world
   `(θ, o₁, o₂) ∈ Bool × Bool × Bool`**. -/
theorem naive_linear_merge_incoherent_dutch_book :
    let π : Bounded.Dist Bool :=
      { pmf := fun _ => 1 / 2
        nonneg := fun _ => by norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let L : Bool → Bool → ℝ := fun o θ => if o = θ then 3 / 4 else 1 / 4
    have hL0 : ∀ o θ, 0 ≤ L o θ := fun o θ => by cases o <;> cases θ <;> norm_num [L]
    have hZ1 : 0 < ∑ θ : Bool, π.pmf θ * L true θ := by
      rw [Fintype.sum_bool]; norm_num [π, L]
    have hZ12 : 0 < ∑ θ : Bool, π.pmf θ * (L true θ * L true θ) := by
      rw [Fintype.sum_bool]; norm_num [π, L]
    let P₁ := bayesUpdate π (L true) (hL0 true) hZ1
    let P_exact := bayesUpdate π (fun θ => L true θ * L true θ)
      (fun θ => mul_nonneg (hL0 true θ) (hL0 true θ)) hZ12
    let P_lin := linearMix P₁ P₁
    let J : Bool × Bool × Bool → ℝ := fun p => π.pmf p.1 * L p.2.1 p.1 * L p.2.2 p.1
    let bet0 : Bool × Bool × Bool → ℝ := fun p =>
      ((if p.1 = true ∧ p.2.1 = true ∧ p.2.2 = true then (1 : ℝ) else 0) - 9 / 32) +
      (15 / 64 - (if p.2.1 = true ∧ p.2.2 = true then (3 / 4 : ℝ) else 0))
    let bet1 : Bool → Bool → Bool → ℝ := fun o₁ o₂ θ =>
      if o₁ = true ∧ o₂ = true then (3 / 4 : ℝ) - (if θ = true then 1 else 0) else 0
    P_exact.pmf true = 9 / 10 ∧
    P_lin.pmf true = 3 / 4 ∧
    P_lin.pmf true ≠ P_exact.pmf true ∧
    (∑ p : Bool × Bool × Bool, J p * bet0 p = 0) ∧
    (P_lin.expect (bet1 true true) = 0) ∧
    (∀ p : Bool × Bool × Bool, bet0 p + bet1 p.2.1 p.2.2 p.1 = -(3 / 64)) := by
  intro π L hL0 hZ1 hZ12 P₁ P_exact P_lin J bet0 bet1
  have hP1_t : P₁.pmf true = 3 / 4 := by
    simp [P₁, bayesUpdate, π, L]; norm_num
  have hP1_f : P₁.pmf false = 1 / 4 := by
    simp [P₁, bayesUpdate, π, L]; norm_num
  have hPex_t : P_exact.pmf true = 9 / 10 := by
    simp [P_exact, bayesUpdate, π, L]; norm_num
  have hPlin_t : P_lin.pmf true = 3 / 4 := by
    simp [P_lin, linearMix, hP1_t]
  have hPlin_f : P_lin.pmf false = 1 / 4 := by
    simp [P_lin, linearMix, hP1_f]
  refine ⟨hPex_t, hPlin_t, by rw [hPlin_t, hPex_t]; norm_num, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [J, bet0, π, L]
    norm_num
  · unfold Bounded.Dist.expect
    rw [Fintype.sum_bool, hPlin_t, hPlin_f]
    simp [bet1]
    norm_num
  · rintro ⟨θ, o₁, o₂⟩
    cases θ <;> cases o₁ <;> cases o₂ <;> simp [bet0, bet1] <;> norm_num

/-! ### Part III: The Prosthetic Hippocampus Separation Theorem -/

/-- Every finite set `F` of cardinality at least `2` admits a fixed-point-free permutation
(derangement) supported on `F`. -/
theorem exists_derangement_of_two_le_card {α : Type*} [DecidableEq α]
    (F : Finset α) (hcard : 2 ≤ F.card) :
    ∃ σ : α → α,
      (∀ x ∈ F, σ x ∈ F) ∧
      (∀ x ∈ F, σ x ≠ x) ∧
      Function.Bijective σ := by
  classical
  have hm : 0 < F.card := by omega
  let e : {x // x ∈ F} ≃ Fin F.card :=
    (Fintype.equivFin {x // x ∈ F}).trans (Equiv.cast (by rw [Fintype.card_coe]))
  let step : Fin F.card → Fin F.card := fun i => ⟨(i.val + 1) % F.card, Nat.mod_lt _ hm⟩
  let back : Fin F.card → Fin F.card := fun i => ⟨(i.val + F.card - 1) % F.card, Nat.mod_lt _ hm⟩
  have hsb : ∀ i : Fin F.card, back (step i) = i := fun i => by
    apply Fin.ext
    dsimp [step, back]
    have hi : i.val < F.card := i.isLt
    by_cases hlast : i.val + 1 < F.card
    · rw [Nat.mod_eq_of_lt hlast]
      have h1 : i.val + 1 + F.card - 1 = i.val + F.card := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = F.card := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have hbs : ∀ i : Fin F.card, step (back i) = i := fun i => by
    apply Fin.ext
    dsimp [step, back]
    have hi : i.val < F.card := i.isLt
    by_cases hzero : i.val = 0
    · have hmod : (F.card - 1) % F.card = F.card - 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : F.card - 1 + 1 = F.card := by omega
      rw [hzero, Nat.zero_add, hmod, h1, Nat.mod_self]
    · have h1 : i.val + F.card - 1 = (i.val - 1) + F.card := by omega
      have hmod : (i.val - 1) % F.card = i.val - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h1, Nat.add_mod_right, hmod, h2, Nat.mod_eq_of_lt hi]
  have hne_step : ∀ i : Fin F.card, step i ≠ i := fun i h => by
    have hv := congrArg Fin.val h
    dsimp [step] at hv
    have hi : i.val < F.card := i.isLt
    by_cases hlast : i.val + 1 < F.card
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have heq : i.val + 1 = F.card := by omega
      rw [heq, Nat.mod_self] at hv; omega
  let σ : α → α := fun x => if hx : x ∈ F then (e.symm (step (e ⟨x, hx⟩))).val else x
  let τ : α → α := fun x => if hx : x ∈ F then (e.symm (back (e ⟨x, hx⟩))).val else x
  have hmem_σ : ∀ x ∈ F, σ x ∈ F := fun x hx => by
    simp only [σ, hx, ↓reduceDIte]
    exact (e.symm (step (e ⟨x, hx⟩))).property
  have hmem_τ : ∀ x ∈ F, τ x ∈ F := fun x hx => by
    simp only [τ, hx, ↓reduceDIte]
    exact (e.symm (back (e ⟨x, hx⟩))).property
  have hleft : Function.LeftInverse τ σ := fun x => by
    by_cases hx : x ∈ F
    · have hsx : σ x ∈ F := hmem_σ x hx
      simp only [τ, hsx, ↓reduceDIte]
      have hsub : (⟨σ x, hsx⟩ : {y // y ∈ F}) = e.symm (step (e ⟨x, hx⟩)) := by
        apply Subtype.ext
        simp only [σ, hx, ↓reduceDIte]
      rw [hsub, Equiv.apply_symm_apply, hsb, Equiv.symm_apply_apply]
    · simp only [σ, τ, hx, ↓reduceDIte]
  have hright : Function.RightInverse τ σ := fun x => by
    by_cases hx : x ∈ F
    · have htx : τ x ∈ F := hmem_τ x hx
      simp only [σ, htx, ↓reduceDIte]
      have hsub : (⟨τ x, htx⟩ : {y // y ∈ F}) = e.symm (back (e ⟨x, hx⟩)) := by
        apply Subtype.ext
        simp only [τ, hx, ↓reduceDIte]
      rw [hsub, Equiv.apply_symm_apply, hbs, Equiv.symm_apply_apply]
    · simp only [σ, τ, hx, ↓reduceDIte]
  refine ⟨σ, hmem_σ, ?_, hleft.injective, hright.surjective⟩
  intro x hx hfix
  simp only [σ, hx, ↓reduceDIte] at hfix
  have hsub : e.symm (step (e ⟨x, hx⟩)) = ⟨x, hx⟩ := Subtype.ext hfix
  have hstep_eq : step (e ⟨x, hx⟩) = e ⟨x, hx⟩ := by
    have := congrArg e hsub
    simpa using this
  exact hne_step (e ⟨x, hx⟩) hstep_eq

/-- Working memory type after `T` compaction boundaries: uncompacted `BitVec N` at `T = 0`, and
`B`-bit compacted memory `BitVec B` after any `T ≥ 1` compaction boundaries. -/
def CompactingMemory (N B : ℕ) : ℕ → Type
  | 0 => BitVec N
  | _ + 1 => BitVec B

/-- A standalone agent executing across `T` compaction boundaries on `N`-bit instances with `B`-bit
compacted memory and no external sound verifier (only an untrusted external scratchpad). -/
structure StandaloneAgent (N B T : ℕ) where
  /-- State retained after `T` compaction boundaries. -/
  finalState : BitVec N → CompactingMemory N B T
  /-- Decision procedure testing an untrusted candidate `BitVec N` using retained memory. -/
  decide : CompactingMemory N B T → BitVec N → Bool

/-- Build a multi-cycle standalone `B`-bit agent from an initial compaction `initCompact` followed
by `T'` successive `B`-bit recompaction boundaries. -/
def StandaloneAgent.ofCycles {N B : ℕ} :
    ∀ {T' : ℕ}, (BitVec N → BitVec B) → (Fin T' → BitVec B → BitVec B) →
      (BitVec B → BitVec N → Bool) → StandaloneAgent N B (T' + 1)
  | 0, init, _, dec => ⟨init, dec⟩
  | _ + 1, init, recomp, dec =>
    let prev := StandaloneAgent.ofCycles init (fun i => recomp i.castSucc) dec
    ⟨fun x => recomp (Fin.last _) (prev.finalState x), dec⟩

/-- Expected verification error of a standalone agent against an untrusted scratchpad that
supplies the true instance `x` with probability `1 / 2` and a corrupted candidate `corrupt x`
with probability `1 / 2` (under uniform `x : BitVec N`). -/
noncomputable def standaloneVerifyError {N B T : ℕ} (A : StandaloneAgent N B T)
    (corrupt : BitVec N → BitVec N) : ℝ :=
  (Bounded.Dist.uniform N).expect fun x =>
    (1 / 2 : ℝ) * (if A.decide (A.finalState x) x = false then 1 else 0) +
    (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ A.decide (A.finalState x) (corrupt x) = true then 1 else 0)

/-- **Sharpness at `T = 0` (`standalone_zero_compactions_exact`)**:
With zero compaction boundaries (`T = 0`), a standalone agent retains full `N`-bit memory and
achieves exact `0` verification error against every scratchpad corruption strategy. -/
theorem standalone_zero_compactions_exact (N B : ℕ) :
    let A : StandaloneAgent N B 0 := ⟨id, fun (m : BitVec N) (c : BitVec N) => decide (c = m)⟩
    ∀ corrupt : BitVec N → BitVec N, standaloneVerifyError A corrupt = 0 := by
  intro A corrupt
  unfold standaloneVerifyError
  have hzero : ∀ x : BitVec N,
      (1 / 2 : ℝ) * (if A.decide (A.finalState x) x = false then 1 else 0) +
      (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ A.decide (A.finalState x) (corrupt x) = true then 1 else 0) =
      0 := by
    intro x
    by_cases h : corrupt x = x
    · simp [A, h]
    · simp [A, h]
  simp_rw [hzero]
  exact Bounded.Dist.expect_const _ 0

/-- **Part A — Standalone `B`-Bit Impossibility (`standalone_bounded_agent_impossibility`)**:
For any `B < N` and any `T ≥ 1` compaction boundaries, every standalone `B`-bit agent `A` faces a
fiber-preserving scratchpad corruption `corrupt : BitVec N → BitVec N` such that:
1. `standaloneVerifyError A corrupt ≥ (1 / 2) * (1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ)))` (`> 0`);
2. If `A` has zero false negatives on honest instances (`∀ x, A.decide (A.finalState x) x = true`),
   then `A` accepts strictly corrupted certificates (`corrupt x ≠ x`) on at least `2 ^ N - 2 ^ B`
   instances (at least fraction `1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ))`). -/
theorem standalone_bounded_agent_impossibility {N B T : ℕ} (hBN : B < N) (hT : 1 ≤ T)
    (A : StandaloneAgent N B T) :
    ∃ corrupt : BitVec N → BitVec N,
      (∀ x, A.finalState (corrupt x) = A.finalState x) ∧
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ))) ≤ standaloneVerifyError A corrupt ∧
      ((∀ x, A.decide (A.finalState x) x = true) →
        2 ^ N - 2 ^ B ≤ (univ.filter fun x : BitVec N =>
          corrupt x ≠ x ∧ A.decide (A.finalState x) (corrupt x) = true).card) := by
  classical
  cases T with
  | zero => omega
  | succ T' =>
    let fState : BitVec N → BitVec B := A.finalState
    let fDec : BitVec B → BitVec N → Bool := A.decide
    let fiber : BitVec B → Finset (BitVec N) := fun m => univ.filter fun x => fState x = m
    have hderang : ∀ m : BitVec B,
        ∃ σ : BitVec N → BitVec N,
          (∀ x ∈ fiber m, σ x ∈ fiber m) ∧
          (2 ≤ (fiber m).card → ∀ x ∈ fiber m, σ x ≠ x) ∧
          Function.Bijective σ := by
      intro m
      by_cases h2 : 2 ≤ (fiber m).card
      · obtain ⟨σ, hmem, hne, hbij⟩ := exists_derangement_of_two_le_card (fiber m) h2
        exact ⟨σ, hmem, fun _ => hne, hbij⟩
      · exact ⟨id, fun _ hx => hx, fun h => (h2 h).elim, Function.bijective_id⟩
    choose σ_of hσ_mem hσ_ne hσ_bij using hderang
    let corrupt : BitVec N → BitVec N := fun x => σ_of (fState x) x
    have hcorrupt_fiber : ∀ x : BitVec N, fState (corrupt x) = fState x := by
      intro x
      have hx : x ∈ fiber (fState x) := mem_filter.mpr ⟨mem_univ _, rfl⟩
      exact (mem_filter.mp (hσ_mem (fState x) x hx)).2
    let bigBuckets : Finset (BitVec B) := univ.filter fun m => 2 ≤ (fiber m).card
    let smallBuckets : Finset (BitVec B) := univ.filter fun m => (fiber m).card < 2
    have hpart_total : ∑ m : BitVec B, (fiber m).card = 2 ^ N := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fState)
        (s := (univ : Finset (BitVec N))) (t := (univ : Finset (BitVec B)))
        (fun _ _ => mem_univ _)
      rw [Finset.card_univ, card_bitVec] at hsum
      exact hsum.symm
    have hsmall_le : ∑ m ∈ smallBuckets, (fiber m).card ≤ 2 ^ B := by
      calc ∑ m ∈ smallBuckets, (fiber m).card
          ≤ ∑ _m ∈ smallBuckets, 1 := Finset.sum_le_sum fun m hm => by
            have := (mem_filter.mp hm).2; omega
        _ = smallBuckets.card := by simp
        _ ≤ (univ : Finset (BitVec B)).card := Finset.card_le_univ _
        _ = 2 ^ B := by rw [Finset.card_univ, card_bitVec]
    have hbig_add_small :
        (∑ m ∈ bigBuckets, (fiber m).card) + (∑ m ∈ smallBuckets, (fiber m).card) = 2 ^ N := by
      have hdisj : Disjoint bigBuckets smallBuckets := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h1 := (mem_filter.mp hm1).2
        have h2 := (mem_filter.mp hm2).2
        omega
      have hunion : bigBuckets ∪ smallBuckets = univ := by
        ext m
        simp only [Finset.mem_union, mem_filter, mem_univ, true_and, bigBuckets, smallBuckets]
        exact iff_true_intro (le_or_gt 2 (fiber m).card)
      rw [← Finset.sum_union hdisj, hunion, hpart_total]
    have hbig_ge_nat : 2 ^ N - 2 ^ B ≤ ∑ m ∈ bigBuckets, (fiber m).card := by omega
    have hpow_le : (2 : ℕ) ^ B ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hBN.le
    have hbucket_err : ∀ m ∈ bigBuckets,
        ∑ x ∈ fiber m,
          ((1 / 2 : ℝ) * (if fDec (fState x) x = false then 1 else 0) +
           (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true then 1 else 0)) =
          (1 / 2 : ℝ) * ((fiber m).card : ℝ) := by
      intro m hm
      have h2 : 2 ≤ (fiber m).card := (mem_filter.mp hm).2
      rw [Finset.sum_add_distrib]
      have hsum1 : ∑ x ∈ fiber m,
          (1 / 2 : ℝ) * (if fDec (fState x) x = false then 1 else 0) =
          (1 / 2 : ℝ) * ∑ x ∈ fiber m, (if fDec m x = false then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2]
      have hsum2 : ∑ x ∈ fiber m,
          (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true then 1 else 0) =
          (1 / 2 : ℝ) * ∑ y ∈ fiber m, (if fDec m y = true then (1 : ℝ) else 0) := by
        have hrew : ∑ x ∈ fiber m,
            (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true then 1 else 0) =
            (1 / 2 : ℝ) * ∑ x ∈ fiber m, (if fDec m (σ_of m x) = true then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hfx : fState x = m := (mem_filter.mp hx).2
          have hne : σ_of m x ≠ x := hσ_ne m h2 x hx
          simp [corrupt, hfx, hne]
        rw [hrew]
        congr 1
        refine Finset.sum_bij (fun x _ => σ_of m x) ?_ ?_ ?_ ?_
        · intro x hx; exact hσ_mem m x hx
        · intro x₁ _ x₂ _ h; exact (hσ_bij m).1 h
        · intro y hy
          obtain ⟨x, hx_eq⟩ := (hσ_bij m).2 y
          have hx_mem : x ∈ fiber m := by
            by_contra hnot
            have himg : (fiber m).image (σ_of m) ⊆ fiber m := fun z hz => by
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              exact hσ_mem m w hw
            have hcard_eq : ((fiber m).image (σ_of m)).card = (fiber m).card :=
              Finset.card_image_of_injective _ (hσ_bij m).1
            have himg_eq : (fiber m).image (σ_of m) = fiber m :=
              Finset.eq_of_subset_of_card_le himg hcard_eq.ge
            have hy' : y ∈ (fiber m).image (σ_of m) := himg_eq.symm ▸ hy
            obtain ⟨w, hw, hwy⟩ := Finset.mem_image.mp hy'
            have hwx : w = x := (hσ_bij m).1 (hwy.trans hx_eq.symm)
            exact hnot (hwx ▸ hw)
          exact ⟨x, hx_mem, hx_eq⟩
        · intro _ _; rfl
      rw [hsum1, hsum2, ← mul_add, ← Finset.sum_add_distrib]
      have hones : ∀ x ∈ fiber m,
          (if fDec m x = false then (1 : ℝ) else 0) +
          (if fDec m x = true then (1 : ℝ) else 0) = 1 := by
        intro x _
        cases fDec m x <;> norm_num
      rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨corrupt, hcorrupt_fiber, ?_, ?_⟩
    · unfold standaloneVerifyError
      rw [Bounded.Dist.expect_uniform]
      change (2 : ℝ)⁻¹ ^ N * ∑ x : BitVec N,
          ((1 / 2 : ℝ) * (if fDec (fState x) x = false then 1 else 0) +
           (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true then 1 else 0)) ≥ _
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fState)
        (fun _ _ => mem_univ _)]
      have hnonneg_all : ∀ m : BitVec B,
          0 ≤ ∑ x ∈ fiber m,
            ((1 / 2 : ℝ) * (if fDec (fState x) x = false then 1 else 0) +
             (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true then 1 else 0)) := by
        intro m
        refine Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_ <;> (split_ifs <;> norm_num)
      have hsub_sum :
          (1 / 2 : ℝ) * ((∑ m ∈ bigBuckets, (fiber m).card : ℕ) : ℝ) ≤
          ∑ m : BitVec B, ∑ x ∈ fiber m,
            ((1 / 2 : ℝ) * (if fDec (fState x) x = false then 1 else 0) +
             (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true then 1 else 0)) := by
        have h1 : ∑ m ∈ bigBuckets, (1 / 2 : ℝ) * ((fiber m).card : ℝ) =
            (1 / 2 : ℝ) * ((∑ m ∈ bigBuckets, (fiber m).card : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
        rw [← h1]
        calc ∑ m ∈ bigBuckets, (1 / 2 : ℝ) * ((fiber m).card : ℝ)
            = ∑ m ∈ bigBuckets, ∑ x ∈ fiber m,
                ((1 / 2 : ℝ) * (if fDec (fState x) x = false then 1 else 0) +
                 (1 / 2 : ℝ) * (if corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true then 1 else 0)) :=
              Finset.sum_congr rfl fun m hm => (hbucket_err m hm).symm
          _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hnonneg_all
      have hcast_big : ((2 ^ N - 2 ^ B : ℕ) : ℝ) ≤ ((∑ m ∈ bigBuckets, (fiber m).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hbig_ge_nat
      have hsub_real : ((2 ^ N - 2 ^ B : ℕ) : ℝ) = (2 : ℝ) ^ N - (2 : ℝ) ^ B := by
        rw [Nat.cast_sub hpow_le]; push_cast; rfl
      have hzpow : (2 : ℝ) ^ ((B : ℤ) - (N : ℤ)) = (2 : ℝ) ^ B * (2 : ℝ)⁻¹ ^ N := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
          inv_pow]
      have hpow_pos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
      have h2N_cancel : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      calc (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ)))
          = (2 : ℝ)⁻¹ ^ N * ((1 / 2 : ℝ) * ((2 : ℝ) ^ N - (2 : ℝ) ^ B)) := by
            rw [hzpow]; linear_combination (1 / 2 : ℝ) * h2N_cancel.symm
        _ = (2 : ℝ)⁻¹ ^ N * ((1 / 2 : ℝ) * ((2 ^ N - 2 ^ B : ℕ) : ℝ)) := by rw [hsub_real]
        _ ≤ (2 : ℝ)⁻¹ ^ N * ((1 / 2 : ℝ) * ((∑ m ∈ bigBuckets, (fiber m).card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcast_big (by norm_num)) hpow_pos
        _ ≤ _ := mul_le_mul_of_nonneg_left hsub_sum hpow_pos
    · intro hNoFN
      have hsub_big : bigBuckets.biUnion fiber ⊆
          univ.filter (fun x : BitVec N => corrupt x ≠ x ∧ fDec (fState x) (corrupt x) = true) := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
        have h2 : 2 ≤ (fiber m).card := (mem_filter.mp hm).2
        have hfx : fState x = m := (mem_filter.mp hxm).2
        have hne : corrupt x ≠ x := by
          dsimp [corrupt]; rw [hfx]; exact hσ_ne m h2 x hxm
        have hacc : fDec (fState x) (corrupt x) = true := by
          rw [← hcorrupt_fiber x]
          exact hNoFN (corrupt x)
        exact mem_filter.mpr ⟨mem_univ _, hne, hacc⟩
      have hdisj_fibers : Set.PairwiseDisjoint (↑bigBuckets : Set (BitVec B)) fiber := by
        intro m₁ _ m₂ _ hne
        change Disjoint (fiber m₁) (fiber m₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
      have hcard_union : (bigBuckets.biUnion fiber).card = ∑ m ∈ bigBuckets, (fiber m).card :=
        Finset.card_biUnion hdisj_fibers
      exact hbig_ge_nat.trans (hcard_union ▸ Finset.card_le_card hsub_big)

/-! #### Part B: `O(1)`-State Sound `Σ₁⁰` Chain Verifier & Zero-Drift Theorem -/

/-- A `D`-step deduction certificate from axiom `root` to conclusion `goal` under local inference
rule `validStep : Clause → Clause → Bool`. -/
def ValidChain {Clause : Type*} (validStep : Clause → Clause → Bool)
    (D : ℕ) (root goal : Clause) (cert : Fin (D + 1) → Clause) : Prop :=
  cert 0 = root ∧
  cert (Fin.last D) = goal ∧
  ∀ i : Fin D, validStep (cert i.castSucc) (cert i.succ) = true

/-- Streaming `O(1)`-working-memory recursive step checker: holds only the current clause and step
counter, independent of proof depth `D`. -/
def verifyChainSteps {Clause : Type*} (validStep : Clause → Clause → Bool) :
    ∀ {D : ℕ}, (Fin (D + 1) → Clause) → Bool
  | 0, _ => true
  | _ + 1, cert =>
    validStep (cert 0) (cert 1) && verifyChainSteps validStep (fun i => cert i.succ)

theorem verifyChainSteps_eq_true_iff {Clause : Type*} (validStep : Clause → Clause → Bool) :
    ∀ {D : ℕ} (cert : Fin (D + 1) → Clause),
      verifyChainSteps validStep cert = true ↔
        ∀ i : Fin D, validStep (cert i.castSucc) (cert i.succ) = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | D + 1, cert => by
    unfold verifyChainSteps
    rw [Bool.and_eq_true, verifyChainSteps_eq_true_iff validStep]
    constructor
    · rintro ⟨h0, hrest⟩ i
      refine Fin.cases ?_ (fun j => hrest j) i
      exact h0
    · intro hall
      exact ⟨hall 0, fun j => hall j.succ⟩

/-- Complete `O(1)`-state `Σ₁⁰` chain verifier checking boundary digest `(root, goal)` and all
`D` local inference steps of an untrusted certificate. -/
def verifyChain {Clause : Type*} [DecidableEq Clause] (validStep : Clause → Clause → Bool)
    (D : ℕ) (root goal : Clause) (cert : Fin (D + 1) → Clause) : Bool :=
  decide (cert 0 = root) && decide (cert (Fin.last D) = goal) && verifyChainSteps validStep cert

/-- Exact soundness and completeness of the `O(1)`-state chain verifier `verifyChain`. -/
theorem verifyChain_iff_validChain {Clause : Type*} [DecidableEq Clause]
    (validStep : Clause → Clause → Bool) (D : ℕ) (root goal : Clause)
    (cert : Fin (D + 1) → Clause) :
    verifyChain validStep D root goal cert = true ↔ ValidChain validStep D root goal cert := by
  unfold verifyChain ValidChain
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    verifyChainSteps_eq_true_iff, and_assoc]

/-- A Prosthetic Hippocampus agent with `B`-bit working memory (`B ≥ digest_size`) coupled to an
untrusted external certificate store and a sound `Σ₁⁰` verifier `V : InstanceDigest → Cert → Bool`.
Across arbitrarily many compaction cycles `T`, the agent retains only the fixed-size digest in
working memory (embedding `encode : InstanceDigest → BitVec B` with left-inverse `decode`) and
re-verifies any externally retrieved certificate via `V`. -/
structure ProstheticAgent (InstanceDigest Cert : Type*) (B : ℕ) where
  /-- Lossless embedding of the specification digest into `B`-bit working memory (`B ≥ digest_size`). -/
  encode : InstanceDigest → BitVec B
  /-- Extraction of the digest from `B`-bit working memory. -/
  decode : BitVec B → InstanceDigest
  /-- Round-trip fidelity of the digest in `B`-bit working memory. -/
  decode_encode : ∀ d, decode (encode d) = d
  /-- Sound external verifier `V`. -/
  verify : InstanceDigest → Cert → Bool

/-- Working memory state of a Prosthetic Hippocampus agent after `T` compaction cycles (each
cycle preserves the fixed-size digest via `encode ∘ decode`, shedding arbitrary intermediate
scratch state). -/
def ProstheticAgent.stateAfter {InstanceDigest Cert : Type*} {B : ℕ}
    (P : ProstheticAgent InstanceDigest Cert B) : ℕ → InstanceDigest → BitVec B
  | 0, d => P.encode d
  | t + 1, d => P.encode (P.decode (P.stateAfter t d))

theorem ProstheticAgent.stateAfter_eq {InstanceDigest Cert : Type*} {B : ℕ}
    (P : ProstheticAgent InstanceDigest Cert B) (T : ℕ) (d : InstanceDigest) :
    P.stateAfter T d = P.encode d := by
  induction T with
  | zero => rfl
  | succ t ih => simp [ProstheticAgent.stateAfter, ih, P.decode_encode]

/-- Decision of a Prosthetic Hippocampus agent at compaction cycle `T` on an untrusted candidate
certificate `π`. -/
def ProstheticAgent.decideAt {InstanceDigest Cert : Type*} {B : ℕ}
    (P : ProstheticAgent InstanceDigest Cert B) (T : ℕ) (d : InstanceDigest) (π : Cert) : Bool :=
  P.verify (P.decode (P.stateAfter T d)) π

/-- **The Prosthetic Hippocampus Separation Theorem (`prosthetic_verifier_separation`)**:
1. **Part A (Standalone `B`-Bit Impossibility):** For any `B < N` and any `T ≥ 1` compaction
   cycles, every standalone `B`-bit agent `A` (with no sound external verifier) suffers expected
   error `≥ (1 / 2) * (1 - 2^(B - N))` under a fiber-preserving scratchpad corruption (or accepts
   corrupted certificates on `≥ 2^N - 2^B` instances if it has zero false negatives).
2. **Part B (`O(1)`-State Sound Verifier Zero-Drift Theorem):** Any Prosthetic Hippocampus agent
   with `B`-bit working memory holding an instance digest (`B ≥ digest_size`) coupled to an
   untrusted external certificate store and a sound verifier `V` (`V d π = true ↔ Valid d π`)
   achieves **exact zero semantic drift** across arbitrarily many compaction cycles `T : ℕ`
   (`P.decideAt T d π = true ↔ Valid d π`) and **exact zero decision regret** on any distribution
   of honest and corrupted certificates (including `D`-step `verifyChain` deductions for
   arbitrarily large `D : ℕ`). -/
theorem prosthetic_verifier_separation
    {N B T : ℕ} (hBN : B < N) (hT : 1 ≤ T)
    (A : StandaloneAgent N B T)
    {InstanceDigest Cert : Type*} (Valid : InstanceDigest → Cert → Prop)
    (P : ProstheticAgent InstanceDigest Cert B)
    (hSound : ∀ d π, P.verify d π = true ↔ Valid d π) :
    (∃ corrupt : BitVec N → BitVec N,
      (∀ x, A.finalState (corrupt x) = A.finalState x) ∧
      (1 / 2 : ℝ) * (1 - (2 : ℝ) ^ ((B : ℤ) - (N : ℤ))) ≤ standaloneVerifyError A corrupt) ∧
    (∀ (t : ℕ) (d : InstanceDigest) (π : Cert),
      P.decideAt t d π = true ↔ Valid d π) ∧
    (∀ (t : ℕ) (d : InstanceDigest) (π_honest π_bad : Cert),
      Valid d π_honest → ¬ Valid d π_bad →
      (if P.decideAt t d π_honest = false then (1 : ℝ) else 0) +
      (if P.decideAt t d π_bad = true then (1 : ℝ) else 0) = 0) := by
  obtain ⟨corrupt, hfib, herr, _⟩ := standalone_bounded_agent_impossibility hBN hT A
  have hzero_drift : ∀ (t : ℕ) (d : InstanceDigest) (π : Cert),
      P.decideAt t d π = true ↔ Valid d π := by
    intro t d π
    unfold ProstheticAgent.decideAt
    rw [P.stateAfter_eq, P.decode_encode, hSound]
  refine ⟨⟨corrupt, hfib, herr⟩, hzero_drift, ?_⟩
  intro t d π_honest π_bad hHon hBad
  have h1 : P.decideAt t d π_honest = true := (hzero_drift t d π_honest).mpr hHon
  have h2 : P.decideAt t d π_bad = false :=
    Bool.eq_false_iff.mpr fun ht => hBad ((hzero_drift t d π_bad).mp ht)
  simp [h1, h2]

/-- **Concrete Inhabited Separation Witness (`prosthetic_hippocampus_concrete_witness`)**:
With `B = 2` bits of working memory, `N = 4` instance bits (`2^2 < 2^4`), arbitrary proof depth
`D : ℕ`, and arbitrary compaction count `T ≥ 1`:
- Every standalone `2`-bit agent suffers error at least `3 / 8` under scratchpad corruption;
- A `2`-bit Prosthetic Hippocampus agent storing a 2-bit `(root, goal) : Bool × Bool` digest
  coupled to the `O(1)`-state `D`-step `verifyChain` verifier (for bit-flip deduction chains)
  achieves exact `0` error and `0` semantic drift across all `T` compaction cycles and all proof
  depths `D` (with explicit valid and corrupted `D`-step certificates). -/
theorem prosthetic_hippocampus_concrete_witness (D T : ℕ) (hT : 1 ≤ T)
    (A : StandaloneAgent 4 2 T) :
    let validStep : Bool → Bool → Bool := fun a b => b == !a
    let enc : Bool × Bool → BitVec 2 := fun rg =>
      BitVec.ofNat 2 ((if rg.1 then 2 else 0) + (if rg.2 then 1 else 0))
    let dec : BitVec 2 → Bool × Bool := fun v => (v.toNat / 2 == 1, v.toNat % 2 == 1)
    let P : ProstheticAgent (Bool × Bool) (Fin (D + 1) → Bool) 2 :=
      { encode := enc
        decode := dec
        decode_encode := by
          rintro ⟨r, g⟩
          cases r <;> cases g <;> decide
        verify := fun rg cert => verifyChain validStep D rg.1 rg.2 cert }
    let goal : Bool := if D % 2 = 0 then false else true
    let cert_honest : Fin (D + 1) → Bool := fun i => decide (i.val % 2 = 1)
    let cert_bad : Fin (D + 1) → Bool := fun _ => false
    (∃ corrupt : BitVec 4 → BitVec 4, (3 / 8 : ℝ) ≤ standaloneVerifyError A corrupt) ∧
    (P.decideAt T (false, goal) cert_honest = true) ∧
    (ValidChain validStep D false goal cert_honest) ∧
    (1 ≤ D → P.decideAt T (false, goal) cert_bad = false ∧
      ¬ ValidChain validStep D false goal cert_bad) := by
  intro validStep enc dec P goal cert_honest cert_bad
  have hsep := prosthetic_verifier_separation (N := 4) (B := 2) (T := T)
    (by decide) hT A (fun rg cert => ValidChain validStep D rg.1 rg.2 cert) P
    (fun rg cert => verifyChain_iff_validChain validStep D rg.1 rg.2 cert)
  have herr38 : ∃ corrupt : BitVec 4 → BitVec 4, (3 / 8 : ℝ) ≤ standaloneVerifyError A corrupt := by
    obtain ⟨corrupt, _, herr⟩ := hsep.1
    refine ⟨corrupt, le_trans ?_ herr⟩
    norm_num
  have hhon : ValidChain validStep D false goal cert_honest := by
    refine ⟨by simp [cert_honest], ?_, ?_⟩
    · simp only [cert_honest, Fin.val_last, goal]
      by_cases hpar : D % 2 = 0
      · simp [hpar]
      · have h1 : D % 2 = 1 := by omega
        simp [h1]
    · intro i
      simp only [validStep, cert_honest, Fin.val_castSucc, Fin.val_succ]
      by_cases hpar : i.val % 2 = 0
      · have h1 : (i.val + 1) % 2 = 1 := by omega
        simp [hpar, h1]
      · have h1 : i.val % 2 = 1 := by omega
        have h2 : (i.val + 1) % 2 = 0 := by omega
        simp [h1, h2]
  have hdec_hon : P.decideAt T (false, goal) cert_honest = true :=
    (hsep.2.1 T (false, goal) cert_honest).mpr hhon
  refine ⟨herr38, hdec_hon, hhon, ?_⟩
  intro hD
  have hnot_bad : ¬ ValidChain validStep D false goal cert_bad := by
    intro hbad
    have hstep0 := hbad.2.2 ⟨0, hD⟩
    simp [validStep, cert_bad] at hstep0
  have hdec_bad : P.decideAt T (false, goal) cert_bad = false :=
    Bool.eq_false_iff.mpr fun ht => hnot_bad ((hsep.2.1 T (false, goal) cert_bad).mp ht)
  exact ⟨hdec_bad, hnot_bad⟩

end SOA.Agency.Compaction
