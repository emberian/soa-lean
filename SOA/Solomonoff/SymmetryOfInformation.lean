import SOA.Solomonoff.Prefix.ConditionalCoding

/-!
# Symmetry of information

For optimal prefix machines `P` (for pairs), `V` (for the first component) and an optimal
conditional prefix machine `W` (conditions: a first component together with a number),

  `K(x, y) = K(x) + K(y | x, K(x)) + O(1)`

(`symmetry_of_information`; Levin, Gács, Chaitin). The condition is `x` *together with its
complexity*; this is the form in which the identity holds with an additive constant.

## The easy direction

Concatenate a program `p` for `x` with a program for `y` given `(x, p)`
(`PrefixMachine.pairWith`): `K(x, y) ≤ |p| + K(y | x, p) + c` for every program `p` of `x`
(`PrefixMachine.Optimal.KP_pair_le`), in particular for a shortest one. Conditioning on
`(x, |p|)` instead is the special case `PrefixMachine.Optimal.KP_pair_le_length`.

## The hard direction

By the coding theorem in sum form (`PrefixMachine.Optimal.tsum_programs_le`), the programs `r`
of `P` whose output has first component `x` have total weight at most `2 ^ c * 2^{-K(x)}`, and so
do the weights `2^{-K(x, y)}`, summed over `y` (`PrefixMachine.tsum_twoPowNeg_KP_pair_le`). So
the lower semicomputable `μ (x, k) y = 2^{k - c} 2^{-K(x, y)}` has a row summing to at most `1`
at `k = K(x)`, and the conditional coding theorem
(`CondPrefixMachine.Optimal.le_twoPowNeg_K`, which allows the other rows to overflow) gives
`K(x) + K(y | x, K(x)) ≤ K(x, y) + c` (`PrefixMachine.Optimal.add_K_le_KP`).

## Main results

* `PrefixMachine.Optimal.KP_pair_le`, `PrefixMachine.Optimal.KP_pair_le_length`: easy direction.
* `PrefixMachine.Optimal.add_K_le_KP`: hard direction.
* `symmetry_of_information`: both, for optimal machines.
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable InformationTheory KraftChaitin

variable {α β γ γ' : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable γ']

/-! ### Maps of machines -/

/-- Post-compose a prefix machine with a computable map. -/
def PrefixMachine.map (V : PrefixMachine α) (f : α → β) (hf : Computable f) : PrefixMachine β where
  run q := (V.run q).map f
  prefixFree := V.prefixFree
  comp := V.comp.map (hf.comp Computable.snd).to₂

/-- Pre-compose a conditional prefix machine with a computable map of conditions. -/
def CondPrefixMachine.comap (W : CondPrefixMachine γ β) (g : γ' → γ) (hg : Computable g) :
    CondPrefixMachine γ' β where
  run z := W.run (g z)
  prefixFree z := W.prefixFree (g z)
  comp := W.comp.comp (hg.comp Computable.fst) Computable.snd

@[simp] theorem CondPrefixMachine.K_comap (W : CondPrefixMachine γ β) (g : γ' → γ)
    (hg : Computable g) (z : γ') (y : β) : (W.comap g hg).K z y = W.K (g z) y := rfl

/-! ### The pairing machine -/

namespace PrefixMachine

variable (V : PrefixMachine α) (W : CondPrefixMachine (α × List Bool) β)

/-- `r` splits as a `V`-program `p` for `x` followed by a `W`-program for `y` given `(x, p)`. -/
def Splits (r : List Bool) (x : α) (y : β) : Prop :=
  ∃ j ≤ r.length, x ∈ V.run (r.take j) ∧ y ∈ W.run (x, r.take j) (r.drop j)

variable {V W}

theorem Splits.unique {r : List Bool} {x x' : α} {y y' : β} (h : Splits V W r x y)
    (h' : Splits V W r x' y') : (x, y) = (x', y') := by
  obtain ⟨j, hj, hx, hy⟩ := h
  obtain ⟨j', hj', hx', hy'⟩ := h'
  have hd : r.take j ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨x, hx⟩
  have hd' : r.take j' ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨x', hx'⟩
  have htake : r.take j = r.take j' := by
    rcases List.prefix_or_prefix_of_prefix (List.take_prefix j r) (List.take_prefix j' r) with
      hp | hp
    · exact V.prefixFree _ hd _ hd' hp
    · exact (V.prefixFree _ hd' _ hd hp).symm
  have hjj : j = j' := by
    have := congrArg List.length htake
    simp only [List.length_take] at this
    omega
  subst hjj
  obtain rfl := Part.mem_unique hx hx'
  obtain rfl := Part.mem_unique hy hy'
  rfl

variable (V W)

/-- The last prefix length of `r` at which `V` has halted within `s` steps. -/
noncomputable def pairIdx (r : List Bool) (s : ℕ) : ℕ :=
  Nat.findGreatest (fun j => (stageEval V.comp s (r.take j)).isSome) r.length

/-- Stage `s` of the pairing machine. -/
noncomputable def pairStage (r : List Bool) (s : ℕ) : Option (α × β) :=
  (stageEval V.comp s (r.take (V.pairIdx r s))).bind fun x =>
    (stageEval W.comp s ((x, r.take (V.pairIdx r s)), r.drop (V.pairIdx r s))).map fun y => (x, y)

variable {V W}

theorem pairStage_sound {r : List Bool} {s : ℕ} {x : α} {y : β}
    (h : pairStage V W r s = some (x, y)) : Splits V W r x y := by
  rw [pairStage, Option.bind_eq_some_iff] at h
  obtain ⟨x', hx', h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨y', hy', hxy⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  exact ⟨V.pairIdx r s, Nat.findGreatest_le _, stageEval_sound hx',
    stageEval_sound (hf := W.comp) hy'⟩

theorem pairStage_complete {r : List Bool} {x : α} {y : β} (h : Splits V W r x y) :
    ∃ s, pairStage V W r s = some (x, y) := by
  obtain ⟨j, hj, hx, hy⟩ := h
  obtain ⟨s₁, hs₁⟩ := stageEval_complete (hf := V.comp) hx
  obtain ⟨s₂, hs₂⟩ := stageEval_complete (hf := W.comp) (a := ((x, r.take j), r.drop j)) hy
  refine ⟨max s₁ s₂, ?_⟩
  have hV := stageEval_mono (le_max_left s₁ s₂) hs₁
  have hW := stageEval_mono (le_max_right s₁ s₂) hs₂
  have hidx : V.pairIdx r (max s₁ s₂) = j := by
    have hspec : (stageEval V.comp (max s₁ s₂) (r.take (V.pairIdx r (max s₁ s₂)))).isSome :=
      Nat.findGreatest_spec (P := fun j => (stageEval V.comp (max s₁ s₂) (r.take j)).isSome) hj
        (by simp [hV])
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hspec
    have hle : V.pairIdx r (max s₁ s₂) ≤ r.length := Nat.findGreatest_le _
    have hd : r.take j ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨x, hx⟩
    have hd' : r.take (V.pairIdx r (max s₁ s₂)) ∈ {q | (V.run q).Dom} :=
      Part.dom_iff_mem.2 ⟨x', stageEval_sound hx'⟩
    have htake : r.take (V.pairIdx r (max s₁ s₂)) = r.take j := by
      rcases List.prefix_or_prefix_of_prefix (List.take_prefix (V.pairIdx r (max s₁ s₂)) r)
        (List.take_prefix j r) with hp | hp
      · exact V.prefixFree _ hd' _ hd hp
      · exact (V.prefixFree _ hd _ hd' hp).symm
    have := congrArg List.length htake
    simp only [List.length_take] at this
    omega
  rw [pairStage, hidx, hV, Option.bind_some, hW, Option.map_some]

variable (V W)

theorem primrec_pairStage : Primrec₂ (pairStage V W) := by
  have hsome : Primrec fun b : (List Bool × ℕ) × ℕ =>
      (stageEval V.comp b.1.2 (b.1.1.take b.2)).isSome :=
    Primrec.option_isSome.comp ((primrec_stageEval V.comp).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
  have hidx : Primrec fun a : List Bool × ℕ => V.pairIdx a.1 a.2 :=
    Primrec.nat_findGreatest (Primrec.list_length.comp Primrec.fst)
      (Primrec.primrecPred (hsome.of_eq fun _ => by simp))
  have hx : Primrec fun a : List Bool × ℕ =>
      stageEval V.comp a.2 (a.1.take (V.pairIdx a.1 a.2)) :=
    (primrec_stageEval V.comp).comp Primrec.snd (Primrec.list_take.comp hidx Primrec.fst)
  have hidx' : Primrec fun b : (List Bool × ℕ) × α => V.pairIdx b.1.1 b.1.2 :=
    hidx.comp Primrec.fst
  have hr : Primrec fun b : (List Bool × ℕ) × α => b.1.1 := Primrec.fst.comp Primrec.fst
  have hy : Primrec fun b : (List Bool × ℕ) × α =>
      stageEval W.comp b.1.2 ((b.2, b.1.1.take (V.pairIdx b.1.1 b.1.2)),
        b.1.1.drop (V.pairIdx b.1.1 b.1.2)) :=
    (primrec_stageEval W.comp).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.list_take.comp hidx' hr))
        (Primrec.list_drop.comp hidx' hr))
  have hmap : Primrec fun b : (List Bool × ℕ) × α =>
      (stageEval W.comp b.1.2 ((b.2, b.1.1.take (V.pairIdx b.1.1 b.1.2)),
        b.1.1.drop (V.pairIdx b.1.1 b.1.2))).map fun y => (b.2, y) :=
    Primrec.option_map hy (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.option_bind hx hmap.to₂

/-- The pairing machine: on `p ++ q` with `V p = x` and `W (x, p) q = y`, output `(x, y)`. -/
noncomputable def pairWith : PrefixMachine (α × β) where
  run r := Nat.rfindOpt (pairStage V W r)
  prefixFree := by
    have hmem : ∀ {r : List Bool} {xy : α × β}, xy ∈ Nat.rfindOpt (pairStage V W r) →
        Splits V W r xy.1 xy.2 := fun h =>
      let ⟨_, hs⟩ := Nat.rfindOpt_spec h
      pairStage_sound hs
    intro r hr r' hr' hpre
    have h1 := hmem (Part.get_mem hr)
    have h2 := hmem (Part.get_mem hr')
    generalize (Nat.rfindOpt (pairStage V W r)).get hr = xy at h1
    generalize (Nat.rfindOpt (pairStage V W r')).get hr' = xy' at h2
    obtain ⟨x, y⟩ := xy
    obtain ⟨x', y'⟩ := xy'
    obtain ⟨j, hj, hx, hy⟩ := h1
    obtain ⟨j', hj', hx', hy'⟩ := h2
    obtain ⟨t, rfl⟩ := hpre
    have hd : r.take j ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨_, hx⟩
    have hd' : (r ++ t).take j' ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨_, hx'⟩
    have htake : r.take j = (r ++ t).take j' := by
      rcases List.prefix_or_prefix_of_prefix
        ((List.take_prefix j r).trans (List.prefix_append r t))
        (List.take_prefix j' (r ++ t)) with hp | hp
      · exact V.prefixFree _ hd _ hd' hp
      · exact (V.prefixFree _ hd' _ hd hp).symm
    have hjj : j' = j := by
      have := congrArg List.length htake
      simp only [List.length_take, List.length_append] at this hj'
      omega
    subst hjj
    rw [← htake] at hx' hy'
    obtain rfl := Part.mem_unique hx hx'
    rw [List.drop_append_of_le_length hj] at hy'
    have := W.prefixFree _ _ (Part.dom_iff_mem.2 ⟨_, hy⟩) _ (Part.dom_iff_mem.2 ⟨_, hy'⟩)
      (List.prefix_append _ _)
    rw [List.self_eq_append_right.1 this, List.append_nil]
  comp := Partrec.rfindOpt (primrec_pairStage V W).to_comp

theorem mem_run_pairWith {r : List Bool} {x : α} {y : β} :
    (x, y) ∈ (V.pairWith W).run r ↔ Splits V W r x y := by
  refine (mem_rfindOpt_of_unique fun {m n a b} h h' => ?_).trans
    ⟨fun ⟨_, hs⟩ => pairStage_sound hs, pairStage_complete⟩
  exact (pairStage_sound (x := a.1) (y := a.2) h).unique (pairStage_sound (x := b.1) (y := b.2) h')

/-- A program for `x` followed by a program for `y` given `x` and that program is a program for
the pair. -/
theorem KP_pairWith_le {p q : List Bool} {x : α} {y : β} (hx : x ∈ V.run p)
    (hy : y ∈ W.run (x, p) q) : (V.pairWith W).KP (x, y) ≤ (p.length + q.length : ℕ) := by
  have hs : Splits V W (p ++ q) x y :=
    ⟨p.length, by simp, by simpa using hx, by simpa using hy⟩
  simpa using KP_le _ ((mem_run_pairWith V W).2 hs)

end PrefixMachine

/-! ### The easy direction -/

/-- **Symmetry of information, easy direction.** For an optimal prefix machine `P` on pairs:
`K(x, y) ≤ |p| + K(y | x, p) + c` for every `V`-program `p` of `x`. -/
theorem PrefixMachine.Optimal.KP_pair_le {P : PrefixMachine (α × β)} (hP : P.Optimal)
    (V : PrefixMachine α) (W : CondPrefixMachine (α × List Bool) β) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (p : List Bool), x ∈ V.run p →
      P.KP (x, y) ≤ p.length + W.K (x, p) y + c := by
  obtain ⟨c, hc⟩ := hP (V.pairWith W)
  refine ⟨c, fun x y p hx => ?_⟩
  by_cases hK : W.K (x, p) y = ⊤
  · rw [hK, add_top, top_add]; exact le_top
  obtain ⟨q, hq, hql⟩ := CondPrefixMachine.exists_eq_K hK
  refine (hc (x, y)).trans (add_le_add_left ?_ _)
  rw [← hql]
  exact_mod_cast PrefixMachine.KP_pairWith_le V W hx hq

/-- **Symmetry of information, easy direction**, conditioning on `x` and the length of its
program: `K(x, y) ≤ K(x) + K(y | x, K(x)) + c`. -/
theorem PrefixMachine.Optimal.KP_pair_le_length {P : PrefixMachine (α × β)} (hP : P.Optimal)
    (V : PrefixMachine α) (W : CondPrefixMachine (α × ℕ) β) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (k : ℕ), V.KP x = k → P.KP (x, y) ≤ k + W.K (x, k) y + c := by
  have hg : Computable fun a : α × List Bool => (a.1, a.2.length) :=
    Computable.fst.pair (Computable.list_length.comp Computable.snd)
  obtain ⟨c, hc⟩ := hP.KP_pair_le V (W.comap _ hg)
  refine ⟨c, fun x y k hk => ?_⟩
  obtain ⟨p, hp, hpl⟩ := V.exists_eq_KP (by rw [hk]; exact ENat.natCast_ne_top k)
  have hlen : p.length = k := by exact_mod_cast hpl.trans hk
  have := hc x y p hp
  rwa [CondPrefixMachine.K_comap, hlen] at this

/-! ### The hard direction -/

open Classical in
/-- The weights `2^{-K(x, y)}` with first component `x` are at most the total weight of the
programs of `P` whose output has first component `x`. -/
theorem PrefixMachine.tsum_twoPowNeg_KP_pair_le (P : PrefixMachine (α × β)) (x : α) :
    ∑' y, twoPowNeg (P.KP (x, y)) ≤ ∑' r : List Bool,
      (if x ∈ (P.map Prod.fst Computable.fst).run r then (2⁻¹ : ℝ≥0∞) ^ r.length else 0) := by
  calc ∑' y, twoPowNeg (P.KP (x, y))
      ≤ ∑' y, ∑' r : List Bool, (if (x, y) ∈ P.run r then (2⁻¹ : ℝ≥0∞) ^ r.length else 0) := by
        refine tsum_le_tsum fun y => ?_
        by_cases hK : P.KP (x, y) = ⊤
        · rw [hK, twoPowNeg_top]; exact zero_le
        obtain ⟨r, hr, hrl⟩ := P.exists_eq_KP hK
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum r)
        rw [← hrl, twoPowNeg_coe, if_pos hr]
    _ = ∑' r : List Bool, ∑' y, (if (x, y) ∈ P.run r then (2⁻¹ : ℝ≥0∞) ^ r.length else 0) :=
        tsum_comm
    _ ≤ _ := by
        refine tsum_le_tsum fun r => ?_
        by_cases h : ∃ y, (x, y) ∈ P.run r
        · obtain ⟨y, hy⟩ := h
          have hm : x ∈ (P.map Prod.fst Computable.fst).run r :=
            (Part.mem_map_iff _).2 ⟨(x, y), hy, rfl⟩
          rw [tsum_eq_single y fun y' hy' =>
            if_neg fun h' => hy' (congrArg Prod.snd (Part.mem_unique h' hy)), if_pos hy, if_pos hm]
        · have h0 : ∀ y, (if (x, y) ∈ P.run r then (2⁻¹ : ℝ≥0∞) ^ r.length else 0) = 0 :=
            fun y => if_neg fun h' => h ⟨y, h'⟩
          simp only [h0, tsum_zero, zero_le]

/-- **Symmetry of information, hard direction**, from the conditional coding theorem. Let `V`
and `W` be optimal and `P` any prefix machine on pairs. The function
`μ (x, k) y = 2^{k - c} 2^{-K_P(x, y)}` is lower semicomputable, and its row at `k = K(x)` sums to
at most `1` by the coding theorem in sum form (`PrefixMachine.Optimal.tsum_programs_le`, with
constant `c`); the rows at other `k` may overflow, which `CondPrefixMachine.Optimal.le_twoPowNeg_K`
allows. So `K(x) + K(y | x, K(x)) ≤ K_P(x, y) + O(1)`. -/
theorem PrefixMachine.Optimal.add_K_le_KP {V : PrefixMachine α} (hV : V.Optimal)
    {W : CondPrefixMachine (α × ℕ) β} (hW : W.Optimal) (P : PrefixMachine (α × β)) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (k : ℕ), V.KP x = k → k + W.K (x, k) y ≤ P.KP (x, y) + c := by
  classical
  obtain ⟨c, hc⟩ := hV.tsum_programs_le (P.map Prod.fst Computable.fst)
  have hpow2 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hμ : LowerSemicomputable fun p : (α × ℕ) × β =>
      ((2 ^ p.1.2 : ℕ) : ℝ≥0∞) / ((2 ^ c : ℕ) : ℝ≥0∞) * twoPowNeg (P.KP (p.1.1, p.2)) :=
    (LowerSemicomputable.of_computable (g := fun p : (α × ℕ) × β => (2 ^ p.1.2, 2 ^ c))
      (Computable.pair (hpow2.to_comp.comp (Computable.const 2)
        (Computable.snd.comp Computable.fst)) (Computable.const _))).mul
      (P.lowerSemicomputable_twoPowNeg_KP.comp
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
  obtain ⟨c', hc'⟩ := hW.le_twoPowNeg_K (μ := fun (z : α × ℕ) (y : β) =>
    ((2 ^ z.2 : ℕ) : ℝ≥0∞) / ((2 ^ c : ℕ) : ℝ≥0∞) * twoPowNeg (P.KP (z.1, y))) hμ
  refine ⟨c + c', fun x y k hk => ?_⟩
  have hpow : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := fun n => by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hA : ((2 ^ k : ℕ) : ℝ≥0∞) / ((2 ^ c : ℕ) : ℝ≥0∞) = 2 ^ k * 2⁻¹ ^ c := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  have hbound := hc x
  rw [hk, twoPowNeg_coe] at hbound
  have hrow : ∑' y, ((2 ^ (x, k).2 : ℕ) : ℝ≥0∞) / ((2 ^ c : ℕ) : ℝ≥0∞) *
      twoPowNeg (P.KP ((x, k).1, y)) ≤ 1 := by
    rw [ENNReal.tsum_mul_left, hA]
    calc 2 ^ k * 2⁻¹ ^ c * ∑' y, twoPowNeg (P.KP (x, y))
        ≤ 2 ^ k * 2⁻¹ ^ c * (2 ^ c * 2⁻¹ ^ k) :=
          mul_le_mul_right ((P.tsum_twoPowNeg_KP_pair_le x).trans hbound) _
      _ = (2 ^ k * 2⁻¹ ^ k) * (2 ^ c * 2⁻¹ ^ c) := by ring
      _ = 1 := by rw [hpow, hpow, one_mul]
  have h := hc' (x, k) hrow y
  rw [hA] at h
  refine le_add_of_twoPowNeg_le ?_
  rw [twoPowNeg_add, twoPowNeg_coe]
  calc twoPowNeg (P.KP (x, y))
      = (2 ^ c * 2⁻¹ ^ k) * (2 ^ k * 2⁻¹ ^ c * twoPowNeg (P.KP (x, y))) := by
        rw [show (2 : ℝ≥0∞) ^ c * 2⁻¹ ^ k * (2 ^ k * 2⁻¹ ^ c * twoPowNeg (P.KP (x, y))) =
          (2 ^ k * 2⁻¹ ^ k) * (2 ^ c * 2⁻¹ ^ c) * twoPowNeg (P.KP (x, y)) by ring,
          hpow, hpow, one_mul, one_mul]
    _ ≤ (2 ^ c * 2⁻¹ ^ k) * (2 ^ c' * twoPowNeg (W.K (x, k) y)) := mul_le_mul_right h _
    _ = 2 ^ (c + c') * (2⁻¹ ^ k * twoPowNeg (W.K (x, k) y)) := by rw [pow_add]; ring

/-! ### Symmetry of information -/

/-- **Symmetry of information** (Kolmogorov–Levin; Gács, Chaitin for prefix complexity). For
optimal prefix machines `P` on pairs and `V` on first components, and an optimal conditional
prefix machine `W`:

  `K(x, y) = K(x) + K(y | x, K(x)) + O(1)`. -/
theorem symmetry_of_information {P : PrefixMachine (α × β)} (hP : P.Optimal)
    {V : PrefixMachine α} (hV : V.Optimal) {W : CondPrefixMachine (α × ℕ) β} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (y : β),
      P.KP (x, y) ≤ V.KP x + W.K (x, (V.KP x).toNat) y + c ∧
        V.KP x + W.K (x, (V.KP x).toNat) y ≤ P.KP (x, y) + c := by
  obtain ⟨c₁, h₁⟩ := hP.KP_pair_le_length V W
  obtain ⟨c₂, h₂⟩ := hV.add_K_le_KP hW P
  refine ⟨max c₁ c₂, fun x y => ?_⟩
  have hk : V.KP x = ((V.KP x).toNat : ℕ∞) := (ENat.natCast_toNat (hV.KP_lt_top x).ne).symm
  generalize (V.KP x).toNat = k at hk ⊢
  rw [hk]
  constructor
  · exact (h₁ x y k hk).trans (add_le_add_right (by exact_mod_cast le_max_left c₁ c₂) _)
  · exact (h₂ x y k hk).trans (add_le_add_right (by exact_mod_cast le_max_right c₁ c₂) _)

/-- Optimal machines of all three kinds exist, so `symmetry_of_information` is not vacuous. -/
example (α β : Type) [Primcodable α] [Primcodable β] :
    ∃ (P : PrefixMachine (α × β)) (V : PrefixMachine α) (W : CondPrefixMachine (α × ℕ) β)
      (c : ℕ), ∀ (x : α) (y : β),
        P.KP (x, y) ≤ V.KP x + W.K (x, (V.KP x).toNat) y + c ∧
          V.KP x + W.K (x, (V.KP x).toNat) y ≤ P.KP (x, y) + c := by
  obtain ⟨P, hP⟩ := PrefixMachine.exists_optimal (α × β)
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal α
  obtain ⟨W, hW⟩ := CondPrefixMachine.exists_optimal (α × ℕ) β
  exact ⟨P, V, W, symmetry_of_information hP hV hW⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.Optimal.KP_pair_le
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.add_K_le_KP
#print axioms SOA.Solomonoff.symmetry_of_information
