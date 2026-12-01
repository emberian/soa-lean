import SOA.Solomonoff.Prefix.ShortestProgram

/-!
# The statistics of description length (Gács, Theorem 1.7.1)

How many programs of length `n` does an object `x` have? Gács, Theorem 1.7.1: on his universal
interpreter `T`, the number `f(x, n)` of programs of length `n` for `x` satisfies
`log f(x, n) = n - K(x, n) + O(1)`, in the form (1.7.3) `2^{-n} f(x, n) =* m(x, n)`.

## Main definitions

* `PrefixMachine.SimUniversal V`: `V` is universal *by simulation*: for every prefix machine `G`
  there is a word `g` with `V(g p) = G(p)` for all `p` (Gács, Theorem 1.6.1, "`T(gp) = G(p)`").
  `univPrefix α`, the universal conditional machine of `SOA.Solomonoff.ConditionalComplexity`
  with trivial condition, is such a machine (`simUniversal_univPrefix`), and every such machine is
  optimal (`PrefixMachine.SimUniversal.optimal`).
* `PrefixMachine.progCount V x n`: the number of `V`-programs of length `n` for `x`.
* `padMachine P`: Gács's machine `G`, which on `β(r) v w` outputs `x` when `P(v) = (x, |p| + r)`.

## Main results

* `PrefixMachine.Optimal.progCount_mul_le`: the upper bound `2^{-n} f(x, n) ≤ 2^c 2^{-K(x, n)}`,
  for **every** prefix machine `V` (the left side is a lower semicomputable semimeasure in
  `(x, n)`).
* `PrefixMachine.SimUniversal.le_progCount`: the lower bound `f(x, n) ≥ 2^{n - K(x, n) - c}` for
  a machine universal by simulation, whenever `n ≥ K(x, n) + c`.
* `PrefixMachine.SimUniversal.progCount_statistics`: **Gács, Theorem 1.7.1**, both bounds.
* `PrefixMachine.KP_pair_KP_le`: Gács's (1.7.2), direction `K(x, K(x)) ≤ K(x) + O(1)`, from the
  upper bound with `n = K(x)`.
* `PrefixMachine.SimUniversal.not_K_length_le_K_program`: **minimality cannot be dropped** from
  `PrefixMachine.Optimal.K_length_le_K_program`. On a machine universal by simulation the bound
  `K(y | x, |p|) ≤ K(y | x, p) + c` fails for programs `p` of `x` that are not shortest.

## References

* P. Gács, *Lecture notes on descriptional complexity and randomness*, Boston University
  (`source/w3/gacs-ait-notes.pdf`), Theorem 1.6.1 (the interpreter with `T(gp) = G(p)`),
  Theorem 1.7.1 with its proof, (1.7.2), Corollary 1.7.1.

## Fidelity

* **Source.** "Theorem 1.7.1 Let `f(x, n)` be the number of binary strings `p` of length `n` with
  `T(p) = x` for the universal s.d. interpreter `T` defined in Theorem 1.6.1. Then for every
  `n ≥ K(x)`, we have `log f(x, n) =⁺ n - K(x, n)`." The proof shows `2^{-n} f(x, n) =* m(x, n)`.
* **Proved.** The upper bound for every prefix machine `V` and the lower bound for every machine
  universal by simulation (the only property of `T` the proof uses), with `K(x, n)` the
  complexity on any optimal prefix machine for pairs. The lower bound is stated for
  `n ≥ K(x, n) + c`: Gács's construction produces `2^l` programs with
  `l = n - K(x, n) - r - |β(r)o|` and says nothing when `l < 0`. For `K(x) ≤ n < K(x, n) + c` the
  source's claim would require `f(x, n) ≥ 1`, i.e. a program of every length `≥ K(x)`, which the
  proof does not provide and which this file does not claim.
* **Negative test.** The minimality hypothesis of `K_length_le_K_program` (in
  `SOA.Solomonoff.Prefix.ShortestProgram`) is necessary on every machine universal by simulation (`not_K_length_le_K_program`): such a machine gives some object `2^j`
  programs of one length, while boundedly many words have bounded complexity under a fixed
  condition.
* **Non-vacuity.** `simUniversal_univPrefix` and `CondPrefixMachine.exists_optimal`
  (`progCount_statistics_univPrefix`).
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable Nat.Partrec InformationTheory

variable {α γ : Type} [Primcodable α] [Primcodable γ]

/-! ### Machines universal by simulation -/

/-- A prefix machine *universal by simulation*: for every prefix machine `G` there is a word `g`
with `V(g p) = G(p)` for all `p`. -/
def PrefixMachine.SimUniversal (V : PrefixMachine α) : Prop :=
  ∀ G : PrefixMachine α, ∃ g : List Bool, ∀ p, V.run (g ++ p) = G.run p

/-- Trimming never invents outputs. -/
theorem CondPrefixMachine.Trim.mem_of_mem_run {W : CondPrefixMachine γ α} {c : Code}
    (hc : ∀ a : γ × List Bool, Code.eval c (encode a) = (W.run a.1 a.2).map encode) {z : γ}
    {q : List Bool} {y : α} (h : y ∈ Trim.run c z q) : y ∈ W.run z q := by
  obtain ⟨s, hs⟩ := Trim.mem_run.1 h
  obtain ⟨-, v, hv, hy⟩ := Trim.stage_eq_some.1 hs
  have := Code.evaln_sound hv
  rw [hc, Part.mem_map_iff] at this
  obtain ⟨y', hy', rfl⟩ := this
  rw [encodek] at hy
  rwa [Option.some_injective _ hy] at hy'

variable (α) in
/-- The universal conditional prefix machine with the trivial condition: programs `0ⁿ1q` run the
`n`-th partial recursive function on `q`, trimmed to a prefix-free domain. -/
def univPrefix : PrefixMachine α := (CondPrefixMachine.universal Unit α).fix ()

theorem drop_replicate_false_append (n : ℕ) (q : List Bool) :
    (List.replicate n false ++ true :: q).drop (n + 1) = q := by
  rw [show List.replicate n false ++ true :: q = (List.replicate n false ++ [true]) ++ q by simp]
  exact List.drop_left' (by simp)

/-- **A prefix machine universal by simulation exists.** -/
theorem simUniversal_univPrefix : (univPrefix α).SimUniversal := by
  intro G
  obtain ⟨c, hc⟩ := Partrec.exists_code_eval (G.toCond Unit).comp
  refine ⟨List.replicate (encode c) false ++ [true], fun p => Part.ext fun y => ?_⟩
  change y ∈ CondPrefixMachine.univRun () _ ↔ _
  rw [CondPrefixMachine.mem_univRun, List.append_assoc, List.singleton_append,
    CondPrefixMachine.findIdx_replicate_false_append, Denumerable.ofNat_encode,
    drop_replicate_false_append]
  constructor
  · rintro ⟨-, h⟩
    exact CondPrefixMachine.Trim.mem_of_mem_run hc h
  · intro h
    exact ⟨by simp, CondPrefixMachine.Trim.mem_run_of_code hc h⟩

/-- A machine universal by simulation is optimal. -/
theorem PrefixMachine.SimUniversal.optimal {V : PrefixMachine α} (hV : V.SimUniversal) :
    V.Optimal := fun W => by
  obtain ⟨g, hg⟩ := hV W
  refine ⟨g.length, fun x => ?_⟩
  by_cases hK : W.KP x = ⊤
  · simp [hK]
  obtain ⟨q, hq, hql⟩ := W.exists_eq_KP hK
  refine (V.KP_le (show x ∈ V.run (g ++ q) by rw [hg]; exact hq)).trans ?_
  rw [← hql, List.length_append, Nat.cast_add, add_comm]

/-! ### Counting programs of a given length: the upper bound -/

open Classical in
/-- The number of `V`-programs of length `n` for `x` (Gács's `f(x, n)`). -/
noncomputable def PrefixMachine.progCount (V : PrefixMachine α) (x : α) (n : ℕ) : ℝ≥0∞ :=
  ∑' p : List Bool, if p.length = n ∧ x ∈ V.run p then 1 else 0

/-- The machine `p ↦ (V(p), |p|)` (Gács's `F`). -/
def PrefixMachine.withLength (V : PrefixMachine α) : PrefixMachine (α × ℕ) where
  run p := (V.run p).map fun x => (x, p.length)
  prefixFree := by simpa only [Part.map_Dom] using V.prefixFree
  comp := V.comp.map (Computable.snd.pair (Computable.list_length.comp Computable.fst)).to₂

theorem PrefixMachine.mem_withLength_run {V : PrefixMachine α} {p : List Bool} {x : α} {n : ℕ} :
    (x, n) ∈ V.withLength.run p ↔ p.length = n ∧ x ∈ V.run p := by
  simp only [withLength, Part.mem_map_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, hn⟩; exact ⟨hn, ha⟩
  · rintro ⟨hn, hx⟩; exact ⟨x, hx, rfl, hn⟩

/-- **Upper half of Gács's Theorem 1.7.1**, for every prefix machine `V`:
`2^{-n} f(x, n) ≤ 2^c 2^{-K(x, n)}`, with `K` the complexity of pairs on an optimal `P`. -/
theorem PrefixMachine.Optimal.progCount_mul_le {P : PrefixMachine (α × ℕ)} (hP : P.Optimal)
    (V : PrefixMachine α) :
    ∃ c : ℕ, ∀ x n, V.progCount x n * 2⁻¹ ^ n ≤ 2 ^ c * twoPowNeg (P.KP (x, n)) := by
  classical
  obtain ⟨c, hc⟩ := hP.tsum_programs_le V.withLength
  refine ⟨c, fun x n => le_trans (le_of_eq ?_) (hc (x, n))⟩
  rw [PrefixMachine.progCount, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun q => ?_
  by_cases h : q.length = n ∧ x ∈ V.run q
  · rw [ite_eq_left h, ite_eq_left (PrefixMachine.mem_withLength_run.2 h), one_mul, h.1]
  · rw [ite_eq_right fun hh => absurd hh h,
      ite_eq_right fun hh => absurd (PrefixMachine.mem_withLength_run.1 hh) h, zero_mul]

/-- **Gács (1.7.2)**, the direction `K(x, K(x)) ≤ K(x) + c`: the pair `(x, K(x))` is not much
more complex than `x`. -/
theorem PrefixMachine.KP_pair_KP_le {P : PrefixMachine (α × ℕ)} (hP : P.Optimal)
    (V : PrefixMachine α) : ∃ c : ℕ, ∀ x (k : ℕ), V.KP x = k → P.KP (x, k) ≤ k + c := by
  classical
  obtain ⟨c, hc⟩ := hP.progCount_mul_le V
  refine ⟨c, fun x k hk => le_add_of_twoPowNeg_le ?_⟩
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP (by rw [hk]; exact ENat.natCast_ne_top k)
  have hql' : q.length = k := by exact_mod_cast hql.trans hk
  have h1 : (1 : ℝ≥0∞) ≤ V.progCount x k := by
    have := le_tsum (fun p : List Bool =>
      if p.length = k ∧ x ∈ V.run p then (1 : ℝ≥0∞) else 0) q
    rwa [ite_eq_left ⟨hql', hq⟩] at this
  calc twoPowNeg (k : ℕ∞) = 1 * 2⁻¹ ^ k := by rw [twoPowNeg_coe, one_mul]
    _ ≤ V.progCount x k * 2⁻¹ ^ k := by gcongr
    _ ≤ _ := hc x k

/-! ### Gács's padding machine -/

/-- The self-delimiting header `0ʳ1`. -/
def hdr (r : ℕ) : List Bool := List.replicate r false ++ [true]

theorem hdr_append (r : ℕ) (q : List Bool) : hdr r ++ q = List.replicate r false ++ true :: q := by
  simp [hdr]

theorem findIdx_hdr_append (r : ℕ) (q : List Bool) : (hdr r ++ q).findIdx id = r := by
  rw [hdr_append, CondPrefixMachine.findIdx_replicate_false_append]

theorem drop_hdr_append (r : ℕ) (q : List Bool) : (hdr r ++ q).drop (r + 1) = q := by
  rw [hdr_append, drop_replicate_false_append]

theorem length_hdr (r : ℕ) : (hdr r).length = r + 1 := by simp [hdr]

/-- A word in which `true` occurs is a header followed by the rest. -/
theorem eq_hdr_append_of_findIdx_lt {p : List Bool} (h : p.findIdx id < p.length) :
    p = hdr (p.findIdx id) ++ p.drop (p.findIdx id + 1) := by
  set r := p.findIdx id
  have htake : p.take r = List.replicate r false := by
    refine List.eq_replicate_iff.2 ⟨by simp [List.length_take, h.le], fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    rw [List.getElem_take]
    have hir : i < r := by simpa [List.length_take, h.le] using hi
    simpa using List.not_of_lt_findIdx hir
  have hget : p[r] = true := by simpa using List.findIdx_getElem (w := h)
  rw [hdr_append, ← htake, ← hget, ← List.drop_eq_getElem_cons h, List.take_append_drop]

variable (P : PrefixMachine (α × ℕ))

/-- Stage `k = ⟨s, i⟩` of Gács's machine `G` on `p = 0ʳ1 v w`: run `P` for `s` steps on the
prefix `v` of length `i` of the rest, and output `x` if it gives `(x, |p| + r)`. -/
noncomputable def padStage (p : List Bool) (k : ℕ) : Option α :=
  bif decide (p.findIdx id < p.length) && decide (k.unpair.2 ≤ (p.drop (p.findIdx id + 1)).length)
  then (stageEval P.comp k.unpair.1 ((p.drop (p.findIdx id + 1)).take k.unpair.2)).bind
    fun xm => bif decide (xm.2 = p.length + p.findIdx id) then some xm.1 else none
  else none

variable {P}

theorem padStage_eq_some {p : List Bool} {k : ℕ} {x : α} :
    padStage P p k = some x ↔ p.findIdx id < p.length ∧
      k.unpair.2 ≤ (p.drop (p.findIdx id + 1)).length ∧
      stageEval P.comp k.unpair.1 ((p.drop (p.findIdx id + 1)).take k.unpair.2) =
        some (x, p.length + p.findIdx id) := by
  unfold padStage
  by_cases h1 : p.findIdx id < p.length <;>
    by_cases h2 : k.unpair.2 ≤ (p.drop (p.findIdx id + 1)).length <;> simp only [h1, h2,
      decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false,
      true_and, false_and, reduceCtorEq]
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨x', m⟩, hxm, hc⟩
    by_cases hm : m = p.length + p.findIdx id
    · simp only [hm, decide_true, Bool.cond_true, Option.some.injEq] at hc
      rw [← hc, ← hm]; exact hxm
    · simp [hm] at hc
  · intro h
    exact ⟨_, h, by simp⟩

theorem padStage_unique {p : List Bool} {k k' : ℕ} {x x' : α} (h : padStage P p k = some x)
    (h' : padStage P p k' = some x') : x = x' := by
  obtain ⟨-, -, hs⟩ := padStage_eq_some.1 h
  obtain ⟨-, -, hs'⟩ := padStage_eq_some.1 h'
  set rest := p.drop (p.findIdx id + 1)
  have hd : ∀ {i s} {xm : α × ℕ}, stageEval P.comp s (rest.take i) = some xm →
      rest.take i ∈ {q | (P.run q).Dom} := fun hs => Part.dom_iff_mem.2 ⟨_, stageEval_sound hs⟩
  have heq : rest.take k.unpair.2 = rest.take k'.unpair.2 := by
    rcases le_total k.unpair.2 k'.unpair.2 with hle | hle
    · exact P.prefixFree _ (hd hs) _ (hd hs') (List.take_prefix_take_left hle)
    · exact (P.prefixFree _ (hd hs') _ (hd hs) (List.take_prefix_take_left hle)).symm
  rw [heq] at hs
  have := stageEval_unique hs hs'
  simp only [Prod.mk.injEq] at this
  exact this.1

variable (P) in
/-- **Gács's machine `G`**: on `p = 0ʳ1 v w`, if `P(v) = (x, |p| + r)` then output `x`. -/
noncomputable def padRun (p : List Bool) : Part α := Nat.rfindOpt (padStage P p)

theorem mem_padRun {p : List Bool} {x : α} :
    x ∈ padRun P p ↔ ∃ s, padStage P p s = some x :=
  mem_rfindOpt_of_unique fun h h' => padStage_unique h h'

theorem mem_padRun_iff {p : List Bool} {x : α} :
    x ∈ padRun P p ↔ ∃ r v w, p = hdr r ++ (v ++ w) ∧ (x, p.length + r) ∈ P.run v := by
  rw [mem_padRun]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2, hs⟩ := padStage_eq_some.1 hk
    refine ⟨p.findIdx id, (p.drop (p.findIdx id + 1)).take k.unpair.2,
      (p.drop (p.findIdx id + 1)).drop k.unpair.2, ?_, stageEval_sound hs⟩
    rw [List.take_append_drop]
    exact eq_hdr_append_of_findIdx_lt h1
  · rintro ⟨r, v, w, rfl, hx⟩
    obtain ⟨s, hs⟩ := stageEval_complete (hf := P.comp) hx
    refine ⟨Nat.pair s v.length, padStage_eq_some.2 ⟨?_, ?_, ?_⟩⟩
    · rw [findIdx_hdr_append, List.length_append, length_hdr]; omega
    · rw [findIdx_hdr_append, drop_hdr_append, Nat.unpair_pair]; simp
    · rw [findIdx_hdr_append, drop_hdr_append, Nat.unpair_pair]
      dsimp only
      rw [List.take_left' rfl]
      exact hs

theorem hdr_append_prefix {r r' : ℕ} {a b : List Bool} (h : hdr r ++ a <+: hdr r' ++ b) :
    r = r' ∧ a <+: b := by
  obtain ⟨t, ht⟩ := h
  have hr : r = r' := by
    have := congrArg (List.findIdx id) ht
    rwa [List.append_assoc, findIdx_hdr_append, findIdx_hdr_append] at this
  subst hr
  rw [List.append_assoc] at ht
  exact ⟨rfl, ⟨t, List.append_cancel_left ht⟩⟩

theorem isPrefixFree_dom_padRun : IsPrefixFree {p | (padRun P p).Dom} := by
  intro p hp p' hp' hpre
  obtain ⟨r, v, w, rfl, hx⟩ := mem_padRun_iff.1 (Part.get_mem hp)
  obtain ⟨r', v', w', rfl, hx'⟩ := mem_padRun_iff.1 (Part.get_mem hp')
  obtain ⟨rfl, hvw⟩ := hdr_append_prefix hpre
  have hv : v <+: v' ++ w' := (List.prefix_append v w).trans hvw
  have hv' : v' <+: v' ++ w' := List.prefix_append v' w'
  have hdv : v ∈ {q | (P.run q).Dom} := Part.dom_iff_mem.2 ⟨_, hx⟩
  have hdv' : v' ∈ {q | (P.run q).Dom} := Part.dom_iff_mem.2 ⟨_, hx'⟩
  have hvv : v = v' := by
    rcases le_total v.length v'.length with hl | hl
    · exact P.prefixFree _ hdv _ hdv' (List.prefix_of_prefix_length_le hv hv' hl)
    · exact (P.prefixFree _ hdv' _ hdv (List.prefix_of_prefix_length_le hv' hv hl)).symm
  subst hvv
  have := Part.mem_unique hx hx'
  simp only [Prod.mk.injEq, add_left_inj] at this
  exact hpre.eq_of_length this.2

theorem computable₂_padStage : Computable₂ (padStage P) := by
  have hidx : Primrec fun a : List Bool × ℕ => a.1.findIdx id :=
    Primrec.list_findIdx Primrec.fst Primrec.snd.to₂
  have hrest : Primrec fun a : List Bool × ℕ => a.1.drop (a.1.findIdx id + 1) :=
    Primrec.list_drop.comp (Primrec.succ.comp hidx) Primrec.fst
  have hi : Primrec fun a : List Bool × ℕ => a.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hs : Primrec fun a : List Bool × ℕ => a.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hstage : Primrec fun a : List Bool × ℕ =>
      stageEval P.comp a.2.unpair.1 ((a.1.drop (a.1.findIdx id + 1)).take a.2.unpair.2) :=
    (primrec_stageEval P.comp).comp hs (Primrec.list_take.comp hi hrest)
  have hcont : Primrec₂ fun (a : List Bool × ℕ) (xm : α × ℕ) =>
      bif decide (xm.2 = a.1.length + a.1.findIdx id) then some xm.1 else none :=
    (Primrec.cond (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
          (hidx.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)).to₂
  have h : Primrec fun a : List Bool × ℕ => padStage P a.1 a.2 :=
    Primrec.cond (Primrec.and.comp
        (Primrec.nat_lt.decide.comp hidx (Primrec.list_length.comp Primrec.fst))
        (Primrec.nat_le.decide.comp hi (Primrec.list_length.comp hrest)))
      (Primrec.option_bind hstage hcont) (Primrec.const none)
  exact h.to_comp

variable (P) in
/-- Gács's machine `G` as a prefix machine. -/
noncomputable def padMachine : PrefixMachine α where
  run := padRun P
  prefixFree := isPrefixFree_dom_padRun
  comp := Partrec.rfindOpt computable₂_padStage

/-! ### The lower bound and Theorem 1.7.1 -/

open Classical in
/-- `2 ^ l` distinct programs of length `n` give `f(x, n) ≥ 2 ^ l`. -/
theorem PrefixMachine.le_progCount_of_forall {V : PrefixMachine α} {x : α} {n l : ℕ}
    (pre : List Bool) (hlen : pre.length + l = n) (h : ∀ w : List Bool, w.length = l →
      x ∈ V.run (pre ++ w)) : (2 : ℝ≥0∞) ^ l ≤ V.progCount x n := by
  set s := ((bitWords l).map fun w => pre ++ w).toFinset
  have hcard : s.card = 2 ^ l := by
    rw [List.toFinset_card_of_nodup ((nodup_bitWords l).map fun a b h => List.append_cancel_left h),
      List.length_map, length_bitWords]
  calc (2 : ℝ≥0∞) ^ l = s.card := by rw [hcard]; push_cast; rfl
    _ = ∑ p ∈ s, (if p.length = n ∧ x ∈ V.run p then (1 : ℝ≥0∞) else 0) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
        rw [mem_bitWords] at hw
        rw [ite_eq_left ⟨by rw [List.length_append, hw, hlen], h w hw⟩]
    _ ≤ V.progCount x n := sum_le_tsum s

/-- **Lower half of Gács's Theorem 1.7.1**: on a machine universal by simulation, `x` has at least
`2^{n - K(x, n) - c}` programs of length `n`, whenever `n ≥ K(x, n) + c`. -/
theorem PrefixMachine.SimUniversal.le_progCount {V : PrefixMachine α} (hV : V.SimUniversal)
    (P : PrefixMachine (α × ℕ)) : ∃ c : ℕ, ∀ x n (k : ℕ), P.KP (x, n) = k → k + c ≤ n →
      (2 : ℝ≥0∞) ^ (n - (k + c)) ≤ V.progCount x n := by
  obtain ⟨g, hg⟩ := hV (padMachine P)
  refine ⟨2 * g.length + 1, fun x n k hk hn => ?_⟩
  obtain ⟨q, hq, hql⟩ := P.exists_eq_KP (by rw [hk]; exact ENat.natCast_ne_top k)
  have hql' : q.length = k := by exact_mod_cast hql.trans hk
  refine PrefixMachine.le_progCount_of_forall (g ++ (hdr g.length ++ q)) ?_ fun w hw => ?_
  · simp only [List.length_append, length_hdr]; omega
  · rw [List.append_assoc, List.append_assoc, hg]
    refine mem_padRun_iff.2 ⟨g.length, q, w, by simp, ?_⟩
    convert hq using 2
    simp only [List.length_append, length_hdr]; omega

/-- **Gács, Theorem 1.7.1**, in the form (1.7.3) `2^{-n} f(x, n) =* m(x, n)`. For a prefix machine
`V` universal by simulation and an optimal machine `P` for pairs there is `c` such that, with
`k = K(x, n)`,

  `2^{-(k + c)} ≤ 2^{-n} f(x, n) ≤ 2^c 2^{-k}`,

the left inequality whenever `n ≥ k + c`. That is, `log f(x, n) = n - K(x, n) ± c`. -/
theorem PrefixMachine.SimUniversal.progCount_statistics {V : PrefixMachine α}
    (hV : V.SimUniversal) {P : PrefixMachine (α × ℕ)} (hP : P.Optimal) :
    ∃ c : ℕ, ∀ x n (k : ℕ), P.KP (x, n) = k →
      V.progCount x n * 2⁻¹ ^ n ≤ 2 ^ c * 2⁻¹ ^ k ∧
      (k + c ≤ n → 2⁻¹ ^ (k + c) ≤ V.progCount x n * 2⁻¹ ^ n) := by
  obtain ⟨c₁, h₁⟩ := hP.progCount_mul_le V
  obtain ⟨c₂, h₂⟩ := hV.le_progCount P
  refine ⟨max c₁ c₂, fun x n k hk => ⟨?_, fun hn => ?_⟩⟩
  · refine (h₁ x n).trans ?_
    rw [hk, twoPowNeg_coe]
    gcongr
    · norm_num
    · exact le_max_left _ _
  · have hn' : k + c₂ ≤ n := le_trans (by gcongr; exact le_max_right _ _) hn
    have := mul_le_mul_left (h₂ x n k hk hn') ((2 : ℝ≥0∞)⁻¹ ^ n)
    refine le_trans ?_ this
    have hpow : (2 : ℝ≥0∞) ^ (n - (k + c₂)) * 2⁻¹ ^ n = 2⁻¹ ^ (k + c₂) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn'
      rw [Nat.add_sub_cancel_left, pow_add (2⁻¹ : ℝ≥0∞), mul_comm, mul_assoc, ← mul_pow,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, mul_one]
    rw [hpow]
    exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two)
      (by gcongr; exact le_max_right _ _)

/-- **Non-vacuity**: the theorem holds for `univPrefix α` and some optimal machine for pairs. -/
theorem progCount_statistics_univPrefix : ∃ P : PrefixMachine (α × ℕ), P.Optimal ∧
    ∃ c : ℕ, ∀ x n (k : ℕ), P.KP (x, n) = k →
      (univPrefix α).progCount x n * 2⁻¹ ^ n ≤ 2 ^ c * 2⁻¹ ^ k ∧
      (k + c ≤ n → 2⁻¹ ^ (k + c) ≤ (univPrefix α).progCount x n * 2⁻¹ ^ n) := by
  obtain ⟨P, hP⟩ := PrefixMachine.exists_optimal (α × ℕ)
  exact ⟨P, hP, simUniversal_univPrefix.progCount_statistics hP⟩

/-! ### Minimality is necessary in `K_length_le_K_program` -/

/-- The domain `{0ʲ1w : |w| = j}`, decidably. -/
def evenPad (p : List Bool) : Bool :=
  decide (p.findIdx id < p.length) && decide (p.length = 2 * p.findIdx id + 1)

theorem evenPad_hdr_append (j : ℕ) (w : List Bool) (hw : w.length = j) :
    evenPad (hdr j ++ w) = true := by
  simp only [evenPad, findIdx_hdr_append, List.length_append, length_hdr, hw, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

variable (α) in
/-- A prefix machine that outputs `x₀` on every word `0ʲ1w` with `|w| = j`. -/
def padConst (x₀ : α) : PrefixMachine α where
  run p := (bif evenPad p then some x₀ else none : Option α)
  prefixFree := by
    intro p hp p' hp' hpre
    have hb : ∀ {q : List Bool}, ((bif evenPad q then some x₀ else none : Option α) : Part α).Dom →
        evenPad q = true := fun {q} h => by
      cases hq : evenPad q
      · simp [hq] at h
      · rfl
    have h1 := hb hp
    have h2 := hb hp'
    simp only [evenPad, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    obtain ⟨t, rfl⟩ := hpre
    rw [List.findIdx_append, ite_eq_left h1.1] at h2
    exact (List.prefix_append p t).eq_of_length (by rw [h1.2, h2.2])
  comp := by
    have hb : Primrec evenPad :=
      Primrec.and.comp
        (Primrec.nat_lt.decide.comp (Primrec.list_findIdx Primrec.id Primrec.snd.to₂)
          Primrec.list_length)
        (Primrec.eq.decide.comp Primrec.list_length (Primrec.succ.comp (Primrec.nat_double.comp
          (Primrec.list_findIdx Primrec.id Primrec.snd.to₂))))
    exact (Computable.cond hb.to_comp (Computable.const (some x₀))
      (Computable.const none)).ofOption

/-- **Minimality cannot be dropped from `PrefixMachine.Optimal.K_length_le_K_program`.** On a
prefix machine `V` universal by simulation, for every conditional machine `W` (conditions
`(x, k)`) and every optimal conditional machine `W'` (conditions `(x, p)`), the bound
`K(y | x, |p|) ≤ K(y | x, p) + c` fails for some program `p` of some `x` and some `y`. -/
theorem PrefixMachine.SimUniversal.not_K_length_le_K_program [Inhabited α] {V : PrefixMachine α}
    (hV : V.SimUniversal) (W : CondPrefixMachine (α × ℕ) (List Bool))
    {W' : CondPrefixMachine (α × List Bool) (List Bool)} (hW' : W'.Optimal) :
    ¬∃ c : ℕ, ∀ (x : α) (p y : List Bool), x ∈ V.run p →
      W.K (x, p.length) y ≤ W'.K (x, p) y + c := by
  rintro ⟨c, hc⟩
  obtain ⟨c₂, h₂⟩ := hW'.K_map_le (g := fun xp : α × List Bool => xp.2) Computable.snd
  obtain ⟨g, hg⟩ := hV (padConst α default)
  set j := c + c₂ + 1
  set n := g.length + (2 * j + 1)
  classical
  set s := ((bitWords j).map fun w => g ++ (hdr j ++ w)).toFinset
  have hcard : s.card = 2 ^ j := by
    rw [List.toFinset_card_of_nodup ((nodup_bitWords j).map fun a b h =>
      List.append_cancel_left (List.append_cancel_left h)), List.length_map, length_bitWords]
  have hle : s.card ≤ 2 ^ (c + c₂) := by
    refine card_le_two_pow_of_KP_le (W.fix (default, n)) fun p hp => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    rw [mem_bitWords] at hw
    have hrun : (default : α) ∈ V.run (g ++ (hdr j ++ w)) := by
      rw [hg]
      change default ∈ ((bif evenPad (hdr j ++ w) then some default else none : Option α) :
        Part α)
      rw [evenPad_hdr_append j w hw]
      exact Part.mem_some _
    have hlen : (g ++ (hdr j ++ w)).length = n := by
      simp only [List.length_append, length_hdr, hw, n]; ring
    have h3 : W.K (default, (g ++ (hdr j ++ w)).length) (g ++ (hdr j ++ w)) ≤ c₂ + c :=
      (hc default (g ++ (hdr j ++ w)) (g ++ (hdr j ++ w)) hrun).trans
        (by gcongr; exact h₂ (default, g ++ (hdr j ++ w)))
    rw [hlen] at h3
    change (W.fix (default, n)).KP _ ≤ _
    exact h3.trans (le_of_eq (by push_cast; ring))
  rw [hcard] at hle
  exact absurd hle (not_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega)))

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.SimUniversal.progCount_statistics
#print axioms SOA.Solomonoff.PrefixMachine.SimUniversal.not_K_length_le_K_program
#print axioms SOA.Solomonoff.progCount_statistics_univPrefix
#print axioms SOA.Solomonoff.PrefixMachine.KP_pair_KP_le
