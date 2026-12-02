import SOA.Solomonoff.Basic

set_option autoImplicit false

/-!
# Measure theory of the fair-coin tape and basic facts about `M`

## Definitions

* `Tape.shift k ω := fun i => ω (i + k)`: the tape with its first `k` bits dropped.
  `Tape.shift w.length (Tape.prepend w ω) = ω` (`Tape.shift_prepend`), and conversely
  `ω.take w.length = w → Tape.prepend w (Tape.shift w.length ω) = ω`
  (`Tape.prepend_shift_of_take_eq`); `Tape.take_add` splits a read into two.
* `bitWords n`: the explicit list of all `2 ^ n` bit words of length `n`.
* `IsProgramMachine U D out`: `U` reads one program from `D` and then streams `out`.

## Main results

* `coin_singleton`: `coin` is the fair coin.
* `measurableSet_take_mem`, `measurableSet_produces`, `measurable_shift`, `measurable_prepend`.
* `tapeMeasure_take_eq`: the cylinder `{ω | ω.take n = p}` has measure `2⁻¹ ^ n`;
  `tapeMeasure_take_mem`: `{ω | ω.take k ∈ P}` has measure `#(length-k words in P) * 2⁻¹ ^ k`.
* Independence of the first `k` bits from the shifted rest:
  `tapeMeasure_take_mem_and_shift_mem` (any set `P` of words),
  `tapeMeasure_take_eq_shift_mem` (one word), `tapeMeasure_take_mem_shift_mem` (a finset),
  `tapeMeasure_image_prepend`; `measurePreserving_shift`.
* `M_nil`, `M_le_one`, `M_append_le`, `sum_M_append_singleton_le`: `M U` is a semimeasure.
* `Simulates.dominates`, `Universal.dominates`, `Universal.mutual_dominance`: dominance, the
  lower half of the invariance theorem (Solomonoff 1964, Zvonkin–Levin 1970).
* `tapeMeasure_exists_prefix_mem`, `M_eq_tsum_of_programMachine`: Armstrong's
  `P_L(h) = Σ_{q → h} 2^{-|q|}` for a program-then-stream machine over a prefix-free set
  (nonempty `h`), with the instance `M_firstBit_true`.
-/

open MeasureTheory Measure Set
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Tapes: `take`, `shift`, `prepend` -/

/-- The tape with its first `k` bits dropped. -/
def Tape.shift (k : ℕ) (ω : Tape) : Tape := fun i => ω (i + k)

@[simp] lemma Tape.shift_apply (k : ℕ) (ω : Tape) (i : ℕ) : Tape.shift k ω i = ω (i + k) := rfl

@[simp] lemma Tape.length_take (ω : Tape) (n : ℕ) : (ω.take n).length = n := by
  simp [Tape.take]

@[simp] lemma Tape.getElem_take (ω : Tape) (n i : ℕ) (hi : i < (ω.take n).length) :
    (ω.take n)[i] = ω i := by
  simp [Tape.take]

lemma Tape.take_eq_iff {ω : Tape} {n : ℕ} {p : List Bool} :
    ω.take n = p ↔ p.length = n ∧ ∀ i (hi : i < p.length), ω i = p[i] := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp [h i h2]

lemma Tape.take_prefix_take (ω : Tape) {n m : ℕ} (h : n ≤ m) : ω.take n <+: ω.take m := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp

/-- A word of length `≤ n` is a prefix of `ω.take n` iff it is `ω.take` of its length. -/
lemma Tape.prefix_take_iff {ω : Tape} {n : ℕ} {q : List Bool} (hq : q.length ≤ n) :
    q <+: ω.take n ↔ ω.take q.length = q := by
  constructor
  · intro h
    have h2 := ω.take_prefix_take hq
    exact (List.prefix_of_prefix_length_le h2 h (by simp)).eq_of_length (by simp)
  · intro h
    rw [← h]
    exact ω.take_prefix_take hq

/-- Two words read off the same tape are comparable. -/
lemma Tape.take_eq_take_prefix {ω : Tape} {q q' : List Bool} (h : ω.take q.length = q)
    (h' : ω.take q'.length = q') : q <+: q' ∨ q' <+: q := by
  rcases le_total q.length q'.length with hl | hl
  · left
    rw [← h, ← h']
    exact ω.take_prefix_take hl
  · right
    rw [← h, ← h']
    exact ω.take_prefix_take hl

@[simp] lemma Tape.prepend_apply_lt (w : List Bool) (ω : Tape) {i : ℕ} (hi : i < w.length) :
    Tape.prepend w ω i = w[i] := by
  simp [Tape.prepend, hi]

@[simp] lemma Tape.prepend_apply_add (w : List Bool) (ω : Tape) (i : ℕ) :
    Tape.prepend w ω (i + w.length) = ω i := by
  simp [Tape.prepend]

@[simp] lemma Tape.take_prepend (w : List Bool) (ω : Tape) :
    (Tape.prepend w ω).take w.length = w :=
  Tape.take_eq_iff.2 ⟨rfl, fun i hi => by simp [hi]⟩

@[simp] lemma Tape.shift_prepend (w : List Bool) (ω : Tape) :
    Tape.shift w.length (Tape.prepend w ω) = ω := by
  funext i
  simp

lemma Tape.prepend_shift_of_take_eq {ω : Tape} {w : List Bool} (h : ω.take w.length = w) :
    Tape.prepend w (Tape.shift w.length ω) = ω := by
  funext i
  rcases lt_or_ge i w.length with hi | hi
  · rw [Tape.prepend_apply_lt _ _ hi]
    exact ((Tape.take_eq_iff.1 h).2 i hi).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp

lemma Tape.take_prepend_add (w : List Bool) (ω : Tape) (n : ℕ) :
    (Tape.prepend w ω).take (w.length + n) = w ++ ω.take n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rcases lt_or_ge i w.length with hi | hi
  · simp [List.getElem_append_left hi, hi]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [List.getElem_append_right (by omega)]
    simp

/-- The tapes beginning with `w` are exactly the images of `Tape.prepend w`. -/
lemma Tape.image_prepend (w : List Bool) (S : Set Tape) :
    Tape.prepend w '' S = {ω | ω.take w.length = w ∧ Tape.shift w.length ω ∈ S} := by
  ext ω
  constructor
  · rintro ⟨ω', hω', rfl⟩
    simp [hω']
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, Tape.prepend_shift_of_take_eq h1⟩

/-- Reading `k + m` bits is reading `k` bits and then `m` bits of the shifted tape. -/
lemma Tape.take_add (ω : Tape) (k m : ℕ) :
    ω.take (k + m) = ω.take k ++ (Tape.shift k ω).take m := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rcases lt_or_ge i k with hi | hi
  · rw [List.getElem_append_left (by simpa using hi)]
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [List.getElem_append_right (by simp)]
    simp

/-! ### Bit words -/

/-- All `2 ^ n` bit words of length `n`, as an explicit list. -/
def bitWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitWords n).flatMap fun w => [false :: w, true :: w]

@[simp] theorem mem_bitWords {n : ℕ} {w : List Bool} : w ∈ bitWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [bitWords]
  | succ n ih =>
    cases w with
    | nil => simp [bitWords]
    | cons b w => cases b <;> simp [bitWords, ih]

theorem nodup_bitWords (n : ℕ) : (bitWords n).Nodup := by
  induction n with
  | zero => simp [bitWords]
  | succ n ih =>
    refine List.nodup_flatMap.2 ⟨fun w _ => by simp, ih.imp fun {a b} hab => ?_⟩
    intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all

theorem length_bitWords (n : ℕ) : (bitWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitWords, ih, pow_succ]

/-! ### Measurability -/

lemma measurable_shift (k : ℕ) : Measurable (Tape.shift k) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + k)

lemma measurable_prepend (w : List Bool) : Measurable (Tape.prepend w) := by
  refine Measurable.of_eval fun i => ?_
  unfold Tape.prepend
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _

/-- Any event about the first `n` bits is measurable. -/
lemma measurableSet_take_mem (n : ℕ) (P : Set (List Bool)) :
    MeasurableSet {ω : Tape | ω.take n ∈ P} := by
  have hm : Measurable (fun ω : Tape => fun i : Fin n => ω i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact hm (Set.to_countable {f : Fin n → Bool | List.ofFn f ∈ P}).measurableSet

lemma measurableSet_take_eq (n : ℕ) (p : List Bool) : MeasurableSet {ω : Tape | ω.take n = p} :=
  measurableSet_take_mem n {p}

variable {α : Type} [Primcodable α]

lemma measurableSet_produces (U : MonoMachine α) (h : List α) : MeasurableSet (Produces U h) := by
  have : Produces U h = ⋃ n, {ω : Tape | ω.take n ∈ {p | h <+: U.run p}} := by
    ext ω
    simp [Produces]
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_take_mem n _

/-! ### The cylinder measure and the split lemma -/

/-- `coin` is the fair coin: each side has probability `1/2`. -/
theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  have hp : ((unitInterval.toNNReal ⟨2⁻¹, by norm_num, by norm_num⟩ : NNReal) : ℝ≥0∞) = 2⁻¹ := by
    have : unitInterval.toNNReal ⟨2⁻¹, by norm_num, by norm_num⟩ = 2⁻¹ := by
      ext
      simp
    rw [this, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  have hq : ((unitInterval.toNNReal (unitInterval.symm ⟨2⁻¹, by norm_num, by norm_num⟩) :
      NNReal) : ℝ≥0∞) = 2⁻¹ := by
    have : unitInterval.toNNReal (unitInterval.symm ⟨2⁻¹, by norm_num, by norm_num⟩) = 2⁻¹ := by
      ext
      simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, NNReal.coe_inv,
        NNReal.coe_ofNat]
      norm_num
    rw [this, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  cases b
  · rw [coin, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton _) (by simp) rfl, hq]
  · rw [coin, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton _) rfl (by simp), hp]

private lemma two_pow_mul_inv_two_pow (k : ℕ) (x : ℝ≥0∞) : 2 ^ k * (2⁻¹ ^ k * x) = x := by
  rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow,
    one_mul]

/-- **Split / independence.** The first `k` bits of a fair-coin tape are independent of the rest:
the probability that the tape starts with the word `w` (of length `k`) and its `k`-shift lies in
`S` is `2⁻¹ ^ k * μ S`. -/
theorem tapeMeasure_take_eq_shift_mem {k : ℕ} {w : List Bool} (hc : w.length = k)
    {S : Set Tape} (hS : MeasurableSet S) :
    tapeMeasure {ω | ω.take k = w ∧ Tape.shift k ω ∈ S} = 2⁻¹ ^ k * tapeMeasure S := by
  subst hc
  set k := w.length with hk
  set A : Set Tape := {ω | ω.take k = w}
  have hA : MeasurableSet A := measurableSet_take_eq k w
  let ν : Measure Tape := (2 ^ k : ℝ≥0∞) • (tapeMeasure.restrict A).map (Tape.shift k)
  have hν_apply : ∀ T, MeasurableSet T →
      ν T = 2 ^ k * tapeMeasure {ω | ω.take k = w ∧ Tape.shift k ω ∈ T} := by
    intro T hT
    simp only [ν, smul_apply, smul_eq_mul]
    rw [Measure.map_apply (measurable_shift k) hT, Measure.restrict_apply (measurable_shift k hT)]
    congr 2
    ext ω
    simp [A, and_comm]
  have hν : ν = tapeMeasure := by
    rw [tapeMeasure]
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [hν_apply _ (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    classical
    let t' : ℕ → Set Bool := fun i => if hi : i < k then {w[i]} else t (i - k)
    have hset : {ω : Tape | ω.take k = w ∧ Tape.shift k ω ∈ (s : Set ℕ).pi t} =
        (↑(Finset.range k ∪ s.map (addRightEmbedding k)) : Set ℕ).pi t' := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_union, Finset.coe_range,
        Finset.coe_map, Set.mem_union, Set.mem_Iio, Set.mem_image, Finset.mem_coe,
        addRightEmbedding_apply, Tape.shift_apply, Tape.take_eq_iff, t']
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩ i hi
        split_ifs with h
        · exact Set.mem_singleton_iff.2 (h1 i h)
        · rcases hi with hi | ⟨a, ha, rfl⟩
          · exact absurd hi h
          · simpa using h2 a ha
      · intro H
        refine ⟨⟨rfl, fun i hi => ?_⟩, fun i hi => ?_⟩
        · have := H i (Or.inl hi)
          rw [dite_eq_left_of_eq_true (eq_true hi)] at this
          exact Set.mem_singleton_iff.1 this
        · simpa using H (i + k) (Or.inr ⟨i, hi, rfl⟩)
    have hdisj : Disjoint (Finset.range k) (s.map (addRightEmbedding k)) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_map, addRightEmbedding_apply] at hi'
      obtain ⟨a, -, rfl⟩ := hi'
      omega
    rw [hset, tapeMeasure, Measure.infinitePi_pi _ (fun i _ => ?_), Finset.prod_union hdisj,
      Finset.prod_map]
    · have h1 : ∏ i ∈ Finset.range k, coin (t' i) = 2⁻¹ ^ k := by
        rw [Finset.prod_congr rfl (g := fun _ => (2⁻¹ : ℝ≥0∞)), Finset.prod_const,
          Finset.card_range]
        intro i hi
        simp only [Finset.mem_range] at hi
        simp [t', hi, coin_singleton]
      have h2 : ∏ i ∈ s, coin (t' (addRightEmbedding k i)) = ∏ i ∈ s, coin (t i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [t']
      rw [h1, h2, two_pow_mul_inv_two_pow]
    · simp only [t']
      split_ifs
      · exact measurableSet_singleton _
      · exact ht _
  have := hν_apply S hS
  rw [hν] at this
  rw [this, ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, one_mul]

/-- The cylinder of a word `p` of length `n` has measure `2⁻¹ ^ n`. -/
theorem tapeMeasure_take_eq {n : ℕ} {p : List Bool} (hp : p.length = n) :
    tapeMeasure {ω | ω.take n = p} = 2⁻¹ ^ n := by
  have := tapeMeasure_take_eq_shift_mem hp (S := Set.univ) MeasurableSet.univ
  simpa using this

/-- The tapes beginning with `w`, with the rest in `S`, have measure `2⁻¹ ^ |w| * μ S`. -/
theorem tapeMeasure_image_prepend (w : List Bool) {S : Set Tape} (hS : MeasurableSet S) :
    tapeMeasure (Tape.prepend w '' S) = 2⁻¹ ^ w.length * tapeMeasure S := by
  rw [Tape.image_prepend]
  exact tapeMeasure_take_eq_shift_mem rfl hS

/-- **Split, finset version.** For a finite set `P` of words of length `k`, the probability that
the first `k` bits lie in `P` and the `k`-shift lies in `S` is `#P * 2⁻¹ ^ k * μ S`. -/
theorem tapeMeasure_take_mem_shift_mem {k : ℕ} (P : Finset (List Bool))
    (hP : ∀ w ∈ P, w.length = k) {S : Set Tape} (hS : MeasurableSet S) :
    tapeMeasure {ω | ω.take k ∈ P ∧ Tape.shift k ω ∈ S} = P.card * 2⁻¹ ^ k * tapeMeasure S := by
  have hset : {ω : Tape | ω.take k ∈ P ∧ Tape.shift k ω ∈ S} =
      ⋃ w ∈ P, {ω | ω.take k = w ∧ Tape.shift k ω ∈ S} := by
    ext ω
    simp
  rw [hset, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun w hc => tapeMeasure_take_eq_shift_mem (hP w hc) hS,
      Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · intro w _ w' _ hww'
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, -⟩ ⟨h2, -⟩
    exact hww' (h1.symm.trans h2)
  · intro w _
    exact (measurableSet_take_eq k w).inter (measurable_shift k hS)

/-- The shift is measure preserving. -/
theorem measurePreserving_shift (k : ℕ) :
    MeasurePreserving (Tape.shift k) tapeMeasure tapeMeasure :=
  ⟨measurable_shift k, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin)
    (f := fun i => i + k) (add_left_injective k)⟩

/-- **Independence of the first `k` bits from the rest**, for an arbitrary set `P` of words. -/
theorem tapeMeasure_take_mem_and_shift_mem (k : ℕ) (P : Set (List Bool)) {S : Set Tape}
    (hS : MeasurableSet S) :
    tapeMeasure {ω | ω.take k ∈ P ∧ Tape.shift k ω ∈ S} =
      tapeMeasure {ω | ω.take k ∈ P} * tapeMeasure S := by
  classical
  set F : Finset (List Bool) := ((bitWords k).filter (· ∈ P)).toFinset
  have hF : ∀ w ∈ F, w.length = k := fun w hw => by
    simp only [F, List.mem_toFinset, List.mem_filter, mem_bitWords] at hw
    exact hw.1
  have hset : ∀ S : Set Tape, {ω : Tape | ω.take k ∈ P ∧ Tape.shift k ω ∈ S} =
      {ω | ω.take k ∈ F ∧ Tape.shift k ω ∈ S} := fun S => by
    ext ω
    simp [F]
  have huniv : {ω : Tape | ω.take k ∈ P} = {ω | ω.take k ∈ P ∧ Tape.shift k ω ∈ Set.univ} := by
    simp only [Set.mem_univ, and_true]
  rw [huniv, hset, hset, tapeMeasure_take_mem_shift_mem F hF hS,
    tapeMeasure_take_mem_shift_mem F hF MeasurableSet.univ, measure_univ, mul_one]

/-- The probability that the first `k` bits form a word in `P` is the number of length-`k` words
in `P` times `2⁻¹ ^ k`. -/
theorem tapeMeasure_take_mem (k : ℕ) (P : Set (List Bool)) [DecidablePred (· ∈ P)] :
    tapeMeasure {ω | ω.take k ∈ P} = (bitWords k).countP (· ∈ P) * 2⁻¹ ^ k := by
  set F : Finset (List Bool) := ((bitWords k).filter (· ∈ P)).toFinset
  have hF : ∀ w ∈ F, w.length = k := fun w hw => by
    simp only [F, List.mem_toFinset, List.mem_filter, mem_bitWords] at hw
    exact hw.1
  have hset : {ω : Tape | ω.take k ∈ P} = {ω | ω.take k ∈ F ∧ Tape.shift k ω ∈ Set.univ} := by
    ext ω
    simp [F]
  rw [hset, tapeMeasure_take_mem_shift_mem F hF MeasurableSet.univ, measure_univ, mul_one,
    List.toFinset_card_of_nodup ((nodup_bitWords k).filter _), List.countP_eq_length_filter]

/-! ### `M U` is a semimeasure -/

@[simp] theorem produces_nil (U : MonoMachine α) : Produces U [] = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨0, List.nil_prefix⟩

@[simp] theorem M_nil (U : MonoMachine α) : M U [] = 1 := by
  rw [M, produces_nil, measure_univ]

theorem M_le_one (U : MonoMachine α) (h : List α) : M U h ≤ 1 := prob_le_one

theorem Produces.mono {U : MonoMachine α} {h h' : List α} (hh : h <+: h') :
    Produces U h' ⊆ Produces U h := by
  rintro ω ⟨n, hn⟩
  exact ⟨n, hh.trans hn⟩

theorem M_mono_prefix (U : MonoMachine α) {h h' : List α} (hh : h <+: h') : M U h' ≤ M U h :=
  measure_mono (Produces.mono hh)

theorem M_append_le (U : MonoMachine α) (h h' : List α) : M U (h ++ h') ≤ M U h :=
  M_mono_prefix U (List.prefix_append h h')

/-- Output read at two times is comparable: everything produced at time `n` is still there at any
later time. -/
lemma MonoMachine.run_take_prefix (U : MonoMachine α) (ω : Tape) {n m : ℕ} (h : n ≤ m) :
    U.run (ω.take n) <+: U.run (ω.take m) :=
  U.mono _ _ (ω.take_prefix_take h)

lemma Produces.disjoint_singleton (U : MonoMachine α) (h : List α) {a b : α} (hab : a ≠ b) :
    Disjoint (Produces U (h ++ [a])) (Produces U (h ++ [b])) := by
  rw [Set.disjoint_left]
  rintro ω ⟨n, hn⟩ ⟨m, hm⟩
  have hn' := hn.trans (U.run_take_prefix ω (le_max_left n m))
  have hm' := hm.trans (U.run_take_prefix ω (le_max_right n m))
  have heq := (List.prefix_of_prefix_length_le hn' hm' (by simp)).eq_of_length (by simp)
  exact hab (by simpa using List.append_cancel_left heq)

/-- **Semimeasure inequality.** -/
theorem sum_M_append_singleton_le (U : MonoMachine α) (h : List α) (s : Finset α) :
    ∑ a ∈ s, M U (h ++ [a]) ≤ M U h := by
  simp only [M]
  rw [← measure_biUnion_finset]
  · exact measure_mono (Set.iUnion₂_subset fun a _ => Produces.mono (List.prefix_append _ _))
  · intro a _ b _ hab
    exact Produces.disjoint_singleton U h hab
  · intro a _
    exact measurableSet_produces U _

/-! ### Dominance -/

/-- If `U` simulates `T` after the prefix `w`, then `U` dominates `T` with constant `2⁻¹ ^ |w|`. -/
theorem Simulates.dominates {U T : MonoMachine α} {w : List Bool} (hs : Simulates U T w)
    (h : List α) : 2⁻¹ ^ w.length * M T h ≤ M U h := by
  rw [M, M, ← tapeMeasure_take_eq_shift_mem rfl (measurableSet_produces T h)]
  apply measure_mono
  rintro ω ⟨h1, h2⟩
  have := (hs (Tape.shift w.length ω) h).2 h2
  rwa [Tape.prepend_shift_of_take_eq h1] at this

/-- A universal machine dominates every machine up to a nonzero multiplicative constant. -/
theorem Universal.dominates {U : MonoMachine α} (hU : Universal U) (T : MonoMachine α) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, C * M T h ≤ M U h := by
  obtain ⟨w, hc⟩ := hU T
  exact ⟨2⁻¹ ^ w.length, by simp, hc.dominates⟩

/-- Two universal machines dominate each other up to nonzero constants. -/
theorem Universal.mutual_dominance {U V : MonoMachine α} (hU : Universal U) (hV : Universal V) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, C * M U h ≤ M V h ∧ C * M V h ≤ M U h := by
  obtain ⟨C₁, hC₁, h₁⟩ := hV.dominates U
  obtain ⟨C₂, hC₂, h₂⟩ := hU.dominates V
  refine ⟨min C₁ C₂, by simp [hC₁, hC₂], fun h => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_left (min_le_left _ _) _).trans (h₁ h)
  · exact (mul_le_mul_left (min_le_right _ _) _).trans (h₂ h)

/-! ### Armstrong's `P_L(h) = Σ_{q → h} 2^{-|q|}` for program-then-stream machines -/

open InformationTheory

/-- For a prefix-free set `D` of programs and any property `R` of programs, the probability that
the tape begins with a program in `D` having property `R` is `Σ_{q ∈ D, R q} 2^{-|q|}`. -/
theorem tapeMeasure_exists_prefix_mem {D : Set (List Bool)} (hD : IsPrefixFree D)
    (R : List Bool → Prop) [DecidablePred R] :
    tapeMeasure {ω | ∃ q ∈ D, ω.take q.length = q ∧ R q} =
      ∑' q : D, if R q then (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length else 0 := by
  have hset : {ω : Tape | ∃ q ∈ D, ω.take q.length = q ∧ R q} =
      ⋃ q ∈ D ∩ {q | R q}, {ω | ω.take q.length = q} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨q, hq, h1, h2⟩
      exact ⟨q, ⟨hq, h2⟩, h1⟩
    · rintro ⟨q, ⟨hq, h2⟩, h1⟩
      exact ⟨q, hq, h1, h2⟩
  rw [hset, measure_biUnion (Set.to_countable _)]
  · rw [tsum_subtype (D ∩ {q | R q}) (fun q => tapeMeasure {ω | ω.take q.length = q}),
      tsum_subtype D (fun q => if R q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0)]
    congr 1
    funext q
    by_cases hq : q ∈ D <;> by_cases hR : R q <;>
      simp [Set.indicator, hq, hR, tapeMeasure_take_eq rfl]
  · intro q hq q' hq' hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases Tape.take_eq_take_prefix h1 h2 with h | h
    · exact hne (hD _ hq.1 _ hq'.1 h)
    · exact hne (hD _ hq'.1 _ hq.1 h).symm
  · intro q _
    exact measurableSet_take_eq _ _

/-- `U` is a *program-then-stream* machine for the program set `D` with outputs `out`: while its
input contains no complete program from `D` it outputs nothing, and once its input `p` begins with
a program `q ∈ D` its output is `out q (p.length - q.length)`, the output of program `q` after
`p.length - q.length` further steps (the further input bits only serve as a clock). Program `q`
*outputs* `h` (Armstrong's `q → h`) when `∃ n, h <+: out q n`. -/
def IsProgramMachine (U : MonoMachine α) (D : Set (List Bool)) (out : List Bool → ℕ → List α) :
    Prop :=
  ∀ p : List Bool, (∀ q ∈ D, q <+: p → U.run p = out q (p.length - q.length)) ∧
    ((∀ q ∈ D, ¬ q <+: p) → U.run p = [])

open scoped Classical in
/-- **Armstrong's `P_L`.** For a program-then-stream machine over a prefix-free program set `D`,
`M U h = Σ_{q ∈ D, q → h} 2^{-|q|}` for every nonempty `h`. (For `h = []` the left side is `1`
while the right side is the Kraft sum `Σ_{q ∈ D} 2^{-|q|} ≤ 1`.) -/
theorem M_eq_tsum_of_programMachine {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hD : IsPrefixFree D) (hU : IsProgramMachine U D out)
    {h : List α} (hh : h ≠ []) :
    M U h = ∑' q : D,
      if ∃ n, h <+: out q n then (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length else 0 := by
  rw [M, ← tapeMeasure_exists_prefix_mem hD (fun q => ∃ n, h <+: out q n)]
  congr 1
  ext ω
  constructor
  · rintro ⟨N, hN⟩
    by_cases hq : ∃ q ∈ D, q <+: ω.take N
    · obtain ⟨q, hqD, hqp⟩ := hq
      have hlen : q.length ≤ N := by simpa using hqp.length_le
      refine ⟨q, hqD, (Tape.prefix_take_iff hlen).1 hqp, N - q.length, ?_⟩
      have := (hU (ω.take N)).1 q hqD hqp
      rw [this, Tape.length_take] at hN
      exact hN
    · push Not at hq
      rw [(hU (ω.take N)).2 hq, List.prefix_nil] at hN
      exact absurd hN hh
  · rintro ⟨q, hqD, hq, n, hn⟩
    have hqp : q <+: ω.take (q.length + n) := (Tape.prefix_take_iff (by simp)).2 hq
    refine ⟨q.length + n, ?_⟩
    rw [(hU _).1 q hqD hqp, Tape.length_take, Nat.add_sub_cancel_left]
    exact hn

/-! #### A concrete program-then-stream machine (the hypotheses above are satisfiable) -/

/-- Reads one bit and outputs it: the program-then-stream machine for `D = {[false], [true]}`
with `out q _ = q`. -/
def firstBit : MonoMachine Bool where
  run p := p.head?.toList
  mono p q hpq := by
    cases p with
    | nil => exact List.nil_prefix
    | cons b p' =>
      obtain ⟨r, rfl⟩ := hpq
      simp
  comp := by
    refine (Primrec.list_casesOn Primrec.id (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])).to₂).to_comp.of_eq
      fun p => ?_
    cases p <;> rfl

theorem isPrefixFree_bits : IsPrefixFree ({[false], [true]} : Set (List Bool)) := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem isProgramMachine_firstBit :
    IsProgramMachine firstBit {[false], [true]} (fun q _ => q) := by
  intro p
  constructor
  · intro q hq hqp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    obtain ⟨r, rfl⟩ := hqp
    rcases hq with rfl | rfl <;> rfl
  · intro H
    cases p with
    | nil => rfl
    | cons b p' =>
      exact absurd (List.prefix_append [b] p') (H [b] (by cases b <;> simp))

/-- `M_eq_tsum_of_programMachine` at work: `firstBit` outputs a word beginning with `true` with
probability `1/2`. -/
theorem M_firstBit_true : M firstBit [true] = 2⁻¹ := by
  rw [M_eq_tsum_of_programMachine isPrefixFree_bits isProgramMachine_firstBit (by simp),
    tsum_eq_single ⟨[true], by simp⟩]
  · simp
  · rintro ⟨q, hq⟩ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · simp
    · exact absurd rfl hne

end SOA.Solomonoff
