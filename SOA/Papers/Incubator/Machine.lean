import SOA.Solomonoff.Decomposition
import SOA.Solomonoff.LDependence
import SOA.FourWorld

/-!
# Incubator Sleeping Beauty as a real monotone machine

`SOA/FourWorld.lean` computes Stuart Armstrong's incubator problem with an abstract bridge weight
`Bridge.sel`. Here the same problem is a computable monotone machine on fair coin flips, with
the world part, the bridge part and the life part read off the input tape:

* bit 0: the coin (`true` = heads); bit 1: the auxiliary variable (the room heads-Beauty is in);
* bits `2 … j+1`: a bridge number `x < 2^j`. `x < m` is slot code (weight `a = m/2^j`),
  `m ≤ x < m + k` is census code (weight `c = k/2^j`), the rest outputs nothing;
* bit `j+2`: the index bit. The slot bridge names a room with it and outputs nothing if the
  room is empty; the census bridge uses it only in tails worlds, where there are two subjects;
* output: the chosen observer's life, `[wake, label, reveal]` (`incubator`) or
  `[wake, reveal, label]` (`incubatorEarly`).

Results (all in `ℝ≥0∞`, for `m + k ≤ 2^j`):

* `cond_labelA_heads`, `cond_labelB_heads`: `cond (incubator j m k) [wake, labelA] [heads]
  = (a + 2c)/(3a + 4c)`, and the same for label `B`.
* `preLabel_heads`, `cond_early_heads`: before the label (Stuart's §1.8) the prediction is the
  same number.
* `cond_slot`, `cond_census`: pure slot code is thirder (`1/3`), pure census code halfer (`1/2`).
* `cond_eq_labelPost`: the number is `SOA.labelPost (mix a c slot census)` of the toy model.
* `universal_incubator`, `universal_thirder_and_halfer`: from any universal machine, universal
  machines whose predictions tend to any of these values (via lane C's `switch`).
* `incubator_run_eq_composite`, `M_incubator_eq_joint`: the incubator machine is a composite of
  a world decoder, a bridge decoder and a life machine (`SOA.Solomonoff.Decomposition`), so its
  semimeasure is a `General.joint`.

Cylinder measures come from `SOA.Solomonoff.Measure` (`tapeMeasure_take_mem_shift_mem`).
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Solomonoff.Incubator

/-! ## Observations -/

/-- What the incubator experiment shows an observer: waking up, a room plaque, the coin. -/
inductive Obs
  /-- Waking up in the incubator. -/
  | wake
  /-- The room plaque reads `A`. -/
  | labelA
  /-- The room plaque reads `B`. -/
  | labelB
  /-- The coin is revealed to be heads. -/
  | heads
  /-- The coin is revealed to be tails. -/
  | tails
  deriving DecidableEq, Repr

export Obs (wake labelA labelB heads tails)

/-- `Obs` is in bijection with `Fin 5`. -/
def Obs.equivFin : Obs ≃ Fin 5 where
  toFun
    | wake => 0
    | labelA => 1
    | labelB => 2
    | heads => 3
    | tails => 4
  invFun
    | 0 => wake
    | 1 => labelA
    | 2 => labelB
    | 3 => heads
    | 4 => tails
  left_inv o := by cases o <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Obs := Primcodable.ofEquiv (Fin 5) Obs.equivFin

/-- The room-plaque observation for room `r` (`true` is room `A`). -/
def label (r : Bool) : Obs := if r then labelA else labelB

/-- The coin reveal (`true` is heads). -/
def reveal (c : Bool) : Obs := if c then heads else tails

/-! ## The machine -/

/-- Little-endian value of a bit list. -/
def bitsVal (l : List Bool) : ℕ := l.foldr (fun b n => b.toNat + 2 * n) 0

/-! The life part: `life r c` is the stream of the observer in room `r` (`true` = room `A`) in a
world whose coin is `c` (`true` = heads). Given who you are, the coin enters your stream only
through its reveal, which is the one modelling assumption of `SOA/FourWorld.lean`. -/

/-- Room label, then the coin reveal (Stuart's Figure 1 shape). -/
def lateReveal (r c : Bool) : List Obs := [wake, label r, reveal c]

/-- The coin reveal comes before the room label. -/
def earlyReveal (r c : Bool) : List Obs := [wake, reveal c, label r]

/-- Slot bridge, index bit `i` names a room; output its occupant, or nothing if it is empty.
`c` is the coin (`true` = heads), `s` the auxiliary variable (the room heads-Beauty is in). -/
def slotOut (life : Bool → Bool → List Obs) (c s i : Bool) : List Obs :=
  if c = true ∧ s ≠ i then [] else life i c

/-- Census bridge: pick uniformly among the subjects who exist. In a heads world there is one
subject (room `s`) and the index bit is not used; in a tails world it picks the room. -/
def censusOut (life : Bool → Bool → List Obs) (c s i : Bool) : List Obs :=
  if c = true then life s c else life i c

/-- What a full window of `j + 3` bits outputs: coin `c`, auxiliary `s`, bridge number `x`
(slot if `x < m`, census if `m ≤ x < m + k`, otherwise not an experimental stream), index `i`. -/
def decode (life : Bool → Bool → List Obs) (m k : ℕ) (c s : Bool) (x : ℕ) (i : Bool) : List Obs :=
  if x < m then slotOut life c s i else if x < m + k then censusOut life c s i else []

/-- The bridge number: bits `2, …, j + 1` of the input, little-endian. -/
def bridgeBits (j : ℕ) (p : List Bool) : ℕ := bitsVal ((p.drop 2).take j)

/-- The incubator machine's run on an input prefix: nothing until `j + 3` bits are read. -/
def incRun (life : Bool → Bool → List Obs) (j m k : ℕ) (p : List Bool) : List Obs :=
  if j + 3 ≤ p.length then
    decode life m k (p.getD 0 false) (p.getD 1 false) (bridgeBits j p) (p.getD (j + 2) false)
  else []

theorem incRun_mono (life : Bool → Bool → List Obs) (j m k : ℕ) (p q : List Bool) (hpq : p <+: q) :
    incRun life j m k p <+: incRun life j m k q := by
  obtain ⟨r, rfl⟩ := hpq
  unfold incRun
  by_cases hp : j + 3 ≤ p.length
  · have hq : j + 3 ≤ (p ++ r).length := by simp only [List.length_append]; omega
    simp only [hp, hq, ↓reduceIte]
    have hg : ∀ n, n < p.length → (p ++ r).getD n false = p.getD n false := by
      intro n hn
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]
    have hb : bridgeBits j (p ++ r) = bridgeBits j p := by
      unfold bridgeBits
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by simp only [List.length_drop]; omega)]
    rw [hg 0 (by omega), hg 1 (by omega), hg (j + 2) (by omega), hb]
  · simp only [hp, ↓reduceIte]
    exact List.nil_prefix

theorem incRun_primrec (life : Bool → Bool → List Obs) (j m k : ℕ) :
    Primrec (incRun life j m k) := by
  have hS : Primrec fun t : Bool × Bool × Bool => slotOut life t.1 t.2.1 t.2.2 :=
    Primrec.dom_finite _
  have hC : Primrec fun t : Bool × Bool × Bool => censusOut life t.1 t.2.1 t.2.2 :=
    Primrec.dom_finite _
  have hbit : ∀ n, Primrec fun p : List Bool => p.getD n false := fun n =>
    (Primrec.list_getD false).comp Primrec.id (Primrec.const n)
  have ht : Primrec fun p : List Bool =>
      (p.getD 0 false, p.getD 1 false, p.getD (j + 2) false) :=
    Primrec.pair (hbit 0) (Primrec.pair (hbit 1) (hbit (j + 2)))
  have hx : Primrec (bridgeBits j) := by
    have hf : Primrec fun p : List Bool => (p.drop 2).take j :=
      Primrec.list_take.comp (Primrec.const j) (Primrec.list_drop.comp (Primrec.const 2) Primrec.id)
    have hh : Primrec₂ fun (_ : List Bool) (bn : Bool × ℕ) => bn.1.toNat + 2 * bn.2 :=
      (Primrec.nat_add.comp ((Primrec.dom_finite Bool.toNat).comp Primrec.fst)
        (Primrec.nat_double.comp Primrec.snd)).comp₂ Primrec₂.right
    exact (Primrec.list_foldr hf (Primrec.const 0) hh).of_eq fun p => rfl
  have hd : Primrec fun p : List Bool =>
      decode life m k (p.getD 0 false) (p.getD 1 false) (bridgeBits j p)
        (p.getD (j + 2) false) := by
    unfold decode
    refine Primrec.ite (Primrec.nat_lt.comp hx (Primrec.const m)) (hS.comp ht) ?_
    exact Primrec.ite (Primrec.nat_lt.comp hx (Primrec.const (m + k))) (hC.comp ht)
      (Primrec.const [])
  unfold incRun
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.const (j + 3)) Primrec.list_length) hd
    (Primrec.const [])

/-- **An incubator machine.** Reads the coin, the auxiliary variable, `j` bridge bits and an
index bit (the first `j + 3` bits), then outputs the life `life r c` of the observer its bridge
picks, or nothing at all when the slot bridge names an empty room. Slot weight `a = m / 2^j`,
census weight `c = k / 2^j`; the other `2^j - m - k` bridge numbers output nothing. -/
def incubatorWith (life : Bool → Bool → List Obs) (j m k : ℕ) : MonoMachine Obs where
  run := incRun life j m k
  mono := incRun_mono life j m k
  comp := (incRun_primrec life j m k).to_comp


/-! ## Events about the first `K` bits -/

/-- The first `K` bits of a tape, as a function on `Fin K`. -/
def window (K : ℕ) (ω : Tape) : Fin K → Bool := fun i => ω i

/-- The measure of an event that depends only on the first `K` bits: each window has
weight `2⁻¹ ^ K` (from `tapeMeasure_take_mem_shift_mem`). -/
theorem tapeMeasure_window (K : ℕ) (P : (Fin K → Bool) → Prop) [DecidablePred P] :
    tapeMeasure {ω | P (window K ω)} = ∑ w, if P w then (2⁻¹ : ℝ≥0∞) ^ K else 0 := by
  have hset : {ω | P (window K ω)} =
      {ω | ω.take K ∈ (Finset.univ.filter P).image List.ofFn ∧ Tape.shift K ω ∈ Set.univ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_univ, and_true, Tape.take, List.ofFn_inj]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact hw⟩
  rw [hset, tapeMeasure_take_mem_shift_mem _ (by simp) MeasurableSet.univ, measure_univ,
    Finset.card_image_of_injective _ List.ofFn_injective, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## The machine reads a window of `j + 3` bits -/

/-- The bridge number of a tape: bits `2, …, j + 1`, little-endian. -/
def tapeVal (j : ℕ) (ω : Tape) : ℕ := ∑ t : Fin j, (ω (t + 2)).toNat * 2 ^ (t : ℕ)

theorem bitsVal_ofFn (j : ℕ) (g : Fin j → Bool) :
    bitsVal (List.ofFn g) = ∑ t : Fin j, (g t).toNat * 2 ^ (t : ℕ) := by
  induction j with
  | zero => simp [bitsVal]
  | succ j ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    simp only [bitsVal, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    ring

theorem getD_take (ω : Tape) {n i : ℕ} (hi : i < n) : (ω.take n).getD i false = ω i := by
  simp [Tape.take, List.getD_eq_getElem?_getD, hi]

theorem bridgeBits_take (j : ℕ) (ω : Tape) {n : ℕ} (hn : j + 2 ≤ n) :
    bridgeBits j (ω.take n) = tapeVal j ω := by
  unfold bridgeBits tapeVal
  rw [← bitsVal_ofFn]
  congr 1
  apply List.ext_getElem
  · simp only [Tape.take, List.length_take, List.length_drop, List.length_ofFn, inf_eq_left]
    omega
  · intro i h1 h2
    simp [Tape.take, List.getElem_take, List.getElem_drop, add_comm]

theorem incRun_take (life : Bool → Bool → List Obs) (j m k : ℕ) (ω : Tape) {n : ℕ}
    (hn : j + 3 ≤ n) :
    incRun life j m k (ω.take n) = decode life m k (ω 0) (ω 1) (tapeVal j ω) (ω (j + 2)) := by
  have hl : j + 3 ≤ (ω.take n).length := by simp [Tape.take, hn]
  simp only [incRun, hl, ↓reduceIte]
  rw [getD_take ω (by omega), getD_take ω (by omega), getD_take ω (by omega),
    bridgeBits_take j ω (by omega)]

/-- Coin, auxiliary, index, bridge number, read off a window. -/
def unpack (j : ℕ) (w : Fin (j + 3) → Bool) : Bool × Bool × Bool × Fin (2 ^ j) :=
  (w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨j + 2, by omega⟩,
    finFunctionFinEquiv fun t : Fin j => (⟨(w ⟨t + 2, by omega⟩).toNat, Bool.toNat_lt _⟩ : Fin 2))

theorem unpack_window (j : ℕ) (ω : Tape) :
    (unpack j (window (j + 3) ω)).1 = ω 0 ∧ (unpack j (window (j + 3) ω)).2.1 = ω 1 ∧
      (unpack j (window (j + 3) ω)).2.2.1 = ω (j + 2) ∧
      ((unpack j (window (j + 3) ω)).2.2.2 : ℕ) = tapeVal j ω := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [unpack]
  rw [finFunctionFinEquiv_apply]
  rfl

theorem unpack_bijective (j : ℕ) : Function.Bijective (unpack j) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro w w' hww
    simp only [unpack, Prod.mk.injEq] at hww
    obtain ⟨h0, h1, h2, h3⟩ := hww
    have h3' := congrFun (finFunctionFinEquiv.injective h3)
    funext ⟨i, hi⟩
    by_cases i0 : i = 0
    · subst i0; exact h0
    by_cases i1 : i = 1
    · subst i1; exact h1
    by_cases i2 : i = j + 2
    · subst i2; exact h2
    have := h3' ⟨i - 2, by omega⟩
    simp only [Fin.mk.injEq] at this
    have e : i - 2 + 2 = i := by omega
    simp only [e] at this
    revert this
    cases w ⟨i, hi⟩ <;> cases w' ⟨i, hi⟩ <;> simp
  · simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod]
    ring

/-- What a window must contain for the machine's output to begin with `h`. -/
def winPred (life : Bool → Bool → List Obs) (j m k : ℕ) (h : List Obs)
    (w : Fin (j + 3) → Bool) : Prop :=
  h <+: decode life m k (unpack j w).1 (unpack j w).2.1 (unpack j w).2.2.2 (unpack j w).2.2.1

instance (life : Bool → Bool → List Obs) (j m k : ℕ) (h : List Obs) :
    DecidablePred (winPred life j m k h) := fun _ => by unfold winPred; infer_instance

theorem produces_eq (life : Bool → Bool → List Obs) (j m k : ℕ) {h : List Obs}
    (hh : h ≠ []) :
    Produces (incubatorWith life j m k) h = {ω | winPred life j m k h (window (j + 3) ω)} := by
  ext ω
  obtain ⟨e0, e1, e2, e3⟩ := unpack_window j ω
  simp only [Set.mem_ofPred_eq, winPred, e0, e1, e2, e3]
  constructor
  · rintro ⟨n, hn⟩
    change h <+: incRun life j m k _ at hn
    by_cases hjn : j + 3 ≤ n
    · rwa [incRun_take life j m k ω hjn] at hn
    · have hl : ¬ j + 3 ≤ (ω.take n).length := by simpa [Tape.take] using hjn
      simp only [incRun, hl, ↓reduceIte, List.prefix_nil] at hn
      exact absurd hn hh
  · intro hd
    exact ⟨j + 3, by change h <+: incRun life j m k _; rwa [incRun_take life j m k ω le_rfl]⟩

/-! ## The semimeasure, summed over the world, the bridge and the index -/

/-- Summing over the `2 ^ j` bridge numbers: `m` of them pick the slot bridge, `k` the census
bridge, the rest output nothing. -/
theorem sum_bridge (life : Bool → Bool → List Obs) (m k N : ℕ) (hmk : m + k ≤ N)
    (c s i : Bool) {h : List Obs} (hh : h ≠ []) (q : ℝ≥0∞) :
    ∑ y : Fin N, (if h <+: decode life m k c s y i then q else 0) =
      m * (if h <+: slotOut life c s i then q else 0) +
        k * (if h <+: censusOut life c s i then q else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun y => if h <+: decode life m k c s y i then q else 0) N]
  obtain ⟨r, rfl⟩ : ∃ r, N = m + k + r := ⟨N - (m + k), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∀ y ∈ Finset.range m, (if h <+: decode life m k c s y i then q else 0) =
      (if h <+: slotOut life c s i then q else 0) := by
    intro y hy
    rw [Finset.mem_range] at hy
    simp [decode, hy]
  have e2 : ∀ y ∈ Finset.range k, (if h <+: decode life m k c s (m + y) i then q else 0) =
      (if h <+: censusOut life c s i then q else 0) := by
    intro y hy
    rw [Finset.mem_range] at hy
    simp [decode, hy]
  have e3 : ∀ y ∈ Finset.range r,
      (if h <+: decode life m k c s (m + k + y) i then q else 0) = 0 := by
    intro y _
    have n1 : ¬ m + k + y < m := by omega
    have n2 : ¬ m + k + y < m + k := by omega
    simp [decode, n1, n2, List.prefix_nil, hh]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3]
  simp

/-- `M` of an incubator machine, for any nonempty history: each (coin, auxiliary, index)
triple has weight `2⁻¹ ^ 3`, the slot bridge `m / 2 ^ j`, the census bridge `k / 2 ^ j`. -/
theorem M_eq_sum (life : Bool → Bool → List Obs) (j m k : ℕ) (hmk : m + k ≤ 2 ^ j)
    {h : List Obs} (hh : h ≠ []) :
    M (incubatorWith life j m k) h = ∑ c : Bool, ∑ s : Bool, ∑ i : Bool,
      ((m : ℝ≥0∞) * (if h <+: slotOut life c s i then 2⁻¹ ^ (j + 3) else 0) +
        k * (if h <+: censusOut life c s i then 2⁻¹ ^ (j + 3) else 0)) := by
  rw [M, produces_eq life j m k hh, tapeMeasure_window]
  simp only [winPred]
  rw [(unpack_bijective j).sum_comp (fun x =>
      if h <+: decode life m k x.1 x.2.1 x.2.2.2 x.2.2.1 then (2⁻¹ : ℝ≥0∞) ^ (j + 3) else 0)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  exact sum_bridge life m k (2 ^ j) hmk c s i hh _

/-! ## The incubator: label first, then the coin -/

/-- **The incubator machine** (Stuart's Figure 1 stream: wake, room label, coin reveal). -/
def incubator (j m k : ℕ) : MonoMachine Obs := incubatorWith lateReveal j m k

/-- The same experiment with the coin revealed before the room label. -/
def incubatorEarly (j m k : ℕ) : MonoMachine Obs := incubatorWith earlyReveal j m k

section
variable (j m k : ℕ) (hmk : m + k ≤ 2 ^ j)
include hmk

theorem M_wake_labelA_heads :
    M (incubator j m k) [wake, labelA, heads] = (m + 2 * k) * 2⁻¹ ^ (j + 3) := by
  rw [incubator, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, lateReveal, label, reveal, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons,
      left_eq_ite_iff, reduceCtorEq, imp_false, List.prefix_rfl, and_true, true_and, ite_self,
      false_and, add_zero, List.prefix_nil, zero_add, and_self]
  ring

theorem M_wake_labelA :
    M (incubator j m k) [wake, labelA] = (3 * m + 4 * k) * 2⁻¹ ^ (j + 3) := by
  rw [incubator, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, lateReveal, label, reveal, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons,
      List.nil_prefix, and_self, ite_self, and_true, reduceCtorEq, add_zero, List.prefix_nil,
      zero_add]
  ring

theorem M_wake_labelB_heads :
    M (incubator j m k) [wake, labelB, heads] = (m + 2 * k) * 2⁻¹ ^ (j + 3) := by
  rw [incubator, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, lateReveal, label, reveal, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons, reduceCtorEq,
      left_eq_ite_iff, imp_false, List.prefix_rfl, and_true, false_and, ite_self, add_zero,
      zero_add, true_and, List.prefix_nil, and_self]
  ring

theorem M_wake_labelB :
    M (incubator j m k) [wake, labelB] = (3 * m + 4 * k) * 2⁻¹ ^ (j + 3) := by
  rw [incubator, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, lateReveal, label, reveal, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons, reduceCtorEq,
      List.nil_prefix, and_true, ite_self, add_zero, zero_add, and_self, List.prefix_nil]
  ring

theorem M_wake :
    M (incubator j m k) [wake] = (6 * m + 8 * k) * 2⁻¹ ^ (j + 3) := by
  rw [incubator, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, lateReveal, label, reveal, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons,
      List.nil_prefix, and_self, ite_self, and_true, List.prefix_nil, List.cons_ne_self,
      zero_add]
  ring

theorem M_early_wake_heads :
    M (incubatorEarly j m k) [wake, heads] = (2 * m + 4 * k) * 2⁻¹ ^ (j + 3) := by
  rw [incubatorEarly, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, earlyReveal, reveal, label, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons,
      left_eq_ite_iff, reduceCtorEq, imp_false, List.nil_prefix, and_true, true_and, ite_self,
      List.prefix_nil, and_self, zero_add, add_zero]
  ring

theorem M_early_wake :
    M (incubatorEarly j m k) [wake] = (6 * m + 8 * k) * 2⁻¹ ^ (j + 3) := by
  rw [incubatorEarly, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, earlyReveal, reveal, label, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons,
      List.nil_prefix, and_self, ite_self, and_true, List.prefix_nil, List.cons_ne_self,
      zero_add]
  ring

end

/-! ## Conditional predictions -/

theorem scale_ne_zero (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (j + 3) ≠ 0 :=
  pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

theorem scale_ne_top (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (j + 3) ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)

/-- The dyadic weights: `(a + 2c)/(3a + 4c)` with `a = m/2^j`, `c = k/2^j` is
`(m + 2k)/(3m + 4k)`. -/
theorem weights_div (j m k : ℕ) :
    ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j)) =
      ((m : ℝ≥0∞) + 2 * k) / (3 * m + 4 * k) := by
  have h0 : ((2 : ℝ≥0∞) ^ j)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have h1 : ((2 : ℝ≥0∞) ^ j)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero)
  have ha : (m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j) = (m + 2 * k) * (2 ^ j)⁻¹ := by
    simp only [div_eq_mul_inv]; ring
  have hb : 3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j) =
      (3 * m + 4 * k) * (2 ^ j)⁻¹ := by
    simp only [div_eq_mul_inv]; ring
  rw [ha, hb, ENNReal.mul_div_mul_right _ _ h0 h1]

section
variable (j m k : ℕ) (hmk : m + k ≤ 2 ^ j)
include hmk

/-- **After the label.** The `A`-observer's prediction that the coin is revealed heads is
`(a + 2c)/(3a + 4c)`, `a = m/2^j` the slot weight and `c = k/2^j` the census weight. -/
theorem cond_labelA_heads :
    cond (incubator j m k) [wake, labelA] [heads] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j)) := by
  rw [weights_div, cond, List.cons_append, List.cons_append, List.nil_append,
    M_wake_labelA_heads j m k hmk, M_wake_labelA j m k hmk,
    ENNReal.mul_div_mul_right _ _ (scale_ne_zero j) (scale_ne_top j)]

/-- The same for the `B`-observer. -/
theorem cond_labelB_heads :
    cond (incubator j m k) [wake, labelB] [heads] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j)) := by
  rw [weights_div, cond, List.cons_append, List.cons_append, List.nil_append,
    M_wake_labelB_heads j m k hmk, M_wake_labelB j m k hmk,
    ENNReal.mul_div_mul_right _ _ (scale_ne_zero j) (scale_ne_top j)]

/-- **Before the label** (Stuart's §1.8), on the label-first stream: the total weight of the
heads continuations of `[wake]`, whichever label comes next, over `M [wake]`. -/
theorem preLabel_heads :
    (M (incubator j m k) [wake, labelA, heads] + M (incubator j m k) [wake, labelB, heads]) /
        M (incubator j m k) [wake] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j)) := by
  rw [weights_div, M_wake_labelA_heads j m k hmk, M_wake_labelB_heads j m k hmk,
    M_wake j m k hmk, ← add_mul,
    show (m : ℝ≥0∞) + 2 * k + (m + 2 * k) = 2 * (m + 2 * k) by ring,
    show (6 * m + 8 * k : ℝ≥0∞) = 2 * (3 * m + 4 * k) by ring,
    ENNReal.mul_div_mul_right _ _ (scale_ne_zero j) (scale_ne_top j),
    ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]

/-- On the label-first stream the symbol after `wake` is always a label, so the literal
`cond … [wake] [heads]` is `0`; the pre-label question is `preLabel_heads` there, or
`cond_early_heads` on the reveal-first stream. -/
theorem cond_wake_heads_late :
    cond (incubator j m k) [wake] [heads] = 0 := by
  rw [cond, List.cons_append, List.nil_append, incubator, M_eq_sum _ j m k hmk (by simp)]
  simp only [Fintype.univ_bool, slotOut, ne_eq, lateReveal, label, reveal, censusOut,
      Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
      Bool.not_eq_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_singleton,
      Bool.not_eq_false, Bool.false_eq_true, and_false, List.cons_prefix_cons, reduceCtorEq,
      List.nil_prefix, and_true, ite_self, add_zero, zero_add, List.prefix_nil,
      ENNReal.zero_div]

/-- **Before the label, as a literal `cond`** (Stuart's §1.8): when the coin is revealed before
the room label, `cond … [wake] [heads]` is the same number as after the label. -/
theorem cond_early_heads :
    cond (incubatorEarly j m k) [wake] [heads] =
      ((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
        (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j)) := by
  rw [weights_div, cond, List.cons_append, List.nil_append,
    M_early_wake_heads j m k hmk, M_early_wake j m k hmk,
    ENNReal.mul_div_mul_right _ _ (scale_ne_zero j) (scale_ne_top j),
    show (2 * m + 4 * k : ℝ≥0∞) = 2 * (m + 2 * k) by ring,
    show (6 * m + 8 * k : ℝ≥0∞) = 2 * (3 * m + 4 * k) by ring,
    ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]

end

/-- Pure slot bridge (`k = 0`): thirder. -/
theorem cond_slot (j m : ℕ) (hm : 0 < m) (hmj : m ≤ 2 ^ j) :
    cond (incubator j m 0) [wake, labelA] [heads] = 3⁻¹ := by
  rw [cond_labelA_heads j m 0 (by simpa using hmj), weights_div]
  have : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Nat.cast_zero, mul_zero, add_zero]
  rw [show (3 : ℝ≥0∞) * m = m * 3 by ring, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp [this])
    (by simp), mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel this (ENNReal.natCast_ne_top m),
    one_mul]

/-- Pure census bridge (`m = 0`): halfer. -/
theorem cond_census (j k : ℕ) (hk : 0 < k) (hkj : k ≤ 2 ^ j) :
    cond (incubator j 0 k) [wake, labelA] [heads] = 2⁻¹ := by
  rw [cond_labelA_heads j 0 k (by simpa using hkj), weights_div]
  have : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have h0 : (2 : ℝ≥0∞) * k ≠ 0 := mul_ne_zero two_ne_zero this
  have h1 : (2 : ℝ≥0∞) * k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top k)
  rw [show (4 : ℝ≥0∞) * k = 2 * (2 * k) by ring, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel h0 h1, mul_one]

/-- **The toy model's number, from a real semimeasure.** The incubator machine's prediction is
`SOA.labelPost (mix a c slot census)` of `SOA/FourWorld.lean`, with `a = m/2^j`, `c = k/2^j`. -/
theorem cond_eq_labelPost (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) (hpos : 0 < m + k) :
    cond (incubator j m k) [wake, labelA] [heads] =
      ENNReal.ofReal (labelPost (mix ((m : ℚ) / 2 ^ j) ((k : ℚ) / 2 ^ j) slot census) : ℝ) := by
  rw [cond_labelA_heads j m k hmk, weights_div,
    labelPost_mix_slot_census _ _ (by positivity) (by
      have : (0 : ℚ) < m + k := by exact_mod_cast hpos
      rw [← add_div]; positivity)]
  have e : ((m : ℚ) / 2 ^ j + 2 * (k / 2 ^ j)) / (3 * (m / 2 ^ j) + 4 * (k / 2 ^ j)) =
      ((m + 2 * k : ℕ) : ℚ) / ((3 * m + 4 * k : ℕ) : ℚ) := by
    push_cast
    have : (2 : ℚ) ^ j ≠ 0 := by positivity
    field_simp
  have hd : (0 : ℝ) < ((3 * m + 4 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * m + 4 * k)
  rw [e, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  push_cast
  rfl

/-! ## Every universal machine is a limit of universal machines that answer this way -/

theorem M_wake_labelA_ne_zero (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) (hpos : 0 < m + k) :
    M (incubator j m k) [wake, labelA] ≠ 0 := by
  rw [M_wake_labelA j m k hmk]
  refine mul_ne_zero ?_ (scale_ne_zero j)
  have : (3 * m + 4 * k : ℕ) ≠ 0 := by omega
  exact_mod_cast this

/-- **Corollary.** For every universal `U` and all dyadic weights `a = m/2^j`, `c = k/2^j`
(`0 < m + k ≤ 2^j`), the machines `switch n U (incubator j m k)` are universal and their
post-label prediction of heads tends to `(a + 2c)/(3a + 4c)`. -/
theorem universal_incubator {U : MonoMachine Obs} (hU : Universal U) (j m k : ℕ)
    (hmk : m + k ≤ 2 ^ j) (hpos : 0 < m + k) :
    (∀ n, Universal (switch n U (incubator j m k))) ∧
      Filter.Tendsto (fun n => cond (switch n U (incubator j m k)) [wake, labelA] [heads])
        Filter.atTop
        (nhds (((m : ℝ≥0∞) / 2 ^ j + 2 * ((k : ℝ≥0∞) / 2 ^ j)) /
          (3 * ((m : ℝ≥0∞) / 2 ^ j) + 4 * ((k : ℝ≥0∞) / 2 ^ j)))) := by
  rw [← cond_labelA_heads j m k hmk]
  exact universal_cond_unconstrained hU _ _ _ (M_wake_labelA_ne_zero j m k hmk hpos)

/-- In particular, from any universal machine: universal machines whose `A`-observer
prediction tends to the thirder `1/3`, and others whose prediction tends to the halfer `1/2`. -/
theorem universal_thirder_and_halfer {U : MonoMachine Obs} (hU : Universal U) :
    (∀ n, Universal (switch n U (incubator 0 1 0))) ∧
      Filter.Tendsto (fun n => cond (switch n U (incubator 0 1 0)) [wake, labelA] [heads])
        Filter.atTop (nhds 3⁻¹) ∧
    (∀ n, Universal (switch n U (incubator 0 0 1))) ∧
      Filter.Tendsto (fun n => cond (switch n U (incubator 0 0 1)) [wake, labelA] [heads])
        Filter.atTop (nhds 2⁻¹) := by
  obtain ⟨h1, h2⟩ := universal_cond_unconstrained hU (incubator 0 1 0) [wake, labelA] [heads]
    (M_wake_labelA_ne_zero 0 1 0 (by norm_num) (by norm_num))
  obtain ⟨h3, h4⟩ := universal_cond_unconstrained hU (incubator 0 0 1) [wake, labelA] [heads]
    (M_wake_labelA_ne_zero 0 0 1 (by norm_num) (by norm_num))
  rw [cond_slot 0 1 (by norm_num) (by norm_num)] at h2
  rw [cond_census 0 1 (by norm_num) (by norm_num)] at h4
  exact ⟨h1, h2, h3, h4⟩

#print axioms universal_incubator
#print axioms universal_thirder_and_halfer
#print axioms cond_labelA_heads
#print axioms cond_labelB_heads
#print axioms preLabel_heads
#print axioms cond_wake_heads_late
#print axioms cond_early_heads
#print axioms cond_slot
#print axioms cond_census
#print axioms cond_eq_labelPost

end SOA.Solomonoff.Incubator

/-! ## The incubator machine is a composite of world, bridge and life -/

open Set

namespace SOA.Solomonoff

namespace Incubator

/-- The incubator's world: the coin and the auxiliary variable, two bits. -/
def incWorld : PrefixDecoder Unit (Bool × Bool) :=
  fixedDecoder Unit 2 (f := fun _ p => (p.getD 0 false, p.getD 1 false))
    (Primrec.pair ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))
      ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 1))).to₂

/-- The bridge's choice in world `(c, s)` from bridge number `x` and index bit `i`: an observer
`(room, coin)`, or `none`. -/
def incChoice (m k : ℕ) (c s : Bool) (x : ℕ) (i : Bool) : Option (Bool × Bool) :=
  if x < m then (if c = true ∧ s ≠ i then none else some (i, c))
  else if x < m + k then some (if c = true then s else i, c) else none

theorem primrec_bitsVal : Primrec bitsVal := by
  have hh : Primrec₂ fun (_ : List Bool) (bn : Bool × ℕ) => bn.1.toNat + 2 * bn.2 :=
    (Primrec.nat_add.comp ((Primrec.dom_finite Bool.toNat).comp Primrec.fst)
      (Primrec.nat_double.comp Primrec.snd)).comp₂ Primrec₂.right
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hh).of_eq fun p => rfl

/-- The incubator's bridge: `j` bits of bridge number and an index bit. -/
def incBridge (j m k : ℕ) : PrefixDecoder (Bool × Bool) (Option (Bool × Bool)) :=
  fixedDecoder (Bool × Bool) (j + 1)
    (f := fun cs r => incChoice m k cs.1 cs.2 (bitsVal (r.take j)) (r.getD j false)) (by
      have hc : Primrec fun t : (Bool × Bool) × ℕ × Bool =>
          incChoice m k t.1.1 t.1.2 t.2.1 t.2.2 := by
        unfold incChoice
        refine Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.const m)) (Primrec.dom_finite (fun u : Bool × Bool × Bool =>
            if u.1 = true ∧ u.2.1 ≠ u.2.2 then none else some (u.2.2, u.1)) |>.comp
            (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
              (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))) ?_
        refine Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.const (m + k))) ?_ (Primrec.const none)
        exact Primrec.dom_finite (fun u : Bool × Bool × Bool =>
            some (if u.1 = true then u.2.1 else u.2.2, u.1)) |>.comp
            (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair
              (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
      exact hc.comp (Primrec.pair Primrec.fst (Primrec.pair
        (primrec_bitsVal.comp (Primrec.list_take.comp (Primrec.const j) Primrec.snd))
        ((Primrec.list_getD false).comp Primrec.snd (Primrec.const j)))))

/-- The incubator's life machine: observer `(r, c)` outputs `life r c`. -/
def incLife (life : Bool → Bool → List Obs) : ParamMachine (Bool × Bool) Obs where
  run rc _ := life rc.1 rc.2
  mono _ _ _ _ := List.prefix_refl _
  comp := ((Primrec.dom_finite fun rc : Bool × Bool => life rc.1 rc.2).comp Primrec.fst).to_comp

/-- **The incubator machine is a composite** of a two-bit world, a `(j + 1)`-bit bridge and the
observers' lives. -/
theorem incubator_run_eq_composite (life : Bool → Bool → List Obs) (j m k : ℕ) :
    (incubatorWith life j m k).run = (composite incWorld (incBridge j m k) (incLife life)).run := by
  funext p
  change incRun life j m k p = compositeRun incWorld (incBridge j m k) (incLife life) p
  by_cases hp2 : 2 ≤ p.length
  · have hW : incWorld.run () p = some ((p.getD 0 false, p.getD 1 false), 2) := by
      simp [incWorld, fixedDecoder, hp2, List.getD_eq_getElem?_getD]
    rw [compositeRun_of_run hW]
    by_cases hp : j + 3 ≤ p.length
    · have hlen : j + 1 ≤ (p.drop 2).length := by simp; omega
      have hx : bitsVal (((p.drop 2).take (j + 1)).take j) = bridgeBits j p := by
        rw [List.take_take, min_eq_left (Nat.le_succ j)]
        rfl
      have hi : ((p.drop 2).take (j + 1)).getD j false = p.getD (j + 2) false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
        simp [add_comm]
      have hB : (incBridge j m k).run (p.getD 0 false, p.getD 1 false) (p.drop 2) =
          some (incChoice m k (p.getD 0 false) (p.getD 1 false) (bridgeBits j p)
            (p.getD (j + 2) false), j + 1) := by
        simp only [incBridge, fixedDecoder, hlen, ite_true]
        rw [hx, hi]
      unfold incRun
      simp only [hp, ↓reduceIte]
      rcases hC : incChoice m k (p.getD 0 false) (p.getD 1 false) (bridgeBits j p)
          (p.getD (j + 2) false) with _ | ⟨r, c⟩
      · rw [hC] at hB
        rw [afterWorld_eq_nil fun o j => by rw [hB]; simp]
        unfold incChoice at hC
        unfold decode slotOut
        split_ifs at hC ⊢ <;> simp_all
      · rw [hC] at hB
        rw [afterWorld_of_run hB]
        change _ = life r c
        unfold incChoice at hC
        unfold decode slotOut censusOut
        split_ifs at hC ⊢ <;> simp_all
    · have hB : (incBridge j m k).run (p.getD 0 false, p.getD 1 false) (p.drop 2) = none := by
        have : ¬ j + 1 ≤ (p.drop 2).length := by simp only [List.length_drop]; omega
        simp only [incBridge, fixedDecoder, this, ↓reduceIte]
      rw [afterWorld_eq_nil fun o j => by rw [hB]; simp]
      unfold incRun
      simp only [hp, ↓reduceIte]
  · have hW : incWorld.run () p = none := by
      simp [incWorld, fixedDecoder, hp2]
    rw [compositeRun_of_none hW]
    unfold incRun
    have : ¬ j + 3 ≤ p.length := by omega
    simp only [this, ↓reduceIte]

/-- So the incubator's semimeasure is a `General.joint` of its world, bridge and life parts. -/
theorem M_incubator_eq_joint (life : Bool → Bool → List Obs) (j m k : ℕ) {h : List Obs}
    (hh : h ≠ []) :
    M (incubatorWith life j m k) h =
      SOA.General.joint (worldMeasure incWorld) (bridgeOf (incBridge j m k))
        (lifeKernel (incLife life)) h univ := by
  rw [← M_composite _ _ _ hh]
  unfold M Produces
  rw [incubator_run_eq_composite]

end Incubator

end SOA.Solomonoff
