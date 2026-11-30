import SOA.Solomonoff.Basic

/-!
# The incubator as a monotone machine

WIP
-/

open MeasureTheory
open scoped ENNReal

namespace SOA.Solomonoff.Incubator

/-! ## Observations -/

/-- Observations are natural numbers; these five are the ones the experiment emits. -/
abbrev Obs := ℕ

def wake : Obs := 0
def labelA : Obs := 1
def labelB : Obs := 2
def heads : Obs := 3
def tails : Obs := 4

/-- The room-plaque observation for room `r` (`true` is room `A`). -/
def label (r : Bool) : Obs := if r then labelA else labelB

/-- The coin reveal (`true` is heads). -/
def reveal (c : Bool) : Obs := if c then heads else tails

/-! ## The machine -/

/-- Little-endian value of a bit list. -/
def bitsVal (l : List Bool) : ℕ := l.foldr (fun b n => b.toNat + 2 * n) 0

/-- Slot bridge, index bit `i` names a room; output its occupant, or nothing if it is empty.
`c` is the coin (`true` = heads), `s` the auxiliary variable (the room heads-Beauty is in). -/
def slotOut (c s i : Bool) : List Obs :=
  if c = true ∧ s ≠ i then [] else [wake, label i, reveal c]

/-- Census bridge: pick uniformly among the subjects who exist. In a heads world there is one
subject (room `s`) and the index bit is not used; in a tails world it picks the room. -/
def censusOut (c s i : Bool) : List Obs :=
  if c = true then [wake, label s, reveal c] else [wake, label i, reveal c]

/-- What a full window of `j + 3` bits outputs: coin `c`, auxiliary `s`, bridge number `x`
(slot if `x < m`, census if `m ≤ x < m + k`, otherwise not an experimental stream), index `i`. -/
def decode (m k : ℕ) (c s : Bool) (x : ℕ) (i : Bool) : List Obs :=
  if x < m then slotOut c s i else if x < m + k then censusOut c s i else []

/-- The bridge number: bits `2, …, j + 1` of the input, little-endian. -/
def bridgeBits (j : ℕ) (p : List Bool) : ℕ := bitsVal ((p.drop 2).take j)

def incRun (j m k : ℕ) (p : List Bool) : List Obs :=
  if j + 3 ≤ p.length then
    decode m k (p.getD 0 false) (p.getD 1 false) (bridgeBits j p) (p.getD (j + 2) false)
  else []

theorem incRun_mono (j m k : ℕ) (p q : List Bool) (hpq : p <+: q) :
    incRun j m k p <+: incRun j m k q := by
  obtain ⟨r, rfl⟩ := hpq
  unfold incRun
  by_cases hp : j + 3 ≤ p.length
  · have hq : j + 3 ≤ (p ++ r).length := by simp; omega
    simp only [hp, hq, ↓reduceIte]
    have hg : ∀ n, n < p.length → (p ++ r).getD n false = p.getD n false := by
      intro n hn
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]
    have hb : bridgeBits j (p ++ r) = bridgeBits j p := by
      unfold bridgeBits
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    rw [hg 0 (by omega), hg 1 (by omega), hg (j + 2) (by omega), hb]
  · simp only [hp, ↓reduceIte]
    exact List.nil_prefix

theorem incRun_primrec (j m k : ℕ) : Primrec (incRun j m k) := by
  have hS : Primrec fun t : Bool × Bool × Bool => slotOut t.1 t.2.1 t.2.2 :=
    Primrec.dom_finite _
  have hC : Primrec fun t : Bool × Bool × Bool => censusOut t.1 t.2.1 t.2.2 :=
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
      decode m k (p.getD 0 false) (p.getD 1 false) (bridgeBits j p) (p.getD (j + 2) false) := by
    unfold decode
    refine Primrec.ite (Primrec.nat_lt.comp hx (Primrec.const m)) (hS.comp ht) ?_
    exact Primrec.ite (Primrec.nat_lt.comp hx (Primrec.const (m + k))) (hC.comp ht)
      (Primrec.const [])
  unfold incRun
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.const (j + 3)) Primrec.list_length) hd
    (Primrec.const [])

/-- **The incubator machine.** Reads the coin, the auxiliary variable, `j` bridge bits and an
index bit, then outputs `[wake, label, reveal]` for the observer its bridge picks (or nothing
when the slot bridge names an empty room). Slot weight `a = m / 2^j`, census weight
`c = k / 2^j`. -/
def incubator (j m k : ℕ) : MonoMachine Obs where
  run := incRun j m k
  mono := incRun_mono j m k
  comp := (incRun_primrec j m k).to_comp


/-! ## Cylinder measures of the fair-coin tape -/

/-- The first `K` bits of a tape, as a function on `Fin K`. -/
def window (K : ℕ) (ω : Tape) : Fin K → Bool := fun i => ω i

theorem inc_measurable_window (K : ℕ) : Measurable (window K) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem inc_coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.bernoulli_apply]
  cases b <;> simp [ENNReal.one_sub_inv_two]

/-- A cylinder of length `K` has measure `2⁻¹ ^ K`. -/
theorem inc_cyl (K : ℕ) (f : Fin K → Bool) :
    tapeMeasure {ω | window K ω = f} = 2⁻¹ ^ K := by
  have : {ω | window K ω = f} =
      Set.pi (↑(Finset.range K)) (fun n => {if h : n < K then f ⟨n, h⟩ else false}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff, funext_iff, window, Fin.forall_iff]
    constructor
    · intro h n hn; simp only [hn, ↓reduceDIte]; exact h n hn
    · intro h n hn; have := h n hn; simpa only [hn, ↓reduceDIte] using this
  rw [this, tapeMeasure, Measure.infinitePi_pi (μ := fun _ => coin) (s := Finset.range K)
    (fun _ _ => measurableSet_singleton _)]
  simp [inc_coin_singleton]

/-- The measure of an event that depends only on the first `K` bits. -/
theorem inc_window_sum (K : ℕ) (P : (Fin K → Bool) → Prop) [DecidablePred P] :
    tapeMeasure {ω | P (window K ω)} = ∑ w, if P w then (2⁻¹ : ℝ≥0∞) ^ K else 0 := by
  have : {ω | P (window K ω)} = ⋃ w ∈ (Finset.univ.filter P), {ω | window K ω = w} := by
    ext ω; simp
  rw [this, measure_biUnion_finset]
  · simp only [inc_cyl, Finset.sum_filter]
  · intro w₁ _ w₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => hne (h₁.symm.trans h₂)
  · intro w _
    exact inc_measurable_window K (measurableSet_singleton w)


/-! ## The machine reads a window of `j + 3` bits -/

/-- The bridge number of a tape: bits `2, …, j + 1`, little-endian. -/
def tapeVal (j : ℕ) (ω : Tape) : ℕ := ∑ t : Fin j, (ω (t + 2)).toNat * 2 ^ (t : ℕ)

theorem inc_bitsVal_ofFn (j : ℕ) (g : Fin j → Bool) :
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

theorem inc_getD_take (ω : Tape) {n i : ℕ} (hi : i < n) : (ω.take n).getD i false = ω i := by
  simp [Tape.take, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi]

theorem inc_bridgeBits_take (j : ℕ) (ω : Tape) {n : ℕ} (hn : j + 2 ≤ n) :
    bridgeBits j (ω.take n) = tapeVal j ω := by
  unfold bridgeBits tapeVal
  rw [← inc_bitsVal_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [Tape.take]; omega
  · intro i h1 h2
    simp [Tape.take, List.getElem_take, List.getElem_drop, add_comm]

theorem inc_incRun_take (j m k : ℕ) (ω : Tape) {n : ℕ} (hn : j + 3 ≤ n) :
    incRun j m k (ω.take n) = decode m k (ω 0) (ω 1) (tapeVal j ω) (ω (j + 2)) := by
  have hl : j + 3 ≤ (ω.take n).length := by simp [Tape.take, hn]
  simp only [incRun, hl, ↓reduceIte]
  rw [inc_getD_take ω (by omega), inc_getD_take ω (by omega), inc_getD_take ω (by omega),
    inc_bridgeBits_take j ω (by omega)]

/-- Coin, auxiliary, index, bridge number, read off a window. -/
def unpack (j : ℕ) (w : Fin (j + 3) → Bool) : Bool × Bool × Bool × Fin (2 ^ j) :=
  (w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨j + 2, by omega⟩,
    finFunctionFinEquiv fun t : Fin j => (⟨(w ⟨t + 2, by omega⟩).toNat, Bool.toNat_lt _⟩ : Fin 2))

theorem inc_unpack_window (j : ℕ) (ω : Tape) :
    (unpack j (window (j + 3) ω)).1 = ω 0 ∧ (unpack j (window (j + 3) ω)).2.1 = ω 1 ∧
      (unpack j (window (j + 3) ω)).2.2.1 = ω (j + 2) ∧
      ((unpack j (window (j + 3) ω)).2.2.2 : ℕ) = tapeVal j ω := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [unpack]
  rw [finFunctionFinEquiv_apply]
  rfl

theorem inc_unpack_bijective (j : ℕ) : Function.Bijective (unpack j) := by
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
  · simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring

theorem inc_produces (j m k : ℕ) {h : List Obs} (hh : h ≠ []) :
    Produces (incubator j m k) h =
      {ω | (fun w => h <+: decode m k (unpack j w).1 (unpack j w).2.1
          (unpack j w).2.2.2 (unpack j w).2.2.1) (window (j + 3) ω)} := by
  ext ω
  obtain ⟨e0, e1, e2, e3⟩ := inc_unpack_window j ω
  simp only [Set.mem_ofPred_eq, e0, e1, e2, e3]
  constructor
  · rintro ⟨n, hn⟩
    change h <+: incRun j m k _ at hn
    by_cases hjn : j + 3 ≤ n
    · rwa [inc_incRun_take j m k ω hjn] at hn
    · have hl : ¬ j + 3 ≤ (ω.take n).length := by simpa [Tape.take] using hjn
      simp only [incRun, hl, ↓reduceIte, List.prefix_nil] at hn
      exact absurd hn hh
  · intro hd
    exact ⟨j + 3, by change h <+: incRun j m k _; rwa [inc_incRun_take j m k ω le_rfl]⟩


/-! ## The semimeasure, summed over the world, the bridge and the index -/

/-- Summing over the `2 ^ j` bridge numbers: `m` of them pick the slot bridge, `k` the census
bridge, the rest output nothing. -/
theorem inc_sum_bridge (m k N : ℕ) (hmk : m + k ≤ N) (c s i : Bool) {h : List Obs}
    (hh : h ≠ []) (q : ℝ≥0∞) :
    ∑ y : Fin N, (if h <+: decode m k c s y i then q else 0) =
      m * (if h <+: slotOut c s i then q else 0) + k * (if h <+: censusOut c s i then q else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun y => if h <+: decode m k c s y i then q else 0) N]
  obtain ⟨r, rfl⟩ : ∃ r, N = m + k + r := ⟨N - (m + k), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∀ y ∈ Finset.range m, (if h <+: decode m k c s y i then q else 0) =
      (if h <+: slotOut c s i then q else 0) := by
    intro y hy
    rw [Finset.mem_range] at hy
    simp [decode, hy]
  have e2 : ∀ y ∈ Finset.range k, (if h <+: decode m k c s (m + y) i then q else 0) =
      (if h <+: censusOut c s i then q else 0) := by
    intro y hy
    rw [Finset.mem_range] at hy
    simp [decode, hy]
  have e3 : ∀ y ∈ Finset.range r, (if h <+: decode m k c s (m + k + y) i then q else 0) = 0 := by
    intro y _
    simp [decode, List.prefix_nil, hh]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3]
  simp

/-- `M` of the incubator machine, for any nonempty history: each (coin, auxiliary, index)
triple has weight `2⁻¹ ^ 3`, the slot bridge `m / 2 ^ j`, the census bridge `k / 2 ^ j`. -/
theorem inc_M (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) {h : List Obs} (hh : h ≠ []) :
    M (incubator j m k) h = ∑ c : Bool, ∑ s : Bool, ∑ i : Bool,
      ((m : ℝ≥0∞) * (if h <+: slotOut c s i then 2⁻¹ ^ (j + 3) else 0) +
        k * (if h <+: censusOut c s i then 2⁻¹ ^ (j + 3) else 0)) := by
  rw [M, inc_produces j m k hh, inc_window_sum,
    (inc_unpack_bijective j).sum_comp (fun x =>
      if h <+: decode m k x.1 x.2.1 x.2.2.2 x.2.2.1 then (2⁻¹ : ℝ≥0∞) ^ (j + 3) else 0)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  exact inc_sum_bridge m k (2 ^ j) hmk c s i hh _

theorem M_wake_labelA_heads (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) :
    M (incubator j m k) [wake, labelA, heads] = (m + 2 * k) * 2⁻¹ ^ (j + 3) := by
  rw [inc_M j m k hmk (by simp)]
  simp [Fintype.sum_bool, slotOut, censusOut, label, reveal, wake, labelA, labelB, heads, tails]
  ring

theorem M_wake_labelA (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) :
    M (incubator j m k) [wake, labelA] = (3 * m + 4 * k) * 2⁻¹ ^ (j + 3) := by
  rw [inc_M j m k hmk (by simp)]
  simp [Fintype.sum_bool, slotOut, censusOut, label, reveal, wake, labelA, labelB, heads, tails]
  ring

theorem M_wake_heads (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) :
    M (incubator j m k) [wake, heads] = (2 * m + 4 * k) * 2⁻¹ ^ (j + 3) := by
  rw [inc_M j m k hmk (by simp)]
  simp [Fintype.sum_bool, slotOut, censusOut, label, reveal, wake, labelA, labelB, heads, tails]
  ring

theorem M_wake (j m k : ℕ) (hmk : m + k ≤ 2 ^ j) :
    M (incubator j m k) [wake] = (6 * m + 8 * k) * 2⁻¹ ^ (j + 3) := by
  rw [inc_M j m k hmk (by simp)]
  simp [Fintype.sum_bool, slotOut, censusOut, label, reveal, wake, labelA, labelB, heads, tails]
  ring

end SOA.Solomonoff.Incubator
