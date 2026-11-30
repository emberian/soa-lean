import SOA.Solomonoff.Incubator

/-!
# World, bridge and life: the bridge theory as a real machine

`SOA.General` states the bridge results for an abstract world measure `μ`, bridge weights
`b.sel w o` and life kernel `K o h`, with `joint μ b K h E = ∫⁻ w in E, Σ_o b.sel w o * K o h ∂μ`.
This file builds, from any computable world sampler, bridge and life machine, a monotone machine
whose Solomonoff semimeasure has exactly that shape, and every universal machine dominates it.

The composite machine reads its input tape in three consecutive segments:

1. a **world code**: a `PrefixDecoder` reads bits until it has decoded a world `w`;
2. a **bridge code**: a `PrefixDecoder` with parameter `w` reads further bits until it has
   decoded either an observer `some o` or `none` (the bridge halts: no output ever);
3. the rest of the tape is fed to the **life machine** of observer `o`.

A `PrefixDecoder` reports how many bits it read, and its answer is fixed once read, so its
codewords form a prefix-free set (`PrefixDecoder.isPrefixFree_codes`).

## Main definitions

* `PrefixDecoder P X`, `ParamMachine P α`, `PrefixDecoder.weight d a x`: the total weight
  `Σ 2^{-|q|}` of the codewords decoding to `x`.
* `composite Wd Bd L`: the composite monotone machine.
* `worldMeasure Wd`, `bridgeOf Bd`, `lifeKernel L`: the `General` data it determines.
* `worldEvent Wd E`: the tapes whose decoded world lies in `E`.

## Main results

* `tapeMeasure_seq`: the measure of "read a codeword of `d`, then the rest lies in `S x`" is
  `Σ_x weight d a x * μ (S x)` (independence of consecutive tape segments).
* `tapeMeasure_produces_inter_worldEvent`, `M_composite`: for nonempty `h`,
  `P(output begins with h, world ∈ E) = joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h E`
  and `M (composite Wd Bd L) h = joint … h univ`.
* `post_eq_cond_composite`: `General.post` is the conditional probability of the world event
  given the output, under the composite machine.
* `Simulates.dominates_joint`, `Universal.dominates_joint`: every universal machine dominates the
  mixture `joint … h univ` up to a constant `2⁻¹ ^ |prefix|`.
* `coinComposite`, `M_coinComposite`: a concrete composite machine (fair-coin world, one-bit
  bridge), with `M` computed through `M_composite`.
* `incubator_run_eq_composite`, `M_incubator_eq_joint`: lane B's incubator machine
  (`SOA.Solomonoff.Incubator.incubatorWith`) is a composite, so its semimeasure is a
  `General.joint`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Prefix decoders and parametric machines -/

/-- A prefix decoder with parameter `P`: on input `p` it has either decided nothing yet (`none`)
or decoded `x` from the first `k ≤ |p|` bits (`some (x, k)`), and then every input beginning with
those `k` bits decodes the same. -/
structure PrefixDecoder (P X : Type) [Primcodable P] [Primcodable X] where
  /-- The decoder's answer on a finite input. -/
  run : P → List Bool → Option (X × ℕ)
  le_length : ∀ a p x k, run a p = some (x, k) → k ≤ p.length
  stable : ∀ a p x k, run a p = some (x, k) → ∀ q, p.take k <+: q → run a q = some (x, k)
  comp : Computable₂ run

/-- A family of monotone machines, computable uniformly in the parameter. -/
structure ParamMachine (P α : Type) [Primcodable P] [Primcodable α] where
  /-- The output of machine `a` on a finite input. -/
  run : P → List Bool → List α
  mono : ∀ a p q, p <+: q → run a p <+: run a q
  comp : Computable₂ run

variable {P X W O α : Type} [Primcodable P] [Primcodable X] [Primcodable W] [Primcodable O]
  [Primcodable α]

/-- The machine with parameter `a`. -/
def ParamMachine.toMono (L : ParamMachine P α) (a : P) : MonoMachine α where
  run := L.run a
  mono := L.mono a
  comp := L.comp.comp (Computable.const a) Computable.id

namespace PrefixDecoder

/-- The codewords decoding to `x`. -/
def codesOf (d : PrefixDecoder P X) (a : P) (x : X) : Set (List Bool) :=
  {q | d.run a q = some (x, q.length)}

/-- Total weight `Σ_{q decodes to x} 2^{-|q|}`. -/
noncomputable def weight (d : PrefixDecoder P X) (a : P) (x : X) : ℝ≥0∞ :=
  ∑' q : d.codesOf a x, (2⁻¹ : ℝ≥0∞) ^ (q : List Bool).length

/-- A decoder that has decided on a tape prefix decided on the first `k` bits. -/
theorem run_take_of_run_take {d : PrefixDecoder P X} {a : P} {ω : Tape} {n k : ℕ} {x : X}
    (h : d.run a (ω.take n) = some (x, k)) :
    k ≤ n ∧ ω.take k ∈ d.codesOf a x := by
  have hk : k ≤ n := by simpa using d.le_length _ _ _ _ h
  refine ⟨hk, ?_⟩
  have htake : (ω.take n).take k = ω.take k := by
    have := List.prefix_iff_eq_take.1 (ω.take_prefix_take hk)
    rw [Tape.length_take] at this
    exact this.symm
  have := d.stable _ _ _ _ h (ω.take k) (by rw [htake])
  simpa [codesOf] using this

/-- Two codewords read off the same tape coincide, with the same value. -/
theorem eq_of_take {d : PrefixDecoder P X} {a : P} {ω : Tape} {q q' : List Bool} {x x' : X}
    (hq : q ∈ d.codesOf a x) (hq' : q' ∈ d.codesOf a x') (h : ω.take q.length = q)
    (h' : ω.take q'.length = q') : q = q' ∧ x = x' := by
  have key : ∀ {q q' : List Bool} {x x' : X}, q ∈ d.codesOf a x → q' ∈ d.codesOf a x' →
      q <+: q' → q = q' ∧ x = x' := by
    intro q q' x x' hq hq' hpre
    have := d.stable _ _ _ _ hq q' (by simpa using hpre)
    rw [show d.run a q' = some (x', q'.length) from hq'] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨hpre.eq_of_length this.2.symm, this.1.symm⟩
  rcases Tape.take_eq_take_prefix h h' with hp | hp
  · exact key hq hq' hp
  · obtain ⟨e1, e2⟩ := key hq' hq hp
    exact ⟨e1.symm, e2.symm⟩

/-- The codewords of a prefix decoder form a prefix-free set. -/
theorem isPrefixFree_codes (d : PrefixDecoder P X) (a : P) :
    InformationTheory.IsPrefixFree {q | ∃ x, q ∈ d.codesOf a x} := by
  rintro q ⟨x, hq⟩ q' ⟨x', hq'⟩ hpre
  let ω : Tape := Tape.prepend q' fun _ => false
  have h' : ω.take q'.length = q' := Tape.take_prepend _ _
  have h : ω.take q.length = q :=
    (Tape.prefix_take_iff hpre.length_le).1 (by rw [h']; exact hpre)
  exact (eq_of_take hq hq' h h').1

end PrefixDecoder

/-! ### Independence of consecutive segments -/

/-- The tapes that begin with a codeword of `d` decoding to some `x`, followed by a tape in
`S x`. -/
def seqEvent (d : PrefixDecoder P X) (a : P) (S : X → Set Tape) : Set Tape :=
  {ω | ∃ q x, q ∈ d.codesOf a x ∧ ω.take q.length = q ∧ Tape.shift q.length ω ∈ S x}

theorem measurableSet_seqEvent (d : PrefixDecoder P X) (a : P) {S : X → Set Tape}
    (hS : ∀ x, MeasurableSet (S x)) : MeasurableSet (seqEvent d a S) := by
  have : seqEvent d a S = ⋃ q : List Bool, ⋃ x : X,
      {ω | q ∈ d.codesOf a x ∧ ω.take q.length = q ∧ Tape.shift q.length ω ∈ S x} := by
    ext ω
    simp only [seqEvent, mem_iUnion, mem_ofPred_eq]
  rw [this]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun x => ?_
  by_cases hq : q ∈ d.codesOf a x
  · simp only [hq, true_and]
    exact (measurableSet_take_eq _ _).inter (measurable_shift _ (hS x))
  · simp [hq]

/-- **Consecutive tape segments are independent.** Reading a codeword of `d` and then a tape in
`S x` has probability `Σ_x weight d a x * μ (S x)`. -/
theorem tapeMeasure_seq (d : PrefixDecoder P X) (a : P) {S : X → Set Tape}
    (hS : ∀ x, MeasurableSet (S x)) :
    tapeMeasure (seqEvent d a S) = ∑' x, d.weight a x * tapeMeasure (S x) := by
  have hset : seqEvent d a S = ⋃ x, ⋃ q : d.codesOf a x,
      {ω | ω.take (q : List Bool).length = (q : List Bool) ∧
        Tape.shift (q : List Bool).length ω ∈ S x} := by
    ext ω
    simp only [seqEvent, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨q, x, hq, h1, h2⟩
      exact ⟨x, q, hq, h1, h2⟩
    · rintro ⟨x, q, hq, h1, h2⟩
      exact ⟨q, x, hq, h1, h2⟩
  have hpiece : ∀ x (q : d.codesOf a x), MeasurableSet
      {ω | ω.take (q : List Bool).length = (q : List Bool) ∧
        Tape.shift (q : List Bool).length ω ∈ S x} :=
    fun x q => (measurableSet_take_eq _ _).inter (measurable_shift _ (hS x))
  rw [hset, measure_iUnion]
  · refine tsum_congr fun x => ?_
    rw [measure_iUnion, PrefixDecoder.weight, ← ENNReal.tsum_mul_right]
    · exact tsum_congr fun q => tapeMeasure_take_eq_shift_mem rfl (hS x)
    · intro q q' hne
      refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
      exact Subtype.ext (PrefixDecoder.eq_of_take q.2 q'.2 h1.1 h2.1).1
    · exact hpiece x
  · intro x x' hne
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    simp only [mem_iUnion] at h1 h2
    obtain ⟨q, hq⟩ := h1
    obtain ⟨q', hq'⟩ := h2
    exact (PrefixDecoder.eq_of_take q.2 q'.2 hq.1 hq'.1).2
  · exact fun x => MeasurableSet.iUnion fun q => hpiece x q

/-! ### The composite machine -/

private theorem drop_prefix_drop {p q : List Bool} (hpq : p <+: q) {k : ℕ} (hk : k ≤ p.length) :
    p.drop k <+: q.drop k := by
  obtain ⟨t, rfl⟩ := hpq
  rw [List.drop_append_of_le_length hk]
  exact List.prefix_append _ _

/-- After the world `w` is decoded: read a bridge choice from `r`, then run the chosen life. -/
def afterWorld (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) (w : W)
    (r : List Bool) : List α :=
  match Bd.run w r with
  | some (some o, j) => L.run o (r.drop j)
  | _ => []

/-- Read a world, then a bridge choice, then run the chosen observer's life. -/
def compositeRun (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) (p : List Bool) : List α :=
  match Wd.run () p with
  | some (w, k) => afterWorld Bd L w (p.drop k)
  | none => []

variable {Wd : PrefixDecoder Unit W} {Bd : PrefixDecoder W (Option O)} {L : ParamMachine O α}

theorem afterWorld_of_run {w : W} {r : List Bool} {o : O} {j : ℕ}
    (h : Bd.run w r = some (some o, j)) : afterWorld Bd L w r = L.run o (r.drop j) := by
  simp [afterWorld, h]

theorem afterWorld_eq_nil {w : W} {r : List Bool} (h : ∀ o j, Bd.run w r ≠ some (some o, j)) :
    afterWorld Bd L w r = [] := by
  unfold afterWorld
  rcases hB : Bd.run w r with _ | ⟨_ | o, j⟩
  · rfl
  · rfl
  · exact absurd hB (h o j)

theorem compositeRun_of_run {p : List Bool} {w : W} {k : ℕ} (h : Wd.run () p = some (w, k)) :
    compositeRun Wd Bd L p = afterWorld Bd L w (p.drop k) := by
  simp [compositeRun, h]

theorem compositeRun_of_none {p : List Bool} (h : Wd.run () p = none) :
    compositeRun Wd Bd L p = [] := by
  simp [compositeRun, h]

theorem afterWorld_mono (w : W) {r r' : List Bool} (hr : r <+: r') :
    afterWorld Bd L w r <+: afterWorld Bd L w r' := by
  rcases hB : Bd.run w r with _ | ⟨_ | o, j⟩
  · rw [afterWorld_eq_nil (by simp [hB])]
    exact List.nil_prefix
  · rw [afterWorld_eq_nil (by simp [hB])]
    exact List.nil_prefix
  have hj := Bd.le_length _ _ _ _ hB
  rw [afterWorld_of_run hB, afterWorld_of_run (Bd.stable _ _ _ _ hB r'
    ((List.take_prefix _ _).trans hr))]
  exact L.mono _ _ _ (drop_prefix_drop hr hj)

theorem compositeRun_mono (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) (p q : List Bool) (hpq : p <+: q) :
    compositeRun Wd Bd L p <+: compositeRun Wd Bd L q := by
  rcases hW : Wd.run () p with _ | ⟨w, k⟩
  · rw [compositeRun_of_none hW]
    exact List.nil_prefix
  have hk := Wd.le_length _ _ _ _ hW
  rw [compositeRun_of_run hW, compositeRun_of_run (Wd.stable _ _ _ _ hW q
    ((List.take_prefix _ _).trans hpq))]
  exact afterWorld_mono w (drop_prefix_drop hpq hk)

theorem compositeRun_computable (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) : Computable (compositeRun Wd Bd L) := by
  have hW : Computable fun p : List Bool => Wd.run () p :=
    Wd.comp.comp (Computable.const ()) Computable.id
  have hB : Computable fun x : List Bool × (W × ℕ) => Bd.run x.2.1 (x.1.drop x.2.2) :=
    Bd.comp.comp (Computable.fst.comp Computable.snd)
      (Primrec.list_drop.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst)
  have hL : Computable₂ fun (y : (List Bool × (W × ℕ)) × (Option O × ℕ)) (o : O) =>
      L.run o ((y.1.1.drop y.1.2.2).drop y.2.2) :=
    L.comp.comp Computable.snd
      (Primrec.list_drop.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Primrec.list_drop.to_comp.comp
          (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
          (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have hinner : Computable₂ fun (x : List Bool × (W × ℕ)) (oj : Option O × ℕ) =>
      (Option.casesOn oj.1 [] fun o => L.run o ((x.1.drop x.2.2).drop oj.2) : List α) :=
    (Computable.option_casesOn (Computable.fst.comp Computable.snd) (Computable.const []) hL).to₂
  have hmid : Computable₂ fun (p : List Bool) (wk : W × ℕ) =>
      (Option.casesOn (Bd.run wk.1 (p.drop wk.2)) []
        fun oj => Option.casesOn oj.1 [] fun o => L.run o ((p.drop wk.2).drop oj.2) : List α) :=
    (Computable.option_casesOn hB (Computable.const []) hinner).to₂
  refine (Computable.option_casesOn hW (Computable.const []) hmid).of_eq fun p => ?_
  rcases hW' : Wd.run () p with _ | ⟨w, k⟩
  · rw [compositeRun_of_none hW']
  rw [compositeRun_of_run hW']
  change (Option.casesOn (Bd.run w (p.drop k)) [] fun oj =>
    Option.casesOn oj.1 [] fun o => L.run o ((p.drop k).drop oj.2) : List α) = _
  rcases hB' : Bd.run w (p.drop k) with _ | ⟨_ | o, j⟩
  · rw [afterWorld_eq_nil (by simp [hB'])]
  · rw [afterWorld_eq_nil (by simp [hB'])]
  · rw [afterWorld_of_run hB']

/-- The composite machine: world, then bridge, then life. -/
def composite (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) : MonoMachine α where
  run := compositeRun Wd Bd L
  mono := compositeRun_mono Wd Bd L
  comp := compositeRun_computable Wd Bd L

/-! ### The composite's semimeasure has `General.joint`'s shape -/

/-- The tapes whose world code decodes to a world in `E`. -/
def worldEvent (Wd : PrefixDecoder Unit W) (E : Set W) : Set Tape :=
  seqEvent Wd () fun w => {_ω | w ∈ E}

/-- The tapes on which, after the bridge code chosen in world `w`, observer `o`'s life produces
`h`. -/
def bridgeEvent (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) (h : List α) (w : W) :
    Set Tape :=
  seqEvent Bd w fun y => {ω | ∃ o, y = some o ∧ ω ∈ Produces (L.toMono o) h}

private theorem take_add_drop (ω : Tape) (k m : ℕ) :
    (ω.take (k + m)).drop k = (Tape.shift k ω).take m := by
  rw [Tape.take_add, List.drop_left' (Tape.length_take _ _)]

/-- On the input `ω.take n`, a nonempty output needs a decoded world. -/
private theorem exists_world_of_prefix {ω : Tape} {n : ℕ} {h : List α} (hh : h ≠ [])
    (hn : h <+: compositeRun Wd Bd L (ω.take n)) :
    ∃ w k, Wd.run () (ω.take n) = some (w, k) := by
  rcases hW : Wd.run () (ω.take n) with _ | ⟨w, k⟩
  · rw [compositeRun_of_none hW] at hn
    exact absurd (List.prefix_nil.1 hn) hh
  · exact ⟨w, k, rfl⟩

private theorem exists_observer_of_prefix {w : W} {r : List Bool} {h : List α} (hh : h ≠ [])
    (hn : h <+: afterWorld Bd L w r) : ∃ o j, Bd.run w r = some (some o, j) := by
  by_contra hne
  push Not at hne
  rw [afterWorld_eq_nil hne] at hn
  exact hh (List.prefix_nil.1 hn)

theorem produces_composite_inter_worldEvent (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) {h : List α} (hh : h ≠ [])
    (E : Set W) :
    Produces (composite Wd Bd L) h ∩ worldEvent Wd E =
      seqEvent Wd () fun w => {ω | w ∈ E ∧ ω ∈ bridgeEvent Bd L h w} := by
  ext ω
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨q', w', hq', hω', hE'⟩⟩
    change h <+: compositeRun Wd Bd L (ω.take n) at hn
    obtain ⟨w, k, hW⟩ := exists_world_of_prefix hh hn
    rw [compositeRun_of_run hW] at hn
    obtain ⟨hkn, hq⟩ := PrefixDecoder.run_take_of_run_take hW
    have hqlen : (ω.take k).length = k := Tape.length_take _ _
    obtain ⟨-, rfl⟩ := PrefixDecoder.eq_of_take hq hq' (by rw [hqlen]) hω'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [take_add_drop] at hn
    refine ⟨ω.take k, w, hq, by rw [hqlen], ?_⟩
    rw [hqlen]
    refine ⟨hE', ?_⟩
    obtain ⟨o, j, hB⟩ := exists_observer_of_prefix hh hn
    rw [afterWorld_of_run hB] at hn
    obtain ⟨hjm, hq₂⟩ := PrefixDecoder.run_take_of_run_take hB
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjm
    rw [take_add_drop] at hn
    refine ⟨(Tape.shift k ω).take j, some o, hq₂, by rw [Tape.length_take], ?_⟩
    rw [Tape.length_take]
    exact ⟨o, rfl, r, hn⟩
  · rintro ⟨q, w, hq, hωq, hE, q₂, y, hq₂, hωq₂, o, rfl, r, hr⟩
    refine ⟨⟨q.length + (q₂.length + r), ?_⟩, ⟨q, w, hq, hωq, hE⟩⟩
    change h <+: compositeRun Wd Bd L _
    have hW : Wd.run () (ω.take (q.length + (q₂.length + r))) = some (w, q.length) := by
      refine Wd.stable _ _ _ _ hq _ ?_
      rw [List.take_length]
      exact (Tape.prefix_take_iff (Nat.le_add_right _ _)).2 hωq
    rw [compositeRun_of_run hW, take_add_drop]
    have hB : Bd.run w ((Tape.shift q.length ω).take (q₂.length + r)) =
        some (some o, q₂.length) := by
      refine Bd.stable _ _ _ _ hq₂ _ ?_
      rw [List.take_length]
      exact (Tape.prefix_take_iff (Nat.le_add_right _ _)).2 hωq₂
    rw [afterWorld_of_run hB, take_add_drop]
    exact hr

theorem produces_composite_subset_worldEvent (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) {h : List α} (hh : h ≠ []) :
    Produces (composite Wd Bd L) h ⊆ worldEvent Wd univ := by
  rintro ω ⟨n, hn⟩
  obtain ⟨w, k, hW⟩ := exists_world_of_prefix (Bd := Bd) (L := L) hh hn
  obtain ⟨-, hq⟩ := PrefixDecoder.run_take_of_run_take hW
  exact ⟨ω.take k, w, hq, by rw [Tape.length_take], mem_univ _⟩

/-- The world measure: world `w` has the total weight of its codes. -/
noncomputable def worldMeasure [MeasurableSpace W] (Wd : PrefixDecoder Unit W) : Measure W :=
  Measure.sum fun w => Wd.weight () w • Measure.dirac w

/-- The bridge: in world `w`, observer `o` gets the total weight of the bridge codes naming it. -/
noncomputable def bridgeOf (Bd : PrefixDecoder W (Option O)) : SOA.General.Bridge W O :=
  ⟨fun w o => Bd.weight w (some o)⟩

/-- The life kernel: `K o h = M (life machine of o) h`. -/
noncomputable def lifeKernel (L : ParamMachine O α) : O → List α → ℝ≥0∞ :=
  fun o h => M (L.toMono o) h

theorem tapeMeasure_bridgeEvent [Fintype O] (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) (h : List α) (w : W) :
    tapeMeasure (bridgeEvent Bd L h w) = ∑ o, (bridgeOf Bd).sel w o * lifeKernel L o h := by
  rw [bridgeEvent, tapeMeasure_seq]
  · rw [tsum_fintype, Fintype.sum_option]
    have hnone : {ω : Tape | ∃ o, (none : Option O) = some o ∧ ω ∈ Produces (L.toMono o) h} =
        ∅ := by
      ext ω
      simp
    have hsome : ∀ o : O, {ω : Tape | ∃ o', some o = some o' ∧ ω ∈ Produces (L.toMono o') h} =
        Produces (L.toMono o) h := fun o => by
      ext ω
      simp
    simp only [hnone, measure_empty, mul_zero, zero_add, hsome]
    rfl
  · intro y
    rcases y with _ | o
    · simp
    · simpa using measurableSet_produces (L.toMono o) h

/-- **Exact semimeasure, with a world event.** For nonempty `h`, the probability that the
composite outputs something beginning with `h` from a world in `E` is `General.joint`. -/
theorem tapeMeasure_produces_inter_worldEvent [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype O] (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O))
    (L : ParamMachine O α) {h : List α} (hh : h ≠ []) {E : Set W} (hE : MeasurableSet E) :
    tapeMeasure (Produces (composite Wd Bd L) h ∩ worldEvent Wd E) =
      SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h E := by
  have hmeas : ∀ w, MeasurableSet {ω : Tape | w ∈ E ∧ ω ∈ bridgeEvent Bd L h w} := fun w => by
    by_cases hw : w ∈ E
    · simp only [hw, true_and]
      refine measurableSet_seqEvent _ _ fun y => ?_
      rcases y with _ | o
      · simp
      · simpa using measurableSet_produces (L.toMono o) h
    · simp [hw]
  rw [produces_composite_inter_worldEvent Wd Bd L hh E, tapeMeasure_seq _ _ hmeas,
    SOA.General.joint, ← lintegral_indicator hE, worldMeasure, lintegral_sum_measure]
  refine tsum_congr fun w => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  by_cases hw : w ∈ E
  · simp only [hw, true_and, ofPred_mem_eq, indicator_of_mem, tapeMeasure_bridgeEvent]
  · simp [hw]

/-- **Exact semimeasure.** For nonempty `h`, `M` of the composite machine is
`General.joint … h univ`. -/
theorem M_composite [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α)
    {h : List α} (hh : h ≠ []) :
    M (composite Wd Bd L) h =
      SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h univ := by
  rw [← tapeMeasure_produces_inter_worldEvent Wd Bd L hh MeasurableSet.univ,
    inter_eq_left.2 (produces_composite_subset_worldEvent Wd Bd L hh), M]

/-- **`General.post` is a conditional probability of a real machine.** -/
theorem post_eq_cond_composite [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    (Wd : PrefixDecoder Unit W) (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α)
    {h : List α} (hh : h ≠ []) {E : Set W} (hE : MeasurableSet E) :
    SOA.General.post (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h E =
      tapeMeasure (Produces (composite Wd Bd L) h ∩ worldEvent Wd E) /
        M (composite Wd Bd L) h := by
  rw [SOA.General.post, tapeMeasure_produces_inter_worldEvent Wd Bd L hh hE,
    M_composite Wd Bd L hh]

/-! ### Dominance -/

/-- If `U` simulates the composite after the prefix `c`, then `U` dominates the `General`
mixture with constant `2⁻¹ ^ |c|`. -/
theorem Simulates.dominates_joint [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    {U : MonoMachine α} {Wd : PrefixDecoder Unit W} {Bd : PrefixDecoder W (Option O)}
    {L : ParamMachine O α} {c : List Bool} (hs : Simulates U (composite Wd Bd L) c)
    {h : List α} (hh : h ≠ []) :
    2⁻¹ ^ c.length * SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h univ ≤
      M U h := by
  rw [← M_composite Wd Bd L hh]
  exact hs.dominates h

/-- **Every universal machine dominates the `General` mixture** of any computable world sampler,
bridge and life machine, with a constant independent of the history. -/
theorem Universal.dominates_joint [MeasurableSpace W] [MeasurableSingletonClass W] [Fintype O]
    {U : MonoMachine α} (hU : Universal U) (Wd : PrefixDecoder Unit W)
    (Bd : PrefixDecoder W (Option O)) (L : ParamMachine O α) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ ∀ h, h ≠ [] →
      C * SOA.General.joint (worldMeasure Wd) (bridgeOf Bd) (lifeKernel L) h univ ≤ M U h := by
  obtain ⟨c, hc⟩ := hU (composite Wd Bd L)
  exact ⟨2⁻¹ ^ c.length, by simp, fun h hh => hc.dominates_joint hh⟩

/-! ### A concrete instance -/

/-- Reads one bit `b` and decodes it as `f b`. -/
def bitDecoder (P : Type) [Primcodable P] {X : Type} [Primcodable X] {f : Bool → X}
    (hf : Primrec f) : PrefixDecoder P X where
  run _ p := p.head?.map fun b => (f b, 1)
  le_length a p x k h := by
    cases p with
    | nil => simp at h
    | cons b p =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      simp [← h.2]
  stable a p x k h q hq := by
    cases p with
    | nil => simp at h
    | cons b p =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨t, rfl⟩ := hq
      simp
  comp := (Primrec.option_map (Primrec.list_head?.comp Primrec.snd)
      (Primrec.pair (hf.comp Primrec.snd) (Primrec.const 1)).to₂).to_comp

theorem weight_bitDecoder (P : Type) [Primcodable P] {X : Type} [Primcodable X] {f : Bool → X}
    (hf : Primrec f) (hinj : Function.Injective f) (a : P) (b : Bool) :
    (bitDecoder P hf).weight a (f b) = 2⁻¹ := by
  have : (bitDecoder P hf).codesOf a (f b) = {[b]} := by
    ext q
    simp only [PrefixDecoder.codesOf, bitDecoder, mem_ofPred_eq, mem_singleton_iff]
    cases q with
    | nil => simp
    | cons c q =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        List.length_cons, List.cons.injEq, hinj.eq_iff]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, List.length_eq_zero_iff.1 (by omega)⟩
      · rintro ⟨rfl, rfl⟩
        simp
  rw [PrefixDecoder.weight, this]
  exact (tsum_singleton [b] fun q : List Bool => (2⁻¹ : ℝ≥0∞) ^ q.length).trans (by simp)

/-- A fair-coin world: one bit. -/
def coinWorld : PrefixDecoder Unit Bool := bitDecoder Unit Primrec.id

/-- A bridge that reads one bit `b` and chooses observer `b`, in every world. -/
def coinBridge : PrefixDecoder Bool (Option Bool) := bitDecoder Bool Primrec.option_some

/-- The life of observer `b`: it outputs `[b]`. -/
def constLife : ParamMachine Bool Bool where
  run o _ := [o]
  mono _ _ _ _ := List.prefix_refl _
  comp := (Primrec.list_cons.comp Primrec.fst (Primrec.const [])).to_comp.to₂

/-- The coin world composite: a fair coin, a fair choice of observer, who reports its name. -/
def coinComposite : MonoMachine Bool := composite coinWorld coinBridge constLife

/-- The composite's semimeasure computed by `M_composite` agrees with a direct count:
each one-letter history has probability `1/2`. -/
theorem M_coinComposite (b : Bool) : M coinComposite [b] = 2⁻¹ := by
  rw [coinComposite, M_composite _ _ _ (List.cons_ne_nil _ _), SOA.General.joint,
    Measure.restrict_univ, worldMeasure, lintegral_sum_measure]
  have hK : ∀ o, lifeKernel constLife o [b] = if o = b then 1 else 0 := fun o => by
    have : Produces (constLife.toMono o) [b] = if o = b then univ else ∅ := by
      ext ω
      by_cases ho : o = b
      · subst ho
        simp [Produces, ParamMachine.toMono, constLife]
      · simp [Produces, ParamMachine.toMono, constLife, ho, Ne.symm ho]
    rw [lifeKernel, M, this]
    split_ifs <;> simp
  have hW : ∀ w, coinWorld.weight () w = 2⁻¹ := weight_bitDecoder Unit Primrec.id
    Function.injective_id ()
  have hB : ∀ w o, (bridgeOf coinBridge).sel w o = 2⁻¹ := fun w o =>
    weight_bitDecoder Bool Primrec.option_some (Option.some_injective _) w o
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, hB, hK, hW, tsum_fintype,
    Fintype.sum_bool, mul_ite, mul_one, mul_zero]
  cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false, zero_add,
    add_zero] <;> rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-! ### Lane B's incubator machine is a composite -/

/-- Reads exactly `n` bits and decodes them with `f`. -/
def fixedDecoder (P : Type) [Primcodable P] {X : Type} [Primcodable X] (n : ℕ)
    {f : P → List Bool → X} (hf : Primrec₂ f) : PrefixDecoder P X where
  run a p := if n ≤ p.length then some (f a (p.take n), n) else none
  le_length a p x k h := by
    split_ifs at h with hn
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact hn
  stable a p x k h q hq := by
    split_ifs at h with hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlen : n ≤ q.length := by simpa [hn] using hq.length_le
    have htake : q.take n = p.take n := by
      have := List.prefix_iff_eq_take.1 hq
      rw [List.length_take, min_eq_left hn] at this
      exact this.symm
    simp [hlen, htake]
  comp := by
    refine (Primrec.ite (Primrec.nat_le.comp (Primrec.const n)
      (Primrec.list_length.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.pair (hf.comp Primrec.fst
        (Primrec.list_take.comp (Primrec.const n) Primrec.snd)) (Primrec.const n)))
      (Primrec.const none)).to_comp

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
