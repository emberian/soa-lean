import SOA.Stream.HypothesisWeight
import SOA.Stream.Experiment

set_option autoImplicit false

/-!
# Bridges as data, and what their description costs inside a universal `M`

A bridge of a finite experiment is a piece of data (`BridgeCode`, a table of natural-number
odds), so that the prefix complexity of the bridge itself is defined, and the whole family of
rational bridges of an experiment sits in `M U` at once.

## The encoding

A `BridgeCode` is a list of natural numbers, read as a table: for each world `w` one entry
for "nobody" and one for each candidate observer. `Experiment.encodedBridge G c` selects the
observer `o`, alive in `w`, with probability
`odds c w (some o) / (odds c w none + ∑ o' alive in w, odds c w (some o'))`. Every code is a
bridge, and every rational bridge has a code (`Experiment.exists_encodedBridge_eq`). The
emission probabilities are computable rational functions of the code
(`Experiment.isComputableFamily_encodedBridge`), so the family
`(c, m) ↦ filterThenEvent F (encodedBridge G c) m` of all versions of Armstrong's situation is
uniformly computable (`Experiment.isComputableFamily_encodedEvent`).

Not covered: bridges with irrational or merely lower semicomputable weights, and bridges given
as programs that read the world (for those see `SOA.Problems.WorldReadingBridge`).

## Main results (binary outcomes; `U` a universal monotone machine)

* `Experiment.exists_isComponent_encodedEvent`: **all rational bridges inside `M U`.** For
  every prefix machine `V` on `BridgeCode × ℕ` there is `k` such that the `c`-version of the
  event at time `m` is a component of `M U` with weight `2^{-k} * 2^{-V.KP (c, m)}`.
* `Experiment.exists_cond_M_encodedEvent_eq`: **the prediction at the event.** With the same
  `k`, for every event time `m` there is a semimeasure `ρ` with
  `M U = ∑ c, 2^{-k} 2^{-V.KP (c, m)} * (c-version) + ρ`, and for every history `x` of `m`
  filters and every outcome `o`

    `cond (M U) x [o] = 2^{-k} * F(x) / M U (x) * ∑' c, 2^{-V.KP (c, m)} * emit_c o
                        + ρ (x ++ [o]) / M U (x)`.

  The first term is the complexity-weighted sum of *all* rational bridges' probabilities of
  `o`: the filters have not moved the relative weights `2^{-V.KP (c, m)}`. It is a lower bound
  for the prediction (`Experiment.exists_le_cond_M_encodedEvent`).
* `Experiment.exists_le_componentWeight_filterThenEvent`: **the description of the bridge does
  not enter the decomposition-independent weight.** There is `k` such that for every event
  time `m` and *every* bridge `b` of *every* experiment `G`, rational or not,

    `2^{-k} * 2^{-V.KP m} / 3 ≤ componentWeight (M U) (filterThenEvent F b m) ≤ 1`.

  Here `V` is a prefix machine on `ℕ`: only the event time is priced. What is proved is this
  interval, the same for every bridge. Inside it the weight still depends on the bridge, through
  its emission probabilities (`componentWeight_mul_le`), and the width of the interval grows
  with `K(m)`.
* `Experiment.not_exists_componentWeight_le_bridge_complexity`: consequently no constant `C`
  bounds the component weight of the `c`-version by `C * 2^{-K(bridge)}`, where the complexity
  of the bridge is taken over all codes with the same version, as soon as the experiment has
  infinitely many different versions (`Experiment.infinite_range_encodedEvent`; the incubator
  after survival filters is an instance).
* `exists_share_survival_le`: **what the remainder does after survival filters.** The
  posterior share of any component `a * (b-version)` after the history `x` is
  `a * F(x) / M U (x)`. After `m` survivals of the filter `survival` this is at most
  `2^{k'} * 2^{-m}` for any one version and any weight `a ≤ 1` (the theorem is stated for one
  version; the same arithmetic covers a family of versions of total weight at most `1`). The
  rest of the posterior belongs to the remainder, which contains the hypothesis
  "always `true`".
* `exists_card_cond_M_survival_le`: at all but at most `k'` event times `m`, after `m`
  survivals `M U` predicts `true` with probability above `1/2`, whatever the experiment at the
  event is; and it predicts `false` with probability `≍ 2^{-K(m)}`
  (`Universal.exists_cond_M_replicate_bounds`). The incubator's address bridge says `1/4` for
  `true`, the census bridge `1/2`.

## Fidelity

* *Source.* ARCHITECTURE.md, "Stronger approaches" item 1: "Bridges as computable programs
  weighted by `2^{-K}`, mixed over all computable bridges inside `M U`. The frozen-odds result
  becomes a theorem about `M U`: bridges that agree on the history keep their prior
  (complexity) odds." Armstrong's situation is `Experiment.filterThenEvent`
  (`SOA.Stream.Experiment`, after source/post.md §2).
* *Proved.* The mixture over all rational bridge tables, with weights `2^{-k} 2^{-V.KP (c, m)}`
  for the code `c` of the bridge itself, is a component of `M U`, and its prediction at the
  event is the complexity-weighted sum of the bridges' emissions (frozen odds in the form of an
  exact formula). `V` is any prefix machine; with an optimal `V` the exponents are prefix
  complexities of (bridge, time).
* *Refuted.* The expectation that the decomposition-independent weight of a bridge-version is
  `≍ 2^{-K(bridge)}`. All versions at one event time lie in the cone of one hypothesis (the
  uniform exception), so their weights are within a factor depending only on `U` and the event
  time: `Experiment.exists_le_componentWeight_filterThenEvent` and
  `Experiment.not_exists_componentWeight_le_bridge_complexity`. The weights
  `2^{-V.KP (c, m)}` of the mixture are the weights of one decomposition; a simple bridge and a
  complex one do not differ in `componentWeight` by more than that fixed factor. Odds
  between address and census in the sense of `componentWeight` are therefore bounded above and
  below by constants that do not involve their descriptions (they involve `U` and `K(m)`).
* *What the refutation does not show.* `componentWeight` is an optimal domination constant
  (`componentWeight_eq_iInf`). A hypothesis inherits the weight of any simple hypothesis of
  which it is a component, so a domination constant cannot see description length inside the
  cone of one simple hypothesis; that is all the refutation uses, and it is not special to
  bridges. It shows that `componentWeight` is the wrong tool for comparing bridges. It does not
  show that description length is irrelevant to what `M U` predicts: in
  `Experiment.exists_cond_M_encodedEvent_eq` the weights `2^{-V.KP (c, m)}` do govern the
  bridge term, for the decomposition that `V` gives. No decomposition-independent statement
  about "the weight of a bridge in `M U`" that depends on its description is proved or refuted
  here (for example, the total weight of the programs of `U` that compute a version is not
  studied).
* *Assumed.* `F` and `G` have rational priors; outcomes are binary (Levin's theorem is proved
  for bits).
* *Negative tests.* `Experiment.not_exists_componentWeight_le_bridge_complexity` (the upper
  bound by bridge complexity fails); `exists_share_survival_le` and
  `exists_card_cond_M_survival_le` (after survival filters the bridge family does not carry
  the prediction: the "frozen odds" formula is exact but its first term is exponentially
  small). The separation hypothesis of the two-sided bound in `SOA.Stream.HypothesisWeight`
  fails for bridge families, by the cone argument.
* *Non-vacuity.* Section "Instances": the survival filter and the incubator satisfy all
  hypotheses, the address and census bridges have codes, and the incubator has infinitely many
  different versions.

## References

* S. Armstrong, the post under study (source/post.md), §2.
* M. Hutter, *On universal prediction and Bayesian confirmation*, Theoretical Computer Science
  384 (2007) 33–48, arXiv:0709.1516. (The weights `w_ν = 2^{-K(ν)}`, eq. (12); the bound
  `M ≥ 2^{-K(ξ)} ξ`; the instantaneous bound (17).)
* J. Leike, M. Hutter, *Bad universal priors and notions of optimality*, COLT 2015, JMLR W&CP
  40, arXiv:1510.04931. (Theorem 7, proof: an environment "indistinguishable from `ξ` on the
  policy `π`, so the posterior belief in `ν` is equal to the prior belief in `ν`", the
  frozen-weight phenomenon; Lemma 1, mixing mixtures.)
* I. Wood, P. Sunehag, M. Hutter, *(Non-)equivalence of universal priors*, LNCS 7070 (2013)
  417–425, arXiv:1111.3854.
-/

open scoped ENNReal NNReal

namespace SOA.Stream

open SOA.Solomonoff

/-! ### Rational experiments and bridges are computable -/

namespace Experiment

variable {W O : Type*} [Fintype W] [Fintype O]

section Rational

variable {α : Type*} {E : Experiment W O α}

/-- An experiment with rational prior probabilities. -/
def IsRational (E : Experiment W O α) : Prop := ∀ w, IsRat (E.prior w)

/-- A bridge with rational selection weights. As the worlds and observers are finitely many,
such a bridge is a finite table of rationals: a computable bridge. -/
def Bridge.IsRational (b : E.Bridge) : Prop := ∀ w o, IsRat (b.sel w o)

theorem Bridge.isRat_emit [DecidableEq α] (hE : E.IsRational) {b : E.Bridge}
    (hb : b.IsRational) (a : α) : IsRat (b.emit a) :=
  IsRat.sum fun w _ => (hE w).mul (IsRat.sum fun o _ => by
    split_ifs
    exacts [hb w o, IsRat.zero])

/-- The address bridge is rational. -/
theorem isRational_addressBridge [DecidableEq O] (E : Experiment W O α) :
    E.addressBridge.IsRational := fun w o => by
  simp only [addressBridge]
  split_ifs
  · have : Nonempty O := ⟨o⟩
    exact IsRat.inv_natCast Fintype.card_ne_zero
  · exact IsRat.zero

/-- The census bridge is rational. -/
theorem isRational_censusBridge [DecidableEq O] (E : Experiment W O α) :
    E.censusBridge.IsRational := fun w o => by
  simp only [censusBridge]
  split_ifs with h
  · exact IsRat.inv_natCast (Finset.card_pos.2 ⟨o, h⟩).ne'
  · exact IsRat.zero

end Rational

section InM

variable {α : Type} [Fintype α] [Primcodable α] [DecidableEq α] {E : Experiment W O α}

/-- **The rule of a rational bridge on a rational experiment is a computable kernel.** -/
theorem Bridge.isComputable_rule (hE : E.IsRational) {b : E.Bridge} (hb : b.IsRational) :
    b.rule.IsComputable :=
  Kernel.IsComputableFamily.of_finite fun _ a => by
    obtain ⟨n, d, h⟩ := (b.isRat_emit hE hb a).exists_natCast_div
    exact ⟨n, d, fun _ => h⟩

/-- **Problems inside `M`.** The stream rule of a rational bridge on a rational experiment with
binary outcomes is the semimeasure of a monotone machine; it gives every history `x` of `n`
outcomes the probability that the `n`-fold world, with the bridge applied at every stage, shows
`x`. -/
theorem Bridge.exists_monoMachine_M_ofFn_eq {E : Experiment W O Bool} (hE : E.IsRational)
    {b : E.Bridge} (hb : b.IsRational) :
    ∃ T : MonoMachine Bool, ∀ (n : ℕ) (x : Fin n → Bool), M T (List.ofFn x) = (b.pow n).emit x := by
  obtain ⟨T, hT⟩ := (b.isComputable_rule hE hb).exists_monoMachine_M_eq
  exact ⟨T, fun n x => by rw [hT, Bridge.pathProb_rule_ofFn]⟩

/-- **Problems inside a universal `M`.** For a universal `U`, the stream rule of a rational
bridge on a rational experiment with binary outcomes is a component of `M U`, with the weight
`2^{-k}` of a code: `M U = 2^{-k} * rule + ρ` for a semimeasure `ρ`. -/
theorem Bridge.exists_M_eq_add {E : Experiment W O Bool} (hE : E.IsRational) {b : E.Bridge}
    (hb : b.IsRational) {U : MonoMachine Bool} (hU : Universal U) :
    ∃ (k : ℕ) (ρ : List Bool → ℝ≥0∞), IsSemimeasure ρ ∧
      ∀ h, M U h = 2⁻¹ ^ k * b.rule.pathProb h + ρ h :=
  (b.isComputable_rule hE hb).exists_M_eq_add hU

end InM

end Experiment

/-! ### Computable rational functions of a code -/

section RatComputable

variable {γ : Type} [Primcodable γ]

/-- `f` is a **computable rational function**: `f c = num / den` with a nonzero denominator,
the pair computed by a computable function of `c`. -/
def RatComputable (f : γ → ℝ≥0∞) : Prop :=
  ∃ q : γ → ℕ × ℕ, Computable q ∧ ∀ c, (q c).2 ≠ 0 ∧ f c = ((q c).1 : ℝ≥0∞) / (q c).2

namespace RatComputable

variable {f g : γ → ℝ≥0∞}

theorem zero : RatComputable fun _ : γ => (0 : ℝ≥0∞) :=
  ⟨fun _ => (0, 1), Computable.const _, fun _ => ⟨one_ne_zero, by simp⟩⟩

theorem const {x : ℝ≥0∞} (hx : IsRat x) : RatComputable fun _ : γ => x := by
  obtain ⟨r, rfl⟩ := hx
  refine ⟨fun _ => (r.num, r.den), Computable.const _, fun _ => ⟨r.den_ne_zero, ?_⟩⟩
  rw [NNRat.cast_def, ENNReal.coe_div (by exact_mod_cast r.den_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

theorem add (hf : RatComputable f) (hg : RatComputable g) :
    RatComputable fun c => f c + g c := by
  obtain ⟨p, hp, hpv⟩ := hf
  obtain ⟨q, hq, hqv⟩ := hg
  refine ⟨fun c => ((p c).1 * (q c).2 + (q c).1 * (p c).2, (p c).2 * (q c).2), ?_, fun c =>
    ⟨mul_ne_zero (hpv c).1 (hqv c).1, ?_⟩⟩
  · exact Computable.pair
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hp) (Computable.snd.comp hq))
        (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hq) (Computable.snd.comp hp)))
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hp) (Computable.snd.comp hq))
  · beta_reduce
    rw [(hpv c).2, (hqv c).2, natCast_div_add_div _ _ (hpv c).1 (hqv c).1]

theorem mul (hf : RatComputable f) (hg : RatComputable g) :
    RatComputable fun c => f c * g c := by
  obtain ⟨p, hp, hpv⟩ := hf
  obtain ⟨q, hq, hqv⟩ := hg
  refine ⟨fun c => ((p c).1 * (q c).1, (p c).2 * (q c).2), ?_, fun c =>
    ⟨mul_ne_zero (hpv c).1 (hqv c).1, ?_⟩⟩
  · exact Computable.pair
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hp) (Computable.fst.comp hq))
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hp) (Computable.snd.comp hq))
  · beta_reduce
    rw [(hpv c).2, (hqv c).2, natCast_div_mul_div]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → γ → ℝ≥0∞} (hf : ∀ i ∈ s, RatComputable (f i)) :
    RatComputable fun c => ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end RatComputable

/-- A finite sum of computable natural-number functions is computable. -/
theorem computable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → γ → ℕ}
    (hf : ∀ i ∈ s, Computable (f i)) : Computable fun c => ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Computable.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Primrec.nat_add.to_comp.comp (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end RatComputable

/-! ### Bridge tables as data -/

/-- **A bridge as data**: a table of natural-number odds, stored as a list. For each world there
is one entry for "nobody" and one for each candidate observer (`Experiment.odds`). -/
abbrev BridgeCode := List ℕ

namespace Experiment

variable {W O : Type*} [Fintype W] [Fintype O]

/-- The position in the list of the entry of the world `w` for the candidate `o`, or for
nobody (`none`). -/
noncomputable def slot (p : W × Option O) : ℕ := Fintype.equivFin (W × Option O) p

theorem slot_injective : Function.Injective (slot : W × Option O → ℕ) := fun _ _ h =>
  (Fintype.equivFin _).injective (Fin.ext h)

/-- The entry of a code for the world `w` and the candidate `o` (or nobody). -/
noncomputable def odds (c : BridgeCode) (w : W) (o : Option O) : ℕ := c.getD (slot (w, o)) 0

theorem computable_odds (w : W) (o : Option O) : Computable fun c : BridgeCode => odds c w o :=
  ((Primrec.list_getD 0).comp Primrec.id (Primrec.const (slot (w, o)))).to_comp

section Encoded

variable {α : Type*} (G : Experiment W O α)

/-- The total odds in the world `w`: nobody, plus the candidates who exist there. -/
noncomputable def total (c : BridgeCode) (w : W) : ℕ :=
  odds c w (none : Option O) + ∑ o ∈ G.alive w, odds c w (some o)

theorem computable_total (w : W) : Computable fun c : BridgeCode => G.total c w :=
  Primrec.nat_add.to_comp.comp (computable_odds w none)
    (computable_finset_sum _ fun o _ => computable_odds w (some o))

open Classical in
/-- **The bridge of a code.** In the world `w` it selects the candidate `o`, if alive, with
probability `odds c w (some o) / total c w` (and nobody if the total is `0`). -/
noncomputable def encodedBridge (c : BridgeCode) : G.Bridge where
  sel w o := if o ∈ G.alive w then (odds c w (some o) : ℝ≥0∞) / G.total c w else 0
  sum_le_one w := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, total]
    exact_mod_cast Nat.le_add_left _ _
  sel_eq_zero w o ho := ite_eq_right ho

theorem encodedBridge_sel_of_mem (c : BridgeCode) {w : W} {o : O} (ho : o ∈ G.alive w) :
    (G.encodedBridge c).sel w o = (odds c w (some o) : ℝ≥0∞) / G.total c w :=
  ite_eq_left ho

theorem ratComputable_encodedBridge_sel (w : W) (o : O) :
    RatComputable fun c : BridgeCode => (G.encodedBridge c).sel w o := by
  by_cases ho : o ∈ G.alive w
  · refine ⟨fun c => (odds c w (some o), G.total c w + (1 - G.total c w)), ?_, fun c => ⟨?_, ?_⟩⟩
    · exact Computable.pair (computable_odds w (some o))
        (Primrec.nat_add.to_comp.comp (G.computable_total w)
          (Primrec.nat_sub.to_comp.comp (Computable.const 1) (G.computable_total w)))
    · lia
    · beta_reduce
      rw [G.encodedBridge_sel_of_mem c ho]
      rcases Nat.eq_zero_or_pos (G.total c w) with h0 | hpos
      · have hle : odds c w (some o) ≤ G.total c w :=
          (Finset.single_le_sum (f := fun o' => odds c w (some o')) (fun _ _ => Nat.zero_le _)
            ho).trans (Nat.le_add_left _ _)
        have hodd : odds c w (some o) = 0 := by lia
        simp [h0, hodd]
      · rw [show G.total c w + (1 - G.total c w) = G.total c w by lia]
  · have : ∀ c : BridgeCode, (G.encodedBridge c).sel w o = 0 := fun c => ite_eq_right ho
    simpa only [this] using RatComputable.zero

variable {G}

theorem ratComputable_encodedBridge_emit [DecidableEq α] (hG : G.IsRational) (a : α) :
    RatComputable fun c : BridgeCode => (G.encodedBridge c).emit a := by
  simp only [Bridge.emit]
  refine RatComputable.sum _ fun w _ => (RatComputable.const (hG w)).mul
    (RatComputable.sum _ fun o _ => ?_)
  by_cases h : G.reveal w o = a
  · simpa only [h, ite_true] using G.ratComputable_encodedBridge_sel w o
  · simpa only [h, ite_false] using RatComputable.zero

/-- **The rules of the encoded bridges are a uniformly computable family** (binary outcomes,
rational prior). -/
theorem isComputableFamily_encodedBridge {G : Experiment W O Bool} (hG : G.IsRational) :
    Kernel.IsComputableFamily fun c : BridgeCode => (G.encodedBridge c).rule := by
  obtain ⟨qt, hqt, hqtv⟩ := ratComputable_encodedBridge_emit hG true
  obtain ⟨qf, hqf, hqfv⟩ := ratComputable_encodedBridge_emit hG false
  refine ⟨fun a => bif a.2.2 then qt a.1 else qf a.1, ?_, fun c h a => ?_⟩
  · exact Computable.cond (Computable.snd.comp Computable.snd) (hqt.comp Computable.fst)
      (hqf.comp Computable.fst)
  · cases a
    · exact (hqfv c).2
    · exact (hqtv c).2

end Encoded

/-! ### Every rational bridge has a code -/

section Surjective

variable {α : Type*} {G : Experiment W O α}

theorem _root_.SOA.Stream.IsRat.exists_natCast_div_ne_zero {x : ℝ≥0∞} (hx : IsRat x) :
    ∃ n d : ℕ, d ≠ 0 ∧ x = (n : ℝ≥0∞) / d := by
  obtain ⟨r, rfl⟩ := hx
  refine ⟨r.num, r.den, r.den_ne_zero, ?_⟩
  rw [NNRat.cast_def, ENNReal.coe_div (by exact_mod_cast r.den_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast]

/-- Finitely many rationals have a common denominator. -/
theorem _root_.SOA.Stream.exists_common_den {ι : Type*} (s : Finset ι) {g : ι → ℝ≥0∞}
    (hg : ∀ i ∈ s, IsRat (g i)) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ i ∈ s, ∃ n : ℕ, g i = (n : ℝ≥0∞) / D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s hi ih =>
    obtain ⟨D, hD, hs⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    obtain ⟨a, b, hb, hab⟩ := (hg i (Finset.mem_insert_self i s)).exists_natCast_div_ne_zero
    have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
    have hD' : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD
    refine ⟨D * b, mul_ne_zero hD hb, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · refine ⟨D * a, ?_⟩
      rw [hab]
      push_cast
      rw [ENNReal.mul_div_mul_left _ _ hD' (ENNReal.natCast_ne_top D)]
    · obtain ⟨n, hn⟩ := hs j hj
      refine ⟨n * b, ?_⟩
      rw [hn]
      push_cast
      rw [ENNReal.mul_div_mul_right _ _ hb' (ENNReal.natCast_ne_top b)]

theorem Bridge.ext_sel {b b' : G.Bridge} (h : ∀ w o, b.sel w o = b'.sel w o) : b = b' := by
  cases b
  cases b'
  simp only [Bridge.mk.injEq]
  funext w o
  exact h w o

/-- **Every rational bridge has a code.** -/
theorem exists_encodedBridge_eq (b : G.Bridge) (hb : b.IsRational) :
    ∃ c : BridgeCode, G.encodedBridge c = b := by
  classical
  obtain ⟨D, hD, hn⟩ := exists_common_den (Finset.univ : Finset (W × O))
    (g := fun p => b.sel p.1 p.2) fun p _ => hb p.1 p.2
  choose n hn' using fun p : W × O => hn p (Finset.mem_univ p)
  have hn : ∀ w o, b.sel w o = (n (w, o) : ℝ≥0∞) / D := fun w o => hn' (w, o)
  have hD' : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD
  -- the odds of the existing candidates in a world sum to at most `D`
  have hrow : ∀ w, ∑ o ∈ G.alive w, n (w, o) ≤ D := fun w => by
    have h1 : ∑ o ∈ G.alive w, b.sel w o ≤ 1 :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (b.sum_le_one w)
    simp only [hn, div_eq_mul_inv] at h1
    rw [← Finset.sum_mul, ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl hD') (Or.inl (ENNReal.natCast_ne_top D)), one_mul] at h1
    exact_mod_cast h1
  let val : W × Option O → ℕ := fun p =>
    match p.2 with
    | some o => n (p.1, o)
    | none => D - ∑ o ∈ G.alive p.1, n (p.1, o)
  let c : BridgeCode := List.ofFn fun j : Fin (Fintype.card (W × Option O)) =>
    val ((Fintype.equivFin (W × Option O)).symm j)
  have hodds : ∀ (w : W) (o : Option O), odds c w o = val (w, o) := fun w o => by
    have hlt : slot (w, o) < c.length := by
      have := ((Fintype.equivFin (W × Option O)) (w, o)).isLt
      simpa [c, slot] using this
    rw [odds, List.getD_eq_getElem _ _ hlt]
    simp [c, slot]
  have htotal : ∀ w, G.total c w = D := fun w => by
    simp only [total, hodds]
    exact Nat.sub_add_cancel (hrow w)
  refine ⟨c, Bridge.ext_sel fun w o => ?_⟩
  by_cases ho : o ∈ G.alive w
  · rw [G.encodedBridge_sel_of_mem c ho, hodds, htotal]
    exact (hn w o).symm
  · rw [b.sel_eq_zero w o ho]
    exact ite_eq_right ho

end Surjective

/-! ### Scaled bridges: infinitely many different rules -/

section Scale

variable {α : Type*} {G : Experiment W O α}

/-- The bridge `b` with every selection weight multiplied by `t ≤ 1`. -/
noncomputable def Bridge.scale (b : G.Bridge) (t : ℝ≥0∞) (ht : t ≤ 1) : G.Bridge where
  sel w o := t * b.sel w o
  sum_le_one w := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul' ht (b.sum_le_one w)).trans (one_mul _).le
  sel_eq_zero w o ho := by rw [b.sel_eq_zero w o ho, mul_zero]

theorem Bridge.emit_scale [DecidableEq α] (b : G.Bridge) (t : ℝ≥0∞) (ht : t ≤ 1) (a : α) :
    (b.scale t ht).emit a = t * b.emit a := by
  simp only [Bridge.emit, Bridge.scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => ?_
  split_ifs
  · ring
  · simp

theorem Bridge.isRational_scale {b : G.Bridge} (hb : b.IsRational) {t : ℝ≥0∞} (ht : t ≤ 1)
    (htr : IsRat t) : (b.scale t ht).IsRational := fun w o => htr.mul (hb w o)

end Scale

/-! ### The family of all versions of Armstrong's situation -/

section Event

variable {W' : Type*} [Fintype W'] (F : Experiment W' Unit Bool) (G : Experiment W O Bool)

/-- **All versions of Armstrong's situation**: existence filters `F`, and at time `p.2` the
bridge with code `p.1` on the experiment `G`. -/
noncomputable def encodedEvent (p : BridgeCode × ℕ) : Kernel Bool :=
  filterThenEvent F (G.encodedBridge p.1) p.2

variable {F G}

theorem isComputableFamily_filter (hF : F.IsRational) (ι : Type) [Primcodable ι] :
    Kernel.IsComputableFamily fun _ : ι => F.addressBridge.rule :=
  (Kernel.IsComputableFamily.of_finite (ι := Unit) (κ := fun _ => F.addressBridge.rule)
    fun _ a => by
      obtain ⟨n, d, h⟩ :=
        (F.addressBridge.isRat_emit hF F.isRational_addressBridge a).exists_natCast_div
      exact ⟨n, d, fun _ => h⟩).comp (Computable.const ())

/-- The versions are a uniformly computable family, jointly in the bridge code and the event
time. -/
theorem isComputableFamily_encodedEvent (hF : F.IsRational) (hG : G.IsRational) :
    Kernel.IsComputableFamily (encodedEvent F G) :=
  (isComputableFamily_filter hF BridgeCode).exceptAt (isComputableFamily_encodedBridge hG)

/-- **All rational bridges inside a universal `M`.** For a universal monotone machine `U` on
bits, rational experiments `F` (the filter) and `G` (the event) and any prefix machine `V` on
`(bridge code, event time)`, there is a constant `k` such that every version is a component of
`M U` with weight `2^{-k} * 2^{-V.KP (c, m)}`. -/
theorem exists_isComponent_encodedEvent {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (BridgeCode × ℕ)) (hF : F.IsRational) (hG : G.IsRational) :
    ∃ k : ℕ, ∀ (c : BridgeCode) (m : ℕ),
      IsComponent (M U) (filterThenEvent F (G.encodedBridge c) m).pathProb
        (2⁻¹ ^ k * twoPowNeg (V.KP (c, m))) := by
  obtain ⟨k, hk⟩ := hU.exists_isComponent_twoPowNeg_KP V
    (isComputableFamily_encodedEvent hF hG).lowerSemicomputable_pathProb
    fun _ => Kernel.isSemimeasure_pathProb _
  exact ⟨k, fun c m => hk (c, m)⟩

/-- **A lower bound for the prediction at the event from each bridge.** With `k` as in
`exists_isComponent_encodedEvent`: after any history `x` of `m` filters, `M U` predicts the
outcome `o` with probability at least
`2^{-k} * 2^{-V.KP (c, m)} * F(x) / M U (x) * emit_c o`, for every bridge code `c`. -/
theorem exists_le_cond_M_encodedEvent {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (BridgeCode × ℕ)) (hF : F.IsRational) (hG : G.IsRational) :
    ∃ k : ℕ, ∀ (c : BridgeCode) (m : ℕ) (x : List Bool), x.length = m → ∀ o : Bool,
      2⁻¹ ^ k * twoPowNeg (V.KP (c, m)) * F.addressBridge.rule.pathProb x / M U x *
        (G.encodedBridge c).emit o ≤ cond (M U) x [o] := by
  obtain ⟨k, hk⟩ := exists_isComponent_encodedEvent hU V hF hG
  refine ⟨k, fun c m x hx o => ?_⟩
  have h := (hk c m).mul_le (x ++ [o])
  rw [pathProb_filterThenEvent_append_singleton F _ hx] at h
  rw [← ENNReal.mul_div_right_comm, cond]
  refine ENNReal.div_le_div_right ?_ _
  calc 2⁻¹ ^ k * twoPowNeg (V.KP (c, m)) * F.addressBridge.rule.pathProb x *
        (G.encodedBridge c).emit o
      = 2⁻¹ ^ k * twoPowNeg (V.KP (c, m)) *
        (F.addressBridge.rule.pathProb x * (G.encodedBridge c).emit o) := by ring
    _ ≤ M U (x ++ [o]) := h

end Event

end Experiment

/-! ### One time-slice of a mixture -/

section Slice

variable {α : Type*} {ι κ : Type*} {ν ρ : List α → ℝ≥0∞} {a : ι × κ → ℝ≥0∞}
  {φ : ι × κ → List α → ℝ≥0∞}

/-- The members of a mixture inside `ν` with a fixed second index form a mixture inside `ν`. -/
theorem exists_eq_mixture_slice_add (ha : ∑' p, a p ≤ 1) (hφ : ∀ p, IsSemimeasure (φ p))
    (hρ : IsSemimeasure ρ) (hν1 : ν [] ≤ 1) (hν : ∀ h, ν h = mixture a φ h + ρ h) (m : κ) :
    ∃ ρ' : List α → ℝ≥0∞, IsSemimeasure ρ' ∧
      ∀ h, ν h = mixture (fun c => a (c, m)) (fun c => φ (c, m)) h + ρ' h := by
  classical
  set a' : ι × κ → ℝ≥0∞ := fun p => if p.2 = m then 0 else a p with ha'def
  have ha' : IsSemimeasure (mixture a' φ) :=
    isSemimeasure_mixture ((tsum_le_tsum fun p => by
      simp only [ha'def]
      split_ifs <;> simp).trans ha) hφ
  have hsplit : ∀ h, mixture a φ h =
      mixture (fun c => a (c, m)) (fun c => φ (c, m)) h + mixture a' φ h := by
    intro h
    have h1 : mixture (fun c => a (c, m)) (fun c => φ (c, m)) h =
        ∑' p : ι × κ, (if p.2 = m then a p else 0) * φ p h := by
      rw [tsum_prod']
      refine tsum_congr fun c => ?_
      rw [tsum_eq_single m fun n hn => by simp [hn]]
      simp
    rw [h1, mixture, mixture, ← tsum_add]
    refine tsum_congr fun p => ?_
    simp only [ha'def]
    split_ifs <;> simp
  refine ⟨fun h => mixture a' φ h + ρ h, ha'.add_of_nil_le hρ ?_, fun h => by
    rw [hν, hsplit, add_assoc]⟩
  calc mixture a' φ [] + ρ [] ≤ mixture a φ [] + ρ [] := by
        gcongr
        rw [hsplit]
        exact le_add_self
    _ = ν [] := (hν []).symm
    _ ≤ 1 := hν1

end Slice

namespace Experiment

variable {W O W' : Type*} [Fintype W] [Fintype O] [Fintype W']

/-! ### The prediction of `M U` at the event -/

section Prediction

variable {F : Experiment W' Unit Bool} {G : Experiment W O Bool}

/-- **The prediction of a universal `M` at the multi-observer event.** Let `U` be a universal
monotone machine on bits, `F` and `G` rational experiments and `V` a prefix machine on
`(bridge code, event time)`. There is a constant `k` such that for every event time `m` there is
a semimeasure `ρ` with

  `M U = ∑' c, 2^{-k} 2^{-V.KP (c, m)} * (the c-version at time m) + ρ`,

and after every history `x` of `m` filters, for every outcome `o`,

  `cond (M U) x [o] =
    2^{-k} * F(x) / M U (x) * ∑' c, 2^{-V.KP (c, m)} * emit_c o + ρ (x ++ [o]) / M U (x)`.

The sum runs over all bridge tables: the filters have not changed their relative weights. The
remainder term is at most `ρ x / M U x`, the posterior share of everything that is not a
version of the event at time `m`. -/
theorem exists_cond_M_encodedEvent_eq {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine (BridgeCode × ℕ)) (hF : F.IsRational) (hG : G.IsRational) :
    ∃ k : ℕ, ∀ m : ℕ, ∃ ρ : List Bool → ℝ≥0∞, IsSemimeasure ρ ∧
      (∀ h, M U h = mixture (fun c : BridgeCode => 2⁻¹ ^ k * twoPowNeg (V.KP (c, m)))
        (fun c => (filterThenEvent F (G.encodedBridge c) m).pathProb) h + ρ h) ∧
      ∀ x : List Bool, x.length = m → ∀ o : Bool,
        cond (M U) x [o] =
          2⁻¹ ^ k * F.addressBridge.rule.pathProb x / M U x *
            ∑' c : BridgeCode, twoPowNeg (V.KP (c, m)) * (G.encodedBridge c).emit o +
          ρ (x ++ [o]) / M U x ∧
        ρ (x ++ [o]) / M U x ≤ ρ x / M U x := by
  obtain ⟨k, ρ₀, hρ₀, hM⟩ := hU.exists_M_eq_mixture_twoPowNeg_KP_add V
    (isComputableFamily_encodedEvent hF hG).lowerSemicomputable_pathProb
    fun _ => Kernel.isSemimeasure_pathProb _
  have hsum : ∑' p, (2⁻¹ : ℝ≥0∞) ^ k * twoPowNeg (V.KP p) ≤ 1 := by
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two))
      V.tsum_twoPowNeg_KP_le_one).trans (one_mul _).le
  refine ⟨k, fun m => ?_⟩
  obtain ⟨ρ, hρ, hslice'⟩ := exists_eq_mixture_slice_add hsum
    (fun _ => Kernel.isSemimeasure_pathProb _) hρ₀ (M_nil U).le hM m
  have hslice : ∀ h, M U h = mixture (fun c : BridgeCode => 2⁻¹ ^ k * twoPowNeg (V.KP (c, m)))
      (fun c => (filterThenEvent F (G.encodedBridge c) m).pathProb) h + ρ h := hslice'
  refine ⟨ρ, hρ, hslice, fun x hx o =>
    ⟨?_, ENNReal.div_le_div_right (hρ.append_le x [o]) _⟩⟩
  have hmix : mixture (fun c : BridgeCode => 2⁻¹ ^ k * twoPowNeg (V.KP (c, m)))
      (fun c => (filterThenEvent F (G.encodedBridge c) m).pathProb) (x ++ [o]) =
      2⁻¹ ^ k * F.addressBridge.rule.pathProb x *
        ∑' c : BridgeCode, twoPowNeg (V.KP (c, m)) * (G.encodedBridge c).emit o := by
    rw [mixture, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [pathProb_filterThenEvent_append_singleton F _ hx]
    ring
  rw [cond, hslice, hmix, ENNReal.add_div, ENNReal.mul_div_right_comm]

end Prediction

/-! ### The description of the bridge does not enter the component weight -/

section NoCost

variable {F : Experiment W' Unit Bool}

private theorem inv_card_bool_add_one : ((Fintype.card Bool : ℝ≥0∞) + 1)⁻¹ = 3⁻¹ := by
  rw [Fintype.card_bool]
  norm_num

/-- The versions "filters, except the uniform leaky rule at time `m`" are a computable family. -/
theorem isComputableFamily_uniformEvent (hF : F.IsRational) :
    Kernel.IsComputableFamily fun m : ℕ =>
      F.addressBridge.rule.exceptAt (Kernel.uniformLeaky Bool) m := by
  have hunif : Kernel.IsComputableFamily fun _ : Unit => Kernel.uniformLeaky Bool :=
    Kernel.IsComputableFamily.of_finite fun _ a => ⟨1, 3, fun h => by
      rw [Kernel.uniformLeaky_apply, inv_card_bool_add_one]
      norm_num⟩
  exact ((isComputableFamily_filter hF Unit).exceptAt hunif).comp
    (Computable.pair (Computable.const ()) Computable.id)

/-- **The weight of an exception at time `m` is priced by the time alone.** For a universal
monotone machine `U` on bits, a rational filter `F` and a prefix machine `V` on `ℕ` there is a
constant `k` such that for every time `m` and *every* next-symbol table `κ'`,

  `2^{-k} * 2^{-V.KP m} / 3 ≤ componentWeight (M U) (F-filters, except κ' at time m) ≤ 1`.

No property of `κ'` is used: it need not be rational or computable. -/
theorem exists_le_componentWeight_exceptAt {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine ℕ) (hF : F.IsRational) :
    ∃ k : ℕ, ∀ (m : ℕ) (κ' : Kernel Bool),
      2⁻¹ ^ k * twoPowNeg (V.KP m) * 3⁻¹ ≤
        componentWeight (M U) (F.addressBridge.rule.exceptAt κ' m).pathProb ∧
      componentWeight (M U) (F.addressBridge.rule.exceptAt κ' m).pathProb ≤ 1 := by
  obtain ⟨k, hk⟩ := hU.exists_isComponent_twoPowNeg_KP V
    (isComputableFamily_uniformEvent hF).lowerSemicomputable_pathProb
    fun _ => Kernel.isSemimeasure_pathProb _
  refine ⟨k, fun m κ' => ⟨?_, componentWeight_le_one (M_nil U).le (Kernel.pathProb_nil _)⟩⟩
  rw [← inv_card_bool_add_one]
  exact (mul_le_mul_left (hk m).le_componentWeight _).trans
    (Kernel.le_componentWeight_exceptAt (M_nil U).le _ κ' m)

/-- **The description of the bridge does not enter the decomposition-independent weight.** For
a universal monotone machine `U` on bits, a rational filter `F` and a prefix machine `V` on `ℕ`
there is a constant `k` such that for every event time `m` and every bridge `b` of the
experiment `G` (rational or not),

  `2^{-k} * 2^{-V.KP m} / 3 ≤ componentWeight (M U) (filterThenEvent F b m) ≤ 1`.

The constant does not depend on `G` either: this is `exists_le_componentWeight_exceptAt`. In
particular the component weights of any two bridges' versions at the same event time, for
example address and census, differ by at most the factor `3 * 2 ^ k / 2^{-V.KP m}`. -/
theorem exists_le_componentWeight_filterThenEvent {U : MonoMachine Bool} (hU : Universal U)
    (V : PrefixMachine ℕ) (hF : F.IsRational) (G : Experiment W O Bool) :
    ∃ k : ℕ, ∀ (m : ℕ) (b : G.Bridge),
      2⁻¹ ^ k * twoPowNeg (V.KP m) * 3⁻¹ ≤
        componentWeight (M U) (filterThenEvent F b m).pathProb ∧
      componentWeight (M U) (filterThenEvent F b m).pathProb ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_le_componentWeight_exceptAt hU V hF
  exact ⟨k, fun m b => hk m b.rule⟩

variable {G : Experiment W O Bool}

/-- **No bound on the weight by the complexity of the bridge.** Let `V'` be any prefix machine
on bridge codes and `m` an event time at which the experiment `G` has infinitely many different
versions. Then for no finite `C` is

  `componentWeight (M U) (c-version) ≤ C * 2^{-K(version)}`  for all codes `c`,

where `2^{-K(version)}` is the largest `2^{-V'.KP j}` over all codes `j` of the same version. -/
theorem not_exists_componentWeight_le_bridge_complexity {U : MonoMachine Bool}
    (hU : Universal U) (V' : PrefixMachine BridgeCode) (hF : F.IsRational) {m : ℕ}
    (hinf : (Set.range fun c : BridgeCode =>
      (filterThenEvent F (G.encodedBridge c) m).pathProb).Infinite) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c : BridgeCode,
      componentWeight (M U) (filterThenEvent F (G.encodedBridge c) m).pathProb ≤
        C * ⨆ (j : BridgeCode) (_ : (filterThenEvent F (G.encodedBridge j) m).pathProb =
          (filterThenEvent F (G.encodedBridge c) m).pathProb), twoPowNeg (V'.KP j) := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨k, hk⟩ := exists_le_componentWeight_filterThenEvent hU V hF G
  refine not_exists_componentWeight_le_mul_iSup V' hinf (w₀ := 2⁻¹ ^ k * twoPowNeg (V.KP m) * 3⁻¹)
    ?_ fun c => (hk m _).1
  exact mul_ne_zero (mul_ne_zero (by simp)
    fun h0 => (hV.KP_lt_top m).ne (twoPowNeg_eq_zero_iff.1 h0)) (by simp)

/-- **An experiment has infinitely many different versions** as soon as its address bridge
shows some outcome with positive probability and the filters allow some history of length `m`:
the scaled address bridges `address / (n + 1)` have codes and pairwise different versions. -/
theorem infinite_range_encodedEvent [DecidableEq O] {m : ℕ} {x : List Bool}
    (hx : x.length = m) (hFx : F.addressBridge.rule.pathProb x ≠ 0) {a : Bool}
    (ha : G.addressBridge.emit a ≠ 0) :
    (Set.range fun c : BridgeCode =>
      (filterThenEvent F (G.encodedBridge c) m).pathProb).Infinite := by
  have ht : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≤ 1 := fun n => ENNReal.inv_le_one.2 le_add_self
  have htr : ∀ n : ℕ, IsRat ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    have := IsRat.inv_natCast (n := n + 1) n.succ_ne_zero
    rwa [Nat.cast_add, Nat.cast_one] at this
  choose c hc using fun n : ℕ => exists_encodedBridge_eq (G.addressBridge.scale _ (ht n))
    (Bridge.isRational_scale G.isRational_addressBridge (ht n) (htr n))
  have hinj : Function.Injective fun n : ℕ =>
      (filterThenEvent F (G.encodedBridge (c n)) m).pathProb := by
    intro n n' h
    have h' := congrFun h (x ++ [a])
    simp only [pathProb_filterThenEvent_append_singleton F _ hx, hc, Bridge.emit_scale] at h'
    have hatop : G.addressBridge.emit a ≠ ⊤ := G.addressBridge.rule.apply_ne_top [] a
    have h1 := (ENNReal.mul_right_inj hFx (Kernel.pathProb_ne_top _ _)).1 h'
    have h2 := inv_injective ((ENNReal.mul_left_inj ha hatop).1 h1)
    exact_mod_cast (ENNReal.add_left_inj ENNReal.one_ne_top).1 h2
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨c n, rfl⟩)

end NoCost

end Experiment

/-! ### The survival filter -/

/-- A single-observer existence filter: a fair coin; the one candidate observer exists on heads
only, and then sees `true` ("I am still here"). -/
noncomputable def survival : Experiment Bool Unit Bool where
  prior _ := 2⁻¹
  sum_prior := by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  alive w := bif w then {()} else ∅
  reveal _ _ := true

private theorem isRat_inv_two : IsRat 2⁻¹ := by
  have := IsRat.inv_natCast (n := 2) two_ne_zero
  rwa [Nat.cast_ofNat] at this

theorem survival_isRational : survival.IsRational := fun _ => isRat_inv_two

theorem incubator_isRational : incubator.IsRational := fun _ => isRat_inv_two

theorem survival_address_emit_true : survival.addressBridge.emit true = 2⁻¹ := by
  simp [Experiment.Bridge.emit, Experiment.addressBridge, survival]

/-- A history of `m` survivals has probability `2^{-m}` under the filter. -/
theorem survival_pathProb_replicate (m : ℕ) :
    survival.addressBridge.rule.pathProb (List.replicate m true) = 2⁻¹ ^ m := by
  rw [Experiment.Bridge.pathProb_rule, List.map_replicate, List.prod_replicate,
    survival_address_emit_true]

/-! ### After survival filters: what the remainder does -/

section Survival

/-- A universal `M` gives every all-`true` history a probability bounded below. -/
theorem _root_.SOA.Solomonoff.Universal.exists_le_M_replicate_true {U : MonoMachine Bool}
    (hU : Universal U) : ∃ k : ℕ, ∀ m : ℕ, 2⁻¹ ^ k ≤ M U (List.replicate m true) := by
  have hpoint : (Kernel.point true).IsComputable :=
    Kernel.IsComputableFamily.of_finite fun _ a => by
      by_cases h : a = true
      · exact ⟨1, 1, fun _ => by simp [Kernel.point, h]⟩
      · exact ⟨0, 1, fun _ => by simp [Kernel.point, h]⟩
  obtain ⟨k, ρ, -, hρ⟩ := hU.exists_M_eq_add_of_lowerSemicomputable
    hpoint.lowerSemicomputable_pathProb (Kernel.pathProb_nil _)
    (Kernel.isSemimeasure_pathProb _).add_le_bool
  refine ⟨k, fun m => ?_⟩
  rw [hρ, Kernel.pathProb_point_replicate, mul_one]
  exact le_self_add

/-- **After `m` survivals every version has an exponentially small share.** For a universal
`U` there is a constant `k` such that, whatever happens at the event (any table `κ'`, any
weight `a ≤ 1`), the posterior share of `a * (survival filters, except κ' at time m)` after `m`
survivals is at most `2 ^ k * 2^{-m}`. The rest of the posterior belongs to hypotheses that are
not versions of the event at time `m`. -/
theorem exists_share_survival_le {U : MonoMachine Bool} (hU : Universal U) :
    ∃ k : ℕ, ∀ (m : ℕ) (κ' : Kernel Bool) (a : ℝ≥0∞), a ≤ 1 →
      share (M U) (survival.addressBridge.rule.exceptAt κ' m).pathProb a
        (List.replicate m true) ≤ 2 ^ k * 2⁻¹ ^ m := by
  obtain ⟨k, hk⟩ := hU.exists_le_M_replicate_true
  refine ⟨k, fun m κ' a ha => ?_⟩
  rw [share, Kernel.pathProb_exceptAt (List.length_replicate ..).le,
    survival_pathProb_replicate]
  calc a * 2⁻¹ ^ m / M U (List.replicate m true) ≤ 1 * 2⁻¹ ^ m / 2⁻¹ ^ k :=
        ENNReal.div_le_div (mul_le_mul_left ha _) (hk m)
    _ = 2 ^ k * 2⁻¹ ^ m := by
        rw [one_mul, div_eq_mul_inv, mul_comm]
        congr 1
        rw [← ENNReal.inv_pow, inv_inv]

/-- **After survival filters `M U` predicts another `true`, at all but boundedly many event
times.** For a universal `U` there is a constant `k` such that the event times `m` at which
`M U`, after `m` survivals, gives `true` a probability of at most `1/2` number at most `k`.
The experiment at the event plays no role. (The incubator's census bridge gives `true`, heads,
the probability `1/2` and its address bridge `1/4`.) -/
theorem exists_card_cond_M_survival_le {U : MonoMachine Bool} (hU : Universal U) :
    ∃ k : ℕ, ∀ s : Finset ℕ,
      (∀ m ∈ s, cond (M U) (List.replicate m true) [true] ≤ 2⁻¹) → s.card ≤ k := by
  obtain ⟨k, hk⟩ := hU.exists_le_M_replicate_true
  refine ⟨k, fun s hs => ?_⟩
  have key : ∀ n : ℕ, M U (List.replicate n true) ≤ 2⁻¹ ^ (s.filter (· < n)).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : M U (List.replicate n true) ≠ 0 := fun h0 => by
        have := hk n
        rw [h0] at this
        simp at this
      have htop := (isSemimeasure_M U).ne_top (List.replicate n true)
      rw [List.replicate_succ']
      by_cases hn : n ∈ s
      · have hfilter : s.filter (· < n + 1) = insert n (s.filter (· < n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hj, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
            exacts [Or.inr ⟨hj, h⟩, Or.inl h]
          · rintro (rfl | ⟨hj, hlt⟩)
            exacts [⟨hn, Nat.lt_succ_self _⟩, ⟨hj, Nat.lt_succ_of_lt hlt⟩]
        rw [hfilter, Finset.card_insert_of_notMem (by simp), pow_succ]
        calc M U (List.replicate n true ++ [true])
            = M U (List.replicate n true) * cond (M U) (List.replicate n true) [true] := by
              rw [cond, ENNReal.mul_div_cancel h0 htop]
          _ ≤ 2⁻¹ ^ (s.filter (· < n)).card * 2⁻¹ := mul_le_mul' ih (hs n hn)
      · have hfilter : s.filter (· < n + 1) = s.filter (· < n) := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hj, hlt⟩
            have : j ≠ n := fun h => hn (h ▸ hj)
            exact ⟨hj, by lia⟩
          · rintro ⟨hj, hlt⟩
            exact ⟨hj, by lia⟩
        rw [hfilter]
        exact ((isSemimeasure_M U).append_le _ _).trans ih
  have hall : s.filter (· < s.sup id + 1) = s :=
    Finset.filter_true_of_mem fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  have h := (hk (s.sup id + 1)).trans (key (s.sup id + 1))
  rw [hall, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_le_inv] at h
  have h' : (2 : ℕ) ^ s.card ≤ 2 ^ k := by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h'

end Survival

/-! ### Instances -/

section Instances

open Experiment

/-- The address and the census bridge of the incubator have codes. -/
example : (∃ c : BridgeCode, incubator.encodedBridge c = incubator.addressBridge) ∧
    ∃ c : BridgeCode, incubator.encodedBridge c = incubator.censusBridge :=
  ⟨exists_encodedBridge_eq _ incubator.isRational_addressBridge,
    exists_encodedBridge_eq _ incubator.isRational_censusBridge⟩

/-- The incubator after survival filters has infinitely many different versions at every event
time, so `Experiment.not_exists_componentWeight_le_bridge_complexity` applies to it. -/
theorem infinite_range_encodedEvent_survival_incubator (m : ℕ) :
    (Set.range fun c : BridgeCode =>
      (filterThenEvent survival (incubator.encodedBridge c) m).pathProb).Infinite :=
  infinite_range_encodedEvent (x := List.replicate m true)
    (List.length_replicate ..) (by rw [survival_pathProb_replicate]; simp) (a := true)
    (by rw [incubator_address_emit_true]; simp)

/-- **The incubator after survival filters, in the reference universal machine.** All
hypotheses hold: every version is a component with a positive weight priced by
`(bridge code, event time)`; yet no constant bounds the component weights by the complexity of
the bridge. -/
example : ∃ V : PrefixMachine (BridgeCode × ℕ), V.Optimal ∧
    (∃ k : ℕ, ∀ (c : BridgeCode) (m : ℕ),
      2⁻¹ ^ k * twoPowNeg (V.KP (c, m)) ≠ 0 ∧
      IsComponent (M (universalMachine Bool))
        (filterThenEvent survival (incubator.encodedBridge c) m).pathProb
        (2⁻¹ ^ k * twoPowNeg (V.KP (c, m)))) ∧
    ∀ (V' : PrefixMachine BridgeCode) (m : ℕ), ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c : BridgeCode,
      componentWeight (M (universalMachine Bool))
          (filterThenEvent survival (incubator.encodedBridge c) m).pathProb ≤
        C * ⨆ (j : BridgeCode)
          (_ : (filterThenEvent survival (incubator.encodedBridge j) m).pathProb =
            (filterThenEvent survival (incubator.encodedBridge c) m).pathProb),
          twoPowNeg (V'.KP j) := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (BridgeCode × ℕ)
  obtain ⟨k, hk⟩ := exists_isComponent_encodedEvent (universalMachine_universal Bool) V
    survival_isRational incubator_isRational
  exact ⟨V, hV, ⟨k, fun c m => ⟨mul_ne_zero (by simp)
      fun h0 => (hV.KP_lt_top (c, m)).ne (twoPowNeg_eq_zero_iff.1 h0), hk c m⟩⟩,
    fun V' m => not_exists_componentWeight_le_bridge_complexity
      (universalMachine_universal Bool) V' survival_isRational
      (infinite_range_encodedEvent_survival_incubator m)⟩

end Instances

end SOA.Stream

#print axioms SOA.Stream.Experiment.exists_encodedBridge_eq
#print axioms SOA.Stream.Experiment.isComputableFamily_encodedEvent
#print axioms SOA.Stream.Experiment.exists_isComponent_encodedEvent
#print axioms SOA.Stream.Experiment.exists_le_cond_M_encodedEvent
#print axioms SOA.Stream.Experiment.exists_cond_M_encodedEvent_eq
#print axioms SOA.Stream.Experiment.exists_le_componentWeight_exceptAt
#print axioms SOA.Stream.Experiment.exists_le_componentWeight_filterThenEvent
#print axioms SOA.Stream.Experiment.not_exists_componentWeight_le_bridge_complexity
#print axioms SOA.Stream.Experiment.infinite_range_encodedEvent
#print axioms SOA.Stream.exists_share_survival_le
#print axioms SOA.Stream.exists_card_cond_M_survival_le
#print axioms SOA.Stream.infinite_range_encodedEvent_survival_incubator
